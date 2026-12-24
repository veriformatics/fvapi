/* Engine-free replay (gate stage `fuzz-replay`): every file argument through the target's
 * LLVMFuzzerTestOneInput, its name printed first, so an abort names the input that caused it. Each
 * input runs under two timers: FUZZ_REPLAY_CPU_MS of CPU time (every thread of the process; default
 * below = AFL++'s hang timeout) + ten times that of wall time, at least 60 s (an input that blocks
 * spends no CPU). A timer stops the run: exit 3 naming the input, so a pinned hang input fails here
 * as in the engine. stdout's last line names the input of the most CPU time (the bound's margin). */
#define _POSIX_C_SOURCE 200809L
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

/* The per-input CPU bound (ms) unless FUZZ_REPLAY_CPU_MS overrides it. */
#ifndef FUZZ_REPLAY_CPU_MS_DEFAULT
#define FUZZ_REPLAY_CPU_MS_DEFAULT 1000
#endif

int LLVMFuzzerInitialize(int *argc, char ***argv);
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size);

/* The current input's stop lines (0 = CPU, 1 = wall), written by the timers' handler alone: write +
 * _exit are async-signal-safe. */
static char stop_line[2][4352];
static size_t stop_len[2];

static void on_timer(int sig, siginfo_t *si, void *ctx) {
    (void)sig;
    (void)ctx;
    int which = si->si_value.sival_int == 1;
    ssize_t w = write(2, stop_line[which], stop_len[which]);
    (void)w;
    _exit(3);
}

static timer_t timer_on(clockid_t clock, int which) {
    struct sigevent sev;
    memset(&sev, 0, sizeof sev);
    sev.sigev_notify = SIGEV_SIGNAL;
    sev.sigev_signo = SIGALRM;
    sev.sigev_value.sival_int = which;
    timer_t t;
    if (timer_create(clock, &sev, &t) != 0) {
        perror("timer_create");
        exit(2);
    }
    return t;
}

/* Arms t to fire ms from now (on its own clock); 0 disarms it. */
static void timer_set(timer_t t, double ms) {
    struct itimerspec its;
    memset(&its, 0, sizeof its);
    its.it_value.tv_sec = (time_t)(ms / 1000);
    its.it_value.tv_nsec = (long)((ms - (double)its.it_value.tv_sec * 1000) * 1e6);
    if (timer_settime(t, 0, &its, NULL) != 0) {
        perror("timer_settime");
        exit(2);
    }
}

static size_t line_len(int k, size_t cap) { return k < 0 ? 0 : (size_t)k < cap ? (size_t)k : cap - 1; }

static double cpu_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_PROCESS_CPUTIME_ID, &t);
    return (double)t.tv_sec * 1e3 + (double)t.tv_nsec / 1e6;
}

int main(int argc, char **argv) {
    const char *b = getenv("FUZZ_REPLAY_CPU_MS");
    double bound = FUZZ_REPLAY_CPU_MS_DEFAULT, slowest = 0;
    if (b != NULL) {
        char *end;
        bound = strtod(b, &end);
        if (end == b || *end != '\0' || !(bound > 0)) {
            fprintf(stderr, "FUZZ_REPLAY_CPU_MS=%s is no positive number of milliseconds\n", b);
            return 2;
        }
    }
    double wall = bound * 10 < 60000 ? 60000 : bound * 10;
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_timer;
    sa.sa_flags = SA_SIGINFO;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGALRM, &sa, NULL) != 0) {
        perror("sigaction");
        return 2;
    }
    timer_t cpu = timer_on(CLOCK_PROCESS_CPUTIME_ID, 0), mono = timer_on(CLOCK_MONOTONIC, 1);
    const char *slowest_name = "-";
    LLVMFuzzerInitialize(&argc, &argv);
    for (int i = 1; i < argc; i++) {
        FILE *f = fopen(argv[i], "rb");
        if (f == NULL) {
            perror(argv[i]);
            return 2;
        }
        size_t cap = 4096, n = 0;
        uint8_t *buf = malloc(cap);
        size_t got;
        while (buf != NULL && (got = fread(buf + n, 1, cap - n, f)) > 0) {
            n += got;
            if (n == cap) buf = realloc(buf, cap *= 2);
        }
        if (buf == NULL || ferror(f)) {
            fprintf(stderr, "%s: read failed\n", argv[i]);
            return 2;
        }
        fclose(f);
        fprintf(stderr, "replay %s (%zu bytes)\n", argv[i], n);
        stop_len[0] = line_len(snprintf(stop_line[0], sizeof stop_line[0],
                                        "%s: past the replay bound of %.0f ms of CPU (a hang: stopped)\n",
                                        argv[i], bound),
                               sizeof stop_line[0]);
        stop_len[1] = line_len(snprintf(stop_line[1], sizeof stop_line[1],
                                        "%s: past the replay's wall bound of %.0f ms (a hang: stopped)\n",
                                        argv[i], wall),
                               sizeof stop_line[1]);
        double t0 = cpu_ms();
        timer_set(cpu, bound);
        timer_set(mono, wall);
        LLVMFuzzerTestOneInput(buf, n);
        timer_set(cpu, 0);
        timer_set(mono, 0);
        double t = cpu_ms() - t0;
        free(buf);
        if (t > bound) {
            fprintf(stderr, "%s: %.0f ms of CPU, past the replay bound of %.0f ms (a hang)\n", argv[i],
                    t, bound);
            return 3;
        }
        if (t > slowest) {
            slowest = t;
            slowest_name = argv[i];
        }
    }
    printf("replayed %d inputs; slowest %s %.1f ms of CPU\n", argc - 1, slowest_name, slowest);
    return 0;
}