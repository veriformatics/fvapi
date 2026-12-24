/* One Lean fuzz target (docs/contracts/U3-codecs.md "Fuzz"): FUZZ_ENTRY = the target's @[export]
 * entry (`ByteArray → UInt8`), FUZZ_INIT = its module's initializer. Linked with aflpp_driver
 * (engine) or tests/fuzz/replay.c (gate replay). */
#include <lean/lean.h>
#include <errno.h>
#include <pthread.h>
#include <semaphore.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

void lean_initialize_runtime_module(void);
extern lean_object *FUZZ_INIT(uint8_t builtin);
extern uint8_t FUZZ_ENTRY(lean_object *bytes);

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc;
    (void)argv;
    /* A violated property panics: abort (SIGABRT) is what the engine + the replay count. */
    setenv("LEAN_ABORT_ON_PANIC", "1", 1);
    lean_initialize_runtime_module();
    lean_object *r = FUZZ_INIT(1);
    if (!lean_io_result_is_ok(r)) {
        lean_io_result_show_error(r);
        abort();
    }
    lean_dec_ref(r);
    lean_io_mark_end_initialization();
    return 0;
}

static const uint8_t *input;
static size_t input_size;
static sem_t go, done;
static int serving;

static void wait_for(sem_t *s) {
    while (sem_wait(s) != 0) {
        if (errno != EINTR) abort();
    }
}

/* lean_run_main's callback: one input per handoff, for the process's life. */
static lean_object *serve(int argc, char **argv) {
    (void)argc;
    (void)argv;
    for (;;) {
        wait_for(&go);
        lean_object *bytes = lean_alloc_sarray(1, input_size, input_size);
        memcpy(lean_sarray_cptr(bytes), input, input_size);
        FUZZ_ENTRY(bytes);
        sem_post(&done);
    }
}

static void *runner(void *arg) {
    (void)arg;
    lean_run_main(serve, 0, NULL);
    abort(); /* serve never returns */
}

/* Each input runs on the stack shipped code gets: Lean's own threads (main + task workers) have
 * 1 GiB, the C main thread 8 MB, and a list comparison recurses once per element. One runner per
 * process, started at the first input: the engine's fork server forks after LLVMFuzzerInitialize (no
 * thread crosses a fork), and a runner per input cost fvdep's engine 12x its throughput. */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (!serving) {
        pthread_t t;
        if (sem_init(&go, 0, 0) != 0 || sem_init(&done, 0, 0) != 0 ||
            pthread_create(&t, NULL, runner, NULL) != 0 || pthread_detach(t) != 0)
            abort();
        serving = 1;
    }
    input = data;
    input_size = size;
    sem_post(&go);
    wait_for(&done);
    return 0;
}
