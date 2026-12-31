/* The service's socket calls (c/fvapi_net.c) from many threads at once + under signals, built with ASan + UBSan, then with TSan
 * (tests/serve/net.sh). THREADS wait on one listener + one stop as the service's do: one at a time in the accept, each serves a
 * connection by bytes that come in pieces; a signal raised in the middle reaches every wait + interrupts no exchange that began. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/wait.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
extern lean_obj_res fvapi_net_listen(uint16_t port, uint32_t backlog);
extern lean_obj_res fvapi_net_port(uint32_t fd);
extern lean_obj_res fvapi_net_accept(uint32_t listener);
extern lean_obj_res fvapi_net_poll(int32_t fd, uint8_t writes, int32_t stop, uint32_t milliseconds);
extern lean_obj_res fvapi_net_receive(uint32_t fd, uint32_t most);
extern lean_obj_res fvapi_net_send(uint32_t fd, b_lean_obj_arg bytes, size_t offset);
extern lean_obj_res fvapi_net_shut(uint32_t fd);
extern lean_obj_res fvapi_net_close(uint32_t fd);
extern lean_obj_res fvapi_net_signals(void);
extern lean_obj_res fvapi_net_forget(b_lean_obj_arg path);

enum { THREADS = 16, CLIENTS = 8, ROUNDS = 200, SIZE = 100000 };
#define MUST(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "net: line %d: %s (errno %d)\n", __LINE__, #condition, errno); \
        abort(); \
    } \
} while (0)

static uint32_t listener;
static int32_t stop;
static uint16_t port;
static pthread_mutex_t door = PTHREAD_MUTEX_INITIALIZER;
static atomic_int served, asked, ended, begun;

static lean_object *taken(lean_object *io, int *error) {
    lean_object *result = lean_io_result_get_value(io), *value = lean_ctor_get(result, 0);
    *error = lean_obj_tag(result) == 1 ? 0 : (int)lean_unbox(value);
    lean_inc(value);
    lean_dec(io);
    return value;
}

static size_t number(lean_object *io, int *error) { return lean_unbox(taken(io, error)); }

/* A wait as the service's: anew behind a signal. Bits as the shim's. */
static size_t waited(int32_t fd, uint8_t writes, int32_t also) {
    for (;;) {
        int error;
        size_t bits = number(fvapi_net_poll(fd, writes, also, 1000), &error);
        MUST(error == 0 || error == EINTR);
        if (error == 0 && bits != 0) return bits;
    }
}

static void serve(uint32_t fd) {
    lean_object *all = lean_alloc_sarray(1, 0, SIZE);
    size_t got = 0;
    int error;
    while (got < SIZE) {
        (void)waited((int32_t)fd, 0, -1);
        lean_object *piece = taken(fvapi_net_receive(fd, SIZE), &error);
        if (error == EAGAIN || error == EINTR) continue;
        MUST(error == 0 && lean_sarray_size(piece) > 0 && got + lean_sarray_size(piece) <= SIZE);
        memcpy(lean_sarray_cptr(all) + got, lean_sarray_cptr(piece), lean_sarray_size(piece));
        got += lean_sarray_size(piece);
        lean_dec(piece);
    }
    lean_sarray_set_size(all, SIZE);
    for (size_t sent = 0; sent < SIZE;) {
        size_t count = number(fvapi_net_send(fd, all, sent), &error);
        if (error == EAGAIN || error == EINTR) (void)waited((int32_t)fd, 1, -1);
        else {
            MUST(error == 0 && count > 0);
            sent += count;
        }
    }
    lean_dec(all);
    (void)number(fvapi_net_shut(fd), &error);
    MUST(error == 0);
    (void)number(fvapi_net_close(fd), &error);
    MUST(error == 0);
    atomic_fetch_add(&served, 1);
}

static void *worker(void *unused) {
    lean_initialize_thread();
    for (;;) {
        int error;
        MUST(pthread_mutex_lock(&door) == 0);
        size_t bits = waited((int32_t)listener, 0, stop), fd = 0;
        if ((bits & 2) == 0) fd = number(fvapi_net_accept(listener), &error);
        MUST(pthread_mutex_unlock(&door) == 0);
        if ((bits & 2) != 0) break;
        if (error == 0) {
            atomic_fetch_add(&begun, 1);
            serve((uint32_t)fd);
        } else MUST(error == EAGAIN || error == EINTR || error == ECONNABORTED);
    }
    atomic_fetch_add(&ended, 1);
    lean_finalize_thread();
    return unused;
}

static void *client(void *seed) {
    unsigned char *text = malloc(SIZE), *back = malloc(SIZE + 1);
    for (size_t i = 0; i < SIZE; i++) text[i] = (unsigned char)(i * 7 + (size_t)(uintptr_t)seed);
    for (int round = 0; round < ROUNDS / CLIENTS; round++) {
        struct sockaddr_in to = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
        int fd = socket(AF_INET, SOCK_STREAM, 0);
        MUST(fd >= 0 && connect(fd, (struct sockaddr *)&to, sizeof to) == 0);
        for (size_t sent = 0; sent < SIZE;) {
            size_t most = 1 + (sent * 31 + (size_t)round) % 9000;
            ssize_t count = send(fd, text + sent, most < SIZE - sent ? most : SIZE - sent, MSG_NOSIGNAL);
            MUST(count > 0 || errno == EINTR);
            sent += count > 0 ? (size_t)count : 0;
        }
        atomic_fetch_add(&asked, 1);
        size_t got = 0;
        for (ssize_t count = 1; count != 0;) {
            count = recv(fd, back + got, SIZE + 1 - got, 0);
            MUST((count >= 0 && got + (size_t)count <= SIZE) || errno == EINTR);
            got += count > 0 ? (size_t)count : 0;
        }
        MUST(got == SIZE && memcmp(text, back, SIZE) == 0);
        MUST(close(fd) == 0);
    }
    free(text);
    free(back);
    return NULL;
}

/* As the service has one for each of its workers. */
static void *reader(void *stream) {
    MUST(fgetc(stream) == EOF);
    return NULL;
}

/* The file named goes with the process (net.sh looks). */
int main(int count, char **names) {
    lean_initialize_runtime_module();
    lean_initialize_thread();
    int error;
    MUST(count == 2);
    lean_object *left = lean_mk_string(names[1]);
    (void)number(fvapi_net_forget(left), &error);
    MUST(error == 0);
    lean_dec(left);
    pid_t child = fork(); /* its end leaves the file */
    if (child == 0) exit(0);
    MUST(child > 0 && waitpid(child, NULL, 0) == child && access(names[1], F_OK) == 0);
    stop = (int32_t)number(fvapi_net_signals(), &error);
    MUST(error == 0);
    MUST(number(fvapi_net_signals(), &error) == (size_t)stop && error == 0); /* one stop a process */
    listener = (uint32_t)number(fvapi_net_listen(0, 128), &error);
    MUST(error == 0);
    port = (uint16_t)number(fvapi_net_port(listener), &error);
    MUST(error == 0);
    pthread_t workers[THREADS], clients[CLIENTS];
    for (uintptr_t i = 0; i < THREADS; i++) MUST(pthread_create(&workers[i], NULL, worker, NULL) == 0);
    for (uintptr_t i = 0; i < CLIENTS; i++) MUST(pthread_create(&clients[i], NULL, client, (void *)i) == 0);
    for (uintptr_t i = 0; i < CLIENTS; i++) MUST(pthread_join(clients[i], NULL) == 0);
    while (atomic_load(&served) < atomic_load(&asked)) (void)usleep(1000); /* a client is done before its thread has counted it */
    MUST(atomic_load(&served) == atomic_load(&asked) && atomic_load(&ended) == 0);
    /* One client is at it while the stop comes, by both signals: his last connection has its thread, nobody comes for one that waits. */
    MUST(pthread_create(&clients[0], NULL, client, (void *)99) == 0);
    while (atomic_load(&begun) < ROUNDS + ROUNDS / CLIENTS) (void)usleep(1000);
    MUST(kill(getpid(), SIGTERM) == 0 && kill(getpid(), SIGINT) == 0);
    MUST(pthread_join(clients[0], NULL) == 0);
    for (uintptr_t i = 0; i < THREADS; i++) MUST(pthread_join(workers[i], NULL) == 0);
    MUST((waited(-1, 0, stop) & 2) != 0); /* for good */
    (void)number(fvapi_net_close(listener), &error);
    MUST(error == 0);
    printf("net: served=%d ended=%d\n", atomic_load(&served), atomic_load(&ended));
    MUST(fflush(stdout) == 0);
    /* glibc's exit waits for each stream that a thread reads: this process ends all the same. */
    int held[2];
    pthread_t reads;
    MUST(pipe(held) == 0 && pthread_create(&reads, NULL, reader, fdopen(held[0], "r")) == 0);
    (void)usleep(100000);
    exit(0);
}
