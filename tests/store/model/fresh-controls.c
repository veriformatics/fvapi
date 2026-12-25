/* E-A40 C6 controls for fresh-observe.py (libc routes): each ctl_* is one region; every block escapes
 * through `sink` so no allocation is elided. Build: cc -O0 -fno-inline -fno-builtin -pthread. Exit 3 when the
 * failing realloc did not return NULL. No stdio inside a region (printf allocates its buffer).
 * ctl_concurrent = two concurrent instances of one region (overlap control): the second thread leaves the
 * region before it signals main, so main's exit is strictly later. */
#include <pthread.h>
#include <semaphore.h>
#include <stdint.h>
#include <stdlib.h>

#define REGION __attribute__((noinline, used))

void *volatile sink[64];
static sem_t go, done, go2, done2;

REGION void ctl_pre_free(void *p) { free(p); }

REGION void ctl_reuse(void) {
    void *a = malloc(65536);
    sink[0] = a;
    free(a);
    sink[0] = 0;
    sink[1] = malloc(65536);
}

REGION void *ctl_inner(void) {
    void *p = malloc(65536);
    sink[2] = p;
    return p;
}

REGION void ctl_outer(void) {
    void *p = ctl_inner();
    free(p);
    sink[2] = 0;
}

REGION void ctl_recurse(int d) {
    if (d == 0) return;
    sink[8 + d] = malloc(1024);
    ctl_recurse(d - 1);
}

REGION void ctl_calloc(void) { sink[20] = calloc(16, 4096); }

/* 80 blocks of 64 MiB, one at a time: their sum passes 2^32. */
REGION void ctl_large(void) {
    for (int i = 0; i < 80; i++) {
        void *p = malloc((size_t)1 << 26);
        sink[32] = p;
        free(p);
    }
    sink[32] = 0;
}

REGION void ctl_realloc_grow(void) {
    void *p = malloc(16);
    sink[21] = p;
    sink[21] = realloc(p, 1048576);
}

REGION void ctl_realloc_shrink(void) {
    void *p = malloc(1048576);
    sink[22] = p;
    sink[22] = realloc(p, 4096);
}

REGION int ctl_realloc_fail(void) {
    void *p = malloc(65536);
    sink[23] = p;
    void *q = realloc(p, (size_t)1 << 62);
    return q == 0 ? 0 : 1;
}

REGION void ctl_realloc_pre(void *p) { sink[24] = realloc(p, 4096); }

REGION void ctl_realloc_zero(void) {
    void *p = malloc(65536);
    sink[25] = p;
    sink[25] = realloc(p, 0);
}

static void *worker(void *arg) {
    (void)arg;
    sem_wait(&go);
    sink[30] = malloc(65536);
    sem_post(&done);
    return 0;
}

REGION void ctl_thread(void) {
    sem_post(&go);
    sem_wait(&done);
}

REGION void ctl_concurrent(int lead) {
    if (lead) {
        sem_post(&go2);
        sem_wait(&done2);
    } else {
        sink[31] = malloc(4096);
    }
}

static void *second(void *arg) {
    (void)arg;
    sem_wait(&go2);
    ctl_concurrent(0);
    sem_post(&done2);
    return 0;
}

int main(void) {
    /* Warm-up outside every region: arena + each libc route once. */
    void *w = malloc(64);
    w = realloc(w, 128);
    free(w);
    free(calloc(4, 16));
    pthread_t t, t2;
    sem_init(&go, 0, 0);
    sem_init(&done, 0, 0);
    sem_init(&go2, 0, 0);
    sem_init(&done2, 0, 0);
    if (pthread_create(&t, 0, worker, 0) != 0) return 4;
    if (pthread_create(&t2, 0, second, 0) != 0) return 4;
    void *pre = malloc(65536);
    sink[40] = pre;
    ctl_pre_free(pre);
    sink[40] = 0;
    ctl_reuse();
    ctl_outer();
    ctl_recurse(8);
    ctl_calloc();
    ctl_large();
    ctl_realloc_grow();
    ctl_realloc_shrink();
    if (ctl_realloc_fail() != 0) return 3;
    void *pre2 = malloc(65536);
    sink[41] = pre2;
    ctl_realloc_pre(pre2);
    ctl_realloc_zero();
    ctl_thread();
    pthread_join(t, 0);
    ctl_concurrent(1);
    pthread_join(t2, 0);
    return 0;
}
