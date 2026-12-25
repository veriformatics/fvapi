/* E-A40 C8b window controls for fresh-observe.py `--windows` (libc routes): each wctl_* = one window PARENT;
 * wmark_start / wmark_check = its START / CHECK calls; wmake = a nested allocator whose return is a START. Every
 * block escapes through `sink` so no allocation is elided. Build: cc -O0 -fno-inline -fno-builtin -pthread. No stdio
 * inside a parent (printf allocates its buffer). */
#include <pthread.h>
#include <semaphore.h>
#include <stdint.h>
#include <stdlib.h>

#define MARK __attribute__((noinline, used))

void *volatile sink[64];
volatile int marks;
volatile long hsink;
static sem_t wgo, wdone, hgo, hdone;

MARK void wmark_start(void) { marks++; }
MARK void wmark_check(void) { marks++; }

MARK void *wmake(size_t n) {
    void *p = malloc(n);
    sink[60] = p;
    return p;
}

/* pre: a block born before START, freed inside the window, is never subtracted. */
MARK void wctl_pre(void) {
    void *x = malloc(65536);
    sink[0] = x;
    wmark_start();
    free(x);
    sink[0] = 0;
    void *y = malloc(4096);
    sink[1] = y;
    wmark_check();
    free(y);
    sink[1] = 0;
    wmark_check();
}

/* ret: START = wmake's return, so its block is born before START (its later free is never subtracted). */
MARK void wctl_ret(void) {
    void *p = wmake(8192);
    void *q = malloc(1024);
    sink[2] = q;
    wmark_check();
    free(p);
    sink[60] = 0;
    wmark_check();
    free(q);
    sink[2] = 0;
}

/* rec: a recursive parent = one window per outermost episode. */
MARK void wctl_rec(int d) {
    if (d == 3) wmark_start();
    if (d == 0) {
        wmark_check();
        return;
    }
    sink[10 + d] = malloc(512);
    wctl_rec(d - 1);
}

/* reuse: a block freed and its address reused inside the window; births keep the two apart. No reuse ⇒ one extra
 * 1-byte block (the row then misses its expectation: the control reports an unexercised reuse). */
MARK void wctl_reuse(void) {
    wmark_start();
    void *a = malloc(65536);
    uintptr_t at = (uintptr_t)a;
    sink[3] = a;
    free(a);
    sink[3] = 0;
    void *b = malloc(65536);
    sink[4] = b;
    if ((uintptr_t)b != at) sink[9] = malloc(1);
    wmark_check();
}

/* iter: a loop-wide window, one CHECK per pass; each pass allocates a new spine (1024·i B) and then frees the old one
 * (born inside the window) ⇒ the cohort carries the current spine, ipeak = both spines at the transition. */
MARK void wctl_iter(void) {
    wmark_start();
    void *old = 0;
    for (int i = 1; i <= 3; i++) {
        void *spine = malloc((size_t)1024 * i);
        sink[50 + i] = spine;
        if (old) free(old);
        old = spine;
        wmark_check();
    }
    free(old);
}

/* realloc: a pre-START block grown inside the window (its old free never subtracted; the new block fresh). */
MARK void wctl_realloc(void *p) {
    wmark_start();
    sink[5] = realloc(p, 1048576);
    wmark_check();
}

/* unopened: the parent runs without its START. */
MARK void wctl_unopened(void) {
    sink[6] = malloc(64);
    wmark_check();
}

/* restart: START twice in one episode = restarts 1; the window keeps its first opening. */
MARK void wctl_restart(void) {
    wmark_start();
    void *a = malloc(2048);
    sink[7] = a;
    wmark_start();
    wmark_check();
    free(a);
    sink[7] = 0;
}

/* SUB cohort controls (SUB = wsub_alloc, wsub_outer). */
MARK void *wsub_alloc(size_t n) {
    void *p = malloc(n);
    sink[61] = p;
    return p;
}

MARK void wsub_outer(void) {
    sink[25] = wsub_alloc(500);
    sink[26] = malloc(300);
}

/* sub: a SUB-symbol birth before START never counts; births inside a SUB symbol (nested: depth 2) are tagged; a
 * tagged block freed inside the window leaves sub and its address, reused by an untagged birth, stays untagged. No
 * reuse ⇒ one extra 1-byte block (the row then misses: the control reports an unexercised reuse). */
MARK void wctl_sub(void) {
    void *pre = wsub_alloc(8192);
    sink[20] = pre;
    wmark_start();
    void *a = malloc(1000);
    sink[21] = a;
    void *b = wsub_alloc(2000);
    sink[22] = b;
    wsub_outer();
    free(pre);
    sink[20] = 0;
    wmark_check();
    uintptr_t at = (uintptr_t)b;
    free(b);
    sink[22] = 0;
    sink[61] = 0;
    void *c = malloc(2000);
    sink[23] = c;
    if ((uintptr_t)c != at) sink[24] = malloc(1);
    wmark_check();
}

/* sub2: one window over two PARENT episodes (SUB = wsub_alloc); a tagged block born in episode 0 is freed in
 * episode 1, born before that episode's START ⇒ it lowers neither live nor sub. */
MARK void wctl_sub2(int ep) {
    wmark_start();
    if (ep == 0) {
        sink[27] = wsub_alloc(4000);
    } else {
        free(sink[27]);
        sink[27] = 0;
        sink[28] = wsub_alloc(1000);
    }
    wmark_check();
}

/* subret: START = the return of SUB symbol wsub_outer (that SUB return runs before the opening ⇒ dsub 0);
 * wsub_outer's own births precede the window. */
MARK void wctl_subret(void) {
    wsub_outer();
    sink[29] = wsub_alloc(900);
    sink[30] = malloc(100);
    wmark_check();
}

/* HIT cohort controls: HIT = wspin+OFF, OFF = label `wspin_head` (the loop body's top: one execution per pass) −
 * wspin, read from nm by fresh-controls.py (-O0: the asm label is never duplicated). No allocation inside. */
MARK long wspin(long n) {
    long s = 0;
    for (long i = 0; i < n; i++) {
        __asm__ volatile(".globl wspin_head\nwspin_head:" ::: "memory");
        s += i;
    }
    return s;
}

/* hit: passes before START never count; each CHECK reports the passes since the opening (5, then 12). */
MARK void wctl_hit(void) {
    hsink += wspin(3);
    wmark_start();
    hsink += wspin(5);
    wmark_check();
    hsink += wspin(7);
    wmark_check();
}

/* hit2: one window over two PARENT episodes ⇒ each opening restarts hitn (4, then 2). */
MARK void wctl_hit2(int ep) {
    wmark_start();
    hsink += wspin(ep == 0 ? 4 : 2);
    wmark_check();
}

static void *hworker(void *arg) {
    (void)arg;
    sem_wait(&hgo);
    hsink += wspin(9);
    sem_post(&hdone);
    return 0;
}

/* hitthread: passes on another thread while the window is open never count (hitn 1 = the parent's own pass). */
MARK void wctl_hitthread(void) {
    wmark_start();
    hsink += wspin(1);
    sem_post(&hgo);
    sem_wait(&hdone);
    wmark_check();
}

static void *wworker(void *arg) {
    (void)arg;
    sem_wait(&wgo);
    sink[8] = malloc(4096);
    sem_post(&wdone);
    return 0;
}

/* thread: an allocation on another thread while the window is open = x 1 (the row is void). */
MARK void wctl_thread(void) {
    wmark_start();
    sem_post(&wgo);
    sem_wait(&wdone);
    wmark_check();
}

int main(void) {
    /* Warm-up outside every parent: arena + each libc route once. */
    void *w = malloc(64);
    w = realloc(w, 128);
    free(w);
    free(calloc(4, 16));
    pthread_t t, h;
    sem_init(&wgo, 0, 0);
    sem_init(&wdone, 0, 0);
    sem_init(&hgo, 0, 0);
    sem_init(&hdone, 0, 0);
    if (pthread_create(&t, 0, wworker, 0) != 0) return 4;
    if (pthread_create(&h, 0, hworker, 0) != 0) return 4;
    wctl_pre();
    wctl_ret();
    wctl_rec(3);
    wctl_reuse();
    wctl_iter();
    void *pre = malloc(16);
    sink[41] = pre;
    wctl_realloc(pre);
    wctl_unopened();
    wctl_restart();
    wctl_sub();
    wctl_sub2(0);
    wctl_sub2(1);
    wctl_subret();
    wctl_thread();
    wctl_hit();
    wctl_hit2(0);
    wctl_hit2(1);
    wctl_hitthread();
    pthread_join(t, 0);
    pthread_join(h, 0);
    return 0;
}
