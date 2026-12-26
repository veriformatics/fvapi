/* Fuzz target `fsync-actions` (docs/contracts/U3-codecs.md "Fuzz"): action sequences over the
 * persistence shim + writer guard (c/fvapi_fsync.c) in a private directory — exclusive creates,
 * directory opens, writes (offset + count from the input: the shim's bounds check), syncs, closes,
 * unlinks, and the guard's new / acquire / mark-closed / release / drop in the Lean policy's order
 * (Fvapi/Sys/Fsync.lean). The Lean runtime alone is initialized (no module). Every answer must be an
 * IO success holding `Except Nat Nat`; an out-of-range write must be refused, one in range never writes
 * more than it was given; any other shape aborts. After each input every descriptor it left open is
 * closed (a lost or doubled close aborts) + the directory emptied. A descriptor's ownership moves
 * into a writer at `writer_new`: the harness never closes a writer's descriptor itself. */
#include <lean/lean.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
extern lean_obj_res fvapi_fsync_open_file(b_lean_obj_arg path, uint32_t mode);
extern lean_obj_res fvapi_fsync_open_dir(b_lean_obj_arg path);
extern lean_obj_res fvapi_fsync_write(uint32_t fd, b_lean_obj_arg bytes, size_t offset, size_t count);
extern lean_obj_res fvapi_fsync_sync(uint32_t fd);
extern lean_obj_res fvapi_fsync_close(uint32_t fd);
extern lean_obj_res fvapi_fsync_writer_new(uint32_t fd, b_lean_obj_arg path);
extern lean_obj_res fvapi_fsync_writer_acquire(b_lean_obj_arg object);
extern lean_obj_res fvapi_fsync_writer_mark_closed(b_lean_obj_arg object);
extern lean_obj_res fvapi_fsync_writer_release(b_lean_obj_arg object);

enum { NAMES = 3, SLOTS = 4, WRITERS = 2 };

static const uint32_t modes[] = {0600, 0644, 0400, 0};
static char dir[PATH_MAX - 8];
static char files[NAMES][PATH_MAX];
static lean_object *dir_path, *paths[NAMES];
static int fds[SLOTS], writer_fd[WRITERS];
static lean_object *writers[WRITERS];

struct answer {
    int ok;
    size_t value;
};

/* An `Except Nat Nat` IO answer. */
static struct answer take(lean_object *r) {
    if (!lean_io_result_is_ok(r)) abort();
    lean_object *v = lean_io_result_get_value(r);
    if (lean_is_scalar(v) || lean_obj_tag(v) > 1 || lean_ctor_num_objs(v) != 1) abort();
    lean_object *x = lean_ctor_get(v, 0);
    if (!lean_is_scalar(x)) abort();
    struct answer a = {lean_obj_tag(v) == 1, lean_unbox(x)};
    lean_dec(r);
    return a;
}

static void unit(lean_object *r) {
    if (!lean_io_result_is_ok(r)) abort();
    lean_dec(r);
}

static int is_open(int fd) { return fcntl(fd, F_GETFD) >= 0; }

/* Closes a descriptor the harness owns: the one close attempt succeeds and frees it. */
static void close_slot(unsigned s) {
    if (fds[s] < 0) return;
    if (!take(fvapi_fsync_close((uint32_t)fds[s])).ok || is_open(fds[s])) abort();
    fds[s] = -1;
}

static void opened(unsigned s, lean_object *r) {
    close_slot(s);
    struct answer a = take(r);
    if (!a.ok) return;
    if (!is_open((int)a.value)) abort();
    fds[s] = (int)a.value;
}

/* A slot's descriptor, or one no open returns (EBADF paths). */
static uint32_t fd_of(unsigned s) { return fds[s] >= 0 ? (uint32_t)fds[s] : 1000000u; }

static void written(uint32_t fd, b_lean_obj_arg payload, size_t off, size_t count) {
    size_t size = lean_sarray_size(payload);
    struct answer a = take(fvapi_fsync_write(fd, payload, off, count));
    if (a.ok && (off > size || count > size - off || a.value > count)) abort();
}

/* Under the guard: the writer's (fd, closed), then `act` unless closed, then release. */
static void guarded(unsigned w, int act, b_lean_obj_arg payload, size_t off, size_t count) {
    if (writers[w] == NULL) return;
    lean_object *r = fvapi_fsync_writer_acquire(writers[w]);
    if (!lean_io_result_is_ok(r)) abort();
    lean_object *pair = lean_io_result_get_value(r);
    if (lean_is_scalar(pair) || lean_ctor_num_objs(pair) != 2) abort();
    uint32_t fd = (uint32_t)lean_unbox(lean_ctor_get(pair, 0));
    int closed = lean_unbox(lean_ctor_get(pair, 1)) != 0;
    lean_dec(r);
    /* The snapshot = what this harness did: its descriptor until the one close, then closed. */
    if (closed != (writer_fd[w] < 0) || (!closed && (int)fd != writer_fd[w])) abort();
    if (!closed) {
        switch (act) {
        case 0: /* close: mark first, then the one close attempt */
            unit(fvapi_fsync_writer_mark_closed(writers[w]));
            if (!take(fvapi_fsync_close(fd)).ok || is_open((int)fd)) abort();
            writer_fd[w] = -1;
            break;
        case 1: written(fd, payload, off, count); break;
        default: (void)take(fvapi_fsync_sync(fd));
        }
    }
    unit(fvapi_fsync_writer_release(writers[w]));
}

/* The last reference: the finalizer closes a descriptor still open, and only then. */
static void drop_writer(unsigned w) {
    if (writers[w] == NULL) return;
    lean_dec(writers[w]);
    writers[w] = NULL;
    if (writer_fd[w] >= 0 && is_open(writer_fd[w])) abort();
    writer_fd[w] = -1;
}

static void reset(void) {
    for (unsigned w = 0; w < WRITERS; w++) drop_writer(w);
    for (unsigned s = 0; s < SLOTS; s++) close_slot(s);
    for (unsigned n = 0; n < NAMES; n++) (void)unlink(files[n]);
}

static void finish(void) {
    reset();
    for (unsigned n = 0; n < NAMES; n++) lean_dec(paths[n]);
    lean_dec(dir_path);
    (void)rmdir(dir);
    lean_finalize_thread(); /* frees the thread heap: LeakSanitizer sees no runtime residue */
}

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc;
    (void)argv;
    lean_initialize_runtime_module();
    lean_initialize_thread();
    return 0;
}

/* At a process's first input: an engine may fork one process per input behind Initialize, and one that
 * ends takes its directory along. */
static void begin(void) {
    const char *base = getenv("TMPDIR");
    int k = snprintf(dir, sizeof dir, "%s/fsync-actions.XXXXXX", base != NULL ? base : "/tmp");
    if (k < 0 || (size_t)k >= sizeof dir || mkdtemp(dir) == NULL) {
        perror("fsync-actions: private directory");
        abort();
    }
    dir_path = lean_mk_string(dir);
    for (unsigned n = 0; n < NAMES; n++) {
        k = snprintf(files[n], sizeof files[n], "%s/%c", dir, 'a' + (int)n);
        if (k < 0 || (size_t)k >= sizeof files[n]) abort();
        paths[n] = lean_mk_string(files[n]);
    }
    for (unsigned s = 0; s < SLOTS; s++) fds[s] = -1;
    for (unsigned w = 0; w < WRITERS; w++) writer_fd[w] = -1;
    atexit(finish);
}

/* Two bytes per action: an op + its argument; writes read the next two bytes as offset + count
 * (argument bit 7: offset counted back from SIZE_MAX, bit 6: count too = the bounds check's
 * overflow edges). */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    static int started;
    if (!started) begin();
    started = 1;
    lean_object *payload = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(payload), data, size);
    size_t i = 0;
    while (i + 1 < size) {
        uint8_t op = data[i], arg = data[i + 1];
        i += 2;
        unsigned s = arg % SLOTS, n = arg % NAMES, w = arg % WRITERS;
        size_t off = i < size ? data[i] : 0, count = i + 1 < size ? data[i + 1] : 0;
        if (arg & 0x80) off = SIZE_MAX - off;
        if (arg & 0x40) count = SIZE_MAX - count;
        switch (op % 12) {
        case 0: opened(s, fvapi_fsync_open_file(paths[n], modes[(arg >> 4) & 3])); break;
        case 1: opened(s, fvapi_fsync_open_dir(dir_path)); break;
        case 2: opened(s, fvapi_fsync_open_dir(paths[n])); break; /* a file or nothing: refused */
        case 3: opened(s, fvapi_fsync_open_file(dir_path, 0600)); break; /* a directory: refused */
        case 4: written(fd_of(s), payload, off, count); i += 2; break;
        case 5: (void)take(fvapi_fsync_sync(fd_of(s))); break;
        case 6: close_slot(s); break;
        case 7: (void)unlink(files[n]); break;
        case 8:
            if (fds[s] >= 0 && writers[w] == NULL) {
                lean_object *r = fvapi_fsync_writer_new((uint32_t)fds[s], paths[n]);
                if (!lean_io_result_is_ok(r)) abort();
                writers[w] = lean_io_result_get_value(r);
                lean_inc(writers[w]);
                lean_dec(r);
                writer_fd[w] = fds[s]; /* owned by the writer now */
                fds[s] = -1;
            }
            break;
        case 9: guarded(w, arg >> 1 & 1 ? 2 : 0, payload, 0, 0); break; /* sync | close */
        case 10: guarded(w, 1, payload, off, count); i += 2; break;
        default: drop_writer(w);
        }
    }
    reset();
    lean_dec(payload);
    return 0;
}
