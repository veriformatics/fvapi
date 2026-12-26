/* Fuzz target "files-actions" (docs/contracts/U4B-native.md B6; .claude/rules/fuzz.md): action sequences over the store's
 * file calls (c/fvapi_store.c) in a private directory, each answer beside what the system tells of the same descriptor +
 * names. Every answer = an IO success holding "Except Nat _". An open that succeeds hands over one new descriptor, close-on-exec;
 * a closed object answers EBADF for good, never a descriptor that took its number; an object dropped open closes once; bytes come
 * in buffers of their exact size; an exclusive call takes no name that stands; no call follows a link; one holder per lock.
 * After each input the process holds the descriptors it began with + the directory is empty, however deep the input went. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
extern lean_obj_res fvapi_files_open_parent(b_lean_obj_arg path);
extern lean_obj_res fvapi_files_open_directory(b_lean_obj_arg directory, b_lean_obj_arg name);
extern lean_obj_res fvapi_files_open_read(b_lean_obj_arg directory, b_lean_obj_arg name);
extern lean_obj_res fvapi_files_open_lock(b_lean_obj_arg directory, b_lean_obj_arg name);
extern lean_obj_res fvapi_files_create(b_lean_obj_arg directory, b_lean_obj_arg name);
extern lean_obj_res fvapi_files_make_directory(b_lean_obj_arg directory, b_lean_obj_arg name);
extern lean_obj_res fvapi_files_stat(b_lean_obj_arg object);
extern lean_obj_res fvapi_files_read(b_lean_obj_arg object, size_t count);
extern lean_obj_res fvapi_files_write(b_lean_obj_arg object, b_lean_obj_arg bytes);
extern lean_obj_res fvapi_files_sync(b_lean_obj_arg object);
extern lean_obj_res fvapi_files_close(b_lean_obj_arg object);
extern lean_obj_res fvapi_files_rename_new(b_lean_obj_arg directory, b_lean_obj_arg source, b_lean_obj_arg target);
extern lean_obj_res fvapi_files_link(b_lean_obj_arg directory, b_lean_obj_arg source, b_lean_obj_arg target);
extern lean_obj_res fvapi_files_unlink(b_lean_obj_arg directory, b_lean_obj_arg name);
extern lean_obj_res fvapi_files_replace(b_lean_obj_arg directory, b_lean_obj_arg source, b_lean_obj_arg target);
extern lean_obj_res fvapi_files_lock(b_lean_obj_arg object);
extern lean_obj_res fvapi_files_random(size_t count);

enum { NAMES = 5, SLOTS = 5, LOW = 64 }; /* LOW = every number the target can reach */
#define MUST(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "files-actions: line %d: %s\n", __LINE__, #condition); \
        abort(); \
    } \
} while (0)

static const char *const words[NAMES] = {"a", "b", "c", "dir", "link"};
static char base[PATH_MAX];
static lean_object *base_path, *names[NAMES];
/* An open object; fd = -1 once its close was called. */
static struct slot {
    lean_object *object;
    int fd;
    bool locked;
} slots[SLOTS];
static bool began[LOW];

static bool is_open(int fd) { return fcntl(fd, F_GETFD) >= 0; }

/* The value of an answer (owned), or NULL + the errno. */
static lean_object *taken(lean_object *io, int *error) {
    MUST(lean_io_result_is_ok(io));
    lean_object *result = lean_io_result_get_value(io);
    MUST(!lean_is_scalar(result) && lean_obj_tag(result) <= 1 && lean_ctor_num_objs(result) == 1);
    lean_object *value = lean_ctor_get(result, 0);
    bool ok = lean_obj_tag(result) == 1;
    lean_inc(value);
    lean_dec(io);
    *error = 0;
    if (ok) return value;
    MUST(lean_is_scalar(value) && lean_unbox(value) > 0 && lean_unbox(value) < 4096);
    *error = (int)lean_unbox(value);
    return NULL;
}

/* 0 | errno of a call that answers a count, the count in *value. */
static int counted(lean_object *io, size_t *value) {
    int error;
    lean_object *number = taken(io, &error);
    MUST(number == NULL || lean_is_scalar(number));
    if (number != NULL && value != NULL) *value = lean_unbox(number);
    return error;
}

static void drop(struct slot *s) {
    if (s->object == NULL) return;
    int fd = s->fd;
    lean_dec(s->object);
    MUST(fd < 0 || !is_open(fd));
    *s = (struct slot){NULL, -1, false};
}

static int opened(struct slot *s, lean_object *io) {
    int error;
    lean_object *pair = taken(io, &error);
    if (pair == NULL) return error;
    MUST(!lean_is_scalar(pair) && lean_ctor_num_objs(pair) == 2);
    int fd = (int)lean_unbox(lean_ctor_get(pair, 0));
    MUST(fd < LOW && (fcntl(fd, F_GETFD) & FD_CLOEXEC) != 0);
    for (unsigned i = 0; i < SLOTS; i++) MUST(slots[i].fd != fd);
    lean_object *object = lean_ctor_get(pair, 1);
    lean_inc(object);
    lean_dec(pair);
    drop(s); /* after the open: the new number is never the one just given back */
    *s = (struct slot){object, fd, false};
    return 0;
}

/* The type bits of a name of the base directory, 0 = nothing there. */
static mode_t kind(unsigned n, struct stat *facts) {
    char path[PATH_MAX + 8];
    MUST(snprintf(path, sizeof(path), "%s/%s", base, words[n]) > 0);
    return lstat(path, facts) == 0 ? facts->st_mode & S_IFMT : 0;
}

/* Empties the directory that the first "size" characters of "path" name. */
static void clear(char path[PATH_MAX], size_t size) {
    for (unsigned n = 0; n < NAMES; n++) {
        int more = snprintf(path + size, PATH_MAX - size, "/%s", words[n]);
        MUST(more > 0 && (size_t)more < PATH_MAX - size);
        if (unlink(path) == 0 || errno == ENOENT) continue;
        clear(path, size + (size_t)more);
        MUST(rmdir(path) == 0);
    }
    path[size] = 0;
}

static void reset(void) {
    for (unsigned i = 0; i < SLOTS; i++) drop(&slots[i]);
    clear(base, strlen(base));
    for (int fd = 0; fd < LOW; fd++) MUST(is_open(fd) == began[fd]);
}

static void finish(void) {
    for (unsigned i = 0; i < SLOTS; i++) drop(&slots[i]);
    for (unsigned n = 0; n < NAMES; n++) lean_dec(names[n]);
    lean_dec(base_path);
    MUST(rmdir(base) == 0);
    lean_finalize_thread(); /* frees the thread heap: LeakSanitizer sees no runtime residue */
}

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc;
    (void)argv;
    lean_initialize_runtime_module();
    lean_initialize_thread();
    return 0;
}

/* At a process's first input: an engine may fork one process per input behind Initialize, and one that ends takes its
 * directory along. */
static void begin(void) {
    const char *place = getenv("TMPDIR");
    int k = snprintf(base, sizeof(base), "%s/files-actions.XXXXXX", place != NULL ? place : "/tmp");
    if (k < 0 || (size_t)k >= sizeof(base) || mkdtemp(base) == NULL) {
        perror("files-actions: private directory");
        abort();
    }
    base_path = lean_mk_string(base);
    for (unsigned n = 0; n < NAMES; n++) names[n] = lean_mk_string(words[n]);
    for (unsigned i = 0; i < SLOTS; i++) slots[i].fd = -1;
    for (int fd = 0; fd < LOW; fd++) began[fd] = is_open(fd); /* what the engine + the replay hold open is theirs */
    atexit(finish);
}

/* Calls on names: through the base directory with every answer beside the names before + after, or through a slot. */
static void named(unsigned op, struct slot *through, unsigned n, unsigned t, struct slot *into) {
    int parent = -1, error;
    lean_object *directory;
    bool own = through == NULL;
    if (own) {
        lean_object *pair = taken(fvapi_files_open_parent(base_path), &error);
        MUST(pair != NULL);
        directory = lean_ctor_get(pair, 1);
        parent = (int)lean_unbox(lean_ctor_get(pair, 0));
        lean_inc(directory);
        lean_dec(pair);
    } else {
        directory = through->object;
        lean_inc(directory); /* an open into the same slot drops it */
    }
    bool gone = !own && through->fd < 0;
    struct stat was, wast, now, nowt;
    mode_t before = kind(n, &was), beforet = kind(t, &wast);
    switch (op) {
    case 0: error = opened(into, fvapi_files_open_directory(directory, names[n])); break;
    case 1: error = opened(into, fvapi_files_open_read(directory, names[n])); break;
    case 2: error = opened(into, fvapi_files_open_lock(directory, names[n])); break;
    case 3: error = opened(into, fvapi_files_create(directory, names[n])); break;
    case 4: error = counted(fvapi_files_make_directory(directory, names[n]), NULL); break;
    case 5: error = counted(fvapi_files_rename_new(directory, names[n], names[t]), NULL); break;
    case 6: error = counted(fvapi_files_link(directory, names[n], names[t]), NULL); break;
    case 7: error = counted(fvapi_files_replace(directory, names[n], names[t]), NULL); break;
    default: error = counted(fvapi_files_unlink(directory, names[n]), NULL);
    }
    mode_t after = kind(n, &now), aftert = kind(t, &nowt);
    if (gone) MUST(error == EBADF);
    if (own) switch (op) {
    case 0: MUST((error == 0) == (before == S_IFDIR)); break;
    case 1: MUST((error == 0) == (before == S_IFREG || before == S_IFDIR)); break; /* reads of it: EISDIR */
    case 2: MUST((error == 0) == (before == S_IFREG)); break;
    case 3: MUST((error == 0) == (before == 0) && (error == 0 || error == EEXIST) && (error != 0 || after == S_IFREG)); break;
    case 4: MUST((error == 0) == (before == 0) && (error == 0 || error == EEXIST) && (error != 0 || after == S_IFDIR)); break;
    case 5: /* a directory below itself has no spelling here */
        MUST((error == 0) == (before != 0 && beforet == 0));
        if (error == 0) MUST(after == 0 && aftert == before && nowt.st_ino == was.st_ino);
        else MUST(after == before && aftert == beforet);
        break;
    case 6:
        MUST(error != 0 || (before != 0 && before != S_IFDIR && beforet == 0 && nowt.st_ino == was.st_ino));
        if (error != 0) MUST(after == before && aftert == beforet && (beforet == 0 || error == EEXIST || before == 0));
        break;
    case 7:
        if (error == 0) MUST(before != 0 && aftert == before && nowt.st_ino == was.st_ino);
        else MUST(after == before && aftert == beforet);
        break;
    default: MUST((error == 0) == (before != 0 && before != S_IFDIR) && (error != 0 || after == 0));
    }
    lean_dec(directory);
    if (own) MUST(!is_open(parent));
}

/* Calls on a slot's own descriptor; a closed one answers EBADF. */
static void held(unsigned op, struct slot *s, b_lean_obj_arg payload, size_t count) {
    if (s->object == NULL) return;
    int fd = s->fd, error;
    struct stat facts;
    bool open = fd >= 0;
    if (open) MUST(fstat(fd, &facts) == 0);
    bool regular = open && S_ISREG(facts.st_mode);
    off_t at = regular ? lseek(fd, 0, SEEK_CUR) : 0;
    if (op == 0) {
        lean_object *told = taken(fvapi_files_stat(s->object), &error);
        if (told != NULL) {
            lean_object *rest = lean_ctor_get(told, 1), *last = lean_ctor_get(rest, 1);
            MUST(open && lean_unbox(lean_ctor_get(told, 0)) == facts.st_mode && lean_unbox(lean_ctor_get(rest, 0)) == facts.st_dev &&
                 lean_unbox(lean_ctor_get(last, 0)) == facts.st_ino && lean_unbox(lean_ctor_get(last, 1)) == (size_t)facts.st_size);
            lean_dec(told);
        }
        MUST(open == (error == 0));
    } else if (op == 1) {
        unsigned char expected[1024];
        MUST(count <= sizeof(expected));
        bool readable = regular && (fcntl(fd, F_GETFL) & O_ACCMODE) != O_WRONLY;
        ssize_t some = readable ? pread(fd, expected, count, at) : -1;
        lean_object *bytes = taken(fvapi_files_read(s->object, count), &error);
        MUST((bytes != NULL) == (some >= 0));
        if (bytes != NULL) {
            MUST(lean_sarray_size(bytes) == (size_t)some && lean_sarray_capacity(bytes) == (size_t)some &&
                 memcmp(lean_sarray_cptr(bytes), expected, (size_t)some) == 0 && lseek(fd, 0, SEEK_CUR) == at + some);
            lean_dec(bytes);
        }
    } else if (op == 2) {
        size_t wrote = 0, size = lean_sarray_size(payload);
        error = counted(fvapi_files_write(s->object, payload), &wrote);
        if (error == 0) MUST(open && wrote <= size && (!regular || lseek(fd, 0, SEEK_CUR) == at + (off_t)wrote));
        bool writable = regular && (fcntl(fd, F_GETFL) & O_ACCMODE) != O_RDONLY;
        MUST(!writable || error == 0);
    } else if (op == 3) {
        error = counted(fvapi_files_sync(s->object), NULL);
        MUST(open == (error == 0));
    } else if (op == 4) {
        error = counted(fvapi_files_lock(s->object), NULL);
        bool taken_by_other = false;
        for (unsigned i = 0; i < SLOTS && open; i++) {
            struct stat other;
            if (&slots[i] != s && slots[i].locked && fstat(slots[i].fd, &other) == 0)
                taken_by_other |= other.st_ino == facts.st_ino && other.st_dev == facts.st_dev;
        }
        MUST(open ? error == (taken_by_other ? EWOULDBLOCK : 0) : error == EBADF);
        s->locked |= error == 0;
    } else {
        error = counted(fvapi_files_close(s->object), NULL);
        MUST(open ? error == 0 && !is_open(fd) : error == EBADF);
        s->fd = -1;
        s->locked = false;
        return;
    }
    if (!open) MUST(error == EBADF);
}

/* Three bytes per action: call, slot (bit 7: a name call goes through the slot in bits 4-6), names or a count. */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    static bool started;
    if (!started) begin();
    started = true;
    lean_object *payload = lean_alloc_sarray(1, size, size);
    memcpy(lean_sarray_cptr(payload), data, size);
    for (size_t i = 0; i + 2 < size && i < 3 * 400; i += 3) {
        unsigned op = data[i] % 18, n = data[i + 2] % NAMES, t = data[i + 2] / NAMES % NAMES;
        struct slot *s = &slots[data[i + 1] % 16 % SLOTS], *through = &slots[(data[i + 1] >> 4) % 8 % SLOTS];
        if (s == through) s = &slots[(data[i + 1] % 16 + 1) % SLOTS]; /* the call holds its directory */
        if (op < 9) named(op, (data[i + 1] & 0x80) != 0 && through->object != NULL ? through : NULL, n, t, s);
        else if (op < 15) held(op - 9, s, payload, (size_t)data[i + 2] * 4);
        else if (op == 15) drop(s);
        else if (op == 16) {
            int error;
            lean_object *bytes = taken(fvapi_files_random(data[i + 2]), &error);
            MUST(bytes != NULL && lean_sarray_size(bytes) == data[i + 2] && lean_sarray_capacity(bytes) == data[i + 2]);
            lean_dec(bytes);
        } else {
            char path[PATH_MAX + 8];
            MUST(snprintf(path, sizeof(path), "%s/%s", base, words[n]) > 0);
            MUST(symlink(words[t], path) == 0 || errno == EEXIST);
        }
        for (unsigned a = 0; a < SLOTS; a++) MUST(slots[a].fd < 0 || is_open(slots[a].fd));
    }
    reset();
    lean_dec(payload);
    return 0;
}
