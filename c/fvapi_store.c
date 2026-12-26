#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>
#include <lean/lean.h>

/* One libc call per function (tables Syscalls-v1 S00-S16), its errno read at once. Paths, bounds,
 * retries + what an errno means = Lean (Fvapi/Store). */

/* An owned descriptor: closed once, by its call or by the finalizer. The guard keeps a close out of
 * a call under way. */
typedef struct {
    pthread_mutex_t guard;
    int fd; /* -1 = closed */
} fvapi_file;

static void fvapi_file_check(int result) {
    if (result != 0) {
        lean_internal_panic("fvapi store: file guard failed");
        abort();
    }
}

static fvapi_file *fvapi_file_enter(b_lean_obj_arg object) {
    fvapi_file *file = lean_get_external_data(object);
    fvapi_file_check(pthread_mutex_lock(&file->guard));
    return file;
}

static void fvapi_file_leave(fvapi_file *file) {
    fvapi_file_check(pthread_mutex_unlock(&file->guard));
}

static void fvapi_file_free(fvapi_file *file) {
    fvapi_file_check(pthread_mutex_destroy(&file->guard));
    free(file);
}

static void fvapi_file_finalize(void *data) {
    fvapi_file *file = data;
    if (file->fd >= 0)
        (void)close(file->fd);
    fvapi_file_free(file);
}

static void fvapi_file_foreach(void *data, b_lean_obj_arg visitor) {
    (void)data;
    (void)visitor;
}

static lean_external_class *fvapi_file_class;
static pthread_once_t fvapi_file_once = PTHREAD_ONCE_INIT;

static void fvapi_file_register(void) {
    fvapi_file_class = lean_register_external_class(fvapi_file_finalize, fvapi_file_foreach);
}

/* Except Nat: 0 = errno, 1 = a value. */
static lean_obj_res fvapi_answer(unsigned tag, lean_object *value) {
    lean_object *result = lean_alloc_ctor(tag, 1, 0);
    lean_ctor_set(result, 0, value);
    return lean_io_result_mk_ok(result);
}

static lean_obj_res fvapi_errno(int error) {
    return fvapi_answer(0, lean_unsigned_to_nat((unsigned)error));
}

static lean_obj_res fvapi_count(ssize_t value, int error) {
    return value < 0 ? fvapi_errno(error) : fvapi_answer(1, lean_usize_to_nat((size_t)value));
}

static lean_object *fvapi_pair(lean_object *first, lean_object *second) {
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, first);
    lean_ctor_set(pair, 1, second);
    return pair;
}

/* The owner comes before the call: an open that succeeds never lacks one. */
static fvapi_file *fvapi_file_new(void) {
    fvapi_file_check(pthread_once(&fvapi_file_once, fvapi_file_register));
    fvapi_file *file = malloc(sizeof(*file));
    if (file == NULL) {
        lean_internal_panic("fvapi store: file allocation failed");
        abort();
    }
    file->fd = -1;
    fvapi_file_check(pthread_mutex_init(&file->guard, NULL));
    return file;
}

static lean_obj_res fvapi_opened(fvapi_file *file, int fd, int error) {
    if (fd < 0) {
        fvapi_file_free(file);
        return fvapi_errno(error);
    }
    file->fd = fd;
    return fvapi_answer(1, fvapi_pair(lean_usize_to_nat((size_t)fd),
                                      lean_alloc_external(fvapi_file_class, file)));
}

/* What a call filled, in a buffer of its exact size. */
static lean_obj_res fvapi_filled(lean_object *bytes, size_t count, ssize_t value, int error) {
    if (value < 0) {
        lean_dec_ref(bytes);
        return fvapi_errno(error);
    }
    size_t size = (size_t)value;
    if (size == count) {
        lean_sarray_set_size(bytes, size);
        return fvapi_answer(1, bytes);
    }
    lean_object *exact = lean_alloc_sarray(1, size, size);
    if (size != 0)
        memcpy(lean_sarray_cptr(exact), lean_sarray_cptr(bytes), size);
    lean_dec_ref(bytes);
    return fvapi_answer(1, exact);
}

LEAN_EXPORT lean_obj_res fvapi_files_open_parent(b_lean_obj_arg path) {
    fvapi_file *file = fvapi_file_new();
    int fd = open(lean_string_cstr(path), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    return fvapi_opened(file, fd, errno);
}

static lean_obj_res fvapi_open_at(b_lean_obj_arg directory, b_lean_obj_arg name, int flags) {
    fvapi_file *file = fvapi_file_new();
    fvapi_file *parent = fvapi_file_enter(directory);
    int fd = openat(parent->fd, lean_string_cstr(name), flags | O_CLOEXEC | O_NOFOLLOW, 0600);
    int error = errno;
    fvapi_file_leave(parent);
    return fvapi_opened(file, fd, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_open_directory(b_lean_obj_arg directory, b_lean_obj_arg name) {
    return fvapi_open_at(directory, name, O_RDONLY | O_DIRECTORY);
}

LEAN_EXPORT lean_obj_res fvapi_files_open_read(b_lean_obj_arg directory, b_lean_obj_arg name) {
    return fvapi_open_at(directory, name, O_RDONLY | O_NONBLOCK);
}

LEAN_EXPORT lean_obj_res fvapi_files_open_lock(b_lean_obj_arg directory, b_lean_obj_arg name) {
    return fvapi_open_at(directory, name, O_RDWR | O_NONBLOCK);
}

LEAN_EXPORT lean_obj_res fvapi_files_create(b_lean_obj_arg directory, b_lean_obj_arg name) {
    return fvapi_open_at(directory, name, O_WRONLY | O_CREAT | O_EXCL);
}

LEAN_EXPORT lean_obj_res fvapi_files_make_directory(b_lean_obj_arg directory, b_lean_obj_arg name) {
    fvapi_file *parent = fvapi_file_enter(directory);
    int value = mkdirat(parent->fd, lean_string_cstr(name), 0700);
    int error = errno;
    fvapi_file_leave(parent);
    return fvapi_count(value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_stat(b_lean_obj_arg object) {
    struct stat facts;
    fvapi_file *file = fvapi_file_enter(object);
    int value = fstat(file->fd, &facts);
    int error = errno;
    fvapi_file_leave(file);
    if (value < 0)
        return fvapi_errno(error);
    return fvapi_answer(1, fvapi_pair(lean_uint64_to_nat((uint64_t)facts.st_mode),
        fvapi_pair(lean_uint64_to_nat((uint64_t)facts.st_dev),
        fvapi_pair(lean_uint64_to_nat((uint64_t)facts.st_ino),
                   lean_uint64_to_nat((uint64_t)facts.st_size)))));
}

LEAN_EXPORT lean_obj_res fvapi_files_read(b_lean_obj_arg object, size_t count) {
    lean_object *bytes = lean_alloc_sarray(1, 0, count);
    fvapi_file *file = fvapi_file_enter(object);
    ssize_t value = read(file->fd, lean_sarray_cptr(bytes), count);
    int error = errno;
    fvapi_file_leave(file);
    return fvapi_filled(bytes, count, value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_write(b_lean_obj_arg object, b_lean_obj_arg bytes) {
    fvapi_file *file = fvapi_file_enter(object);
    ssize_t value = write(file->fd, lean_sarray_cptr(bytes), lean_sarray_size(bytes));
    int error = errno;
    fvapi_file_leave(file);
    return fvapi_count(value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_sync(b_lean_obj_arg object) {
    fvapi_file *file = fvapi_file_enter(object);
    int value = fsync(file->fd);
    int error = errno;
    fvapi_file_leave(file);
    return fvapi_count(value, error);
}

/* Closed before the one attempt, whatever it answers: Linux gives the number back on EINTR too. */
LEAN_EXPORT lean_obj_res fvapi_files_close(b_lean_obj_arg object) {
    fvapi_file *file = fvapi_file_enter(object);
    int fd = file->fd;
    file->fd = -1;
    int value = close(fd);
    int error = errno;
    fvapi_file_leave(file);
    return fvapi_count(value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_rename_new(b_lean_obj_arg directory, b_lean_obj_arg source,
                                                b_lean_obj_arg target) {
    fvapi_file *parent = fvapi_file_enter(directory);
    /* The toolchain's glibc may lack the wrapper (2.28). */
    long value = syscall(SYS_renameat2, parent->fd, lean_string_cstr(source), parent->fd,
                         lean_string_cstr(target), RENAME_NOREPLACE);
    int error = errno;
    fvapi_file_leave(parent);
    return fvapi_count((ssize_t)value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_link(b_lean_obj_arg directory, b_lean_obj_arg source,
                                          b_lean_obj_arg target) {
    fvapi_file *parent = fvapi_file_enter(directory);
    int value = linkat(parent->fd, lean_string_cstr(source), parent->fd,
                       lean_string_cstr(target), 0);
    int error = errno;
    fvapi_file_leave(parent);
    return fvapi_count(value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_unlink(b_lean_obj_arg directory, b_lean_obj_arg name) {
    fvapi_file *parent = fvapi_file_enter(directory);
    int value = unlinkat(parent->fd, lean_string_cstr(name), 0);
    int error = errno;
    fvapi_file_leave(parent);
    return fvapi_count(value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_replace(b_lean_obj_arg directory, b_lean_obj_arg source,
                                             b_lean_obj_arg target) {
    fvapi_file *parent = fvapi_file_enter(directory);
    int value = renameat(parent->fd, lean_string_cstr(source), parent->fd,
                         lean_string_cstr(target));
    int error = errno;
    fvapi_file_leave(parent);
    return fvapi_count(value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_lock(b_lean_obj_arg object) {
    fvapi_file *file = fvapi_file_enter(object);
    int value = flock(file->fd, LOCK_EX | LOCK_NB);
    int error = errno;
    fvapi_file_leave(file);
    return fvapi_count(value, error);
}

LEAN_EXPORT lean_obj_res fvapi_files_random(size_t count) {
    lean_object *bytes = lean_alloc_sarray(1, 0, count);
    ssize_t value = getrandom(lean_sarray_cptr(bytes), count, 0);
    return fvapi_filled(bytes, count, value, errno);
}
