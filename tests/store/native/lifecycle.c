#include "../../../c/fvapi_store.c"
#include "../../../c/fvapi_fixture.c"
#include <stdbool.h>
#include <sys/wait.h>

/* The store's file calls over real Lean objects, all of it under ASan + UBSan + LeakSanitizer: one owned object per
 * open that succeeds, a close that waits for the call under way, one close per descriptor, a closed object that
 * never touches a descriptor of its old number, buffers of their exact size. */

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

#define CHECK(condition, message) do { \
    if (!(condition)) { \
        fprintf(stderr, "store lifecycle: %s\n", message); \
        exit(1); \
    } \
} while (0)

/* An IO success holding Except Nat _: its value (owned), or NULL + the errno. */
static lean_object *taken(lean_object *io, int *error) {
    CHECK(lean_io_result_is_ok(io), "unexpected IO exception");
    lean_object *result = lean_io_result_get_value(io);
    CHECK(!lean_is_scalar(result) && lean_obj_tag(result) <= 1 && lean_ctor_num_objs(result) == 1, "answer shape");
    bool ok = lean_obj_tag(result) == 1;
    lean_object *value = lean_ctor_get(result, 0);
    lean_inc(value);
    lean_dec(io);
    *error = 0;
    if (ok) return value;
    CHECK(lean_is_scalar(value) && lean_unbox(value) != 0, "errno shape");
    *error = (int)lean_unbox(value);
    return NULL;
}

static size_t number(lean_object *io, const char *what) {
    int error;
    lean_object *value = taken(io, &error);
    CHECK(value != NULL && lean_is_scalar(value), what);
    return lean_unbox(value);
}

/* An IO success holding a UInt32: the errno a fixture call met, 0 = done. */
static uint32_t errno_of(lean_object *io, const char *what) {
    CHECK(lean_io_result_is_ok(io), what);
    uint32_t error = lean_unbox_uint32(lean_io_result_get_value(io));
    lean_dec(io);
    return error;
}

static void refused(lean_object *io, int expected, const char *what) {
    int error;
    CHECK(taken(io, &error) == NULL && error == expected, what);
}

/* The object of an open that succeeded; its descriptor's number in *fd. */
static lean_object *owner(lean_object *io, int *fd, const char *what) {
    int error;
    lean_object *pair = taken(io, &error);
    CHECK(pair != NULL, what);
    lean_object *object = lean_ctor_get(pair, 1);
    *fd = (int)lean_unbox(lean_ctor_get(pair, 0));
    lean_inc(object);
    lean_dec(pair);
    fvapi_file *file = lean_get_external_data(object);
    CHECK(file->fd == *fd && (fcntl(*fd, F_GETFD) & FD_CLOEXEC) != 0, "an open without its owner or close-on-exec");
    return object;
}

static lean_object *array(const void *data, size_t size) {
    lean_object *bytes = lean_alloc_sarray(1, size, size);
    if (size != 0) memcpy(lean_sarray_cptr(bytes), data, size);
    return bytes;
}

/* The bytes of a read or of getrandom: the length asked about, the capacity of that length alone. */
static void holds(lean_object *io, const void *data, size_t size, const char *what) {
    int error;
    lean_object *bytes = taken(io, &error);
    CHECK(bytes != NULL && lean_sarray_size(bytes) == size && lean_sarray_capacity(bytes) == size &&
          (data == NULL || memcmp(lean_sarray_cptr(bytes), data, size) == 0), what);
    lean_dec(bytes);
}

static bool is_open(int fd) { return fcntl(fd, F_GETFD) >= 0; }

/* fd names another file from here on. */
static void reopen_at(int fd) {
    int other = open("/dev/null", O_RDWR | O_CLOEXEC);
    CHECK(other >= 0, "replacement open");
    if (other != fd) CHECK(dup2(other, fd) == fd && close(other) == 0, "replacement dup2");
}

typedef struct {
    lean_object *object;
    pthread_mutex_t status;
    pthread_cond_t changed;
    bool started;
    size_t closed;
} close_job;

static void *close_task(void *data) {
    close_job *job = data;
    lean_initialize_thread();
    CHECK(pthread_mutex_lock(&job->status) == 0, "status lock");
    job->started = true;
    CHECK(pthread_cond_signal(&job->changed) == 0 && pthread_mutex_unlock(&job->status) == 0, "status signal");
    job->closed = 1 + number(fvapi_files_close(job->object), "concurrent close");
    lean_finalize_thread();
    return NULL;
}

/* A close under way in another thread waits for the call that holds the descriptor. */
static void concurrent(b_lean_obj_arg object, int fd) {
    lean_mark_mt(object);
    close_job job = {object, PTHREAD_MUTEX_INITIALIZER, PTHREAD_COND_INITIALIZER, false, 0};
    fvapi_file *file = fvapi_file_enter(object);
    pthread_t thread;
    CHECK(pthread_create(&thread, NULL, close_task, &job) == 0 && pthread_mutex_lock(&job.status) == 0, "thread");
    while (!job.started) CHECK(pthread_cond_wait(&job.changed, &job.status) == 0, "wait");
    CHECK(pthread_mutex_unlock(&job.status) == 0, "status unlock");
    (void)usleep(20000);
    CHECK(file->fd == fd && is_open(fd) && write(fd, "guarded", 7) == 7, "a close took the descriptor of a call under way");
    fvapi_file_leave(file);
    CHECK(pthread_join(thread, NULL) == 0 && job.closed == 1 && file->fd == -1 && !is_open(fd), "concurrent close");
    CHECK(pthread_mutex_destroy(&job.status) == 0 && pthread_cond_destroy(&job.changed) == 0, "destroy");
}

static void files(const char *workspace) {
    lean_object *base = lean_mk_string(workspace), *root = lean_mk_string("root"), *a = lean_mk_string("a");
    lean_object *b = lean_mk_string("b"), *c = lean_mk_string("c"), *lane = lean_mk_string("lane");
    lean_object *absent = lean_mk_string("absent"), *hold = lean_mk_string("LOCK");
    int parent_fd, fd, other, error;

    refused(fvapi_files_open_parent(absent), ENOENT, "parent absent");
    lean_object *parent = owner(fvapi_files_open_parent(base), &parent_fd, "parent");
    CHECK(number(fvapi_files_make_directory(parent, root), "mkdir") == 0, "mkdir's answer");
    refused(fvapi_files_make_directory(parent, root), EEXIST, "mkdir twice");
    lean_object *directory = owner(fvapi_files_open_directory(parent, root), &fd, "root");
    struct stat facts;
    CHECK(fstat(fd, &facts) == 0 && S_ISDIR(facts.st_mode) && (facts.st_mode & 0777) == 0700, "root's mode");
    lean_inc(parent);
    lean_dec(parent);
    CHECK(is_open(parent_fd), "a reference that is not the last closed the descriptor");
    lean_dec(parent);
    CHECK(!is_open(parent_fd) && is_open(fd), "the last reference left the descriptor open");

    /* A file: created alone, written, synced, told. */
    lean_object *file = owner(fvapi_files_create(directory, a), &fd, "create");
    CHECK((fcntl(fd, F_GETFL) & O_ACCMODE) == O_WRONLY, "create's mode");
    refused(fvapi_files_create(directory, a), EEXIST, "create twice");
    uint8_t some[] = {0, 1, 10, 127, 255};
    lean_object *bytes = array(some, sizeof(some)), *none = array(NULL, 0);
    CHECK(number(fvapi_files_write(file, none), "empty write") == 0, "empty write's count");
    CHECK(number(fvapi_files_write(file, bytes), "write") == sizeof(some), "write's count");
    CHECK(number(fvapi_files_sync(file), "sync") == 0, "sync's answer");
    refused(fvapi_files_read(file, 4), EBADF, "read of a write-only descriptor");
    CHECK(fstat(fd, &facts) == 0 && (facts.st_mode & 0777) == 0600, "file mode");
    lean_object *told = taken(fvapi_files_stat(file), &error);
    CHECK(told != NULL, "stat");
    lean_object *rest = lean_ctor_get(told, 1), *last = lean_ctor_get(rest, 1);
    CHECK(lean_unbox(lean_ctor_get(told, 0)) == facts.st_mode && lean_unbox(lean_ctor_get(rest, 0)) == facts.st_dev &&
          lean_unbox(lean_ctor_get(last, 0)) == facts.st_ino && lean_unbox(lean_ctor_get(last, 1)) == sizeof(some),
          "stat's facts");
    lean_dec(told);

    /* Closed by its call; the number then belongs to another file. */
    CHECK(number(fvapi_files_close(file), "close") == 0 && !is_open(fd), "close left the descriptor");
    reopen_at(fd);
    refused(fvapi_files_close(file), EBADF, "a second close");
    refused(fvapi_files_write(file, bytes), EBADF, "a write after close");
    refused(fvapi_files_stat(file), EBADF, "stat after close");
    refused(fvapi_files_sync(file), EBADF, "sync after close");
    refused(fvapi_files_lock(file), EBADF, "lock after close");
    lean_dec(file);
    CHECK(is_open(fd) && close(fd) == 0, "a closed owner touched a descriptor of its old number");

    /* Reads: buffers of the size read. */
    file = owner(fvapi_files_open_read(directory, a), &fd, "open for reading");
    CHECK((fcntl(fd, F_GETFL) & O_ACCMODE) == O_RDONLY, "read's mode");
    holds(fvapi_files_read(file, 0), some, 0, "an empty read");
    holds(fvapi_files_read(file, 2), some, 2, "a whole read");
    holds(fvapi_files_read(file, 4096), some + 2, 3, "a short read");
    holds(fvapi_files_read(file, 4096), some, 0, "the end");
    refused(fvapi_files_write(file, bytes), EBADF, "write of a read-only descriptor");
    refused(fvapi_files_open_read(directory, absent), ENOENT, "read of nothing");
    refused(fvapi_files_open_directory(directory, a), ENOTDIR, "a file as directory");

    /* Names. */
    CHECK(number(fvapi_files_link(directory, a, b), "link") == 0, "link's answer");
    refused(fvapi_files_link(directory, a, b), EEXIST, "link onto a name");
    refused(fvapi_files_rename_new(directory, a, b), EEXIST, "exclusive rename onto a name");
    CHECK(number(fvapi_files_rename_new(directory, b, c), "exclusive rename") == 0, "rename's answer");
    CHECK(number(fvapi_files_replace(directory, c, b), "replace") == 0, "replace's answer");
    lean_dec(owner(fvapi_files_create(directory, c), &other, "a second file"));
    CHECK(number(fvapi_files_replace(directory, c, b), "replace onto a name") == 0, "replace's answer");
    refused(fvapi_files_replace(directory, c, b), ENOENT, "replace of nothing");
    CHECK(number(fvapi_files_unlink(directory, b), "unlink") == 0, "unlink's answer");
    refused(fvapi_files_unlink(directory, b), ENOENT, "unlink of nothing");

    /* The last component is never followed. */
    char path[4096];
    CHECK(snprintf(path, sizeof(path), "%s/root/lane", workspace) > 0, "path");
    lean_object *place = lean_mk_string(path), *target = lean_mk_string("a");
    CHECK(errno_of(fvapi_fixture_symlink(target, place), "symlink") == 0, "symlink's answer");
    CHECK(errno_of(fvapi_fixture_symlink(target, place), "symlink onto a name") == EEXIST, "its errno");
    refused(fvapi_files_open_read(directory, lane), ELOOP, "read through a link");
    refused(fvapi_files_open_lock(directory, lane), ELOOP, "lock through a link");
    refused(fvapi_files_create(directory, lane), EEXIST, "create through a link");
    CHECK(number(fvapi_files_unlink(directory, lane), "unlink of a link") == 0, "unlink's answer");

    /* One holder of the lock; it goes with the holder's one close. */
    int first_fd, second_fd;
    lean_dec(owner(fvapi_files_create(directory, hold), &other, "LOCK"));
    lean_object *first = owner(fvapi_files_open_lock(directory, hold), &first_fd, "lock file");
    lean_object *second = owner(fvapi_files_open_lock(directory, hold), &second_fd, "lock file again");
    CHECK((fcntl(first_fd, F_GETFL) & O_ACCMODE) == O_RDWR, "lock's mode");
    CHECK(number(fvapi_files_lock(first), "lock") == 0, "lock's answer");
    refused(fvapi_files_lock(second), EWOULDBLOCK, "two holders");
    lean_dec(first);
    CHECK(number(fvapi_files_lock(second), "lock after its holder") == 0, "lock's answer");
    lean_dec(second);
    CHECK(!is_open(first_fd) && !is_open(second_fd), "the lock's descriptors");

    lean_dec(file);
    file = owner(fvapi_files_open_lock(directory, a), &fd, "a file for two threads");
    concurrent(file, fd);
    reopen_at(fd);
    lean_dec(file);
    CHECK(is_open(fd) && close(fd) == 0, "a closed owner's finalizer closed a descriptor of its old number");

    holds(fvapi_files_random(16), NULL, 16, "random");
    holds(fvapi_files_random(0), NULL, 0, "no random");
    CHECK(number(fvapi_files_unlink(directory, a), "unlink") == 0 &&
          number(fvapi_files_unlink(directory, hold), "unlink") == 0, "the directory's names");
    lean_dec(directory);
    lean_object *strings[] = {base, root, a, b, c, lane, absent, hold, place, target, bytes, none};
    for (size_t i = 0; i < sizeof(strings) / sizeof(*strings); i++) lean_dec(strings[i]);
    CHECK(snprintf(path, sizeof(path), "%s/root", workspace) > 0 && rmdir(path) == 0, "a name was left");
}

/* The test driver's own calls. */
static void fixture(const char *workspace) {
    char path[4096], longest[4096];
    memset(longest, 'x', sizeof(longest) - 1);
    longest[sizeof(longest) - 1] = 0;
    CHECK(snprintf(path, sizeof(path), "%s/link", workspace) > 0, "path");
    lean_object *place = lean_mk_string(path), *target = lean_mk_string(longest);
    lean_object *io = fvapi_fixture_readlink(place);
    CHECK(!lean_io_result_is_ok(io), "readlink of nothing");
    lean_dec(io);
    CHECK(errno_of(fvapi_fixture_symlink(target, place), "the longest link") == 0, "its answer");
    io = fvapi_fixture_readlink(place);
    CHECK(lean_io_result_is_ok(io), "readlink");
    lean_object *bytes = lean_io_result_get_value(io);
    CHECK(lean_sarray_size(bytes) == 4095 && memcmp(lean_sarray_cptr(bytes), longest, 4095) == 0, "the longest target");
    lean_dec(io);
    lean_dec(place);
    lean_dec(target);
    CHECK(unlink(path) == 0, "the link");
    fflush(NULL);
    pid_t child = fork();
    if (child == 0) {
        (void)fvapi_fixture_kill();
        _exit(0);
    }
    int status;
    CHECK(child > 0 && waitpid(child, &status, 0) == child && WIFSIGNALED(status) && WTERMSIG(status) == SIGKILL, "kill");
}

int main(int argc, char **argv) {
    lean_initialize_runtime_module();
    CHECK(argc == 2 && mkdir(argv[1], 0700) == 0, "workspace");
    mode_t mask = umask(0);
    files(argv[1]);
    fixture(argv[1]);
    umask(mask);
    CHECK(rmdir(argv[1]) == 0, "workspace left");
    puts("store lifecycle: owner, one close, reused number, guard, exact buffers, names, lock, links PASS");
    return 0;
}
