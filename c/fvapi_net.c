#define _GNU_SOURCE
#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>
#include <lean/lean.h>

/* What the service asks of the system beyond files (docs/contracts/U7-server.md D). One system call
   a function where a decision hangs on it; every wait, repetition + deadline = Fvapi/Sys/Net.lean.
   A result = `Except Nat a`, the error an errno. */

static lean_obj_res fvapi_net_result(unsigned tag, lean_obj_arg value) {
    lean_object *result = lean_alloc_ctor(tag, 1, 0);
    lean_ctor_set(result, 0, value);
    return lean_io_result_mk_ok(result);
}

static lean_obj_res fvapi_net_failed(int error) {
    return fvapi_net_result(0, lean_box((size_t)error));
}

static lean_obj_res fvapi_net_number(size_t value) {
    return fvapi_net_result(1, lean_usize_to_nat(value));
}

/* Loopback alone: no other address can be asked for. */
LEAN_EXPORT lean_obj_res fvapi_net_listen(uint16_t port, uint32_t backlog) {
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
    if (fd < 0)
        return fvapi_net_failed(errno);
    int one = 1;
    struct sockaddr_in address = {.sin_family = AF_INET, .sin_port = htons(port),
                                  .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) != 0 ||
        bind(fd, (struct sockaddr *)&address, sizeof address) != 0 ||
        listen(fd, (int)backlog) != 0) {
        int error = errno;
        (void)close(fd);
        return fvapi_net_failed(error);
    }
    return fvapi_net_number((size_t)fd);
}

LEAN_EXPORT lean_obj_res fvapi_net_port(uint32_t fd) {
    struct sockaddr_in address = {0};
    socklen_t size = sizeof address;
    if (getsockname((int)fd, (struct sockaddr *)&address, &size) != 0)
        return fvapi_net_failed(errno);
    return fvapi_net_number(ntohs(address.sin_port));
}

/* TCP_NODELAY: the end of a long reply would wait for the peer's delayed acknowledgement. */
LEAN_EXPORT lean_obj_res fvapi_net_accept(uint32_t listener) {
    int fd = accept4((int)listener, NULL, NULL, SOCK_NONBLOCK | SOCK_CLOEXEC);
    if (fd < 0)
        return fvapi_net_failed(errno);
    int one = 1;
    (void)setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &one, sizeof one);
    return fvapi_net_number((size_t)fd);
}

/* 1 = the first can go on or has failed, 2 = the second is raised, 3 = both, 0 = the time is up.
   A negative descriptor is passed over. */
LEAN_EXPORT lean_obj_res fvapi_net_poll(int32_t fd, uint8_t writes, int32_t stop,
                                        uint32_t milliseconds) {
    struct pollfd waits[2] = {{.fd = fd, .events = writes ? POLLOUT : POLLIN},
                              {.fd = stop, .events = POLLIN}};
    if (poll(waits, 2, (int)milliseconds) < 0)
        return fvapi_net_failed(errno);
    return fvapi_net_number((waits[0].revents != 0) | (size_t)(waits[1].revents != 0) << 1);
}

/* No bytes = the peer has shut its side. The buffer is the thread's: a connection that waits holds
   none. Every piece has the same capacity: the allocator keeps a page of memory for each size class
   that a thread has used, and what a call brings has any size. */
LEAN_EXPORT lean_obj_res fvapi_net_receive(uint32_t fd, uint32_t most) {
    uint8_t piece[65536];
    size_t room = most < sizeof piece ? most : sizeof piece;
    ssize_t size = recv((int)fd, piece, room, MSG_DONTWAIT);
    if (size < 0)
        return fvapi_net_failed(errno);
    lean_object *bytes = lean_alloc_sarray(1, (size_t)size, sizeof piece);
    memcpy(lean_sarray_cptr(bytes), piece, (size_t)size);
    return fvapi_net_result(1, bytes);
}

LEAN_EXPORT lean_obj_res fvapi_net_send(uint32_t fd, b_lean_obj_arg bytes, size_t offset) {
    size_t size = lean_sarray_size(bytes);
    if (offset > size)
        return fvapi_net_failed(EINVAL);
    ssize_t sent = send((int)fd, lean_sarray_cptr(bytes) + offset, size - offset,
                        MSG_NOSIGNAL | MSG_DONTWAIT);
    return sent < 0 ? fvapi_net_failed(errno) : fvapi_net_number((size_t)sent);
}

/* The write side alone. */
LEAN_EXPORT lean_obj_res fvapi_net_shut(uint32_t fd) {
    return shutdown((int)fd, SHUT_WR) != 0 ? fvapi_net_failed(errno) : fvapi_net_number(0);
}

LEAN_EXPORT lean_obj_res fvapi_net_close(uint32_t fd) {
    return close((int)fd) != 0 ? fvapi_net_failed(errno) : fvapi_net_number(0);
}

/* A handler for the whole process, not a mask: the runtime's threads are there before main. What is
   raised stays raised: nobody reads the counter. */
static volatile sig_atomic_t fvapi_net_stop = -1;

static void fvapi_net_on_signal(int number) {
    (void)number;
    int saved = errno;
    uint64_t one = 1;
    ssize_t written = write((int)fvapi_net_stop, &one, sizeof one);
    (void)written;
    errno = saved;
}

LEAN_EXPORT lean_obj_res fvapi_net_signals(void) {
    if (fvapi_net_stop < 0) {
        int fd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
        if (fd < 0)
            return fvapi_net_failed(errno);
        fvapi_net_stop = fd;
    }
    struct sigaction action = {.sa_handler = fvapi_net_on_signal, .sa_flags = SA_RESTART};
    (void)sigemptyset(&action.sa_mask);
    if (sigaction(SIGTERM, &action, NULL) != 0 || sigaction(SIGINT, &action, NULL) != 0)
        return fvapi_net_failed(errno);
    return fvapi_net_number((size_t)fvapi_net_stop);
}

static pid_t fvapi_net_owner;

/* The end comes here: behind its handlers `exit` flushes every stream, + waits for one that a thread
   reads from (glibc 2.43); the service reads its workers' all the time. */
static void fvapi_net_on_exit(int status, void *left) {
    if (left != NULL && getpid() == fvapi_net_owner) /* a child has the handler too */
        (void)unlink(left);
    _exit(status);
}

/* Once a process; no path = no file. */
LEAN_EXPORT lean_obj_res fvapi_net_forget(b_lean_obj_arg path) {
    const char *name = lean_string_cstr(path);
    char *left = *name == '\0' ? NULL : strdup(name);
    fvapi_net_owner = getpid();
    if ((*name != '\0' && left == NULL) || on_exit(fvapi_net_on_exit, left) != 0)
        return fvapi_net_failed(ENOMEM);
    return fvapi_net_number(0);
}

/* At once, + no handler runs. */
LEAN_EXPORT lean_obj_res fvapi_net_exit(uint8_t code) {
    _exit(code);
}

/* sd_notify(3)'s protocol: one datagram to the supervisor's socket; `@` = an abstract name. */
LEAN_EXPORT lean_obj_res fvapi_net_notify(b_lean_obj_arg path, b_lean_obj_arg text) {
    struct sockaddr_un address = {.sun_family = AF_UNIX};
    size_t length = lean_string_size(path) - 1;
    if (length == 0 || length >= sizeof address.sun_path)
        return fvapi_net_failed(EINVAL);
    memcpy(address.sun_path, lean_string_cstr(path), length);
    if (address.sun_path[0] == '@')
        address.sun_path[0] = 0;
    int fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    if (fd < 0)
        return fvapi_net_failed(errno);
    ssize_t sent = sendto(fd, lean_string_cstr(text), lean_string_size(text) - 1,
                          MSG_NOSIGNAL | MSG_DONTWAIT, (struct sockaddr *)&address,
                          (socklen_t)(offsetof(struct sockaddr_un, sun_path) + length));
    int error = errno;
    (void)close(fd);
    return sent < 0 ? fvapi_net_failed(error) : fvapi_net_number((size_t)sent);
}
