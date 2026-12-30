/* Fuzz target "net-actions" (docs/contracts/U7-server.md D, F; .claude/rules/fuzz.md): action sequences over the service's
 * socket calls (c/fvapi_net.c), the far ends plain sockets of this harness. What a connection gives = the beginning of what went
 * into its other end, in order, in a buffer of the right size; its end is told behind all of it alone; every answer = an IO success
 * holding "Except Nat _"; an accepted descriptor never blocks + closes at an exec; each number is given back once. After each input
 * the process holds the descriptors it began with. Threads + signals: tests/serve/net.c. */
#define _GNU_SOURCE
#include <lean/lean.h>
#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <poll.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/eventfd.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <unistd.h>

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern lean_obj_res fvapi_net_listen(uint16_t port, uint32_t backlog);
extern lean_obj_res fvapi_net_port(uint32_t fd);
extern lean_obj_res fvapi_net_accept(uint32_t listener);
extern lean_obj_res fvapi_net_poll(int32_t fd, uint8_t writes, int32_t stop, uint32_t milliseconds);
extern lean_obj_res fvapi_net_receive(uint32_t fd, uint32_t most);
extern lean_obj_res fvapi_net_send(uint32_t fd, b_lean_obj_arg bytes, size_t offset);
extern lean_obj_res fvapi_net_shut(uint32_t fd);
extern lean_obj_res fvapi_net_close(uint32_t fd);
extern lean_obj_res fvapi_net_notify(b_lean_obj_arg path, b_lean_obj_arg text);

enum { SLOTS = 3, LOW = 64 };
#define MUST(condition) do { \
    if (!(condition)) { \
        fprintf(stderr, "net-actions: line %d: %s (errno %d)\n", __LINE__, #condition, errno); \
        abort(); \
    } \
} while (0)

/* One connection: near = the service's end, far = its peer. Counts = bytes since its start, each way;
   told = an error has said at that end that the connection was torn down. */
static struct line {
    int near, far;
    size_t up_in, up_out, down_in, down_out;
    bool far_shut, far_reset, near_shut, near_told, far_told;
} lines[SLOTS];
static int listener = -1, event_fd = -1, told_fd = -1;
static uint16_t port;
static bool raised, began[LOW];
static char told_name[32];

static bool is_open(int fd) { return fcntl(fd, F_GETFD) >= 0; }

static unsigned char byte_at(size_t at, bool up) { return (unsigned char)(at * 31 + (at >> 8) + (up ? 7 : 101)); }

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

/* 0 | errno of a call that answers a number, the number in *value. */
static int number(lean_object *io, size_t *value) {
    int error;
    lean_object *got = taken(io, &error);
    MUST(got == NULL || lean_is_scalar(got));
    if (got != NULL) *value = lean_unbox(got);
    return error;
}

static int listening(uint16_t *at) {
    size_t fd = 0, on = 0;
    if (number(fvapi_net_listen(0, 16), &fd) != 0) return -1;
    MUST(number(fvapi_net_port((uint32_t)fd), &on) == 0 && on > 0 && on < 65536);
    MUST((fcntl((int)fd, F_GETFD) & FD_CLOEXEC) != 0 && (fcntl((int)fd, F_GETFL) & O_NONBLOCK) != 0);
    *at = (uint16_t)on;
    return (int)fd;
}

/* Without a wait behind it: the number is another connection's at once. */
static void reset_far(struct line *l) {
    struct linger at_once = {.l_onoff = 1, .l_linger = 0};
    if (l->far < 0) return;
    (void)setsockopt(l->far, SOL_SOCKET, SO_LINGER, &at_once, sizeof at_once);
    MUST(close(l->far) == 0);
    l->far = -1;
    l->far_reset = true;
}

static void close_near(struct line *l) {
    size_t none = 0;
    if (l->near < 0) return;
    MUST(number(fvapi_net_close((uint32_t)l->near), &none) == 0 && !is_open(l->near));
    l->near = -1;
}

static void end(struct line *l) {
    reset_far(l);
    close_near(l);
    *l = (struct line){.near = -1, .far = -1};
}

static void begin_line(struct line *l) {
    struct sockaddr_in to = {.sin_family = AF_INET, .sin_port = htons(port), .sin_addr.s_addr = htonl(INADDR_LOOPBACK)};
    size_t ready = 0, fd = 0;
    int one = 0;
    socklen_t size = sizeof one;
    end(l);
    int far = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    MUST(far >= 0);
    if (connect(far, (struct sockaddr *)&to, sizeof to) != 0) { /* the machine has no port left */
        MUST(close(far) == 0);
        return;
    }
    MUST(fcntl(far, F_SETFL, O_NONBLOCK) == 0);
    MUST(number(fvapi_net_poll(listener, 0, -1, 5000), &ready) == 0 && ready == 1);
    MUST(number(fvapi_net_accept((uint32_t)listener), &fd) == 0 && is_open((int)fd));
    MUST((fcntl((int)fd, F_GETFD) & FD_CLOEXEC) != 0 && (fcntl((int)fd, F_GETFL) & O_NONBLOCK) != 0);
    MUST(getsockopt((int)fd, IPPROTO_TCP, TCP_NODELAY, &one, &size) == 0 && one != 0);
    *l = (struct line){.near = (int)fd, .far = far};
}

/* The service receives. */
static void near_receives(struct line *l, uint32_t most) {
    int error;
    lean_object *bytes = taken(fvapi_net_receive((uint32_t)l->near, most), &error);
    if (bytes == NULL) {
        MUST(error == EAGAIN || (l->far_reset && error == ECONNRESET));
        l->near_told |= error == ECONNRESET;
        return;
    }
    size_t size = lean_sarray_size(bytes);
    MUST(size <= most && size <= 65536 && lean_sarray_capacity(bytes) >= size && l->up_out + size <= l->up_in);
    /* A reset throws away what its end had not sent yet: an end with bytes missing, but never without a
       word before it. */
    if (size == 0) MUST((l->far_shut || l->far_reset) && (l->up_out == l->up_in || l->near_told));
    for (size_t i = 0; i < size; i++) MUST(lean_sarray_cptr(bytes)[i] == byte_at(l->up_out + i, true));
    l->up_out += size;
    lean_dec(bytes);
}

/* The service sends what stands behind "offset" of a text. */
static void near_sends(struct line *l, size_t count, size_t offset) {
    lean_object *bytes = lean_alloc_sarray(1, offset + count, offset + count);
    memset(lean_sarray_cptr(bytes), 0xee, offset);
    for (size_t i = 0; i < count; i++) lean_sarray_cptr(bytes)[offset + i] = byte_at(l->down_in + i, false);
    size_t sent = 0;
    int error = number(fvapi_net_send((uint32_t)l->near, bytes, offset), &sent);
    if (error == 0) MUST(sent <= count && (sent > 0 || count == 0));
    else MUST(error == EAGAIN || ((l->near_shut || l->far_reset) && (error == EPIPE || error == ECONNRESET)));
    l->near_told |= error == ECONNRESET;
    l->down_in += sent;
    MUST(number(fvapi_net_send((uint32_t)l->near, bytes, offset + count + 1), &sent) == EINVAL);
    lean_dec(bytes);
}

static void far_receives(struct line *l, size_t most) {
    unsigned char piece[4096];
    ssize_t size = recv(l->far, piece, most < sizeof piece ? most : sizeof piece, 0);
    if (size < 0) { /* a close over unread bytes tears the connection down */
        MUST(errno == EAGAIN || (l->near < 0 && errno == ECONNRESET));
        l->far_told |= errno == ECONNRESET;
        return;
    }
    MUST(l->down_out + (size_t)size <= l->down_in);
    if (size == 0 && most > 0) MUST((l->near_shut || l->near < 0) && (l->down_out == l->down_in || l->far_told));
    for (ssize_t i = 0; i < size; i++) MUST(piece[i] == byte_at(l->down_out + (size_t)i, false));
    l->down_out += (size_t)size;
}

static void far_sends(struct line *l, size_t count) {
    unsigned char piece[4096];
    if (count > sizeof piece) count = sizeof piece;
    for (size_t i = 0; i < count; i++) piece[i] = byte_at(l->up_in + i, true);
    ssize_t size = send(l->far, piece, count, MSG_NOSIGNAL);
    if (size >= 0) {
        MUST(size > 0 || count == 0);
        l->up_in += (size_t)size;
        return;
    }
    MUST(errno == EAGAIN || ((l->far_shut || l->near < 0) && (errno == EPIPE || errno == ECONNRESET)));
    l->far_told |= errno == ECONNRESET;
}

static void polled(struct line *l, bool writes) {
    size_t bits = 0;
    MUST(number(fvapi_net_poll(l->near, writes, event_fd, 0), &bits) == 0 && bits <= 3);
    MUST(((bits & 2) != 0) == raised);
    if (l->near < 0) MUST((bits & 1) == 0);
}

/* One datagram to a name of ours, whole; none to a name that is empty or too long. */
static void notified(size_t size) {
    char text[256], heard[256], name[200];
    if (size > sizeof text - 1) size = sizeof text - 1;
    for (size_t i = 0; i < size; i++) text[i] = (char)('a' + i % 26);
    text[size] = 0;
    memset(name, 'n', sizeof name - 1);
    name[size % 2 == 0 ? 0 : sizeof name - 1] = 0;
    lean_object *path = lean_mk_string(told_name), *bad = lean_mk_string(name), *word = lean_mk_string(text);
    size_t sent = 0;
    MUST(number(fvapi_net_notify(path, word), &sent) == 0 && sent == size);
    MUST(recv(told_fd, heard, sizeof heard, 0) == (ssize_t)size && memcmp(heard, text, size) == 0);
    MUST(number(fvapi_net_notify(bad, word), &sent) == EINVAL);
    lean_dec(path);
    lean_dec(bad);
    lean_dec(word);
}

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc;
    (void)argv;
    lean_initialize_runtime_module();
    lean_initialize_thread();
    return 0;
}

/* At a process's first input: an engine may fork one process per input behind Initialize. */
static void begin(void) {
    struct sockaddr_un at = {.sun_family = AF_UNIX};
    for (int fd = 0; fd < LOW; fd++) began[fd] = is_open(fd);
    for (unsigned i = 0; i < SLOTS; i++) lines[i] = (struct line){.near = -1, .far = -1};
    listener = listening(&port);
    event_fd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
    told_fd = socket(AF_UNIX, SOCK_DGRAM | SOCK_CLOEXEC, 0);
    MUST(listener >= 0 && event_fd >= 0 && told_fd >= 0);
    int size = snprintf(told_name, sizeof told_name, "@net-actions.%d", (int)getpid());
    memcpy(at.sun_path, told_name, (size_t)size);
    at.sun_path[0] = 0;
    MUST(bind(told_fd, (struct sockaddr *)&at, (socklen_t)(offsetof(struct sockaddr_un, sun_path) + (size_t)size)) == 0);
    began[listener] = began[event_fd] = began[told_fd] = true;
}

/* Three bytes per action: call, connection, a count. */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    static bool started;
    if (!started) begin();
    started = true;
    for (size_t i = 0; i + 2 < size && i < 3 * 200; i += 3) {
        struct line *l = &lines[data[i + 1] % SLOTS];
        size_t count = data[i + 2];
        unsigned op = data[i] % 14;
        if (op == 0) begin_line(l);
        else if (op == 1 && l->far >= 0) far_sends(l, count * 16);
        else if (op == 2 && l->far >= 0) l->far_shut |= shutdown(l->far, SHUT_WR) == 0;
        else if (op == 3) reset_far(l);
        else if (op == 4 && l->near >= 0) near_receives(l, 1 + (uint32_t)count * 300);
        else if (op == 5 && l->near >= 0) near_sends(l, count * 16, data[i + 1]);
        else if (op == 6 && l->near >= 0) {
            size_t none = 0;
            int error = number(fvapi_net_shut((uint32_t)l->near), &none);
            /* Closed for good: by a reset, or once both ends have shut. */
            MUST(error == 0 || (error == ENOTCONN && (l->far_reset || (l->far_shut && l->near_shut))));
            l->near_shut = true;
        } else if (op == 7) close_near(l);
        else if (op == 8 && l->far >= 0) far_receives(l, count * 16);
        else if (op <= 10 && op >= 9) polled(l, op == 9);
        else if (op == 11) notified(count);
        else if (op == 12) {
            uint64_t one = 1;
            MUST((raised ? read(event_fd, &one, sizeof one) : write(event_fd, &one, sizeof one)) == sizeof one);
            raised = !raised;
        } else if (op == 13) {
            uint16_t other = 0;
            size_t none = 0;
            int fd = listening(&other);
            MUST(fd < 0 || (other != port && number(fvapi_net_close((uint32_t)fd), &none) == 0));
        }
        for (unsigned a = 0; a < SLOTS; a++) MUST(lines[a].near < 0 || is_open(lines[a].near));
    }
    for (unsigned a = 0; a < SLOTS; a++) end(&lines[a]);
    for (int fd = 0; fd < LOW; fd++) MUST(is_open(fd) == began[fd]);
    return 0;
}