// Between fvapi-bundle-probe + libc (LD_PRELOAD), for tests/bundle/bundle_check.py: the calls that unpacking makes, counted
// from 1 + written to FVAPI_SHIM_LOG; at number FVAPI_SHIM_AT:
//   errno N   that call answers N          every N   it + all behind it answer N
//   short     a write takes half           zero      a write takes nothing, it + all behind it
//   link      a link to FVAPI_SHIM_TO stands at the name, before the call goes on
//   kill      the process ends there
// FVAPI_SHIM_OLD: renameat2 answers 22, as on a file system without it.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

static int count;
static char mine[4096]; // the descriptors that openat gave out

#define REAL(name) static __typeof__(&name) real; if (!real) real = (__typeof__(&name))dlsym(RTLD_NEXT, #name)

static int is(const char *what) {
    const char *asked = getenv("FVAPI_SHIM_DO");
    return asked && strncmp(asked, what, strlen(what)) == 0;
}

// 0 = go on; else errno is set.
static int look(const char *call, int directory, const char *name, int there) {
    const char *log = getenv("FVAPI_SHIM_LOG"), *at = getenv("FVAPI_SHIM_AT");
    int now = ++count, place = at ? atoi(at) : 0;
    if (log) {
        FILE *out = fopen(log, "a");
        if (out) { fprintf(out, "%s %s\n", call, name ? name : ""); fclose(out); }
    }
    if (!place || now < place) return 0;
    if (is("every ")) { errno = atoi(getenv("FVAPI_SHIM_DO") + 6); return 1; }
    if (now > place) return 0;
    if (is("errno ")) { errno = atoi(getenv("FVAPI_SHIM_DO") + 6); return 1; }
    if (is("kill")) raise(SIGKILL);
    if (is("link") && name) {
        char aside[4200];
        snprintf(aside, sizeof aside, "%s.aside", name);
        if (there) syscall(SYS_renameat2, directory, name, directory, aside, 0);
        if (symlinkat(getenv("FVAPI_SHIM_TO"), directory, name)) _exit(99);
    }
    return 0;
}

static int own(int file) { return file >= 0 && file < (int)sizeof mine && mine[file]; }

int open(const char *path, int flags, ...) {
    va_list rest; va_start(rest, flags); mode_t mode = va_arg(rest, mode_t); va_end(rest);
    REAL(open);
    if ((flags & O_DIRECTORY) && look("open", AT_FDCWD, NULL, 1)) return -1;
    return real(path, flags, mode);
}

int openat(int directory, const char *name, int flags, ...) {
    va_list rest; va_start(rest, flags); mode_t mode = va_arg(rest, mode_t); va_end(rest);
    REAL(openat);
    if (look(flags & O_CREAT ? "create" : "enter", directory, name, !(flags & O_CREAT))) return -1;
    int file = real(directory, name, flags, mode);
    if (file >= 0 && file < (int)sizeof mine) mine[file] = 1;
    return file;
}

int mkdirat(int directory, const char *name, mode_t mode) {
    REAL(mkdirat);
    return look("mkdir", directory, name, 0) ? -1 : real(directory, name, mode);
}

ssize_t write(int file, const void *bytes, size_t size) {
    REAL(write);
    if (!own(file)) return real(file, bytes, size);
    if (look("write", 0, NULL, 0)) return -1;
    const char *at = getenv("FVAPI_SHIM_AT");
    if (is("zero") && at && count >= atoi(at)) return 0;
    return real(file, bytes, is("short") && at && count == atoi(at) ? (size + 1) / 2 : size);
}

int close(int file) {
    REAL(close);
    if (!own(file)) return real(file);
    mine[file] = 0;
    int told = look("close", 0, NULL, 0), why = errno, done = real(file);
    if (told) errno = why;
    return told ? -1 : done;
}

int renameat(int from, const char *source, int to, const char *target) {
    REAL(renameat);
    return look("rename", from, NULL, 0) ? -1 : real(from, source, to, target);
}

int unlinkat(int directory, const char *name, int flags) {
    REAL(unlinkat);
    return look("unlink", directory, NULL, 0) ? -1 : real(directory, name, flags);
}

int rmdir(const char *path) {
    REAL(rmdir);
    return look("rmdir", 0, NULL, 0) ? -1 : real(path);
}

long syscall(long number, ...) {
    va_list rest; va_start(rest, number);
    long a = va_arg(rest, long), b = va_arg(rest, long), c = va_arg(rest, long), d = va_arg(rest, long),
         e = va_arg(rest, long), f = va_arg(rest, long);
    va_end(rest);
    static long (*real)(long, ...);
    if (!real) real = (long (*)(long, ...))dlsym(RTLD_NEXT, "syscall");
    if (number == SYS_renameat2 && b != d) {
        const char *target = (const char *)d;
        if (!strstr(target, ".aside")) {
            if (look("name", (int)c, target, 0)) return -1;
            if (getenv("FVAPI_SHIM_OLD")) { errno = EINVAL; return -1; }
        }
    }
    return real(number, a, b, c, d, e, f);
}
