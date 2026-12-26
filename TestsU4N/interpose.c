/* Linux/x86-64. Probe only this test's parent and descriptions descended from it.
 * The writer has one thread. Raw syscalls keep the recorder out of its own trace;
 * never record caller reads, entropy bytes, or any output except owned writes. */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/random.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <unistd.h>

/* Lean's glibc target can bind __fxstat and call renameat2 through syscall(2).
 * Split that one number at the ABI boundary. Forward all others to libc with
 * every argument intact: reading six varargs for a call with fewer is UB. */
#include <dlfcn.h>
#define STR1(x) #x
#define STR(x) STR1(x)
static long (*real_call)(long, ...) __attribute__((used));
__asm__(".text\n.globl syscall\n.type syscall,@function\nsyscall:\n"
        "cmp $" STR(SYS_renameat2) ",%rdi\n"
        "jne 1f\n"
        "mov %rsi,%rdi\nmov %rdx,%rsi\nmov %rcx,%rdx\nmov %r8,%rcx\nmov %r9,%r8\n"
        "jmp via_rename\n"
        "1: jmp *real_call(%rip)\n.size syscall,.-syscall\n");

static int logfd=-1, datafd=-1, step;
static const char *base;
static unsigned char owned[65536];
static int ours(int fd) { return fd>=0 && fd<(int)sizeof owned && owned[fd]; }
static void die(void) { _exit(121); }
static void save(int fd, const void *data, size_t size) {
    const char *p=data;
    while (size) {
        ssize_t n=syscall(SYS_write,fd,p,size);
        if (n<0 && errno==EINTR) continue;
        if (n<=0) die();
        p+=n; size-=n;
    }
}
struct fault { int n, arg, times; char kind; };
static struct fault plan[32];
static int create(const char *p) {
    int fd=syscall(SYS_openat,AT_FDCWD,p,O_CREAT|O_EXCL|O_WRONLY|O_CLOEXEC,0600);
    if (fd<0) die();
    return fd;
}
__attribute__((constructor)) static void start(void) {
    real_call=dlsym(RTLD_NEXT,"syscall");
    if (!real_call) die();
    base=getenv("U4N_PARENT");
    if (!base || *base!='/') die();
    logfd=create(getenv("U4N_TRACE"));
    datafd=create(getenv("U4N_WRITES"));
    const char *s=getenv("U4N_PLAN"); int i=0;
    while (s && *s) {
        if (i==32) die();
        struct fault *f=plan+i++;
        int end=0;
        if (sscanf(s,"%d:%c:%d:%d%n",&f->n,&f->kind,&f->arg,&f->times,&end)!=4 ||
            f->times<1 || f->n<1 || !strchr("esdzbakuvph",f->kind) || (s[end] && s[end]!=',')) die();
        s+=end; if (*s) s++;
    }
}
/* e=errno; s=short; z=zero; d=delay (us); b/a=kill before/after;
 * k=errno after effect; u=stat size delta; v=foreign stat device;
 * p=stop until continued; h=stat size above the profile maximum. */
static struct fault before(void) {
    ++step;
    for (size_t i=0;i<32 && plan[i].n;i++) {
        struct fault f=plan[i];
        if (step<f.n || step-f.n>=f.times) continue;
        if (f.kind=='b') kill(getpid(),SIGKILL);
        if (f.kind=='p') {
            /* SIGSTOP sent to a multi-threaded process can arrive on another
             * thread *after* this call. Use a private handshake file. */
            const char *gate=getenv("U4N_GATE");
            int fd=create(gate);
            syscall(SYS_close,fd);
            for (int spins=0;access(gate,F_OK)==0;spins++) {
                if (spins>60000) die();
                usleep(1000);
            }
            if (errno!=ENOENT) die();
        }
        if (f.kind=='d') usleep(f.arg);
        return f;
    }
    return (struct fault){0};
}
static long finish(struct fault f, const char *op, int fd, int fd2, const char *name,
                   const char *other, int flags, mode_t mode, size_t asked, long rc,
                   const struct stat *st, const void *written) {
    int err=rc<0 ? errno : 0;
    if (f.kind=='e' || f.kind=='k') { err=f.arg; rc=-1; }
    char line[2048];
    int n=snprintf(line,sizeof line,"%d\t%s\t%d\t%d\t%s\t%s\t%d\t%u\t%zu\t%ld\t%d\t%lu\t%lu\t%ld\t%u\t%c\n",
                   step,op,fd,fd2,name,other,flags,mode,asked,rc,err,st?st->st_dev:0,
                   st?st->st_ino:0,st?st->st_size:0,st?st->st_mode:0,f.kind?f.kind:'-');
    if (n<=0 || n>=(int)sizeof line) die();
    if (written && rc>0) save(datafd,written,rc);
    save(logfd,line,n);
    if (f.kind=='a') kill(getpid(),SIGKILL);
    errno=err;
    return rc;
}
static int opening(int fd,const char *name,int flags,va_list args) {
    mode_t mode=(flags&O_CREAT || (flags&O_TMPFILE)==O_TMPFILE)?va_arg(args,unsigned):0;
    int parent=(base && !strcmp(base,name));
    if (!parent && !ours(fd)) return syscall(SYS_openat,fd,name,flags,mode);
    struct fault f=before();
    int rc=f.kind=='e'?-1:syscall(SYS_openat,fd,name,flags,mode);
    if (rc>=0) {
        if (rc>=(int)sizeof owned || owned[rc]) die();
        owned[rc]=1;
    }
    return finish(f,"openat",fd,-1,parent?"$parent":name,"",flags,mode,0,rc,NULL,NULL);
}
#define OPEN_FN(fun) int fun(const char *name,int flags,...) { \
    va_list ap; va_start(ap,flags); int r=opening(AT_FDCWD,name,flags,ap); va_end(ap); return r; }
#define OPENAT_FN(fun) int fun(int fd,const char *name,int flags,...) { \
    va_list ap; va_start(ap,flags); int r=opening(fd,name,flags,ap); va_end(ap); return r; }
OPEN_FN(open)
OPEN_FN(open64)
OPENAT_FN(openat)
OPENAT_FN(openat64)

static int facts(int fd,struct stat *st) {
    if (!ours(fd)) return syscall(SYS_fstat,fd,st);
    struct fault f=before();
    int r=f.kind=='e'?-1:syscall(SYS_fstat,fd,st);
    if (r==0 && f.kind=='u') st->st_size+=f.arg;
    if (r==0 && f.kind=='v') st->st_dev^=1;
    if (r==0 && f.kind=='h') st->st_size=1L<<53;
    return finish(f,"fstat",fd,-1,"","",0,0,0,r,r==0?st:NULL,NULL);
}
int fstat(int fd,struct stat *st) { return facts(fd,st); }
int fstat64(int fd,struct stat64 *st) {
    _Static_assert(sizeof(struct stat64)==sizeof(struct stat), "Linux LP64");
    return facts(fd,(struct stat *)st);
}
int __fxstat(int version,int fd,struct stat *st) { (void)version; return facts(fd,st); }
static size_t count(struct fault f,size_t n) { return f.kind=='s' && (size_t)f.arg<n?(size_t)f.arg:n; }
#define BUFFER_OP(call,arg) ssize_t call(int fd,arg buf,size_t n) { \
    if (!ours(fd)) return syscall(SYS_##call,fd,buf,n); \
    struct fault f=before(); long r=f.kind=='e'?-1:f.kind=='z'?0:syscall(SYS_##call,fd,buf,count(f,n)); \
    return finish(f,#call,fd,-1,"","",0,0,n,r,NULL,SYS_##call==SYS_write?buf:NULL); }
BUFFER_OP(read,void *)
BUFFER_OP(write,const void *)
ssize_t getrandom(void *buf,size_t n,unsigned flags) {
    if (logfd<0 || n>16 || flags) return syscall(SYS_getrandom,buf,n,flags);
    struct fault f=before(); long r=f.kind=='e'?-1:f.kind=='z'?0:syscall(SYS_getrandom,buf,count(f,n),flags);
    return finish(f,"getrandom",-1,-1,"","",flags,0,n,r,NULL,NULL);
}
int close(int fd) {
    if (!ours(fd)) return syscall(SYS_close,fd);
    struct fault f=before();
    owned[fd]=0; /* Linux releases the number even on an interrupted close. */
    long r=syscall(SYS_close,fd);
    return finish(f,"close",fd,-1,"","",0,0,0,r,NULL,NULL);
}
#define SIMPLE(op,fd2,name,other,flags,mode,...) do { \
    if (!ours(fd)) return syscall(SYS_##op,__VA_ARGS__); \
    struct fault f=before(); long r=f.kind=='e'?-1:syscall(SYS_##op,__VA_ARGS__); \
    return finish(f,#op,fd,fd2,name,other,flags,mode,0,r,NULL,NULL); } while(0)
int fsync(int fd) { SIMPLE(fsync,-1,"","",0,0,fd); }
int flock(int fd,int op) { SIMPLE(flock,-1,"","",op,0,fd,op); }
int mkdirat(int fd,const char *name,mode_t mode) { SIMPLE(mkdirat,-1,name,"",0,mode,fd,name,mode); }
int unlinkat(int fd,const char *name,int flags) { SIMPLE(unlinkat,-1,name,"",flags,0,fd,name,flags); }
int renameat(int fd,const char *s,int dst,const char *t) { SIMPLE(renameat,dst,s,t,0,0,fd,s,dst,t); }
int renameat2(int fd,const char *s,int dst,const char *t,unsigned flags) {
    if (!ours(fd)) return real_call(SYS_renameat2,fd,s,dst,t,flags);
    struct fault f=before(); long r=f.kind=='e'?-1:real_call(SYS_renameat2,fd,s,dst,t,flags);
    return finish(f,"renameat2",fd,dst,s,t,flags,0,0,r,NULL,NULL);
}
static long __attribute__((used)) via_rename(int fd,const char *s,int dst,const char *t,unsigned flags) {
    return renameat2(fd,s,dst,t,flags);
}
int linkat(int fd,const char *s,int dst,const char *t,int flags) { SIMPLE(linkat,dst,s,t,flags,0,fd,s,dst,t,flags); }

/* Fixture setup is outside the S counters (E-A67). Keep its injection and
 * positive control separate. The private marker excludes unrelated links;
 * record only the ordinal and result, never target or path content. */
static int link_no;
static int fixture_link(const char *target,int dir,const char *name) {
    const char *plan=getenv("U4N_FIXTURE");
    if (!plan || strncmp(target,"u4n-link-",9)) return syscall(SYS_symlinkat,target,dir,name);
    int when,code;
    if (sscanf(plan,"%d:%d",&when,&code)!=2) die();
    int n=++link_no;
    int rc=n==when?-1:syscall(SYS_symlinkat,target,dir,name);
    int err=n==when?code:rc<0?errno:0;
    int log=syscall(SYS_openat,AT_FDCWD,getenv("U4N_LINKS"),O_CREAT|O_WRONLY|O_APPEND|O_CLOEXEC,0600);
    if (log<0) die();
    char line[64];
    int len=snprintf(line,sizeof line,"%d %d %d\n",n,rc,err);
    if (len<=0 || len>=(int)sizeof line) die();
    save(log,line,len);
    syscall(SYS_close,log);
    errno=err;
    return rc;
}
int symlink(const char *target,const char *name) { return fixture_link(target,AT_FDCWD,name); }
int symlinkat(const char *target,int dir,const char *name) { return fixture_link(target,dir,name); }
