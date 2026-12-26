#include <errno.h>
#include <signal.h>
#include <string.h>
#include <unistd.h>
#include <lean/lean.h>

/* The native test driver's own calls, outside the store's table (E-A67): a link made, a link read,
 * the process ended as a crash ends it. The store never makes them. */

static lean_obj_res fvapi_fixture_failed(int error) {
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(strerror(error))));
}

/* Its errno, 0 = made. */
LEAN_EXPORT lean_obj_res fvapi_fixture_symlink(b_lean_obj_arg target, b_lean_obj_arg path) {
    int made = symlink(lean_string_cstr(target), lean_string_cstr(path)) == 0;
    return lean_io_result_mk_ok(lean_box_uint32(made ? 0 : (uint32_t)errno));
}

LEAN_EXPORT lean_obj_res fvapi_fixture_readlink(b_lean_obj_arg path) {
    char target[4096]; /* Linux: at most 4,095 bytes */
    ssize_t size = readlink(lean_string_cstr(path), target, sizeof(target));
    if (size < 0)
        return fvapi_fixture_failed(errno);
    lean_object *bytes = lean_alloc_sarray(1, (size_t)size, (size_t)size);
    memcpy(lean_sarray_cptr(bytes), target, (size_t)size);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res fvapi_fixture_kill(void) {
    (void)raise(SIGKILL);
    return fvapi_fixture_failed(errno);
}
