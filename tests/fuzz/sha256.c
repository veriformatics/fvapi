/* Fuzz target `sha256` (docs/contracts/U3-codecs.md "Fuzz"): the Lean glue (c/fvapi_sha256.c) + its
 * core over HACL*, built with S5's lowered ceilings (tools/fuzz.sh) so small inputs reach the chunk
 * loop. The Lean runtime alone is initialized (the glue needs its allocator, no module). One input =
 * a split plan + a message; HACL's own one-shot, the core over an exact-size heap copy (ASan's
 * redzones), the glue's one-shot and the glue's stream (whole blocks absorbed in plan-sized steps,
 * the state shared or not) agree, and a shared state keeps its value; a mismatch aborts. */
#include <lean/lean.h>
#include <stdlib.h>
#include <string.h>

#include "Hacl_Hash_SHA2.h"
#include "fvapi_sha256_core.h"

extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);
extern lean_obj_res fvapi_sha256(b_lean_obj_arg input);
extern lean_obj_res fvapi_sha256_init(lean_obj_arg unit);
extern lean_obj_res fvapi_sha256_absorb(lean_obj_arg h, b_lean_obj_arg data, size_t off, size_t len);
extern lean_obj_res fvapi_sha256_squeeze(b_lean_obj_arg h, b_lean_obj_arg tail, uint64_t total);

/* atexit: frees the thread heap, so LeakSanitizer sees no runtime residue. */
static void finish(void) { lean_finalize_thread(); }

int LLVMFuzzerInitialize(int *argc, char ***argv) {
    (void)argc;
    (void)argv;
    lean_initialize_runtime_module();
    lean_initialize_thread();
    atexit(finish);
    return 0;
}

static lean_object *bytes_of(const uint8_t *src, size_t n) {
    lean_object *a = lean_alloc_sarray(1, n, n);
    if (n) memcpy(lean_sarray_cptr(a), src, n);
    return a;
}

/* A 32-byte Lean array holding exactly `want`. */
static void expect(b_lean_obj_arg got, const uint8_t want[32]) {
    if (lean_sarray_size(got) != 32 || memcmp(lean_sarray_cptr(got), want, 32) != 0) abort();
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size == 0) return 0;
    /* Byte 0: bit 7 = share the state across absorbs, bits 0-3 = the plan's length k; the next k
     * bytes = blocks per absorb step (0 = 1). */
    int shared = data[0] >> 7;
    size_t k = data[0] & 15;
    if (size < 1 + k) return 0;
    const uint8_t *plan = data + 1, *msg = data + 1 + k;
    size_t n = size - 1 - k;
    uint8_t want[32], raw[32];
    Hacl_Hash_SHA2_hash_256(want, (uint8_t *)msg, (uint32_t)n);

    uint8_t *exact = malloc(n ? n : 1);
    if (exact == NULL) abort();
    if (n) memcpy(exact, msg, n);
    if (fvapi_sha256_raw(raw, exact, n) != 0 || memcmp(raw, want, 32) != 0) abort();
    free(exact);

    lean_object *in = bytes_of(msg, n);
    lean_object *one = fvapi_sha256(in);
    expect(one, want);
    lean_dec(one);

    lean_object *h = fvapi_sha256_init(lean_box(0));
    size_t whole = n - n % 64, off = 0, step = 0;
    while (off < whole) {
        size_t blocks = k ? plan[step++ % k] : 1;
        size_t len = (blocks ? blocks : 1) * 64;
        if (len > whole - off) len = whole - off;
        if (shared) {
            uint8_t before[32];
            if (lean_sarray_size(h) != 32) abort();
            memcpy(before, lean_sarray_cptr(h), 32);
            lean_inc(h);
            lean_object *next = fvapi_sha256_absorb(h, in, off, len);
            expect(h, before);
            lean_dec(h);
            h = next;
        } else {
            h = fvapi_sha256_absorb(h, in, off, len);
        }
        off += len;
    }
    lean_object *tail = bytes_of(msg + whole, n - whole);
    lean_object *streamed = fvapi_sha256_squeeze(h, tail, n);
    expect(streamed, want);
    lean_dec(streamed);
    lean_dec(tail);
    lean_dec(h);
    lean_dec(in);
    return 0;
}
