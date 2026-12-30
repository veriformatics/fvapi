/* Force-included in the sanitizer builds of a shim + its harness (tools/fuzz.sh build_c, tests/serve/net.sh): a byte array of
 * theirs comes from the sanitizer's own heap. The runtime's (mimalloc) has no red zones: an overrun of an array there is nobody's
 * finding. An array must be out of the answer that holds it before that answer is let go of (`taken` in the harnesses): the
 * runtime would give it back to its own heap. */
#pragma once
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#define lean_alloc_object fvapi_heap_take
#define lean_dec_ref_cold fvapi_heap_drop
#include <lean/lean.h>
#undef lean_alloc_object
#undef lean_dec_ref_cold
LEAN_EXPORT void lean_dec_ref_cold(lean_object *o);