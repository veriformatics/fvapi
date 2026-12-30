/* The heap of tests/fuzz/heap.h. */
#include <stdlib.h>

/* The sanitizer runtime's (gcc installs no header for it): is this one of its blocks? */
extern int __sanitizer_get_ownership(const volatile void *block);

lean_object *fvapi_heap_take(size_t size) {
    lean_object *o = malloc(size);
    if (o == NULL) abort();
    return o;
}

/* Whose block it is goes back there; a byte array alone holds nothing else. */
void fvapi_heap_drop(lean_object *o) {
    if (!__sanitizer_get_ownership(o))
        lean_dec_ref_cold(o);
    else if (lean_ptr_tag(o) == LeanScalarArray)
        free(o);
    else
        abort();
}
