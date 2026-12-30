#!/usr/bin/env bash
# tests/serve/net.c over c/fvapi_net.c under the host gcc's sanitizers: ASan + UBSan, then TSan.
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)"
cd -- "$root"
tc="$(lean --print-prefix)"
out=.lake/serve-net
mkdir -p "$out"
for kind in address,undefined thread; do
    bin="$out/net-${kind%%,*}"
    gcc -std=gnu11 -O1 -g -fno-omit-frame-pointer "-fsanitize=$kind" -fno-sanitize-recover=all \
        -I "$tc/include" -include tests/fuzz/heap.h tests/serve/net.c c/fvapi_net.c \
        tests/fuzz/heap.c -o "$bin" "-L$tc/lib/lean" \
        -Wl,--start-group -lInit -lleanrt -Wl,--end-group "-L$tc/lib" -l:libc++.a -l:libc++abi.a \
        -l:libgmp.a -l:libuv.a -lpthread -ldl -lrt -lm
    printf '%s: ' "$kind"
    # The runtime's own thread heaps are no leaks of the shim's. RLIMIT_CORE = 1: tools/fuzz.sh.
    # -R: TSan refuses the places that a kernel with 32 random bits gives to a program.
    : >"$out/left"
    ASAN_OPTIONS=detect_leaks=0:disable_coredump=0 TSAN_OPTIONS=halt_on_error=1 \
        timeout -k 5 300 prlimit --core=1:1 -- setarch "$(uname -m)" -R "$bin" "$out/left"
    if [[ -e "$out/left" ]]; then
        echo "net: the file outlived its process"
        exit 1
    fi
done
