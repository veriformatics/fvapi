#!/usr/bin/env bash
# alloc-observe.sh EXE [ARGS...] → E-A40 independent allocation observer (vflab, sudo, bpftrace).
# Window = one pair of `lean_io_get_num_heartbeats` calls on the main thread (the probes' window
# helper). Per window: `small` = lean_alloc_small_object_core calls (ctor path; = heartbeat delta)
# + Σ its size arg; `object` = lean_alloc_object calls from compiled code (closures; runtime C
# inlines its own calls, so strings/arrays made inside the runtime miss this probe); one count +
# Σ size column per exported mimalloc entry present in EXE (every non-ctor Lean object reaches
# one: controls `fvapi-store-alloc-controls`) + per libc allocation entry (`libc_*`: GMP limbs of
# big Nat/Int via `__gmp_default_allocate` → `malloc@plt`, libstdc++ `operator new`). END prints
# per-entry totals over the whole run. Numbers = %llu: bpftrace 0.25 cuts what %d prints to 32 bits.
set -u
exe=$(readlink -f "$1"); shift
[ -x "$exe" ] || { echo "alloc-observe: no executable: $1" >&2; exit 2; }
libc=$(ldd "$exe" | awk '$1 == "libc.so.6" { print $3 }')
[ -r "$libc" ] || { echo "alloc-observe: no libc for $exe" >&2; exit 2; }
script=$(mktemp --suffix=.bt)
trap 'rm -f "$script"' EXIT
# entry → size expression (mimalloc signatures: heap first for mi_heap_*, realloc (p, size)).
declare -A size=([mi_malloc]=arg0 [mi_malloc_small]=arg0 [mi_zalloc]=arg0 [mi_calloc]='arg0*arg1'
  [mi_realloc]=arg1 [mi_malloc_aligned]=arg0 [mi_heap_malloc]=arg1 [mi_heap_malloc_small]=arg1
  [mi_heap_zalloc]=arg1 [mi_heap_realloc]=arg2 [mi_heap_calloc]='arg1*arg2')
declare -A libcSize=([malloc]=arg0 [calloc]='arg0*arg1' [realloc]=arg1 [aligned_alloc]=arg1
  [memalign]=arg1 [posix_memalign]=arg2)
present=()
for f in "${!size[@]}"; do
  nm "$exe" | grep -q " T $f\$" && present+=("$f")
done
((${#present[@]})) && mapfile -t present < <(printf '%s\n' "${present[@]}" | sort)
probes="" fmt="" vals="" resets="" clears=""
probe() { # probe TARGET ENTRY COLUMN SIZE
  probes+="uprobe:$1:$2 /pid == cpid && tid == @main/ {
  @n_$3 = @n_$3 + 1; @s_$3 = @s_$3 + (uint64)($4); }
"
  fmt+=" $3=%llu/%llu"; vals+=", @n_$3, @s_$3"; resets+="@n_$3 = 0; @s_$3 = 0; "
  clears+="clear(@n_$3); clear(@s_$3); "
}
for f in "${present[@]}"; do probe "$exe" "$f" "$f" "${size[$f]}"; done
for f in aligned_alloc calloc malloc memalign posix_memalign realloc; do
  probe "$libc" "$f" "libc_$f" "${libcSize[$f]}"
done
# Attribution: ALLOC_OBSERVE_EXTRA="sym…" adds a count column `x_<sym>` per EXE symbol (callers of
# the allocator entries above, e.g. lean_cstr_to_nat __gmp_default_allocate _Znwm); graded nowhere.
for f in ${ALLOC_OBSERVE_EXTRA:-}; do probe "$exe" "$f" "x_$f" 0; done
cat > "$script" <<BT
uprobe:$exe:lean_io_get_num_heartbeats /pid == cpid/ {
  if (@main == 0) { @main = tid; }
  if (tid == @main) {
    @calls = @calls + 1;
    if ((uint64)@calls % 2 == 0) {
      printf("alloc-window %llu small=%llu/%llu object=%llu$fmt\n", (uint64)@calls / 2, @small, @smallb,
        @obj$vals);
    }
    @small = 0; @smallb = 0; @obj = 0; $resets
  }
}
uprobe:$exe:lean_alloc_small_object_core /pid == cpid && tid == @main/ {
  @small = @small + 1; @smallb = @smallb + (uint64)(arg0 & 0xffffffff);
}
uprobe:$exe:lean_alloc_object /pid == cpid && tid == @main/ { @obj = @obj + 1; }
tracepoint:syscalls:sys_enter_exit_group /pid == cpid/ { printf("alloc-exit %d\n", args.error_code); }
$probes
END { clear(@main); clear(@calls); clear(@small); clear(@smallb); clear(@obj); $clears }
BT
sudo -n bpftrace -q -c "$exe $*" "$script"
