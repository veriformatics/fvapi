#!/usr/bin/env bash
# Native + frame records of the store's development driver on the current build (contract U4A-tierb.md C8 "every
# invalidated native/frame record"), from the repo root on vflab (sudo bpftrace for the observer runners). Children run
# one at a time; builds or runs in other workspaces may go on beside them: the counts are per process, load can only make
# an attach or a last row fail = no verdict, never a pass. Campaign tier: a unit that changes the driver's memory or its
# charges runs it at its close. Usage: bash tests/store/tierb/native-records.sh BLIND_DIR OUT_DIR [CHILD...]
# Children (each its own law): input-probe:<mode> ×8 (cost-input.md), resident-views, enqueue-sources,
# post-writer-guard, active-terms:<seed | scenarios> ×3 + active-work[:<cell>] ×4 (active-work.md), n26-memory (its
# contract, U4A-storewalk-n26.md "Memory") = the default set, ≈ 11 h (its last six ≈ 8 h: they may run beside the rest
# in a second workspace); by name alone c1-roots, c8-frames (cost-frame.md), c8b:<mode> ×4 (c8b.md: its identity env
# R/PS/VS/... comes from the caller; absent ⇒ no `c8b` line ⇒ that child fails): the cost ledger's records, due with
# the proof of the memory rule (`.agent/spec.md` Tasks U19P). A child passes iff it exits 0 AND prints its verdict
# line with zero failures. The driver + probes are built first (a failed build exits 1 before any child: never a run
# on stale binaries; c1-roots + c8b build their own targets). Exit 0 iff every selected child passes; 1 = a failed
# build or any failed child (a later clean child never resets an earlier failure); 2 = usage. Summary lines
# `native build rc=N`, `native CHILD rc=N verdict=yes|no` + `native-records bad=N`.
set -u
[ $# -ge 2 ] || { echo "usage: native-records.sh BLIND_DIR OUT_DIR [CHILD...]" >&2; exit 2; }
blind=$1 out=$2
shift 2
drv=.lake/build/bin/fvapi probe=.lake/build/bin/fvapi-store-input-probe active=.lake/build/bin/fvapi-store-active-probe
modes=("frame created 2 65536 model" "frame created 2 65536 pure" "frame created 1 65536 model" "frame created 2 1 model"
       "frame noop 1 0 model" "frame retained 1 32768 model" "shapes model" "stage model")
all=()
for m in "${modes[@]}"; do all+=("input-probe:${m// /-}"); done
all+=(resident-views enqueue-sources post-writer-guard active-terms:1 active-terms:2 "active-terms:attempts,attempts-one"
      active-work active-work:attempts/leaf active-work:closure/deep active-work:closure/same n26-memory)
[ $# -gt 0 ] && sel=("$@") || sel=("${all[@]}")
mkdir -p "$out" || exit 2
lake build fvapi fvapi-store-input-probe fvapi-store-active-probe > "$out/build.log" 2>&1
rc=$?
echo "native build rc=$rc log=$out/build.log"
[ "$rc" -eq 0 ] || { echo "native-records bad=1"; exit 1; }
bad=0
for child in "${sel[@]}"; do
  log="$out/${child//[:\/,]/-}.log"
  case $child in
    c1-roots) pat='^c1-roots rc=0$'; python3 -I tests/store/model/c1-roots.py > "$log" 2>&1 ;;
    c8-frames) pat='^c8-frames rc=0$'; python3 -I tests/store/model/c8-frames.py > "$log" 2>&1 ;;
    input-probe:*) m=${child#input-probe:}; m=${m//-/ }; pat='^input-probe: mode=.* failures=0$'
      # shellcheck disable=SC2086
      python3 -I tests/store/model/input-probe.py "$drv" "$blind" "$probe" "$out/input" $m > "$log" 2>&1 ;;
    resident-views | enqueue-sources) pat="^$child: failures=0 "
      python3 -I "tests/store/model/$child.py" "$drv" "$blind" > "$log" 2>&1 ;;
    post-writer-guard) pat="^$child: failures=0 "
      python3 -I tests/store/model/post-writer-guard.py "$drv" "$blind" "$active" > "$log" 2>&1 ;;
    active-terms:*) pat='^active-terms: frames=[1-9].* failed=0$' m=${child#*:}
      if [[ $m =~ ^[0-9]+$ ]]; then args=(--seed "$m"); else IFS=, read -ra args <<< "$m"; fi
      python3 -I tests/store/model/active-terms.py "$active" "$blind" "${args[@]}" > "$log" 2>&1 ;;
    active-work | active-work:*) pat='^active-work: cells=[1-9].* failed=0$' m=${child#active-work} args=()
      [ -z "$m" ] || args=("${m#:}")
      python3 -I tests/store/model/active-work.py "$active" "$drv" "$blind" "${args[@]}" > "$log" 2>&1 ;;
    n26-memory) pat='^n26-memory registered run: series=[1-9][0-9]* unexpected=0$'
      python3 -I tests/store/model/n26-memory.py "$drv" "$blind" > "$log" 2>&1 ;;
    c8b:*) m=${child#c8b:}; pat="^c8b $m bad=0$"; bash tests/store/model/c8b-graded.sh "$m" > "$log" 2>&1 ;;
    *) echo "native $child unknown"; bad=$((bad + 1)); continue ;;
  esac
  rc=$?
  if grep -qE "$pat" "$log"; then verdict=yes; else verdict=no; fi
  echo "native $child rc=$rc verdict=$verdict log=$log"
  if [ "$rc" -ne 0 ] || [ "$verdict" != yes ]; then bad=$((bad + 1)); fi
done
echo "native-records bad=$bad"
[ "$bad" -eq 0 ]
