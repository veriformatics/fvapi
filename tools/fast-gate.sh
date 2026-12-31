#!/usr/bin/env bash
# Iteration gate: FAST_STAGES from tools/gate.sh — the independent checks in parallel, beside them
# the stages that run lake or what it built, one after the other. Never the claim: the stages it skips (the
# registry minus FAST_STAGES) run in tools/gate.sh alone and are printed. Each stage's row lands in
# the step ledger (kind `fast`). rc 0 iff every selected stage returned 0 + the ledger took every
# row. Run on vflab: tools/vflab-run bash tools/fast-gate.sh
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 1
# shellcheck source=tools/gate.sh
source tools/gate.sh
registry_ok || exit 2
start="$(stamp)"
ledger_begin fast

# Two runs of lake in one workspace take each other's files away while they build.
sequential=()
parallel=()
for name in $FAST_STAGES; do
    if declare -f "${name//-/_}" | grep -qE 'lake (build|test|exe)|\.lake/build'; then
        sequential+=("$name")
    else
        parallel+=("$name")
    fi
done

log="$(mktemp -d)"
trap 'rm -rf "$log"' EXIT
pids=()
for name in "${parallel[@]}"; do
    (
        t0="$(stamp)"
        ("${name//-/_}") >"$log/$name" 2>&1
        rc=$?
        elapsed "$t0" >"$log/$name.time"
        exit $rc
    ) &
    pids+=($!)
done

for name in "${sequential[@]}"; do
    stage "$name" "${name//-/_}"
done

for i in "${!parallel[@]}"; do
    wait "${pids[$i]}"
    rc=$?
    secs="$(cat "$log/${parallel[$i]}.time")"
    printf '\n=== %s ===\n' "${parallel[$i]}"
    cat "$log/${parallel[$i]}"
    printf '%s rc=%d %ss\n' "${parallel[$i]}" "$rc" "$secs"
    ledger_row "${parallel[$i]}" "$rc" "$secs"
    [[ $rc -eq 0 ]] || failed+=("${parallel[$i]}")
done
[[ $ledger_ok -eq 1 ]] || failed+=(ledger)

skipped="$(awk -v fast=" $FAST_STAGES " 'NF && index(fast, " " $1 " ") == 0 { printf "%s ", $1 }' <<<"$STAGES")"
printf '\n=== fast gate ===\nselected: %s\nskipped (tools/gate.sh alone): %s\n' "$FAST_STAGES" "$skipped"
if [[ ${#failed[@]} -ne 0 ]]; then
    printf 'FAILED: %s\nfast-gate rc=1 %ss\n' "${failed[*]}" "$(elapsed "$start")"
    exit 1
fi
printf 'fast-gate rc=0 %ss\n' "$(elapsed "$start")"
