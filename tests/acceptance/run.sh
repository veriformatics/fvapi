#!/usr/bin/env bash
set -uo pipefail
# shellcheck source=tests/acceptance/lib.sh
source "$(dirname -- "${BASH_SOURCE[0]}")/lib.sh"
invocation_dir=$PWD
cd -- "$ACCEPTANCE_ROOT" || exit 1
for area in interface operations lookup bundles verification admission checks rows store cli mcp callers; do
  # shellcheck source=/dev/null
  source "$ACCEPTANCE_DIR/$area.sh" || { printf 'Cannot load acceptance area: %s\n' "$area" >&2; exit 1; }
done
declare -A SEEN_IDS=()
for id in "${TEST_IDS[@]}"; do
  [[ -z ${SEEN_IDS[$id]:-} ]] || { printf 'Duplicate test id: %s\n' "$id" >&2; exit 1; }
  SEEN_IDS[$id]=1
done

declare -A UNIT_OF=() UNIT_COUNT=()
{
  IFS= read -r header && [[ $header == $'id\tunit' ]] || { printf 'Bad units.tsv header.\n' >&2; exit 1; }
  while IFS= read -r row || [[ -n $row ]]; do
    [[ $row =~ ^([A-Z]{2}[0-9]+)$'\t'(U[1-9][0-9]*[A-Z]?)$ ]] || { printf 'Invalid units.tsv row: %s\n' "$row" >&2; exit 1; }
    id=${BASH_REMATCH[1]}; unit=${BASH_REMATCH[2]}
    [[ -n ${SEEN_IDS[$id]:-} ]] || { printf 'Unregistered test id: %s\n' "$id" >&2; exit 1; }
    [[ -z ${UNIT_OF[$id]:-} ]] || { printf 'Duplicate units.tsv row: %s\n' "$id" >&2; exit 1; }
    UNIT_OF[$id]=$unit
    UNIT_COUNT[$unit]=$((${UNIT_COUNT[$unit]:-0} + 1))
  done
} <"$ACCEPTANCE_DIR/units.tsv" || exit 1
for id in "${TEST_IDS[@]}"; do
  [[ -n ${UNIT_OF[$id]:-} ]] || { printf 'No units.tsv row for %s.\n' "$id" >&2; exit 1; }
done

usage() {
  printf 'Usage: %s [--list | --only ID[,ID...] | --units UNIT [UNIT...] PROGRAM]\n' "$0" >&2
  exit 2
}

case ${1:-} in
  --list)
    for i in "${!TEST_IDS[@]}"; do printf '%s\t%s\n' "${TEST_IDS[i]}" "${TEST_DESCRIPTIONS[i]}"; done
    exit 0;;
  --only)
    [[ -n ${2:-} && $# == 2 ]] || usage
    FILTER=",$2,";;
  --units)
    (( $# >= 3 )) || usage
    program=${!#}
    [[ -n $program ]] || usage
    if [[ $program == /* ]]; then FVAPI_BIN=$program; else FVAPI_BIN=$invocation_dir/$program; fi
    declare -A chosen=()
    for names in "${@:2:$#-2}"; do
      [[ $names =~ ^U[1-9][0-9]*[A-Z]?(,U[1-9][0-9]*[A-Z]?)*$ ]] || usage
      IFS=, read -r -a parts <<<"$names"
      for unit in "${parts[@]}"; do
        [[ -n ${UNIT_COUNT[$unit]:-} ]] || { printf 'No cases for %s.\n' "$unit" >&2; exit 2; }
        chosen[$unit]=1
      done
    done
    FILTER=,
    for id in "${TEST_IDS[@]}"; do
      if [[ -n ${chosen[${UNIT_OF[$id]}]:-} ]]; then FILTER+="$id,"; fi
    done
    mapfile -t units < <(printf '%s\n' "${!UNIT_COUNT[@]}" | LC_ALL=C sort -V)
    for unit in "${units[@]}"; do
      if [[ -z ${chosen[$unit]:-} ]]; then printf 'PENDING %s %s\n' "$unit" "${UNIT_COUNT[$unit]}"; fi
    done;;
  '') FILTER=;;
  *) usage;;
esac

RUN_ROOT=$(mktemp -d "$ACCEPTANCE_DIR/.run.XXXXXX")
trap 'rm -rf -- "$RUN_ROOT"' EXIT
passed=0; failed=0; selected=0; total_start=$EPOCHREALTIME
for i in "${!TEST_IDS[@]}"; do
  id=${TEST_IDS[i]}
  [[ -z $FILTER || $FILTER == *",$id,"* ]] || continue
  (( selected += 1 ))
  case_dir="$RUN_ROOT/$id"; mkdir -p -- "$case_dir"
  start=$EPOCHREALTIME
  (
    set -Eeuo pipefail
    # U12 C3 sets a one-byte limit for the tools it starts. Bash ulimit -c
    # uses KiB and would also lower the hard ceiling to zero.
    prlimit --pid "$BASHPID" --core=0:1
    CASE=$case_dir
    cd -- "$CASE"
    SERVER_PID='' REPLAY_PID='' MCP_PID='' URL='' PROFILE_FILE=''
    trap 'cleanup_case' EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    need_binary
    for tool in curl jq timeout tar sha256sum; do command -v "$tool" >/dev/null || fail "missing test dependency: $tool"; done
    "${TEST_FUNCS[i]}"
  ) >"$case_dir/output" 2>&1
  rc=$?
  elapsed=$(awk -v a="$start" -v b="$EPOCHREALTIME" 'BEGIN {printf "%.3f", b-a}')
  if (( rc == 0 )); then
    (( passed += 1 )); printf 'PASS %s %ss %s\n' "$id" "$elapsed" "${TEST_DESCRIPTIONS[i]}"
  else
    (( failed += 1 )); printf 'FAIL %s %ss rc=%s %s\n' "$id" "$elapsed" "$rc" "${TEST_DESCRIPTIONS[i]}"
    while IFS= read -r line; do printf '  %s\n' "$line"; done <"$case_dir/output"
  fi
done
if (( selected == 0 )); then printf 'No tests selected.\n' >&2; exit 2; fi
elapsed=$(awk -v a="$total_start" -v b="$EPOCHREALTIME" 'BEGIN {printf "%.3f", b-a}')
printf 'SUMMARY total=%s pass=%s fail=%s wall=%ss\n' "$selected" "$passed" "$failed" "$elapsed"
# Keep fewer than 256 cases: Unix exit status must equal the failure count.
if (( failed > 255 )); then printf 'Failure count exceeds exit-status range.\n' >&2; exit 255; fi
exit "$failed"
