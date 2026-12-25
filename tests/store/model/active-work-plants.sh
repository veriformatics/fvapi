#!/usr/bin/env bash
# E-A40 plants (contract docs/contracts/U4A-ea40.md, T4), on vflab from the repo root with the blind tree at .lake/blind:
# each plant = one exact replacement (anchor count 1) in the envelope, the queue or the driver, built, then the check that
# owns it must fail + name it: a scenario of active-terms.py | a cell of active-work.py. First the same scenarios + cells
# pass unplanted. The files + the driver's sha256 are restored. rc 0 = clean passes + every plant fired.
# Usage: active-work-plants.sh [terms|memory] [PLANT ...]   (default: both halves, every plant; memory needs sudo bpftrace)
set -u
half=all
case "${1:-}" in terms|memory) half=$1; shift ;; esac
only=" $* "
E=Fvapi/Store/ActiveWork.lean Q=Fvapi/Store/Queue.lean S=Fvapi/Store/Candidates.lean M=Fvapi/Store/ModelIO.lean
B=.lake/build/bin fail=0 ran=0
T=$(mktemp -d)
for file in "$E" "$Q" "$S" "$M"; do cp "$file" "$T/"; done
restore() { local each; for each in "$E" "$Q" "$S" "$M"; do cp "$T/${each##*/}" "$each"; done; }
trap 'restore; rm -rf "$T"' EXIT
build() { lake build fvapi fvapi-store-active-probe > "$T/build.log" 2>&1 || { tail -n 20 "$T/build.log"; return 1; }; }
# The three checks run through "$@" (clean, plant).
# shellcheck disable=SC2329
directory() { "$B/fvapi-store-active-probe" directory 1 1024 1025 2049; }
# shellcheck disable=SC2329
terms() { python3 -I tests/store/model/active-terms.py "$B/fvapi-store-active-probe" .lake/blind "$@"; }
# shellcheck disable=SC2329
memory() { python3 -I tests/store/model/active-work.py "$B/fvapi-store-active-probe" "$B/fvapi" .lake/blind "$@"; }
clean() {
  "$@" > "$T/clean.log" 2>&1 && return
  echo "clean $*: failed"; grep FAIL "$T/clean.log" | head -5 | cut -c1-400; fail=1
}
# plant NAME FILE OLD NEW FINDING CHECK...: the check exits non-zero and prints FINDING
plant() {
  local name=$1 file=$2 old=$3 new=$4 finding=$5 rc
  shift 5
  case "$only" in "  "|*" $name "*) ;; *) return ;; esac
  ran=$((ran + 1))
  restore
  python3 -I - "$file" "$old" "$new" <<'PY' || { echo "plant $name: anchor"; fail=1; return; }
import sys
path, old, new = sys.argv[1:]
text = open(path, encoding="utf-8").read()
if text.count(old) != 1:
    sys.exit(3)
open(path, "w", encoding="utf-8").write(text.replace(old, new))
PY
  build || { echo "plant $name: build"; fail=1; return; }
  "$@" > "$T/$name.log" 2>&1
  rc=$?
  if [ "$rc" -ne 0 ] && grep -qF -- "$finding" "$T/$name.log"; then
    echo "plant $name fired: $* rc=$rc $(grep -cF -- "$finding" "$T/$name.log")x $finding"
  else
    echo "plant $name SILENT: $* rc=$rc"; tail -n 4 "$T/$name.log" | cut -c1-400; fail=1
  fi
}
build || exit 1
d0=$(sha256sum < "$B/fvapi")
if [ "$half" != memory ]; then
  [ "$only" = "  " ] && { clean directory; clean terms streams-one small-cross behind-one supplied small-one small-tight share again first equal; }
  plant leaf-rounding "$E" '    | some _ => 1024' '    | some _ => (blocks - 1) % 1024 + 1' 'FAIL certificate nodes' terms streams-one
  plant commands-ahead "$E" '(basis.ahead.map Prod.fst).getD {}' '(basis.ahead.bind fun _ => none).getD {}' 'FAIL certificate' terms behind-one
  plant later-checkpoint "$E" 'let again := basis.ahead.isSome ∧' 'let again := False ∧' 'FAIL later checkpoint' terms again
  plant changed-parts "$E" 'Nat.min parts.clean (2 * edits * wide)' 'Nat.min parts.clean (0 * edits * wide)' 'FAIL produced due' terms small-cross
  plant chunk-directory "$E" '(nodes + upper, children + links)' '(nodes + 0 * upper, children + 0 * links)' ' FAIL' directory
  plant attempts-behind "$E" '{ attempts := row.attempts + attempt,' '{ attempts := row.attempts + 0 * attempt,' 'FAIL load' terms behind-one
  plant text-behind "$E" '{ bytes := plain, reach := own.add created }' '{ bytes := plain, reach := { own.add created with record := 0 } }' 'FAIL load' terms behind-one
  plant supplied-record "$E" 'unmet := flag own.absent' 'unmet := 0 * flag own.absent' 'FAIL reached' terms supplied
  plant new-nodes "$E" 'newNodes * before.events' '0 * before.events' 'FAIL certificate objects' terms first
  plant late-blob "$E" 'some (if future then size else 0)' 'some (if future then 0 * size else 0)' 'FAIL load' terms small-one
  plant exact-certificate "$E" 'envelope ⟨root, limits, staged, some (ahead, waiting)⟩ own' \
    'envelope ⟨root, limits, staged, if waiting < 2 ^ 60 then none else some (ahead, waiting)⟩ own' 'FAIL decision' terms small-tight
  plant shortest-selection "$E" 'longest test 1 (loads.length - 1)' 'longest test 1 (min 1 loads.length)' 'FAIL selection' terms share
  plant equal-requests "$E" '{ bytes := Nat.max plain (Nat.max now.bytes ahead.row.bytes) }' '{ bytes := Nat.max now.bytes ahead.row.bytes }' \
    'FAIL equal tickets' terms equal
fi
if [ "$half" != terms ]; then
  [ "$only" = "  " ] && clean memory refused/records model/reused model/orphan queue/tickets limit/byte queue/completions due/first
  plant failed-record "$E" 'if length ≠ size then some (failed, ended)' \
    'if length ≠ size then some (failed, { ended with record := 0, owned := 0, edges := 0 })' 'over its bound' memory refused/records
  plant whole-read "$M" 'compared job.bytes length ahead left' 'compared job.bytes length (ahead.map id) left' 'over its bound' \
    memory model/orphan
  plant ticket-cells "$Q" 'DevBudget.heldValue ticket.command + 512' 'DevBudget.heldValue ticket.command + 256' 'more kept than charged' \
    memory queue/tickets
  plant late-stop "$E" 'loadOf (limit - perFrame) ahead.audit root' 'loadOf (2 ^ 60 + limit) ahead.audit root' 'past the limit' memory limit/byte
  plant copied-completions "$Q" '(selected.zip results).foldl (fun completed (ticket, result) =>
      ⟨ticket.id, result, charge ticket.id result⟩ :: completed) queue.completed' 'queue.completed ++ (selected.zip results).map fun (ticket, result) =>
      ⟨ticket.id, result, charge ticket.id result⟩' 'the queue counts' memory queue/completions
  plant second-copy "$S" 'objects := data.objects.insert key bytes }' \
    'objects := (data.objects.insert key bytes).insert (key.1, key.2 ++ "+") (bytes.map id) }' 'over its bound' memory due/first
fi
restore
build || fail=1
[ "$(sha256sum < "$B/fvapi")" = "$d0" ] || { echo "restore: another driver"; fail=1; }
[ "$ran" -gt 0 ] || { echo "no such plant"; fail=1; }
echo "active-work-plants $half ran=$ran $([ $fail -eq 0 ] && echo pass || echo FAIL)"
exit $fail
