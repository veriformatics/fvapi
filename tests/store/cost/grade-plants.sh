#!/usr/bin/env bash
# Plants of the growth grade + of the guard time (contract docs/contracts/U4B-cost.md § 4, G3), on vflab from the repo root: each = one
# exact replacement (anchor count 1) that brings back a walk or a copy of what the store holds, built, then grade.py or guard.py must
# find it at the frames that run it, with every reply unchanged. The work grade of a plant is that of what each frame costs beyond the same
# frame of the unplanted store (`--over`): the short path is too short for a grade of its own, and what is found there the graded run finds
# (its slopes are not below zero). Its memory grade: the same frames unplanted must not show that finding. First the graded run's record, with a cost fed into it, is graded again: a walk at
# one position of many, in one try of eight, or past a threshold. The files are restored, then the two programs built again: what a series
# measures behind this script is the tree's program, not the last plant's.
# `scan-*` = one lookup of a decision reads the old state as it did before there was an index for it (`StateOracle.frozen`, FvapiRef).
# Usage: GRADED=FILE grade-plants.sh | grade-plants.sh PLANT ...   (FILE = grade.py's --record of the graded run of `work`; sudo: perf events,
# bpftrace; ≈ 10 min a plant)
set -u
only=" $* "
P=Fvapi/Store/ProposalBy.lean S=Fvapi/Store/Seal.lean R=Fvapi/Store/Read.lean W=Fvapi/Store/TraversalRoom.lean D=Fvapi/Store/DevBudget.lean
H=Fvapi/Store/History.lean A=Fvapi/Store/A3Overlay.lean L=Fvapi/Store/Hist.lean O=Fvapi/Store/Opening.lean N=Fvapi/Store/Native.lean
FILES=("$P" "$S" "$R" "$W" "$D" "$H" "$A" "$L" "$O" "$N")
B=.lake/build/bin/fvapi-store-active-probe fail=0 ran=0
T=$(mktemp -d)
for file in "${FILES[@]}"; do cp "$file" "$T/"; done
restore() { local each; for each in "${FILES[@]}"; do cmp -s "$T/${each##*/}" "$each" || cp "$T/${each##*/}" "$each"; done; }
trap 'restore; rm -rf "$T"' EXIT
build() { lake build fvapi-store-active-probe fvapi-store-bench > "$T/build.log" 2>&1 || { tail -n 20 "$T/build.log"; return 1; }; }
# growth MODE KINDS [PATH [MIX]]: 600 to 5,000 generations, 1,000 to 40,000 operations; both run through "$@". OVER, RECORD: files, or nothing.
# shellcheck disable=SC2329
growth() {
  python3 -I tests/store/cost/grade.py "$B" . "$1" --kinds "$2" --seeds 2 --jobs 2 --path "${3:-200x64,600x1,600x1,300x64,1500x1,1500x1}" \
    ${4:+--mix "$4"} ${OVER:+--over "$OVER"} ${RECORD:+--record "$RECORD"}
}
# shellcheck disable=SC2329
many() { python3 -I tests/store/cost/grade.py "$B" . many --kinds "$1" --seeds 1; }
# shellcheck disable=SC2329
guard() { python3 -I tests/store/cost/guard.py "$B" . "$@"; }
# shellcheck disable=SC2329
bars() { python3 -I tests/store/cost/bars.py .lake/build/bin/fvapi-store-bench "$@"; }
clean() {
  "$@" > "$T/clean.log" 2>&1 && { echo "clean $*: $(tail -n 1 "$T/clean.log")"; return; }
  echo "clean $*: failed"; tail -n 6 "$T/clean.log" | cut -c1-200; fail=1
}
# base MODE KINDS [PATH [MIX]]: once each, the growth of the unplanted store: BASE.log, BASE.record
base() {
  BASE="$T/base-$(printf '%s|' "$@" | cksum | cut -d' ' -f1)"
  [ -e "$BASE.log" ] && return
  restore
  build || return 1
  RECORD="$BASE.record" growth "$@" > "$BASE.log" 2>&1
  echo "base $*: $(tail -n 1 "$BASE.log")"
  if grep -q '^FAIL seed' "$BASE.log" || ! tail -n 1 "$BASE.log" | grep -q '^grade '; then tail -n 6 "$BASE.log" | cut -c1-200; return 1; fi
}
# fed NAME FINDING COST: a line of the grades matches FINDING once COST is added to each frame of the graded record, and not before. COST = Python
# over label, i (which of its label's frames in the round), k (the try), n, g (operations, generations before it), last (g at the play's end), c
# (the children of directory nodes that it wrote).
fed() {
  case "$only" in "  "|*" $1 "*) ;; *) return ;; esac
  [ -r "${GRADED:-}" ] || { echo "fed $1: GRADED = the record of the graded run"; fail=1; return; }
  ran=$((ran + 1))
  [ -e "$T/again.log" ] || python3 -I tests/store/cost/grade.py "$B" . work --again "$GRADED" --all > "$T/again.log" 2>&1
  python3 -I - "$GRADED" "$3" > "$T/$1.record" <<'PY'
import collections, json, sys
cost = eval("lambda label, i, k, n, g, last, c: " + sys.argv[2])
for line in open(sys.argv[1], encoding="utf-8"):
    play = json.loads(line)
    for stop in play["stops"]:
        for k, frames in ((k, frames) for tries in stop["frames"] for k, frames in enumerate(tries)):
            seen = collections.Counter()
            for frame in frames:
                frame[2] += cost(frame[0], seen[frame[0]], k, frame[3], frame[4], play["stops"][-1]["generations"], frame[5])
                seen[frame[0]] += 1
    print(json.dumps(play))
PY
  python3 -I tests/store/cost/grade.py "$B" . work --again "$T/$1.record" --all > "$T/$1.log" 2>&1
  if grep -qE -- "$2" "$T/again.log"; then echo "fed $1: found without it"; fail=1
  elif grep -qE -- "$2" "$T/$1.log"; then echo "fed $1 fired: $(grep -m 1 -E -- "$2" "$T/$1.log" | cut -c1-150)"
  else echo "fed $1 SILENT"; tail -n 3 "$T/$1.log" | cut -c1-200; fail=1; fi
}
# plant NAME FILE OLD NEW FINDING CHECK...: the check exits non-zero, every reply as registered, and prints a line matching FINDING. OLD + NEW =
# as many texts each, a line `====` between two of them.
plant() {
  local name=$1 file=$2 old=$3 new=$4 finding=$5 rc over=''
  shift 5
  case "$only" in "  "|*" $name "*) ;; *) return ;; esac
  ran=$((ran + 1))
  if [ "$1" = growth ]; then
    base "${@:2}" || { echo "plant $name: base"; fail=1; return; }
    [ "$2" = memory ] || over="$BASE.record"
  fi
  restore
  python3 -I - "$file" "$old" "$new" <<'PY' || { echo "plant $name: anchor"; fail=1; return; }
import sys
path, *both = sys.argv[1:]
text = open(path, encoding="utf-8").read()
for old, new in zip(*(each.split("\n====\n") for each in both), strict=True):
    if text.count(old) != 1:
        sys.exit(3)
    text = text.replace(old, new)
open(path, "w", encoding="utf-8").write(text)
PY
  build || { echo "plant $name: build"; fail=1; return; }
  OVER="$over" "$@" > "$T/$name.log" 2>&1
  rc=$?
  if [ "$1 ${2-}" = "growth memory" ] && grep -qE -- "$finding" "$BASE.log"; then
    echo "plant $name: found without it: $(grep -m 1 -E -- "$finding" "$BASE.log" | cut -c1-110)"; fail=1
  elif [ "$rc" -eq 1 ] && ! grep -q '^FAIL seed' "$T/$name.log" && grep -qE -- "$finding" "$T/$name.log"; then
    echo "plant $name fired: $* rc=$rc $(grep -m 1 -E -- "$finding" "$T/$name.log" | cut -c1-110)"
  else
    echo "plant $name SILENT: $* rc=$rc"; tail -n 6 "$T/$name.log" | cut -c1-200; fail=1
  fi
}
[ "$only" != "  " ] || [ -r "${GRADED:-}" ] || { echo "grade-plants: GRADED = the record of the graded run"; exit 2; }
build || exit 1
fed one-position '^work stage/blob x[0-9]+ +FAIL' '16 * n if label == "stage/blob" and i == 2 else 0'
fed one-try '^work request/batch +pass .* FAIL +[0-9]' '640 * n if label == "request/batch" and k == 0 else 0'
fed late '^  look work request/batch 0, one a commit' '900 * max(0, g - 0.75 * last) if label == "request/batch" else 0'
fed dear-child '^work request/batch +FAIL.*  a child over' '3000 * c if label == "request/batch" else 0'
if [ "$only" = "  " ]; then
  clean many '^(request|claim|wide|tall)$'
  clean guard large absent
  clean bars open
fi
# again: the plain store over its own record. What the noise of two runs comes to must not look like the finding of a plant (rows left OPEN +
# rises of a frame that no plant names, stage/blob, are that noise: a hundred thousand instructions beside a busy machine).
again() {
  base work "$1" || { echo "again: base"; fail=1; return; }
  OVER="$BASE.record" growth work "$1" > "$T/clean.log" 2>&1
  if grep -q '^FAIL seed' "$T/clean.log" || ! tail -n 1 "$T/clean.log" | grep -q '^grade '; then
    echo "again: not graded"; tail -n 6 "$T/clean.log" | cut -c1-200; fail=1
  elif grep -qE '^(work [a-z ]+/(batch|drain|page) +FAIL|  look work [a-z ]+/(batch|drain|page) )' "$T/clean.log"; then
    echo "again: found without a plant:"; grep -E ' FAIL |^  look ' "$T/clean.log" | cut -c1-200; fail=1
  else echo "again: no plant's finding: $(tail -n 1 "$T/clean.log")"; fi
}
case "$only" in "  "|*" again "*) again '^(request|miss|noop)$' ;; esac
# A walk of the authority history before each construction, nothing allocated (some 20 instructions an event: a step of 6 lies under the bar
# of 8 a generation).
plant decision-walk "$P" '    match build base proposal result with
    | .error error => (⟨.error (.object error), [], remaining⟩, base)
    | .ok data =>
      let input : CheckedInput := ⟨before, command, facts, data.address, data.observe⟩' \
  '    if before.authority.newest.foldl (fun n _ => (n * 31 + 7) % 65521) 1 = 65521 then
      (⟨.error (.semantic .callerReference), [], remaining⟩, base) else
    match build base proposal result with
    | .error error => (⟨.error (.object error), [], remaining⟩, base)
    | .ok data =>
      let input : CheckedInput := ⟨before, command, facts, data.address, data.observe⟩' \
  '^work request/batch +FAIL' growth work '^(request|miss|noop)$'
# A list of the retained audits built anew at each seal.
plant history-copy "$S" '  let certified := founder == before.state.founder
  let events := state.authority.drop' '  let copy := before.state.audits.newest.map fun audit => audit.ordinal + 1
  if copy.length < before.state.audits.length then throw (.corrupt .node)
  let certified := founder == before.state.founder
  let events := state.authority.drop' '^peak request/batch +FAIL' growth memory '^request$'
# A sweep of the live set at each seal.
plant live-sweep "$S" '  let certified := founder == before.state.founder
  let events := state.authority.drop' '  if before.live.map.foldl (fun n _ entry => n + entry.count) 0 == 0 then throw (.corrupt .node)
  let certified := founder == before.state.founder
  let events := state.authority.drop' '^work request/batch +FAIL' growth work '^(request|miss|noop)$'
# Each commit reads the name of every block below the children that stay of a directory node that it writes. (The leaves right below it alone
# are 127 of 128 blocks at most: no such walk grows with the store. Counting the blocks costs less than the bar at these lengths.)
plant leaf-count "$H" '  let blocks := kept.length * full + (made.map Directory.blocks).sum
' '  let blocks := (kept.map fun child =>
    (child.flatten.filter fun block => block.ref.digest.hex.all Char.isAlphanum).length).sum + (made.map Directory.blocks).sum
' \
  '^work request/batch +FAIL' growth work '^(request|miss|noop)$'
# A next page that walks the members its cursor holds.
plant page-walk "$R" '  | .ok (bound, position) => emitBoundPage hash limits reads bound position limit budget now

/-- E-A8' '  | .ok (bound, position) =>
    if (List.range bound.members.size).foldl (fun n i => n + i) 0 + 1 = 0 then return .error (.semantic .invalid)
    else emitBoundPage hash limits reads bound position limit budget now

/-- E-A8' '^work next (rows|answers)/page +FAIL' growth work '^(request|miss|noop)$'
# Each command of a batch hashes what the ones before it read.
plant batch-square "$P" '    | .ok (.ok command) =>
      let (decision, nextData) := decidePreparedFastBy src checker policy hash state ov command' '    | .ok (.ok command) =>
      if reads.foldl (fun n keys => keys.foldl (fun n key => n + (hash key.digest.hex.toUTF8).hex.length) n) 1 = 0 then
        .ok ⟨state, data, [], [], remaining⟩ else
      let (decision, nextData) := decidePreparedFastBy src checker policy hash state ov command' '^request/batch +FAIL' many '^(request|claim)$'
# A batch's check that reads an object again for every name of it.
plant name-again "$W" '        match cache.recheck hash reference entry.bytes with
        | .error error => some (.error error, readsRev.reverse, room)' '        match (cache.recheck hash reference entry.bytes).bind fun next =>
            (readObject hash reference (.bytes entry.bytes)).map fun _ => next with
        | .error error => some (.error error, readsRev.reverse, room)' '"shape": "large".*"grade": "FAIL"' guard large
# A ticket's check that folds over all claims for each absent blob (its own list: the compiler would share the fold with the one before).
plant claim-square "$D" 'if key.space == .blob then lengths.getD key 0 else 0) 0' \
  'if key.space == .blob then (assertedLengths (asserted.drop 0)).getD key (lengths.getD key 0) else 0) 0' '"shape": "absent".*"grade": "FAIL"' guard absent
# scan FIELD KIND TWIN [PATH [MIX]]: the lookup FIELD of the decision goes through the old state again; KIND = a command that asks it. Found = its
# frames' grade, or a rise beyond the bars in both seeds (what grows with the square fits no line)
scan() {
  plant "${NAME:-scan-$1}" "$A" "import Fvapi.Store.Seal
====
$1 := $3" "import Fvapi.Store.Seal
import FvapiRef.Store.ProposalBy
====
$1 := (StateOracle.frozen state).$1" "^(work $2/(batch|drain) +FAIL|  look work $2/(batch|drain) )" growth work "^($2|noop)$" "${4:-}" "${5:-}"
}
# seen FIELD KIND TWIN PATH [MIX]: the same at the frames of another command, where the usual ones do not show it: a search that only a refusal or
# an old basis asks for, or one of a collection that is a small part of the usual history.
seen() { NAME="seen-$1-$2" scan "$@"; }
scan latestRow claim 'latestRowA3 ov'
scan coalescingRow coal 'coalescingRowA3 ov'
scan openBinding resolve 'openBindingA3 ov' 60x64,150x1,150x1,60x64,300x1,300x1 # quadratic: the common path took hours
scan idempotentOrigin keyed 'idempotentOriginA2 ov'
scan allocatedHas request 'allocatedHasA2 ov'
scan deliveryDuplicate issue 'deliveryDuplicateA1 ov'
scan issueEntryRetained issue 'issueEntryRetainedA1 ov'
scan basisInvalid hit 'basisInvalidA5 ov.basis state'
scan committedChallenge admit 'committedChallengeA8 ov.gens'
scan descriptorHas provision 'descriptorHasA8 ov.gens ov.descNew'
scan overflowing request 'overflowingNew state'
seen entryAt hit 'entryAtA1 ov' '' admit
seen latestEntryRevision admit 'latestEntryRevisionA1 ov' '' admit
seen descriptorHas kept 'descriptorHasA8 ov.gens ov.descNew' '' provision
seen committedChallenge badref 'committedChallengeA8 ov.gens' '' provision
seen basisInvalid behind 'basisInvalidA5 ov.basis state' '' request
# The check of what a command makes, as it was before any of its lookups had an index (quadratic: the common path took 13 hours + went on).
for kind in request claim issue admit mismatch; do
  plant "scan-check-$kind" "$A" 'import Fvapi.Store.Seal
====
def constructionValidA1 (gens : GenIndex) (base : State) (ov : A3Overlay) : ConstructionChecker :=
  fun hash input proposal cache => constructionValidA1K
    (expectedStreamGenerationBy ov.positions.first? (introducedGenerationIdx gens base proposal)
      proposal) (fun row => ov.points.facts.countAfter row) (fun key => ov.points.entries.get? key)
      hash input proposal cache' 'import Fvapi.Store.Seal
import FvapiRef.Store.Graph
====
def constructionValidA1 (_ : GenIndex) (_ : State) (_ : A3Overlay) : ConstructionChecker :=
  constructionValid' "^(work $kind/(batch|drain) +FAIL|  look work $kind/(batch|drain) )" growth work "^($kind|noop)$" 60x64,150x1,150x1,60x64,300x1,300x1
done
# The same check, whose lookups go through a list of what the command brings: seen on a claim over 256 attempts, each a record of its own
# (an admission of 256 targets, the most there are, brings a dozen: there the list costs a quarter of a percent).
plant world-scan "$A" 'import Fvapi.Store.Seal
====
    let world := cacheWorldIdx index' 'import Fvapi.Store.Seal
import FvapiRef.Store.Graph
====
    let world := cacheWorld cache' '^tall/drain +FAIL' many '^tall$'
# A history that counts its events each time it is asked for its length.
plant length-walk "$L" '@[inline] def length (h : Hist α) : Nat := h.size' '@[noinline] def counted (h : Hist α) : Nat := h.newest.foldl (fun n _ => n + 1) 0
@[implemented_by counted] def length (h : Hist α) : Nat := h.size' '^work request/batch +FAIL' growth work '^(request|noop)$'
# An opening whose replay looks through the state so far at each event.
plant opening-scan "$O" 'import Fvapi.Store.Stored
====
(a3Oracle replay.state replay.overlay)' 'import Fvapi.Store.Stored
import FvapiRef.Store.ProposalBy
====
(StateOracle.frozen replay.state)' '^MISS K-open distinct 5120 -> 10240' bars open
# One more copy of every file read is kept until the store closes.
plant opening-copy "$N" '  let table ← IO.mkRef (∅ : Files.Table)
  return fun call => do
====
    table.set held
    return reply' '  let table ← IO.mkRef (∅ : Files.Table)
  let more ← IO.mkRef ([] : List ByteArray)
  return fun call => do
====
    table.set held
    if let some (.bytes text) := reply then more.modify (text.extract 0 text.size :: ·)
    return reply' '^MISS K-open-peak distinct' bars open
restore
build || fail=1
echo "grade-plants: ran=$ran failed=$fail"
exit "$fail"
