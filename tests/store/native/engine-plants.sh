#!/usr/bin/env bash
# Plants for the native harnesses, on vflab from the repo root: each = exact replacements (anchor count 1), built into its
# harness alone; the case named beside it must end otherwise than passed. A case of the engine's (tests/store/native/Engine.lean)
# = FAIL, HUNG (a deadlock, 400 s) or the process gone (rc 70: the store's own "broken"); `lookup/CASE` = one of the
# lookup's (tests/lookup/Cases.lean); `kinds` = engine-kinds.py; `walk` = the random histories of tests/store/native/Walk.lean. A clean pass of every named case comes first. The files + the harnesses' sha256 are restored.
# rc 0 = every plant fired.
#   engine-plants.sh [PLANT ...]
set -u
EN=Fvapi/Store/Engine.lean SE=Fvapi/Store/Session.lean IO=Fvapi/Store/ModelIO.lean MW=Fvapi/Store/ModelWriter.lean
HE=Fvapi/Store/Held.lean DM=Fvapi/Store/DevModel.lean DR=Fvapi/Store/Draw.lean RD=Fvapi/Store/Reader.lean
LK=Fvapi/Lookup.lean
BIN=.lake/build/bin
FILES=("$EN" "$SE" "$IO" "$MW" "$HE" "$DM" "$DR" "$RD" "$LK") EXES=(fvapi-store-engine-probe fvapi-store-native-walk fvapi-lookup-probe)
T=$(mktemp -d) fail=0
declare -A CASES=()
for file in "${FILES[@]}"; do cp "$file" "$T/"; done
restore() { local each; for each in "${FILES[@]}"; do cmp -s "$T/${each##*/}" "$each" || cp "$T/${each##*/}" "$each"; done; }
trap 'restore; rm -rf "$T"' EXIT
# harness CASE BIN: the case, run by the harness out of BIN.
harness() {
  case $1 in
  walk) "$2/fvapi-store-native-walk" 1 400 ;;
  lookup/*) "$2/fvapi-lookup-probe" "${1#lookup/}" ;;
  kinds) python3 -I tests/store/native/engine-kinds.py "$2/fvapi-store-engine-probe" "$PWD/$BIN/fvapi" "$PWD" ;;
  *) "$2/fvapi-store-engine-probe" "$1" ;;
  esac
}
build() { lake build "$@" > "$T/build.log" 2>&1; }
sums() { (cd "$BIN" && sha256sum "${EXES[@]}"); }
build "${EXES[@]}" fvapi || { tail -n 20 "$T/build.log"; exit 1; }
clean=$(sums)
mkdir "$T/clean"
for exe in "${EXES[@]}"; do cp "$BIN/$exe" "$T/clean/"; done
chosen=("$@")
# plant NAME CASE FILE OLD NEW [OLD NEW]...
plant() {
  local name=$1 case=$2 file=$3 out rc exe=fvapi-store-engine-probe; shift 3
  [ ${#chosen[@]} -eq 0 ] || [[ " ${chosen[*]} " == *" $name "* ]] || return 0
  case $case in walk) exe=fvapi-store-native-walk ;; lookup/*) exe=fvapi-lookup-probe ;; esac
  if [ -z "${CASES[$case]:-}" ]; then
    CASES[$case]=1
    harness "$case" "$T/clean" > "$T/out" 2>&1 || { echo "clean $case: failed"; tail -n 5 "$T/out"; fail=1; return; }
  fi
  restore
  python3 -I - "$file" "$@" <<'PY' || { echo "plant $name: anchor"; fail=1; return; }
import sys
path, *pairs = sys.argv[1:]
text = open(path, encoding="utf-8").read()
for old, new in zip(pairs[::2], pairs[1::2], strict=True):
    if text.count(old) != 1:
        sys.exit(3)
    text = text.replace(old, new)
open(path, "w", encoding="utf-8").write(text)
PY
  build "$exe" || { echo "plant $name: build"; grep -A4 error "$T/build.log" | head -n 12; fail=1; return; }
  out=$(harness "$case" "$BIN" 2>&1); rc=$?
  if [ "$rc" -eq 0 ]; then echo "plant $name: $case passed"; fail=1
  else echo "plant $name fired: $case rc=$rc $(grep -E '^(FAIL|HUNG|store: broken)' <<< "$out" | head -n 1 | cut -c1-160)"; fi
}
plant staged-kept leaks "$SE" \
  '        staged := session.carried.foldl (fun staged ticket => ticket.objects.foldl
          (fun staged (key, bytes) => staged.liveInsert key bytes) staged) root.data' \
  '        staged := session.state.staged'
plant sources-dropped leftover "$SE" \
  '        staged := session.carried.foldl (fun staged ticket => ticket.objects.foldl
          (fun staged (key, bytes) => staged.liveInsert key bytes) staged) root.data' \
  '        staged := root.data'
plant old-roots-kept one-caller "$SE" 'data := root.data.over root.live.backing' 'data := root.data'
plant leaning sources "$SE" 'if !whole (ModelIO.World.hash σ) root objects command then' 'if false && !whole (ModelIO.World.hash σ) root objects command then'
plant audit-unbrought kinds "$SE" '(named objects command).contains reference &&' 'false && (named objects command).contains reference &&'
plant completions-kept completions "$SE" 'state := { session.state with queue }' 'state := { session.state with queue := let _ := queue; session.state.queue }'
plant new-work-first turns "$EN" '  if !session.carried.isEmpty then
    let (session, waiting) ← engine.run' '  if !session.carried.isEmpty && (← engine.inbox.atomically do return (← get).count) = 0 then
    let (session, waiting) ← engine.run'
plant cancelled-runs cancel "$EN" '    if ← engine.accept ticket then return (next, waiting.enqueue ticket)
    return (session, waiting)' '    let _ ← engine.accept ticket
    return (next, waiting.enqueue ticket)'
plant answered-counted inbox "$EN" '    engine.leave
    ticket.refuse error
    return (session, waiting)' '    ticket.refuse error
    return (session, waiting)'
plant alone-uncounted inbox "$EN" '      (session, waiting) ← engine.take backend session waiting ticket sources command
      if' '      (session, waiting) ← engine.take backend session waiting ticket sources command
      engine.leave
      if'
plant refusal-open cancel "$EN" 'if ← ticket.move .refused then ticket' 'ticket'
plant not-alone apart "$EN" '  while !session.carried.isEmpty do' '  while false do'
plant other-time apart "$EN" '      if !session.carried.isEmpty then
        (session, waiting) ← engine.settle backend session waiting (alone := true)' '      if !session.carried.isEmpty then
        (session, waiting) ← engine.run backend session waiting'
plant clock-back clock "$EN" 'let now := max latest wall' 'let now := if latest = 0 then latest else wall'
plant poison-unseen poison "$EN" '{ cell with root, poisoned := session.state.poisoned }' '{ cell with root }'
plant poison-late poison "$EN" 'if poisoned then return' 'if false && poisoned then return'
plant charge-kept inbox "$EN" 'bytes := inbox.bytes - charge, hand' 'bytes := inbox.bytes - 0 * charge, hand'
plant place-freed inbox "$EN" '(some ticket, { inbox with entries, hand' \
  '(some ticket, { inbox with entries, count := inbox.count - 1, hand' \
  '{ inbox with count := inbox.count - 1, bytes' '{ inbox with bytes'
plant other-kind sources "$SE" '(root.live.find? key).any (·.ref == reference)' 'root.live.contains key'
plant other-audit sources "$SE" '| .bytes bytes => reference == .record ⟨.requestRecord, hash bytes, bytes.size⟩' '| .bytes _ => true'
plant passing-kept sources "$SE" '!passing reference && ' ''
plant readers-left close "$EN" '(return (← get).active = 0)' '(return true)'
plant taken-after-close close "$EN" 'if (← get).closing then return none' 'if false then return none'
plant close-unsaid close "$EN" 'engine.closed.resolve error' 'let _ := error; engine.closed.resolve none'
plant close-in-two one-step "$EN" '  engine.inbox.atomically do
    modify fun inbox => { inbox with closing := true }
    engine.cell' '  engine.inbox.atomically <| modify fun inbox => { inbox with closing := true }
  IO.sleep 2
  engine.cell'
plant run-out handover "$RD" 'if let some held := continued then' 'if let some held := (none : Option String) then'
plant name-alone handover "$RD" ':= cursor reads.cursors now held bound.context |' \
  ':= if reads.cursors.any (·.handle == held) then CursorResult.valid position else .invalid |'
plant owner-unasked handover "$RD" '    owner.isSome && ' '    owner.isSome && false && '
plant drawn-under-lock cursors "$EN" 'let some handle ← engine.candidate |' 'let some handle ← (engine.cell.atomically do engine.candidate) |'
plant drawn-in-vain cursors "$EN" 'engine.place none bound 0 selected' \
  'engine.place none bound 0 selected (← engine.candidate).toList'
plant ninth-draw cursors "$RD" 'if drawn.length < 8' 'if drawn.length < 9'
plant time-first handover "$EN" '  engine.cell.atomically do
    let now ← engine.outside.monotonic
    let cell ← get
    if cell.closing' '  let now ← engine.outside.monotonic
  engine.cell.atomically do
    let cell ← get
    if cell.closing'
plant time-last handover "$EN" '  let placed ← engine.cell.atomically do
    let now ← engine.outside.monotonic' '  let now ← engine.outside.monotonic
  let placed ← engine.cell.atomically do'
plant draw-tries draws "$DR" 'draw.ended < 64' 'draw.ended < 63'
plant draw-afresh draws "$DR" '.ok { got }' '.ok { draw with got }'
plant last-draw-alone handover "$RD" 'drawn.find? fun handle' 'drawn.getLast?.filter fun handle'
plant last-page-twice handover "$EN" 'if selected.next.isNone then' 'if false then'
# shellcheck disable=SC2016 # the policy's own names
plant root-barrier walk "$IO" '        calls [.syncDirectory "$root" "root"] ++ [.sealRoot,' '        [.sealRoot,'
plant file-barrier walk "$IO" '.immutable published => calls [.syncFile "file", ' '.immutable published => calls ['
plant name-barrier walk "$IO" '    .syncDirectory parent (parentRole job), .close "shard"]) ++' '    .close "shard"]) ++'
plant current-barrier walk "$IO" ' ++ calls [.syncFile "file"] ++ [.phase "current.synced"]' ' ++ [.phase "current.synced"]'
plant shard-barrier walk "$MW" ' ++ calls [.syncDirectory "records" "records", .syncDirectory "blobs" "blobs"] ++' ' ++'
# shellcheck disable=SC2016
plant adoption-barrier walk "$IO" '          .before (.syncDirectory "$root" "root"),
          .adopt' '          .adopt'
plant current-bytes walk "$MW" '.file ⟨"CURRENT", root.current, ' '.file ⟨"CURRENT", root.current.push 10, '
plant current-first walk "$MW" '      generation mode after ++ [current mode after false]' '      [current mode after false] ++ generation mode after'
plant lock-kept walk "$IO" '(ordinary ++ roots ++ locks).map' '(ordinary ++ roots ++ locks.take 0).map'
plant close-again walk "$IO" ' | .replaceCurrent _ _ _ | .close _ => false' ' | .replaceCurrent _ _ _ => false'
plant short-write walk "$HE" 'some (.ok (moved machine found count, count))' 'some (.ok (moved machine found count, bytes.size))'
plant not-poisoned walk "$DM" '    poisoned := true
    queue' '    poisoned := false
    queue'
plant lookup-once lookup/raced-once "$LK" 'then lookup engine ask still attempts' \
  'then (if attempts = 99 then lookup engine ask still attempts else return failed (.busy "catalog"))'
plant late-attempt lookup/late "$LK" 'unless ← still do return failed late
    let (plan' 'let _ ← still
    let (plan'
plant late-submission lookup/late "$LK" 'unless ← still do return failed late
    match' 'let _ ← still
    match'
plant late-answer lookup/late "$LK" 'unless ← still do return failed late (unsure := true)' 'let _ ← still'
plant late-sure lookup/late "$LK" 'return failed late (unsure := true)' 'return failed late'
plant lookup-any lookup/lost "$LK" 'if textAt error "tag" == "stale_basis" then' 'if textAt error "tag" != "" then'
plant lookup-sure lookup/lost "$LK" 'textAt error "status" == "indeterminate"⟩' 'false⟩'
plant lookup-refused lookup/lost "$LK" '.refused error) => return .error ⟨error, false⟩' '.refused error) => return .error ⟨error, true⟩'
plant lookup-sources lookup/records "$LK" 'engine.submit plan.sources plan.command' 'engine.submit ask.sources plan.command'
plant lookup-cursors lookup/lists "$LK" 'plan.reply ask cursors told' 'plan.reply ask cursors.reverse told'
plant further-limit lookup/lists "$LK" '"matches" caller cursor limit budget' '"matches" caller cursor (min limit 40) budget'
plant catalog-route lookup/answers "$LK" 'engine.follow "catalog" caller' 'engine.follow "matches" caller'
plant catalog-budget lookup/budgets "$LK" 'budget := catalogBudget }' 'budget := Fvapi.Lookup.budget }' \
  'caller cursor limit catalogBudget' 'caller cursor limit budget'
plant entry-newest lookup/answers "$LK" '(SealedRoot.revision? root id number).map' \
  '(SealedRoot.revision? root id (some (number.getD 1))).map'
plant opening-order lookup/lists "$EN" 'return .ok (value, cursors.reverse)' 'return .ok (value, cursors)'
plant opening-part lookup/lists "$EN" '          | .error error => return .error error
          | .ok page => cursors :=' '          | .error _ => cursors := none :: cursors
          | .ok page => cursors :='
restore
build "${EXES[@]}" || fail=1
[ "$(sums)" = "$clean" ] || { echo "restore: another harness"; fail=1; }
echo "engine-plants $([ $fail -eq 0 ] && echo pass || echo FAIL)"
exit $fail
