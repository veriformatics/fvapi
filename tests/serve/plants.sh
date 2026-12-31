#!/usr/bin/env bash
# The defects that contract U7 F names, planted in the service itself (tests/planted.sh: how). Checks: `blind:REGEX` = cases of TestsU7, `loops` = tests/serve/Loops.lean, `live:CASE` = tests/serve/live.py, `transfers` =
# tests/serve/transfers.py, `proof` = the claims of domains Http + Serve. The gate's probes hold the rest of the list: a cut-dependent
# reader (fuzz-http-machine), a key file cached (serve-cached), a place never given back (serve-loops), an overrun of the shim
# (serve-net, fuzz-net).
#   plants.sh [PLANT ...]
#   plants.sh --keep DIR PLANT ...    builds these + leaves each program as DIR/PLANT; "leaking" + "early" are for tests/serve/strain.py
#                                     alone: 8 bytes of every request stay; a hit is told before it is on record
# shellcheck disable=SC2034
set -u
KEEP=
if [ "${1:-}" = --keep ]; then KEEP=$2 && shift 2 && mkdir -p "$KEEP"; fi
CHOSEN=("$@")
MA=Fvapi/Http/Machine.lean HE=Fvapi/Http/Head.lean CO=Fvapi/Serve/Core.lean HO=Fvapi/Serve/House.lean LI=Fvapi/Serve/Life.lean
LN=Fvapi/Serve/Link.lean NE=Fvapi/Sys/Net.lean SH=c/fvapi_net.c LK=Fvapi/Lookup.lean BE=Fvapi/Serve/Bench.lean
FILES=("$MA" "$HE" "$CO" "$HO" "$LI" "$LN" "$NE" "$SH" "$LK" "$BE")
BUILD=(fvapi fvapi-serve-loops) PROGRAMS=(fvapi fvapi-serve-loops)
PROOF=(FvapiProof.Http.Claims FvapiProof.Serve.Claims)
seen() {
  case $1 in
  blind:*) python3 -I -B TestsU7/suite.py "$2/fvapi" --case "${1#blind:}" --slow ;;
  live:*) python3 -I tests/serve/live.py "$2/fvapi" "${1#live:}" ;;
  transfers) python3 -I tests/serve/transfers.py "$2/fvapi" .tools/bin/caddy ;;
  loops) timeout 120 "$2/fvapi-serve-loops" ;;
  esac
}
# shellcheck source=tests/planted.sh
source tests/planted.sh
plant early-body 'blind:^routes\.early$ proof' "$MA" \
  '    | some (head, frame) =>
      ⟨held.extract size held.size, .judged head frame, say, .judge head frame.length⟩' \
  '    | some (head, frame) =>
      if held.size - size < frame.length then ⟨held, .head 0, say, .receive .head⟩ else
      ⟨held.extract size held.size, .judged head frame, say, .judge head frame.length⟩'
plant signed-length 'blind:^http\.length-plus$ proof' "$HE" \
  "  | [digits] => if digits ≠ [] ∧ digits.all digit then some (number digits) else none" \
  "  | [digits] => let digits := if digits.head? = some 43 then digits.drop 1 else digits
    if digits ≠ [] ∧ digits.all digit then some (number digits) else none"
plant two-lengths 'blind:^http\.two-lengths$ proof' "$HE" \
  "  | [digits] => if digits ≠ [] ∧ digits.all digit then some (number digits) else none" \
  "  | [digits] => if digits ≠ [] ∧ digits.all digit then some (number digits) else none
  | [digits, again] => if digits ≠ [] ∧ digits.all digit ∧ again.all digit ∧ number digits = number again
    then some (number digits) else none"
plant kept-body 'blind:^routes\.early$ proof' "$MA" \
  '    ⟨held.extract frame.length held.size, .running head frame, say,' \
  '    ⟨held.extract (frame.length - 1) held.size, .running head frame, say,'
plant echo 'blind:^http\.minimal$ proof' "$MA" \
  '  else (lead false reply.kind reply.status reply.body.size close).toByteArray ++ reply.body' \
  '  else (ascii "HTTP/1.1 200 " ++ method ++
    (lead false reply.kind reply.status reply.body.size close).drop 15).toByteArray ++ reply.body'
plant any-length loops "$BE" '  if Check.longest < ended.bytes then return Option.none
' ''
plant wrong-me 'blind:^access\.fields$ proof' "$CO" \
  '.tell 200 (.obj [("caller_id", .str founder.caller)])' '.tell 200 (.obj [("caller_id", .str founder.store)])'
plant unchecked proof "$CO" \
  '  if conforms route made.1 made.2 then' '  if conforms route made.1 made.2 ∨ made.1 = 200 then'
plant kept-place 'blind:^room\.places$' "$HO" \
  '  if let some need := held.need then house.rooms.atomically <| modify (·.back need)' \
  '  if let some need := held.need then
    if sent then house.rooms.atomically <| modify (·.back need)'
plant told-query 'blind:^events\.content$' "$HO" \
  '  let route := optional "route" held.route (.str ·.name)' \
  '  let route := optional "route" held.route fun route =>
    .str (route.name ++ String.fromUTF8! ((held.request.map (·.query)).getD .empty))'
plant lone-pulse live:owner "$LI" \
  '  let settled ← house.engine.pulse house.names.1' '  let settled := true'
plant used-up-stop 'blind:^stop\.idle$' "$SH" \
  '    return fvapi_net_number((waits[0].revents != 0) | (size_t)(waits[1].revents != 0) << 1);' \
  '    uint64_t raised;
    if (waits[1].revents != 0 && read(stop, &raised, sizeof raised) < 0) waits[1].revents = 0;
    return fvapi_net_number((waits[0].revents != 0) | (size_t)(waits[1].revents != 0) << 1);'
plant patient-send 'loops blind:^time\.write-60$' "$NE" \
  '    | .ok ready => if ready.socket then go offset since else wait offset since' \
  '    | .ok ready => if ready.socket then go offset (← system.now) else wait offset since'
plant kept-file 'blind:^life\.broken$' "$LI" \
  '  discard <| numbered "ready file" (Net.forget options.ready)' '  discard <| numbered "ready file" (Net.forget none)'
plant waiting-exit 'blind:^life\.(broken|no-memory)$' "$SH" '    _exit(status);' '    (void)status;'
plant slow-body loops "$LN" \
  '            if waited = kind phase then pure deadline' \
  '            if waited = kind phase ∧ waited ≠ 2 then pure deadline'
plant any-blob transfers "$LK" \
  '  if root.state.entries.any has then match' '  if root.state.entries.any has || true then match'
plant any-piece transfers "$LK" \
  '      | none => .missing
      | some size => .found size' '      | none => .found 700
      | some size => .found size'
plant unhashed 'transfers proof' "$CO" \
  'request.captures.getLast? = some (ascii (hash bytes).hex) then' '(hash bytes).hex.length = 64 then'
plant kept-transfer 'transfers loops' "$HO" \
  '    rooms.transfers - need.transfer.toNat, rooms.checks' '    rooms.transfers, rooms.checks'
plant leaking keep "$HO" \
  '/-- The places go back, the record of the request goes out. -/' \
  'initialize kept : IO.Ref ByteArray ← IO.mkRef .empty

/-- The places go back, the record of the request goes out. -/' \
  '  let route := optional "route" held.route (.str ·.name)' \
  '  kept.modify fun all => (List.range 8).foldl (fun all _ => all.push 7) all
  let route := optional "route" held.route (.str ·.name)'
plant early keep "$LK" \
  '    | .ok ticket => match ← IO.wait ticket.answer with' \
  '    | .ok ticket =>
     let early := plan.reply ask cursors .null
     if early.status = 200 then return .ok early
     match ← IO.wait ticket.answer with'
planted serve
