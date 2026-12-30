#!/usr/bin/env bash
# The defects that contract U7 F names, planted in the service itself, on vflab from the repo root: each = exact replacements (anchor
# count 1); then every check named beside it must end red: `blind:REGEX` = cases of TestsU7 (their clean pass comes first), `loops` =
# tests/serve/Loops.lean, `live:CASE` = tests/serve/live.py, `transfers` = tests/serve/transfers.py, `proof` = the claims of domains Http + Serve still build = not seen. The files are restored. rc 0 = every
# plant was seen by each of its checks. The gate's probes hold the rest of the list: a cut-dependent reader (fuzz-http-machine), a key
# file cached (serve-cached), a place never given back (serve-loops), an overrun of the shim (serve-net, fuzz-net).
#   plants.sh [PLANT ...]
#   plants.sh --keep DIR PLANT ...    builds these + leaves each program as DIR/PLANT; "leaking" + "early" are for tests/serve/strain.py
#                                     alone: 8 bytes of every request stay; a hit is told before it is on record
set -u
KEEP=
if [ "${1:-}" = --keep ]; then KEEP=$2 && shift 2 && mkdir -p "$KEEP"; fi
MA=Fvapi/Http/Machine.lean HE=Fvapi/Http/Head.lean CO=Fvapi/Serve/Core.lean HO=Fvapi/Serve/House.lean LI=Fvapi/Serve/Life.lean
LN=Fvapi/Serve/Link.lean NE=Fvapi/Sys/Net.lean SH=c/fvapi_net.c LK=Fvapi/Lookup.lean
FILES=("$MA" "$HE" "$CO" "$HO" "$LI" "$LN" "$NE" "$SH" "$LK")
BIN=.lake/build/bin
T=$(mktemp -d) fail=0
declare -A CLEAN=()
for file in "${FILES[@]}"; do cp "$file" "$T/"; done
restore() { local each; for each in "${FILES[@]}"; do cmp -s "$T/${each##*/}" "$each" || cp "$T/${each##*/}" "$each"; done; }
trap 'restore; rm -rf "$T"' EXIT
build() { lake build "$@" >"$T/build.log" 2>&1; }
# seen CHECK PROGRAM LOOPS: rc 0 = green.
seen() {
  case $1 in
  blind:*) python3 -I -B TestsU7/suite.py "$2" --case "${1#blind:}" --slow ;;
  live:*) python3 -I tests/serve/live.py "$2" "${1#live:}" ;;
  transfers) python3 -I tests/serve/transfers.py "$2" .tools/bin/caddy ;;
  loops) timeout 120 "$3" ;;
  proof) lake build FvapiProof.Http.Claims FvapiProof.Serve.Claims ;;
  esac
}
build fvapi fvapi-serve-loops FvapiProof.Http.Claims FvapiProof.Serve.Claims || { tail -n 20 "$T/build.log"; exit 1; }
cp "$BIN/fvapi" "$BIN/fvapi-serve-loops" "$T/"
clean=$(sha256sum <"$BIN/fvapi")
chosen=("$@")
# plant NAME "CHECK ..." FILE OLD NEW [OLD NEW]...
plant() {
  local name=$1 checks=$2 file=$3 check rc line; shift 3
  [ ${#chosen[@]} -eq 0 ] || [[ " ${chosen[*]} " == *" $name "* ]] || return 0
  [ "$checks" != keep ] || [ -n "$KEEP" ] || return 0
  [ -z "$KEEP" ] || checks=
  for check in $checks; do
    [ -z "${CLEAN[$check]:-}" ] || continue
    CLEAN[$check]=1
    [ "$check" = proof ] || seen "$check" "$T/fvapi" "$T/fvapi-serve-loops" >"$T/out" 2>&1 ||
      { echo "clean $check: red"; tail -n 5 "$T/out"; fail=1; return; }
  done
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
  build fvapi fvapi-serve-loops || { echo "plant $name: build"; grep -A4 error "$T/build.log" | head -n 12; fail=1; return; }
  [ -z "$KEEP" ] || cp "$BIN/fvapi" "$KEEP/$name"
  for check in $checks; do
    seen "$check" "$BIN/fvapi" "$BIN/fvapi-serve-loops" >"$T/out" 2>&1; rc=$?
    line=$(grep -E '^FAIL|: FAIL|FAILED|^error:' "$T/out" | head -n 1 | cut -c1-150)
    if [ "$rc" -eq 0 ]; then echo "plant $name: $check saw nothing"; fail=1
    else echo "plant $name fired: $check rc=$rc $line"; fi
  done
}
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
  '  if let some path := options.ready then discard <| numbered "ready file" (Net.forget path)' '  pure ()'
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
  '    rooms.transfers - need.transfer.toNat⟩' '    rooms.transfers⟩'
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
restore
build fvapi fvapi-serve-loops || fail=1
[ "$(sha256sum <"$BIN/fvapi")" = "$clean" ] || { echo "restore: another program"; fail=1; }
echo "serve-plants $([ $fail -eq 0 ] && echo pass || echo FAIL)"
exit $fail
