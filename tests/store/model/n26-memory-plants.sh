#!/usr/bin/env bash
# SW-N26 memory plants (contract docs/contracts/U4A-storewalk-n26.md, Memory), on vflab from the repo root with the blind
# tree at .lake/blind: each plant = exact replacements (anchor count 1) in the shipped driver, built apart from it, run
# through n26-memory.py --short: the named series must show the signal (the last cell's peak over the first's by more than
# the span, on valid cells), the others stay flat. The files + the driver's sha256 are restored. rc 0 = every plant fired
# and stayed inside its series; a planted build failure = not fired. Every cell's row is printed.
#   MP1 the writer collects the whole reply before its first write; MP2 the start holds every section's rows;
#   MP3 the terminal page reads its whole section. MP1 also runs the resident form over its full cells.
set -u
OP=Fvapi/Store/ObservePage.lean DC=Fvapi/Store/DevCapture.lean
T=$(mktemp -d) fail=0
cp "$OP" "$T/OP"; cp "$DC" "$T/DC"
restore() { cp "$T/OP" "$OP"; cp "$T/DC" "$DC"; }
trap 'restore; rm -rf "$T"' EXIT
lake build fvapi > "$T/build.log" 2>&1 || { tail -n 20 "$T/build.log"; exit 1; }
d0=$(sha256sum < .lake/build/bin/fvapi)
# plant NAME FILE OLD NEW [OLD NEW]… → $T/NAME, the planted driver
plant() {
  local name=$1 file=$2; shift 2
  restore
  python3 -I - "$file" "$@" <<'PY' || { echo "plant $name: anchor"; fail=1; return 1; }
import sys
path, *pairs = sys.argv[1:]
text = open(path, encoding="utf-8").read()
for old, new in zip(pairs[::2], pairs[1::2], strict=True):
    if text.count(old) != 1:
        sys.exit(3)
    text = text.replace(old, new)
open(path, "w", encoding="utf-8").write(text)
PY
  lake build fvapi > "$T/build.log" 2>&1 || { echo "plant $name: build"; tail -n 20 "$T/build.log"; fail=1; return 1; }
  cp .lake/build/bin/fvapi "$T/$name"
}
# run NAME FAILING OTHERS FLAG…: the series lists are comma-separated; the FAILING ones must fail, the OTHERS pass
run() {
  local name=$1 failing=$2 rc
  local -a series
  IFS=, read -ra series <<< "$2${3:+,$3}"
  shift 3
  python3 -I tests/store/model/n26-memory.py "$T/$name" .lake/blind "$@" --fail "$failing" "${series[@]}" 2>&1
  rc=$?
  echo "plant $name $* rc=$rc"
  [ "$rc" -eq 0 ] || fail=1
}
plant MP1 "$OP" 'def write (output : IO.FS.Stream) : FramePlan → IO Unit' \
  'def writeBlocks (output : IO.FS.Stream) : FramePlan → IO Unit' 'end Fvapi.Store.ObservePage' \
  'def write (output : IO.FS.Stream) (plan : FramePlan) : IO Unit := do
  let whole ← IO.mkRef ByteArray.empty
  writeBlocks { output with
    write := fun bytes => whole.modify (· ++ bytes)
    putStr := fun text => whole.modify (· ++ text.toUTF8)
    flush := pure () } plan
  output.write (← whole.get)
  output.flush

end Fvapi.Store.ObservePage' && {
  run MP1 observe-bodies,observe-cap,stop-bodies,stop-rows,stop-acks,page-bodies,page-cap \
    start-acks,cstop-acks,end-acks,page-behind,page-filehash --short
  run MP1 observe-bodies,observe-cap,stop-bodies,page-bodies,page-cap "" --resident
}
plant MP2 "$DC" '  let some chunk := ObserveStart.choose cap byteLimit wrap |' \
  '  let whole := cap.source DevTransfer.chunkBytes
  let held := ObserveStart.names.map fun name => ObserveEmit.readRows 0
    (ObserveStart.total whole DevTransfer.chunkBytes name)
    (ObserveStart.rowsOf whole DevTransfer.chunkBytes name)
  let some chunk := ObserveStart.choose cap byteLimit wrap |' '  let source := cap.source chunk
' '  if held.length = 0 then throw (.capability "plant")
  let source := cap.source chunk
' && run MP2 start-acks,start-rows,cstop-acks,cstop-rows start-bodies,cstop-bodies,observe-bodies,stop-bodies,page-bodies,end-acks --short
plant MP3 "$OP" '  if w = 0 then
' '  if w = 0 ∧ (ObserveEmit.readRows 0 total src).length = total then
' && run MP3 end-acks end-bodies,page-behind,page-bodies,start-acks,cstop-acks,observe-bodies,stop-bodies --short
restore
lake build fvapi > "$T/build.log" 2>&1 || fail=1
[ "$(sha256sum < .lake/build/bin/fvapi)" = "$d0" ] || { echo "restore: another driver"; fail=1; }
echo "n26-memory-plants $([ $fail -eq 0 ] && echo pass || echo FAIL)"
exit $fail
