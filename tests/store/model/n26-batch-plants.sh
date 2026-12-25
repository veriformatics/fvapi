#!/usr/bin/env bash
# SW-N26 batch-probe plants (.claude/rules/n26-batch.md), on vflab from the repo root: each plant = one exact
# replacement (anchor count 1) in Fvapi/Store/ObservePage.lean or Fvapi/Store/ObserveEmit.lean, the probe rebuilt + run
# (fires = rc 1 + FAIL lines; a planted build failure = not fired); both files restored byte-identical before each plant
# and at the end, then the restored probe (rc 0). rc 0 = every plant fired + restored + the restored probe passed.
set -u
OP=Fvapi/Store/ObservePage.lean OE=Fvapi/Store/ObserveEmit.lean
T=$(mktemp -d) fail=0
cp "$OP" "$T/OP"; cp "$OE" "$T/OE"
h0=$(cat "$OP" "$OE" | sha256sum)
restore() { cp "$T/OP" "$OP"; cp "$T/OE" "$OE"; }
probe() {
  : > "$T/out.log"
  lake build fvapi-store-n26-batch-probe > "$T/build.log" 2>&1 || return 9
  .lake/build/bin/fvapi-store-n26-batch-probe > "$T/out.log" 2>&1
}
plant() {
  local name=$1 f=$2 old=$3 new=$4 rc n
  restore
  python3 -I - "$f" "$old" "$new" <<'PY' || { echo "plant $name: anchor"; fail=1; return; }
import sys
p, old, new = sys.argv[1:]
s = open(p, encoding="utf-8").read()
if s.count(old) != 1:
    sys.exit(3)
open(p, "w", encoding="utf-8").write(s.replace(old, new))
PY
  probe; rc=$?
  n=$(grep -c 'n26-batch FAIL' "$T/out.log")
  echo "plant $name rc=$rc fails=$n $(tail -n 1 "$T/out.log")"
  grep 'n26-batch FAIL' "$T/out.log" | head -n 2 | cut -c1-200
  { [ "$rc" -eq 1 ] && [ "$n" -gt 0 ]; } || fail=1
}
plant BP1 "$OP" '    countRest id name total position limit attached src (q + src.size n) (n - src.size n)' \
  '    countRest id name total position limit attached src (q + src.size n + 1) (n - src.size n)'
plant BP2 "$OP" 'else (countRest id name total position limit attached src (position + m) (w - m) c, none)' \
  'else (countRest id name total position limit attached src (position + m) (w - m) Carry.init, none)'
plant BP3 "$OP" '      | none => [.attsSrc bp.count bp.position (bp.position + 1) bp.src]' \
  '      | none => [.attsSrc bp.count bp.position (bp.position + 2) bp.src]'
plant BP4 "$OP" '      | none => ObserveEmit.readRows bp.position bp.count bp.src' \
  '      | none => ObserveEmit.readRows (bp.position + 1) bp.count bp.src'
plant BP5 "$OE" '      some (.empty, .itemsRest m rows :: .itemsSrc (n + 1 - m) (q + m) false src :: ps)' \
  '      some (.empty, .itemsRest m rows :: .itemsSrc (n + 1 - m) (q + m + 1) false src :: ps)'
plant BP6 "$OE" '    let next := ord + partsIn m rows' \
  '    let next := ord + partsIn m rows + 1'
plant BP7 "$OE" '    some (.empty, .atts m ord rows :: .attsSrc (n + 1 - m) (q + m) (ord + partsIn m rows) src :: ps)' \
  '    some (.empty, .atts (m - 1) ord rows :: .attsSrc (n + 1 - m) (q + m) (ord + partsIn m rows) src :: ps)'
restore
[ "$(cat "$OP" "$OE" | sha256sum)" = "$h0" ] || { echo "restore: files differ"; fail=1; }
probe; rc=$?
echo "restored rc=$rc $(tail -n 1 "$T/out.log")"
[ "$rc" -eq 0 ] || fail=1
rm -rf "$T"
echo "n26-batch-plants $([ $fail -eq 0 ] && echo pass || echo FAIL)"
exit $fail
