#!/usr/bin/env bash
# Tier B M4 §7 runner qualification, from the repo root on vflab (observer law: alone, no build beside it). Usage:
#   bash tests/store/tierb/m4-qual.sh STOCK BLIND PROBE PLANT MINI ARM ARMPLANT OUT MPROBE
# STOCK = the stock driver, PROBE = its `fvapi-store-m4-reader-probe`, PLANT = STOCK's tree with `attemptCount` + 1
# (`Fvapi/Store/Model.lean`), MINI = `state-diff.py build MINI STOCK BLIND 4 80` (4 valid + 4 corrupted images),
# ARM = the frozen arm driver (maps `m4-arm.json` + `m4-arm-hist.json`), ARMPLANT = ARM's tree with both allocators'
# membership gated on the sentinel candidate `f`×32 (M4 §9 R14 (g): valid hex outside the fixture tape, the call kept
# reachable). l-*/h-*/fwd-*/p-* = R14's plants; fwd-* + p-* grade the log's cause (`m4-qual-logs.py`), not the exit.
# Per plant `qual NAME rc=N want=W ok|FAIL` (W = an exit code | nz = nonzero), log OUT/NAME.log; last line
# `m4-qual fails=N`. Exit 0 iff every plant met its expected exit; 1 = any missed; 2 = usage. The full native-records
# run (c8b children need their identity env, `.claude/rules/c8b.md`) + the full §6a corpus diff are separate jobs.
# M4 §9 R12: rp-clean grades an N2s region (c ≤ 64); every t1err plant uses the one-width grid {10², 900}.
# MPROBE = a `fvapi-store-m4-meaning-probe` build (store walks SW-A6, `m4-probe.py mp`): mp-* plants. gl-* = the
# SW-A1 grader port (`grade-log` over a log written from QA-enthit's red levels: clean | a value off by one | a pin
# line dropped | empty); fire-usage = a `fire` selection naming no scan (no session); `qg` = `q` + a log line
# naming the outcome (an exit alone cannot tell a crash or a usage error from it); its fixtures live in OUT/gl-in/
# (`qg` writes OUT/NAME.log: a fixture of that name would be truncated before the grader reads it).
set -u
[ $# -eq 9 ] || { echo "usage: m4-qual.sh STOCK BLIND PROBE PLANT MINI ARM ARMPLANT OUT MPROBE" >&2; exit 2; }
D=$1 B=$2 P=$3 PL=$4 MINI=$5 A=$6 AP=$7 L=$8 MP=$9
M=(python3 -I tests/store/tierb/m4-probe.py); S=(python3 -I tests/store/tierb/state-diff.py)
R=(bash tests/store/tierb/m4-run.sh); N=(bash tests/store/tierb/native-records.sh)
rm -rf "$L" && mkdir -p "$L/fakepy" "$L/sd-first" "$L/gl-in" || exit 2
fails=0
q() {
  local name=$1 want=$2 rc ok=FAIL
  shift 2
  "$@" > "$L/$name.log" 2>&1
  rc=$?
  if [ "$want" = nz ]; then [ "$rc" -ne 0 ] && ok=ok; else [ "$rc" -eq "$want" ] && ok=ok; fi
  echo "qual $name rc=$rc want=$want $ok"
  [ "$ok" = ok ] || fails=$((fails + 1))
}
qg() {  # NAME WANT PATTERN CMD... = q + PATTERN (ERE) on a line of the log
  local name=$1 want=$2 pat=$3 rc ok=FAIL
  shift 3
  "$@" > "$L/$name.log" 2>&1
  rc=$?
  [ "$rc" -eq "$want" ] && grep -qE "$pat" "$L/$name.log" && ok=ok
  echo "qual $name rc=$rc want=$want $ok"
  [ "$ok" = ok ] || fails=$((fails + 1))
}
printf '#!/bin/sh\nexit 0\n' > "$L/fakepy/python3" && chmod +x "$L/fakepy/python3"
printf '{"roles": {"f1r": {"reader": ["lp_fvapi_m4_plant_missing", "lp_fvapi_Fvapi_Store_latestRow"]}}}\n' > "$L/unresolved.json"
printf '{"roles": {"f1r": {"alloc": ["lp_fvapi_Fvapi_Store_latestAttempt"]}}}\n' > "$L/minimum.json"
printf '{"trace": {"f1r": {"A": [7, 12, 99], "B": [13], "C": [16]}}}\n' > "$L/trace.json"
cp "$MINI/r1-001.json" "$L/sd-first/a.json" && cp "$MINI/r1-000-c.json" "$L/sd-first/b.json" || exit 2
(cd "$L/sd-first" && sha256sum a.json b.json > MANIFEST) || exit 2
# D: driver cohorts
q d-clean 0 "${M[@]}" count f1r 100 "$D" "$B"
q d-nodriver nz "${M[@]}" count f1r 100 /nonexistent/fvapi "$B"
q d-unresolved nz "${M[@]}" count f1r 100 "$D" "$B" --symbols "$L/unresolved.json"
q d-minimum 1 "${M[@]}" count f1r 100 "$D" "$B" --symbols "$L/minimum.json"
q d-trace 1 "${M[@]}" run f1r 100 "$D" "$B" --symbols "$L/trace.json"
q d-repeat 0 "${M[@]}" repeat f1r 100 "$D" "$B"
q d-repeat1 1 "${M[@]}" repeat f1r 100 "$D" "$B" --plant repeat1
q d-usage 2 "${M[@]}" count nosuchshape 100 "$D" "$B"
q d-plant-usage 2 "${M[@]}" count f1r 100 "$D" "$B" --plant bogus
# RP: reader regions
q rp-clean 0 "${M[@]}" rp n2s 100,1000 chain newest "$P" --expect exact=0
q rp-exact 1 "${M[@]}" rp t1err 100,900 "$D" "$B" "$P" --expect exact=1
q rp-exit 1 "${M[@]}" rp t1err 100,900 "$D" "$B" "$P" --plant probe-exit
q rp-exit-first 1 "${M[@]}" rp t1err 100,900 "$D" "$B" "$P" --plant probe-exit-first
q rp-once 1 "${M[@]}" rp t1err 100,900 "$D" "$B" "$P" --plant probe-once
q rp-region 1 "${M[@]}" rp n3s 100,1000 a "$D"
q rp-usage 2 "${M[@]}" rp t1err 100,900 "$P"
# store walks SW-A6 meaning probe: the frozen false tail exact (X + 1), a level one higher, a failed exit, one call
q mp-clean 0 "${M[@]}" mp frozen audit bad 8,32 "$MP"
q mp-level 1 "${M[@]}" mp frozen audit bad 8,32 "$MP" --plant mp-level
q mp-exit 1 "${M[@]}" mp frozen audit bad 8,32 "$MP" --plant probe-exit
q mp-once 1 "${M[@]}" mp frozen audit bad 8,32 "$MP" --plant probe-once
q mp-usage 2 "${M[@]}" mp frozen descriptor kind 8,32 "$MP"
# SW-A1 grader port + plant-detection usage
python3 -I - "$L" <<'EOF3' || exit 2
import importlib.util, json, sys
s = importlib.util.spec_from_file_location("m4", "tests/store/tierb/m4-probe.py")
assert s is not None and s.loader is not None
m = importlib.util.module_from_spec(s); sys.modules["m4"] = m; s.loader.exec_module(m)
out, levels = sys.argv[1], m.SHAPES["QA-enthit"].levels(8)
def line(key, e, f, r):
    return f"m4 QA-enthit X=8 count iter:{key} hitn={json.dumps({'E': [e], 'F': [e + f], 'R': [e + f + r]})}\n"
rows = [line(k, *v) for k, v in levels.items()]
(k0, v0), = list(levels.items())[:1]
open(f"{out}/gl-in/clean.log", "w").write("".join(rows))
open(f"{out}/gl-in/corrupt.log", "w").write(line(k0, v0[0] + 1, v0[1], v0[2]) + "".join(rows[1:]))
open(f"{out}/gl-in/absent.log", "w").write("".join(rows[1:]))
open(f"{out}/gl-in/empty.log", "w").write("")
EOF3
qg gl-clean 0 'grade-log bad=0$' "${M[@]}" grade-log QA-enthit 8 "$L/gl-in/clean.log"
qg gl-corrupt 1 'count level .*\+0x4e have=\[25, 0, 0\] want=\[24, 0, 0\] FAIL$' \
  "${M[@]}" grade-log QA-enthit 8 "$L/gl-in/corrupt.log"
qg gl-absent 1 'count level .*\+0x4e have=None want=\[24, 0, 0\] FAIL$' \
  "${M[@]}" grade-log QA-enthit 8 "$L/gl-in/absent.log"
qg gl-empty 2 'grade-log .* NO-LINES$' "${M[@]}" grade-log QA-enthit 8 "$L/gl-in/empty.log"
qg fire-usage 2 'fire select=m4-no-such-scan NONE$' "${M[@]}" fire QA-enthit-fix 8 "$D" "$B" m4-no-such-scan
# SW-A5 `levels` None phases (a shared symbol's ungraded phases): QA-bascur's red levels with arbitrary values in
# DROP's None phases → skipped (rc 0); its int E phase off by one → FAIL naming the pin (rc 1).
python3 -I - "$L" <<'EOF4' || exit 2
import importlib.util, json, sys
s = importlib.util.spec_from_file_location("m4", "tests/store/tierb/m4-probe.py")
assert s is not None and s.loader is not None
m = importlib.util.module_from_spec(s); sys.modules["m4"] = m; s.loader.exec_module(m)
out, levels = sys.argv[1], m.SHAPES["QA-bascur"].levels(8)
def line(key, e, f, r):
    return f"m4 QA-bascur X=8 count iter:{key} hitn={json.dumps({'E': [e], 'F': [e + f], 'R': [e + f + r]})}\n"
def filled(v):
    return tuple(7502 if p is None else p for p in v)
drop = next(k for k in levels if k.endswith("l_List_drop___redArg+0x4a"))
rows = [line(k, *filled(v)) for k, v in levels.items()]
open(f"{out}/gl-in/none-clean.log", "w").write("".join(rows))
bad = [line(k, *(filled(v) if k != drop else (filled(v)[0] + 1,) + filled(v)[1:])) for k, v in levels.items()]
open(f"{out}/gl-in/none-int.log", "w").write("".join(bad))
EOF4
qg gl-none-skip 0 'grade-log bad=0$' "${M[@]}" grade-log QA-bascur 8 "$L/gl-in/none-clean.log"
qg gl-none-int 1 'count level .*l_List_drop___redArg\+0x4a have=\[1, 7502, 7502\] want=\[0, None, None\] FAIL$' \
  "${M[@]}" grade-log QA-bascur 8 "$L/gl-in/none-int.log"
# m4-run.sh
q run-clean 0 "${R[@]}" "$D" "$B" "$P" "$L/run-clean" rp:t1err repeat:f1r
q run-child 1 "${R[@]}" /nonexistent/fvapi "$B" "$P" "$L/run-child" repeat:f1r
q run-verdict 1 env PATH="$L/fakepy:$PATH" "${R[@]}" "$D" "$B" "$P" "$L/run-verdict" rp:t1err
q run-first 1 "${R[@]}" "$D" "$B" "$P" "$L/run-first" --symbols "$L/trace.json" repeat:f1r rp:t1err
q run-trace 1 "${R[@]}" "$D" "$B" "$P" "$L/run-trace" --symbols "$L/trace.json" repeat:f1r
q run-usage 2 "${R[@]}" "$D" "$B"
# native-records.sh
q nr-clean 0 "${N[@]}" "$B" "$L/nr-clean" resident-views
q nr-child 1 env -u PS "${N[@]}" "$B" "$L/nr-child" c8b:stock
q nr-verdict 1 env PATH="$L/fakepy:$PATH" "${N[@]}" "$B" "$L/nr-verdict" resident-views
q nr-first 1 env -u PS "${N[@]}" "$B" "$L/nr-first" c8b:stock resident-views
q nr-usage 2 "${N[@]}" "$B"
# state-diff.py
q sd-clean 0 "${S[@]}" diff "$MINI" "$D" "$D" "$B" 4
q sd-child nz "${S[@]}" diff "$MINI" /bin/false "$D" "$B" 4
q sd-floor 1 "${S[@]}" diff "$MINI" "$D" "$D" "$B"
q sd-plant 1 "${S[@]}" diff "$MINI" "$D" "$PL" "$B" 4
q sd-first 1 "${S[@]}" diff "$L/sd-first" "$D" "$PL" "$B" 0
q sd-usage 2 "${S[@]}" diff "$MINI" "$D"
# M4 §9 R14: lazy-alloc profile, hist count, hist map forwarding, the realized membership skip
AM=tests/store/tierb/m4-arm.json AH=tests/store/tierb/m4-arm-hist.json LZ=(--profile lazy-alloc)
G=(python3 -I tests/store/tierb/m4-qual-logs.py)
printf '{"roles": {}, "trace": {}, "minima": {"f1r": {"lp_fvapi_Fvapi_Store_allocatedIds": [0, 0, 0]}}}\n' > "$L/minima.json"
python3 -I - "$AM" "$AH" "$L" <<'EOF2' || exit 2
import json, sys
am, ah, out = sys.argv[1:]
m = json.load(open(am))
for name, alloc in (("bind-u", ["lp_fvapi_Fvapi_Store_allocatedHas"]),
                    ("bind-x", ["lp_fvapi_Fvapi_Store_allocatedHas", "lp_fvapi_Fvapi_Store_latestRow"])):
    t = json.loads(json.dumps(m))
    t["roles"]["f1r"]["alloc"] = alloc
    json.dump(t, open(f"{out}/{name}.json", "w"))
h = json.load(open(ah))
h["trace"]["f1"]["A"][-1] += 1
json.dump(h, open(f"{out}/hist-trace.json", "w"))
EOF2
q d-minima-key 2 "${M[@]}" count f1r 100 "$D" "$B" --symbols "$L/minima.json"
q d-pure-floor 0 "${M[@]}" count f3c-pure 16 "$D" "$B"
q h-stock 0 "${M[@]}" hist f1 100 "$D" "$B"
q l-census 0 "${M[@]}" census f1r "$A" --symbols "$AM" "${LZ[@]}"
q l-bind-u 1 "${M[@]}" count f1r 100 "$A" "$B" --symbols "$L/bind-u.json" "${LZ[@]}"
q l-bind-x 1 "${M[@]}" count f1r 100 "$A" "$B" --symbols "$L/bind-x.json" "${LZ[@]}"
q h-clean 0 "${M[@]}" hist f1 100 "$A" "$B" --hist-symbols "$AH" "${LZ[@]}"
q h-skip 1 "${M[@]}" hist f1 100 "$AP" "$B" --hist-symbols "$AH" "${LZ[@]}"
"${R[@]}" "$A" "$B" "$P" "$L/fwd-clean" --hist-symbols "$AH" hist:f1 hist:f2 > "$L/fwd-clean.run" 2>&1
q fwd-clean 0 "${G[@]}" forward "$L/fwd-clean"
"${R[@]}" "$A" "$B" "$P" "$L/fwd-trace" --hist-symbols "$L/hist-trace.json" hist:f1 hist:f2 > "$L/fwd-trace.run" 2>&1
q fwd-trace 0 "${G[@]}" trace "$L/fwd-trace"
for c in f1r:100 W3:100 f3c:16 f3c-pure:16; do
  s=${c%%:*} x=${c#*:}
  q "l-clean-$s" 0 "${M[@]}" count "$s" "$x" "$A" "$B" --symbols "$AM" "${LZ[@]}"
  q "p-count-$s" 1 "${M[@]}" count "$s" "$x" "$AP" "$B" --symbols "$AM" "${LZ[@]}"
  q "p-skip-$s" 0 "${G[@]}" skip "$L/p-count-$s.log" "$L/l-clean-$s.log"
done
echo "m4-qual fails=$fails"
[ "$fails" -eq 0 ]
