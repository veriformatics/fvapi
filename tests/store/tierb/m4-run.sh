#!/usr/bin/env bash
# Tier B M4 cell runner (docs/contracts/U4A-tierb-m4.md §2 + §3): every frozen cell, one at a time (observer law: no
# observer beside a build), from the repo root on vflab. Usage:
#   bash tests/store/tierb/m4-run.sh DRIVER BLIND PROBE OUT [--symbols FILE] [--profile P] [--hist-symbols HFILE]
#     [CELL...]   (default = every cell)
# DRIVER = the store driver, PROBE = its `fvapi-store-m4-reader-probe` build, FILE = the arm's role map + traces
# (m4-probe.py --symbols), P = the acceptance profile (stock | lazy-alloc, M4 §9 R14), HFILE = the arm's hist-probe map
# (f1/f2 cells; absent = hist-probe's stock map). Cells: census:SHAPE + count:SHAPE (the count receipts: count at
# each point of `cgrid`), histcount:f1|f2 (m4-probe.py hist), sweep:SHAPE (the M4 grid + expectation), repeat:SHAPE
# (R = 3 at the grid's first point), rp:n2s:CASE:TARGET, rp:n3s:MODE, rp:t1err, hist:f1, hist:f2, countsweep:SHAPE (the
# section A post-fix cells: `count` per grid point + per-phase entry counts flat over X | a measure shape's prediction).
# A `SHAPE@N` cell = that shape's second fixed-NEW-width stratum (M4 §9 R10: flat within a stratum, never across):
# T1 {100,400,900} + T1@4 {1000,1010,1020}; rp:t1err {10², 900} + rp:t1err@4 {1000, 1020}.
# Per cell `m4cell CELL rc=N verdict=yes|no log=...`; a cell passes iff rc 0 AND its verdict line reports zero bad.
# Exit 0 iff every selected cell passes; 1 = any cell failed (never reset by a later clean cell); 2 = usage.
set -u
[ $# -ge 4 ] || { echo "usage: m4-run.sh DRIVER BLIND PROBE OUT [--symbols FILE] [CELL...]" >&2; exit 2; }
drv=$1 blind=$2 probe=$3 out=$4
shift 4
sym=() prof=() hsym=()
while [ $# -gt 0 ]; do
  case $1 in
    --symbols) [ $# -ge 2 ] || exit 2; sym=(--symbols "$2"); shift 2 ;;
    --profile) [ $# -ge 2 ] || exit 2; prof=(--profile "$2"); shift 2 ;;
    --hist-symbols) [ $# -ge 2 ] || exit 2; hsym=(--hist-symbols "$2"); shift 2 ;;
    *) break ;;
  esac
done
# Model cells stop at the model backend's feasible maximum (its 1,024-name temporaries tape: M4 §2 ruling); the
# `-pure` cells carry the frozen grids on the pure backend (same readers + writers, one pass).
declare -A grid=([f1r]="100,1000,10000" [f1r-pure]="100,1000,10000" [W3]="100,200,300" [f3a]="16,64" [f3b]="16,64"
  [f3c]="16,64" [f3a-pure]="16,64,256" [f3b-pure]="16,64,256" [f3c-pure]="16,64,256" [f4w]="8,64" [f4w-pure]="8,64,512"
  [f4o]="0,1024" [f4r]="8,64" [f4r-pure]="8,512" [N6-A]="8,64" [N6-A-pure]="8,64,512" [T1]="100,400,900" [T1@4]="1000,1010,1020"
  [T1-op]="1,2" [T1-opN]="25632,25662,51232,51262" [T1-opC]="25663,25664,51263,51264" [T1-by]="128,512" [T2]="100,200,300" [T3]="100,1000,10000"
  [QA-obp-fix]="8,32" [QA-coal-fix]="8,32" [QA-coalm-fix]="8,32" [QA-arev-fix]="8,32" [QA-H-fix]="8,32" [QA-arevB]="8,32"
  [QA-replay-fix]="8,32" [QA-replay-hit-fix]="8,32" [QA-alloc-fix]="8,32" [QA-collide-o-fix]="8,32"
  [QA-collide-x-fix]="8,32" [QA-collide-a-fix]="8,32" [QA-noalloc-fix]="8,32" [QA-ovf-fix]="8,32"
  [QA-ovfn-fix]="8,32" [QA-ovfa-fix]="8,32" [QA-ovfB-fix]="8,32" [QA-ovf0-fix]="8,32"
  [QA-atte-fix]="8,32" [QA-atth-fix]="8,32" [QA-attn-fix]="8,32" [QA-attk-fix]="8,32" [QA-attx-fix]="8,32"
  [QA-attR-e]="8,32" [QA-attR-n]="8,32" [QA-meanq]="8,32" [QA-meana]="8,32" [QA-meanr]="8,32" [QA-meanf]="8,32"
  [QA-meand]="8,32" [QA-meanxe]="8,32" [QA-meanxd]="8,32" [QA-attR6-e]="8,32" [QA-attR6-n]="8,32"
  [QA-enthit-fix]="8,32" [QA-enthitn-fix]="8,32" [QA-entchk-fix]="8,32"
  [QA-entchkc-fix]="8,32" [QA-entmiss-fix]="8,32" [QA-entadm-fix]="8,32"
  [QA-entadmn-fix]="8,32" [QA-entdup-fix]="8,32" [QA-issold-fix]="8,32"
  [QA-issmiss-fix]="8,32" [QA-rcptnew-fix]="8,32" [QA-rcptdup-fix]="8,32" [QA-p17terms-fix]="8,32"
  [QA-bascur-fix]="8,32" [QA-baschk-fix]="8,32" [QA-bassem-fix]="8,32" [QA-bashisd-fix]="8,32"
  [QA-bashiso-fix]="8,32" [QA-basmid-fix]="8,32" [QA-baswork-fix]="8,32" [QA-basstale-fix]="8,32"
  [QA-basold-fix]="8,32" [QA-chalm-fix]="8,32" [QA-chalh-fix]="8,32" [QA-chald-fix]="8,32"
  [QA-chalnew-fix]="8,32" [QA-provd-fix]="8,32" [QA-provm-fix]="8,32" [QA-provh-fix]="8,32")
order=(f1r f1r-pure W3 f3a f3b f3c f3a-pure f3b-pure f3c-pure f4w f4w-pure f4o f4r f4r-pure N6-A N6-A-pure T1 T1@4
  T1-op T1-opN T1-opC T1-by T2 T3)
# Count points (one per shape; T1-op's two setups register one trace each; T1@4 = T1's second stratum).
declare -A cgrid=([T1-op]="1 2")
all=()
for s in "${order[@]}"; do [ "$s" = T1@4 ] || all+=("census:$s" "count:$s"); done
all+=(histcount:f1 histcount:f2 hist:f1 hist:f2)
for s in "${order[@]}"; do all+=("sweep:$s" "repeat:$s"); done
# Section A post-fix cells (SW-A3, SW-A2, SW-A4, SW-A7, SW-A6, SW-A1, SW-A5, SW-A8): census + countsweep (WORK = per-phase entry counts over
# X; their allocation is not flat by design: path copies + part settles, so no sweep/repeat cells). On drivers before
# the row's fix they fail by design. QA-attD (a cross-driver equality of two drivers' counts) stays out. Cells whose
# roles name a symbol a later row switched fail by design on that row's drivers until review row 71's section A map
# rebinds them: the SW-A3 cells' unboxed observe (boxed alone from SW-A2's driver on), QA-attR-e/-n's meaning-side
# rowValue → attemptCount fold (SW-A6's row arm takes the exact A7 encoder; QA-attR6-e/-n measure that R15 term).
aorder=(QA-obp-fix QA-coal-fix QA-coalm-fix QA-arev-fix QA-H-fix QA-arevB QA-replay-fix QA-replay-hit-fix QA-alloc-fix
  QA-collide-o-fix QA-collide-x-fix QA-collide-a-fix QA-noalloc-fix QA-ovf-fix QA-ovfn-fix QA-ovfa-fix QA-ovfB-fix
  QA-ovf0-fix QA-atte-fix QA-atth-fix QA-attn-fix QA-attk-fix QA-attx-fix QA-attR-e QA-attR-n QA-meanq QA-meana
  QA-meanr QA-meanf QA-meand QA-meanxe QA-meanxd QA-attR6-e QA-attR6-n QA-enthit-fix QA-enthitn-fix QA-entchk-fix
  QA-entchkc-fix QA-entmiss-fix QA-entadm-fix QA-entadmn-fix QA-entdup-fix QA-issold-fix QA-issmiss-fix
  QA-rcptnew-fix QA-rcptdup-fix QA-p17terms-fix QA-bascur-fix QA-baschk-fix QA-bassem-fix QA-bashisd-fix
  QA-bashiso-fix QA-basmid-fix QA-baswork-fix QA-basstale-fix QA-basold-fix QA-chalm-fix QA-chalh-fix QA-chald-fix
  QA-chalnew-fix QA-provd-fix QA-provm-fix QA-provh-fix)
for s in "${aorder[@]}"; do all+=("census:$s" "countsweep:$s"); done
for c in chain gap dup ooo; do for t in newest oldest absent; do all+=("rp:n2s:$c:$t"); done; done
all+=(rp:n3s:a rp:n3s:b rp:t1err rp:t1err@4)
[ $# -gt 0 ] && sel=("$@") || sel=("${all[@]}")
mkdir -p "$out" || exit 2
P="python3 -I tests/store/tierb/m4-probe.py"
bad=0
for cell in "${sel[@]}"; do
  log="$out/${cell//:/-}.log"
  case $cell in
    hist:f1) pat='^hist f1 sweep expect=flat bad=0$'
      python3 -I tests/store/model/hist-probe.py sweep f1 100,1000,10000 "$drv" "$blind" --expect flat \
        ${hsym[@]:+--symbols "${hsym[1]}"} > "$log" 2>&1 ;;
    hist:f2) pat='^hist f2 sweep expect=flat bad=0$'
      python3 -I tests/store/model/hist-probe.py sweep f2 100,200,300 "$drv" "$blind" --expect flat \
        ${hsym[@]:+--symbols "${hsym[1]}"} > "$log" 2>&1 ;;
    histcount:f1|histcount:f2) s=${cell#histcount:}; pat="^m4 hist $s H=100 count verdict=ok$"
      $P hist "$s" 100 "$drv" "$blind" "${hsym[@]}" "${prof[@]}" > "$log" 2>&1 ;;
    census:*) s=${cell#census:}; [ -n "${grid[$s]:-}" ] || { echo "m4cell $cell unknown"; bad=$((bad + 1)); continue; }
      pat="^m4 census $s missing=0$"
      $P census "$s" "$drv" "${sym[@]}" "${prof[@]}" > "$log" 2>&1 ;;
    count:*) s=${cell#count:}; [ -n "${grid[$s]:-}" ] || { echo "m4cell $cell unknown"; bad=$((bad + 1)); continue; }
      pts=${cgrid[$s]:-${grid[$s]%%,*}} rc=0
      : > "$log"
      for x in $pts; do $P count "$s" "$x" "$drv" "$blind" "${sym[@]}" "${prof[@]}" >> "$log" 2>&1 || rc=1; done
      n=$(grep -cE "^m4 $s X=[0-9]+ count bad=0$" "$log")
      if [ "$rc" -eq 0 ] && [ "$n" -eq "$(wc -w <<< "$pts")" ]; then verdict=yes; else verdict=no; fi
      echo "m4cell $cell rc=$rc verdict=$verdict log=$log"
      if [ "$rc" -ne 0 ] || [ "$verdict" != yes ]; then bad=$((bad + 1)); fi
      continue ;;
    sweep:*) s=${cell#sweep:}; [ -n "${grid[$s]:-}" ] || { echo "m4cell $cell unknown"; bad=$((bad + 1)); continue; }
      pat="^m4 ${s%%@*} sweep expect=[a-z-]+ (bad=0|ok)$"
      $P sweep "${s%%@*}" "${grid[$s]}" "$drv" "$blind" "${sym[@]}" "${prof[@]}" > "$log" 2>&1 ;;
    countsweep:*) s=${cell#countsweep:}; [ -n "${grid[$s]:-}" ] || { echo "m4cell $cell unknown"; bad=$((bad + 1)); continue; }
      pat="^m4 $s countsweep expect=[a-z]+ bad=0$"
      $P countsweep "$s" "${grid[$s]}" "$drv" "$blind" "${sym[@]}" "${prof[@]}" > "$log" 2>&1 ;;
    repeat:*) s=${cell#repeat:}; [ -n "${grid[$s]:-}" ] || { echo "m4cell $cell unknown"; bad=$((bad + 1)); continue; }
      pat="^m4 ${s%%@*} X=[0-9]+ repeat bad=0$"
      $P repeat "${s%%@*}" "${grid[$s]%%,*}" "$drv" "$blind" "${sym[@]}" "${prof[@]}" > "$log" 2>&1 ;;
    rp:n2s:*) rest=${cell#rp:n2s:}; pat='^m4-rd n2s expect=exact=0 bad=0$'
      $P rp n2s 100,1000,10000,100000 "${rest%%:*}" "${rest#*:}" "$probe" --expect exact=0 > "$log" 2>&1 ;;
    rp:n3s:*) pat='^m4-rd n3s expect=flat bad=0$'
      $P rp n3s 100,1000,10000,100000 "${cell#rp:n3s:}" "$probe" > "$log" 2>&1 ;;
    rp:t1err) pat='^m4-rd t1err expect=flat bad=0$'
      $P rp t1err 100,900 "$drv" "$blind" "$probe" > "$log" 2>&1 ;;
    rp:t1err@4) pat='^m4-rd t1err expect=flat bad=0$'
      $P rp t1err 1000,1020 "$drv" "$blind" "$probe" > "$log" 2>&1 ;;
    *) echo "m4cell $cell unknown"; bad=$((bad + 1)); continue ;;
  esac
  rc=$?
  if grep -qE "$pat" "$log"; then verdict=yes; else verdict=no; fi
  echo "m4cell $cell rc=$rc verdict=$verdict log=$log"
  if [ "$rc" -ne 0 ] || [ "$verdict" != yes ]; then bad=$((bad + 1)); fi
done
echo "m4-run bad=$bad"
[ "$bad" -eq 0 ]
