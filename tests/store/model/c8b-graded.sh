#!/usr/bin/env bash
# C8b graded jobs (law `.claude/rules/c8b.md`), from the repo root on vflab:
#   tools/vflab-run env R=3 PS=… VS=… … bash tests/store/model/c8b-graded.sh MODE
# stock    = the §2 set: 18 groups + P5-n2 on the stock driver, P7h + its decoded values, P5 ×4 on B1, the P6 observer
#            plants (`sub-free`); selftest, census, oncectl + N1 `once` (stock, B1) first.
# b2       = the 22 registered groups under B2 (`plant … b2`); selftest + census(B2) first.
# variants = B1 + B2 rebuilt from stock (c8b-variants.py, ceiling 1,583), IR + plant bodies saved; the workspace
#            returns to stock (driver sha + IR cmp-equal).
# bridge   = census + count + routes ×22 on B2 (counts + routes alone: no byte field).
# Identities = required env sha prefixes (≥ 8 hex), printed + asserted before any attach (exit 3); LC = the
# toolchain commit, LS = sha256 of the printed `lib` lines (the driver's resolved libraries + 16-hex shas). Output
# .lake/c8b-run-MODE, never .lake/c8b-b1 | c8b-b2 (the frozen variant binaries). Last line `c8b MODE bad=N`; exit 1
# iff bad > 0 (a step's rc ≠ 0, the initial `lake build` included: matching stale outputs never mask a failed build;
# a P7h value decode rc ≠ 0, a rebuilt binary | IR file ≠ its want, B2 missing,
# plant logs ≠ 22·R) or MODE | a required env value is missing (bash `:?`: no `c8b` line); 2 = unknown MODE,
# 3 = identity, 4 = a group count.
set -u
mode=${1:?MODE: stock | b2 | variants | bridge}
G=tests/store/model; D=.lake/build/bin/fvapi; C=.lake/build/bin/fvapi-store-fresh-controls
IP=.lake/build/bin/fvapi-store-input-probe; BL=${BL:-.lake/blind}; R=${R:-3}
B1=${B1:-.lake/c8b-b1/fvapi}; B2=${B2:-.lake/c8b-b2/fvapi}; CEIL=1583
O=.lake/c8b-run-$mode; bad=0; idbad=0
# Arrays, never a GROUPS variable: bash ignores an assignment to GROUPS (graded-b2 v0 ran `plant 1000 b2` alone).
STOCK=(P1a P1b P2 P3 P3c P4-0 P4-1 P4-4 P4-2of4 P6-high P6-low P7-same1 P7-same2 P7-same4 P7-dist1 P7-dist2 P7-dist4
       P5-n2)
B2G=(P1a P1b P2 P3 P3c P4-0 P4-1 P4-4 P4-2of4 P5-n2 P5-n3 P5-n4 P5-n5 P6-high P6-low P7-same1 P7-same2 P7-same4
     P7-dist1 P7-dist2 P7-dist4 P7h)
if [ "${#STOCK[@]}" -ne 18 ] || [ "${#B2G[@]}" -ne 22 ]; then echo "ABORT groups ${#STOCK[@]} ${#B2G[@]}"; exit 4; fi
case $mode in stock | b2 | variants | bridge) ;; *) echo "ABORT mode $mode"; exit 2 ;; esac

sha() { sha256sum "$1" | cut -c1-64; }
blind() { find "$BL" -type f -name '*.py' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -c1-64; }
# want NAME SHA PREFIX: prints NAME + 16 hex; a prefix < 8 hex or a mismatch = ABORT (after every identity printed)
want() {
  printf '%s %s\n' "$1" "${2:0:16}"
  if [ "${#3}" -lt 8 ] || [ "${2#"$3"}" = "$2" ]; then echo "ABORT identity $1 ${2:0:16} want $3"; idbad=1; fi
}
# libs DRIVER: criterion T2's runtime identities, printed + asserted (toolchain commit LC, lib-line hash LS)
libs() {
  local v l
  v=$(lean --version 2>&1 | head -1); echo "toolchain $v"
  l=$(ldd "$1" 2>&1 | awk '{ if ($2 == "=>") print $1, $3; else print $1, $1 }' | while read -r name path; do
    if [ -f "$path" ]; then echo "lib $name $path $(sha "$path" | cut -c1-16)"; else echo "lib $name -"; fi
  done)
  printf '%s\n' "$l"
  want toolchain "$(printf '%s\n' "$v" | sed -n 's/.* commit \([0-9a-f]*\),.*/\1/p')" "$LC"
  want libs "$(printf '%s\n' "$l" | sha256sum | cut -c1-64)" "$LS"
}
# step NAME LOG CMD…: CMD > LOG; prints rc, seconds + the log's last line (+ ≤ 5 MISMATCH/DIFF lines); rc ≠ 0 counts
step() {
  local name=$1 log=$2 s rc
  shift 2
  s=$(date +%s); "$@" > "$log" 2>&1; rc=$?
  echo "$name rc=$rc $(( $(date +%s) - s ))s :: $(tail -1 "$log" | cut -c1-140)"
  grep -E ' (MISMATCH|DIFF) ' "$log" | head -5 | cut -c1-300
  if [ "$rc" -ne 0 ]; then bad=$((bad + 1)); fi
  return "$rc"
}
# match NAME FILE PREFIX: a result identity (a rebuilt binary): ok | DIFF, DIFF counts
match() {
  local s
  s=$(sha "$2")
  if [ "${#3}" -ge 8 ] && [ "${s#"$3"}" != "$s" ]; then echo "$1 ${s:0:16} want $3 ok"
  else echo "$1 ${s:0:16} want $3 DIFF"; bad=$((bad + 1)); fi
}
probe() { python3 -I "$G/c8b-probe.py" "$@"; }

mkdir -p "$O"; rm -rf "${O:?}"/*
case $mode in
stock)
  : "${PS:?}" "${VS:?}" "${OS:?}" "${DS:?}" "${BS:?}" "${CS:?}" "${BT:?}" "${LC:?}" "${LS:?}"
  step build "$O/build.log" lake build fvapi fvapi-store-input-probe fvapi-store-fresh-controls
  want probe "$(sha "$G/c8b-probe.py")" "$PS"; want variants "$(sha "$G/c8b-variants.py")" "$VS"
  want observer "$(sha "$G/fresh-observe.py")" "$OS"; want driver "$(sha "$D")" "$DS"; want b1 "$(sha "$B1")" "$BS"
  want controls "$(sha "$C")" "$CS"; want blind "$(blind)" "$BT"; libs "$D"
  if [ "$idbad" -ne 0 ]; then exit 3; fi
  step selftest "$O/selftest.log" probe selftest
  step census "$O/census.log" probe census "$D"
  step oncectl "$O/oncectl.log" probe oncectl "$C"
  step "once stock" "$O/once.log" probe once "$D" "$BL" "${STOCK[@]}" P7h
  grep -E '^once static' "$O/once.log" | cut -c1-160
  step "once b1" "$O/once-b1.log" probe once "$B1" "$BL" P5-n2 P5-n3 P5-n4 P5-n5
  grep -E '^once static' "$O/once-b1.log" | cut -c1-160
  for i in $(seq 1 "$R"); do
    Q=$O/r$i; mkdir -p "$Q"
    for g in "${STOCK[@]}"; do step "r$i run $g" "$Q/run-$g.log" probe run "$g" "$D" "$BL"; done
    step "r$i run P7h" "$Q/run-P7h.log" probe run P7h "$D" "$BL" --header "$Q/p7h-header.json"
    for f in "$Q"/p7h-header.json "$Q"/p7h-header.json.cmd*; do
      v=$("$IP" value "$f"); rc=$?
      echo "r$i value $(basename "$f") bytes=$(wc -c < "$f") :: $v rc=$rc"
      if [ "$rc" -ne 0 ]; then bad=$((bad + 1)); fi
    done
    for n in 2 3 4 5; do step "r$i run P5-n$n b1" "$Q/run-P5-n$n-b1.log" probe run "P5-n$n" "$B1" "$BL"; done
    for g in P6-high P6-low; do
      step "r$i plant $g sub-free" "$Q/plant-$g-sub-free.log" probe plant "$g" "$D" "$BL" sub-free
    done
  done
  ;;
b2)
  : "${PS:?}" "${VS:?}" "${OS:?}" "${DS:?}" "${BS:?}" "${B2SHA:?}" "${BT:?}" "${LC:?}" "${LS:?}"
  step build "$O/build.log" lake build fvapi
  want probe "$(sha "$G/c8b-probe.py")" "$PS"; want variants "$(sha "$G/c8b-variants.py")" "$VS"
  want observer "$(sha "$G/fresh-observe.py")" "$OS"; want driver "$(sha "$D")" "$DS"; want b1 "$(sha "$B1")" "$BS"
  want b2 "$(sha "$B2")" "$B2SHA"; want blind "$(blind)" "$BT"; libs "$B2"
  if [ "$idbad" -ne 0 ]; then exit 3; fi
  step selftest "$O/selftest.log" probe selftest
  step "census b2" "$O/census.log" probe census "$B2"
  for i in $(seq 1 "$R"); do
    Q=$O/r$i; mkdir -p "$Q"
    for g in "${B2G[@]}"; do step "r$i plant $g b2" "$Q/plant-$g-b2.log" probe plant "$g" "$B2" "$BL" b2; done
  done
  n=$(find "$O" -name 'plant-*-b2.log' | wc -l); echo "plant logs $n want $((22 * R))"
  if [ "$n" -ne $((22 * R)) ]; then bad=$((bad + 1)); fi
  ;;
variants)
  : "${VS:?}" "${DS:?}" "${BS:?}" "${B2SHA:?}"
  want variants "$(sha "$G/c8b-variants.py")" "$VS"
  step "stock build" "$O/build0.log" lake build fvapi
  want driver "$(sha "$D")" "$DS"
  if [ "$idbad" -ne 0 ]; then exit 3; fi
  cp Fvapi/Store/DevRuntime.lean "$O/DevRuntime.lean.stock"; cp Fvapi/Store/Queue.lean "$O/Queue.lean.stock"
  cp -r .lake/build/ir "$O/ir.stock"
  restore() {
    cp "$O/DevRuntime.lean.stock" Fvapi/Store/DevRuntime.lean; cp "$O/Queue.lean.stock" Fvapi/Store/Queue.lean
  }
  trap restore EXIT
  for v in b1 b2; do
    restore
    step "$v edit" "$O/edit-$v.log" python3 -I "$G/c8b-variants.py" . "$v" "$CEIL"
    for m in DevRuntime Queue; do
      cp "Fvapi/Store/$m.lean" "$O/$m.lean.$v"
      echo "src $v $m changed-lines=$(diff "$O/$m.lean.stock" "Fvapi/Store/$m.lean" | grep -c '^[<>]')"
    done
    if ! step "$v build" "$O/build-$v.log" lake build fvapi; then
      grep -iE 'error|warning' "$O/build-$v.log" | head -20; break
    fi
    mkdir -p "$O/$v"; cp "$D" "$O/$v/fvapi"
  done
  if [ -f "$O/b1/fvapi" ]; then match "b1 driver" "$O/b1/fvapi" "$BS"; fi
  if [ -f "$O/b2/fvapi" ]; then
    match "b2 driver" "$O/b2/fvapi" "$B2SHA"; cp -r .lake/build/ir "$O/ir.b2"
    diff -rq "$O/ir.stock" "$O/ir.b2" > "$O/ir-files.diff"; echo "ir changed files=$(grep -c . "$O/ir-files.diff")"
    awk '/^Files/ {print $2}' "$O/ir-files.diff" | while read -r f; do
      rel=${f#"$O"/ir.stock/}; out=$O/ir-${rel//\//_}.diff
      diff "$O/ir.stock/$rel" "$O/ir.b2/$rel" > "$out"; echo "ir $rel changed-lines=$(grep -c '^[<>]' "$out")"
    done
    ext() { awk -v N="$2" 'index($0, N"(") && $0 !~ /;$/ && !f && ($0 ~ /^LEAN_EXPORT/ || $0 ~ /^static/) {f=1; d=0}
      f { print; n=gsub(/\{/,"{"); m=gsub(/\}/,"}"); d+=n-m; if (d==0 && (n>0||m>0)) {f=0; exit} }' "$1" > "$3"; }
    P=lp_fvapi___private_Fvapi_Store_DevRuntime_0__Fvapi_Store_DevRuntime_; mkdir -p "$O/bodies"
    for v in stock b2; do
      for fn in modelBatch modelDrainPrefix enqueue; do
        ext "$O/ir.$v/Fvapi/Store/DevRuntime.c" "$P$fn" "$O/bodies/$v-$fn.c"
      done
      ext "$O/ir.$v/Fvapi/Store/Queue.c" lp_fvapi___private_Fvapi_Store_Queue_0__Fvapi_Store_fittingPrefix \
        "$O/bodies/$v-fittingPrefix.c"
    done
    echo "bodies $(wc -l "$O"/bodies/*.c | tr '\n' ' ')"
  else
    echo "b2 driver missing"; bad=$((bad + 1))
  fi
  restore; trap - EXIT
  step "stock rebuild" "$O/rebuild.log" lake build fvapi
  match stock "$D" "$DS"
  for f in DevRuntime.c Queue.c DevRuntime.c.o.export Queue.c.o.export; do
    if cmp -s "$O/ir.stock/Fvapi/Store/$f" ".lake/build/ir/Fvapi/Store/$f"; then echo "ir $f restored"
    else echo "ir $f DIFFERS"; bad=$((bad + 1)); fi
  done
  ;;
bridge)
  : "${PS:?}" "${B2SHA:?}" "${BT:?}" "${LC:?}" "${LS:?}"
  want probe "$(sha "$G/c8b-probe.py")" "$PS"; want b2 "$(sha "$B2")" "$B2SHA"; want blind "$(blind)" "$BT"
  libs "$B2"
  if [ "$idbad" -ne 0 ]; then exit 3; fi
  step "census b2" "$O/census.log" probe census "$B2"
  for g in "${B2G[@]}"; do
    step "count $g b2" "$O/count-$g.log" probe count "$g" "$B2" "$BL"
    step "routes $g b2" "$O/routes-$g.log" probe routes "$g" "$B2" "$BL"
  done
  ;;
esac
echo "c8b $mode bad=$bad"
[ "$bad" -eq 0 ]
