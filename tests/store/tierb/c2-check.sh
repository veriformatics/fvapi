#!/usr/bin/env bash
# Did the meaning of an accepted store theorem change since a base tree (docs/contracts/U4A-tierb.md C2 + R-a/R-b/R-c)?
# From the repo root on vflab, tools/vflab-run bash tests/store/tierb/c2-check.sh ...
#   --write-base DIR    this tree becomes the base: DIR/{m1-base.tsv,spec-base.sha256,census-base.tsv} + an empty approved.tsv
#   --base DIR [--approved FILE] [--plant rc|missing|root|census|reversal|stale]    FILE: DIR/approved.tsv unless named
# Steps, each rc printed + kept: build the M1 module targets + Fvapi; StatementClosure -> NEW manifest; StateCensus -> CNEW;
# reversal.py (R-a vs m1-base.tsv, R-b vs spec-base.sha256, R-c vs census-base.tsv); AxiomAudit (M1 roots + m1.txt's `theorem`
# names + approved equivalence theorems). Final rc = 1 iff any step rc != 0 (the first failure is kept; later steps still run,
# none resets it); 2 = usage. Plants, one per child-command class: rc = a nonexistent build target (later steps pass on the
# built oleans: early failure kept); root = an extra nonexistent closure root; census = a nonexistent census import (command
# rc); reversal = a base copy with one decl's type hash changed (R-a verdict); stale = the same + an approval of that decl
# pinned to something else (R-a stale approval); missing = AxiomAudit --plant-missing (audit verdict).
# Outputs: .lake/tierb-c2/{new.tsv,census.tsv}.
set -uo pipefail
T=tests/store/tierb O=.lake/tierb-c2
usage() { echo "usage: c2-check.sh --write-base DIR | --base DIR [--approved FILE] [--plant rc|missing|root|census|reversal|stale]" >&2; exit 2; }
data='' approved='' plant='' keep=''
while [ $# -gt 0 ]; do
  case "$1" in
    --base) data=${2:?}; shift 2 ;;
    --write-base) data=${2:?} keep=1; shift 2 ;;
    --approved) approved=${2:?}; shift 2 ;;
    --plant) plant=${2:?}; shift 2 ;;
    *) usage ;;
  esac
done
case "$plant" in ''|rc|missing|root|census|reversal|stale) ;; *) echo "c2-check: unknown plant $plant" >&2; exit 2 ;; esac
[ -n "$data" ] || usage
approved=${approved:-$data/approved.tsv}
if [ -n "$keep" ]; then
  [ ! -e "$data/m1-base.tsv" ] || { echo "c2-check: $data holds a base" >&2; exit 2; }
else
  for f in "$approved" "$data"/{m1-base.tsv,spec-base.sha256,census-base.tsv}; do
    [ -f "$f" ] || { echo "c2-check: no file $f" >&2; exit 2; }
  done
fi
mkdir -p "$O" && rm -f "$O"/{new.tsv,census.tsv,m1-base-plant.tsv,approved-plant.tsv} || exit 2
M=$(sed -n 's/^modules //p' $T/m1.txt)
mapfile -t R < <(sed -n 's/^root //p' $T/m1.txt)
[ -n "$M" ] && [ "${#R[@]}" -gt 0 ] || { echo "c2-check: empty m1.txt" >&2; exit 2; }
fail=0
step() {
  local name=$1; shift
  "$@"; local rc=$?
  echo "c2 step $name rc=$rc"
  [ "$rc" -eq 0 ] || fail=1
}
extra=() audit=() base=$data/m1-base.tsv cmods=Fvapi
case "$plant" in
  rc) extra=(Fvapi.TierB.PlantedMissingModule) ;;
  root) R+=(Fvapi.TierB.plantedMissingRoot) ;;
  missing) audit=(--plant-missing) ;;
  census) cmods=Fvapi,Fvapi.TierB.NoSuchModule ;;
  reversal|stale)
    base=$O/m1-base-plant.tsv
    awk -F'\t' 'BEGIN { OFS = "\t" } !d && $1 == "decl" { $4 = "planted"; d = 1 } 1' "$data/m1-base.tsv" > "$base" || exit 2 ;;
esac
if [ "$plant" = stale ]; then
  { cat "$approved" && awk -F'\t' -v theorem="${R[0]}" '$1 == "decl" { print $2 "\t" theorem "\tplant\tplanted"; exit }' "$base"; } \
    > "$O/approved-plant.tsv" || exit 2
  approved=$O/approved-plant.tsv
fi
# M = a comma list of module targets, word-split on purpose.
# shellcheck disable=SC2086
step build lake build ${M//,/ } Fvapi "${extra[@]}"
# The single-quoted scripts expand in the child bash ($0, $1, $@).
# shellcheck disable=SC2016
step closure bash -c 'lake env lean --run "$0" "$1" "${@:2}" > "'"$O"'/new.tsv"' $T/StatementClosure.lean "$M" "${R[@]}"
# shellcheck disable=SC2016
step census bash -c 'lake env lean --run "$0" "$1" > "'"$O"'/census.tsv"' $T/StateCensus.lean "$cmods"
if [ -n "$keep" ]; then
  if [ $fail -eq 0 ] && mkdir -p "$data" && cp "$O/new.tsv" "$data/m1-base.tsv" && cp "$O/census.tsv" "$data/census-base.tsv" \
    && find FvapiSpec/Store -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > "$data/spec-base.sha256" && : > "$data/approved.tsv"
  then echo "c2-check base=$data declarations=$(grep -c '^decl' "$data/m1-base.tsv")"; exit 0; fi
  echo "c2-check: no base written" >&2; exit 1
fi
step reversal python3 -I $T/reversal.py "$base" "$O/new.tsv" "$approved" --spec "$data/spec-base.sha256" \
  --census "$data/census-base.tsv" "$O/census.tsv"
step audit lake env lean --run tools/lean/AxiomAudit.lean "$M" --m1 $T/m1.txt --approved "$approved" "${audit[@]}"
echo "c2-check plant=${plant:-none} verdict=$([ $fail -eq 0 ] && echo pass || echo FAIL)"
exit $fail
