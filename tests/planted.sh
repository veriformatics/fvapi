# shellcheck shell=bash
# Defects planted in the product itself, on vflab from the repo root (sourced by tests/{serve,client}/plants.sh): each =
# exact replacements (anchor count 1), then every check named beside it must end red. A check that is still green = not
# seen. The files are restored, the programs are the clean ones again. The sourcing script sets
#   FILES     every source that a plant may change
#   BUILD     what a plant rebuilds; PROGRAMS = the programs among it that a check runs
#   PROOF     the modules of the claims: check "proof" = they still build
#   CHOSEN    the plants to run, none = all; KEEP = a directory: no check, each plant's first program stays as KEEP/PLANT
# + defines seen CHECK DIR: rc 0 = green over the programs in DIR.
# shellcheck disable=SC2154
T=$(mktemp -d) failed=0
BIN=.lake/build/bin
declare -A CLEAN=()
restore() {
  local each
  for each in "${FILES[@]}"; do
    cmp -s "$T/clean/$each" "$each" || cp "$T/clean/$each" "$each" || { echo "restore: $each"; failed=1; }
  done
}
trap 'restore; rm -rf "$T"' EXIT
build() { lake build "$@" >"$T/build.log" 2>&1; }
sums() { (cd "$BIN" && sha256sum "${PROGRAMS[@]}"); }
for each in "${FILES[@]}"; do mkdir -p "$T/clean/$(dirname "$each")" && cp "$each" "$T/clean/$each" || exit 1; done
build "${BUILD[@]}" "${PROOF[@]}" || { tail -n 20 "$T/build.log"; exit 1; }
mkdir "$T/programs"
for each in "${PROGRAMS[@]}"; do cp "$BIN/$each" "$T/programs/"; done
clean=$(sums)
check_plant() { if [ "$1" = proof ]; then build "${PROOF[@]}"; else seen "$1" "$2"; fi; }
# plant NAME "CHECK ..." FILE OLD NEW [OLD NEW]...
plant() {
  local name=$1 checks=$2 file=$3 check rc line; shift 3
  [ ${#CHOSEN[@]} -eq 0 ] || [[ " ${CHOSEN[*]} " == *" $name "* ]] || return 0
  [ "$checks" != keep ] || [ -n "$KEEP" ] || return 0
  [ -z "$KEEP" ] || checks=
  for check in $checks; do
    [ -z "${CLEAN[$check]:-}" ] || continue
    CLEAN[$check]=1
    [ "$check" = proof ] || seen "$check" "$T/programs" >"$T/out" 2>&1 ||
      { echo "clean $check: red"; tail -n 5 "$T/out"; failed=1; return; }
  done
  restore
  python3 -I - "$file" "$@" <<'PY' || { echo "plant $name: anchor"; failed=1; return; }
import sys
path, *pairs = sys.argv[1:]
text = open(path, encoding="utf-8").read()
for old, new in zip(pairs[::2], pairs[1::2], strict=True):
    if text.count(old) != 1:
        sys.exit(3)
    text = text.replace(old, new)
open(path, "w", encoding="utf-8").write(text)
PY
  build "${BUILD[@]}" || { echo "plant $name: build"; grep -A4 error "$T/build.log" | head -n 12; failed=1; return; }
  [ -z "$KEEP" ] || cp "$BIN/${PROGRAMS[0]}" "$KEEP/$name"
  for check in $checks; do
    check_plant "$check" "$BIN" >"$T/out" 2>&1; rc=$?
    [ "$check" != proof ] || cp "$T/build.log" "$T/out"
    line=$(grep -E '^FAIL|: FAIL|FAILED|^error:' "$T/out" | head -n 1 | cut -c1-150)
    if [ "$rc" -eq 0 ]; then echo "plant $name: $check saw nothing"; failed=1
    else echo "plant $name fired: $check rc=$rc $line"; fi
  done
}
# The last word: planted NAME.
planted() {
  restore
  build "${BUILD[@]}" || failed=1
  [ "$(sums)" = "$clean" ] || { echo "restore: another program"; failed=1; }
  echo "$1-plants $([ $failed -eq 0 ] && echo pass || echo FAIL)"
  exit $failed
}
