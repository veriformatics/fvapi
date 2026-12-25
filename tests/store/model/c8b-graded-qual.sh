#!/usr/bin/env bash
# C10 qualification of c8b-graded.sh's build accounting (law `.claude/rules/c8b.md`), from the repo root:
#   bash tests/store/model/c8b-graded-qual.sh [RUNNER]   (default tests/store/model/c8b-graded.sh)
# Runs RUNNER's b2 mode (R=1) in a scratch tree of stubs: `lake` exits LAKE_RC, every probe step exits 0, every identity
# matches. clean (LAKE_RC=0) must exit 0; build plant (LAKE_RC=1: the build fails, the stale outputs still match) must
# exit 1. Prints one line per case; rc 0 iff both hold, 1 otherwise.
set -u
runner=$(readlink -f "${1:-tests/store/model/c8b-graded.sh}")
[ -f "$runner" ] || { echo "qual: no runner $runner"; exit 2; }
work=$(mktemp -d /tmp/c8b-qual.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/bin" "$work/tree/tests/store/model" "$work/tree/.lake/build/bin" "$work/tree/.lake/c8b-b1" \
  "$work/tree/.lake/c8b-b2" "$work/tree/.lake/blind"
for f in c8b-probe.py c8b-variants.py fresh-observe.py; do printf '# stub %s\n' "$f" > "$work/tree/tests/store/model/$f"; done
for f in build/bin/fvapi c8b-b1/fvapi c8b-b2/fvapi; do printf 'stub %s\n' "$f" > "$work/tree/.lake/$f"; done
printf '# stub case\n' > "$work/tree/.lake/blind/case.py"
cat > "$work/bin/lake" <<'STUB'
#!/usr/bin/env bash
echo "stub lake $*"; exit "${LAKE_RC:-0}"
STUB
cat > "$work/bin/lean" <<'STUB'
#!/usr/bin/env bash
echo "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit 0123456789ab, Release)"
STUB
printf '#!/usr/bin/env bash\n' > "$work/bin/ldd"
chmod +x "$work/bin/lake" "$work/bin/lean" "$work/bin/ldd"
s() { sha256sum "$work/tree/$1" | cut -c1-64; }
blind=$(cd "$work/tree" && find .lake/blind -type f -name '*.py' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum |
  sha256sum | cut -c1-64)
libs=$(printf '%s\n' "" | sha256sum | cut -c1-64)
fail=0
for case in clean:0:0 build-plant:1:1; do
  IFS=: read -r name lakerc want <<< "$case"
  (cd "$work/tree" && PATH="$work/bin:$PATH" LAKE_RC=$lakerc R=1 PS=$(s tests/store/model/c8b-probe.py) \
    VS=$(s tests/store/model/c8b-variants.py) OS=$(s tests/store/model/fresh-observe.py) DS=$(s .lake/build/bin/fvapi) \
    BS=$(s .lake/c8b-b1/fvapi) B2SHA=$(s .lake/c8b-b2/fvapi) BT=$blind LC=0123456789ab LS=$libs \
    bash "$runner" b2 > "$work/$name.log" 2>&1)
  rc=$?
  verdict=ok; [ "$rc" -eq "$want" ] || { verdict=FAIL; fail=1; }
  echo "qual $name rc=$rc want=$want $verdict :: $(grep -E '^(build|c8b) ' "$work/$name.log" | tr '\n' ' ' | cut -c1-160)"
done
exit "$fail"
