#!/usr/bin/env bash
# PROTOTYPE: the dogfood chain end to end, as an outside user would run it on this machine.
#   bash prototype/dogfood/run.sh   → transcript on stdout + logs/run-<time>.txt
# 1 analysis: edgeR 4.99.10 (the proven webR build) computes CPM in webR
# 2 fvTrace 0.1.0 (GitHub release) pins the edgeR fact; its replay asks fvapi by the binary's
#   sha256, fetches the bundle and re-checks it with fva trust on vflab (check-fact.sh)
# 3 the same analysis with today's edgeR from R-universe (5.1.3 on 2026-12-07): no proof → a request row,
#   then fvapi related: the nearest proven build of the same code + what differs (guidance, no proof)
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$here/logs"
out="$here/logs/run-$(date -u +%Y%m%dT%H%M%SZ).txt"
exec > >(tee "$out") 2>&1
step() { printf '\n== %s\n' "$*"; }
fail() { printf 'run: %s\n' "$*"; exit 1; }
cd "$here" || exit 1
export FVTRACE_HOME=$here/.fvtrace
fvtrace=$here/.cache/fvtrace-0.1.0/fvtrace

step "Setup: fvTrace 0.1.0 release, edgeR 4.99.10 webR build, webR"
bash fetch-fvtrace.sh || fail "fvTrace download failed"
"$fvtrace" --version
(cd analysis && bash fetch-edger.sh && pnpm install --silent --frozen-lockfile) || fail "analysis setup failed"

step "1. The analysis: CPM with edgeR 4.99.10 (pinned) in webR"
(cd analysis && node run.mjs --edger pinned) || fail "analysis failed"

step "2. fvTrace: the trace of the analysis, before the edgeR fact is pinned"
cd analysis || exit 1
"$fvtrace" init >/dev/null 2>&1 || true
cp ../trace.template.json "$("$fvtrace" path)"
"$fvtrace" check
step "2. fvtrace pin --replay: runs F1's replay (check-fact.sh → fvapi → fva trust on vflab)"
start=$SECONDS
"$fvtrace" pin --replay --timeout 10800 || fail "pin failed"
jq -e '[.facts[].evidence.replay.failed? // empty] | length == 0' "$("$fvtrace" path)" >/dev/null ||
	fail "F1's replay failed (see prototype/dogfood/logs/latest.log)"
echo "pin --replay took $((SECONDS - start)) s; re-check transcript: prototype/dogfood/logs/latest.log"
grep -E '^(PASS|FAIL) ' ../logs/latest.log
step "2. fvTrace after the pin"
"$fvtrace" check || fail "fvtrace check failed after the pin"
"$fvtrace" claims || fail "fvtrace claims failed"

step "3. The same analysis with today's edgeR from R-universe"
node run.mjs --edger current || fail "analysis (current) failed"
ver=$(sed -n 's/^edgeR //p' results-current/wrapper-check.txt)
bash ../check-fact.sh results-current/edgeR.so "edgeR $ver WebAssembly build (R-universe), edgeR.so"
rc=$?
echo "check-fact exit: $rc (4 = fvapi has no proof: a request row)"
[[ $rc -eq 4 ]] || fail "expected a miss (exit 4) for today's edgeR, got exit $rc"
step "3. fvapi related: is a proven build of the same code in the library? (fingerprints computed here; the binary stays)"
related=$(uv run -q --project ../../fvapi fvapi related results-current/edgeR.so) || fail "expected a related proof for today's edgeR (fvapi related exit $?)"
echo "$related"
grep -q '^RELATED fva.edger-cpm' <<<"$related" || fail "fvapi related did not name fva.edger-cpm"
step "3. fvapi request rows (newest first)"
bash ../../fvapi/fvapi-on-vflab.sh rows | head -3
step "Done: transcript $out"
