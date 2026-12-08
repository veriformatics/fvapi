#!/usr/bin/env bash
# PROTOTYPE (on vflab through tools/vflab-run): elaborate one candidate Lean file against the built fva
# project of the guidance experiment. usage: check-on-vflab.sh BASE64_OF_FILE | check-on-vflab.sh --setup
# Project = a private copy of the dogfood re-check's built project (fva@0f4683bd + EdgerCpm built).
set -uo pipefail
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
src=$HOME/.cache/fvapi-dogfood/project-0f4683bd30c4 proj=$HOME/.cache/fvapi-guidance/exp-project
if [[ $1 == --setup ]]; then
	[[ -d $src/.lake ]] || { echo "check: run prototype/dogfood/run.sh first"; exit 2; }
	mkdir -p "$(dirname "$proj")" && rsync -a --delete "$src/" "$proj/" && cd "$proj" && lake build FVATest.Subjects.EdgerCpm 2>&1 | tail -2
	exit "${PIPESTATUS[0]}"
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/fvapi-exp.XXXXXX")
trap 'rm -rf "$work"' EXIT
base64 -d <<<"$1" >"$work/Target.lean" || exit 2
cd "$proj" || { echo "check: no experiment project (check-on-vflab.sh --setup)"; exit 2; }
out=$(timeout 300 lake env lean "$work/Target.lean" 2>&1)
rc=$?
out=${out//$work\//}
if [[ $rc -eq 0 ]] && ! grep -q "declaration uses .sorry" <<<"$out"; then
	echo "OK: Target.lean elaborates, no sorry"
	# the axiom audit line first: warnings can run past the cut below (a graded run lost its audit so)
	grep -A3 -E "depends on axioms|does not depend on any axioms" <<<"$out"
	[[ -z $out ]] || head -c 4000 <<<"$out"
	exit 0
fi
head -c 6000 <<<"$out"
echo "FAILED (lean exit $rc)"
exit 1
