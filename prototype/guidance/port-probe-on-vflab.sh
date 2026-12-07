#!/usr/bin/env bash
# PROTOTYPE probe (runs on vflab through tools/vflab-run; no agent, no LLM): how much of the library's
# edgeR 4.99.10 proof (entry fva.edger-cpm) builds UNCHANGED against another edgeR.so build?
# = the deterministic floor of "guidance" for a version port. Reuses the dogfood re-check's fva
# checkout + built project (~/.cache/fvapi-dogfood); works in a copy (~/.cache/fvapi-guidance/port).
# usage: port-probe-on-vflab.sh SHA256 [keep]   (the binary = ~/.cache/fvapi-guidance/edgeR-SHA256.so)
# Edited subject files in ~/.cache/fvapi-guidance/overlay/ go over the copy before the build (a port
# attempt; they are library content: never in git). keep = build on the previous copy, no reset.
# A third argument "trust" runs fva trust on the copy after a clean build.
set -uo pipefail
sha=$1 keep=${2:-} trust=${3:-}
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
commit=0f4683bd30c4
src=$HOME/.cache/fvapi-dogfood/project-$commit
fva=$HOME/.cache/fvapi-dogfood/verifier/src/.lake/build/bin/fva
cache=$HOME/.cache/fvapi-guidance
so=$cache/edgeR-$sha.so port=$cache/port sub=FVATest/Subjects/EdgerCpm
[[ -x $fva && -d $src/.lake ]] || { echo "probe: run prototype/dogfood/run.sh first (no fva checkout)"; exit 2; }
[[ $(sha256sum "$so" | cut -d' ' -f1) == "$sha" ]] || { echo "probe: $so missing or not sha256 $sha"; exit 2; }
start=$SECONDS
[[ $keep == keep && -d $port ]] || rsync -a --delete "$src/" "$port/" || exit 2
cd "$port" || exit 2
echo "probe: project copy $((SECONDS - start)) s; base = fva@$commit + the 4.99.10 bundle, built"
cp $sub/Lifted.lean "$cache/Lifted-base.lean"
cp "$so" $sub/edgeR.so
"$fva" lift $sub/edgeR.so $sub/Lifted.lean --ns Subjects.EdgerCpm.Lifted; echo "probe: fva lift exit $?"
echo "probe: Lifted.lean $(wc -l <"$cache/Lifted-base.lean") → $(wc -l <$sub/Lifted.lean) lines, $(diff "$cache/Lifted-base.lean" $sub/Lifted.lean | grep -c '^[<>]') differing"
if compgen -G "$cache/overlay/*.lean" >/dev/null; then cp "$cache"/overlay/*.lean $sub/ && echo "probe: overlay $(compgen -G "$cache/overlay/*.lean" | wc -l) edited files"; fi
start=$SECONDS
lake build FVATest.Subjects.EdgerCpm >"$cache/build.log" 2>&1; echo "probe: lake build exit $? in $((SECONDS - start)) s"
ok=0 bad=0
for f in "$sub"/*.lean "$sub.lean"; do
	m=${f%.lean}; m=${m//\//.}
	if lake build --no-build "$m" >/dev/null 2>&1; then ok=$((ok + 1)); else bad=$((bad + 1)); echo "probe: NOT built $m"; fi
done
echo "probe: modules built unchanged $ok, not built $bad (failed or behind a failed import)"
if [[ $bad -gt 0 ]]; then
	echo "probe: failed jobs:"; grep -E '^✖' "$cache/build.log"
	echo "probe: $(grep -c '^error' "$cache/build.log") error lines; first errors:"; grep -A6 -m12 '^error' "$cache/build.log" | cut -c1-400 | head -150
	exit 1
fi
[[ $trust == trust ]] || exit 0
start=$SECONDS
(cd "$(dirname "$fva")/../../.." && "$fva" trust "$port" --spec-module FVATest.Subjects.EdgerCpm.Spec --root-module FVATest.Subjects.EdgerCpm --subject FVATest.Subjects.EdgerCpm.Lifted) >"$cache/trust.log" 2>&1
rc=$?
cat "$cache/trust.log"
echo "probe: fva trust exit $rc in $((SECONDS - start)) s"
exit $rc
