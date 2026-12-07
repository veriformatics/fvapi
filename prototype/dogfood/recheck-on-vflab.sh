#!/usr/bin/env bash
# PROTOTYPE (runs on vflab through tools/vflab-run): a caller asks fvapi about one binary by its
# sha256, fetches the bundle and re-checks it with fva trust. Lines starting "fact: " are stable
# (fvTrace pins their digest); the rest is the full transcript.
# usage: recheck-on-vflab.sh SHA256 [NOTE]
set -uo pipefail
sha=$1 note=${2:-}
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
api=${FVAPI_API:-http://127.0.0.1:8441}
cd "$(dirname "$0")/../fvapi" || exit 1
fvapi() { uv run -q fvapi --api "$api" "$@"; }
work=$(mktemp -d "${TMPDIR:-/tmp}/fvapi-recheck.XXXXXX")
trap 'rm -rf "$work"' EXIT
args=(lookup --sha256 "$sha" --json)
[[ -n $note ]] && args+=(--note "$note")
fvapi "${args[@]}" >"$work/lookup.json"
rc=$?
if [[ $rc -eq 4 ]]; then
	jq -r '"fact: fvapi has no proof for sha256 \(.query.artifact_sha256); request row \(.row.row_id) is \(.row.state)"' "$work/lookup.json"
	exit 4
elif [[ $rc -ne 0 ]]; then
	cat "$work/lookup.json"; echo "fact: lookup failed (exit $rc)"; exit 1
fi
id=$(jq -r .entry_id "$work/lookup.json")
echo "fact: fvapi answers sha256 $sha with entry $id"
jq -r '.entry.statements[] | "fact: statement \(.name) (\(.file):\(.line))"' "$work/lookup.json"
jq -r '"fact: licence \(.entry.licence.spdx)"' "$work/lookup.json"
fvapi fetch "$id" -o "$work/bundle" || { echo "fact: fetch failed"; exit 1; }
# Bind the answer to the request: the bundle's subject + its delivered binary must be the requested bytes.
subj=$(jq -r '.subject.artifact.sha256' "$work/bundle/manifest.json")
bin=$(jq -r --arg n "$(jq -r .subject.artifact.name "$work/bundle/manifest.json")" '.closure[] | select(.path | endswith("/" + $n)) | .path' "$work/bundle/manifest.json")
binsha=$(sha256sum "$work/bundle/$bin" | cut -d' ' -f1)
if [[ $subj != "$sha" || $binsha != "$sha" ]]; then
	echo "fact: bundle subject $subj / delivered $bin $binsha ≠ requested $sha"
	exit 1
fi
echo "fact: bundle subject + delivered $bin = requested sha256"
# The reviewed surface (fva trust's "Read these" modules): fvTrace pins these digests through the output.
for f in $(jq -r '.closure[].path | select(test("/(Spec|Contract)\\.lean$"))' "$work/bundle/manifest.json"); do
	echo "fact: reviewed $f sha256 $(sha256sum "$work/bundle/$f" | cut -d' ' -f1)"
done
start=$SECONDS
fvapi replay "$work/bundle" --json >"$work/replay.json"
rc=$?
jq -r '.checks[] | "\(if .pass then "PASS" else "FAIL" end) \(.check) \(.detail)"' "$work/replay.json"
jq -r '.transcript // empty' "$work/replay.json"
jq -r '.checks[] | select(.pass | not) | .fix // empty' "$work/replay.json" | tail -40
echo "re-check took $((SECONDS - start)) s"
jq -r '"fact: re-check \(.status | ascii_upcase): \([.checks[] | select(.check == "fva trust" or .check == "verifier" or .check == "overlay") | "\(.check) \(if .pass then "pass" else "FAIL" end)"] | join(", "))"' "$work/replay.json"
exit $rc
