#!/usr/bin/env bash
# PROTOTYPE: fvTrace's replay command for the edgeR fact. Run from the analysis folder:
#   bash ../check-fact.sh results/edgeR.so
# Hashes the binary the analysis loaded, re-checks fvapi's answer on vflab (tools/vflab-run),
# keeps the full transcript in ../logs/ (latest.log) and prints only the stable "fact:" lines
# (fvTrace pins the digest of this output, so nothing variable goes to stdout or stderr).
set -uo pipefail
so=$1 note=${2:-}
sha=$(sha256sum "$so" | cut -d' ' -f1)
here=$(cd "$(dirname "$0")" && pwd)
root=$(git -C "$here" rev-parse --show-toplevel)
mkdir -p "$here/logs"
log="$here/logs/check-$(date -u +%Y%m%dT%H%M%SZ)-${sha:0:12}.log"
(cd "$root" && FVAPI_VFLAB_TIMEOUT=${FVAPI_VFLAB_TIMEOUT:-10800} tools/vflab-run bash prototype/dogfood/recheck-on-vflab.sh "$sha" "$note") >"$log" 2>&1
rc=$?
# latest.log = the last re-check; a miss (exit 4) has none, its log keeps its own name.
[[ $rc -eq 4 ]] || ln -sfn "$(basename "$log")" "$here/logs/latest.log"
grep '^fact: ' "$log" | sed 's/^fact: //'
exit $rc
