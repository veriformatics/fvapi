#!/usr/bin/env bash
# PROTOTYPE: desktop wrapper of port-probe-on-vflab.sh. usage: bash prototype/guidance/port-probe.sh EDGER_SO [OVERLAY_DIR [keep [trust]]]
set -euo pipefail
so=$1 overlay=${2:-} keep=${3:-} trust=${4:-} sha=$(sha256sum "$1" | cut -d' ' -f1)
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
ssh vflab 'rm -rf ~/.cache/fvapi-guidance/overlay && mkdir -p ~/.cache/fvapi-guidance/overlay'
[[ -z $overlay ]] || scp -q "$overlay"/*.lean vflab:.cache/fvapi-guidance/overlay/
scp -q "$so" "vflab:.cache/fvapi-guidance/edgeR-$sha.so"
cd "$root" && tools/vflab-run bash prototype/guidance/port-probe-on-vflab.sh "$sha" "$keep" "$trust"
