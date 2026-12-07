#!/usr/bin/env bash
# PROTOTYPE: place edgeR 4.99.10's webR build (the binary fva proved) from fva's public artifacts release.
set -euo pipefail
cd "$(dirname "$0")"
want=4ebda0a8d813ab02392a397f984fd61bff853a0a9e23e3dcd658e0d157f0fb93
f=.cache/edgeR_4.99.10.tgz
mkdir -p .cache
if [[ ! -f $f ]] || [[ $(sha256sum "$f" | cut -d' ' -f1) != "$want" ]]; then
  curl -fsSL -o "$f.part" https://github.com/veriformatics/fva-artifacts/releases/download/edger-4.99.10/edgeR_4.99.10.tgz
  mv "$f.part" "$f"
fi
got=$(sha256sum "$f" | cut -d' ' -f1)
[[ $got == "$want" ]] || { echo "fetch-edger: $f has sha256 $got, expected $want" >&2; exit 1; }
echo "fetch-edger: $f ok"
