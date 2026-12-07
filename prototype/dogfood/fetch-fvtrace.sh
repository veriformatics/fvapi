#!/usr/bin/env bash
# PROTOTYPE: fvTrace 0.1.0 from its GitHub release (an outside user's install), sha256-checked.
set -euo pipefail
cd "$(dirname "$0")"
v=0.1.0 a=fvtrace-0.1.0-linux-x86_64.tar.gz
dir=.cache/fvtrace-$v
[[ -x $dir/fvtrace ]] && { echo "fetch-fvtrace: $dir/fvtrace ok"; exit 0; }
mkdir -p .cache/dl "$dir"
base=https://github.com/veriformatics/fvtrace/releases/download/v$v
curl -fsSL -o .cache/dl/$a "$base/$a"
curl -fsSL -o .cache/dl/$a.sha256 "$base/$a.sha256"
want=$(cut -d' ' -f1 .cache/dl/$a.sha256)
got=$(sha256sum .cache/dl/$a | cut -d' ' -f1)
[[ $want == "$got" ]] || { echo "fetch-fvtrace: sha256 $got, release says $want" >&2; exit 1; }
tar xzf .cache/dl/$a -C "$dir" --strip-components=1
[[ -x $dir/fvtrace ]] || { echo "fetch-fvtrace: no fvtrace binary in $a" >&2; exit 1; }
echo "fetch-fvtrace: $dir/fvtrace ok"
