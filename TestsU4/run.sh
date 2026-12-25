#!/usr/bin/env bash
# Execute on vflab via tools/vflab-run. fvamut: 0 pass, 1 assert, 2 setup, 3 crash.
set -u
cd "$(dirname "$0")/.." || exit 2
no_build=0
for arg in "$@"; do
  case "$arg" in --self-test|--list) no_build=1 ;; esac
done
if [ "$no_build" -eq 0 ] && [ "${FVAPI_U4_NO_BUILD:-0}" != 1 ]; then
  started=$SECONDS
  lake build fvapi >&2
  rc=$?
  printf 'u4 build seconds=%s rc=%s\n' "$((SECONDS-started))" "$rc" >&2
  [ "$rc" -eq 0 ] || exit 2
fi
exec python3 -I -B TestsU4/suite.py "$@"
