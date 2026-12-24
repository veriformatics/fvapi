#!/usr/bin/env bash
# Re-pin one tools.lock artifact; mutation-rootfs also relocks its deterministic package overlay.
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
lock="$root/tools/tools.lock"
name="${1:?usage: pin-tool.sh <name> <version>}"
version="${2:?usage: pin-tool.sh <name> <version> [snapshot]}"
snapshot="${3:-}"

old_url="$(awk -v n="$name" '$1 == n && $3 == "linux-x86_64" { print $5; exit }' "$lock")"
[[ -n "$old_url" ]] || { printf 'pin-tool: unknown tool %s\n' "$name" >&2; exit 2; }
if [[ "$name" == mutation-rootfs ]]; then
    series="$(cut -d. -f1,2 <<<"$version")"
    prefix="https://cdimage.ubuntu.com/ubuntu-base/releases/$series/release"
    asset="ubuntu-base-$version-base-amd64.tar.gz"
    digest="$(curl -fsSL "$prefix/SHA256SUMS" | awk -v n="$asset" '$2 == "*" n || $2 == n { print $1 }')"
    [[ "$digest" =~ ^[0-9a-f]{64}$ ]] || { printf 'pin-tool: rootfs checksum missing\n' >&2; exit 1; }
    line="$name $version linux-x86_64 $digest $prefix/$asset"
else
    repo="${old_url#https://github.com/}"
    repo="${repo%%/releases/*}"
    asset=""
    case "$name" in
        mutation-jq)
            tag="jq-$version"
            asset=jq-linux-amd64
            ;;
        mutation-python) tag="$version" ;;
        *) tag="v$version" ;;
    esac
    release="$(curl -fsSL "https://api.github.com/repos/$repo/releases/tags/$tag" ||
        curl -fsSL "https://api.github.com/repos/$repo/releases/tags/$version")"
    case "$name" in
        ruff | pyrefly)
            old_version="$(awk -v n="$name" '$1 == n { print $2; exit }' "$lock")"
            asset="${old_url##*/}"
            asset="${asset//$old_version/$version}"
            ;;
    esac
    line="$(jq -r --arg n "$name" --arg v "$version" --arg asset "$asset" '.assets[]
        | select(if $n == "mutation-python" then
            .name | test("^cpython-3\\.13\\.[0-9]+\\+" + $v + "-x86_64-unknown-linux-gnu-install_only_stripped\\.tar\\.gz$")
          elif $asset == "" then .name | test("linux.*(x86_64|amd64|x64).*tar.gz$")
          else .name == $asset end)
        | "\($n) \($v) linux-x86_64 \(.digest | sub("^sha256:"; "")) \(.browser_download_url)"' <<<"$release")"
    if [[ "$(grep -c . <<<"$line")" -ne 1 ]] || ! awk 'NF == 5 && $4 ~ /^[0-9a-f]+$/ && length($4) == 64 { ok=1 } END { exit !ok }' <<<"$line"; then
        printf 'pin-tool: expected one SHA256-labelled asset for %s %s, found:\n%s\n' "$name" "$version" "$line" >&2
        exit 1
    fi
fi
{
    grep -v -E "^$name " "$lock"
    printf '%s\n' "$line"
} | awk '/^#/ { print; next } { print | "sort" }' >"$lock.new"
mv "$lock.new" "$lock"
if [[ "$name" == mutation-rootfs ]]; then
    options=(pin-rootfs)
    [[ -z "$snapshot" ]] || options+=(--snapshot "$snapshot")
    /usr/bin/python3 -I -B "$root/tools/mutation-runtime.py" "${options[@]}"
fi
printf 'pin-tool: %s pinned to %s\n' "$name" "$version"
