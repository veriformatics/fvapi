#!/usr/bin/env bash
# Shipped modules (Main.lean, Fvapi.lean, Fvapi/**) import Init, Std, Fvapi, the kit of a checker +
# the vendored re-check library FvaRecheck (never its proofs) alone, and that library imports Init,
# Std + itself alone, so the server binary stays Std-only (`Decisions` → `Stack`); the kit
# (FvapiKit.lean) lies in an entry's package too, by itself, so it imports Init alone
# (docs/contracts/U10-check.md A); the self-audit surface
# (Fvapi.Verify.Profile + every Fvapi module it imports, transitively) reaches no FvaRecheck module,
# so fva trust's Profile domain never audits the package (D131 R1). FvapiLean/** (the helper of
# `fvapi digest` + of a re-check, docs/contracts/U5-lookup.md D8, U9-client.md D2-D4) alone may
# import Lean, Lake's comparator + the pinned exporter's library, beside Init, Std, itself, fvapi's
# hash module, the answer it shares with the CLI, the records + the profile that it shares with the
# client, a checker's answer + the order that it shares with the service. Prints
# `file:line: import X` per violation.
# Commands reach the store's writer through their makers alone, each with the claim that discharges its
# owner's rule (docs/contracts/U5-lookup.md L6, U4-tables.md E-A89): no other module outside
# Fvapi/Store/ may mention the writer's raw entries. Fvapi/Serve/House.lean = the hands of
# Fvapi/Serve/Checking.lean: it takes to the writer what that one has made.
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 1
mapfile -t files < <(git ls-files -co --exclude-standard -- Main.lean Fvapi.lean 'Fvapi/*.lean')
if [[ ${#files[@]} -eq 0 ]]; then
    printf 'imports: no shipped module found\n' >&2
    exit 1
fi
mapfile -t vendored < <(git ls-files -co --exclude-standard -- vendor/fvaRecheck/FvaRecheck.lean \
    'vendor/fvaRecheck/FvaRecheck/*.lean' ':!vendor/fvaRecheck/FvaRecheck/Proof.lean' \
    ':!vendor/fvaRecheck/FvaRecheck/Proof/*')
if [[ ${#vendored[@]} -eq 0 ]]; then
    printf 'imports: no vendored FvaRecheck library module found\n' >&2
    exit 1
fi
# ALLOW = the import roots a file may name; FvaRecheck.Proof* stays out of both sets.
scan() {
    awk -v allow="$1" '
        match($0, /^[ \t]*((public|private|meta)[ \t]+)*import[ \t]+/) {
            n = split(substr($0, RSTART + RLENGTH), mods, /[ \t]+/)
            for (i = 1; i <= n; i++) {
                if (mods[i] == "" || mods[i] ~ /^--/) break
                if (mods[i] !~ ("^(" allow ")(\\.|$)") || mods[i] ~ /^FvaRecheck\.Proof(\.|$)/) {
                    printf "%s:%d: import %s\n", FILENAME, FNR, mods[i]
                    bad = 1
                }
            }
        }
        END { exit bad }' "${@:2}" >&2
}
rc=0
scan 'Init|Std|Fvapi|FvapiKit|FvaRecheck' "${files[@]}" || rc=1
scan 'Init' FvapiKit.lean || rc=1
scan 'Init|Std|FvaRecheck' "${vendored[@]}" || rc=1
makers='Fvapi/Lookup.lean|Fvapi/Serve/Checking.lean|Fvapi/Serve/House.lean'
if grep -nwE 'submit|submitAlone' -- "${files[@]}" | grep -vE "^(Fvapi/Store/|($makers):)" >&2; then
    printf 'imports: a module that makes no commands submits them to the store\n' >&2
    rc=1
fi
mapfile -t helper < <(git ls-files -co --exclude-standard -- FvapiLean.lean 'FvapiLean/*.lean')
if [[ ${#helper[@]} -eq 0 ]]; then
    printf 'imports: no FvapiLean module found\n' >&2
    rc=1
elif ! scan 'Lean|Init|Std|FvapiLean|LeanExport\\.(Basic|Parse)|Lake\\.Check\\.(Compare|Util)|Fvapi\\.(Hash|DigestAnswer|Check\\.(Order|Text)|Client\\.(Helper|Settings))' \
    "${helper[@]}"; then
    rc=1
fi
surface=()
queue=(Fvapi.Verify.Profile)
declare -A seen=()
while [[ ${#queue[@]} -gt 0 ]]; do
    mod="${queue[0]}"
    queue=("${queue[@]:1}")
    [[ -z "${seen[$mod]:-}" ]] || continue
    seen[$mod]=1
    file="${mod//.//}.lean"
    [[ -f "$file" ]] || continue
    surface+=("$file")
    mapfile -t -O "${#queue[@]}" queue < <(awk '
        match($0, /^[ \t]*((public|private|meta)[ \t]+)*import[ \t]+/) {
            n = split(substr($0, RSTART + RLENGTH), mods, /[ \t]+/)
            for (i = 1; i <= n; i++) {
                if (mods[i] == "" || mods[i] ~ /^--/) break
                if (mods[i] ~ /^Fvapi(\.|$)/) print mods[i]
            }
        }' "$file")
done
if [[ ${#surface[@]} -eq 0 ]]; then
    printf 'imports: Fvapi/Verify/Profile.lean (the self-audit surface) not found\n' >&2
    rc=1
elif ! scan 'Init|Std|Fvapi' "${surface[@]}"; then
    printf 'imports: the self-audit surface (Fvapi.Verify.Profile + its Fvapi imports) reaches FvaRecheck\n' >&2
    rc=1
fi
exit $rc
