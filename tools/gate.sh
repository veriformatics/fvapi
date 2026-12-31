#!/usr/bin/env bash
# The one gate command: a human, an agent and CI run exactly this, so one result is one claim.
# Run it on vflab (user ruling: all fvapi work runs there): tools/vflab-run bash tools/gate.sh.
# Stages run to completion after a failure, each in a subshell (a stage that exits cannot end the
# run), so one run reports every problem; each prints `<stage> rc=N <s>s` + appends it to the step
# ledger, the run closes on `gate rc=N <s>s`. A missing tool or one whose pinned identity fails
# fails its stage: an unavailable tool = gate incomplete, never green. Contract:
# docs/contracts/U1-foundation.md.
# Usage: tools/gate.sh [--shard NAME] — no argument = every stage; a shard = its stages alone
# (CI runs one job per shard, see STAGES).
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 1

failed=()

stamp() { printf '%s' "${EPOCHREALTIME//[!0-9]/}"; }
elapsed() {
    local us=$(($(stamp) - $1))
    printf '%d.%d' $((us / 1000000)) $((us / 100000 % 10))
}

# Step ledger = the record of which stages buy signal (.agent/law/late.md `Gate`): one TSV row per
# stage per run, appended to the gitignored .gate/ledger.tsv of the run's root as the stage ends
# (tools/vflab-run keeps it across runs). Columns: date (run start, UTC), tree (the graded file
# set: tracked + untracked-unignored, so HEAD alone would miss uncommitted edits), kind (gate |
# shard:NAME | fast), step, seconds, verdict (green | red), class (`-` | a red's `unclassified`
# until tools/gate-ledger.sh classifies it). An unwritable ledger fails the run, named `ledger`.
ledger="$root/.gate/ledger.tsv"
ledger_kind=""
ledger_ok=1

gated_tree() {
    local tmp tree
    tmp="$(mktemp -d)" || return 1
    cp -- "$(git rev-parse --git-path index 2>/dev/null)" "$tmp/index" 2>/dev/null
    tree="$(GIT_INDEX_FILE="$tmp/index" git add -A 2>/dev/null &&
        GIT_INDEX_FILE="$tmp/index" git write-tree 2>/dev/null)"
    rm -rf -- "$tmp"
    printf '%s' "${tree:-unknown}"
}

ledger_begin() { # KIND
    ledger_kind="$1"
    ledger_date="$(date -u +%Y-%m-%dT%H:%M:%SZ)"
    ledger_tree="$(gated_tree)"
}

ledger_row() { # STEP RC SECONDS
    local verdict=green class=- header=""
    [[ -n "$ledger_kind" ]] || return 0
    if [[ $2 -ne 0 ]]; then
        verdict=red
        class=unclassified
    fi
    [[ -s "$ledger" ]] || header=$'date\ttree\tkind\tstep\tseconds\tverdict\tclass\n'
    if mkdir -p -- "${ledger%/*}" 2>/dev/null &&
        printf '%s%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$header" "$ledger_date" "$ledger_tree" \
            "$ledger_kind" "$1" "$3" "$verdict" "$class" 2>/dev/null >>"$ledger"; then
        return 0
    fi
    printf 'ledger: cannot append to %s\n' "$ledger" >&2
    ledger_ok=0
}

stage() {
    local name="$1" start rc secs
    shift
    start="$(stamp)"
    printf '\n=== %s ===\n' "$name"
    ("$@")
    rc=$?
    secs="$(elapsed "$start")"
    printf '%s rc=%d %ss\n' "$name" "$rc" "$secs"
    ledger_row "$name" "$rc" "$secs"
    [[ $rc -eq 0 ]] || failed+=("$name")
    return 0
}

# Stage · CI shards. A full run takes every stage in this order, each running the function of its
# name (`-` → `_`). CI runs one job per shard (gate.yml matrix), each on a fresh checkout, so a
# shard whose stages read the build lists lean-build too; `fanout` holds the matrix = these shards.
STAGES='
tools       checks lean probes
lean-style  checks
lean-build  lean audit probes audit-probes
lean-proofs audit audit-probes
lean-test   lean
cli         lean
profile     lean audit
inventory   audit
call-paths  audit
axioms      audit
probes      probes
capsule     audit
self-audit  audit
audit-probes audit-probes
blackbox    lean
tests-u3    lean
tests-u3b   lean
tests-store lean
tests-u4    blind
tests-u4-native blind-native
tests-u4n   blind-native
tests-u5    blind-native
tests-u7    blind-native
tests-u8    blind-native
tests-u9    client
tests-u10   client
acceptance  blind-native
serve       blind-native
fsync       lean
wire        lean
fuzz-replay lean
digest      lean
code        lean
bundle      lean
client      client
compat      client
check       client
imports     checks
spec        checks
python      checks
shell       checks
secrets     checks
workflows   checks
fanout      checks
deps        checks
vendor      checks
native      checks
renovate    checks
meta        checks
'

# The iteration subset tools/fast-gate.sh runs (build-consuming stages after lean-build).
# shellcheck disable=SC2034
FAST_STAGES='lean-style imports spec python shell fanout deps vendor native renovate meta lean-build lean-proofs lean-test cli'

# Every shard STAGES names, once each, in first-use order.
shard_names() { awk 'NF { for (i = 2; i <= NF; i++) if (!seen[$i]++) print $i }' <<<"$STAGES"; }

# STAGES is nonempty; each row = a unique stage whose function exists + ≥ 1 shard.
registry_ok() {
    local rc=0 rows row name shards
    mapfile -t rows < <(awk 'NF' <<<"$STAGES")
    if [[ ${#rows[@]} -eq 0 ]]; then
        printf 'gate: STAGES is empty\n' >&2
        return 1
    fi
    for row in "${rows[@]}"; do
        read -r name shards <<<"$row"
        if [[ -z "$shards" ]]; then
            printf 'gate: stage %s has no shard\n' "$name" >&2
            rc=1
        fi
        if [[ "$(type -t "${name//-/_}")" != function ]]; then
            printf 'gate: stage %s has no function %s\n' "$name" "${name//-/_}" >&2
            rc=1
        fi
    done
    if [[ -n "$(awk 'NF { print $1 }' <<<"$STAGES" | sort | uniq -d)" ]]; then
        printf 'gate: duplicate stage names\n' >&2
        rc=1
    fi
    return $rc
}

# A pinned tool's installed path after tools/fetch-tools.sh verified it (prints nothing + fails
# otherwise); stages call this path, never a PATH lookup.
pinned() { bash tools/fetch-tools.sh "$1" >&2 && printf '%s' "$root/.tools/bin/$1"; }

tools() { bash tools/fetch-tools.sh; }

# Lean sources: no tab, no trailing whitespace, lines ≤ 100 characters, final newline.
lean_style() { bash tools/lean-style.sh; }

# Production + test binaries; `warningAsError` turns lints into failures, `autoImplicit` off rejects
# implicit variables (probes plant both). The proofs = lean-proofs: most of the build time, read by
# the audit shard alone.
lean_build() {
    lake build Fvapi FvapiRef FvapiLean FvapiFuzz TestsU2 TestsU3 TestsU3B fvapi \
        «fvapi-digest» «fvapi-tests-digest» «fvapi-tests» «fvapi-tests-u2» \
        «fvapi-tests-u3» «fvapi-tests-u3-oracle» «fvapi-tests-u3b» \
        «fvapi-tests-host» «fvapi-tests-regex» «fvapi-tests-replay»
}

# Specifications, closed claims + every proof (kernel-checked as they build), fvaRecheck's own included.
lean_proofs() { lake build FvapiProofs FvaRecheckProof; }

# The driver's cases, then the blind U2 policy suite (exhaustive differential vs its oracle).
lean_test() {
    local rc=0
    lake test || rc=1
    lake exe «fvapi-tests-u2» all || rc=1
    python3 -I tests/verify/regex-oracle.py || rc=1
    return $rc
}

# The shipped binary end to end: output streams + exit codes (docs/api.md).
cli() {
    local rc=0
    bash tests/cli/smoke.sh "$root/.lake/build/bin/fvapi" || rc=1
    python3 -I tests/verify/run.py usage || rc=1
    return $rc
}

# Each purpose-built check passes on a clean copy, fails on its planted input, passes restored.
probes() { bash tools/gate-probe.sh --base && python3 tools/test-vflab-identity.py; }

# The probes that read the proofs or the capsule stay on the audit CI shard; no argument runs every
# probe.
audit_probes() { bash tools/gate-probe.sh --audit; }

# Typed manifest entries (D131: git | path) on synthetic repos, then the capsule root control.
capsule() {
    local rc=0
    python3 -I tests/capsule/typed.py || rc=1
    bash tools/capsule-root-control.sh || rc=1
    return $rc
}

self_audit() {
    local path
    path="$(bash tools/build-capsule.sh)" || return 1
    python3 -I tools/self-audit.py --capsule "$path"
}

# verify/profile.json names exactly the kernels, exporter, comparator + runtime this host executes.
profile() {
    local rc=0
    bash tools/check-profile.sh || rc=1
    python3 -I tests/verify/run.py host || rc=1
    python3 -I tests/verify/run.py profile || rc=1
    python3 -I tests/verify/recheck-identity.py || rc=1
    return $rc
}

# The audit + production roots, current (a probe's plant included), for the stage NAME that reads them.
roots_built() {
    lake build FvapiProofs Fvapi FvapiLean Main FvapiLean.DigestMain >/dev/null 2>&1 || {
        printf '%s: audit + production roots do not build\n' "$1" >&2
        return 1
    }
}

# verify/claims.json ↔ the elaborated closed claims, proof types, matrix rows (U2 P4).
inventory() { roots_built inventory && lake env lean --run tools/lean/Inventory.lean; }

# Every call path the claims name is a function a shipped program runs.
call_paths() { roots_built call-paths && lake env lean --run tools/lean/CallPaths.lean; }

# Every theorem of the package uses no axiom outside {propext, Classical.choice, Quot.sound}, every
# module file is reached by that audit, every theorem the store's contracts name exists, and every
# `@[csimp]` theorem is required by name (compiled code runs the replacement its equation licenses).
axioms() {
    roots_built axioms &&
        lake env lean --run tools/lean/AxiomAudit.lean \
            FvapiProofs,Fvapi,FvapiLean,FvapiLean.DigestMain --tree --csimp \
            --m1 tests/store/tierb/m1.txt Fvapi FvapiKit FvapiRef FvapiLean FvapiProof FvapiSpec \
            FvapiSelf
}

# Blind U2 groups + replay binding, process ownership + ruled fault controls. A replay hashes the whole
# toolchain (3.0 GB, 73 % of a fixture replay's CPU): inventory-copy.sh replays under the installed one,
# every other suite under a prefix that links to it (tests/replay/prefix.py).
blackbox() {
    local rc=0 scratch
    bash TestsU2/run-blackbox.sh profile || rc=1
    bash tests/replay/inventory-copy.sh || rc=1
    mkdir -p .lake && scratch="$(mktemp -d "$root/.lake/replay-prefix.XXXXXX")" || return 1
    python3 -I tests/replay/prefix.py "$scratch/toolchain" >"$scratch/env" || return 1
    (
        # shellcheck disable=SC1091
        source "$scratch/env"
        rc=0
        bash TestsU2/run-blackbox.sh replay || rc=1
        bash TestsU2/run-blackbox.sh inventory || rc=1
        bash tests/replay/process-tree.sh || rc=1
        bash tests/replay/proof-subtree.sh || rc=1
        bash tests/replay/blackbox-workers.sh || rc=1
        bash tests/replay/rc-json-exact.sh || rc=1
        bash tests/replay/placeholder-substitution.sh || rc=1
        python3 -I tests/replay/bindings.py exit128 || rc=1
        python3 -I tests/replay/bindings.py relative || rc=1
        python3 -I tests/replay/bindings.py pin-causes || rc=1
        python3 -I tests/replay/bindings.py decline-cut || rc=1
        python3 -I tests/replay/bindings.py limits || rc=1
        python3 -I tests/replay/ruled.py --prebuilt || rc=1
        python3 -I tests/replay/process-controls.py all --prebuilt || rc=1
        exit $rc
    ) || rc=1
    rm -rf -- "$scratch"
    return $rc
}

# tester-3's blind U3 suite (codec + SHA-256 vs its independent oracle, NIST vectors, resources).
tests_u3() { bash TestsU3/run.sh all; }

# The blind U3 part B suite: fsync through its interposer + Tasks harness, wire through its oracle
# (the ZFS case is opt-in, outside this portable stage).
tests_u3b() { bash TestsU3B/run.sh all; }

# The store's functional tests over the current build: smokes, targeted cases, seams, probes.
tests_store() {
    local targets=()
    mapfile -t targets < <(python3 -I tests/store/run.py --targets)
    lake build "${targets[@]}" >/dev/null || return 1
    python3 -I tests/store/run.py
}

# The blind store suite over the driver protocol, several cases at a time; first its oracle's own controls
# and the red record of every case. The 1,025-batch witness (9.6 h) = campaign tier (.claude/rules/store-tests.md).
tests_u4() {
    local red=TestsU4/evidence/red-a8e16bd.jsonl.gz
    lake build fvapi >/dev/null || return 1
    python3 -I -B TestsU4/suite.py --self-test || return 1
    python3 -I -B TestsU4/check_evidence.py "$red" --baseline "$red" || return 1
    python3 -I tests/store/blind.py .lake/build/bin/fvapi \
        --case '^(?!I3-history-1024-to-1025-sealed-blocks-deep-seek$)'
}

# The same suite on the native backend: the same answers wherever a real directory can give them; the
# other cases end at the operation that tests/store/native/model-only.tsv names.
tests_u4_native() {
    lake build fvapi >/dev/null || return 1
    FVAPI_NATIVE_DIR="${FVAPI_NATIVE_DIR:-/dev/shm}" python3 -I tests/store/blind.py .lake/build/bin/fvapi --native \
        --case '^(?!I3-history-1024-to-1025-sealed-blocks-deep-seek$)'
}

# The blind suite of the native driver + the engine: its own controls (each witness clean, then its plant
# caught), then every case; what passes is counted, not listed.
tests_u4n() {
    local store="${FVAPI_NATIVE_DIR:-/dev/shm}"
    lake build fvapi fvapi-store-engine-host >/dev/null || return 1
    FVAPI_NATIVE_DIR="$store" python3 -I -B TestsU4N/suite.py --jobs 4 --controls || return 1
    FVAPI_NATIVE_DIR="$store" python3 -I -B TestsU4N/suite.py --jobs 4 | awk '!/^PASS /'
}

# The lookup (docs/contracts/U5-lookup.md L13): its own cases over a running engine, then the blind
# suite of discovery + order, its wrong references first.
tests_u5() {
    lake build fvapi fvapi-lookup-probe >/dev/null || return 1
    FVAPI_NATIVE_DIR="${FVAPI_NATIVE_DIR:-/dev/shm}" .lake/build/bin/fvapi-lookup-probe || return 1
    python3 -I -B TestsU5/suite.py .lake/build/bin/fvapi --controls || return 1
    python3 -I -B TestsU5/suite.py .lake/build/bin/fvapi
}

# The blind suite of the running service, its wrong references first; then all that waits for minutes, at once: its
# deadlines + the cases of tests/serve/live.py over a disk that hangs.
tests_u7() {
    local hangs rc
    lake build fvapi «fvapi-digest» >/dev/null || return 1
    python3 -I -B TestsU7/suite.py .lake/build/bin/fvapi --controls || return 1
    python3 -I tests/serve/live.py .lake/build/bin/fvapi owner hung &
    hangs=$!
    python3 -I -B TestsU7/suite.py .lake/build/bin/fvapi --case '^time' --slow
    rc=$?
    wait "$hangs" && return "$rc"
}

# The blind suite of bundles, its wrong references first: the probe's operations, the two routes of a running service.
tests_u8() {
    lake build fvapi fvapi-bundle-probe >/dev/null || return 1
    python3 -I -B TestsU8/suite.py .lake/build/bin/fvapi-bundle-probe .lake/build/bin/fvapi --controls
}

# The blind suite of the client, its wrong references first: beside a service + checkers of its own, then over Lean's own
# exporter + comparator.
tests_u9() {
    lake build fvapi «fvapi-digest» >/dev/null || return 1
    python3 -I -B TestsU9/suite.py .lake/build/bin/fvapi .lake/build/bin/fvapi-digest --controls --real
}

# The blind suite of a checker's answers, its wrong references first: a reader + a statement of its own beside the kit's, the
# service over programs of its own, the client beside a service that answers anything, then the maker with all six kernels.
tests_u10() {
    lake build fvapi «fvapi-digest» >/dev/null || return 1
    python3 -I -B TestsU10/suite.py .lake/build/bin/fvapi .lake/build/bin/fvapi-digest --controls --real
}

# The product from outside, written before its code: the cases of the units that are built (tests/acceptance/units.tsv).
acceptance() {
    lake build fvapi «fvapi-digest» >/dev/null || return 1
    bash tests/acceptance/run.sh --units U7 .lake/build/bin/fvapi
}

# A bundle (docs/contracts/U8-bundles.md F): archives byte for byte beside GNU tar's + Python's, ordinary readers over
# them, whole bundles, what a hostile manifest costs, unpacking with a fault at each call.
bundle() {
    lake build fvapi-bundle-probe >/dev/null || return 1
    python3 -I tests/bundle/bundle_check.py .lake/build/bin/fvapi-bundle-probe
}

# The client with Lean's own tools + all six kernels (docs/contracts/U9-client.md H2): its false theorem as the script
# writes it, statements about a small package, then that package from a running service behind the proxy.
canary_text() { bash tests/client/canary.sh | cmp - Fvapi/Client/canary.ndjson; }
client() {
    local caddy
    lake build fvapi «fvapi-digest» >/dev/null || return 1
    canary_text || return 1
    python3 -I tests/client/real.py .lake/build/bin/fvapi || return 1
    caddy="$(pinned caddy)" || return 1
    python3 -I tests/client/served.py .lake/build/bin/fvapi "$caddy"
}

# The compatibility corpus (docs/contracts/U2-trust.md P2): pinned exports, two valid ones + false ones, through the client.
compat() {
    lake build fvapi >/dev/null || return 1
    python3 -I tests/client/compat.py .lake/build/bin/fvapi
}

# A checker's answers (docs/contracts/U10-check.md I): the maker of certificates, the client beside a service that says what
# it is told, the running service with programs + processes that misbehave; all six kernels.
check() {
    local caddy
    lake build fvapi «fvapi-digest» >/dev/null || return 1
    python3 -I tests/check/maker.py .lake/build/bin/fvapi || return 1
    python3 -I tests/check/caller.py .lake/build/bin/fvapi || return 1
    caddy="$(pinned caddy)" || return 1
    python3 -I tests/check/service.py .lake/build/bin/fvapi "$caddy"
}

# The running service (docs/contracts/U7-server.md F): its loops over a scripted system, the socket
# shim under sanitizers, the program from outside, its reader beside Go's, then behind the proxy, bundles;
# every window of its load for seconds (docs/contracts/U7-load.md).
serve() {
    local caddy
    lake build fvapi «fvapi-digest» «fvapi-serve-loops» «fvapi-store-load» >/dev/null || return 1
    timeout 120 .lake/build/bin/fvapi-serve-loops || return 1
    bash tests/serve/net.sh || return 1
    python3 -I tests/serve/live.py .lake/build/bin/fvapi || return 1
    caddy="$(pinned caddy)" || return 1
    python3 -I tests/serve/proxy.py .lake/build/bin/fvapi "$caddy" || return 1
    python3 -I tests/serve/transfers.py .lake/build/bin/fvapi "$caddy" || return 1
    python3 -I tests/serve/strain.py .lake/build/bin/fvapi .lake/build/bin/fvapi-store-load dry
}

# Real external-object lifetime + guard under sanitizers, then the package-boundary filesystem IO.
fsync() { bash tests/fsync/native.sh && bash tests/fsync/driver.sh; }

# The shipped wire decoder + encoders, including the maximal request and exact raw-byte cap.
wire() {
    local rc=0
    lake env lean --run tests/wire/Api.lean || rc=1
    python3 -I tests/wire/smoke.py || rc=1
    return $rc
}

# Fuzz corpora (U3 contract "Fuzz"; tools/fuzz.sh): every seed + pinned finding through each target's
# engine-free build; FVAPI_FUZZ_TARGET narrows a probe's run to one target.
fuzz_replay() { bash tools/fuzz.sh replay ${FVAPI_FUZZ_TARGET:+"$FVAPI_FUZZ_TARGET"}; }

# A function's code as a fingerprint, the nearest entry (docs/contracts/U5-lookup.md G9): the recorded
# vectors, every opcode, generated modules + spoiled ones, the command's rows + exits, against a second
# implementation from docs/code-cf1.md; then the blind suite from the contract, its wrong references first.
code() {
    lake build fvapi fvapi-code-near >/dev/null || return 1
    python3 -I tests/code/check.py .lake/build/bin/fvapi .lake/build/bin/fvapi-code-near || return 1
    python3 -I -B TestsU5/code_suite.py .lake/build/bin/fvapi .lake/build/bin/fvapi-code-near --controls
}

# The statement digest (docs/contracts/U5-lookup.md D10): the recorded vectors, shared terms + limits
# through the shipped encoder, then `fvapi digest` end to end against an independent computation.
digest() {
    local rc=0
    lake build fvapi «fvapi-digest» «fvapi-tests-digest» >/dev/null 2>&1 || {
        printf 'digest: the executables do not build\n' >&2
        return 1
    }
    lake exe «fvapi-tests-digest» || rc=1
    python3 -I tests/digest/operation.py .lake/build/bin || rc=1
    return $rc
}

# Shipped modules import Init, Std, Fvapi + the vendored FvaRecheck library alone (`Decisions` →
# `Stack`: a Std-only server binary); the self-audit surface reaches no FvaRecheck module.
imports() { bash tools/check-imports.sh; }

spec() { sh .agent/spec-lint .agent/spec.md; }

# Stdlib-only gate helpers + suites; explicit configs prevent Pyrefly's silent basic fallback.
python() {
    local rc=0 ruff pyrefly
    ruff="$(pinned ruff)" || return 1
    pyrefly="$(pinned pyrefly)" || return 1
    "$ruff" check --config ruff.toml --output-format concise . || rc=1
    "$pyrefly" check --config pyrefly.toml --output-format=min-text --min-severity=warn \
        --threads 1 --skip-interpreter-query || rc=1
    return $rc
}

# Every shell script: `*.sh` + each other file whose shebang names sh or bash.
shell() {
    local files=()
    mapfile -t files < <(
        git ls-files -co --exclude-standard -- '*.sh'
        git ls-files -co --exclude-standard -z -- ':!*.sh' | xargs -0 awk 'FNR == 1 {
            if (/^#!(\/usr)?\/bin\/(env +)?(ba)?sh([ \t]|$)/) print FILENAME
            nextfile }'
    )
    if ! command -v shellcheck >/dev/null; then
        printf 'shell: shellcheck missing\n' >&2
        return 1
    fi
    if [[ ${#files[@]} -eq 0 ]]; then
        printf 'shell: no shell script found\n' >&2
        return 1
    fi
    shellcheck -- "${files[@]}"
}

# History + every tracked or untracked-unignored file; live validation stays off (no network);
# config .betterleaks.toml (default rules + the fvaRecheck digest allowlist; a missing file fails);
# --verbose names each finding (rule, file, line), its value redacted.
secrets() {
    local rc=0 leaks
    leaks="$(pinned betterleaks)" || return 1
    # HEAD's own history: a runner's clone has every branch, whose finds are their own runs'.
    "$leaks" git --config .betterleaks.toml --no-banner --redact --verbose --log-opts HEAD . || rc=1
    git ls-files -co --exclude-standard -z |
        xargs -0 -r "$leaks" dir --config .betterleaks.toml --no-banner --redact --verbose || rc=1
    return $rc
}

workflows() {
    local rc=0 zizmor actionlint
    zizmor="$(pinned zizmor)" || return 1
    actionlint="$(pinned actionlint)" || return 1
    "$zizmor" --no-progress .github/ || rc=1
    "$actionlint" || rc=1
    return $rc
}

# CI runs the gate as one job per gate.yml matrix shard: the matrix = the gate's shards, every
# stage has a shard, and job `gate` runs exactly one unconditional, unmasked
# `bash tools/gate.sh --shard "$SHARD"` step with SHARD bound to the matrix value and fail-fast
# off. Matched by YAML position (job keys at 2 spaces, job properties at 4, steps at 6, step keys
# at 8): the same text in a comment or a block scalar runs no gate and does not count. The weekly
# campaign's matrix (fuzz.yml) = every fuzz target.
fanout() {
    local rc=0 wf=.github/workflows/gate.yml matrix shards facts campaigns targets
    awk 'NF == 1 { print "fanout: stage " $1 " has no CI shard"; bad = 1 } END { exit bad }' \
        <<<"$STAGES" >&2 || rc=1
    matrix="$(sed -n 's/^ *shard: \[\(.*\)\]$/\1/p' "$wf" | tr -d ' ' | tr ',' '\n' | sort)"
    shards="$(shard_names | sort)"
    if [[ -z "$matrix" || "$matrix" != "$shards" ]]; then
        printf 'fanout: %s matrix shards [%s] != tools/gate.sh shards [%s]\n' "$wf" \
            "$(paste -sd, - <<<"$matrix")" "$(paste -sd, - <<<"$shards")" >&2
        rc=1
    fi
    # shellcheck disable=SC2016
    facts="$(awk '
        function flush() { if (run) { runs++; if (cond) masked++ } run = 0; cond = 0 }
        /^[^ #]/ { flush(); top = $0 }
        top == "jobs:" && /^  [^ #]/ { flush(); job = $1 }
        job == "gate:" {
            if ($0 ~ /^    (if|continue-on-error):/) jobmask = 1
            if ($0 ~ /^      fail-fast: false$/) failfast = 1
            if ($0 ~ /^      SHARD: \$\{\{ matrix\.shard \}\}$/) bound = 1
            if ($0 ~ /^      - /) flush()
            if ($0 ~ /^        run: bash tools\/gate\.sh --shard "\$SHARD"$/) run = 1
            if ($0 ~ /^(      - |        )(if|continue-on-error):/) cond = 1
        }
        END { flush(); print runs + 0, masked + 0, jobmask + 0, failfast + 0, bound + 0 }' "$wf")"
    if [[ "$facts" != "1 0 0 1 1" ]]; then
        printf 'fanout: %s job gate needs one unconditional, unmasked gate step, SHARD bound to the matrix + fail-fast false (runs masked job-mask fail-fast bound = %s)\n' \
            "$wf" "$facts" >&2
        rc=1
    fi
    campaigns="$(sed -n 's/^ *target: \[\(.*\)\]$/\1/p' .github/workflows/fuzz.yml | tr -d ' ' |
        tr ',' '\n' | sort)"
    targets="$(bash tools/fuzz.sh targets | sort)"
    if [[ -z "$targets" || "$campaigns" != "$targets" ]]; then
        printf 'fanout: fuzz.yml matrix targets [%s] != tools/fuzz.sh targets [%s]\n' \
            "$(paste -sd, - <<<"$campaigns")" "$(paste -sd, - <<<"$targets")" >&2
        rc=1
    fi
    return $rc
}

# Every pin (lean-toolchain, tools/tools.lock, workflow actions, Lake packages) has a row in
# docs/dependencies.md naming its update path + scanner.
deps() { bash tools/check-deps.sh; }

# Vendored upstream code (HACL* C, fvaRecheck Lean) = its lock, byte for byte, nothing extra (U3
# contract S1, D131 R1).
vendor() { bash tools/check-vendor.sh; }

# The SHA-256 C core under ASan + UBSan vs HACL's own one-shot (U3 contract S5).
native() { bash tests/native/run.sh; }

# Renovate's custom managers extract every pin they own (lean-toolchain, tools/tools.lock, a Lake
# manifest), and the lock file keeps one coherent version per tool.
renovate() { python3 -I tools/check-renovate.py; }

# The version Lake + the binary each read agree (exactly one nonempty value each); every rule
# file's frontmatter keeps the quoted `paths:` list the loader parses.
meta() {
    local rc=0 lean lake f
    lean="$(sed -n 's/^def version : String := "\(.*\)"$/\1/p' Fvapi/Version.lean)"
    lake="$(sed -n 's/^  version := v!"\(.*\)"$/\1/p' lakefile.lean)"
    if [[ -z "$lean" || "$lean" == *$'\n'* || "$lean" != "$lake" ]]; then
        printf 'meta: Fvapi/Version.lean version "%s" != lakefile.lean version "%s"\n' "$lean" "$lake" >&2
        rc=1
    fi
    for f in toolchain profile; do
        lean="$(sed -n "/^def $f : String :=/,/^$/p" Fvapi/Version.lean | grep -o '"[^"]*"')"
        if [[ "$f" == toolchain ]]; then lake="$(cat lean-toolchain)"; else lake="$(jq -r .id verify/profile.json)"; fi
        if [[ "$lean" != "\"$lake\"" ]]; then
            printf 'meta: Fvapi/Version.lean %s %s != "%s"\n' "$f" "$lean" "$lake" >&2
            rc=1
        fi
    done
    for f in .claude/rules/*.md; do
        [[ -e "$f" ]] || continue
        awk -v f="$f" '
            NR == 1 { if ($0 != "---") exit 0; fm = 1; next }
            fm && $0 == "---" { closed = 1; exit }
            fm && /^paths:/ { paths = 1; next }
            fm && /^[^ ]/ { paths = 0 }
            fm && paths && !/^  - "[^"]+"$/ { printf "meta: %s:%d: paths entry is not a quoted glob\n", f, NR; bad = 1 }
            END { if (fm && !closed) { printf "meta: %s: frontmatter not closed\n", f; bad = 1 } exit bad }
        ' "$f" >&2 || rc=1
    done
    return $rc
}

main() {
    local start shard="" rows row name shards
    registry_ok || exit 2
    if [[ $# -gt 0 ]]; then
        if [[ $# -ne 2 || "$1" != --shard ]] || ! shard_names | grep -x -F -- "$2" >/dev/null; then
            printf 'usage: tools/gate.sh [--shard %s]\n' "$(shard_names | paste -sd'|' -)" >&2
            exit 2
        fi
        shard="$2"
    fi
    start="$(stamp)"
    if [[ -n "$shard" ]]; then ledger_begin "shard:$shard"; else ledger_begin gate; fi
    # An array, not a `while read` loop: stages keep the caller's stdin.
    mapfile -t rows <<<"$STAGES"
    for row in "${rows[@]}"; do
        read -r name shards <<<"$row"
        if [[ -n "$name" && ( -z "$shard" || " $shards " == *" $shard "* ) ]]; then
            stage "$name" "${name//-/_}"
        fi
    done
    printf '\n=== gate%s ===\n' "${shard:+ (shard $shard)}"
    [[ $ledger_ok -eq 1 ]] || failed+=(ledger)
    if [[ ${#failed[@]} -ne 0 ]]; then
        printf 'FAILED: %s\n' "${failed[*]}"
        printf 'gate rc=1 %ss\n' "$(elapsed "$start")"
        exit 1
    fi
    printf 'gate rc=0 %ss\n' "$(elapsed "$start")"
}

# Sourcing exposes the stage functions without running the gate (tools/fast-gate.sh, probes).
if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
    main "$@"
fi
