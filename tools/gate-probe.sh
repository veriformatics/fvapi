#!/usr/bin/env bash
# Probes every purpose-built check of the gate (gate stages `probes` + `audit-probes`; contract U1
# P1): in a scratch copy of the worktree the check passes (control), fails once its bad input is
# planted — for the named cause, matched in its output — and passes again once the copy is restored
# byte for byte. A check that cannot fail and a clean tree print the same green. Run on vflab:
# tools/vflab-run bash tools/gate-probe.sh [--base | --audit]: --audit = the probes that read the
# built proofs or the capsule. (tools/vflab-run's own behaviour is qualified on the real host from
# the desktop: tools/vflab-run-probe.sh.) Prints one PROBE line each; exit status = probes that
# failed. FVAPI_PROBE_FILTER=REGEX runs the probes whose name matches (iteration alone; the count of
# the last line names them).
# Check + plant functions run indirectly, through probe().
# shellcheck disable=SC2329
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 1
mode="${1:---all}"
case "$mode" in --all | --base | --audit) ;; *) printf 'usage: gate-probe.sh [--base|--audit]\n' >&2; exit 2 ;; esac

# Make DIR a git-tracked copy of the worktree (the checks read `git ls-files`), or put a used copy
# back byte for byte. Pinned tools come along, so tool stages run offline, and the Lake build cache,
# so a plant rebuilds only what it changes (content-keyed traces).
restore() {
    local dir="$1"
    if [[ -d "$dir/.git" ]]; then
        git -C "$dir" reset -q --hard && git -C "$dir" clean -ffdxq -e /.lake -e /.tools
    else
        mkdir -p -- "$dir"
        git ls-files -co --exclude-standard -z | tar --null -T - -cf - | tar -C "$dir" -xf -
        git -C "$dir" init -q && git -C "$dir" add -A &&
            git -C "$dir" -c user.name=probe -c user.email=probe@invalid commit -q -m probe
    fi
    # CI keeps the multi-GB capsule here; probes share its revalidated external path instead.
    [[ ! -d "$root/.tools" ]] || rsync -a --delete --exclude=/capsules/ "$root/.tools/" "$dir/.tools/"
    [[ ! -d "$root/.lake" ]] || rsync -a --delete "$root/.lake/" "$dir/.lake/"
}

# probe NAME PLANT EXPECT CHECK… — CHECK passes on a clean copy, fails after PLANT with EXPECT in
# its output, passes again after the copy is restored. Probes run in the background on $jobs
# long-lived copies, one probe at a time each (one copy = the build cache, over 1 GB); the run after
# a restore is the control of the copy's next probe with the same check. Results print in
# declaration order once all finish.
jobs=4
results="$(mktemp -d)"
copies="$(mktemp -d)"
trap 'rm -rf "$results" "$copies"' EXIT
n=0
run_probe() {
    local dir="$copies/$1" name="$2" plant="$3" expect="$4" control=0 planted restored
    shift 4
    restore "$dir"
    if [[ "$(cat -- "$dir.passed" 2>/dev/null)" != "$*" ]]; then
        (cd -- "$dir" && "$@") >"$dir.control" 2>&1
        control=$?
        restore "$dir"
    fi
    rm -f -- "$dir.passed"
    (cd -- "$dir" && "$plant") >/dev/null 2>&1
    (cd -- "$dir" && "$@") >"$dir.planted" 2>&1
    planted=$?
    restore "$dir"
    (cd -- "$dir" && "$@") >"$dir.restored" 2>&1
    restored=$?
    [[ $restored -ne 0 ]] || printf '%s\n' "$*" >"$dir.passed"
    if [[ $control -eq 0 && $planted -ne 0 && $restored -eq 0 ]] &&
        grep -q -F -- "$expect" "$dir.planted"; then
        printf 'PROBE %s: fired (control 0, planted %d naming "%s", restored 0)\n' \
            "$name" "$planted" "$expect"
    else
        printf 'PROBE %s: FAILED (control %d, planted %d, restored %d; want 0, ≠0 naming "%s", 0)\n' \
            "$name" "$control" "$planted" "$restored" "$expect"
        sed 's/^/    planted: /' "$dir.planted" | tail -n 20
        [[ $control -eq 0 ]] || sed 's/^/    control: /' "$dir.control" | tail -n 20
        [[ $restored -eq 0 ]] || sed 's/^/    restored: /' "$dir.restored" | tail -n 20
    fi
}
owner=()
probe() {
    local slot busy
    [[ "$1" =~ ${FVAPI_PROBE_FILTER:-} ]] || return 0
    n=$((n + 1))
    while :; do
        busy=" $(jobs -rp | tr '\n' ' ')"
        for ((slot = 0; slot < jobs; slot++)); do
            [[ "$busy" == *" ${owner[slot]:-free} "* ]] || break 2
        done
        wait -n
    done
    run_probe "$slot" "$@" >"$results/$(printf '%03d' "$n")" 2>&1 &
    owner[slot]=$!
}

plant_marker() { touch .planted; }

# A gate main() over planted stages; `.planted` switches each scenario's bad case on.
run_main() { # STAGES-text FUNCTIONS-text ARGS…
    local stages="$1" fns="$2"
    shift 2
    bash -c 'source tools/gate.sh
STAGES="$1"
eval "$2"
shift 2
main "$@"' _ "$stages" "$fns" "$@" 2>&1
}

if [[ "$mode" != --audit ]]; then
# G1: a failing stage among passing ones → every stage runs, rc 1, the failure named.
aggregate() {
    local out rc
    out="$(run_main $'\nok-stage probe\nmid-stage probe\nlate-stage probe\n' \
        'ok_stage() { return 0; }; mid_stage() { [[ ! -e .planted ]] || return 3; }; late_stage() { return 0; }' \
        --shard probe)"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 1 && "$out" == *"mid-stage rc=3"* && "$out" == *"late-stage rc=0"* &&
        "$out" == *"FAILED: mid-stage"* && "$out" == *"gate rc=1"* ]] && return 1
    return 0
}
probe gate-aggregate plant_marker "FAILED: mid-stage" aggregate

# G1: a stage that exits its process cannot end the run; several failures are all named.
exits() {
    local out rc
    out="$(run_main $'\nfirst probe\nleaver probe\nsecond probe\nlast probe\n' \
        'first() { [[ ! -e .planted ]] || return 4; }; leaver() { [[ ! -e .planted ]] || exit 9; }; second() { return 0; }; last() { [[ ! -e .planted ]] || return 5; }' \
        --shard probe)"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 1 && "$out" == *"leaver rc=9"* && "$out" == *"second rc=0"* &&
        "$out" == *"FAILED: first leaver last"* ]] && return 1
    return 0
}
probe gate-stage-exit plant_marker "FAILED: first leaver last" exits

# G1/G2: an invalid registry (empty, undefined function, duplicate, shardless) fails before any
# stage runs, rc 2.
registry() {
    local out rc stages=$'\nok-stage probe\n'
    if [[ -e .planted ]]; then
        stages=$'\nok-stage probe\nghost-stage probe\nok-stage probe\nlonely\n'
    fi
    out="$(run_main "$stages" 'ok_stage() { return 0; }; lonely() { return 0; }')"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 2 && "$out" != *"=== "* ]] && return 2
    return 0
}
probe gate-registry plant_marker "has no function ghost_stage" registry

# G2: an unknown shard → rc 2, no stage runs (control: a real shard).
usage() {
    local out rc shard=probe
    [[ -e .planted ]] && shard=nonesuch
    out="$(run_main $'\nok-stage probe\n' 'ok_stage() { return 0; }' --shard "$shard")"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 2 && "$out" != *"=== "* ]] && return 2
    return 0
}
probe gate-usage plant_marker "usage: tools/gate.sh" usage

# G5: each stage's verdict + wall-clock lands in the step ledger as it ends (a red row
# `unclassified`; tree = the graded file set, an untracked file included); an unwritable ledger
# fails the run, named.
plant_ledger() { rm -rf .gate && mkdir -p .gate/ledger.tsv; }
ledger_rows() {
    local out rc tree want
    printf 'untracked\n' >probe-untracked
    out="$(run_main $'\nok-stage probe\nred-stage probe\n' \
        'ok_stage() { return 0; }; red_stage() { return 3; }' --shard probe)"
    rc=$?
    printf '%s\n' "$out"
    git add -A && tree="$(git write-tree)" || return 1
    want="$tree"$'\tshard:probe\tok-stage\tgreen\t-\n'"$tree"$'\tshard:probe\tred-stage\tred\tunclassified'
    [[ $rc -eq 1 && "$out" == *"FAILED: red-stage"* && "$out" != *ledger* &&
        "$tree" != "$(git rev-parse 'HEAD^{tree}')" &&
        "$(head -n 1 .gate/ledger.tsv)" == $'date\ttree\tkind\tstep\tseconds\tverdict\tclass' &&
        "$(tail -n +2 .gate/ledger.tsv | cut -f2-4,6,7)" == "$want" ]] &&
        awk -F'\t' 'NR > 1 && !(NF == 7 && $1 ~ /^[0-9-]+T[0-9:]+Z$/ && $5 ~ /^[0-9]+\.[0-9]$/) {
            bad = 1 } END { exit bad }' .gate/ledger.tsv
}
probe gate-ledger plant_ledger "ledger: cannot append" ledger_rows

# G3: a stage whose tool is absent fails (control: shellcheck on PATH).
shell_stage() {
    if [[ -e .planted ]]; then
        bash -c 'source tools/gate.sh; PATH=/nonexistent; shell'
    else
        bash -c 'source tools/gate.sh; shell'
    fi
}
probe gate-missing-tool plant_marker "shellcheck missing" shell_stage

# G3: a changed cached tool binary is not used: fetch-tools reinstalls it from the verified archive
# (the planted case fails if the corrupt bytes survive).
cached_tool() {
    local before after recorded
    bash tools/fetch-tools.sh zizmor >/dev/null || return 1
    if [[ -e .planted ]]; then
        printf 'corrupt' >>.tools/bin/zizmor
        before="$(sha256sum .tools/bin/zizmor | cut -d' ' -f1)"
        bash tools/fetch-tools.sh zizmor >/dev/null || return 1
        after="$(sha256sum .tools/bin/zizmor | cut -d' ' -f1)"
        recorded="$(awk '{ print $3 }' .tools/bin/.zizmor.stamp)"
        if [[ "$after" != "$before" && "$after" == "$recorded" ]]; then
            printf 'corrupt cached binary replaced\n'
            return 1
        fi
    fi
    return 0
}
probe tool-identity plant_marker "corrupt cached binary replaced" cached_tool

# G3: a transient HTTP error outside curl's default retry list is retried: fetch-tools installs a
# probe tool from a local server that answers its first request with 618 (planted: every request).
fetch_retry() {
    local dir port rc server fails=1
    [[ -e .planted ]] && fails=99
    dir="$(mktemp -d)"
    printf '#!/bin/sh\nexit 0\n' >"$dir/probe-tool"
    chmod +x "$dir/probe-tool"
    tar -C "$dir" -czf "$dir/probe-tool-1.0.0.tar.gz" probe-tool
    python3 -I -c '
import http.server
import sys

fails, data = int(sys.argv[1]), open(sys.argv[2], "rb").read()


class Handler(http.server.BaseHTTPRequestHandler):
    seen = 0

    def do_GET(self):
        Handler.seen += 1
        if Handler.seen <= fails:
            self.send_response(618)
            self.end_headers()
            return
        self.send_response(200)
        self.send_header("Content-Length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *args):
        pass


server = http.server.HTTPServer(("127.0.0.1", 0), Handler)
print(server.server_address[1], flush=True)
server.serve_forever()' "$fails" "$dir/probe-tool-1.0.0.tar.gz" >"$dir/port" &
    server=$!
    for _ in $(seq 100); do
        [[ -s "$dir/port" ]] && break
        sleep 0.1
    done
    port="$(cat "$dir/port")"
    sed -i '/^probe-tool /d' tools/tools.lock
    printf 'probe-tool 1.0.0 linux-x86_64 %s http://127.0.0.1:%s/probe-tool-1.0.0.tar.gz\n' \
        "$(sha256sum "$dir/probe-tool-1.0.0.tar.gz" | cut -d' ' -f1)" "$port" >>tools/tools.lock
    rm -f .tools/cache/probe-tool-1.0.0.tar.gz .tools/bin/probe-tool .tools/bin/.probe-tool.stamp
    bash tools/fetch-tools.sh probe-tool
    rc=$?
    kill "$server" 2>/dev/null
    rm -rf -- "$dir"
    return "$rc"
}
probe fetch-retry plant_marker "error: 618" fetch_retry

# python: both pinned scanners fire inside unannotated helpers; a missing config stays red.
python_stage() { bash -c 'source tools/gate.sh; python'; }
plant_python_lint() {
    printf 'def lint_probe():\n    return ruff_probe_missing_name\n' >tools/python-probe.py
}
plant_python_type() {
    printf 'import importlib.util\ndef type_probe():\n    spec = importlib.util.spec_from_file_location("probe", "probe.py")\n    return spec.loader\n' >tools/python-probe.py
}
plant_python_warning() {
    printf 'def warning_probe():\n    try:\n        int("invalid")\n    except (ValueError, UnicodeError):\n        pass\n' >tools/python-probe.py
}
plant_python_config() { plant_python_type; rm pyrefly.toml; }
plant_python_ruff_missing() { sed -i '/^ruff /d' tools/tools.lock; }
plant_python_pyrefly_missing() { sed -i '/^pyrefly /d' tools/tools.lock; }
probe python-ruff plant_python_lint "F821" python_stage
probe python-pyrefly plant_python_type "[missing-attribute]" python_stage
probe python-warning plant_python_warning "[unreachable-except-clause]" python_stage
probe python-config plant_python_config "pyrefly.toml" python_stage
probe python-ruff-missing plant_python_ruff_missing "no pinned tool matches linux-x86_64 ruff" python_stage
probe python-pyrefly-missing plant_python_pyrefly_missing "no pinned tool matches linux-x86_64 pyrefly" python_stage

# wire: the raw check cap is enforced by the shipped decision function, not a fixture.
plant_wire_cap() { sed -i 's/body.size ≤ 65536/body.size ≤ 65537/' Fvapi/Wire/Decide.lean; }
wire_stage() {
    lake build fvapi >/dev/null 2>&1 || return 1
    bash -c 'source tools/gate.sh; wire'
}
probe wire-body-cap plant_wire_cap "wire: check_over_cap" wire_stage

# digest: a changed encoding fails its recorded vectors; a record that is not compared byte for byte
# lets the caller's file add to standard output.
plant_digest_encoding() {
    sed -i 's/out.push (UInt8.ofNat (n % 128 + 128))/out.push (UInt8.ofNat (n % 128))/' FvapiLean/Digest/Direct.lean
}
plant_digest_stdout() {
    sed -i 's/ ∧ answer.print = bytes then some answer/ then some answer/' Fvapi/DigestAnswer.lean
}
digest_stage() { bash -c 'source tools/gate.sh; digest'; }
probe digest-encoding plant_digest_encoding "digest vectors: uleb-128" digest_stage
probe digest-stdout plant_digest_stdout "a file whose child writes an empty line" digest_stage

# code: an instruction that takes a byte less, an order that puts more differences first, a vector
# that is not what the second implementation says.
code_check() {
    lake build fvapi fvapi-code-near >/dev/null 2>&1 &&
        python3 -I tests/code/check.py .lake/build/bin/fvapi .lake/build/bin/fvapi-code-near --count 40
}
plant_code_table() { sed -i 's/(0, 0x43, 0x43, \[\.raw 4\])/(0, 0x43, 0x43, [.raw 3])/' Fvapi/Code/Instr.lean; }
probe code-table plant_code_table "code: FAIL every opcode" code_check
plant_code_apart() { sed -i 's/(a\.apart < b\.apart ||/(b.apart < a.apart ||/' Fvapi/Code/Near.lean; }
probe code-apart plant_code_apart "code: FAIL near" code_check
plant_code_vector() { sed -i '0,/"things": "f0 t0"/s//"things": "f0 t1"/' docs/code-cf1/vectors.json; }
probe code-vector plant_code_vector "vectors.json is not what cf1.py says" code_check
# The stage's blind suite: a wrong answer, and a case that the inventory does not list, are named.
blind_code() {
    lake build fvapi fvapi-code-near >/dev/null 2>&1 &&
        python3 -I -B TestsU5/code_suite.py .lake/build/bin/fvapi .lake/build/bin/fvapi-code-near \
            --case '^cli/control-plain$' --count 0
}
plant_code_blind() { sed -i 's/own\.index}" detail/own.index}" id/' Fvapi/Code/Report.lean; }
probe code-blind plant_code_blind "FAIL cli/control-plain" blind_code
plant_code_unlisted() { sed -i '/^cli\/control-plain\t/d' TestsU5/code_cases.tsv; }
probe code-unlisted plant_code_unlisted "code_cases.tsv inventory drift" blind_code

# bundle: device numbers as GNU tar writes them for devices; a member of the entry that nobody compares; an export taken
# by its pieces alone; a name given over an empty directory; every way walked from its top; a bar that nothing keeps.
bundle_check() {
    lake build fvapi-bundle-probe >/dev/null 2>&1 &&
        python3 -I tests/bundle/bundle_check.py .lake/build/bin/fvapi-bundle-probe --count 12
}
plant_bundle_devices() {
    sed -i 's/ascii "00" ++ zeros 247/ascii "00" ++ zeros 64 ++ field (ascii "0000000") 8 ++ field (ascii "0000000") 8 ++ zeros 167/' \
        Fvapi/Bundle/Archive.lean
}
probe bundle-devices plant_bundle_devices "GNU tar writes other bytes: 0" bundle_check
plant_bundle_member() { sed -i 's/^  Manifest\.entryFields\.all /  (Manifest.entryFields.filter (·.1 != "claim")).all /' Fvapi/Bundle/Take.lean; }
probe bundle-member plant_bundle_member "entry against" bundle_check
plant_bundle_sum() { sed -i 's/ && hash whole == each\.sha256$//' Fvapi/Bundle/Take.lean; }
probe bundle-sum plant_bundle_sum "an export with another sum" bundle_check
plant_bundle_over() { sed -i 's/match ← tell (\.renameNew folder temporary name) with/match ← tell (.replace folder temporary name) with/' Fvapi/Bundle/Unpack.lean; }
probe bundle-over plant_bundle_over "a directory is at the path already" bundle_check
plant_bundle_walk() { sed -i 's/trail\.take (shared trail way)/trail.take 0/' Fvapi/Bundle/Unpack.lean; }
probe bundle-walk plant_bundle_walk "files + directories" bundle_check
plant_bundle_cost() { sed -i 's/^SECONDS, BYTES = 5\.0/SECONDS, BYTES = 0.0/' tests/bundle/bundle_check.py; }
probe bundle-cost plant_bundle_cost "above 0.0 s" bundle_check

# serve: a place that nobody gives back; a send past the end of its bytes; a key file that is read
# once; a body in chunks that is taken for none.
serve_loops() {
    lake build «fvapi-serve-loops» >/dev/null 2>&1 && timeout 120 .lake/build/bin/fvapi-serve-loops
}
plant_serve_places() { sed -i 's/⟨rooms\.bodies - need\.body\.toNat,/⟨rooms.bodies,/' Fvapi/Serve/House.lean; }
probe serve-loops plant_serve_places "FAIL given back" serve_loops
plant_serve_net() {
    sed -i 's/lean_alloc_sarray(1, (size_t)size, sizeof piece)/lean_alloc_sarray(1, (size_t)size, (size_t)size - 1)/' c/fvapi_net.c
}
probe serve-net plant_serve_net "AddressSanitizer" bash tests/serve/net.sh
serve_live() {
    lake build fvapi >/dev/null 2>&1 && python3 -I tests/serve/live.py .lake/build/bin/fvapi replies
}
plant_serve_cached() {
    sed -i -e 's/^def House\.file /initialize firstText : IO.Ref (Option ByteArray) ← IO.mkRef none\n\ndef House.file /' \
        -e 's/^  let text ← KeyFile\.read house\.state$/  let text ← if (← firstText.get).isSome then firstText.get else KeyFile.read house.state\n  firstText.set text/' \
        Fvapi/Serve/House.lean
}
probe serve-cached plant_serve_cached "FAIL the old key" serve_live
serve_proxy() {
    local caddy
    lake build fvapi >/dev/null 2>&1 || return 1
    caddy="$(bash -c 'source tools/gate.sh; pinned caddy')" || return 1
    python3 -I tests/serve/proxy.py .lake/build/bin/fvapi "$caddy" --count 400
}
serve_effects() {
    lake build fvapi «fvapi-store-load» >/dev/null 2>&1 &&
        python3 -I tests/serve/strain.py .lake/build/bin/fvapi .lake/build/bin/fvapi-store-load dry ends
}
plant_serve_early() {
    sed -i 's/^    | \.ok ticket => match ← IO\.wait ticket\.answer with$/    | .ok ticket =>\n     let early := plan.reply ask cursors .null\n     if early.status = 200 then return .ok early\n     match ← IO.wait ticket.answer with/' \
        Fvapi/Lookup.lean
}
probe serve-effects plant_serve_early "nothing on record" serve_effects
plant_serve_chunks() { sed -i 's/head\.values "transfer-encoding"/head.values "transfer-encodings"/' Fvapi/Http/Head.lean; }
probe serve-proxy plant_serve_chunks "FAIL two readings" serve_proxy

# tests-u7: a reply that names the store for the caller, and a case that the inventory does not list; acceptance: another
# toolchain told, and a case of no unit.
blind_service() {
    lake build fvapi >/dev/null 2>&1 &&
        python3 -I -B TestsU7/suite.py .lake/build/bin/fvapi --case '^access\.fields$'
}
plant_u7_red() { sed -i 's/("caller_id", \.str founder\.caller)/("caller_id", .str founder.store)/' Fvapi/Serve/Core.lean; }
probe tests-u7-red plant_u7_red "FAIL access.fields" blind_service
plant_u7_unlisted() { sed -i '/^access\.fields\t/d' TestsU7/cases.tsv; }
probe tests-u7-unlisted plant_u7_unlisted "cases.tsv" blind_service
# tests-u8: one file more than an archive may have, and a case that the inventory does not list.
blind_bundles() {
    lake build fvapi fvapi-bundle-probe >/dev/null 2>&1 &&
        python3 -I -B TestsU8/suite.py .lake/build/bin/fvapi-bundle-probe .lake/build/bin/fvapi --case '^a1\.files-4096-4097-pack$'
}
plant_u8_red() { sed -i 's/^def most : Nat := 4096$/def most : Nat := 4097/' Fvapi/Bundle/Archive.lean; }
probe tests-u8-red plant_u8_red "FAIL a1.files-4096-4097-pack" blind_bundles
plant_u8_unlisted() { sed -i '/^a1\.files-4096-4097-pack\t/d' TestsU8/cases.tsv; }
probe tests-u8-unlisted plant_u8_unlisted "cases.tsv" blind_bundles
# tests-u9: a lookup whose answer was lost goes out again, and a case that the inventory does not list.
blind_client() {
    lake build fvapi «fvapi-digest» >/dev/null 2>&1 &&
        python3 -I -B TestsU9/suite.py .lake/build/bin/fvapi .lake/build/bin/fvapi-digest --case '^b5\.retries-lookup-strict$'
}
plant_u9_red() { sed -i 's/(if recorded then \[6, 7\] else/(if recorded ∧ false then [6, 7] else/' Fvapi/Client/Curl.lean; }
probe tests-u9-red plant_u9_red "FAIL b5.retries-lookup-strict" blind_client
plant_u9_unlisted() { sed -i '/^b5\.retries-lookup-strict\t/d' TestsU9/cases.tsv; }
probe tests-u9-unlisted plant_u9_unlisted "cases.tsv" blind_client
# The suite's cases over Lean's own tools take the shipped helper only where it answers as one, else a way without it.
blind_helper() {
    lake build fvapi «fvapi-digest» >/dev/null 2>&1 &&
        python3 -I -B TestsU9/suite.py .lake/build/bin/fvapi .lake/build/bin/fvapi-digest --count 0 --real --case '^real\.d2\.module'
}
plant_u9_helper() { sed -i 's/  if env.header.isModule then/  if env.header.isModule \&\& false then/' FvapiLean/Challenge.lean; }
probe tests-u9-helper plant_u9_helper "FAIL real.d2.module-prelude-sorry-canary" blind_helper
# tests-u10: a time that nobody took is left out of the event, + a case that the inventory does not list.
blind_check() {
    lake build fvapi «fvapi-digest» >/dev/null 2>&1 &&
        python3 -I -B TestsU10/suite.py .lake/build/bin/fvapi .lake/build/bin/fvapi-digest --case '^live\.event$'
}
plant_u10_red() { sed -i 's/^      ("certificate_ms", \.int ((tried\.map (·\.ms))\.getD 0))\]$/      ("certificate_us", .int 0)]/' Fvapi/Serve/Checking.lean; }
probe tests-u10-red plant_u10_red "FAIL live.event" blind_check
plant_u10_unlisted() { sed -i '/^live\.event\t/d' TestsU10/cases.tsv; }
probe tests-u10-unlisted plant_u10_unlisted "cases.tsv" blind_check
# client: a statement that is no target's goes to the checkers; the proxy's root is not named to curl; another false theorem.
client_real() { lake build fvapi «fvapi-digest» >/dev/null 2>&1 && python3 -I tests/client/real.py .lake/build/bin/fvapi other; }
plant_client_real() { sed -i 's/textAt target "statement_digest" == digest$/textAt target "statement_digest" == digest || true/' Fvapi/Client/Verify.lean; }
probe client-real plant_client_real "FAIL other" client_real
client_served() {
    local caddy
    lake build fvapi «fvapi-digest» >/dev/null 2>&1 || return 1
    caddy="$(bash -c 'source tools/gate.sh; pinned caddy')" || return 1
    python3 -I tests/client/served.py .lake/build/bin/fvapi "$caddy"
}
plant_client_served() { sed -i 's/, ("capath", some "none")\] else \[\])/] else [])/' Fvapi/Client/Curl.lean; }
probe client-served plant_client_served "FAIL his authority alone" client_served
plant_client_canary() { sed -i 's/"ie":20}$/"ie":21}/' Fvapi/Client/canary.ndjson; }
probe client-canary plant_client_canary "differ" bash -c 'source tools/gate.sh; canary_text'
# check: the constants that a literal needs without naming them left out of the comparison; another coverage than the
# manifest's; whichever revision an entry has.
check_part() {
    local what="$1"
    shift
    lake build fvapi «fvapi-digest» >/dev/null 2>&1 && python3 -I "tests/check/$what.py" .lake/build/bin/fvapi "$@"
}
check_service() {
    local caddy
    caddy="$(bash -c 'source tools/gate.sh; pinned caddy')" || return 1
    check_part service "$caddy" refusals
}
plant_check_maker() { sed -i 's/#\[\] #\[\] (checker :: targets)\.toArray then/#[] #[] #[checker] then/' FvapiLean/Certificate.lean; }
probe check-maker plant_check_maker "FAIL another" check_part maker another
plant_check_caller() { sed -i 's/ ∨ textAt checker "coverage" ≠ coverage then/ ∨ textAt checker "coverage" ≠ coverage ∧ coverage = "" then/' Fvapi/Client/Check.lean; }
probe check-caller plant_check_caller "FAIL another coverage" check_part caller "another coverage"
plant_check_service() { sed -i 's/SealedRoot\.revision? root id (some ask\.revision) with/SealedRoot.revision? root id none with/' Fvapi/Check/Answer.lean; }
probe check-service plant_check_service "FAIL refusals: another revision" check_service
# compat: a con kernel's decline read off any line of what it says (U2 L4); another file than the pinned one.
compat_case() { lake build fvapi >/dev/null 2>&1 && python3 -I tests/client/compat.py .lake/build/bin/fvapi forged-decline; }
plant_compat_decline() { sed -i 's/ ((text\.splitOn "\\n")\.headD "")$/ text/' Fvapi/Verify/Recheck.lean; }
probe compat-decline plant_compat_decline "FAIL forged-decline" compat_case
plant_compat_pin() { sed -i 's/"challenge": "/"challenge": "0/' verify/compat/cases.json; }
probe compat-pin plant_compat_pin "not the pinned files" compat_case
accepted() { lake build fvapi >/dev/null 2>&1 && bash tests/acceptance/run.sh --units U7 .lake/build/bin/fvapi; }
plant_accepted_red() { sed -i 's/lean4:v4\.35\.0/lean4:v4.35.1/' Fvapi/Version.lean; }
probe acceptance-red plant_accepted_red "FAIL IF01" accepted
plant_accepted_unlisted() { sed -i '/^LO09\t/d' tests/acceptance/units.tsv; }
probe acceptance-unlisted plant_accepted_unlisted "No units.tsv row for LO09" accepted

# tests-store: a test that fails, and a script that no row or rule places, are named.
store_tests() { lake build fvapi >/dev/null 2>&1 && python3 -I tests/store/run.py pin-selected; }
plant_store_red() { printf 'raise SystemExit("planted")\n' >tests/store/model/pin-selected.py; }
probe tests-store-red plant_store_red "FAIL model/pin-selected.py" store_tests
plant_store_loose() { printf 'print("nobody runs this")\n' >tests/store/model/loose.py; }
probe tests-store-unplaced plant_store_loose "UNPLACED tests/store/model/loose.py" store_tests

# tests-u4: a blind case that fails, one the suite's runner never reported, and one never seen red, are named.
blind_cases() {
    lake build fvapi >/dev/null 2>&1 &&
        python3 -I tests/store/blind.py .lake/build/bin/fvapi --case '^(G|C00|C10)-'
}
plant_blind_red() { sed -i 's/^                case\.run(harness)$/                raise Failure("planted")/' TestsU4/suite.py; }
probe tests-u4-red plant_blind_red "FAIL G-exact-genesis-current-binary planted" blind_cases
plant_blind_dropped() {
    sed -i 's/^            evidence = Evidence()$/            if case is cases[-1]:\n                break\n            evidence = Evidence()/' TestsU4/suite.py
}
probe tests-u4-dropped plant_blind_dropped "MISSING " blind_cases
# tests-u4-native: a case that needs the simulated store without its row, and a row whose case passes, are named.
native_cases() {
    lake build fvapi >/dev/null 2>&1 &&
        python3 -I tests/store/blind.py .lake/build/bin/fvapi --native --case '^(G|S16)-'
}
plant_native_unlisted() { sed -i '/^S16-before-cut-/d' tests/store/native/model-only.tsv; }
probe tests-u4-native-unlisted plant_native_unlisted "FAIL S16-before-cut-" native_cases
plant_native_excused() { printf 'G-exact-genesis-current-binary\tcut\n' >>tests/store/native/model-only.tsv; }
probe tests-u4-native-excused plant_native_excused "PASS G-exact-genesis-current-binary" native_cases
# tests-u4n: a case that fails, and a case that the inventory does not list, are named.
engine_cases() {
    lake build fvapi fvapi-store-engine-host >/dev/null 2>&1 &&
        python3 -I -B TestsU4N/suite.py --case '^engine/config$'
}
plant_u4n_red() { sed -i 's/^            case\.run(t)$/            raise Failure("planted")/' TestsU4N/suite.py; }
probe tests-u4n-red plant_u4n_red "FAIL engine/config planted" engine_cases
plant_u4n_unlisted() { sed -i '/^engine\/config\t/d' TestsU4N/cases.tsv; }
probe tests-u4n-unlisted plant_u4n_unlisted "cases.tsv inventory drift" engine_cases
# tests-u5: a case over the engine that fails, a blind one that fails, and one that the inventory does not list,
# are named.
lookup_cases() {
    lake build fvapi-lookup-probe >/dev/null 2>&1 && .lake/build/bin/fvapi-lookup-probe raced
}
plant_u5_stale() {
    sed -i 's/then lookup engine ask still attempts$/then (if attempts = 99 then lookup engine ask still attempts else return failed (.busy "catalog"))/' \
        Fvapi/Lookup.lean
}
probe tests-u5-stale plant_u5_stale "FAIL raced-once" lookup_cases
blind_lookups() {
    lake build fvapi >/dev/null 2>&1 &&
        python3 -I -B TestsU5/suite.py .lake/build/bin/fvapi --case '^keys/split$'
}
plant_u5_red() {
    sed -i 's/^            compare(driver, case\.ident, case\.data, case\.args)$/            raise AssertionError(case.ident + " planted")/' TestsU5/suite.py
}
probe tests-u5-red plant_u5_red "FAIL seed=5013 keys/split planted" blind_lookups
plant_u5_unlisted() { sed -i '/^keys\/split\t/d' TestsU5/cases.tsv; }
probe tests-u5-unlisted plant_u5_unlisted "cases.tsv inventory drift" blind_lookups
blind_records() { python3 -I -B TestsU4/check_evidence.py "$1" --baseline "$1"; }
plant_blind_unproved() { sed -i 's/"G-exact-genesis-current-binary"/"G-exact-genesis-current-unproved"/' TestsU4/cases_codec.py; }
probe tests-u4-evidence plant_blind_unproved "red evidence covers the exact current inventory" \
    blind_records TestsU4/evidence/red-a8e16bd.jsonl.gz

# imports: a shipped module importing `Lean`.
plant_import() { sed -i '1i import Lean' Fvapi/Cli.lean; }
probe imports plant_import "import Lean" bash tools/check-imports.sh

# imports: a shipped module importing the audit tree (U2: Fvapi/** never imports FvapiSpec/Self/Proof).
plant_audit_import() { sed -i '1i import FvapiSpec.Policy' Fvapi/Cli.lean; }
probe imports-audit-tree plant_audit_import "import FvapiSpec.Policy" bash tools/check-imports.sh

# imports (D131): shipped code importing the vendored package's proofs; the vendored library
# importing fvapi.
plant_recheck_proof() { sed -i '1i import FvaRecheck.Proof' Fvapi/Cli.lean; }
probe imports-recheck-proof plant_recheck_proof "import FvaRecheck.Proof" bash tools/check-imports.sh
plant_recheck_upward() { sed -i '1i import Fvapi.Json' vendor/fvaRecheck/FvaRecheck/Json.lean; }
probe imports-recheck-library plant_recheck_upward "import Fvapi.Json" bash tools/check-imports.sh
plant_helper_import() { sed -i '1i import FvapiSpec.Hash' FvapiLean/Digest/Direct.lean; }
probe imports-helper plant_helper_import "import FvapiSpec.Hash" bash tools/check-imports.sh
plant_self_audit_import() { sed -i '1i import Fvapi.Verify.Recheck' Fvapi/Verify/Profile.lean; }
probe imports-self-audit plant_self_audit_import "self-audit surface" bash tools/check-imports.sh

# imports: the kit of a checker, which lies in an entry's package by itself, asks for more than Init.
plant_kit_import() { sed -i '1i import Std' FvapiKit.lean; }
probe imports-kit plant_kit_import "FvapiKit.lean:1: import Std" bash tools/check-imports.sh

# imports: a module that is no maker of commands hands one to the store's writer.
plant_submit() { printf '\ndef planted (engine : Fvapi.Store.Engine) := engine.submit\n' >>Fvapi/Cli.lean; }
probe imports-submit plant_submit "submits them to the store" bash tools/check-imports.sh

# profile: a tampered kernel hash; a dropped comparator target; a missing kernel; a wrong id; a wrong
# runtime digest. The runtime manifest (≈ 18k files) is hashed once here by the stage's own rule and
# reused; the gate's `profile` stage hashes it in full on every run.
if prefix="$(lean --print-prefix 2>/dev/null)"; then
    FVAPI_RUNTIME_DIGEST="$(cd "$prefix" && find . -type f -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum | cut -c1-64)"
    export FVAPI_RUNTIME_DIGEST
fi
profile_stage() { bash tools/check-profile.sh; }
jq_edit() { jq "$1" verify/profile.json >verify/profile.tmp && mv verify/profile.tmp verify/profile.json; }
plant_kernel_sha() { jq_edit '.kernels[0].sha256 = ("0" * 64)'; }
probe profile-kernel plant_kernel_sha "leanchecker: " profile_stage
plant_target() { jq_edit '.comparator.targets -= ["Nat.add"]'; }
probe profile-targets plant_target "comparator targets" profile_stage
plant_runset() { jq_edit 'del(.kernels[3])'; }
probe profile-runset plant_runset "service run set" profile_stage
plant_id() { jq_edit '.id = "sha256:" + ("0" * 64)'; }
probe profile-id plant_id "!= recomputed" profile_stage
plant_runtime() { jq_edit '.runtime.sha256 = ("0" * 64)'; }
probe profile-runtime plant_runtime "runtime manifest" profile_stage
plant_library() { jq_edit '.kernels[0].libraries[0].sha256 = ("0" * 64)'; }
probe profile-library plant_library "leanchecker: library" profile_stage
# The profile id recomputed after a plant (jq canonical bytes, no final LF), so the planted field is
# the only difference a check can name.
reid() {
    local d
    d="$(jq -S -c 'del(.id)' verify/profile.json | head -c -1 | sha256sum | cut -c1-64)"
    jq_edit ".id = \"sha256:$d\""
}
plant_recheck_pin() { jq_edit '.recheck.commit = ("0" * 40)' && reid; }
probe profile-recheck plant_recheck_pin "recheck fields differing from the lock: ['commit']" \
    profile_stage
plant_recheck_mode() { jq_edit '.recheck.mode = "off"' && reid; }
probe profile-mode plant_recheck_mode "the shipped profile runs mode full" profile_stage
plant_canary_pin() { jq_edit '.canaries.files["prelude-15704/replaced-prelude"] = ("0" * 64)'; }
probe profile-canary-pin plant_canary_pin "canaries.files != pinned canary set" profile_stage
plant_canary_bytes() {
    local cache
    cache="$(python3 -I tools/canaries.py)" || return 1
    printf 'planted' >"$cache/prelude-15704/replaced-prelude.ndjson"
}
probe profile-canary-bytes plant_canary_bytes "canaries.files.prelude-15704/replaced-prelude" profile_stage

# Lake must trace the file included in the shipped runner, not only its importing Lean source.
plant_inventory_embed() { printf '\n-- FVAPI_EMBEDDED_PROBE\n' >>tools/lean/Inventory.lean; }
inventory_embed_stage() {
    lake build fvapi >/dev/null 2>&1 || return 2
    if grep -a -q -F FVAPI_EMBEDDED_PROBE .lake/build/bin/fvapi; then
        printf 'embedded checker source changed binary\n'
        return 1
    fi
    return 0
}
probe inventory-embedded-source plant_inventory_embed "embedded checker source changed binary" inventory_embed_stage

# P7 zero-site controls: well-typed serializer + substitution defects must fail assertions.
plant_rc_json() {
    sed -i 's/)).getD .null/)).getD (.int 0)/' Fvapi/Verify/Replay.lean
}
probe replay-rc-json-exact plant_rc_json "assertion: replay-rc-json-exact" \
    bash tests/replay/rc-json-exact.sh
plant_placeholder_substitution() {
    python3 -I - <<'PY'
from pathlib import Path
# D131: in-text {axioms} is rendered at two sites (argv pieces, config template strings).
path = Path("Fvapi/Verify/Recheck.lean")
text = path.read_text()
old = 't.replace "{axioms}" (",".intercalate axioms)'
assert text.count(old) == 2
path.write_text(text.replace(old, 't.replace "{unbound_axioms}" (",".intercalate axioms)'))
PY
}
probe replay-placeholder-substitution plant_placeholder_substitution \
    "assertion: replay-placeholder-substitution" bash tests/replay/placeholder-substitution.sh

# lean-style: a tab in a Lean source.
plant_tab() { printf '\t-- tab\n' >>Fvapi/Version.lean; }
probe lean-style plant_tab ": tab" bash tools/lean-style.sh

# fanout: a missing shard; a disabled gate step; a masked one; SHARD unbound; fail-fast on.
fanout_stage() { bash -c 'source tools/gate.sh; fanout'; }
plant_matrix() { sed -i 's/^\( *shard: \[.*\), audit\(.*\]\)$/\1\2/' .github/workflows/gate.yml; }
probe fanout-shards plant_matrix "matrix shards" fanout_stage
plant_disabled() {
    sed -i 's/^\(      - name: Run the gate shard\)$/\1\n        if: false/' .github/workflows/gate.yml
}
probe fanout-disabled plant_disabled "unconditional, unmasked" fanout_stage
plant_masked() {
    sed -i 's/^\(      - name: Run the gate shard\)$/\1\n        continue-on-error: true/' .github/workflows/gate.yml
}
probe fanout-masked plant_masked "unconditional, unmasked" fanout_stage
plant_unbound() { sed -i '/^      SHARD: \${{ matrix.shard }}$/d' .github/workflows/gate.yml; }
probe fanout-unbound plant_unbound "SHARD bound" fanout_stage
plant_failfast() { sed -i 's/^      fail-fast: false$/      fail-fast: true/' .github/workflows/gate.yml; }
probe fanout-failfast plant_failfast "fail-fast false" fanout_stage
# fanout: a fuzz target without its weekly campaign.
plant_fuzz_matrix() { sed -i 's/, net-actions\]$/]/' .github/workflows/fuzz.yml; }
probe fanout-fuzz plant_fuzz_matrix "fuzz.yml matrix targets" fanout_stage

# deps: a pinned tool without a dependency-table row.
plant_tool() {
    printf 'planted 1.0.0 linux-x86_64 %064d https://github.com/planted/planted/releases/download/v1.0.0/planted.tar.gz\n' 0 \
        >>tools/tools.lock
}
probe deps plant_tool "planted has no row" bash tools/check-deps.sh

plant_afl_upstream() { sed -i 's#github.com/AFLplusplus/AFLplusplus/#github.com/planted/fuzzer/#' tools/afl.lock; }
probe deps-afl plant_afl_upstream "planted/fuzzer has no row" bash tools/check-deps.sh
plant_afl_pin() { sed -i '/^afl++ /d' tools/afl.lock; }
probe deps-afl-pin plant_afl_pin "tools/afl.lock:pin-line has no row" bash tools/check-deps.sh

# native: a wrong total length in the SHA-256 core (digest mismatch); one block read past each chunk
# (only a live AddressSanitizer catches it).
plant_native_total() {
    sed -i 's/n % 64, (uint64_t)n, out);/n % 64, (uint64_t)n + 1, out);/' c/fvapi_sha256_core.c
}
plant_native_overread() {
    sed -i 's/update_nblocks((uint32_t)n, /update_nblocks((uint32_t)n + 64, /' c/fvapi_sha256_core.c
}
probe native-total plant_native_total "MISMATCH one-shot" bash tests/native/run.sh
probe native-asan plant_native_overread "AddressSanitizer" bash tests/native/run.sh

# fsync: the real external object's finalizer must preserve a reused descriptor; ASan stays live.
plant_fsync_lifecycle() {
    sed -i 's/writer->closed = true;/writer->closed = false;/' c/fvapi_fsync.c
}
plant_fsync_asan() {
    sed -i '/free(writer->path);/i\    writer->path[strlen(writer->path) + 1] = 0;' c/fvapi_fsync.c
}
probe fsync-lifecycle plant_fsync_lifecycle "explicit close did not persist closed flag" \
    bash tests/fsync/native.sh
probe fsync-asan plant_fsync_asan "AddressSanitizer" bash tests/fsync/native.sh

# tests-store: the store's file calls — a close that keeps the descriptor's number, an open that fails without
# giving its owner back.
plant_store_close() {
    sed -i '/^LEAN_EXPORT lean_obj_res fvapi_files_close/,/^}/s/^    file->fd = -1;$/    (void)0;/' c/fvapi_store.c
}
plant_store_leak() { sed -i 's/^        fvapi_file_free(file);$/        (void)file;/' c/fvapi_store.c; }
probe store-lifecycle plant_store_close "store lifecycle: a second close" bash tests/store/native/lifecycle.sh
probe store-leak plant_store_leak "LeakSanitizer" bash tests/store/native/lifecycle.sh

# fuzz-replay: each target's property holds its committed corpus — the JSON printer loses a minus
# sign, the wire query joins items with `;`, an encoded response gains a byte, a stored record passes in
# another print, the SHA-256 core hashes a block too many, the writer guard loses its closed flag, a closed
# file keeps its number: each failure names its input. A read one
# byte past the input that leaves the digest right = AddressSanitizer's alone.
fuzz_target() { FVAPI_FUZZ_TARGET="$1" bash -c 'source tools/gate.sh; fuzz_replay'; }
plant_fuzz_json() { sed -i 's/pushNat (if n < 0 then out.push 0x2D else out) n.natAbs/pushNat out n.natAbs/' Fvapi/Json/Print.lean; }
plant_fuzz_request() { sed -i 's/pairBytes pair ++ 0x26 ::/pairBytes pair ++ 0x3b ::/' Fvapi/Wire/Query.lean; }
plant_fuzz_response() {
    sed -i '/^def encodeResponse/,/^$/s/Fvapi.Json.print v/(Fvapi.Json.print v).push 0x7d/' Fvapi/Wire/Decide.lean
}
probe fuzz-json plant_fuzz_json "rc 134 at tests/fuzz/json-decode/" fuzz_target json-decode
probe fuzz-wire-request plant_fuzz_request "rc 134 at tests/fuzz/wire-request/" \
    fuzz_target wire-request
probe fuzz-wire-response plant_fuzz_response "rc 134 at tests/fuzz/wire-response/" \
    fuzz_target wire-response
plant_fuzz_object() { sed -i 's/^  bytes = Fvapi.Json.print v ∧ Denotes (envelopeSchema/  bytes = bytes ∧ Denotes (envelopeSchema/' Fvapi/Store/Codec.lean; }
probe fuzz-store-object plant_fuzz_object "store-object: a record taken in another print" \
    fuzz_target store-object
plant_fuzz_code() { sed -i 's/"data_bytes", nat own\.data)/"data_bytes", nat (own.data + 1))/' Fvapi/Code/Record.lean; }
probe fuzz-code-listing plant_fuzz_code "code-listing: a record read back as another one" \
    fuzz_target code-listing
# An empty line that two pieces bring is looked for behind the first one alone.
plant_fuzz_http() { sed -i 's/emptyLine held (scanned - 3)/emptyLine held scanned/' Fvapi/Http/Machine.lean; }
probe fuzz-http-machine plant_fuzz_http "http-machine: another story where the stream is cut" \
    fuzz_target http-machine
# What fills up a file's last block is not looked at.
plant_fuzz_bundle() {
    sed -i 's/else if bytes.extract stop next ≠ zeros (padding size) then .error .padding/else if false then .error .padding/' Fvapi/Bundle/Archive.lean
}
probe fuzz-bundle-read plant_fuzz_bundle "bundle-read: an archive that the writer does not make" \
    fuzz_target bundle-read
# \b is read as a tab.
plant_fuzz_kit() { sed -i 's/bif b.beq 98 then some (.text (8 :: s))/bif b.beq 98 then some (.text (9 :: s))/' FvapiKit.lean; }
probe fuzz-kit plant_fuzz_kit "kit: another value" \
    fuzz_target kit
probe fuzz-sha256 plant_native_overread "rc 134 at tests/fuzz/sha256/" fuzz_target sha256
plant_fuzz_asan() {
    sed -i '/^int fvapi_sha256_raw(/a\    (void)((const volatile uint8_t *)in)[n];' c/fvapi_sha256_core.c
}
probe fuzz-asan plant_fuzz_asan "AddressSanitizer" fuzz_target sha256
probe fuzz-fsync plant_fsync_lifecycle "rc 134 at tests/fuzz/fsync-actions/" \
    fuzz_target fsync-actions
probe fuzz-files plant_store_close "rc 134 at tests/fuzz/files-actions/" fuzz_target files-actions
plant_fuzz_send() { sed -i 's/ + offset, size - offset,/ + offset, size - offset + 64,/' c/fvapi_net.c; }
probe fuzz-net plant_fuzz_send "AddressSanitizer: heap-buffer-overflow" fuzz_target net-actions
# A connection cut short that reads as an orderly end.
plant_net_silent() {
    sed -i 's/^    ssize_t size = recv(.*$/&\n    if (size < 0 \&\& errno == ECONNRESET)\n        size = 0;/' c/fvapi_net.c
}
probe fuzz-net-silent plant_net_silent "net-actions: line" fuzz_target net-actions

# fuzz-replay: an input past the per-input CPU bound fails, named (the harness spins 1.5 s of CPU on
# it); so does one that blocks without spending CPU, past the wall bound (lowered to 2 s; it sleeps
# 5 s).
plant_fuzz_slow() {
    sed -i 's|^#include <string.h>$|#include <string.h>\n#include <time.h>|' tests/fuzz/lean.c
    sed -i 's|^    input = data;$|    if (size == 10 \&\& memcmp(data, "probe-slow", 10) == 0) {\n        struct timespec a, b;\n        clock_gettime(CLOCK_PROCESS_CPUTIME_ID, \&a);\n        do clock_gettime(CLOCK_PROCESS_CPUTIME_ID, \&b);\n        while ((b.tv_sec - a.tv_sec) * 1000 + (b.tv_nsec - a.tv_nsec) / 1000000 < 1500);\n    }\n    input = data;|' tests/fuzz/lean.c
    printf 'probe-slow' >tests/fuzz/json-decode/probe-slow
}
probe fuzz-replay-bound plant_fuzz_slow \
    "tests/fuzz/json-decode/probe-slow: past the replay bound of 1000 ms of CPU" fuzz_target json-decode
plant_fuzz_block() {
    sed -i 's|^    double wall = bound \* 10 < 60000 ? 60000 : bound \* 10;$|    double wall = 2000;|' tests/fuzz/replay.c
    sed -i 's|^#include <string.h>$|#include <string.h>\n#include <unistd.h>|' tests/fuzz/lean.c
    sed -i 's|^    input = data;$|    if (size == 11 \&\& memcmp(data, "probe-block", 11) == 0) sleep(5);\n    input = data;|' tests/fuzz/lean.c
    printf 'probe-block' >tests/fuzz/json-decode/probe-block
}
probe fuzz-replay-wall plant_fuzz_block \
    "tests/fuzz/json-decode/probe-block: past the replay's wall bound of 2000 ms" fuzz_target json-decode

# renovate: the vendored-C manager stops matching its lock.
plant_vendor_manager() { sed -i 's/\\"commit\\":/\\"revision\\":/' renovate.json; }
probe renovate-vendor plant_vendor_manager "vendor/hacl-star/lock.json: extracted" python3 -I tools/check-renovate.py
plant_capsule_manager() { sed -i 's#verify/capsule#verify/missing-capsule#' renovate.json; }
probe renovate-capsule plant_capsule_manager "verify/capsule.lock: extracted" python3 -I tools/check-renovate.py

# vendor: one changed byte, a missing file, an extra file in the vendored HACL* tree; a vendored
# upstream without a dependency-table row.
hacl=vendor/hacl-star/dist/gcc-compatible
plant_vendor_byte() { sed -i '1s/MIT License/MIT License /' "$hacl/Hacl_Hash_SHA2.c"; }
plant_vendor_missing() { rm "$hacl/Hacl_Krmllib.h"; }
plant_vendor_extra() { printf 'int planted;\n' >"$hacl/planted.c"; }
plant_vendor_row() { sed -i 's/hacl-star\/hacl-star/hacl-star\/planted/' vendor/hacl-star/lock.json; }
probe vendor-byte plant_vendor_byte "Hacl_Hash_SHA2.c sha256 differs" bash tools/check-vendor.sh
probe vendor-missing plant_vendor_missing "Hacl_Krmllib.h missing" bash tools/check-vendor.sh
probe vendor-extra plant_vendor_extra "planted.c not in" bash tools/check-vendor.sh
probe vendor-deps plant_vendor_row "hacl-star/planted has no row" bash tools/check-deps.sh

# recheck (D131): a vendored runtime source byte; a library module outside the source key's
# list; a lock relocked without the profile.
recheck_pin() { python3 -I tools/pin-recheck.py; }
plant_recheck_source() { printf '\n-- planted\n' >>vendor/fvaRecheck/FvaRecheck/Rules.lean; }
probe recheck-source plant_recheck_source "!= lock source_key" recheck_pin
# A name that a prefix-anchored exclusion (Proof\.lean…) would miss.
plant_recheck_module() { printf 'namespace FvaRecheck\nend FvaRecheck\n' >vendor/fvaRecheck/FvaRecheck/Proof.leanAux.lean; }
probe recheck-module plant_recheck_module "FvaRecheck/Proof.leanAux.lean is a library module outside" \
    recheck_pin
plant_recheck_files() {
    jq '.files["FvaRecheck/Proof.lean"] = ("0" * 64)' vendor/fvaRecheck/lock.json >vendor/fvaRecheck/lock.tmp &&
        mv vendor/fvaRecheck/lock.tmp vendor/fvaRecheck/lock.json
}
probe recheck-files plant_recheck_files "files_sha256" recheck_pin
plant_recheck_manager() { sed -i 's/fvaRecheck-v(?<currentValue>/fvaRecheck-x(?<currentValue>/' renovate.json; }
probe renovate-recheck plant_recheck_manager "vendor/fvaRecheck/lock.json: extracted" \
    python3 -I tools/check-renovate.py

# secrets: .betterleaks.toml exempts the fvaRecheck digest lines alone; the same digest under
# another field name in the same file still fires.
secrets_stage() { bash -c 'source tools/gate.sh; secrets'; }
plant_secrets_field() {
    sed -i -E 's/^( *)"source_key": ("[0-9a-f]{64}"),$/&\n\1"api_key": \2,/' vendor/fvaRecheck/lock.json
}
probe secrets-allowlist plant_secrets_field "generic-api-key" secrets_stage
# secrets: a key that a later commit took away fires while its commit is in HEAD's history (planted),
# not where it stands on a branch beside it.
secrets_history() {
    local rc base
    base="$(git rev-parse HEAD)" || return 2
    git checkout -q --detach &&
        printf '{"api_key": "%s"}\n' "$(printf 'a key of the past' | sha256sum | cut -c1-64)" >past.json &&
        git add past.json &&
        git -c user.name=probe -c user.email=probe@invalid commit -q -m 'a key' &&
        git rm -q past.json &&
        git -c user.name=probe -c user.email=probe@invalid commit -q -m 'taken away' &&
        git branch -f beside || return 2
    [[ -e .planted ]] || git checkout -q --detach "$base" || return 2
    secrets_stage
    rc=$?
    git checkout -q --detach "$base" && git branch -q -D beside || return 2
    return "$rc"
}
probe secrets-history plant_marker "generic-api-key" secrets_history

# renovate: a manager that stops matching; a half-applied version bump.
plant_manager() { sed -i 's/leanprover\/lean4:v(?<currentValue>/leanprover\/lean5:v(?<currentValue>/' renovate.json; }
probe renovate-extract plant_manager "lean-toolchain: extracted" python3 -I tools/check-renovate.py
plant_halfbump() { sed -i 's/^\(zizmor\) \([0-9.]*\) /\1 99.0.0 /' tools/tools.lock; }
probe renovate-repin plant_halfbump "re-pin with tools/pin-tool.sh zizmor 99.0.0" \
    python3 -I tools/check-renovate.py
plant_afl_manager() { sed -i 's/) source /) sauce /' renovate.json; }
probe renovate-afl plant_afl_manager "tools/afl.lock: extracted" python3 -I tools/check-renovate.py
plant_afl_halfbump() { sed -i -E 's/^(\S+) \S+ source /\1 9.99c source /' tools/afl.lock; }
probe renovate-afl-repin plant_afl_halfbump "re-pin with tools/fuzz.sh pin 9.99c" \
    python3 -I tools/check-renovate.py

# meta: version disagreement; an unquoted rule `paths:` entry.
meta_stage() { bash -c 'source tools/gate.sh; meta'; }
plant_version() {
    sed -i 's/^def version : String := ".*"$/def version : String := "9.9.9"/' Fvapi/Version.lean
}
probe meta-version plant_version 'version "9.9.9" !=' meta_stage
plant_toolchain() { printf 'leanprover/lean4:v9.9.9\n' >lean-toolchain.next && mv lean-toolchain.next lean-toolchain; }
probe meta-toolchain plant_toolchain '!= "leanprover/lean4:v9.9.9"' meta_stage
plant_profile() { sed -i 's/"id": "sha256:./"id": "sha256:x/' verify/profile.json; }
probe meta-profile plant_profile '!= "sha256:x' meta_stage
plant_rule() {
    mkdir -p .claude/rules
    printf -- '---\npaths:\n  - Fvapi/**\n---\n\n# planted\n' >.claude/rules/planted.md
}
probe meta-frontmatter plant_rule "paths entry is not a quoted glob" meta_stage

# spec: a spec missing its Phase section.
plant_spec() { sed -i '/^## Phase/,$d' .agent/spec.md; }
probe spec plant_spec "spec-lint:" bash -c 'source tools/gate.sh; spec'

# cli: a binary answering as the contract says passes; one printing a wrong version fails.
fake_binary() {
    local version
    version="$(sed -n 's/^def version : String := "\(.*\)"$/\1/p' Fvapi/Version.lean)"
    [[ -e .planted ]] && version=0.0.0-planted
    cat >fake-fvapi <<SH
#!/bin/sh
usage='usage: fvapi <command>'
rest="\$*"
rest="\${rest#--json }"
object() { printf '%s\n' "\$1"; exit "\$2"; }
case "\$*" in
    --version) echo "fvapi $version" 2>/dev/null || { echo 'fvapi: internal: full' >&2; exit 5; } ;;
    help|--help) printf '%s\n\ncommands:\n  --version   Print the version.\n  help        Print this help.\n' "\$usage" ;;
    '--json --version') object '{"version":"$version"}' 0 ;;
    '--json help'|'--json --help') object "{\"usage\":\"\$usage\"}" 0 ;;
    --json) object '{"detail":"no command","error":"usage"}' 2 ;;
    '--json '*) object "{\"detail\":\"no such command: \$(printf '%s' "\$rest" | tr '\n' ' ')\",\"error\":\"usage\"}" 2 ;;
    *) echo "\$usage" >&2; exit 2 ;;
esac
SH
    chmod +x fake-fvapi
    bash tests/cli/smoke.sh ./fake-fvapi
}
probe cli plant_marker "FAIL --version" fake_binary

# Compiler options: `autoImplicit` off rejects an implicit variable and `warningAsError` turns a
# lint into a failure; each plant compiles once its owning option is removed (the option, not
# something else, rejects it).
owned() { # OPTION-PATTERN PLANT-LINE
    local option="$1" line="$2"
    lake build +Fvapi.Version >/dev/null 2>&1 || return 0
    [[ -e .planted ]] || return 0
    printf '\n%s\n' "$line" >>Fvapi/Version.lean
    lake build +Fvapi.Version >build.log 2>&1 && return 0
    sed -i "s/, ⟨\`$option, [a-z]*⟩//; s/⟨\`$option, [a-z]*⟩, //" lakefile.lean
    lake build +Fvapi.Version >/dev/null 2>&1 || return 0
    printf 'rejected only while %s is set\n' "$option"
    return 1
}
implicit() { owned autoImplicit 'def probeImplicit (x : α) : α := x'; }
probe option-autoImplicit plant_marker "rejected only while autoImplicit is set" implicit
warning() { owned warningAsError 'def probeWarning (x : Nat) : Nat := 0'; }
probe option-warningAsError plant_marker "rejected only while warningAsError is set" warning

# ci-gate: a run whose shard job was skipped is not green (fixtures of `gh run view --json jobs`).
ci_verdict() {
    local doc missing
    doc='{"jobs":[{"name":"gate (lean)","conclusion":"success"},{"name":"gate (checks)","conclusion":"success"},{"name":"gate (audit)","conclusion":"success"}]}'
    [[ -e .planted ]] && doc='{"jobs":[{"name":"gate (lean)","conclusion":"success"},{"name":"gate (checks)","conclusion":"skipped"},{"name":"gate (audit)","conclusion":"success"}]}'
    missing="$(bash -c 'source tools/ci-gate.sh; ci_missing "$1" lean checks audit' _ "$doc")" || return 1
    [[ -z "$missing" ]] && return 0
    printf 'not green: %s\n' "$missing"
    return 1
}
probe ci-verdict plant_marker "not green: checks" ci_verdict

# ci-gate: an open code-scanning alert, or a codeql run that did not succeed, is not green.
ci_codeql() { # CONCLUSION ALERTS when planted
    local problem
    problem="$(bash -c 'source tools/ci-gate.sh; codeql_problem "$@"' _ \
        "$([[ -e .planted ]] && printf '%s' "$1" || printf success)" \
        "$([[ -e .planted ]] && printf '%s' "$2" || printf 0)")"
    [[ -z "$problem" ]] && return 0
    printf '%s\n' "$problem"
    return 1
}
probe ci-codeql-alert plant_marker "open code-scanning alerts: 1" ci_codeql success 1
probe ci-codeql-run plant_marker "codeql run failure" ci_codeql failure 0
probe ci-codeql-unread plant_marker "open code-scanning alerts: unreadable" ci_codeql success ""

# ci-gate: a red weekly fuzz campaign on main without a ruling row in tests/fuzz/RUNS.tsv refuses the
# CI gate, named — `fuzz_watch` over a stub `gh` serving DIR/doc for the run list's exact call alone
# (control: a green run, a ruled red one, a red run on another branch, one in progress; plants: one
# more red run on main | an empty reply | a page lost | a ledger row without its ruling | a ruling for
# another conclusion).
ci_fuzz() { # SCENARIO
    local bin rc extra="" count=length ruled=$'4\tfailure\tfinding: probe'
    bin="$(mktemp -d)"
    if [[ -e .planted ]]; then
        case "$1" in
        unruled) extra='{"id":999,"head_branch":"main","status":"completed","conclusion":"failure"}' ;;
        page) count='(length + 1)' ;;
        ledger) ruled=$'4\tfailure\t' ;;
        conclusion) ruled=$'4\tcancelled\tcancelled: probe' ;;
        esac
    fi
    printf '%s\n' "$ruled" >>tests/fuzz/RUNS.tsv
    printf '%s\n' '{"id":1,"head_branch":"main","status":"completed","conclusion":"success"}' \
        '{"id":2,"head_branch":"ci/fuzz-x","status":"completed","conclusion":"failure"}' \
        '{"id":3,"head_branch":"main","status":"in_progress","conclusion":null}' \
        '{"id":4,"head_branch":"main","status":"completed","conclusion":"failure"}' "$extra" |
        jq -s "{total_count: $count, workflow_runs: map(. + {event: \"schedule\", created_at: \"2026-12-24T04:17:00Z\", head_sha: \"0123456789abcdef\"})}" >"$bin/doc"
    [[ -e .planted && "$1" == empty ]] && : >"$bin/doc"
    cat >"$bin/gh" <<'STUB'
#!/usr/bin/env bash
[[ "$*" == "api --paginate repos/{owner}/{repo}/actions/workflows/fuzz.yml/runs?branch=main&per_page=100" ]] || exit 1
cat "$GH_STUB/doc"
STUB
    chmod +x "$bin/gh"
    GH_STUB="$bin" PATH="$bin:$PATH" CI_GATE_RETRY_SLEEP=0 \
        bash -c 'source tools/ci-gate.sh; fuzz_watch'
    rc=$?
    rm -rf "$bin"
    git checkout -q -- tests/fuzz/RUNS.tsv
    return "$rc"
}
probe ci-fuzz-watch plant_marker "999 failure schedule" ci_fuzz unruled
probe ci-fuzz-empty plant_marker "no fuzz.yml run list" ci_fuzz empty
probe ci-fuzz-page plant_marker "the run list holds 4 of 5 runs" ci_fuzz page
probe ci-fuzz-ledger plant_marker "a row outside its format: 4" ci_fuzz ledger
probe ci-fuzz-conclusion plant_marker "4 failure schedule" ci_fuzz conclusion
fi

if [[ "$mode" != --base ]]; then
# inventory: a dropped row; a wrong proof type; a non-production call path; a missing matrix row;
# a closed-claim module importing another domain's claims. call-paths: a claimed function that no
# shipped program runs.
inventory_stage() { bash -c 'source tools/gate.sh; inventory'; }
call_paths_stage() { bash -c 'source tools/gate.sh; call_paths'; }
claims_edit() { jq "$1" verify/claims.json >verify/claims.tmp && mv verify/claims.tmp verify/claims.json; }
plant_row() { claims_edit 'del(.claims[1])'; }
probe inventory-row plant_row "with 0 inventory rows" inventory_stage
plant_proof() { claims_edit '.claims[0].proof = "FvapiProof.Policy.accepting_exact"'; }
probe inventory-proof plant_proof "does not have type exactly" inventory_stage
plant_path() { claims_edit '.claims[0].shipped_call_paths = ["FvapiSpec.Policy.Pass"]'; }
probe inventory-path plant_path "not a definition in a production module" inventory_stage
plant_unused_path() { claims_edit '(.claims[] | select(.id == "store-traversal") | .shipped_call_paths) = ["Fvapi.Store.visit"]'; }
probe call-paths plant_unused_path "store-traversal: no shipped program runs Fvapi.Store.visit" call_paths_stage
# shellcheck disable=SC2016  # backticks are literal Markdown here
plant_matrix_row() { sed -i 's/`policy-exact`/`policy-gone`/' docs/obligations.md; }
probe inventory-matrix plant_matrix_row "no row in" inventory_stage
plant_locality() {
    printf 'import FvapiSelf.Policy\n\nnamespace FvapiSelf.Probe\n\ndef ProbeClaim : Prop := True\n\nend FvapiSelf.Probe\n' >FvapiSelf/Probe.lean
    printf 'import FvapiSelf.Probe\n' >>FvapiProofs.lean
}
probe inventory-locality plant_locality "claims stay domain-local" inventory_stage

# axioms: a production @[csimp] theorem proved from a planted axiom (hit = the csimp enumeration found
# it; the all-theorem audit alone would print outside too); a proof resting on one; a proof module the
# aggregator does not import; a theorem the store's contracts name that is gone.
axioms_stage() { bash -c 'source tools/gate.sh; axioms'; }
plant_axiom_csimp() {
    printf 'namespace Fvapi.ProbeCsimp\n\ndef slow : Nat := 0\ndef fast : Nat := 0\naxiom same : slow = fast\n@[csimp] theorem slow_eq : @slow = @fast := same\n\nend Fvapi.ProbeCsimp\n' >Fvapi/ProbeCsimp.lean
    printf 'import Fvapi.ProbeCsimp\n' >>Fvapi.lean
}
probe axioms-csimp plant_axiom_csimp "hit Fvapi.ProbeCsimp.slow_eq axioms=[Fvapi.ProbeCsimp.same]" axioms_stage
plant_axiom_proof() { printf '\naxiom planted : 1 = 2\ntheorem plantedUse : 1 = 2 := planted\n' >>FvapiProof/Policy.lean; }
probe axioms-proof plant_axiom_proof "outside plantedUse: #[planted]" axioms_stage
plant_axiom_unreached() { printf 'theorem FvapiProof.loose : True := trivial\n' >FvapiProof/ProbeLoose.lean; }
probe axioms-unreached plant_axiom_unreached "unreached FvapiProof.ProbeLoose" axioms_stage
plant_axiom_missing() { printf 'theorem FvapiProof.Store.gone\n' >>tests/store/tierb/m1.txt; }
probe axioms-missing plant_axiom_missing "missing FvapiProof.Store.gone" axioms_stage

# P4's elaboration-sensitive boundaries; diagnostics must identify the planted check itself.
plant_inventory_empty() { claims_edit '.claims = []'; }
probe inventory-empty plant_inventory_empty "inventory is empty" inventory_stage
plant_inventory_duplicate() { claims_edit '.claims += [.claims[0]]'; }
probe inventory-duplicate plant_inventory_duplicate "duplicate or empty id" inventory_stage
plant_inventory_alias() {
    printf '\nnamespace FvapiSelf.Policy\nabbrev PropAlias := Prop\ndef Aliased : PropAlias := True\nend FvapiSelf.Policy\n' >>FvapiSelf/Policy.lean
}
probe inventory-aliased-prop plant_inventory_alias "FvapiSelf.Policy.Aliased is a closed claim with 0" inventory_stage
plant_inventory_open() {
    printf '\nnamespace FvapiSelf.Policy\ndef OpenClaim (n : Nat) : Prop := n = n\nend FvapiSelf.Policy\n' >>FvapiSelf/Policy.lean
}
probe inventory-closed plant_inventory_open "claim is not closed" inventory_stage
plant_inventory_universe() {
    printf '\nnamespace FvapiSelf.Policy\nuniverse u\ndef UniverseClaim : Prop := ∀ (α : Type u) (x : α), x = x\nend FvapiSelf.Policy\n' >>FvapiSelf/Policy.lean
}
probe inventory-universe plant_inventory_universe "claim is not universe-free" inventory_stage
plant_inventory_subject() { claims_edit '.claims[0].audit_subjects = ["Fvapi.Missing"]'; }
probe inventory-subject plant_inventory_subject "audit subject Fvapi.Missing is not a production module" inventory_stage
plant_inventory_kind() { claims_edit '.claims[0].proof = "Fvapi.Verify.verdict"'; }
probe inventory-theorem plant_inventory_kind "proof Fvapi.Verify.verdict is not a theorem" inventory_stage
# A domain that no other domain's proofs import, else nothing is missing without its line.
plant_inventory_aggregate() { sed -i '/^import FvapiProof.Digest$/d' FvapiProofs.lean; }
probe inventory-aggregate plant_inventory_aggregate "aggregate proof root omits FvapiProof.Digest" inventory_stage
plant_inventory_production() { sed -i '1i import FvapiSpec.Policy' Fvapi/Cli.lean; }
probe inventory-production plant_inventory_production "production import closure contains audit module" inventory_stage
plant_inventory_transitive() {
    printf 'import FvapiSelf.Policy\n' >FvapiSpec/ProbeBridge.lean
    printf 'import FvapiSpec.ProbeBridge\nnamespace FvapiSelf.Probe\ndef ProbeClaim : Prop := True\nend FvapiSelf.Probe\n' >FvapiSelf/Probe.lean
    printf 'import FvapiSelf.Probe\n' >>FvapiProofs.lean
}
probe inventory-transitive plant_inventory_transitive "claims stay domain-local" inventory_stage
plant_inventory_domain() { claims_edit '.claims[0].spec_module = "FvapiSpec.Profile"'; }
probe inventory-domain plant_inventory_domain "domain module identities disagree" inventory_stage
plant_inventory_proof_module() { claims_edit '.claims[0].proof_module = "FvapiProof.Profile"'; }
probe inventory-proof-module plant_inventory_proof_module "proof is not declared in FvapiProof.Profile" inventory_stage
probe inventory-proof-domain plant_inventory_proof_module "domain module identities disagree" inventory_stage
plant_inventory_helper() { claims_edit '.claims[0].spec_module = "FvapiSpec.Missing"'; }
probe inventory-helper plant_inventory_helper "helper spec module FvapiSpec.Missing does not resolve" inventory_stage
plant_inventory_roots() { claims_edit '.production_roots = []'; }
probe inventory-roots plant_inventory_roots "production and audit roots must be nonempty" inventory_stage
plant_inventory_helper_location() {
    printf '\nnamespace FvapiSelf.Policy\ndef misplacedHelper : Nat := 1\nend FvapiSelf.Policy\n' >>FvapiSelf/Policy.lean
}
probe inventory-helper-location plant_inventory_helper_location "helpers belong in FvapiSpec modules" inventory_stage
plant_inventory_claim_kind() {
    printf '\nnamespace FvapiSelf.Policy\ntheorem misplacedProof : True := by trivial\nend FvapiSelf.Policy\n' >>FvapiSelf/Policy.lean
}
probe inventory-claim-kind plant_inventory_claim_kind "closed-claim modules contain claim definitions alone" inventory_stage
plant_inventory_matrix_extra() {
    printf '| Unlisted promise | unlisted-claim | | | | |\n' >>docs/obligations.md
}
probe inventory-matrix-extra plant_inventory_matrix_extra "matrix row names no inventoried claim" inventory_stage
plant_inventory_matrix_header() {
    claims_edit '.claims[0].id = "Claim id"'
    # shellcheck disable=SC2016  # literal Markdown cells
    sed -i 's/`policy-exact`/`accepting-exact`/g' docs/obligations.md
}
probe inventory-matrix-header plant_inventory_matrix_header "Claim id: no row in" inventory_stage
plant_inventory_production_roots() { claims_edit '.production_roots = ["Fvapi"]'; }
probe inventory-production-roots plant_inventory_production_roots "production_roots must be exactly" inventory_stage
plant_inventory_audit_roots() { claims_edit '.audit_roots += ["FvapiProof.Policy"]'; }
probe inventory-audit-roots plant_inventory_audit_roots "audit_roots must be exactly" inventory_stage
plant_inventory_hidden_domain() {
    claims_edit '.claims |= map(select(.domain != "Digest"))'
    sed -i '/^import FvapiProof.Digest$/d' FvapiProofs.lean
}
probe inventory-hidden-domain plant_inventory_hidden_domain "aggregate proof root does not reach closed-claim module FvapiSelf.Digest" inventory_stage
plant_inventory_budget() { claims_edit '.claims[0].reviewed_surface_budget = 0'; }
probe inventory-budget plant_inventory_budget "reviewed_surface_budget must be a positive integer" inventory_stage
plant_inventory_budget_type() { claims_edit '.claims[0].reviewed_surface_budget = "40"'; }
probe inventory-budget-type plant_inventory_budget_type "reviewed_surface_budget:" inventory_stage
plant_inventory_snapshot() { claims_edit '.claims[0].expected_snapshot = "sha256:" + ("A" * 64)'; }
probe inventory-snapshot plant_inventory_snapshot "expected_snapshot must be sha256: + 64 lowercase hex" inventory_stage
plant_inventory_private() {
    printf '\nnamespace FvapiSelf.Policy\nprivate def Hidden : Prop := True\nend FvapiSelf.Policy\n' >>FvapiSelf/Policy.lean
}
probe inventory-private plant_inventory_private "FvapiSelf.Policy.Hidden is a closed claim with 0" inventory_stage

# fast gate: a failing background stage fails the fast gate, named.
plant_fast() { sed -i '1i import Lean' Fvapi/Cli.lean; }
probe fast-gate plant_fast "FAILED: imports" bash tools/fast-gate.sh

    # The capsule is shared + locked; each plant gets private hardlinks and replaces whole files.
    FVAPI_TEST_CAPSULE="$(bash tools/build-capsule.sh)" || exit 1
    export FVAPI_TEST_CAPSULE
    probe capsule-missing-tool plant_marker "tool fva: missing executable" bash tools/capsule-probe.sh missing
    probe capsule-partial plant_marker "partial capsule: capsule.json missing" bash tools/capsule-probe.sh partial
    probe capsule-tool-bytes plant_marker "capsule binaries: bytes differ" bash tools/capsule-probe.sh tool
    probe capsule-source-bytes plant_marker "source FVATest/Mutate/Main.lean differs" bash tools/capsule-probe.sh source
    probe capsule-canary-bytes plant_marker "canary prelude-15704/replaced-prelude" bash tools/capsule-probe.sh canary
    probe self-audit-sorry plant_marker "non_pass tags=axiom" bash tools/self-audit-probe.sh sorry
    probe self-audit-axiom plant_marker "non_pass tags=axiom" bash tools/self-audit-probe.sh axiom
    probe self-audit-partial plant_marker "override" bash tools/self-audit-probe.sh partial
    probe self-audit-malformed plant_marker "malformed success output" bash tools/self-audit-probe.sh malformed
    probe self-audit-claim-set plant_marker "claim set != inventory" bash tools/self-audit-probe.sh claims
    probe self-audit-proof-set plant_marker "proof identities != inventory" bash tools/self-audit-probe.sh proof
    probe self-audit-subjects plant_marker "subject identities != inventory" bash tools/self-audit-probe.sh subjects
    probe self-audit-build plant_marker "build_failed" bash tools/self-audit-probe.sh build
    probe self-audit-memory plant_marker "aggregate_memory_exceeded" python3 -I tools/audit-supervisor-probe.py memory
    probe self-audit-timeout plant_marker "whole_invocation_timeout" python3 -I tools/audit-supervisor-probe.py timeout
fi

wait
cat "$results"/*
missed="$(cat "$results"/* | grep -c '^PROBE .*: FAILED')"
# A probe job that died before printing its line counts as failed.
reported="$(cat "$results"/* | grep -c '^PROBE ')"
if [[ $reported -ne $n ]]; then
    printf 'gate-probe: %d of %d probes printed no result\n' $((n - reported)) "$n"
    missed=$((missed + n - reported))
fi
printf 'gate-probe: %d probe(s) failed of %d%s\n' "$missed" "$n" \
    "${FVAPI_PROBE_FILTER:+ (filter $FVAPI_PROBE_FILTER)}"
exit "$missed"
