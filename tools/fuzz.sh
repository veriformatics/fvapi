#!/usr/bin/env bash
# Coverage-guided fuzzing (docs/contracts/U3-codecs.md "Fuzz"; .claude/rules/fuzz.md): AFL++ from
# tools/afl.lock, built project-local by the host gcc into .tools/afl/<version>/; targets = the
# FvapiFuzz Lean entries + the C harnesses in tests/fuzz/, each corpus (seeds + every crash + hang
# input, pinned) = tests/fuzz/<target>/.
#   fuzz.sh targets                  the target names, one per line
#   fuzz.sh engine                   verify the pinned tarball + build afl-fuzz, afl-cmin, the
#                                    compiler runtime + aflpp_driver (cached per version)
#   fuzz.sh build TARGET MODE        MODE cov = engine build (SanCov + UBSan trap) | replay = no
#                                    engine (C targets under gcc ASan + UBSan); prints the binary
#   fuzz.sh replay [TARGET…]         every corpus file through each replay build (stage
#                                    `fuzz-replay`); an abort or an input past the per-input CPU
#                                    bound (tests/fuzz/replay.c) names its input; each target's line
#                                    names its slowest input
#   fuzz.sh campaign TARGET SECONDS  build, then an afl-fuzz time box → .gate/fuzz/out/TARGET
#   fuzz.sh run TARGET SECONDS       the time box alone, on the built binary (parallel runs in one
#                                    workspace: build each first, then run)
#   fuzz.sh cmin TARGET              minimize corpus + campaign queue → .gate/fuzz/cmin/TARGET
#   fuzz.sh pin VERSION              print tools/afl.lock's line for VERSION
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root"

TARGETS=(json-decode wire-request wire-response store-object code-listing http-machine bundle-read kit sha256 fsync-actions files-actions net-actions)

die() {
    printf 'fuzz: %s\n' "$*" >&2
    exit 1
}

read -r _ version _ digest url < <(grep -v '^#' tools/afl.lock) || die "tools/afl.lock: no pin line"
afl="$root/.tools/afl/$version"
out="$root/.gate/fuzz"
tc=""

sha() { sha256sum <"$1" | cut -c1-64; }

toolchain() { [[ -n $tc ]] || tc="$(lean --print-prefix)"; }

# Lean targets: module, @[export] entry.
lean_target() {
    case "$1" in
    json-decode) echo "FvapiFuzz.Json fvapi_fuzz_json" ;;
    wire-request) echo "FvapiFuzz.Wire fvapi_fuzz_wire_request" ;;
    wire-response) echo "FvapiFuzz.Wire fvapi_fuzz_wire_response" ;;
    store-object) echo "FvapiFuzz.Store fvapi_fuzz_store_object" ;;
    code-listing) echo "FvapiFuzz.Code fvapi_fuzz_code_listing" ;;
    http-machine) echo "FvapiFuzz.Http fvapi_fuzz_http_machine" ;;
    bundle-read) echo "FvapiFuzz.Bundle fvapi_fuzz_bundle_read" ;;
    kit) echo "FvapiFuzz.Kit fvapi_fuzz_kit" ;;
    *) return 1 ;;
    esac
}

engine() {
    [[ -x $afl/afl-fuzz && -x $afl/afl-cmin && -f $afl/afl-rt.o && -f $afl/afl-driver.o ]] &&
        return 0
    local tarball="$root/.tools/cache/afl-$version.tar.gz" src
    mkdir -p "$root/.tools/cache" "$afl"
    if [[ ! -f $tarball || "$(sha "$tarball")" != "$digest" ]]; then
        curl -fsSL --max-time 300 -o "$tarball.part" "$url" || die "fetch $url failed"
        [[ "$(sha "$tarball.part")" == "$digest" ]] ||
            die "$url: sha256 $(sha "$tarball.part") differs from tools/afl.lock"
        mv "$tarball.part" "$tarball"
    fi
    # Scratch stays under .gate (ignored): a failed step leaves nothing outside the workspace.
    src="$out/afl-src.$$"
    rm -rf -- "$src"
    mkdir -p "$src"
    tar -xzf "$tarball" -C "$src" --strip-components=1
    # The engine never runs AFL++'s own instrumenting compilers: its install paths stay unset.
    local defs=(-DAFL_PATH='"/nonexistent"' -DBIN_PATH='"/nonexistent"' -DDOC_PATH='"/nonexistent"')
    local common=(src/afl-common.c src/afl-sharedmem.c src/afl-forkserver.c src/afl-performance.c)
    (
        cd "$src"
        gcc -std=gnu11 -O3 -funroll-loops -Iinclude "${defs[@]}" src/afl-main.c src/afl-fuzz*.c \
            "${common[@]}" -o "$afl/afl-fuzz" -lm -ldl -lrt -lpthread
        gcc -std=gnu11 -O3 -funroll-loops -Iinclude "${defs[@]}" src/afl-cmin.c "${common[@]}" \
            -o "$afl/afl-cmin" -lm -ldl -lrt -lpthread
        gcc -O3 -fPIC -Iinclude -c instrumentation/afl-compiler-rt.o.c -o "$afl/afl-rt.o"
        gcc -O3 -fPIC -Iinclude -c utils/aflpp_driver/aflpp_driver.c -o "$afl/afl-driver.o"
    ) >&2 || die "engine build failed"
    rm -rf -- "$src"
    printf 'fuzz: AFL++ %s built\n' "$version" >&2
}

# obj CC SRC FLAGS… → a cached object keyed by compiler path, flags + source bytes (Lean IR C
# includes lean.h alone, whose toolchain the compiler path names).
obj() {
    local cc="$1" src="$2" key o
    shift 2
    key="$({ printf '%s\0' "$cc" "$@"; cat -- "$src"; } | sha256sum | cut -c1-32)"
    o="$out/obj/$key.o"
    if [[ ! -f $o ]]; then
        mkdir -p "$out/obj"
        "$cc" "$@" -c "$src" -o "$o.$$" >&2 || die "$src: compile failed"
        mv "$o.$$" "$o"
    fi
    printf '%s\n' "$o"
}

# closure MODULE → the IR C of MODULE + of every fvapi module it imports: Lake's setup data lists
# the transitive closure; toolchain modules (Init, Std, Lean) link prebuilt.
closure() {
    python3 -I - "$root" "$1" <<'PY'
import json, pathlib, sys
root, mod = pathlib.Path(sys.argv[1]), sys.argv[2]
ir = root / ".lake/build/ir"
rel = mod.replace(".", "/")
paths = [ir / (rel + ".c")]
arts = json.loads((ir / (rel + ".setup.json")).read_text(encoding="utf-8"))["importArts"]
for name, groups in sorted(arts.items()):
    if name.split(".")[0] in ("Init", "Std", "Lean"):
        continue
    olean = next(p for g in groups for p in g if p.endswith(".olean"))
    paths.append(pathlib.Path(olean.replace("/lib/lean/", "/ir/").removesuffix(".olean") + ".c"))
for p in paths:
    if not p.is_file():
        sys.exit(f"fuzz: {p}: no IR C")
    print(p)
PY
}

build_lean() {
    local t="$1" mode="$2" mod entry src bin
    read -r mod entry < <(lean_target "$t")
    toolchain
    lake build "+$mod" libfvapinative >&2 || die "lake build $mod failed"
    local cov=("-fsanitize-coverage=trace-pc-guard,trace-cmp" -fsanitize=undefined
        -fsanitize-trap=undefined)
    local irf=(-O2) hf=(-O2 -isystem /usr/include/x86_64-linux-gnu -isystem /usr/include)
    case "$mode" in
    cov) irf+=("${cov[@]}") hf+=("${cov[@]}") ;;
    replay) ;;
    *) die "build: mode cov | replay" ;;
    esac
    local objs=() link=() srcs
    srcs="$(closure "$mod")" || die "$t: no IR closure of $mod"
    while read -r src; do
        objs+=("$(obj "$tc/bin/leanc" "$src" "${irf[@]}")")
    done <<<"$srcs"
    objs+=("$(obj "$tc/bin/leanc" tests/fuzz/lean.c "${hf[@]}" -DFUZZ_ENTRY="$entry" \
        -DFUZZ_INIT="initialize_fvapi_${mod//./_}")")
    if [[ $mode == replay ]]; then
        link=("$(obj gcc tests/fuzz/replay.c -O2)")
    else
        engine
        link=("$afl/afl-driver.o" "$afl/afl-rt.o")
    fi
    bin="$out/bin/$t-$mode"
    mkdir -p "$out/bin"
    # libfvapinative (Lake's own compile, no coverage): the shims of a closure that hashes or does IO.
    gcc -o "$bin" "${objs[@]}" "${link[@]}" .lake/build/lib/libfvapinative.a "-L$tc/lib/lean" \
        -Wl,--start-group -lInit -lStd -lLean -lleancpp -lleanrt -Wl,--end-group "-L$tc/lib" \
        -l:libc++.a -l:libc++abi.a -l:libgmp.a -l:libuv.a -lpthread -ldl -lrt -lm >&2 ||
        die "$t: link failed"
    printf '%s\n' "$bin"
}

# build_c TARGET MODE FLAGS… -- SRC… → a C target over the Lean runtime alone (its IO errors are
# Init's exports: both archives in one group). replay = host gcc, ASan + UBSan, byte arrays in ASan's
# heap (tests/fuzz/heap.h). cov = each SRC by
# the toolchain clang (`leanc`: it carries clang's builtin headers) with SanCov + UBSan trap
# (rebuilt every time: small, so a header change always counts), linked by the host gcc against the
# engine.
build_c() {
    local t="$1" mode="$2" flags=() bin="$out/bin/$1-$2" tmp s
    shift 2
    while [[ $1 != -- ]]; do
        flags+=("$1")
        shift
    done
    shift
    toolchain
    local rt=("-L$tc/lib/lean" "-Wl,--start-group" -lInit -lleanrt "-Wl,--end-group" "-L$tc/lib"
        -l:libc++.a -l:libc++abi.a -l:libgmp.a -l:libuv.a -lpthread -ldl -lrt -lm)
    mkdir -p "$out/bin"
    case "$mode" in
    replay)
        gcc -std=gnu11 -O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined \
            -fno-sanitize-recover=all "${flags[@]}" -include tests/fuzz/heap.h "$@" \
            tests/fuzz/heap.c "$(obj gcc tests/fuzz/replay.c -O2)" -o "$bin" \
            "${rt[@]}" >&2 || die "$t: build failed"
        ;;
    cov)
        engine
        tmp="$out/cov-obj/$t.$$"
        rm -rf -- "$tmp"
        mkdir -p "$tmp"
        for s in "$@"; do
            "$tc/bin/leanc" -std=gnu11 -O2 -isystem /usr/include/x86_64-linux-gnu \
                -isystem /usr/include "${flags[@]}" \
                "-fsanitize-coverage=trace-pc-guard,trace-cmp" -fsanitize=undefined \
                -fsanitize-trap=undefined -c "$s" -o "$tmp/$(basename "$s" .c).o" >&2 ||
                die "$s: compile failed"
        done
        gcc -o "$bin" "$tmp"/*.o "$afl/afl-driver.o" "$afl/afl-rt.o" "${rt[@]}" >&2 ||
            die "$t: link failed"
        rm -rf -- "$tmp"
        ;;
    *) die "build: mode cov | replay" ;;
    esac
    printf '%s\n' "$bin"
}

# sha256: S5's lowered ceilings (tests/native/run.sh) reach the chunk loop with small inputs.
build() {
    local hacl=vendor/hacl-star/dist
    toolchain
    if lean_target "$1" >/dev/null; then
        build_lean "$1" "$2"
    elif [[ $1 == sha256 ]]; then
        build_c "$1" "$2" -I c -I "$tc/include" -I "$hacl/gcc-compatible" \
            -I "$hacl/karamel/include" -I "$hacl/karamel/krmllib/dist/minimal" \
            -DFVAPI_SHA256_ONESHOT_MAX=100 -DFVAPI_SHA256_CHUNK=128 -- tests/fuzz/sha256.c \
            c/fvapi_sha256.c c/fvapi_sha256_core.c "$hacl/gcc-compatible/Hacl_Hash_SHA2.c"
    elif [[ $1 == fsync-actions ]]; then
        build_c "$1" "$2" -I "$tc/include" -- tests/fuzz/fsync_actions.c c/fvapi_fsync.c
    elif [[ $1 == files-actions ]]; then
        build_c "$1" "$2" -I "$tc/include" -- tests/fuzz/files_actions.c c/fvapi_store.c
    elif [[ $1 == net-actions ]]; then
        build_c "$1" "$2" -I "$tc/include" -- tests/fuzz/net_actions.c c/fvapi_net.c
    else
        die "unknown target $1 (${TARGETS[*]})"
    fi
}

corpus() { git ls-files -co --exclude-standard -- "tests/fuzz/$1/" | sort; }

# A campaign's seeds = the corpus minus its hang- pins (hostile shapes the replay's CPU bound holds:
# costly by design, so AFL's dry run, calibration + trim would spend the time box on them).
seed_files() { corpus "$1" | grep -v '/hang-[^/]*$' || true; }

# A private directory for the target's files (TMPDIR), on tmpfs where the host has one: fsync there
# costs no disk write. The caller removes it.
work_dir() {
    if [[ -w /dev/shm ]]; then
        mktemp -d /dev/shm/fvapi-fuzz.XXXXXX
    else
        mkdir -p "$out" && mktemp -d "$out/tmp.XXXXXX"
    fi
}

replay() {
    local targets=("$@") t bin rc=0 n log summary work
    [[ ${#targets[@]} -gt 0 ]] || targets=("${TARGETS[@]}")
    mkdir -p "$out"
    log="$out/replay.log"
    work="$(work_dir)"
    for t in "${targets[@]}"; do
        mapfile -t inputs < <(corpus "$t")
        if [[ ${#inputs[@]} -eq 0 ]]; then
            printf 'fuzz-replay: %s: no corpus in tests/fuzz/%s/\n' "$t" "$t"
            rc=1
            continue
        fi
        bin="$(build "$t" replay)" || {
            rc=1
            continue
        }
        # RLIMIT_CORE = 1: a crash (a Lean target's panic aborts) then dumps no core + never
        # reaches a `core_pattern` pipe (vflab: apport, as root): the kernel skips the pipe at that
        # limit alone (0 still pipes). disable_coredump=0: ASan would lower the limit to 0.
        # stdout's last line = the input of the most CPU time (replay.c's bound: its margin).
        if summary="$(TMPDIR="$work" \
            ASAN_OPTIONS=detect_leaks=1:abort_on_error=1:disable_coredump=0 \
            UBSAN_OPTIONS=halt_on_error=1:print_stacktrace=1 \
            prlimit --core=1:1 -- "$bin" "${inputs[@]}" 2>"$log")"; then
            printf 'fuzz-replay: %s: %s\n' "$t" "$(tail -n 1 <<<"$summary")"
        else
            n=$?
            # The input it died on (the driver names each before running it) + the first lines
            # of the failure (a panic's message precedes the runtime's backtrace).
            printf 'fuzz-replay: %s: rc %d at %s\n' "$t" "$n" \
                "$(grep '^replay ' "$log" | tail -n 1 | cut -d' ' -f2)"
            grep -v '^replay ' "$log" | head -n 5
            rc=1
        fi
    done
    rm -rf -- "$log" "$work"
    return "$rc"
}

campaign() {
    build "$1" cov >/dev/null
    engine_run "$1" "$2"
}

engine_run() {
    local t="$1" secs="$2" bin="$out/bin/$1-cov" dir="$out/out/$1" in="$out/seeds/$1" f work rc=0
    [[ -x $bin ]] || die "$bin: not built (fuzz.sh build $t cov)"
    engine
    rm -rf -- "$dir" "$in"
    mkdir -p "$dir" "$in"
    # Prefixed: afl-fuzz reads <in>/queue as a resumed run's directory when a seed has that name.
    while IFS= read -r f; do cp -- "$f" "$in/seed-${f##*/}"; done < <(seed_files "$t")
    work="$(work_dir)"
    TMPDIR="$work" AFL_SKIP_CPUFREQ=1 AFL_I_DONT_CARE_ABOUT_MISSING_CRASHES=1 AFL_NO_UI=1 \
        AFL_NO_AFFINITY=1 LEAN_ABORT_ON_PANIC=1 \
        "$afl/afl-fuzz" -V "$secs" -i "$in" -o "$dir" -- "$bin" >"$dir/log" 2>&1 || rc=$?
    rm -rf -- "$work"
    [[ $rc -eq 0 ]] || {
        tail -n 20 "$dir/log" >&2
        die "$t: afl-fuzz failed (rc $rc)"
    }
    printf 'campaign %s %ss:' "$t" "$secs"
    local keys='execs_done|execs_per_sec|corpus_count|edges_found|total_edges|saved_crashes'
    awk -F' *: *' -v keys="^($keys|saved_hangs)$" '$1 ~ keys { printf " %s=%s", $1, $2 }
        END { print "" }' "$dir/default/fuzzer_stats"
    # A crash or a hang = red: each input is a finding (pinned in tests/fuzz/<target>/ + fixed).
    local found
    found="$(find "$dir/default/crashes" "$dir/default/hangs" -type f -name 'id*' 2>/dev/null |
        sort)"
    [[ -z $found ]] || {
        printf '%s\n' "$found"
        return 1
    }
}

cmin() {
    local t="$1" bin in="$out/cmin-in/$1" dir="$out/cmin/$1" seeds work rc=0
    bin="$(build "$t" cov)"
    rm -rf -- "$in" "$dir"
    mkdir -p "$in" "$out/cmin" # afl-cmin creates its -o directory, never a parent
    mapfile -t seeds < <(seed_files "$t")
    cp -- "${seeds[@]}" "$in/"
    find "$out/out/$t/default/queue" -maxdepth 1 -type f -name 'id*' -exec cp -- {} "$in/" \; \
        2>/dev/null || true
    work="$(work_dir)"
    # Input by file (`@@`): over stdin, 5.03c's afl-cmin feeds aflpp_driver's shared-memory loop no
    # test case ⇒ every input reads as a crash.
    TMPDIR="$work" AFL_SKIP_CPUFREQ=1 AFL_NO_AFFINITY=1 LEAN_ABORT_ON_PANIC=1 \
        "$afl/afl-cmin" -i "$in" -o "$dir" -- "$bin" @@ >&2 || rc=$?
    rm -rf -- "$work"
    [[ $rc -eq 0 ]] || die "$t: afl-cmin failed (rc $rc)"
    printf 'cmin %s: %d → %d inputs in %s\n' "$t" "$(find "$in" -type f | wc -l)" \
        "$(find "$dir" -type f | wc -l)" "$dir"
}

pin() {
    local v="$1" tmp line
    mkdir -p "$out"
    tmp="$out/pin-$v.tar.gz"
    line="https://github.com/AFLplusplus/AFLplusplus/archive/refs/tags/v$v.tar.gz"
    curl -fsSL --max-time 300 -o "$tmp" "$line" || die "fetch $line failed"
    printf 'afl++ %s source %s %s\n' "$v" "$(sha "$tmp")" "$line"
    rm -f -- "$tmp"
}

usage() {
    die "usage: fuzz.sh targets | engine | build TARGET MODE | replay [TARGET…] |" \
        "campaign TARGET SECONDS | run TARGET SECONDS | cmin TARGET | pin VERSION"
}

case "${1:-}${#}" in
targets1) printf '%s\n' "${TARGETS[@]}" ;;
engine1) engine ;;
build3) build "$2" "$3" ;;
replay*) shift; replay "$@" ;;
campaign3) campaign "$2" "$3" ;;
run3) engine_run "$2" "$3" ;;
cmin2) cmin "$2" ;;
pin2) pin "$2" ;;
*) usage ;;
esac
