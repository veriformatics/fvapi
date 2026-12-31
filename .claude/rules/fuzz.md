---
paths:
  - "tests/fuzz/**"
  - "tools/fuzz.sh"
  - "tools/afl.lock"
  - "FvapiFuzz/**"
  - ".github/workflows/fuzz.yml"
  - "c/**"
  - "Fvapi/Json/**"
  - "Fvapi/Wire/**"
  - "Fvapi/Store/Codec.lean"
  - "Fvapi/Bundle/**"
  - "FvapiKit.lean"
  - "Fvapi/Check/Text.lean"
---

# Fuzz targets (`tests.md`: byte-level readers + native C; contract U3 "Fuzz")

- Stage `fuzz-replay` = `tools/fuzz.sh replay`: every committed file of `tests/fuzz/<target>/` (seeds, `q-*` = minimized campaign inputs, every crash + `hang-*` input) through the target's engine-free build. Lean targets (`FvapiFuzz/*`: one `@[export]` property each, `panic!` on violation) = the IR C of their import closure + `tests/fuzz/lean.c` (a panic aborts; inputs run through `lean_run_main` = the 1 GiB stack Lean gives `main` + its task workers); C targets under gcc ASan + UBSan over the Lean runtime alone, their byte arrays in the sanitizer's heap (`tests/fuzz/heap.h`, included before each source: the runtime's own allocator hides an overrun). `tests/fuzz/replay.c` bounds each input: 1,000 ms of CPU (= AFL++'s hang timeout) + 60 s of wall time. A saved input by hand: `BIN="$(bash tools/fuzz.sh build TARGET replay)"` first, then `$BIN FILE` (a campaign builds the engine's binary alone; the replay binary that lies there can be a plant's).
- Probes: `fuzz-json`, `fuzz-wire-request`, `fuzz-wire-response`, `fuzz-store-object`, `fuzz-sha256`, `fuzz-fsync`, `fuzz-files`, `fuzz-http-machine`, `fuzz-bundle-read`, `fuzz-kit`, `fuzz-net` (a product defect per target, named at its input), `fuzz-net-silent` (a reset told as an orderly end), `fuzz-asan` (an over-read that leaves the digest right), `fuzz-replay-bound`, `fuzz-replay-wall`, `fanout-fuzz`, `deps-afl`, `deps-afl-pin`, `renovate-afl`, `renovate-afl-repin`, `ci-fuzz-*`.
- Every replay runs under `RLIMIT_CORE` = 1 (+ ASan `disable_coredump=0`): a crash dumps no core and never reaches vflab's `core_pattern` pipe (the kernel skips the pipe at that limit alone).
- Campaigns = campaign tier, never the gate: `tools/vflab-run bash tools/fuzz.sh campaign TARGET SECONDS`; weekly on GitHub (`fuzz.yml`, 1,800 s per target; a `ci/fuzz**` push = 300 s). A crash or a hang = red → its input pinned in the corpus + the fix in the same unit. After a closing campaign: `tools/fuzz.sh cmin TARGET` → new inputs committed as `q-<sha256 prefix>`.
- A completed `fuzz.yml` run on `main` that did not succeed needs a row in `tests/fuzz/RUNS.tsv` (run id, conclusion, ruling): `tools/ci-gate.sh` refuses every push without it.
- A new target: its entry in `tools/fuzz.sh` (`TARGETS` + `lean_target` | `build`), `fuzz.yml`'s matrix (stage `fanout` holds both equal), a seed corpus, a probe planting a product defect. Every Lean target links `libfvapinative` (Lake's compile, no coverage).
