---
paths:
  - "tests/store/model/N26SeamProbe.lean"
  - "tests/store/model/n26-seam.py"
  - "tests/store/model/n26-seam-golden.py"
  - "tests/store/model/n26-seam-manifest.json"
  - "tests/store/model/n26-seam-plants.json"
  - "tests/store/model/N26Cells.lean"
  - "tests/store/model/N26TwinProbe.lean"
  - "tests/store/model/n26-ir/**"
  - "FvapiProof/Store/N26Twin.lean"
  - "FvapiProof/Store/N26TwinB.lean"
---

# SW-N26 ack seam (contract v2.4 K7) instrument + cost twin

- Roles: `N26SeamProbe.lean` (exe `fvapi-store-n26-seam-probe`) = the seam fixture (`N26Cells`: pure state, 1,024 acks,
  lazy transfer hex32(1); arm low B 32,768 cells p0 p300 p533 p300r p1024, arm high 16 MiB cells p0 p1024; the legal
  prefix served through `DevRuntime.serve`) + PARENT `n26_seam_serve` (the shipped `DevRuntime.serve` at a forced batch
  size b, through unsafeIO) + START `n26_seam_open` + a compare-in-place sink + the controls (sinkonly, args =
  `ObserveEmit.readRows` called directly, lifecycle); `n26-seam-golden.py` = the independent byte oracle (sorted
  keys); `n26-seam.py` = smoke, symbols, load, controls, census, shakedown, manifest, plant-build, plants, plant-grade,
  graded, grade, selftest (its docstring = modes + semantics); `n26-seam-plants.json` = the plant table (9 build
  plants, each one mechanism = exact replacements at anchor count 1 + its cells' fire | clean comparator classes;
  P-tariff, P-ballast, P-args); `n26-seam-manifest.json` = the registration (lane 9865c477, sha256 0b52f177…; final
  once its appraisal is ruled); `N26Twin` + `N26TwinB` = the cost twin (native + logical valuations), `N26TwinProbe` (exe
  `fvapi-store-n26-twin-probe`) = its evaluator (Ncap + U per cell x b + the reads line); `n26-ir/` = the IR coverage
  map (`regen.sh` → `map.py` over all.json built from `.lake/build/ir` + `units.py`; `evidence/` = the cited core IR +
  disassembly).
- Windows (seam design v3.3 R2): A = CHECK call:ObservePage.write, B = CHECK ret:ObserveEmit.readRows, C = CHECK
  call:ObserveEmit.readRows; SUB = ObserveRows.sectionRows; the args uprobe at readRows' entry, attributed by sequence.
  3 SUB windows = the load budget's maximum (4 copies of A → E2BIG at load); fallback = A + B, the carried term bounded.
- Runs = vflab (sudo bpftrace); the probe is frozen per build (`~/gate/fvapi-n26seam-<sha8>/` + SHA256SUMS: probe,
  runner, observer, golden, fresh-probe); every control or graded run names the probe + runner sha256; `graded`
  refuses any hash other than the manifest's.
- Controls + firing (probe c49420a5): sink-only = a differential, warm full − empty = (0, 0, 16 x write calls) (Lean
  4.35 IO returns a 16 B result constructor per call); q at low p0 b 16: warm qb − qa = (0, 4,096, 4,096) in A, B + C;
  args: rows = ARGS_WANT through readRows, the plant (len read from arg0) rejected. Never plant arg2 on a closure call
  (lean_apply_2 keeps a2 in rdx: it aliases len). census: every nonzero allocator entry is probed (exe mi_free,
  mi_free_size, mi_malloc; libc calloc, free, malloc, realloc). symbols: nm + each path call inside its caller's C
  body (brace depth: the emitter writes nested blocks at column 0) + readRows calls (never jumps to) sectionRows.
- Plants + selftest: `plant-build FROZEN` applies each build plant to the tree, rebuilds + freezes its probe under
  `FROZEN/plants/NAME/`, restores the files after each and must rebuild the restored probe = the frozen probe byte for
  byte (job s33g: 9/9 built, restore identical); comparator classes = each failure's first token; a plant run passes
  iff every fire item matches a failure class and no clean item does. `selftest`: each evidence plant must fail
  through its own class (rc 1 alone proves nothing: an edit to one rep also trips `repeat`); firing: red on runner
  1f0af4a4… (the close-live case graded through `repeat`), green on 3acbf73a… (31 plants + 12 verdict cases).
- Seal law: raw seam rows — both shakedown tarballs (`~/gate/fvapi-n26seam-shakedown-sealed-0a25378c.tgz` d53015cc…,
  `~/gate/fvapi-n26seam-shakedown-sealed-c49420a5.tgz` d612b2f5…) and every loaded row of a registered cell — stay
  unread until scientist-31's appraisal is ruled and the manifest is final; no cutoff, prediction, allowance or
  threshold derives from them; controls print differences alone.
- Change law: a probe edit → rebuild, refreeze, load + smoke + symbols + controls; a runner grader edit → selftest; a
  plants-table edit → plant-build (every plant built, restore = the frozen probe) + a new manifest; a
  twin edit → C2 + its statement review; an evaluator edit → its other lines byte-identical; a product C change on the
  seam path → `n26-ir/regen.sh` rc 0 + a new manifest; a prediction or harness edit after a graded result = a new
  registered round (design D7).
