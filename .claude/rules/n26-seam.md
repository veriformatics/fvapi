---
paths:
  - "tests/store/model/N26SeamProbe.lean"
  - "tests/store/model/n26-seam.py"
  - "tests/store/model/n26-seam-golden.py"
  - "FvapiProof/Store/N26Twin.lean"
---

# SW-N26 ack seam (contract v2.4 K7) instrument + cost twin

- Roles: `N26SeamProbe.lean` (exe `fvapi-store-n26-seam-probe`) = the seam fixture (pure state, 1,024 acks, lazy transfer
  hex32(1); arm low B 32,768 cells p0 p300 p533 p300r p1024, arm high 16 MiB cells p0 p1024) + PARENT `n26_seam_serve`
  (runSession's per-request body, a probe-side copy, through unsafeIO) + START `n26_seam_open` + a compare-in-place sink +
  the controls (sinkonly, args, lifecycle); `n26-seam-golden.py` = the independent byte oracle (sorted keys);
  `n26-seam.py` = smoke, symbols, census, load, controls, shakedown, selftest (its docstring = modes + semantics);
  `FvapiProof/Store/N26Twin.lean` = the cost twin's schedule-independent terms (P0 / P4 / P5 / P7, owners, the wide S;
  native + logical valuations).
- Runs = vflab (sudo bpftrace); the probe is frozen per build (`~/gate/fvapi-n26seam-<sha8>/` + SHA256SUMS); every control
  or graded run names the probe + runner sha256.
- Controls + firing (probe 0a25378c; jobs seam-j2 + seam-j3): sink-only = a differential, warm full − empty = (0, 0, 16 ×
  write calls) (Lean 4.35 IO returns a 16 B result constructor per call); q: warm qb − qa = (0, 4,096, 4,096) in windows A +
  B; args: rows = ARGS_WANT, the plant (len read from arg0) is rejected. Never plant arg2: lean_apply_2's arity-2 path keeps
  a2 in rdx, so arg2 aliases len and that plant stays silent. census: every nonzero allocator entry is probed (exe mi_free,
  mi_free_size, mi_malloc; libc calloc, free, malloc, realloc). load: ≤ 3 SUB windows per program (4 → E2BIG at load); the
  graded program = 2.
- Seal law: the shakedown's raw rows (`~/gate/fvapi-n26seam-shakedown-sealed-0a25378c.tgz`, sha256 d53015cc…, desk copy
  `.scratch/u4/w3/n26/seam-shakedown-sealed/`) stay unread until the registration manifest freezes the caps; no cutoff,
  prediction, allowance or threshold derives from them.
- Change law: a probe edit → rebuild, refreeze, smoke + symbols + controls; a runner grader edit → selftest; a twin edit →
  C2 + its statement review; a prediction or harness edit after a graded result = a new registered round (design D7).
- Stale from cp4c (lane 5a1d131b): the probe's 3 calls run `dispatchStreamed` at b = pageItems, which now serves the
  batched plan (`ObservePage.sourceBatchPlan`); the runner's `symbols` expectation + docstring (DevRuntime calls
  `sourceRowsPlan`, the legacy wide path) + the twin's P5 (`pageFrame`) no longer describe it ⇒ no controls, symbols
  or graded use until the seam design v3.3 step rebuilds, refreezes + reruns smoke + symbols + controls; the frozen probe
  0a25378c + its records stay the checkpoint-3 evidence. Its smoke on the cp4c tree: 12 runs, 0 bad.
