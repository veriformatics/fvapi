---
paths:
  - "FvapiLean/**"
  - "FvapiSpec/Digest.lean"
  - "FvapiSelf/Digest.lean"
  - "FvapiProof/Digest.lean"
  - "tests/digest/**"
  - "docs/digest-sd1/**"
---

# Statement digest (`docs/contracts/U5-lookup.md` part D, byte function `docs/digest-sd1.md` = frozen)

- `FvapiLean.Digest.Direct` = noncomputable on purpose: it visits a shared term's tree (2^n for n levels), and `Out v` / `Step H us v` carry its value `v` as a type index. A function with an implicit `{v : Except …}` that is not inlined takes `v` as a run-time argument ⇒ it would evaluate the tree; noncomputable turns that into a compile error. Read an answer by a `match` in place or a macro (`tests/digest/Vectors.lean` `value%`), never through a helper function over `{v}`.
- `Direct` + `Encode` take the hash as a parameter `H`; the helper passes `Fvapi.Hash.sha256`. Every claim quantifies over `H`: `fva trust` rejects a statement that reaches an `extern` or `opaque` constant (tag `override`) or names no audit subject (tag `vacuous`). A new implicit `{H}` lemma often needs `(H := H)` at its use.
- The CLI ↔ helper pipe = `Fvapi/DigestAnswer.lean` alone (failure table, record, `read`): the helper prints an `Answer`, the CLI accepts it only byte for byte. A new failure cause = that enum + `FvapiSpec/DigestAnswer.lean` `table` + D7 + `CODES` in `tests/digest/operation.py`.
- Unifying `Direct.expr H us d (.app f a)` with a bind over metavariables times out ⇒ the limit proofs go through `within_one` / `within_two` / `within_three` with explicit hash functions.
- The memo table's pointer test = core `withPtrEq` (logically the structural test `eqExpr`); `ShareCommon.shareCommon'` (logically the identity) first makes equal subterms one object: a pointer-identical candidate needs one pointer test, but `scan` may pass several candidates of one bucket and `same` recurses where pointers differ (labels are ignored).
- `fvapi-digest` (≈ 230 MB) links Lean's elaborator with `supportInterpreter`; nothing under `Fvapi/` or `Main.lean` imports `Lean` or `FvapiLean` (stage `imports`); `lake build` builds it beside `fvapi` (both default targets). The Lean release = the compiler's own directory baked in by `build_sysroot%` (no elan call: elan would download a missing toolchain).
- Firing record (this file's unit): `digest-encoding` (LEB128 without its continuation bit → `digest vectors: uleb-128`), `digest-stdout` (`read` without its byte comparison → the case of a child that writes an empty line), `imports-helper` (`import FvapiSpec.Hash` in the helper). A change here reruns stage `digest`, `inventory`, those probes and, for the claims' closure, the self-audit of domains `Digest` + `DigestAnswer` + a real replay.
