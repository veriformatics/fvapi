---
paths:
  - "Fvapi/Code/**"
  - "FvapiSpec/Code.lean"
  - "FvapiSpec/Near.lean"
  - "FvapiSelf/Code.lean"
  - "FvapiProof/Code/**"
  - "FvapiProof/Code.lean"
  - "FvapiFuzz/Code.lean"
  - "docs/code-cf1.md"
  - "docs/code-cf1/**"
  - "tests/code/**"
---

# A function's code as a fingerprint, the nearest entry (`docs/contracts/U5-lookup.md` part G)

- `cf1` = `docs/code-cf1.md` + `FvapiSpec/Code.lean`. Entries keep fingerprints for good + every caller computes his own ⇒ once an entry carries one, another byte rule = another tag beside it, never an edit.
- The instruction table stands three times: `FvapiSpec/Code.lean` (reviewed), `Fvapi/Code/Instr.lean` (its twin, equal by `decide`: `FvapiProof/Code/Instr.lean`), `tests/code/cf1.py` (from the document alone). A new row enters each from the document; copying one into another = one witness less.
- The reader refuses what it has no form for (`unsupported`: an unlisted code wherever codes stand, the version + a section's number included): a byte that announces another proposal's operand (flags of a memory argument outside 0–15 | 64–79, group `FB`, a type of two bytes) read as the known form would shift every byte behind it, + the file of a newer tool is not broken (`malformed` = lengths, counts, order, no magic number). It validates nothing else: duplicate exports, wrong types, spare bits of a kept number pass.
- Proof shape: the reviewed grammar = a relational monad (`Form`), the reader = the same `do` over places of a file (`Read`, `Step`) ⇒ a reader's exactness = composition of `Exact` | `Full` (whole parts) | `Steps` (code with things in it) along the `do`; a change of a form edits both texts in the same shape. `Same`: a lockstep walk one way, the listing read back the other way (its pieces `00 b` | `01 N`, ends `02` make that unique).
- Stage `code` = `tests/code/check.py FVAPI NEAR` (seconds), then the blind suite `TestsU5/code_suite.py FVAPI NEAR --controls` (14 s: 182 named + 336 generated cases from the contract alone, a reference of its own, 15 wrong references first; `.claude/rules/suites.md` binds its expectations). `check.py`: `docs/code-cf1/vectors.json` (written anew by `check.py --vectors`, held equal to what cf1.py says) · every opcode of one byte + 0–300 behind each group's byte, each with 24 + 25 bytes `10` behind it (one byte more or less taken = no code; an even tail alone hides a miscount of one) · 250 seeded small modules, each with a renumbered copy (same fingerprints, things mapped) + 4 spoiled ones (refused or not, listings where taken) · 250 cases of the nearest entry against G4 + G5 computed in Python · the command's rows + exits, as JSON + as text · a listing of the most bytes, one piece more, 256 | 257 things, a chain of 254 calls. More seeds: `--seed N --count M`.
- Probes: `code-table` (an instruction that takes a byte less → `every opcode`), `code-apart` (the order of matches turned → `near`), `code-vector`, `code-blind` (control characters of a name printed raw), `code-unlisted`; fuzz target `code-listing` with probe `fuzz-code-listing` (a record read back as another one). Its property looks at the first 8 functions: each may take a listing of 2 MiB, an input has 1 s of CPU.
- Evidence outside the gate: `python3 -I tests/code/suite.py FVAPI NEAR WASM_TOOLS DIR` over the official suite (github.com/WebAssembly/testsuite at 8e2554a5, wasm-tools 1.264.0): both implementations alike on 7,000 files, no module called `malformed`, what the suite calls malformed + the reader takes = the page's "Not asked" list; a change of the reader runs it again (1 min). A GPL binary: two builds of edgeR (4.99.10, 5.1.3): `cf1.py FILE` = the listings of `fvapi fingerprint` for all 143 exported functions of each; `fvapi-code-near` names all eight numbers that the prototype's port of `calc_cpm_raw` changed.
