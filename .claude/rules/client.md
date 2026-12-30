---
paths:
  - "Fvapi/Client/**"
  - "FvapiLean/Challenge.lean"
  - "FvapiSpec/Client.lean"
  - "FvapiSelf/Client.lean"
  - "FvapiProof/Client/**"
  - "TestsU9/**"
  - "tests/client/**"
  - "tests/planted.sh"
  - "verify/compat/**"
---

# The client (contract `docs/contracts/U9-client.md`; claims = domain `Client`)

- Proved = the `Flow` (`Run`, `Verify`, `Objects`, `Curl`, `Settings`, `Command`, `Report`): what is asked of the world, in which order, what follows from the answers. Tested alone = the hands (`Hands.lean`: files, curl, helper, checkers) + the helper (`FvapiLean/Challenge.lean`). A decision belongs in the flow: in the hands no claim sees it.
- `hash` is an argument of the flow + of the profile's reader: `fva trust` refuses a statement that reaches the opaque SHA-256; the programs pass `Fvapi.Verify.sha256Hex`.
- Shard `client` (Lean, curl, openssl, bubblewrap; its AppArmor profile lets the kernels have their namespace):
  - `tests-u9` (≈ 100 s) = the blind suite `python3 -I -B TestsU9/suite.py FVAPI HELPER [--case RE] [--seed N] [--count N] [--controls] [--real]`: 28 named cases beside a service, a curl + checkers of its own, 24 generated runs against a second client (`TestsU9/client.py`), 23 wrong references; `--real` = 7 cases over Lean's own exporter + comparator. `FVAPI` looks for its helper beside itself.
  - `client` (≈ 110 s) = `canary.sh` prints what `Fvapi/Client/canary.ndjson` holds · `real.py FVAPI [LABEL …]`: six statements about a small package, all six kernels (`elsewhere` = from the shell of a project on another release: none of that release's programs is started) · `served.py FVAPI CADDY`: one call through the pinned proxy with a root of its own (3 requests, 16 s), miss, fetch, wrong key, unknown authority, `FVAPI_CA` beside a machine's store that trusts the server (bubblewrap puts it at `/etc/ssl/certs`), the cache's directory, plain output, then `verify` with the service gone.
  - `compat` (≈ 110 s) = `compat.py FVAPI [CASE …]`: the corpus `verify/compat/` (U2 P2) through the shipped program; a stand-in hands over the pinned challenge. `verify/compat/make.py HELPER` made it (the same bytes each time under 4.35.0). It stays as it is when the toolchain or the profile changes: what came of a case then says what changed. A new case → `make.py` on the toolchain that `cases.json` names; its expected ends come from the contract, never from a run.
- Probes: `tests-u9-red` (a lookup whose answer was lost goes out again → `FAIL b5.retries-lookup-strict`), `tests-u9-unlisted`, `tests-u9-helper` (a module file passes as a statement's file → `FAIL real.d2…`: the suite's `real.*` cases ask `fvapi-digest --challenge` without words first + go a way without the helper where it does not answer with a record of `usage`, exit 2, so a helper that forgets that record would leave them green over nothing), `client-real` (the statement's digest is not looked at → `FAIL other`), `client-served` (curl keeps the machine's directory of certificates beside the caller's → `FAIL his authority alone`), `client-canary`, `compat-decline` (a decline read off any line → `FAIL forged-decline`), `compat-pin`.
- `bash tests/client/plants.sh [PLANT …]` (engine `tests/planted.sh`, shared with `tests/serve/plants.sh`) = contract H5's defects + others in the client itself, each against the checks named beside it: after a change to what it anchors in.
- What a kernel says of a false proof is not always `reject`: nanoda ends by a panic (`crash`) over `False` by `True.intro`; it panics too over an export that has a name twice.
- An export declares what the bundle lists: one axiom more, used or not, + nanoda refuses it.