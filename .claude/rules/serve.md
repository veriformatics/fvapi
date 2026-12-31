---
paths:
  - "Fvapi/Http/**"
  - "Fvapi/Serve/**"
  - "Fvapi/Store/Pulse.lean"
  - "Fvapi/Sys/Net.lean"
  - "c/fvapi_net.c"
  - "FvapiSpec/{Http,Serve}.lean"
  - "FvapiSelf/{Http,Serve}.lean"
  - "FvapiProof/{Http,Serve}/**"
  - "FvapiFuzz/Http.lean"
  - "tests/fuzz/net_actions.c"
  - "tests/serve/**"
  - "TestsU7/**"
---

# The service (contract `docs/contracts/U7-server.md`)

- Proved (domains Http + Serve): the reader, the machine, `judge`, `run`, `stepOf`, `send`, `Service.answer` over `plain` = from the bytes of a connection to the calls (`Carries`). Tested alone = the IO around them: `converse` (does what is wanted, in its order; deadlines), `House` (hands `plain`'s answers on unchanged, fills `World`, places, events), `KeyFile`, `Life`, `Admin`, `Net`, the shim. A decision about a request belongs in `Core` or `Machine`, never in `Link` or `House`: there no claim sees it.
- Stage `serve` (shard `blind-native`): `fvapi-serve-loops` (the adapter over a scripted system: waits, partial sends, deadlines, settling; places, events, key file) · `tests/serve/net.sh` (the shim under ASan + UBSan, then TSan) · `tests/serve/live.py FVAPI [CASE …]` (the program from outside; `owner` + `hung`, minutes over a system call that hangs, run in stage `tests-u7` beside its deadlines) · `tests/serve/proxy.py FVAPI CADDY [--seed N] [--count N]` (Go's reader beside ours on generated + spoiled streams; then the service behind the pinned Caddy: same replies, one origin request for each that the proxy handed on). · `tests/serve/strain.py FVAPI fvapi-store-load dry` (every window of the load, contract `docs/contracts/U7-load.md`: replies, exposures, effects on record; its own plants) · `tests/serve/transfers.py FVAPI CADDY` (`.claude/rules/bundle.md`). Stage `tests-u7` = the blind suite with its wrong references, then `^time` with `--slow` (5 min). Stage `acceptance`: `.claude/rules/acceptance.md`. Fuzz targets `http-machine`, `net-actions`: `.claude/rules/fuzz.md`.
- Probes: `serve-loops` (a place never given back → `FAIL given back`), `serve-net` (a send past the end of its bytes → `AddressSanitizer`), `serve-cached` (the key file read once → `FAIL the old key`), `serve-proxy` (`transfer-encoding` not looked at → `FAIL two readings`), `serve-effects` (a hit told before its commit → `nothing on record`), `tests-u7-red` (the store's id told for the caller's → `FAIL access.fields`), `tests-u7-unlisted` (→ `cases.tsv`), `meta-toolchain`, `meta-profile` (`Fvapi/Version.lean` = what health tells).
- `bash tests/serve/plants.sh [PLANT …]` = contract F's defects planted in the service itself, each against the checks named beside it (19 plants, ≈ 15 min whole, all seen: 14 at 3c874bbe, `echo` + the four of the bundle routes at c50d3bd9, `any-length` with U10's lens): after a change to what it anchors in. `--keep DIR leaking early` builds the two programs that `strain.py` takes by `FVAPI_LEAKING`, `FVAPI_EARLY`.
- The load itself (vflab, sudo, ZFS): `strain.py FVAPI fvapi-store-load run RECORD [WINDOW …]`, `strain.py - - judge RECORD`.
- `proxy.py` knows two differences: a target with a bad percent escape (ours takes it, Go says 400), names with `.` or `_` (Caddy drops them). Any other = a finding, both ways of reading the bytes decided against RFC 9112 first.
- Caddy 2.11.9 as the proxy: `request_buffers` holds a body until it is whole (a client that goes in its body leaves at most one request without a status); a chunked HTTP/1.1 body goes on as chunks though it was buffered (Go keeps `TransferEncoding`) → 400; it says `100` for itself + hands the origin's on: a client reads several; its access log (`resp_headers` with `no-store` = the origin's reply) is the only sure count of what it handed on: a reply can get lost behind a reset.
- A program with dedicated threads ends by `Net.exit`: a return from `main` waits for them. Every end of `serve` goes through `Life.leave`.
- Threads + the event loop's thread exist before `main` ⇒ the stop is a handler + an eventfd that nobody reads, no signal mask.
- MIMALLOC settings of D5 (`PURGE_DELAY=0`, `PAGE_RECLAIM_ON_FREE=-1`, `ALLOW_THP=0`) belong to every measurement of memory: without the last one 48 connections cost +160 MiB of huge pages.
- A new route: row in `Fvapi/Serve/Types.lean` `routes` + `needOf`, constructor of `Operation`, `stepOf`, `Means` in the reviewed text, `House.perform`; the proofs name each route once (`listed`, `means_step`, `means_there`).
