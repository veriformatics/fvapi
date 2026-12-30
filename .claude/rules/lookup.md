---
paths:
  - "Fvapi/Lookup.lean"
  - "Fvapi/Store/Discovery.lean"
  - "FvapiSpec/Lookup.lean"
  - "FvapiSelf/Lookup.lean"
  - "FvapiProof/Lookup/**"
  - "FvapiProof/Lookup.lean"
  - "tests/lookup/**"
  - "TestsU5/**"
---

# Lookup (contract `docs/contracts/U5-lookup.md` part L)

- Stage `tests-u5` (shard `blind-native`) = `fvapi-lookup-probe [CASE …]` (`tests/lookup/Cases.lean`: the lookup over a running engine; replies word for word, or against the reviewed text under an order worked out there) + the blind suite of discovery + order, `python3 -I -B TestsU5/suite.py .lake/build/bin/fvapi [--controls]`, through `fvapi dev lookup run` (60 named + 64 generated cases, seed 5013; a generated failure prints its shrunk input; controls = 14 wrong references, each caught by both corpora). Probes `tests-u5-stale`, `tests-u5-red`, `tests-u5-unlisted`.
- Domain `Lookup` covers `plan`, `Plan.reply`, `matchesReply`, `catalogReply`, `described`, `SealedRoot.revision?`. Tested alone = the IO around them: `lookup`, `further`, `catalog`, `entry`, `Engine.opening` → their plants sit in `tests/store/native/engine-plants.sh` (`lookup-*`, `further-limit`, `catalog-*`, `entry-newest`, `opening-*`; case name `lookup/CASE`): an edit of these functions reruns them + extends the list. `lookup`'s last branch (a ticket without an answer) has no case: the engine answers every ticket or ends its process.
- A new reply member: `FvapiSpec/Lookup.lean` text first, then `FvapiProof/Lookup/{Reply,Bounded}.lean` (its size counts against 262,144 B) + the literal texts of case `answers`.
- Cost by shape = `fvapi-lookup-bench [one | hundred | thousand | ids | revisions | chain | dense]` (figures: contract L11).
