# U7 load: the running service under its places, for a day, through stop + kill

Fed: `U7-server.md` C7 (its figures are arms until these runs), D5, F; the memory limit of U15's unit; the latency that the docs may tell. Not here: what a commit costs + how a store grows (`U4C-load.md`), power loss (`U4B-native.md`), TLS (U15). Judged before the runs by scientist-41; § 5 = what differs from him. Tool: `tests/serve/strain.py`.

## 0 What a result does, fixed before the runs

- A reply that is wrong or doubled, one that is missing where the peer kept the rules, an effect told + not on record, or on record twice → no release.
- A window without its exposure (each names it in § 2), with a late client (§ 1) or, where quiet is asked, with company on the machine → no grade. Its record stays, it runs once more, both stay.
- A missed bar = a finding: from the record, what was short first (CPU, disk, a place, memory); then a repair or the user. No figure is halved by rule; a changed one runs again every window that depends on it.
- All bars held = C7's setting is enough for these tapes on this machine: neither the best one nor a promise. The docs tell the observed figures with machine, store + date.
- Bars are observed quantiles (nearest rank) of what was asked, by kind + pass, with their counts; no confidence is claimed: three passes are three clusters, not thousands of trials.

## 1 Setting

- vflab. W1, W2, W4, W7 quiet (`Quiet` of `U4C-load.md`: load below 2 at the start, no other unit in the slices); W3, W5, W6 beside other work.
- One frozen program (sha256 in the record) in D5's environment, in a scope of its own (`memory.peak`, `memory.stat`); from `/proc`: RssAnon, its high-water mark, descriptors, threads, CPU.
- Store: U4C's builder: 2,000 entries, 10,240 operations, then `crowd`: one entry of 130 revisions (a list of matches with a second page) + one with every field as wide as the wire lets it be (1.8 MB of reply; the 4.2 MB of `U7-server.md` C7 are a bound of the tables that no entry reaches). Each arm has a fresh copy + a fresh process. W1, W2, W4 on the ZFS mirror, W3, W5, W6 on tmpfs.
- Client: one Python process on the same machine, raw sockets on loopback (the proxy's place). Open loop: due times fixed before the run, exponential gaps from a seed; a thread that does nothing else hands each request over when it is due; a free connection takes it, in the order of due times. On record for each: due, handed over, taken by a connection, sent, first byte, last byte, status, size. Latency = due → last byte. None is left out: what never came is a row too. Replies are kept + checked behind the window.
- Late client: handed over − due above 5 ms at p99 or 100 ms at most → no grade.
- Checked: status + code; a hit names the entry that the catalog has for its key; a miss the same row for the same key; an entry, a page: ids, counts.

## 2 Windows + bars

Mix: 50 % lookups with a hit (a fifth of them the crowd's, the rest drawn evenly), 25 % lookups with a miss (half new keys, half old ones), 10 % entry, 5 % first catalog page of 100, 5 % second page of the crowd's matches (by the newest cursor that a reply brought; its age told), 5 % me. 95 % of it take a reader's place, 75 % a commit.

- **W1 steady**: 20 requests a second for 300 s, three pairs, W1h first in the second: W1h = the same tape beside 38 held connections: 20 heads at a byte a second (cut at 10 s, begun anew), 12 idle (anew before 150 s), 3 long bodies at 1 KiB a second (cut at 60 s, anew: 3 of the 4 places for long bodies, 3 of the 16 for readers), 3 that ask for the widest entry (1.8 MB) six times in one go + read nothing (anew before the 60 s without progress: 3 readers' places). Exposure: 34 of the 38 held at every look, a second apart, ≥ 5 readers' places taken by them (a long body that got its 100; a reply with ≥ 1 MiB in the way out).
  - B1 reads (entry, catalog, matches, me): p99 ≤ 50 ms in W1, in each pass + pooled. B2 lookups: p99 ≤ 1,000 ms likewise; contract F's 50 ms is told beside it: a lookup waits for the disks (34–36 barriers a commit, 45–100 ms on this mirror). No `busy` in W1. In W1h the same bars, `busy` ≤ 1 % of what asks for a place.
  - Told: the median over the pairs of W1h's median less W1's, by kind.
- **W2 full**: 64 connections that ask for the mix as fast as they are answered, 60 s; then W1's tape for 300 s.
  - B3 ≥ 15 lookups a second (W1's rate) answered 200 | 404; no 500; none unanswered 10 s behind the end; the longest told (over 2 s = a finding). B1 + B2 over the 300 s; the first of its minutes told apart.
  - Before it: 64 connections that ask for `me` without a pause have every thread; a 65th comes. Exposure: it is still unanswered 5 s later. Then one of the 64 ends: B4 the new one is answered within 1 s. Nothing in the origin bounds its wait before that: the proxy must (W3). (Under the mix it waits for milliseconds: a `busy` with a body unread ends its connection, B7 of `U7-server.md`.)
- **W3 through the proxy**: 256 clients at once behind Caddy with U15's draft, 30 s of the mix, with + without a bound of 64 connections to the origin. B5 with the bound the longest wait of a read ≤ 2 s. Rule: it goes into U15's configuration unless the arm without it is better in both the longest wait + the count.
- **W4 places**: rest = behind 64 connections that each asked for every route once. (a) 16 readers held: each asks for the widest entry six times in one go + reads nothing; exposure: a further lookup is told `busy`. (b) 12 of those + 4 long bodies whose last byte comes at once, once for each shape of JSON (flat numbers, empty lists, short strings, an object of short names, depth, escapes, a legal key behind 1 MiB of blanks), 48 others with health. (c) (b)'s costliest shape beside 4,000 live cursors.
  - B6 high-water of the process over rest ≤ 2 GiB in each; over 768 MiB (half above the sum of the parts: 4 × 100 MiB, 16 × 7 MiB) = a finding.
  - B7 60 s behind the last: descriptors + threads as at rest; 301 s + a page (which lets the expired cursors go) behind it RssAnon ≤ rest + 64 MiB.
- **W5 a day**: three services side by side for 24 h, on stores that nobody writes to: *loaded* (20 a second: me, catalog, entry, health, refusals, connections that break off), *alone* (its pulse is all it has), *leaking* (*loaded* with 8 bytes kept of each request, a planted program). Every 5 minutes the client lets go of all its connections, waits 3 s + looks: RssAnon, descriptors, threads.
  - B8 *loaded*: median RssAnon of the last eighth of the looks (3 h) less that of the second ≤ 4 MiB; descriptors + threads equal. *leaking* is over that bar by the same rule (10 MiB lie in it), else no grade. *alone*: told.
  - So a pass says: no growth above 2.9 B a request or 580 B a pulse on these paths in a day; smaller ones are open.
- **W6 effects**: 16 connections look up as fast as they can (hits, new misses, old misses; each body has blanks behind it that no other has: the store keeps bodies as they came); after 0.1–1.5 s the process gets SIGKILL (100 times) or SIGTERM (20 times); then the store is read from its files, by a reader of its own. Each cycle goes on with the last one's store.
  - B9 each lookup told 200 | 404: one request, one answer on record, with that entry + revision or that row, whose count has it; each told `busy`: none; each untold: one or none; no body that was not sent, none twice; everything that was on record before still first + in its order. SIGTERM: exit 0, the last event `stopped`; the next start opens.
  - The moment itself, held (a delay in the system call that names CURRENT): before it nothing is told + behind a kill nothing on record; behind it (the call done, its return held) one on record, untold.
  - The plant: a program that answers before it commits → B9 red at the held moment.
- **W7 U15's limit**: on the store of U4C's last stop: open; then W4 (b) + (c) beside W1's tape. `MemoryMax` ≥ 1.25 × the highest `memory.peak` of its opening, of this, + of U4C's window `both` there; above 20 GiB → the user.

## 3 Dry run (stage `serve`)

Every window but W7 for seconds, on tmpfs, over a small store: exposures, replies, effects; no bar of time or memory. The ledger + the judge over what a defect was put into: a told reply that is not on record, a record that nobody sent, an effect twice, another entry told, a slow kind, a late client, no exposure, a slope. Gate probe `serve-effects`: the service itself, answering before it commits.

## 4 Order

W6, W3 (beside other work) → W4, W1, W2 (quiet, ≈ 1.5 h) → W5 (a day, beside other work) → W7 behind U4C's campaign. Figures → `docs/qualification/serve-load.md`; judged by a `scientist` before they ship.

## 5 Left of the judge's text

- Three instead of five pairs of W1/W1h, no test of significance: the comparison is told, no bar hangs on it.
- Stale retries under admissions: no route of U7 admits; the retries have their cases over a running engine (`TestsU5`, `fvapi-lookup-probe`).
- A client that is compared with a peer of fixed replies: its lateness + its CPU stand in the record, W2's rate of health alone = its own ceiling.
- 21 s for a stop: not a promise (C9: 20 s for requests, 30 s in all).
