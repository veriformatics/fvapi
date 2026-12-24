---
paths:
  - "tests/store/model/N26WriterProbe.lean"
  - "Fvapi/Store/ObserveEmit.lean"
  - "Fvapi/Store/ObserveReply.lean"
  - "Fvapi/Json/Emit.lean"
  - "Fvapi/Store/DevProtocol.lean"
  - "Fvapi/Json/Stream.lean"
---

# SW-N26s streamed writers' block bound (`tests/store/model/N26WriterProbe.lean`)

- Run on vflab from the repo root: `lake build fvapi-store-n26-writer-probe && .lake/build/bin/fvapi-store-n26-writer-probe`;
  rc 0 = every case passed (`n26-wr cases=N skipped=0 failed=0`), 1 = a failure (`n26-wr FAIL <case> …` lines).
- Checks the three streamed writers into a recording sink: `DevProtocol.writeFrameStreamed` (values) vs the frozen
  `DevProtocol.writeFrame`; `ObservePage.write` (pages = `ObserveEmit.drainTo`) vs `writeFrame` of
  `FramePlan.denote`; the inline reply (`ObserveReply` through `Json.Emit`) vs `writeFrame` of its value; `drainTo` over synthetic
  `.raw` line + `.body` pieces vs their concatenated steps. Success case = no throw, bytes equal, every block write ≤ `blockBytes` = 256
  (`putStr` lines exempt; an inline reply: < 256 B + the largest value it hands over whole). Fault case (write call i
  throws, each i below the success run's call count; then a throwing flush) = the writer throws, the accepted bytes =
  a prefix of the full bytes, no call after the fault.
- Cases: value headers (empty; plain 0–599 B; escaped Unicode 0–299; 40-member objects with 20-digit ints, 0–259),
  ack-source pages (1,500 acks; position ∈ {0, 1, 300, 533, 1,024, 1,499, 1,500} × byte limit ∈ {16 MiB, 32 KiB,
  4 KiB, 300}), inline replies (a fresh run; 40 counter rows; events 4 → 40,000; one body 1 KB → 4 MB; a stop over 4 → 40,000
  tickets: the largest write stays the same), synthetic pieces (line 0 / 1 / 39 / 255 / 256 B × body 0–1,000 B around 255–257 + 511–513), fault runs
  (value + pieces).
- Why: contract v3.1 clause 5: the block is written before an append that would pass `blockBytes` ⇒ every block ≤
  `blockBytes` when every step is, bytes unchanged. `N26Emit` proves the drain's pure models; no Lean theorem opens
  the IO loops ⇒ this probe + n26-pages + the blind suite carry them.
- Firing record: red = lane d831d6a0 (writers without the preflush) + the probe + its lakefile target: 330 / 1,250
  failed (escaped 32, members 260, page 10, synth 28; each bytes equal + one block > 256); green = lane df47075a:
  1,251 / 1,251, with the inline cases 1,267 / 1,267 on lane 575bebf5 (+1 = the pieces fault run: its 3 B line now leaves before the first 256 B body block ⇒ 5 write calls,
  not 4). Red recipe on a later tree = delete the preflush in both writers:
  `sed -i '/if 0 < block.size ∧ .*blockBytes < block.size + bytes.size then/,+2d' Fvapi/Store/ObserveEmit.lean Fvapi/Store/DevProtocol.lean`
  (= d831d6a0's writer code; the recipe itself not yet run).
- Coverage limit: the bound is conditional on every step ≤ `blockBytes` (integer steps ≤ 20 B: assumed, not proved;
  a larger numeral would only widen one block); the value writer's header lines + whole attachment writes stay outside it;
  OS delivery is not observed.
- Change law: an edit to `drainTo`, `ObserveEmit.step`, `writeFrameStreamed` or `Json.Stream.step` reruns this probe +
  n26-pages P1–P4 + the blind suite; an edit to the probe's cases or checks reruns it red first (the recipe). The probe
  joins the U4A close store-control stage (rc 0).
