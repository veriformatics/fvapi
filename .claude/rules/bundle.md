---
paths:
  - "Fvapi/Bundle/**"
  - "Fvapi/Serve/Pieces.lean"
  - "FvapiSpec/Bundle.lean"
  - "FvapiSpec/Ustar.lean"
  - "FvapiSelf/Bundle.lean"
  - "FvapiProof/Bundle/**"
  - "FvapiProof/Lookup/Gives.lean"
  - "FvapiFuzz/Bundle.lean"
  - "tests/bundle/**"
  - "TestsU8/**"
  - "tests/serve/transfers.py"
---

# Bundles (contract `docs/contracts/U8-bundles.md`; claims = domain `Bundle` + `Lookup.Gives` + `Serve.Conforms`)

- The format is frozen once a bundle has left the house: names + sizes of the archive are what callers keep. Any change of A1, A2, B1 or the 4 MiB = a new format string beside the old one, never an edit.
- Stage `bundle` (≈ 20 s) = `python3 -I tests/bundle/bundle_check.py .lake/build/bin/fvapi-bundle-probe [--seed N] [--count N] [--part writers|readers|wholes|costs|unpacking]`: our writer's bytes = GNU tar's + Python's; busybox, cpio, python, tar extract the same; every field + bit of made bundles spoiled; reading + unpacking within 5 s + 256 MiB (measured 0.42 s, 111 MiB); each system call of the unpacking failing, cut short, killed or met by a link (`tests/bundle/shim.c`: `FVAPI_SHIM_{LOG,AT,DO,TO,OLD}`, DO = `errno N` | `every N` | `short` | `zero` | `link` | `kill`). A tool that is missing is named, never passed over in silence.
- Its probes: `bundle-devices` (header's device fields), `bundle-member` (a member the table does not know), `bundle-sum` (an export's whole digest skipped), `bundle-over` (the unpacking replaces what stands at PATH), `bundle-walk` (every file's way walked from the top), `bundle-cost` (directories found by a list). All fired.
- Stage `tests-u8` (≈ 1 min) = the blind suite `python3 -I -B TestsU8/suite.py PROBE FVAPI [--case RE] [--seed N] [--count N] [--controls]` (52 named cases, 72 generated runs, 26 wrong references; its own reader, writer + ustar in `reference.py`). Probes `tests-u8-red` (4,097 files taken → `FAIL a1.files-4096-4097-pack`), `tests-u8-unlisted` (→ `cases.tsv`). A member that `entryAgrees` leaves out → `FAIL d3.entry-twelve-members`.
- Live: `python3 -I tests/serve/transfers.py FVAPI CADDY` (stage `serve`): both routes over a store with real bundles + `pieces/XX/REST`; every way in which a piece is wrong → 500 + the event's word; eight places, readers that stop (+66 MiB for eight of 4 MiB; bar 128), a slow reader behind the proxy holds none for a piece, one for an archive longer than the proxy's room (5 MiB). Plants (`tests/serve/plants.sh`): `any-blob` `any-piece` `unhashed` `kept-transfer`.
- Fuzz target `bundle-read`: first byte = what the rest is (archive | manifest | files | manifest + files); its digest is one constant, so that what stands behind the digests is reached. A seed that shall be refused (`archive-padding`) is what its probe's plant fires on. Closing campaign: 1,800 s, 1,134,276 runs, 3,866 edges, no crash, no hang.
- `tests/bundle/bundles.py` = the format written a second time, in Python, for every test that needs a bundle; it takes nothing from the program.
- A manifest's scalars are read by `String.splitOn`, objects are sorted by `List.mergeSort`: the kernel can run neither ⇒ no `decide` on a whole manifest; its witnesses = the ones that the stage makes + reads.
