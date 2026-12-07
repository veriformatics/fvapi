# Guidance — feasibility probes (PROTOTYPE, disposable)

Question (`Decisions` → Roles, Purpose): on a lookup miss, does related library material speed up the caller's own proof search? Measured before any build.

## Probe 1 — version port, no agent (2026-12-08)

Miss = row `r-000019`: edgeR 5.1.3 `edgeR.so` (sha256 35444b08…9814, R-universe); nearest library entry = `fva.edger-cpm` (edgeR 4.99.10, e3943431…88fb).

- Binary distance (`wasm-tools print`, both builds): `calc_cpm_raw` = 142 lines each, 4 differ (function index 160 → 165, type index 17 → 14, one call target 207 → 216); the callee `get_row` = 220 lines, body identical. Module: imported functions 74 → 78, data segment 20,236 → 109,552 B.
- Old proof unchanged against the new binary (`port-probe.sh EDGER_SO`): `fva lift` rc 0; 10 of 34 modules build; 2 fail (`BodySupport` type lookup of `Lifted.func86`, `LoaderData` data length), 22 sit behind them.
- Port = 8 numeric substitutions in 14 files, 0 proof-step edits: `func86 → func87`, `func133 → func138`, `160 → 165`, `207 → 216`, `20236 → 109552`, loader store addresses `74 → 78`, `75 → 79`, `76 → 80`. Result: 34 of 34 modules build (Lean kernel); 3 build cycles, ≈ 6 min wall, by this session's model with the old proof at hand.
- `fva trust` on the port = FAIL: leanchecker accepted (184 s), con-leche **crashed** (82 s) ⇒ no kernel outside Lean's lineage accepted ⇒ no admissible answer (`Answer guarantee`). Cause not diagnosed (no OOM line in vflab's kernel journal as the login user; the export carries a 5× larger data segment). Row stays unanswered.
- The reviewed surface moves with the port: `Contract.lean` names function 207 + `Lifted.func86` / `func133` ⇒ a ported claim = a new statement the caller reviews, not the old one re-used.
- Reading: for a near neighbour (same function, another build) the old proof carries almost the whole cost; a with/without agent experiment there has no open outcome (3,050 proof lines from scratch vs 8 substitutions). Open = distant neighbours (another function or subject), and how often a miss has a near neighbour.

- Near-match answer built on this (`fvapi related FILE`, `POST /v0/related`, `prototype/fvapi/API.md` Related): the fingerprint `cf0` of `calc_cpm_raw` is equal in both builds (77 of 143 common exports keep theirs); its change list names 7 of the 8 substitutions (missing: the start code's call target `76 → 80`, implied by the imported-function count 74 → 78).

Limits: one subject, one version pair, one port by one model that also read the diff first; not a controlled experiment; no claim about other functions or larger code changes.

## Run

- `bash prototype/guidance/port-probe.sh EDGER_SO` (desktop → vflab through `tools/vflab-run`; needs `prototype/dogfood/run.sh` run once: reuses its fva checkout + built project in `~/.cache/fvapi-dogfood`, works in `~/.cache/fvapi-guidance/port`) → modules built unchanged / not built + first errors.
- `… EDGER_SO OVERLAY_DIR keep [trust]` = build with edited subject files from OVERLAY_DIR on the previous copy; `trust` adds `fva trust`. Ported files = library content: they live outside git (`.scratch/`), never committed (`Decisions`: "Library content stays out of git").
