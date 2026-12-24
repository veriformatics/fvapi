---
paths:
  - "tools/mutation*"
  - "tools/lean/MutRun.lean"
  - "tools/lean/LakeProjection.lean"
  - "tests/mutation/**"
  - "verify/mutation/**"
  - ".github/workflows/qualify.yml"
---

# Mutation harness (contract `docs/contracts/U2-P7b-mutation.md`; § F = the design as built)

- Files: `tools/mutation-key.py` (keys, stage registry), `-run.py` (Context = what is expected, Cells = execution + journal), `-cell.py` (one sandboxed unit), `-runtime.py` + `-rootfs.lock` (pinned userspace), `-parent.py` (lifetime + scratch), `lean/MutRun.lean` (the pinned engine's listing + classification), `lean/LakeProjection.lean` = X: a byte there stales every cell. `-table.py`, `-rulings.py`, `-scope.py`, `-qualification.py`, `mutation.py` = outside X.
- Runs (each re-executes itself under its own parent unit): `tools/vflab-run python3 -I -B tools/mutation.py check | list | update [--group G] [--match TEXT] [--workers 4] [--all] | packets | rule FILE… | qualify --platform vflab --output F [--no-checks] | caps F… | merge F…`; longer than 2 h → `FVAPI_VFLAB_TIMEOUT`. Evidence survives between runs in the workspace's `.lake/mutation/p7b/` (`cells.jsonl`, `raw.jsonl`, `logs/`); a cut run resumes from it.
- Edit under a grouped production file → `update` re-executes what its key moved, nothing else; the table + the gate's `mutation` stage name what is missing. A stale baseline prints the inputs that moved.
- New production module → in the same commit its group in `verify/mutation/config.json`, its stages in `verify/mutation/stages/` (one narrow executable per suite; the cheapest decisive stage gets the lowest `order`; a suite that needs preparation brings its own adapter file, declared in `helpers`), its members in `authority.json`. A new source tree is refused until it is grouped or listed under `ungraded` with a reason.
- Suite exit codes: 0 pass, 1 assertion, 2 setup, 3 crash; Python + shell suites run behind `tools/mutation-test.py script|fail-line|records`. A stage's fixture toolchain, adapter + helper bytes = `helpers` (S); its cases + fixtures = `inputs` (D).
- Survivor → a test that kills it, or a ruling: `packets` → an independent `consultant` (`classifier` where only context bytes moved) judges each → `rule FILE` with `{"reviewer","anchor","rulings":[{id,verdict,rationale,citations}],"zero_sites":[{id,covered_by:{path,name},rationale}]}` → its `.agent/review.md` row `| <anchor> | <what> | pass | <reviewer> sha256=<digest> |` (the digest `rule` prints) → `update`. Verdicts: `equivalent` | `unspecified` (binds the group's authority set) | `resource` (inconclusive alone).
- An edit in a governing source (`authority.json` `sources`: `docs/api.md`, the spec's `Intent` + `Decisions`, the unit contracts) → one reviewer judges whether it governs a group (→ its `entries` grow) or not, then `sources` + the ledger row `mutation-authority` move.
- Stage definition, environment or X changed → `qualify` on vflab + a push to `ci/qualify-<unit>` (its log's `QUALIFICATION| ` lines = the record) → `merge` both. Caps = `caps` over both records (3 × wall, 2 × peak), measured before the evidence they key.
- Drift (one key, two results) → `drift.jsonl` + no credit; diagnose (key gap → harness; flaky suite → fix), then delete its record. Full refresh = `update --all` at IMPLEMENT close + each MAINTAIN code-review request.
- An edit to a harness file reruns `tools/mutation-probe.py all` (stage `mutation-probes`; synthetic evidence through the real classes, seconds) + the boundary checks `tests/mutation/{timeout,cell,systemd,differential}.py --work DIR` (`qualify` runs them; `differential` = the whole harness on a small package beside native `fvamut`).
