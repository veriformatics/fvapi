---
paths:
  - "prototype/fvapi/**"
  - "prototype/guidance/**"
---

# fvapi prototype

- Repo is public ⇒ library content (entries, proofs, study names, theorem text from private sources) never enters git, history included: entry metadata lives in gitignored `prototype/fvapi/seed.local.json`; fixtures stay synthetic or public-fva. Scan before commit: `git log -p origin/main..HEAD | rg -i '<study/theorem fingerprints>'` → 0.
- `deploy.sh` code sync runs `--delete` (retired files must leave vflab); the store sync must not: vflab builds checkers into `/srv/data/fvapi/checkers/` and appends `demand.jsonl` + `answers.jsonl` there.
- Live catalog order is alphabetical ⇒ the only checker (`vf.contrast-2x2`) sorts last; UI + client pick the checker by `check != null`, never by position. The mock serves 3 entries; vflab is what the user sees ⇒ re-screen UI changes on vflab.
- `seed.py` resolves a statement by its full name = enclosing `namespace` stack + written name; a missing name raises (short names collide across namespaces).
- Client re-check trusts its own axiom allowlist (`--axioms` > `FVAPI_AXIOMS` > Lean's 3 standard) on both `replay` and `check --recheck` (audit first, checker only after it passes); a bundle's `expect_axioms` is displayed, never trusted. `--container` moves only Lean/checker execution into the image; hashes, statements + the allowlist judgment stay in the host client.
- Run the CLI on vflab via `bash prototype/fvapi/fvapi-on-vflab.sh <subcommand>` (non-interactive SSH lacks uv/lean on PATH).
- Replay kind `fva-trust` (client): fva cloned from its public repo at the bundle's commit + built once per host (cache `FVAPI_FVA_CACHE`, default `~/.cache/fvapi-dogfood`; `scripts/fetch-canaries` each run: `fva trust` FAILs without its 72 canaries), the bundle overlaid on a clean checkout, `lake build` in bwrap (home hidden except `~/.elan`, network off; positive controls: `ssh-hidden net-off etc-ro project-writable`); `--container` refused (fva trust sandboxes itself). Seeds: `def … : Prop` statements keep their indented body (an fva claim's meaning).
- `prototype/dogfood` runs fva work on vflab through `tools/vflab-run` (`offload fvrun` refuses this repo); its runner workspace is reset per run ⇒ persistent caches live outside it (`~/.cache/fvapi-dogfood`). `check-fact.sh` stdout = stable `fact:` lines alone (fvTrace pins their digest; a variable line breaks `verify --run`).
- `cf0` (`wasmfp.py`, `fvapi related`, `POST /v0/related`) = a routing key computed caller-side; the binary is never uploaded; it answers no lookup. `seed.local.json` `subject.functions` names the functions an entry's proof covers (the server fingerprints those alone).
- `prototype/guidance/exp`: an agent run is confined by a PreToolUse guard hook (Bash = `./check` alone; `--restricted` + an allow rule did not confine it) + a work dir without the transcript; the grader prints the axiom-audit line before any cut of Lean's output (a truncated audit graded solved runs as failed). Ported proofs = library content ⇒ outside git.
