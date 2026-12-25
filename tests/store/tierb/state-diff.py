#!/usr/bin/env python3
"""Tier B M4 §6a image/driver differential (docs/contracts/U4A-tierb-m4.md). Valid image = a store built by a seeded
random command sequence through the oracle-checked blind `World` on the pure backend (no model temporaries cap;
`export` is backend-independent), exported; corrupted image = a seeded mutation of a valid one. Per image and command
list: a fresh model session, configure (the image's tail limit, an id tape past every id a build session drew) →
import → open → the list → reply tags + header digest + post-state export digest; reference vs candidate compared
exactly (no `_ms` normalization). A failed import or open ends the image (the other lists would repeat it).
Corpus (seed 0x7153): VALID images (default 100) + one corrupted copy each. Rung 1 (first half): every family <= 16
(image 0: every family empty); rung 2: one dominant family capped at 65..TOP (default 512, attempt claims
concentrated on one row: a long chain), the others <= 16. Every image fits one import frame (<= 1,024 files: the dev
protocol's attachments per frame, DevProtocol.lean:59): an image past it is regenerated from its seed with every cap
scaled down (deterministic), the final caps recorded. Tail limits seeded. vflab; run from the repo root.
Modes:
  gen SEED SCALE DRIVER BLIND OUT — one valid image (every family <= SCALE) + its 8 command-list recipes -> OUT;
  corrupt IN SEED BLIND OUT — a seeded corrupted copy: byte flip | dropped record | past-end view | counter skew |
    out-of-order attempts | duplicated history item (the last two relinked up to a re-selected generation);
  cycle IMAGE DRIVER BLIND — every list of IMAGE on DRIVER: `sd cycle LIST open=ok tags=[...] header=... export=...`;
  build DIR DRIVER BLIND [VALID [TOP]] — the corpus -> DIR (one JSON per image + MANIFEST `sha256  name`);
  diff DIR REF CAND BLIND [FLOOR] — every MANIFEST image on both drivers (ladder order): per image
    `sd image NAME class=accepted|rejected|differing|vacuous`; accepted = opened on both, every line equal, a valid
    image's lists error-free; rejected = a corrupted image's identical import/open error on both; vacuous = a valid
    image that fails to open or whose list errs; last line `sd diff images=N accepted=A rejected=R differing=D
    vacuous=V floor=F incomplete=0|1 bad=B` (FLOOR default 100 accepted; a driver past 4 h of cycles = incomplete);
  feasibility DRIVER BLIND — the corpus's largest image (rung 2, fitted) + one cycle: seconds + the projection.
rc 0 pass, 1 difference / vacuous / below the floor / incomplete / failed step, 2 usage."""

from __future__ import annotations

import base64
import copy
import hashlib
import importlib
import importlib.util
import json
import random
import sys
import time
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent


def _load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


hp = _load("hist_probe", HERE.parent / "model" / "hist-probe.py")
STEP, GROUPS = 32, 8
LISTS = ("request", "miss", "hit-check", "update", "attempt", "admit-issue", "provision", "failure-noop")
SEED, FLOOR, CAP_S = 0x7153, 100, 4 * 3600
CYCLE_IDS = 10 ** 6 + 1  # a build session's id tape = 1..1024: cycle sessions draw past it (no collision_exhausted)
TAILS = (64, 1024)  # seeded tail_operations: images with checkpoints + tails at every fill level
FAMILIES = ("request", "miss", "decline", "claim", "admit", "provision")
MAX_FILES = 1024  # one import frame carries one attachment per file; the dev protocol caps attachments at 1,024
KINDS = ("flip", "drop", "views", "counter", "order", "dup")
Doc = dict[str, Any]


def config(ctx: Any, tail: int = 1024, ids: int = 1) -> dict[str, Any]:
    big = ctx.oracle.MAX
    return ctx.oracle.configure(ids=[{"bytes": ctx.oracle.id128(n)} for n in range(ids, ids + 1024)],
                                queue_retained_bytes=big, batch_retained_bytes=big, queue_reply_bytes=big,
                                reply_bytes=big, tail_bytes=big, tail_operations=tail, batch_commands=hp.BATCH,
                                queue_commands=hp.BATCH)


def bound_world(ctx: Any, session: Any, conf: dict[str, Any], image: Any, summary: dict[str, Any]) -> Any:
    """The blind World's builders on an already configured + opened session = World.__init__ minus its configure +
    init frames. Its oracle counters = the opened store's (so default bases, catalog expectations and segment
    generations match); its supplied-object table = IMAGE's records + blobs (the builders resolve imported
    references, e.g. the request record a delivery receipt binds); rows + entries stay unknown to it (commands carry
    explicit revisions)."""
    world = ctx.model.World
    w = world.__new__(world)
    w.session, w.configuration = session, conf
    w.oracle = ctx.model.SerialOracle(ids=conf["entropy"]["ids"], allow=conf["owner_policy"]["allow"])
    st = w.oracle.state
    st.store_id, st.founder = ctx.model.STORE_ID, ctx.model.FOUNDER
    st.generation, st.operation, st.request = summary["generation"], summary["last_operation"], summary["last_request"]
    st.answer, st.change, st.catalog = summary["last_answer"], summary["last_change_seq"], summary["catalog_revision"]
    w.founder, w.clock = ctx.model.FOUNDER, conf["clock_ms"]
    w.pin_number, w.collection_number, w.collection_epoch = 800001, 0, 0
    w.actual_rows, w.actual_entries, w.row_versions = {}, {}, {}
    w.actual_answers, w.actual_changes, w.actual_audits, w.effect_records = [], [], [], []
    for path, data in image.files.items():
        parts = path.split("/")
        if len(parts) == 3 and parts[0] == "records":
            try:  # a corrupted record outside the selected closure opens fine (startup never reads it): skip it
                env = json.loads(data)
            except ValueError:
                continue
            w.oracle.objects[(env["kind"], parts[1] + parts[2])] = env["payload"]
        elif len(parts) == 3 and parts[0] == "blobs":
            w.oracle.objects[("blob", parts[1] + parts[2])] = data
    w.scope = w.stage_blob(b"synthetic scope snapshot")
    w.policy = w.stage_blob(b"synthetic policy snapshot")
    return w


def challenge(w: Any, k: int) -> dict[str, Any]:
    source = w.stage_blob(f"state-diff challenge source {k}\n".encode())
    return w.stage_record("challenge", {
        "caller_id": w.actor()["caller_id"], "format": "synthetic.challenge.v1", "version": 1,
        "challenge": w.stage_blob(f"state-diff challenge artifact {k}".encode()), "expected_source": source,
        "snapshot_sha256": source["sha256"], "provenance": "founder_provisioned", "provisioned_ms": 0})


def attempt(w: Any, row: str, number: int, version: int, event: int) -> dict[str, Any]:
    return w.stage_record("row-attempt", {"caller_id": w.actor()["caller_id"], "row": row, "number": number,
                                          "version": version, "event": event, "state": "active", "claimed_ms": 0,
                                          "expires_ms": 100})


def basis_of(summary: dict[str, Any], position: int = 0) -> dict[str, Any]:
    return {"store_id": summary["store_id"], "generation": summary["generation"],
            "operation": summary["last_operation"], "decision_operation": summary["last_operation"] + position,
            "catalog_revision": summary["catalog_revision"]}


def gen(seed: int, caps: dict[str, int], driver: str, blind: str, tail: int = 1024, chain: bool = False) -> Doc:
    """A valid store: provisions + r0, then a seeded mix of requests (keyed, unkeyed, replays), misses over GROUPS
    key groups, declines, attempt-bearing claims (new numbers + version steps; CHAIN: 70% on the oldest open row),
    admit + issue pairs and fresh provisions, every batch checked against the blind oracle; each family's length <=
    its CAPS entry where reachable (a family without an open row to act on stops). Returns the export + the 8
    recipes' parameters."""
    rng = random.Random(seed)
    ctx = hp.Ctx(blind)
    cand = importlib.import_module("TestsU4.candidates")
    issue = importlib.import_module("TestsU4.issue_fixture")
    with ctx.transport.Harness(Path(driver), timeout=7200.0).session("pure") as session:
        w = ctx.model.World(session, configuration=config(ctx, tail))
        facts = cand.Candidates(w)
        facts.provision()
        w.batch([w.request(statement="state-diff r0")])
        r0 = w.actual_audits[-1]["record"]
        keyed: list[tuple[str, str]] = []
        rows: dict[str, dict[str, Any]] = {}
        versions: dict[str, tuple[int, int]] = {}
        entries: list[dict[str, Any]] = []
        provisioned = 0
        counts = dict.fromkeys(FAMILIES, 0)
        while any(counts[k] < caps[k] for k in FAMILIES):
            batch: list[dict[str, Any]] = []
            claims: list[tuple[int, str, tuple[int, int]]] = []
            summary = w.state.basis()
            for kind in rng.choices(FAMILIES, k=STEP):
                if counts[kind] >= caps[kind]:
                    continue
                if kind == "request":
                    if keyed and rng.random() < 0.3:
                        statement, key = rng.choice(keyed)
                        batch.append(w.request(statement=statement, idempotency_key=key))
                    else:
                        statement = f"state-diff request {seed}-{counts[kind]}"
                        key = f"sd-key-{seed}-{counts[kind]}" if rng.random() < 0.5 else None
                        batch.append(w.request(statement=statement, idempotency_key=key) if key else
                                     w.request(statement=statement))
                        if key:
                            keyed.append((statement, key))
                elif kind == "miss":
                    g = rng.randrange(GROUPS)
                    batch.append(w.miss({"spec_id": f"sd-group-{g}"}, basis={**summary, "decision_operation":
                                                                                summary["decision_operation"] +
                                                                                len(batch)}))
                else:
                    open_rows = [r for r in rows.values() if r["state"] in ("queued", "being_proved")
                                 and all(c.get("row") != r["id"] for c in batch)]
                    if kind == "decline" and open_rows:
                        r = rng.choice(open_rows)
                        batch.append(w.update(r["id"], action="decline", state="declined", reason="sd",
                                              expected_revision=r["revision"]))
                    elif kind == "claim" and open_rows:
                        oldest = min(open_rows, key=lambda o: o["id"])
                        r = oldest if chain and rng.random() < 0.7 else rng.choice(open_rows)
                        n, ev = r.get("attempt_count", 0), r.get("attempt_events", 0)
                        last = versions.get(r["id"])
                        step = last is not None and last[0] == n and rng.random() < 0.3
                        nxt = (n, last[1] + 1) if step and last is not None else (n + 1, 1)
                        claims.append((len(batch), r["id"], nxt))
                        batch.append(w.update(r["id"], action="claim", state="being_proved",
                                              expected_revision=r["revision"],
                                              attempt=attempt(w, r["id"], nxt[0], nxt[1], ev + 1)))
                    elif kind == "admit":
                        d = facts.draft(f"sd-e-{seed}-{counts[kind]}")
                        receipt = issue.delivery(w, r0, d.entry, facts.profile_ref, at_ms=counts[kind])
                        batch += [facts.admit(d), {"type": "issue-reference", "caller_id": w.actor()["caller_id"],
                                                   "receipt": receipt}]
                        entries.append(d.entry)
                    elif kind == "provision":
                        batch.append({"type": "provision", "caller_id": w.actor()["caller_id"],
                                      "record": challenge(w, provisioned)})
                        provisioned += 1
                    else:
                        continue
                counts[kind] += 1
            if not batch:
                break
            results = w.batch(batch)
            for r in results:
                row = ((r.get("result") or {}).get("row") or {}).get("payload")
                if row:
                    rows[row["id"]] = row
            for i, row_id, nxt in claims:
                if "result" in results[i]:
                    versions[row_id] = nxt
        image = exported(session)
    open_rows = sorted((r for r in rows.values() if r["state"] in ("queued", "being_proved")), key=lambda r: r["id"])
    return {"seed": seed, "caps": caps, "tail": tail, "chain": chain, "counts": counts,
            "files": {p: base64.b64encode(b).decode() for p, b in sorted(image.files.items())},
            "special": image.special, "acknowledgments": image.acknowledgments,
            "recipe": {"r0": r0, "keyed": keyed[:1], "rows": [{k: r[k] for k in ("id", "revision", "attempt_count",
                                                                               "attempt_events")} for r in open_rows[:2]],
                       "entry": entries[0] if entries else None, "provisioned": provisioned}}


def image_of(doc: Doc) -> Any:
    image = importlib.import_module("TestsU4.image").Image()
    image.files = {p: base64.b64decode(b) for p, b in doc["files"].items()}
    image.special = copy.deepcopy(doc["special"])
    image.acknowledgments = copy.deepcopy(doc["acknowledgments"])
    return image


def commands(w: Any, name: str, recipe: dict[str, Any], summary: dict[str, Any], seed: int) -> list[dict[str, Any]]:
    cand = importlib.import_module("TestsU4.candidates")
    issue = importlib.import_module("TestsU4.issue_fixture")
    founder = w.actor()["caller_id"]
    if name == "request":
        out = [w.request(statement=f"state-diff fresh {seed}")]
        out += [w.request(statement=s, idempotency_key=k) for s, k in recipe["keyed"]]
        return out
    if name == "miss":
        return [w.miss({"spec_id": f"sd-fresh-{seed}"}, basis=basis_of(summary)),
                w.miss({"spec_id": "sd-group-0"}, basis=basis_of(summary, 1))]
    if name in ("update", "attempt"):
        if not recipe["rows"]:
            return [{"type": "noop", "caller_id": founder}]
        r = recipe["rows"][0]
        if name == "update":
            return [w.update(r["id"], action="decline", state="declined", reason="sd-diff",
                             expected_revision=r["revision"])]
        return [w.update(r["id"], action="claim", state="being_proved", expected_revision=r["revision"],
                         attempt=attempt(w, r["id"], r["attempt_count"] + 1, 1, r["attempt_events"] + 1))]
    if name == "hit-check":
        if recipe["entry"] is None:
            return [{"type": "noop", "caller_id": founder}]
        facts = cand.Candidates(w)
        hit, check = facts.lookup(recipe["entry"]), facts.check_answer(recipe["entry"])
        for k, c in enumerate((hit, check)):
            c["basis"], c["expected_catalog_revision"] = basis_of(summary, k), summary["catalog_revision"]
        return [hit, check]
    if name == "admit-issue":
        facts = cand.Candidates(w)
        facts.descriptors()
        d = facts.draft(f"sd-diff-{seed}")
        return [facts.admit(d), {"type": "issue-reference", "caller_id": founder,
                                 "receipt": issue.delivery(w, recipe["r0"], d.entry, facts.profile_ref, at_ms=1)}]
    if name == "provision":
        out = [{"type": "provision", "caller_id": founder, "record": challenge(w, 10 ** 6 + seed)}]
        if recipe["provisioned"]:
            out.append({"type": "provision", "caller_id": founder, "record": challenge(w, 0)})
        return out
    context = w.context("claim", b"{}", route_captures={"id": "missing"})
    return [{"type": "semantic-failure", "context": context, "route": "claim", "status": 404,
             "outcome": "unknown_row", "basis": basis_of(summary)}, {"type": "noop", "caller_id": founder}]


def result_tags(header: dict[str, Any]) -> list[str]:
    if header.get("decision") != "ok":
        return [f"batch:{header.get('decision')}:{json.dumps(header.get('error'), sort_keys=True)}"]
    return [str(r["result"].get("tag")) if "result" in r else "error:" + json.dumps(r.get("error"), sort_keys=True)
            for r in header["result"]["results"]]


def exported(session: Any) -> Any:
    """The whole image (selected + unselected) through the blind suite's paged export: an inline export reply stops
    past a size (the driver answers a transfer descriptor), the paged transfer covers every size."""
    image, _ = importlib.import_module("TestsU4.diagnostic").export(session, include_unselected=True)
    return image


def export_digest(session: Any) -> str:
    image = exported(session)
    listing = "".join(f"{p} {hashlib.sha256(b).hexdigest()}\n" for p, b in sorted(image.files.items()))
    return hashlib.sha256(listing.encode()).hexdigest()


def cycle(doc: Doc, driver: str, blind: str) -> list[str]:
    ctx = hp.Ctx(blind)
    out: list[str] = []
    for name in LISTS:
        start = time.monotonic()
        with ctx.transport.Harness(Path(driver), timeout=7200.0).session("model") as session:
            conf = config(ctx, doc.get("tail", 1024), CYCLE_IDS)
            session.send(conf).ok()
            image = image_of(doc)
            nodes, bodies = image.nodes()
            imported = session.send({"op": "import", "nodes": nodes, "acknowledgments": image.acknowledgments},
                                    bodies).header
            opened = session.send({"op": "open"}).header if imported.get("decision") == "ok" else imported
            if imported.get("decision") != "ok":
                line = f"sd cycle {name} import={json.dumps(imported.get('error'), sort_keys=True)}"
            elif opened.get("decision") != "ok":
                line = f"sd cycle {name} open={json.dumps(opened.get('error'), sort_keys=True)}"
            else:
                summary = opened["result"]
                w = bound_world(ctx, session, conf, image, summary)
                header = session.send({"op": "batch", "commands": commands(w, name, doc["recipe"], summary,
                                                                            doc["seed"])}).header
                digest = hashlib.sha256(json.dumps(header, sort_keys=True).encode()).hexdigest()
                line = (f"sd cycle {name} open=ok tags={result_tags(header)} header={digest} "
                        f"export={export_digest(session)}")
        print(f"{line} seconds={time.monotonic() - start:.1f}", flush=True)
        out.append(line)
        if " open=ok " not in line:
            break
    return out


def refs(value: Any) -> list[dict[str, Any]]:
    """Every record reference inside a payload ({kind, sha256, bytes}; blob references carry no kind)."""
    if isinstance(value, dict):
        if set(value) == {"kind", "sha256", "bytes"}:
            return [value]
        return [r for v in value.values() for r in refs(v)]
    if isinstance(value, list):
        return [r for v in value for r in refs(v)]
    return []


def swap_ref(value: Any, sha: str, new: dict[str, Any]) -> Any:
    if isinstance(value, dict):
        if set(value) == {"kind", "sha256", "bytes"} and value["sha256"] == sha:
            return dict(new)
        return {k: swap_ref(v, sha, new) for k, v in value.items()}
    if isinstance(value, list):
        return [swap_ref(v, sha, new) for v in value]
    return value


def records(image: Any) -> dict[str, dict[str, Any]]:
    return {p[8:10] + p[11:]: json.loads(b) for p, b in image.files.items() if p.startswith("records/")}


def links(env: dict[str, Any]) -> dict[str, Any]:
    """A record's payload minus a generation's `previous` (older generations keep their own subtrees)."""
    p = env["payload"]
    return {k: v for k, v in p.items() if k != "previous"} if env["kind"] == "generation" else p


def relink(image: Any, changes: dict[str, dict[str, Any]]) -> None:
    """Replace each CHANGES record (sha → new payload, same kind) and rewrite every ancestor on the selected
    generation's paths bottom-up, once each (memoized over the DAG); the generation is re-selected (CURRENT)."""
    recs = records(image)
    current = json.loads(image.files["CURRENT"])["generation"]["sha256"]
    memo: dict[str, dict[str, Any] | None] = {}

    def visit(sha: str) -> dict[str, Any] | None:
        if sha in memo:
            return memo[sha]
        env = recs[sha]
        payload = copy.deepcopy(changes.get(sha, env["payload"]))
        changed = sha in changes
        for r in refs(links({"kind": env["kind"], "payload": payload})):
            if r["sha256"] in recs:
                new = visit(r["sha256"])
                if new is not None:
                    payload = swap_ref(payload, r["sha256"], new)
                    changed = True
        out = None
        if changed:
            out = image.select(payload) if env["kind"] == "generation" else image.put_record(env["kind"], payload)
        memo[sha] = out
        return out

    visit(current)


def live(image: Any) -> dict[str, dict[str, Any]]:
    recs = records(image)
    seen: dict[str, dict[str, Any]] = {}
    todo = [json.loads(image.files["CURRENT"])["generation"]["sha256"]]
    while todo:
        sha = todo.pop()
        if sha in seen or sha not in recs:
            continue
        seen[sha] = recs[sha]
        todo += [r["sha256"] for r in refs(links(recs[sha]))]
    return seen


def attempt_orders(reach: dict[str, dict[str, Any]]) -> list[tuple[str, str, int]]:
    """Adjacent attempt pairs a swap puts out of order: two row-attempt items of one segment ("items", j), or two
    equal-count segment children of a history node whose segments hold row attempts alone ("children", j)."""
    def attempt_segment(ref: dict[str, Any]) -> bool:
        env = reach.get(ref["sha256"])
        return env is not None and env["kind"] == "segment" and all(
            i.get("kind") == "row-attempt" for i in env["payload"]["items"])
    out = []
    for sha, env in sorted(reach.items()):
        p = env["payload"]
        if env["kind"] == "segment" and len(p["items"]) >= 2 and attempt_segment({"sha256": sha}):
            out += [(sha, "items", j) for j in range(len(p["items"]) - 1)]
        elif env["kind"] == "history-node" and p.get("level") == 0 and all(
                attempt_segment(c["object"]) for c in p["children"]):
            out += [(sha, "children", j) for j in range(len(p["children"]) - 1)
                    if p["children"][j]["count"] == p["children"][j + 1]["count"]]
    return out


def corrupt(doc: Doc, seed: int) -> Doc:
    rng = random.Random(seed)
    out = copy.deepcopy(doc)
    image = image_of(out)
    reach = live(image)
    segments = sorted((sha, env) for sha, env in reach.items() if env["kind"] == "segment"
                      and len(env["payload"]["items"]) >= 2)
    attempts = attempt_orders(reach)
    kinds = [k for k in KINDS if (k != "order" or attempts) and (k != "dup" or segments)]
    kind = rng.choice(kinds)
    files = sorted(p for p in image.files if p.startswith("records/"))
    if kind in ("views", "counter"):
        _, generation = image.selected()
        payload = copy.deepcopy(generation)
        if kind == "views":
            index = rng.choice(sorted(payload["views"]))
            payload["views"][index]["covered_operation"] = payload["last_operation"] + 1
        else:
            payload["last_operation"] += 1
        image.select(payload)
    elif kind == "flip":
        path = rng.choice(files)
        data = bytearray(image.files[path])
        data[rng.randrange(len(data))] ^= 0x01
        image.files[path] = bytes(data)
    elif kind == "drop":
        image.files.pop(rng.choice(files))
    elif kind == "order":
        sha, field, j = rng.choice(attempts)
        payload = copy.deepcopy(reach[sha]["payload"])
        seq = payload[field]
        if field == "items":
            seq[j], seq[j + 1] = seq[j + 1], seq[j]
        else:
            seq[j]["object"], seq[j + 1]["object"] = seq[j + 1]["object"], seq[j]["object"]
        relink(image, {sha: payload})
    else:
        sha, env = rng.choice(segments)
        payload = copy.deepcopy(env["payload"])
        j = rng.randrange(len(payload["items"]) - 1)
        payload["items"][j + 1] = copy.deepcopy(payload["items"][j])
        relink(image, {sha: payload})
    out["files"] = {p: base64.b64encode(b).decode() for p, b in sorted(image.files.items())}
    out["corruption"] = kind
    return out


def plan(valid: int, top: int) -> list[tuple[str, int, dict[str, int], int, bool]]:
    """(name, seed, caps, tail, chain) per valid image: rung 1 (every family <= 16; image 0 = every family empty) for
    the first half, rung 2 (one dominant family 65..TOP, the others <= 16; dominant claims = one long chain) for the
    rest; names sort in ladder order."""
    rng = random.Random(SEED)
    out = []
    for i in range(valid):
        rung = 1 if i < (valid + 1) // 2 else 2
        caps = {k: 0 if i == 0 else rng.randint(0, 16) for k in FAMILIES}
        dominant = rng.choice(FAMILIES) if rung == 2 else ""
        if dominant:
            caps[dominant] = rng.randint(65, top)
        out.append((f"r{rung}-{i:03d}", SEED + i, caps, rng.choice(TAILS), dominant == "claim"))
    return out


def fitted(seed: int, caps: dict[str, int], driver: str, blind: str, tail: int, chain: bool) -> Doc:
    """gen, regenerated with every cap scaled by MAX_FILES / files (rounded down, 5% margin) until the image fits one
    import frame; deterministic per seed."""
    while True:
        doc = gen(seed, caps, driver, blind, tail, chain)
        if len(doc["files"]) <= MAX_FILES:
            return doc
        ratio = 0.95 * MAX_FILES / len(doc["files"])
        caps = {k: int(v * ratio) for k, v in caps.items()}


def build(out: Path, driver: str, blind: str, valid: int, top: int) -> int:
    out.mkdir(parents=True, exist_ok=True)
    manifest = []
    for i, (name, seed, caps, tail, chain) in enumerate(plan(valid, top)):
        start = time.monotonic()
        doc = fitted(seed, caps, driver, blind, tail, chain)
        took = time.monotonic() - start
        for label, d in ((name, doc), (name + "-c", corrupt(doc, SEED + 10_000 + i))):
            data = json.dumps(d).encode()
            (out / f"{label}.json").write_bytes(data)
            manifest.append(f"{hashlib.sha256(data).hexdigest()}  {label}.json")
        print(f"sd build {name} seed={seed} caps={doc['caps']} tail={tail} chain={chain} counts={doc['counts']} "
              f"files={len(doc['files'])} corruption={d.get('corruption')} gen={took:.1f}s", flush=True)
    (out / "MANIFEST").write_text("\n".join(sorted(manifest, key=lambda s: s.split("  ")[1])) + "\n")
    print(f"sd build images={len(manifest)} manifest={hashlib.sha256((out / 'MANIFEST').read_bytes()).hexdigest()}")
    return 0


def classify(doc: Doc, ref: list[str], cand: list[str]) -> str:
    if ref != cand:
        return "differing"
    opened = all(" open=ok " in line for line in ref)
    if "corruption" in doc:
        return "accepted" if opened and len(ref) == len(LISTS) else "rejected"
    if not opened or len(ref) != len(LISTS) or any("'error:" in line or "batch:" in line for line in ref):
        return "vacuous"
    return "accepted"


def diff(corpus: Path, ref: str, cand: str, blind: str, floor: int) -> int:
    lines = (corpus / "MANIFEST").read_text().splitlines()
    print(f"sd diff corpus manifest={hashlib.sha256((corpus / 'MANIFEST').read_bytes()).hexdigest()} "
          f"ref={hp.sha(ref)} cand={hp.sha(cand)}", flush=True)
    tally = dict.fromkeys(("accepted", "rejected", "differing", "vacuous"), 0)
    spent = {"ref": 0.0, "cand": 0.0}
    incomplete = 0
    for entry in lines:
        digest, name = entry.split("  ")
        data = (corpus / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            print(f"sd image {name} MANIFEST mismatch")
            tally["differing"] += 1
            continue
        doc = json.loads(data)
        out = {}
        for side, drv in (("ref", ref), ("cand", cand)):
            start = time.monotonic()
            out[side] = cycle(doc, drv, blind)
            spent[side] += time.monotonic() - start
        cls = classify(doc, out["ref"], out["cand"])
        tally[cls] += 1
        print(f"sd image {name} class={cls}", flush=True)
        if max(spent.values()) > CAP_S:
            print(f"sd diff INCOMPLETE: cycle seconds {spent} past the {CAP_S}s cap per driver")
            incomplete = 1
            break
    bad = tally["differing"] + tally["vacuous"] + (tally["accepted"] < floor) + incomplete
    print(f"sd diff images={sum(tally.values())} accepted={tally['accepted']} rejected={tally['rejected']} "
          f"differing={tally['differing']} vacuous={tally['vacuous']} floor={floor} incomplete={incomplete} "
          f"seconds=ref:{spent['ref']:.0f},cand:{spent['cand']:.0f} bad={bad}")
    return 1 if bad else 0


def main(argv: list[str]) -> int:
    print(f"sd identity runner={hp.sha(__file__)}", flush=True)
    if len(argv) == 6 and argv[0] == "gen" and argv[1].isdigit() and argv[2].isdigit():
        hp.identity(argv[3], argv[4])
        start = time.monotonic()
        doc = gen(int(argv[1]), dict.fromkeys(FAMILIES, int(argv[2])), argv[3], argv[4])
        Path(argv[5]).write_text(json.dumps(doc))
        print(f"sd gen seed={argv[1]} scale={argv[2]} counts={doc['counts']} files={len(doc['files'])} "
              f"seconds={time.monotonic() - start:.1f}")
        return 0
    if len(argv) == 5 and argv[0] == "corrupt" and argv[2].isdigit():
        hp.Ctx(argv[3])  # puts the blind tree's TestsU4 (Image) on the import path
        doc = corrupt(json.loads(Path(argv[1]).read_text()), int(argv[2]))
        Path(argv[4]).write_text(json.dumps(doc))
        print(f"sd corrupt {argv[1]} seed={argv[2]} kind={doc['corruption']}")
        return 0
    if len(argv) == 4 and argv[0] == "cycle":
        hp.identity(argv[2], argv[3])
        cycle(json.loads(Path(argv[1]).read_text()), argv[2], argv[3])
        return 0
    if 4 <= len(argv) <= 6 and argv[0] == "build" and all(a.isdigit() for a in argv[4:]):
        valid, top = (int(argv[4]) if len(argv) > 4 else 100), (int(argv[5]) if len(argv) > 5 else 512)
        if valid >= 1 and top >= 65:
            hp.identity(argv[2], argv[3])
            return build(Path(argv[1]), argv[2], argv[3], valid, top)
    if len(argv) in (5, 6) and argv[0] == "diff" and (len(argv) == 5 or argv[5].isdigit()):
        hp.identity(argv[2], argv[4])
        return diff(Path(argv[1]), argv[2], argv[3], argv[4], int(argv[5]) if len(argv) == 6 else FLOOR)
    if len(argv) == 3 and argv[0] == "feasibility":
        hp.identity(argv[1], argv[2])
        worst = 0.0
        for dominant in ("request", "claim"):
            start = time.monotonic()
            doc = fitted(SEED, {**dict.fromkeys(FAMILIES, 16), dominant: 512}, argv[1], argv[2], min(TAILS),
                         dominant == "claim")
            built = time.monotonic() - start
            start = time.monotonic()
            lines = cycle(doc, argv[1], argv[2])
            per = (time.monotonic() - start) / len(lines)
            worst = max(worst, per)
            print(f"sd feasibility dominant={dominant} caps={doc['caps']} files={len(doc['files'])} build={built:.1f}s "
                  f"cycle={per:.1f}s/list lists={len(lines)} counts={doc['counts']} "
                  f"build-projection={100 * built / 3600:.2f}h", flush=True)
        print(f"sd feasibility driver-projection<={200 * len(LISTS) * worst / 3600:.2f}h (cap 4 h per driver run)")
        return 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
