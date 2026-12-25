#!/usr/bin/env python3
"""Image differential between two drivers whose index records differ in layout (docs/contracts/U4A-close.md § 3.5 =
U4A-tierb-m4.md § 6a in paired form). One exported image cannot serve both, so each driver builds the image itself from
the same seeded command sequence ("state-diff.py"'s plan, caps, seeds) and the two are compared by logical identity:
every record outside the index layout byte for byte, every generation with its index checkpoints decoded to their item
lists and its "previous" reference named by number. The corrupted copy = the same seeded mutation of both images, its
target chosen by logical identity (a record both images hold, or, half the time, an index or generation record the
same generations reach on both sides), a flipped byte inside their common prefix.
Per image and command list (a fresh model session each): import → open → the list; equal = the open summary, the whole
reply header (generation references named by number), the reply tags and the exported post-state in normal form; a
refused image = the identical import or open error on both.
  pair-diff.py REF REF_BLIND CAND CAND_BLIND [--valid N] [--top N] [--floor N] [--workers N] [--only NAME …]
Lines: "pd image NAME class=accepted|rejected|differing|vacuous" (classes as in state-diff.py), "pd coverage" (images
that hold an index checkpoint; corruptions by kind, "@" = a layout-dependent record), last
"pd images=N accepted=A rejected=R differing=D vacuous=V floor=F incomplete=0|1 bad=B". rc 0 pass, 1 a difference,
a vacuous image, below the floor (default 100 accepted) or incomplete (a driver past 4 h of cycles), 2 usage."""

from __future__ import annotations

import argparse
import base64
import copy
import hashlib
import importlib
import importlib.util
import json
import multiprocessing
import random
import sys
import time
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
Doc = dict[str, Any]
SIDES = ("ref", "cand")
ROLES = ("generation", "checkpoint", "directory", "chunk")


def _load(name: str, path: Path) -> Any:
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


sd = _load("state_diff", HERE / "state-diff.py")


def digest(value: Any) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def encoded(image: Any) -> dict[str, str]:
    return {path: base64.b64encode(data).decode() for path, data in sorted(image.files.items())}


def is_ref(value: Any, kind: str) -> bool:
    return isinstance(value, dict) and set(value) == {"kind", "sha256", "bytes"} and value["kind"] == kind


class Store:
    """An exported image by logical identity. LOST = path → name of the layout-dependent records a corruption hit."""

    def __init__(self, image: Any, lost: dict[str, str]) -> None:
        self.image, self.lost = image, lost
        self.layout: dict[str, Doc] = {}  # sha → envelope of the records whose bytes depend on the index layout
        self.plain: dict[str, str] = {}
        self.decoded: dict[str, Any] = {}
        self.used: set[str] = set()
        for path, data in image.files.items():
            if path in lost:
                continue
            env = self.envelope(path, data)
            if env is None:
                self.plain[path] = hashlib.sha256(data).hexdigest()
            else:
                self.layout[self.sha(path)] = env

    @staticmethod
    def sha(path: str) -> str:
        return path[8:10] + path[11:]

    @staticmethod
    def envelope(path: str, data: bytes) -> Doc | None:
        """The record's envelope if its bytes depend on the index layout, else None."""
        if path == "CURRENT" or not path.startswith("records/"):
            return None
        try:
            env = json.loads(data)
        except ValueError:
            return None
        if not isinstance(env, dict) or not isinstance(env.get("payload"), dict):
            return None
        stream = env["payload"].get("stream") or {}
        node = env.get("kind") == "history-node" and stream.get("name") == "checkpoint"
        return env if node or env.get("kind") in ("generation", "index-chunk", "index-checkpoint") else None

    def find(self, ref: Doc) -> Doc | str:
        """The referenced layout-dependent record, or the name of what is missing in its place."""
        path = f"records/{ref['sha256'][:2]}/{ref['sha256'][2:]}"
        if path in self.lost:
            return "lost " + self.lost[path]
        env = self.layout.get(ref["sha256"])
        if env is None:
            return "absent " + ref["kind"]
        self.used.add(ref["sha256"])
        return env

    def objects(self, ref: Doc) -> list[tuple[str, Doc]]:
        """A checkpoint's own records in reading order, by role: itself, its directory nodes, its chunks."""
        out = [("checkpoint", ref)]
        env = self.find(ref)
        if isinstance(env, str) or not env["payload"]["chunks"]["count"]:
            return out
        todo = [env["payload"]["chunks"]["root"]]
        counts = {"directory": 0, "chunk": 0}
        while todo:
            at = todo.pop(0)
            role = "chunk" if at["kind"] == "index-chunk" else "directory"
            out.append((f"{role} {counts[role]}", at))
            counts[role] += 1
            child = self.find(at)
            if role == "directory" and not isinstance(child, str):
                todo = [edge["object"] for edge in child["payload"]["children"]] + todo
        return out

    def checkpoint(self, ref: Doc) -> Any:
        if ref["sha256"] in self.decoded:
            return self.decoded[ref["sha256"]]
        env = self.find(ref)
        if isinstance(env, str):
            out: Any = env
        else:
            items: list[Any] = []
            for role, at in self.objects(ref)[1:]:
                child = self.find(at)
                if isinstance(child, str):
                    items.append(child)
                elif role.startswith("chunk"):
                    items += child["payload"]["items"]
            payload = env["payload"]
            out = {**{k: v for k, v in payload.items() if k != "chunks"}, "count": payload["chunks"]["count"],
                   "items": len(items), "digest": digest(items)}
        self.decoded[ref["sha256"]] = out
        return out

    def named(self, value: Any) -> Any:
        """VALUE with every generation reference replaced by the generation's number, every checkpoint reference by
        its decoded content."""
        if is_ref(value, "generation"):
            env = self.find(value)
            return env if isinstance(env, str) else f"generation {env['payload']['number']}"
        if is_ref(value, "index-checkpoint"):
            return self.checkpoint(value)
        if isinstance(value, dict):
            return {k: self.named(v) for k, v in value.items()}
        if isinstance(value, list):
            return [self.named(v) for v in value]
        return value

    def normal(self) -> Doc:
        """The whole image: plain files, the generations by number (a re-selected image holds two of one number),
        the control record, the fixture's other fields; "stray" = layout records no generation reaches (none, unless
        the corruption hit such a record: then their number is layout-dependent)."""
        generations = sorted(((env["payload"]["number"], digest(self.named(env["payload"])), sha)
                              for sha, env in self.layout.items() if env["kind"] == "generation"))
        for _, _, sha in generations:
            self.used.add(sha)
            for view in self.layout[sha]["payload"]["views"].values():
                if "checkpoint" in view:
                    self.objects(view["checkpoint"])
        files = {path: value for path, value in self.plain.items() if path != "CURRENT"}
        current = self.image.files.get("CURRENT")
        # A fan-out directory exists because a record lies in it: its name follows the record's.
        fanout = {path.rpartition("/")[0] for path in [*self.image.files, *self.lost]}
        special = {path: node for path, node in self.image.special.items()
                   if path not in fanout or node != {"kind": "directory"}}
        return {"files": files, "generations": [[n, d] for n, d, _ in generations],
                "current": None if current is None else self.named(json.loads(current)),
                "special": special, "acknowledgments": self.named(self.image.acknowledgments),
                "lost": sorted(self.lost.values()),
                "stray": None if self.lost else len(set(self.layout) - self.used)}

    def targets(self) -> dict[str, str]:
        """Logical identity → path of every layout-dependent record: its role + the generations that reach it (a
        chunk one layout shares between checkpoints and the other does not has no common identity)."""
        reach: dict[str, tuple[str, set[int]]] = {}
        generations = [(env["payload"]["number"], sha, env) for sha, env in self.layout.items()
                       if env["kind"] == "generation"]
        for number, sha, env in sorted(generations, key=lambda g: g[:2]):
            reach.setdefault(sha, ("generation", set()))[1].add(number)
            for index, view in env["payload"]["views"].items():
                if "checkpoint" in view:
                    for role, ref in self.objects(view["checkpoint"]):
                        reach.setdefault(ref["sha256"], (f"{index} {role}", set()))[1].add(number)
        return {f"{role} @ {sorted(numbers)}": f"records/{sha[:2]}/{sha[2:]}" for sha, (role, numbers) in reach.items()}


def corrupt(docs: dict[str, Doc], seed: int) -> dict[str, Doc]:
    """state-diff.py's seeded corruption applied to both images: same kind, same logical target, same byte."""
    rng = random.Random(seed)
    images = {side: sd.image_of(docs[side]) for side in SIDES}
    reach = {side: sd.live(images[side]) for side in SIDES}
    segments = {side: sorted((sha, env) for sha, env in reach[side].items()
                             if env["kind"] == "segment" and len(env["payload"]["items"]) >= 2) for side in SIDES}
    orders = {side: sd.attempt_orders(reach[side]) for side in SIDES}
    assert orders["ref"] == orders["cand"] and [s for s, _ in segments["ref"]] == [s for s, _ in segments["cand"]]
    kind = rng.choice([k for k in sd.KINDS if (k != "order" or orders["ref"]) and (k != "dup" or segments["ref"])])
    lost: dict[str, dict[str, str]] = {side: {} for side in SIDES}
    note = kind
    if kind in ("flip", "drop"):
        stores = {side: Store(images[side], {}) for side in SIDES}
        named = {side: stores[side].targets() for side in SIDES}
        plain = sorted(p for p in stores["ref"].plain if p.startswith("records/") and p in stores["cand"].plain)
        # Layout-dependent records are a few among hundreds: half the picks, evenly over their roles.
        roles: dict[str, list[str]] = {}
        for each in sorted(set(named["ref"]) & set(named["cand"])):
            roles.setdefault(next(role for role in ROLES if role in each), []).append(each)
        name = rng.choice(roles[rng.choice(sorted(roles))] if rng.random() < 0.5 else plain)
        paths = {side: named[side].get(name, name) for side in SIDES}
        data = {side: images[side].files[paths[side]] for side in SIDES}
        same = next((i for i, (a, b) in enumerate(zip(data["ref"], data["cand"], strict=False)) if a != b),
                    min(map(len, data.values())))
        at = rng.randrange(same)
        for side in SIDES:
            if kind == "drop":
                images[side].files.pop(paths[side])
            else:
                images[side].files[paths[side]] = data[side][:at] + bytes([data[side][at] ^ 1]) + data[side][at + 1:]
            if name in named[side]:
                lost[side][paths[side]] = name
        note = f"{kind} {name}" + (f" byte {at}" if kind == "flip" else "")
    elif kind in ("views", "counter"):
        generations = {side: images[side].selected()[1] for side in SIDES}
        index = rng.choice(sorted(generations["ref"]["views"]))
        for side in SIDES:
            payload = copy.deepcopy(generations[side])
            if kind == "views":
                payload["views"][index]["covered_operation"] = payload["last_operation"] + 1
            else:
                payload["last_operation"] += 1
            images[side].select(payload)
        note = f"{kind} {index}" if kind == "views" else kind
    elif kind == "order":
        sha, field, j = rng.choice(orders["ref"])
        for side in SIDES:
            payload = copy.deepcopy(reach[side][sha]["payload"])
            seq = payload[field]
            if field == "items":
                seq[j], seq[j + 1] = seq[j + 1], seq[j]
            else:
                seq[j]["object"], seq[j + 1]["object"] = seq[j + 1]["object"], seq[j]["object"]
            sd.relink(images[side], {sha: payload})
        note = f"order {sha[:12]} {field} {j}"
    else:
        sha, env = rng.choice(segments["ref"])
        j = rng.randrange(len(env["payload"]["items"]) - 1)
        for side in SIDES:
            payload = copy.deepcopy(env["payload"])
            payload["items"][j + 1] = copy.deepcopy(payload["items"][j])
            sd.relink(images[side], {sha: payload})
        note = f"dup {sha[:12]} {j}"
    return {side: {**docs[side], "files": encoded(images[side]), "corruption": note, "lost": lost[side]}
            for side in SIDES}


def built(driver: str, blind: str, seed: int, caps: dict[str, int], tail: int, chain: bool) -> Doc:
    """One side's valid image, also accepted by its blind tree's own reader (every index = the declarative fold)."""
    doc = sd.gen(seed, caps, driver, blind, tail, chain)
    sd.image_of(doc).validate()
    return doc


def cycles(driver: str, blind: str, doc: Doc) -> tuple[list[Doc], float]:
    start = time.monotonic()
    ctx = sd.hp.Ctx(blind)
    out: list[Doc] = []
    for name in sd.LISTS:
        with ctx.transport.Harness(Path(driver), timeout=7200.0).session("model") as session:
            conf = sd.config(ctx, doc["tail"], sd.CYCLE_IDS)
            session.send(conf).ok()
            image = sd.image_of(doc)
            nodes, bodies = image.nodes()
            step, reply = "import", session.send({"op": "import", "nodes": nodes,
                                                  "acknowledgments": image.acknowledgments}, bodies).header
            if reply.get("decision") == "ok":
                step, reply = "open", session.send({"op": "open"}).header
            if reply.get("decision") != "ok":
                out.append({"list": name, step: reply})
                break
            world = sd.bound_world(ctx, session, conf, image, reply["result"])
            header = session.send({"op": "batch", "commands": sd.commands(world, name, doc["recipe"], reply["result"],
                                                                          doc["seed"])}).header
            store = Store(sd.exported(session), doc.get("lost", {}))
            normal = store.normal()
            out.append({"list": name, "opened": store.named(reply), "tags": sd.result_tags(header),
                        "header": store.named(header), "after": {k: digest(v) for k, v in normal.items()}})
    return out, time.monotonic() - start


def difference(a: Any, b: Any, at: str = "") -> str:
    """The first place two JSON values differ."""
    if isinstance(a, dict) and isinstance(b, dict):
        for key in sorted(set(a) | set(b)):
            if key not in a or key not in b:
                return f"{at}/{key}: only in {'cand' if key not in a else 'ref'}"
            if a[key] != b[key]:
                return difference(a[key], b[key], f"{at}/{key}")
    if isinstance(a, list) and isinstance(b, list):
        for i, (x, y) in enumerate(zip(a, b, strict=False)):
            if x != y:
                return difference(x, y, f"{at}/{i}")
        return f"{at}: {len(a)} items | {len(b)} items"
    return f"{at}: {json.dumps(a)[:300]} | {json.dumps(b)[:300]}"


def classify(valid: bool, got: dict[str, list[Doc]]) -> tuple[str, str]:
    ref, cand = got["ref"], got["cand"]
    if ref != cand:
        return "differing", difference(ref, cand)
    opened = len(ref) == len(sd.LISTS) and all("tags" in line for line in ref)
    if not valid:
        return ("accepted", "") if opened else ("rejected", json.dumps({k: v for k, v in ref[-1].items() if k != "list"}))
    errors = [f"{line['list']}: {tag}" for line in ref for tag in line.get("tags", ["refused"])
              if tag == "refused" or tag.startswith(("error:", "batch:"))]
    return ("vacuous", errors[0]) if errors or not opened else ("accepted", "")


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ("ref", "ref_blind", "cand", "cand_blind"):
        parser.add_argument(name, type=lambda p: str(Path(p).resolve()))
    parser.add_argument("--valid", type=int, default=100)
    parser.add_argument("--top", type=int, default=512)
    parser.add_argument("--floor", type=int, default=sd.FLOOR)
    parser.add_argument("--workers", type=int, default=4, help="drivers at a time per side")
    parser.add_argument("--only", nargs="+", default=[])
    args = parser.parse_args(argv)
    drivers = {"ref": args.ref, "cand": args.cand}
    blinds = {"ref": args.ref_blind, "cand": args.cand_blind}
    for side in SIDES:
        sd.hp.identity(drivers[side], blinds[side])
    print(f"pd runner={sd.hp.sha(__file__)} ref={sd.hp.sha(args.ref)} cand={sd.hp.sha(args.cand)}", flush=True)
    sd.hp.Ctx(args.cand_blind)  # the parent mutates images with this tree's writer
    spawn = multiprocessing.get_context("spawn")
    pools = {side: ProcessPoolExecutor(args.workers, mp_context=spawn) for side in SIDES}
    tally = dict.fromkeys(("accepted", "rejected", "differing", "vacuous"), 0)
    coverage: Counter[str] = Counter()
    spent = dict.fromkeys(SIDES, 0.0)

    def on_both(fn: Any, *rest: Any, docs: dict[str, Doc] | None = None) -> dict[str, Any]:
        jobs = {side: pools[side].submit(fn, drivers[side], blinds[side], *rest, *([docs[side]] if docs else []))
                for side in SIDES}
        return {side: job.result() for side, job in jobs.items()}

    def one(i: int, plan: tuple[str, int, dict[str, int], int, bool]) -> list[tuple[str, str, dict[str, float]]]:
        name, seed, caps, tail, chain = plan
        try:
            while True:
                docs = on_both(built, seed, caps, tail, chain)
                most = max(len(doc["files"]) for doc in docs.values())
                if most <= sd.MAX_FILES:
                    break
                caps = {k: int(v * 0.95 * sd.MAX_FILES / most) for k, v in caps.items()}
        except Exception as failure:  # a driver that fails, or an image its own reader refuses = a finding
            print(f"pd image {name} class=differing not built: {failure!r}"[:900], flush=True)
            return [("", "differing", dict.fromkeys(SIDES, 0.0))]
        store = Store(sd.image_of(docs["cand"]), {})
        normal = {side: {**Store(sd.image_of(docs[side]), {}).normal(),
                         **{k: docs[side][k] for k in ("counts", "recipe")}} for side in SIDES}
        size = {side: len(docs[side]["files"]) for side in SIDES}
        coverage["checkpoint"] += any(env["kind"] == "index-checkpoint" for env in store.layout.values())
        out = []
        for label, pair in ((name, docs), (name + "-c", corrupt(docs, sd.SEED + 10_000 + i))):
            if args.only and label not in args.only:
                continue
            try:
                ran = on_both(cycles, docs=pair)
                verdict, why = classify(label == name, {side: ran[side][0] for side in SIDES})
            except Exception as failure:
                ran, verdict, why = dict.fromkeys(SIDES, ([], 0.0)), "differing", f"cycle failed: {failure!r}"[:900]
            if label == name and (normal["ref"] != normal["cand"] or normal["ref"]["stray"] != 0):
                verdict, why = "differing", "built image " + difference(normal["ref"], normal["cand"])
            note = f"caps={caps} tail={tail} files={size}" if label == name else pair["ref"]["corruption"]
            if label != name:
                coverage[note.split()[0] + ("@" if " @ " in note else "")] += 1
            print(f"pd image {label} class={verdict} {note} {why}".rstrip(), flush=True)
            out.append((digest([label, [pair[side]["files"] for side in SIDES]]), verdict,
                        {side: ran[side][1] for side in SIDES}))
        return out

    incomplete = 0
    plans = [(i, p) for i, p in enumerate(sd.plan(args.valid, args.top))
             if not args.only or {p[0], p[0] + "-c"} & set(args.only)]
    corpus = []
    with ThreadPoolExecutor(2 * args.workers) as threads:
        for rows in threads.map(lambda p: one(*p), plans):
            for image, verdict, took in rows:
                corpus.append(image)
                tally[verdict] += 1
                spent = {side: spent[side] + took[side] for side in SIDES}
    for pool in pools.values():
        pool.shutdown()
    if max(spent.values()) > sd.CAP_S:
        print(f"pd INCOMPLETE: cycle seconds {spent} past the {sd.CAP_S} s cap per driver")
        incomplete = 1
    print("pd coverage " + " ".join(f"{k}={n}" for k, n in sorted(coverage.items())))
    bad = tally["differing"] + tally["vacuous"] + (tally["accepted"] < args.floor) + incomplete
    print(f"pd images={sum(tally.values())} accepted={tally['accepted']} rejected={tally['rejected']} "
          f"differing={tally['differing']} vacuous={tally['vacuous']} floor={args.floor} incomplete={incomplete} "
          f"seconds=ref:{spent['ref']:.0f},cand:{spent['cand']:.0f} corpus={digest(corpus)[:16]} bad={bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
