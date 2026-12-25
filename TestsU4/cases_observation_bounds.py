"""E-A57..59: independently count complete observation frames and maximal parts."""

from __future__ import annotations

import copy
import random
from typing import Any

from TestsU4.cases_diagnostic import paused_reply, profile
from TestsU4.cases_driver import parse_frames
from TestsU4.crash_oracle import observation
from TestsU4.diagnostic import CAP, Transfer, normalized_observation
from TestsU4.image import Image, genesis_image
from TestsU4.model import State, summary
from TestsU4.oracle import FOUNDER, STORE_ID, canonical, id128, sha
from TestsU4.transport import Case, Harness, Reply, Session, SetupError, attachment, check, equal, frame

PAGE = {"op": "observe", "paged": True}
PLAIN = {"op": "observe"}
INIT = {"op": "init", "store_id": STORE_ID, "founder": FOUNDER}
MAX_CHUNK = 65536


def config(budget: int = CAP, *, epoch: bool = False) -> dict[str, Any]:
    result = profile(reply_bytes=1)
    result["observation_limits"]["bytes"] = budget
    if epoch:
        result["capture_mode"] = "epoch-paged"
    return result


def sample(values: list[bytes]) -> Image:
    image = genesis_image()
    for i, data in enumerate(values):
        image.files["tmp/.fvapi-tmp-" + id128(i)] = data
    return image


def verify(wire: Reply, image: Image) -> None:
    obs, bodies = observation(wire)
    model = obs["model"]
    inodes = {item["inode"]: bodies[item["data"]] for item in model["live"]["inodes"]}
    entries = {(b["parent"], b["name"]): b["inode"] for b in model["live"]["bindings"]}
    for path, data in image.files.items():
        node = model["root"]
        for name in path.split("/"):
            node = entries[node, name]
        equal(inodes[node], data, "live exact bytes at the original imported path")


def finished(s: Session, reply: Reply, budget: int, image: Image | None = None) -> Transfer:
    view = Transfer.from_reply(reply, s, byte_limit=budget)
    if view.totals["data"]:
        s.send(view.request("data", 1)).err("invalid")
        s.send({"op": "diagnostic-release", "transfer_id": view.ident, "ack": True}).err("invalid")
        view.page("data", 0, retry=True)
    view.collect(retry=False)
    for section, total in view.totals.items():
        end = view.page(section, total)
        equal(end["items"], [], "terminal page at total always fits")
    if image is not None:
        verify(view.observation()[0], image)
    return view


def initial(h: Harness, shrink: int) -> None:
    # With no events and only empty files the wrapper dominates every singleton.
    with h.session() as s:
        s.send(config()).ok()
        reply = s.send(PAGE)
        view = Transfer.from_reply(reply, s)
        equal((view.chunk, view.start["sequence"]), (MAX_CHUNK, 0), "initial maximal transfer without a Store")
        size = len(canonical(reply.header))
        view.release(ack=False)
    budget = size - shrink
    if shrink == 5:
        output = h.process(["run", "--backend", "model"], frame(config(budget)) + frame(PAGE), expected_rc=70)
        equal(parse_frames(output), [{"op": "configure", "decision": "ok", "result": {}, "blobs": []}],
              "not even a one-digit chunk fits; no partial descriptor")
        check("observation_limit" in h.evidence.invocations[-1]["stderr"], "real descriptor limit diagnostic")
        return
    with h.session() as s:
        s.send(config(budget)).ok()
        actual = s.send(PAGE)
        expected = copy.deepcopy(reply.header)
        expected["result"]["transfer"]["chunk_bytes"] = min(MAX_CHUNK, 10 ** (5 - shrink) - 1)
        equal(actual.header, expected, "largest printable positive chunk at exact complete descriptor size")
        equal(len(canonical(actual.header)), budget, "no V01 length/count charge")
        view = finished(s, actual, budget)
        view.observation()
        view.release()


def inline(h: Harness, stopped: bool) -> None:
    source = sample([b"\0\xff\x80" * 30123])
    with h.session() as s:
        s.send(config()).ok()
        source.import_into(s)
        control = trigger(s) if stopped else s.send(PLAIN)
        value, bodies = observation(control)
        charge = len(canonical(value)) + sum(map(len, bodies.values()))
        check(charge < len(canonical(control.header)) + sum(map(len, bodies.values())) < CAP,
              "the V15 owner charge is strictly less than the complete wrapper here")
        if stopped:
            resume(s, control)
    for budget in (charge, charge - 1):
        with h.session() as s:
            s.send(config(budget)).ok()
            source.import_into(s)
            reply = trigger(s) if stopped else s.send(PLAIN)
            if budget == charge:
                equal(reply.header, control.header, "inline at exact V15 charge, even when the complete wrapper is larger")
                equal(reply.bodies, bodies, "identical raw bytes")
            else:
                view = finished(s, reply, budget, source)
                rebuilt = paused_reply(reply, view) if stopped else view.observation()[0]
                equal(normalize(rebuilt), normalize(control), "first over-budget byte selects paging, preserving the complete logical observation")
                equal(view.chunk, MAX_CHUNK, "complete image need not fit at once; old maximum chunk still fits")
                if not stopped:
                    view.release()
            if stopped:
                resume(s, reply)


def normalize(reply: Reply) -> Any:
    obs, bodies = observation(reply)
    return normalized_observation(Reply({"op": "observe", "decision": "ok", "result": obs, "blobs": reply.header["blobs"]}, bodies))


def trigger(s: Session) -> Reply:
    s.send({"op": "cut", "hook": "before.open_root", "occurrence": 1}).ok()
    stopped = s.send({"op": "open"})
    equal(stopped.header["stopped"]["hook"], "before.open_root", "real initial cut")
    return stopped


def resume(s: Session, reply: Reply) -> None:
    resumed = s.send({"op": "continue", "stop_id": 1}).ok()
    equal(resumed, {"stop_id": 1, "pending": {"op": "open", "accepted": []},
                    "response": {"decision": "ok", "result": summary(State())}}, "one real open, one normal nested result")
    if "transfer" in reply.header["observation"]:
        ident = reply.header["observation"]["transfer"]["id"]
        s.send({"op": "diagnostic-release", "transfer_id": ident, "ack": False}).err("invalid")
    s.send({"op": "close"}).ok()


def stopped_cap(h: Harness, delta: int) -> None:
    # The importer changes no event identities. Resize one unique file, allowing
    # for the changed decimal width in both occurrences of its attachment metadata.
    control_size = MAX_CHUNK + 1
    with h.session() as s:
        s.send(config()).ok()
        sample([b"a" * control_size]).import_into(s)
        control = trigger(s)
        obs, bodies = observation(control)
        equal(sum(len(b) == control_size for b in bodies.values()), 1, "one distinct attached file to resize")
        size = len(canonical(control.header)) + sum(map(len, bodies.values()))
        amount = CAP + delta - size + control_size - 2 * (8 - len(str(control_size)))
        equal(len(str(amount)), 8, "exact decimal width on the boundary")
        check(len(canonical(obs)) + sum(map(len, bodies.values())) - control_size + amount + 3 < CAP,
              "the inner observation itself still fits on both sides")
        resume(s, control)
    source = sample([b"a" * amount])
    with h.session() as s:
        s.send(config()).ok()
        source.import_into(s)
        actual = trigger(s)
        if delta:
            view = finished(s, actual, CAP, source)
            equal(view.chunk, MAX_CHUNK, "one oversized stopped reply uses compact control and bounded full-size parts")
            paused_reply(actual, view)
        else:
            verify(actual, source)
            equal(len(canonical(actual.header)) + sum(map(len, actual.bodies.values())), CAP, "V16 complete header + raw exactly 16 MiB")
        resume(s, actual)


def count_cap(h: Harness, over: bool) -> None:
    # V08 limits *regular* input attachments to 1024. A symlink node has no
    # attachment on input, yet its V15 inode image needs its own exact target.
    source = sample([f"unselected {i}".encode() for i in range(1021)])
    target = "synthetic-nonempty-target"
    if over:
        source.special["tmp/.fvapi-tmp-" + id128(1025)] = {"kind": "symlink", "target": target}
    with h.session() as s:
        s.send(config()).ok()
        source.import_into(s)
        actual = s.send(PLAIN)
        if over:
            view = finished(s, actual, CAP, source)
            rebuilt = view.observation()[0]
            check(target.encode() in rebuilt.bodies.values(), "all 1025 distinct file contents are present")
            equal(view.chunk, MAX_CHUNK, "attachment excess is not a data-part size problem")
            view.release()
        else:
            verify(actual, source)
            equal(len(actual.bodies), 1024, "exact inline count bound")


def single_part(size: int, offset: int, position: int, total: int) -> int:
    # The labels/digests have fixed wire widths; count actual numbers and the conditional next_position.
    item = {"data": id128(1), "file": id128(2), "offset": offset}
    result = {"items": [item], "position": position, "section": "data", "total": total, "transfer_id": id128(3)}
    if position + 1 < total:
        result["next_position"] = position + 1
    meta = {"id": item["data"], "bytes": size, "sha256": "0" * 64}
    header = {"op": "diagnostic-page", "blobs": [meta], "decision": "ok", "result": result}
    return len(canonical(header)) + size


def worst_part(lengths: list[int], chunk: int) -> int:
    total = sum(max(1, (n + chunk - 1) // chunk) for n in lengths)
    maximum = 0
    position = 0
    for length in lengths:
        for offset in range(0, max(1, length), chunk):
            maximum = max(maximum, single_part(min(length - offset, chunk), offset, position, total))
            position += 1
    equal(position, total, "exact inventory includes one zero-length part per empty file")
    return maximum


def maximal(lengths: list[int], budget: int) -> int:
    check(max(lengths) > MAX_CHUNK, "a full-size part exists for every legal choice")
    # All control and non-data items fit with slack here (zero retained events).
    # Every larger size already fails the shortest possible full singleton.
    high = min(MAX_CHUNK, budget - single_part(0, 0, 0, 1))
    return next(size for size in range(high, 0, -1) if worst_part(lengths, size) <= budget)


def blocks() -> Image:
    rng = random.Random(0xEA58)
    return sample([rng.randbytes(n) for n in (1, 55, 56, 63, 64, 65, 127, 128, 129, 65535, 65536, 65537, 131073)])


def chunks(h: Harness, boundary: str) -> None:
    image = blocks()
    with h.session() as s:
        s.send(config()).ok()
        image.import_into(s)
        inline_control = s.send(PLAIN)
        verify(inline_control, image)
        reference = finished(s, s.send(PAGE), CAP, image)
        equal(reference.chunk, MAX_CHUNK, "65536 fits on this actual source")
        equal(reference.totals["events"], 0, "no retained event term in the isolated page-size experiment")
        lengths = [item["bytes"] for item in reference.items["files"]]
        threshold = worst_part(lengths, MAX_CHUNK)
        reference.release()
    budget = {"equal": threshold, "below": threshold - 1, "small": 8192}[boundary]
    with h.session() as s:
        s.send(config(budget)).ok()
        image.import_into(s)
        reply = s.send(PAGE)
        equal(s.send(PAGE).header, reply.header, "same start including count, source and chosen size")
        view = finished(s, reply, budget, image)
        rebuilt = view.observation()[0]
        equal(normalize(rebuilt), normalize(inline_control), "all live, stable, pending and empty images reassemble")
        actual_lengths = [item["bytes"] for item in view.items["files"]]
        equal(view.chunk, maximal(actual_lengths, budget), "largest viable exact singleton, never reduced for scratch or worst-case labels")
        equal(view.totals["data"], sum(max(1, (n + view.chunk - 1) // view.chunk) for n in actual_lengths), "exact initial part count")
        if boundary == "equal":
            equal(view.chunk, MAX_CHUNK, "largest full chunk fits at exact singleton cost")
        else:
            check(0 < view.chunk < MAX_CHUNK, "one genuine excess lowers the fixed chunk before advertisement")
        view.release()


def admissible_init(h: Harness, budget: int) -> bool:
    # Derive only the owner-defined retained epoch term by an independent
    # operation *without* any observation. It has the same deterministic events.
    try:
        with h.session() as s:
            s.send(config(budget, epoch=True)).ok()
            equal(s.send(INIT).ok(), summary(State()), "one complete initialization")
    except SetupError:
        failure = h.evidence.invocations[-1]
        equal(failure["rc"], 70, "insufficient epoch budget is diagnostic failure")
        check("observation_limit" in failure["stderr"], "retained event limit, not an arbitrary crash")
        expected = frame({"op": "configure", "decision": "ok", "result": {}})
        equal((failure["stdout_bytes"], failure["stdout_sha256"]), (len(expected), sha(expected)), "no partial initialization reply")
        return False
    return True


def epoch_term(h: Harness) -> None:
    with h.session() as s:
        s.send(config(epoch=True)).ok()
        s.send(INIT).ok()
        reply = s.send(PLAIN)
        view = finished(s, reply, CAP)
        initial = view.observation()[0]
        check(len(initial.ok()["events"]) > 0, "nonempty fixed retained epoch")
        view.release()
    low, high = 1, CAP
    while low < high:
        mid = (low + high) // 2
        if admissible_init(h, mid):
            high = mid
        else:
            low = mid + 1
    check(low > 1 and not admissible_init(h, low - 1) and admissible_init(h, low), "adjacent isolated event charge")
    cost = len(canonical(view.start))
    lengths = [item["bytes"] for item in view.items["files"]]
    check(max(lengths) < 9999 and low > worst_part(lengths, 9999) and low > len(canonical(reply.header)),
          "descriptor plus retained epoch binds here, not any page or complete wrapper")
    for delta, expected in ((0, 65536), (-1, 9999)):
        budget = low + cost + delta
        with h.session() as s:
            s.send(config(budget, epoch=True)).ok()
            s.send(INIT).ok()
            actual = finished(s, s.send(PLAIN), budget)
            equal(actual.chunk, expected, "retained epoch plus printed descriptor exactly at/one below five digits")
            equal(normalize(actual.observation()[0]), normalize(initial), "page contents do not depend on available scratch")
            actual.release()


def compact_start(h: Harness) -> None:
    # Stop on the first store call, before its return, so the event epoch is
    # smaller than the compact wrapper. The hardest bound here is the wrapper.
    with h.session() as s:
        s.send(config()).ok()
        s.send(INIT).ok()
        first = s.send(PLAIN).ok()["events"][0]
        equal(first["kind"], "call_before", "initial observation exposes a first real call")
        cut = {"op": "cut", "hook": "before." + first["call"], "occurrence": 1, "role": first["role"]}
    with h.session() as s:
        s.send(config(epoch=True)).ok()
        s.send(cut).ok()
        control = s.send(INIT)
        view = finished(s, control, CAP)
        equal(view.items["events"], [first], "one pending call, no invented after")
        equal(view.chunk, MAX_CHUNK, "no large file forces a smaller chunk")
        budget = len(canonical(control.header))
        view.release()
    for delta, expected in ((0, 65536), (-1, 9999)):
        with h.session() as s:
            s.send(config(budget + delta, epoch=True)).ok()
            s.send(cut).ok()
            actual = s.send(INIT)
            view = finished(s, actual, budget + delta)
            equal(view.chunk, expected, "complete compact stopped frame counts every control member")
            equal(len(canonical(actual.header)), budget + delta, "largest printable chunk, stopped descriptor")
            equal(view.items["events"], [first], "unchanged identity through constrained capture")
            view.release()
    inputs = frame(config(budget - 5, epoch=True)) + frame(cut) + frame(INIT)
    raw = h.process(["run", "--backend", "model"], inputs, expected_rc=70)
    equal([r["op"] for r in parse_frames(raw)], ["configure", "cut"], "no possible stopped descriptor means no partial control")
    check("observation_limit" in h.evidence.invocations[-1]["stderr"], "stopped descriptor refusal identity")


def held(h: Harness, field: str) -> None:
    with h.session() as s:
        s.send(config(epoch=True)).ok()
        s.send(INIT).ok()
        view = finished(s, s.send(PLAIN), CAP)
        snapshot = view.observation()[0]
        obs = snapshot.ok()
        bound = len(obs["events"]) if field == "events" else len(obs["model"]["files"]) + len(obs["model"]["directories"])
        check(bound > 1, "adjacent valid V11 limits exist")
        view.release()
    exact = config(epoch=True)
    exact["observation_limits"][field] = bound
    with h.session() as s:
        s.send(exact).ok()
        s.send(INIT).ok()
        paired = finished(s, s.send(PLAIN), CAP)
        equal(normalize(paired.observation()[0]), normalize(snapshot), "exact whole-epoch/window count fits")
        paired.release()
    exact["observation_limits"][field] = bound - 1
    raw = h.process(["run", "--backend", "model"], frame(exact) + frame(INIT) + frame(PLAIN), expected_rc=70)
    replies = parse_frames(raw)
    check([r["op"] for r in replies] in (["configure"], ["configure", "init"]), "no truncated success at one fewer retained item")
    check("observation_limit" in h.evidence.invocations[-1]["stderr"], "whole retained limit before observation")


def interrupted(h: Harness) -> None:
    image = blocks()
    with h.session() as s:
        s.send(config(8192)).ok()
        image.import_into(s)
        old = Transfer.from_reply(s.send(PAGE), s, byte_limit=8192)
        while old.frontiers["files"] < old.totals["files"]:
            old.page("files", old.frontiers["files"])
        large = next(item for item in old.items["files"] if item["bytes"] > old.chunk)
        while not any(item["file"] == large["id"] for item in old.items["data"]):
            check(old.frontiers["data"] < old.totals["data"], "a declared multi-part file must have actual data")
            old.page("data", old.frontiers["data"])
        seen = [old.parts[i] for i, part in enumerate(old.items["data"]) if part["file"] == large["id"]]
        check(0 < sum(map(len, seen)) < large["bytes"], "only a strict prefix of a declared whole file has arrived")
        s.send({"op": "diagnostic-release", "transfer_id": old.ident, "ack": True}).err("invalid")
        old.release(ack=False)
        fresh = Transfer.from_reply(s.send(PAGE), s, byte_limit=8192)
        check(fresh.ident != old.ident, "an aborted partial digest is not a resumable artifact")
        s.send(fresh.request("data", old.frontiers["data"])).err("invalid")
        s.send(old.request("data", old.frontiers["data"])).err("invalid")
        fresh.collect(retry=False)
        verify(fresh.observation()[0], image)
        fresh.release()


def compact_width(wire: Reply) -> tuple[int, int, int]:
    # Reassembly can use a different whole-file ID for each occurrence. V15
    # may intern exact bytes. Every substituted ID has the same 32-byte width;
    # only the inner and outer copies of the metadata array can shrink.
    unique = dict.fromkeys(wire.bodies.values())
    minimal = [attachment(id128(i), data) for i, data in enumerate(unique, 1)]
    saving = len(canonical(wire.header["blobs"])) - len(canonical(minimal))
    inner = len(canonical(wire.ok())) - saving
    wrapper = {"op": "observe", "decision": "ok", "blobs": minimal, "result": {}}
    return len(unique), inner + sum(map(len, unique)), len(canonical(wrapper)) - 2 + inner


def metadata_only(h: Harness) -> None:
    from TestsU4.cases_source_envelope import command, descriptor
    from TestsU4.oracle import blob, envelope

    # E-A57: V01 counts the outer blobs array a second time. Many tiny
    # alternating exact contents, a real retained event epoch and three
    # pending directory versions isolate this check without a large body.
    cfg = profile()
    cfg["filesystem"] = "link-unlink"
    cfg["entropy"]["instances"] = [{"bytes": id128(80000 + i)} for i in range(1024)]
    data = b"one descriptor"
    p = descriptor(blob(data), blob(data))

    def publish(s: Session) -> Reply:
        s.stage(data)
        s.stage(canonical(envelope("challenge", p)), "challenge")
        return s.send({"op": "batch", "commands": [command(p)]})

    # Determine only the physical shard to populate from an ordinary control.
    with h.session() as s:
        s.send(cfg).ok()
        genesis_image().import_into(s)
        s.send({"op": "open"}).ok()
        equal(publish(s).ok()["snapshot"], summary(State(operation=1, generation=1)), "control publishes one descriptor")
        selected = Image.from_export(s.send({"op": "export"})).validate()
        equal(selected["effects"][0]["descriptor"], command(p)["record"], "control authority and exact descriptor")
        shard = selected["control"]["generation"]["sha256"][:2]
        s.send({"op": "close"}).ok()

    image = genesis_image()
    for i in range(6593):
        image.special[f"records/{shard}/{i:062x}"] = {"kind": "symlink", "target": f"q{i % 960}"}
    with h.session() as s:
        s.send(cfg).ok()
        image.import_into(s)
        # S04: 64 recoverable EINTRs and the 65th real successful read-open.
        script = [{"call": "read_file", "role": "object_final", "occurrence": 1 + 65 * i, "result": {"eintr": 64}}
                  for i in range(326)]
        s.send({"op": "faults", "script": script}).ok()
        for _ in script:
            equal(s.send({"op": "open"}).ok(), summary(State()), "unchanged selected root")
            s.send({"op": "close"}).ok()
        s.send({"op": "open"}).ok()
        before = s.send(PLAIN)
        observation(before)
        check(len(canonical(before.header)) <= CAP, "a complete inline header still fits before publication")
        del before
        s.send({"op": "cut", "hook": "after.unlink_temp", "role": "generation_temp", "occurrence": 1}).ok()
        pause = publish(s)
        Transfer.from_reply(pause, s).release(ack=False)
        view = Transfer.from_reply(s.send(PLAIN), s)
        equal(view.start["stop_id"], pause.header["stopped"]["stop_id"], "same real pause, now an ordinary observe")
        view.collect(retry=False)
        width = compact_width(view.observation()[0])
        s.measurements["V15_minimal"] = {"attachments": width[0], "inner_plus_raw": width[1], "outer_header": width[2]}
        check(width[0] <= 1024 and width[1] <= CAP < width[2],
              "even exact-byte interning leaves only V01 header bytes over cap; ordinary observe must page")
        view.release()


def cases() -> list[Case]:
    source = "E-A57/E-A59/E-A24b/E-A25b"
    return [*[Case(f"A59-empty-wrapper-minus-{shrink}", "T5", source,
                   lambda h, d=shrink: initial(h, d)) for shrink in range(6)],
            *[Case(f"A57-inline-{kind}", "T5", source + "/V15/V16",
                   lambda h, k=kind: inline(h, k == "stop")) for kind in ("observe", "stop")],
            *[Case(f"A57-count-{1024 + int(over)}", "T5", source + "/V01",
                   lambda h, o=over: count_cap(h, o), slow=True) for over in (False, True)],
            *[Case(f"A57-stop-frame-plus-{delta}", "T5", source + "/V01/V16",
                   lambda h, d=delta: stopped_cap(h, d), slow=True) for delta in (0, 1)],
            *[Case(f"A59-parts-{boundary}-seed-ea58", "T5", source + "/E-A58",
                   lambda h, b=boundary: chunks(h, b)) for boundary in ("equal", "below", "small")],
            *[Case(f"A59-held-{field}", "T5", source, lambda h, f=field: held(h, f)) for field in ("events", "windows")],
            Case("A57-ordinary-header-only", "T5", source + "/V01/V15", metadata_only, slow=True),
            Case("A58-incomplete-whole-file", "T5", source + "/E-A58", interrupted),
            Case("A59-retained-epoch", "T5", source, epoch_term),
            Case("A59-compact-stop-wrapper", "T5", source + "/V16", compact_start)]


def oracle_controls() -> None:
    raw = b"x\xff"
    metadata = [attachment(id128(i), raw) for i in (1, 2)]
    def synthetic(m: list[dict[str, Any]]) -> Reply:
        return Reply({"op": "observe", "decision": "ok", "result": {"attachments": m}, "blobs": m},
                     {item["id"]: raw for item in m})
    single = synthetic(metadata[:1])
    equal(compact_width(synthetic(metadata)), (1, len(canonical(single.ok())) + len(raw), len(canonical(single.header))),
          "equal bytes shrink both V01 and inner metadata; the caller's raw-byte charge counts the content once")
    lengths = [0, 55, 56, 63, 64, 65, 65536, 131073]
    bound = worst_part(lengths, MAX_CHUNK)
    equal(maximal(lengths, bound), MAX_CHUNK, "exact singleton header plus raw bytes fits")
    check(maximal(lengths, bound - 1) < MAX_CHUNK, "one byte below the real singleton lowers the chosen size")
    check(single_part(64, 0, 0, 2) > single_part(64, 0, 0, 1), "non-final position has next_position")
    check(single_part(64, 10, 10, 12) > single_part(64, 9, 9, 12), "decimal carry in offset and position")
    equal(blocks().files, blocks().files, "generated exact-byte corpus seed is stable")
