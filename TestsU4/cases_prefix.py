"""E-A39 row-prefix uniqueness, real tail checkpoints, pinned views and startup refusal."""

from __future__ import annotations

from typing import Any

from TestsU4.cases_diagnostic import profile
from TestsU4.cases_domains import rejected
from TestsU4.crash_oracle import count, observation
from TestsU4.diagnostic import export, normalized_observation
from TestsU4.image import Image, Refusal
from TestsU4.model import World, summary
from TestsU4.oracle import FOUNDER, canonical, codec_record, decode_canonical, id128, sha
from TestsU4.prefix_fixture import miss_prefix_image
from TestsU4.transport import Case, Harness, check, equal

KEYS = {"spec_id": "prefix"}


def open_item(row: dict[str, Any], keys: dict[str, str]) -> dict[str, Any]:
    return {"caller_id": row["payload"]["caller_id"], "keys": keys, "id": row["payload"]["id"], "record": row["record"]}


def open_page(w: World, pin: str, keys: dict[str, str], expected: list[dict[str, Any]], *, caller: str = FOUNDER,
              snapshot: dict[str, Any] | None = None) -> None:
    result = w.page(pin, "open-miss", caller=caller, filter={"keys": keys})
    equal(result["items"], expected, "pinned caller/complete-key open binding is exact")
    equal(result["total"], len(expected), "open binding cardinality never hides a second row")
    if snapshot is not None:
        equal(result["snapshot"], snapshot, "open query uses its retained authority prefix, not latest state")


def check_checkpoint(w: World, image: Image, covered: int) -> list[dict[str, Any]]:
    verified = image.validate()
    equal(verified["effects"], w.effect_records, "selected bytes retain every independently submitted serial effect")
    prefix = w.effect_records[:covered]
    for index, view in verified["generation"]["views"].items():
        equal(view["covered_operation"], covered, "tail profile forces the actual complete-prefix checkpoint")
        check("checkpoint" in view, "checkpoint exists as a selected immutable record, not a summary flag")
        checkpoint = image.record(view["checkpoint"])
        equal(checkpoint["source"]["operation"], covered, "checkpoint source operation is exact")
        equal(image.stream(checkpoint["source"]["authority"], {"name": "authority"}), prefix, "checkpoint source names the exact independent authority prefix")
        members = image.stream(checkpoint["chunks"], {"name": "checkpoint", "index": index})
        equal(members, image.fold(prefix)[index], "checkpoint keys/members equal the complete unique prefix fold")
        suffix = w.effect_records[covered:]
        equal((view["tail_count"], view["tail_bytes"]), (len(suffix), sum(len(canonical(effect)) for effect in suffix)), "suffix is retained once with exact bytes")
    view = verified["generation"]["views"]["open-miss"]
    checkpoint = image.record(view["checkpoint"])
    return image.stream(checkpoint["chunks"], {"name": "checkpoint", "index": "open-miss"})


def coalesce_checkpoint(h: Harness) -> None:
    with h.session() as session:
        w = World(session, configuration=profile(tail_operations=1))
        first = w.batch([w.miss(KEYS)])[0]["result"]["row"]
        old_snapshot = summary(w.state)
        pin = w.pin()
        old_image, _ = export(session)
        second = w.batch([w.miss(KEYS)])[0]["result"]["row"]
        equal((second["payload"]["id"], second["payload"]["revision"], second["payload"]["count"]),
              (first["payload"]["id"], 2, 2), "same-key miss coalesces into A, never creates B")
        equal(second["payload"]["origin"], first["payload"]["origin"], "coalescing retains immutable origin")
        closed = w.batch([w.update(first["payload"]["id"], action="decline", state="declined", reason="closed")])[0]["result"]["row"]
        equal((closed["payload"]["revision"], closed["payload"]["count"]), (3, 2), "close preserves coalesced count and advances only A")
        image, _ = export(session)
        equal(check_checkpoint(w, image, 2), [open_item(second, KEYS)], "covered prefix has one A rev2 binding, even after A closes in its tail")
        equal(len(image.validate()["projection"]["rows"]), 1, "entire history retains only one row origin")
        equal((w.state.operation, w.state.request, w.state.answer, w.state.change, w.oracle.position), (3, 3, 2, 3, 3), "coalescing consumes only the second answer id")
        open_page(w, pin, KEYS, [open_item(first, KEYS)], snapshot=old_snapshot)
        equal(w.object(pin, first["record"]), old_image.read(first["record"]), "pinned earlier revision bytes survive checkpoint + close")
        fresh = w.pin()
        open_page(w, fresh, KEYS, [])
        session.send({"op": "release", "pin": fresh}).ok()
        all_bytes, _ = export(session, include_unselected=True)
        for path, data in old_image.files.items():
            if path != "CURRENT":
                equal(all_bytes.files.get(path), data, "checkpoint never rewrites/deletes earlier immutable selected bytes")
        session.send({"op": "release", "pin": pin}).ok()
        w.close()
        equal(session.send({"op": "open"}).ok(), summary(w.state), "real startup accepts the checkpointed valid prefix history")
        w.close()


def fresh_after_close(h: Harness) -> None:
    with h.session() as session:
        w = World(session, configuration=profile(tail_operations=1))
        first = w.batch([w.miss(KEYS)])[0]["result"]["row"]
        snapshot = summary(w.state)
        pin = w.pin()
        w.batch([w.update(first["payload"]["id"], action="decline", state="declined", reason="closed")])
        second = w.batch([w.miss(KEYS)])[0]["result"]["row"]
        check(second["payload"]["id"] != first["payload"]["id"], "same-key miss after close creates fresh B")
        equal((second["payload"]["revision"], second["payload"]["count"]), (1, 1), "fresh B never inherits A's revision/count")
        check(second["payload"]["origin"] != first["payload"]["origin"], "fresh B has its own original request facts")
        image, _ = export(session)
        equal(check_checkpoint(w, image, 2), [], "A-closed prefix has an empty open-miss checkpoint")
        open_page(w, pin, KEYS, [open_item(first, KEYS)], snapshot=snapshot)
        fresh = w.pin()
        open_page(w, fresh, KEYS, [open_item(second, KEYS)])
        session.send({"op": "release", "pin": fresh}).ok()
        session.send({"op": "release", "pin": pin}).ok()
        w.validate_reads()
        w.close()


def distinct_callers(h: Harness) -> None:
    with h.session() as session:
        w = World(session, configuration=profile(tail_operations=1))
        first = w.batch([w.miss(KEYS)])[0]["result"]["row"]
        old_snapshot = summary(w.state)
        pin = w.pin()
        other = w.batch([w.miss(KEYS, caller="another-caller")])[0]["result"]["row"]
        check(other["payload"]["id"] != first["payload"]["id"], "distinct callers own distinct complete-key bindings")
        image, _ = export(session)
        equal(len(check_checkpoint(w, image, 2)), 2, "checkpoint retains both caller bindings rather than filtering one")
        open_page(w, pin, KEYS, [open_item(first, KEYS)], snapshot=old_snapshot)
        open_page(w, pin, KEYS, [], caller="another-caller", snapshot=old_snapshot)
        fresh = w.pin()
        open_page(w, fresh, KEYS, [open_item(first, KEYS)])
        open_page(w, fresh, KEYS, [open_item(other, KEYS)], caller="another-caller")
        session.send({"op": "release", "pin": fresh}).ok()
        session.send({"op": "release", "pin": pin}).ok()
        w.validate_reads()
        w.close()


def distinct_keys(h: Harness) -> None:
    values = {"spec_id": "prefix", "artifact_sha256": "a" * 64, "statement_digest": "sd1:" + "b" * 64}
    keys = [{key: value for index, (key, value) in enumerate(values.items()) if mask & (1 << index)} for mask in range(1, 8)]
    with h.session() as session:
        w = World(session, configuration=profile(tail_operations=1))
        rows = [w.batch([w.miss(keys[0])])[0]["result"]["row"]]
        old_snapshot = summary(w.state)
        pin = w.pin()
        for query in keys[1:]:
            rows.append(w.batch([w.miss(query)])[0]["result"]["row"])
        equal(len({row["payload"]["id"] for row in rows}), 7, "every optional-key presence tuple remains a distinct binding")
        image, _ = export(session)
        equal(len(check_checkpoint(w, image, 6)), 6, "checkpoint keeps every distinct complete tuple in its exact prefix")
        open_page(w, pin, keys[0], [open_item(rows[0], keys[0])], snapshot=old_snapshot)
        open_page(w, pin, keys[-1], [], snapshot=old_snapshot)
        fresh = w.pin()
        for query, row in zip(keys, rows, strict=True):
            open_page(w, fresh, query, [open_item(row, query)])
        session.send({"op": "release", "pin": fresh}).ok()
        session.send({"op": "release", "pin": pin}).ok()
        w.validate_reads()
        w.close()


def reopen(h: Harness, state: str) -> None:
    with h.session() as session:
        w = World(session, configuration=profile(tail_operations=1))
        first = w.batch([w.miss(KEYS)])[0]["result"]["row"]
        row_id = first["payload"]["id"]
        old_snapshot = summary(w.state)
        pin = w.pin()
        w.batch([w.update(row_id, action="decline", state="declined", reason="closed")])
        positive = w.batch([w.update(row_id, action="claim", state=state)])[0]["result"]["row"]
        equal((positive["payload"]["id"], positive["payload"]["count"], positive["payload"]["origin"]),
              (row_id, 1, first["payload"]["origin"]), "E-A18 isolated reopen stays legal under structural allow-all")
        w.batch([w.update(row_id, action="decline", state="declined", reason="closed again")])
        second = w.batch([w.miss(KEYS)])[0]["result"]["row"]
        rejected(w, w.update(row_id, action="claim", state=state), "invalid")
        coalesced = w.batch([w.miss(KEYS)])[0]["result"]["row"]
        equal((coalesced["payload"]["id"], coalesced["payload"]["count"]), (second["payload"]["id"], 2), "collision refusal leaves B's live binding intact")
        w.batch([w.update(second["payload"]["id"], action="decline", state="declined", reason="B closed")])
        closed_image, _ = export(session)
        equal(closed_image.validate()["projection"]["open-miss"], [], "several historical closed origins with the same keys remain valid")
        final = w.batch([w.update(row_id, action="claim", state=state)])[0]["result"]["row"]
        image, _ = export(session)
        equal(check_checkpoint(w, image, 8), [open_item(final, KEYS)], "reopen after B closes establishes exactly A's unique live prefix binding")
        open_page(w, pin, KEYS, [open_item(first, KEYS)], snapshot=old_snapshot)
        session.send({"op": "release", "pin": pin}).ok()
        w.validate_reads()
        w.close()


def staged_prefix(h: Harness) -> None:
    with h.session() as session:
        w = World(session, configuration=profile(tail_operations=1))
        pin = w.pin()
        first = w.miss(KEYS)
        second = w.miss(KEYS, basis={"store_id": w.state.store_id, "generation": 1, "operation": 1, "decision_operation": 1, "catalog_revision": 0})
        close = w.update(id128(1), action="decline", state="declined", expected_revision=2, reason="closed inside batch")
        results = w.batch([first, second, close])
        rows = [result["result"]["row"] for result in results]
        equal([row["payload"]["id"] for row in rows], [id128(1)] * 3, "every staged prefix uses the same unique row A")
        equal([(row["payload"]["revision"], row["payload"]["count"]) for row in rows], [(1, 1), (2, 2), (3, 2)], "staged serial results preserve each exact prefix")
        image, _ = export(session)
        equal(check_checkpoint(w, image, 3), [], "one real batch checkpoints all three valid row prefixes")
        equal(w.state.generation, 1, "staged prefix checks do not invent generations")
        open_page(w, pin, KEYS, [])
        session.send({"op": "release", "pin": pin}).ok()
        w.close()


def imported_prefix(h: Harness) -> None:
    for illegal in (False, True):
        with h.session() as session:
            session.send(profile(tail_operations=1024)).ok()
            image, _, final = miss_prefix_image(illegal=illegal)
            image.import_into(session)
            before = session.send({"op": "observe"})
            if illegal:
                session.send({"op": "open"}).err("corrupt", stage="graph")
                after = session.send({"op": "observe"})
                old, _ = observation(before)
                new, _ = observation(after)
                check(count(new, "read") > count(old, "read"), "negative fixture reaches real startup byte reads")
                mutating = {"mkdir", "create_file", "write", "publish_rename", "publish_link", "unlink_temp", "replace_current"}
                check(not any(event["kind"] == "call_before" and event["seq"] > old["sequence"] and event.get("call") in mutating for event in new["events"]), "refused prefix neither repairs nor republishes an index/root")
                equal(normalized_observation(after)["model"]["live"], normalized_observation(before)["model"]["live"], "refused startup preserves all imported namespace bytes")
            else:
                opened = session.send({"op": "open"}).ok()
                equal((opened["generation"], opened["last_operation"], opened["last_request"], opened["last_answer"], opened["last_change_seq"]),
                      (3, 3, 3, 2, 3), "paired legal canonical history is a positive real-startup control")
                pin = id128(880001)
                session.send({"op": "pin", "pin": pin}).ok()
                result = session.send({"op": "page", "pin": pin, "collection": "open-miss", "caller": FOUNDER,
                                       "filter": {"keys": KEYS}, "limit": 1000, "byte_budget": 1048576}).ok()
                equal(result["items"], [final], "legal closed-A/new-B fixture has its exact unique final binding")
                session.send({"op": "release", "pin": pin}).ok()
                exported, _ = export(session)
                equal(exported.closure(), image.closure(), "startup preserves every exact canonical selected byte")
                session.send({"op": "close"}).ok()


def cases() -> list[Case]:
    return [Case("I2-prefix-miss-coalesce-close-checkpoint-held-pin", "T3", "E-A39/C03/P21–P23/C22", coalesce_checkpoint),
            Case("I2-prefix-closed-origin-fresh-same-key", "T3", "E-A39/C03/C05", fresh_after_close),
            Case("I2-prefix-distinct-callers", "T3", "E-A39/P22", distinct_callers),
            Case("I2-prefix-complete-optional-key-tuples", "T3", "E-A39/P22", distinct_keys),
            *[Case(f"I2-prefix-E-A18-isolated-reopen-{state}", "T3", "E-A39/E-A18/C05", lambda h, s=state: reopen(h, s)) for state in ("queued", "being_proved")],
            Case("I2-prefix-staged-coalesce-close-one-batch", "T3", "E-A39/C21/P23", staged_prefix),
            Case("R-prefix-double-open-unique-final-canonical-corrupt-graph", "T4", "E-A39/P04/P23/Startup", imported_prefix)]


def oracle_controls() -> None:
    equal(Image().fold([])["open-miss"], [], "empty authority prefix is valid and has no open binding")
    fields = {"spec_id": "prefix", "artifact_sha256": "a" * 64, "statement_digest": "sd1:" + "b" * 64}
    for mask in range(1, 8):
        keys = {key: value for index, (key, value) in enumerate(fields.items()) if mask & (1 << index)}
        different = {**keys, "spec_id": "different-prefix"}
        for caller in (FOUNDER, "another-caller"):
            for other_keys in (keys, different):
                for illegal in (False, True):
                    image, effects, final = miss_prefix_image(illegal=illegal, first_keys=keys, second_keys=other_keys, second_caller=caller)
                    for path, raw in image.files.items():
                        if path.startswith("records/"):
                            value = decode_canonical(raw)
                            ref = {"kind": value["kind"], "bytes": len(raw), "sha256": sha(raw)}
                            equal(codec_record(raw, value["kind"], ref), {"ok": value["payload"]}, "every fixture record, selected or orphan, is canonical and locally valid before graph checks")
                    bad = illegal and caller == FOUNDER and keys == other_keys
                    if bad:
                        try:
                            image.validate()
                        except Refusal as exc:
                            equal(exc.outcome, {"tag": "corrupt", "stage": "graph"}, "historical conflict refuses even though final projection is unique")
                        else:
                            raise AssertionError("E-A39 earlier double-open prefix escaped selected-history validation")
                    else:
                        verified = image.validate()
                        equal(verified["effects"], effects, "valid caller/complete-key/closed-prefix history retains its entire authority")
                        equal(verified["projection"]["open-miss"], [final], "valid prefix history has the exact final B binding")
