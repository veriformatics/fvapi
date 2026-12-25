"""I/C20–C25 snapshot, page, cursor, checkpoint and queue controls."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.cases_resources import retained_queue
from TestsU4.image import Image, Refusal, audit_history_image
from TestsU4.model import World, summary, with_world
from TestsU4.oracle import FOUNDER, INDEXES, MAX, canonical, configure, id128, reference
from TestsU4.transport import Case, Harness, check, equal


def _rows(w: World, count: int) -> list[dict[str, Any]]:
    return w.batch([w.request(statement=f"statement-{i}") for i in range(count)])


def _cursor_core(page: dict[str, Any]) -> dict[str, Any]:
    return {key: value for key, value in page.items() if key != "next_cursor"}


def _page_shape(page: dict[str, Any], items: list[Any], position: int, *, cursor: bool, limit: int,
                budget: int) -> None:
    equal(page["position"], position, "immutable position")
    equal(page["total"], len(items), "pinned total")
    count = len(page["items"])
    equal(page["items"], items[position:position + count], "exact complete collection slice")
    check(count <= limit, "item limit")
    check(count > 0 or position == len(items), "page always makes progress")
    next_field = "next_cursor" if cursor else "next_position"
    equal(next_field in page, position + count < len(items), "next iff more")
    if next_field == "next_position" and next_field in page:
        equal(page[next_field], position + count, "next internal position")
    if count > 1:
        check(len(canonical(page)) <= budget, "multi-item page obeys owner result byte budget")
    if count < min(limit, len(items) - position):
        extended = {**page, "items": items[position:position + count + 1]}
        if position + count + 1 == len(items):
            extended.pop(next_field, None)
        elif next_field == "next_position":
            extended[next_field] = position + count + 1
        else:
            extended[next_field] = id128(0)
        check(len(canonical(extended)) > budget, "page is longest allowed prefix, not arbitrary truncation")


def cases() -> list[Case]:
    out: list[Case] = []

    def add(ident: str, fn: Any, source: str = "C22–C24/V12/V13", configuration: dict[str, Any] | None = None) -> None:
        out.append(Case(ident, "T3", source, lambda h, f=fn, c=configuration: with_world(h, f, configuration=c)))

    def pins(w: World) -> None:
        _rows(w, 2)
        old = w.pin()
        expected = copy.deepcopy(w.actual_rows)
        old_summary = copy.deepcopy(summary(w.state))
        _rows(w, 2)
        old_page = w.page(old, "rows_index")
        equal(old_page["snapshot"], old_summary, "old pin summary")
        equal(old_page["items"], [{"caller_id": c, "id": rid, "record": v["record"]} for (c, rid), v in sorted(expected.items())], "old pin never substitutes newer rows")
        new = w.pin()
        equal(w.page(new, "rows_index")["total"], 4, "new pin sees later generation")
        w.session.send({"op": "release", "pin": old}).ok()
        w.session.send({"op": "release", "pin": old}).err("closed")
        w.session.send({"op": "page", "pin": old, "collection": "rows_index", "caller": FOUNDER,
                        "filter": {}, "limit": 1, "byte_budget": 10000}).err("closed")
        w.session.send({"op": "release", "pin": id128(999999)}).err("invalid")
        w.session.send({"op": "release", "pin": new}).ok()
    add("I4-pin-old-view-release-once", pins)

    def cursors(w: World) -> None:
        _rows(w, 6)
        pin = w.pin()
        items = [item for _, item in sorted(w.actual_rows.items())]
        first = w.page(pin, "rows", limit=2)
        _page_shape(first, items, 0, cursor=True, limit=2, budget=1048576)
        cursor = first["next_cursor"]
        before = _cursor_core(first)
        request = {"op": "page", "cursor": cursor, "collection": "rows", "caller": FOUNDER,
                   "filter": {}, "limit": 2, "byte_budget": 1048576}
        page = w.session.send(request).ok()
        again = w.session.send(request).ok()
        equal(_cursor_core(page), _cursor_core(again), "same handle retry never advances")
        _page_shape(page, items, 2, cursor=True, limit=2, budget=1048576)
        changed = w.session.send({**request, "limit": 1}).ok()
        _page_shape(changed, items, 2, cursor=True, limit=1, budget=1048576)
        equal(changed["collection_id"], first["collection_id"], "limit does not rebind collection")
        equal(changed["snapshot"], first["snapshot"], "limit preserves generation")
        w.batch([w.request(statement="new after cursor")])
        w.session.send({"op": "release", "pin": pin}).ok()
        after_release = w.session.send({**request, "limit": 1000}).ok()
        _page_shape(after_release, items, 2, cursor=True, limit=1000, budget=1048576)
        equal(after_release["collection_id"], before["collection_id"], "cursor owns retained collection after source-pin release")
    add("I4-cursor-retry-limit-old-root-source-pin-release", cursors)

    contexts = [
        ("caller", {"caller": "foreign"}), ("collection", {"collection": "answers"}),
        ("filter-state", {"filter": {"state": "queued"}}), ("wrong-pin", {"pin": id128(12345)}),
        ("unknown-handle", {"cursor": id128(987654)}),
    ]
    for label, change in contexts:
        def wrong_context(w: World, change: dict[str, Any] = change) -> None:
            _rows(w, 3)
            pin = w.pin()
            first = w.page(pin, "rows", limit=1)
            request = {"op": "page", "cursor": first["next_cursor"], "collection": "rows", "caller": FOUNDER,
                       "filter": {}, "limit": 1, "byte_budget": 1048576}
            w.session.send({**request, **change}).err("invalid")
            valid = w.session.send(request).ok()
            equal(valid["position"], 1, "bad context does not consume original handle")
            w.session.send({"op": "release", "pin": pin}).ok()
        add(f"I4-cursor-context-{label}", wrong_context)

    def expiry(w: World) -> None:
        _rows(w, 3)
        pin = w.pin()
        first = w.page(pin, "rows", limit=1)
        request = {"op": "page", "cursor": first["next_cursor"], "collection": "rows", "caller": FOUNDER,
                   "filter": {}, "limit": 1000, "byte_budget": 1048576}
        result = w.session.send({"op": "clock", "clock_ms": 999, "monotonic_ms": 999}).ok()
        equal(result["expired_cursors"], 0, "strict pre-expiry")
        w.session.send(request).ok()
        result = w.session.send({"op": "clock", "clock_ms": 0, "monotonic_ms": 1000}).ok()
        check(result["expired_cursors"] >= 1, "now=expires_at expires fixed allocation lifetime despite wall regression")
        w.session.send(request).err("invalid")
        w.session.send({"op": "clock", "clock_ms": 0, "monotonic_ms": 999}).err("invalid")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("I4-cursor-fixed-monotonic-expiry-boundary", expiry)

    def cursor_full(w: World) -> None:
        _rows(w, 3)
        pin = w.pin()
        first = w.page(pin, "rows", limit=1)
        request = {"op": "page", "cursor": first["next_cursor"], "collection": "rows", "caller": FOUNDER,
                   "filter": {}, "limit": 1, "byte_budget": 1048576}
        w.session.send(request).err("busy", resource="cursor_handles")
        complete = w.session.send({**request, "limit": 1000}).ok()
        equal(len(complete["items"]), 2, "full table never evicts/rebinds its live handle")
        check("next_cursor" not in complete, "real final page succeeds without new handle")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("I4-cursor-capacity-no-eviction-false-final", cursor_full, configuration=configure(cursor_handles=1))

    for resource in ("cursor_bytes", "pinned_bytes"):
        def byte_capacity(w: World, resource: str = resource) -> None:
            _rows(w, 2)
            if resource == "pinned_bytes":
                w.session.send({"op": "pin", "pin": id128(88888)}).err("busy", resource=resource)
            else:
                pin = w.pin()
                w.session.send({"op": "page", "pin": pin, "collection": "rows", "caller": FOUNDER,
                                "filter": {}, "limit": 1, "byte_budget": 1048576}).err("busy", resource=resource)
                w.session.send({"op": "release", "pin": pin}).ok()
        capacity_limits: dict[str, Any] = {resource: 1}
        add(f"I4-capacity-{resource}", byte_capacity, "C20/C23", configure(**capacity_limits))

    def cursor_entropy(w: World) -> None:
        _rows(w, 2)
        pin = w.pin()
        request = {"op": "page", "pin": pin, "collection": "rows", "caller": FOUNDER,
                   "filter": {}, "limit": 1, "byte_budget": 1048576}
        w.session.send(request).err("entropy_unavailable")
        final = w.page(pin, "rows_index")
        equal(len(final["items"]), 2, "failed continuation allocation retains the complete selected collection")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("I4-cursor-entropy-before-emission", cursor_entropy, "C23/V13", configure(cursors=[]))

    def collection_sequence(w: World) -> None:
        empty_pin = w.pin()
        for collection in ("catalog", "rows", "answers"):
            page = w.page(empty_pin, collection)
            equal(page["items"], [], "empty public page still allocates a collection identity without entropy")
            check("next_cursor" not in page, "empty page needs no cursor handle")
        _rows(w, 2)
        full_pin = w.pin()
        page = w.page(full_pin, "rows", limit=1000)
        equal(len(page["items"]), 2, "final nonempty first page works with an exhausted cursor entropy tape")
        check("next_cursor" not in page, "complete first page needs no entropy")
        w.session.send({"op": "release", "pin": empty_pin}).ok()
        w.session.send({"op": "release", "pin": full_pin}).ok()
        w.close()
        w.session.send({"op": "open"}).ok()
        restarted = w.pin()
        equal(w.page(restarted, "rows", limit=1000)["collection_id"], id128(1), "collection sequence restarts with the instance")
        w.session.send({"op": "release", "pin": restarted}).ok()
    add("I4-collection-id-sequence-empty-final-no-entropy-reset", collection_sequence, "E-A13/C22/V13", configure(cursors=[]))

    def cursor_collisions(w: World) -> None:
        _rows(w, 3)
        pin = w.pin()
        first = w.page(pin, "rows", limit=1)
        equal(first["next_cursor"], id128(1), "cursor id may equal a row id in its distinct namespace")
        request = {"op": "page", "pin": pin, "collection": "rows", "caller": FOUNDER, "filter": {}, "limit": 1, "byte_budget": 1048576}
        w.session.send(request).err("collision_exhausted")
        second = w.session.send(request).ok()
        equal(second["next_cursor"], id128(2), "eight collisions consume exactly their prefix; the next candidate stays available")
        check(second["collection_id"] != first["collection_id"], "fresh collection identity never rebinds the old handle")
        suffix = w.session.send({"op": "page", "cursor": first["next_cursor"], "collection": "rows", "caller": FOUNDER,
                                 "filter": {}, "limit": 1000, "byte_budget": 1048576}).ok()
        equal(suffix["collection_id"], first["collection_id"], "collision exhaustion preserves the live cursor's original collection")
        equal(suffix["position"], 1, "old cursor position survives failed competing allocation")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("I4-cursor-eight-collisions-prefix-and-separate-namespace", cursor_collisions, "D06/C23/E-A13",
        configure(cursors=[{"bytes": id128(1)}] * 9 + [{"bytes": id128(2)}]))

    def byte_pages(w: World) -> None:
        _rows(w, 5)
        pin = w.pin()
        items = [item for _, item in sorted(w.actual_rows.items())]
        for limit in (1, 2, 1000):
            for budget in (1, 500, 1000, 1500, 3000, 1048576):
                first = w.page(pin, "rows", limit=limit, byte_budget=budget)
                _page_shape(first, items, 0, cursor=True, limit=limit, budget=budget)
                if budget == 1:
                    equal(len(first["items"]), 1, "oversized first complete item, never 413/empty")
        internal_items = [{"caller_id": c, "id": rid, "record": p["record"]} for (c, rid), p in sorted(w.actual_rows.items())]
        for position in (0, 2, 5):
            for budget in (1, 1000, 1048576):
                page = w.page(pin, "rows_index", limit=3, byte_budget=budget, position=position)
                _page_shape(page, internal_items, position, cursor=False, limit=3, budget=budget)
        w.session.send({"op": "release", "pin": pin}).ok()
    add("I4-page-longest-prefix-byte-limit-progress", byte_pages, "C24/V13")

    def changes(w: World) -> None:
        results = _rows(w, 3)
        row = results[0]["result"]["row"]["payload"]["id"]
        w.batch([w.update(row, action="decline", state="declined", reason="closed")])
        old = w.pin()
        first = w.page(old, "changes", filter={"since": 0}, limit=2)
        equal(first["rows"], w.actual_changes[:2], "increasing historical seq, not latest-row map")
        equal((first["last_seq"], first["more"]), (2, True), "exclusive-since continuation")
        second = w.page(old, "changes", filter={"since": 2}, limit=1000)
        equal(second["rows"], w.actual_changes[2:], "exact later historical revisions")
        equal(second["rows"][-1]["payload"]["id"], row, "same row retains old and newer revisions")
        w.batch([w.request(statement="new generation")])
        empty_old = w.page(old, "changes", filter={"since": 4})
        equal((empty_old["rows"], empty_old["last_seq"], empty_old["more"]), ([], 4, False), "old pin unchanged")
        new = w.pin()
        newer = w.page(new, "changes", filter={"since": 4})
        equal(len(newer["rows"]), 1, "fresh pin sees new generation")
        w.session.send({"op": "release", "pin": old}).ok()
        w.session.send({"op": "release", "pin": new}).ok()
    add("I4-change-feed-exclusive-historical-fresh-pin", changes, "C24/V12/V13/P08")

    def checkpoints(w: World) -> None:
        for i in range(5):
            w.batch([w.request(statement=f"checkpoint-{i}", idempotency_key=f"key{i}")])
            parsed = Image.from_export(w.session.send({"op": "export"})).validate()
            equal(parsed["effects"], w.effect_records, "authority from submitted operations")
            g = parsed["generation"]
            for index in INDEXES:
                view = g["views"][index]
                check(view["tail_count"] <= 1, "hard tail operation bound")
                check(view["tail_bytes"] <= w.configuration["limits"]["tail_bytes"], "hard tail byte bound")
                if i % 2 == 1:
                    equal((view["covered_operation"], view["tail_count"], view["tail_bytes"]), (i + 1, 0, 0), "synchronous complete-prefix checkpoint")
        w.validate_reads()
    add("I2-checkpoint-complete-prefix-ordered-tail", checkpoints, "P21–P24/C12/I2", configure(tail_operations=1))

    def byte_checkpoint(w: World) -> None:
        w.batch([w.request(statement="tail byte boundary")])
        g = Image.from_export(w.session.send({"op": "export"})).validate()["generation"]
        for view in g["views"].values():
            equal((view["covered_operation"], view["tail_count"], view["tail_bytes"]), (1, 0, 0), "byte overflow checkpoints candidate complete last operation")
    add("I2-checkpoint-byte-pressure-no-overbound-root", byte_checkpoint, "P23/C20", configure(tail_bytes=1))

    def queue(w: World) -> None:
        commands = [w.request(statement=f"fifo-{i}") for i in range(3)]
        tickets = [id128(i) for i in (600003, 600001, 600002)]
        before = w.pin()
        for ticket, command in zip(tickets, commands, strict=True):
            header = w.session.send({"op": "enqueue", "ticket": ticket, "command": command}).header
            equal(header, {"op": "enqueue", "decision": "pending", "ticket": ticket, "blobs": []}, "accepted pending ticket")
        equal(w.page(before, "rows_index")["items"], [], "ordinary readers never see accepted candidate state")
        first = w.session.send({"op": "drain"}).ok()
        equal([p["ticket"] for p in first["settled"]], tickets[:2], "longest already-waiting bounded FIFO prefix")
        expected, counters = w.oracle.batch(commands[:2])
        equal(first["snapshot"], counters, "first FIFO batch counters")
        for result, exp in zip(first["settled"], expected, strict=True):
            equal(result["result"]["result"]["tag"], exp.tag, "FIFO result tag")
            assert exp.row is not None
            w._row(result["result"]["result"]["row"], exp.row)
        second = w.session.send({"op": "drain"}).ok()
        equal([p["ticket"] for p in second["settled"]], tickets[2:], "remaining successor drains without idle filler")
        second_expected, counters = w.oracle.batch(commands[2:])
        expected.extend(second_expected)
        equal(second["snapshot"], counters, "second FIFO batch counters")
        assert second_expected[0].row is not None
        w._row(second["settled"][0]["result"]["result"]["row"], second_expected[0].row)
        equal(w.session.send({"op": "drain"}).ok()["settled"], [], "empty drain")
        for settled in first["settled"] + second["settled"]:
            ticket = settled["ticket"]
            a = w.session.send({"op": "completion", "ticket": ticket}).ok()
            b = w.session.send({"op": "completion", "ticket": ticket}).ok()
            equal(a, b, "terminal completion stable and repeatable")
            equal(a, {"ticket": ticket, "result": settled["result"]}, "drain/completion identical serial result")
            w.session.send({"op": "release-completion", "ticket": ticket}).ok()
            w.session.send({"op": "completion", "ticket": ticket}).err("invalid")
        expected_audits = []
        expected_changes = []
        for exp in expected:
            assert exp.audit is not None and exp.row is not None
            expected_audits.append({"record": reference("request-record", exp.audit), "payload": exp.audit})
            expected_changes.append({"record": reference("row-revision", exp.row), "payload": exp.row})
        fresh = w.pin()
        equal(w.page(fresh, "requests")["items"], expected_audits, "queued committed audit stream follows FIFO, not ticket order")
        equal(w.page(fresh, "changes", filter={"since": 0})["rows"], expected_changes, "queued change stream denotes exact submitted serial rows")
        equal(w.page(before, "rows_index")["items"], [], "accepted/drained work never mutates an older pinned view")
        w.session.send({"op": "release", "pin": fresh}).ok()
        w.session.send({"op": "release", "pin": before}).ok()
    add("C20-queue-FIFO-prefix-hidden-staging-completions", queue, "C20/C21/V04/V11", configure(batch_commands=2))

    def cancel(w: World) -> None:
        command = w.request(statement="accepted cancellation")
        ticket = id128(600099)
        equal(w.session.send({"op": "enqueue", "ticket": ticket, "command": command, "cancelled": True}).ok(),
              {"state": "cancelled_before_accept"}, "preaccept cancellation")
        equal(w.session.send({"op": "cancel", "ticket": ticket}).header.get("decision"), "error", "preaccept token creates no ticket")
        equal(w.session.send({"op": "enqueue", "ticket": ticket, "command": command}).header["decision"], "pending", "same id not consumed before acceptance")
        w.session.send({"op": "release-completion", "ticket": ticket}).err("invalid")
        equal(w.session.send({"op": "cancel", "ticket": ticket}).ok(), {"state": "detached_accepted"}, "accepted cancellation detaches, never retracts")
        settled = w.session.send({"op": "drain"}).ok()
        equal(len(settled["settled"]), 1, "detached accepted work still settles once")
        _, counters = w.oracle.batch([command])
        equal(settled["snapshot"], counters, "detached work committed")
        equal(w.session.send({"op": "cancel", "ticket": ticket}).ok(), {"state": "already_completed"}, "completion is final")
        w.session.send({"op": "release-completion", "ticket": ticket}).ok()
    add("C20-cancel-before-and-after-acceptance", cancel, "C20/C21/V04")

    out.append(Case("C20-reservation-queue_retained_bytes", "T3", "C20/C21/E-A19/E-A21", retained_queue))
    for resource in ("queue_commands", "queue_reply_bytes", "reply_bytes"):
        def full(w: World, resource: str = resource) -> None:
            command = w.request(statement="reservation")
            if resource == "queue_commands":
                w.session.send({"op": "enqueue", "ticket": id128(601001), "command": command})
            reply = w.session.send({"op": "enqueue", "ticket": id128(601002), "command": command})
            equal(reply.header.get("decision"), "error", "capacity rejected before enqueue")
            equal(reply.header["error"]["tag"], "busy", "bounded reservation reports busy")
            equal(reply.header["error"]["resource"], "driver_reply" if resource == "reply_bytes" else resource, "exhausted resource identity")
            pin = w.pin()
            equal(w.page(pin, "rows_index")["items"], [], "preaccept busy has no effects")
            w.session.send({"op": "release", "pin": pin}).ok()
            if resource == "queue_commands":
                result = w.session.send({"op": "drain"}).ok()
                equal(len(result["settled"]), 1, "one accepted command survives rejected successor")
        changes: dict[str, Any] = {"queue_retained_bytes": MAX, "batch_retained_bytes": MAX, "queue_reply_bytes": MAX, "reply_bytes": MAX, resource: 1}
        if resource == "queue_commands":
            changes["batch_commands"] = 1
        add(f"C20-reservation-{resource}", full, "C20/C21/V11/E-A20/E-A21", configure(**changes))

    def arena_reservations(h: Harness) -> None:
        command = {"type": "noop", "caller_id": FOUNDER}

        def fits(budget: int) -> bool:
            accepted = False
            with h.session() as session:
                w = World(session, configuration=configure(reply_bytes=budget, queue_reply_bytes=MAX, queue_retained_bytes=MAX, batch_retained_bytes=MAX))
                reply = session.send({"op": "enqueue", "ticket": id128(646000), "command": command})
                accepted = reply.header["decision"] == "pending"
                if not accepted:
                    reply.err("busy", resource="driver_reply")
                w.close()
            return accepted

        low, high = 1, 67108864
        if not fits(high):
            high = MAX
            check(fits(high), "positive schema-ceiling mutation arena acceptance control")
        while low < high:
            middle = (low + high) // 2
            if fits(middle):
                high = middle
            else:
                low = middle + 1
        with h.session() as session:
            w = World(session, configuration=configure(reply_bytes=low, queue_reply_bytes=MAX, queue_retained_bytes=MAX, batch_retained_bytes=MAX))
            tickets = []
            blocked = None
            for i in range(1024):
                ticket = id128(647000 + i)
                reply = session.send({"op": "enqueue", "ticket": ticket, "command": command})
                if reply.header["decision"] == "error":
                    reply.err("busy", resource="driver_reply")
                    blocked = ticket
                    break
                equal(reply.header["decision"], "pending", "fitting diagnostic reservation accepted")
                tickets.append(ticket)
            check(bool(tickets) and blocked is not None, "arena fills independently before queue count")
            pending = list(tickets)
            while pending:
                drained = session.send({"op": "drain"}).ok()
                settled = drained["settled"]
                check(bool(settled), "reserved terminal variants always permit drain progress")
                equal([item["ticket"] for item in settled], pending[:len(settled)], "arena-bounded drain keeps FIFO prefix")
                equal(drained["snapshot"], summary(w.state), "no-effect queued work keeps exact durable generation")
                for item in settled:
                    equal(item["result"], {"result": {"tag": "noop"}}, "queue acceptance alone never invents stopped")
                    equal(session.send({"op": "completion", "ticket": item["ticket"]}).ok(), item, "reserved completion works while arena is full")
                    session.send({"op": "release-completion", "ticket": item["ticket"]}).ok()
                del pending[:len(settled)]
            equal(session.send({"op": "enqueue", "ticket": blocked, "command": command}).header["decision"], "pending", "release frees the complete reservation; busy created no ticket")
            w.close()
    out.append(Case("C20-reply-arena-terminal-reservations-never-strand-accepted", "T3", "C20/V11/E-A14", arena_reservations, slow=True))

    def seek(h: Harness) -> None:
        image, snapshots = audit_history_image(128)
        image.validate()
        with h.session() as session:
            session.send(configure(tail_operations=1024)).ok()
            image.import_into(session)
            opened = session.send({"op": "open"}).ok()
            equal((opened["generation"], opened["last_operation"], opened["last_request"]), (1, 128, 128), "independent imported history")
            pin = id128(820001)
            session.send({"op": "pin", "pin": pin}).ok()
            for position, limit in ((0, 1), (63, 2), (126, 2), (127, 1000), (128, 1)):
                page = session.send({"op": "page", "pin": pin, "collection": "requests", "caller": FOUNDER,
                                     "filter": {}, "position": position, "limit": limit, "byte_budget": 1048576}).ok()
                equal(page["items"], snapshots[position:position + limit], "directory seek exact ordinal slice")
                equal(page["total"], 128, "history total independent of position")
            session.send({"op": "release", "pin": pin}).ok()
            session.send({"op": "close"}).ok()
    out.append(Case("I3-imported-directory-seek-first-middle-final", "T3", "P18–P20/V12", seek))
    return out


def oracle_controls() -> None:
    image, snapshots = audit_history_image(8)
    result = image.validate()
    equal(len(result["effects"]), 8, "independent history authority control")
    equal(image.stream(result["generation"]["requests"], {"name": "requests"}), [item["record"] for item in snapshots], "history fold control")
    bad = image.clone()
    bad.files["CURRENT"] += b"\n"
    try:
        bad.validate()
    except Refusal as exc:
        check("current" in str(exc), "noncanonical selector control fires")
    else:
        raise AssertionError("noncanonical selector accepted")
