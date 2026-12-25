"""Logical S-table syscall/error controls over the model backend, not native evidence."""

from __future__ import annotations

from typing import Any

from TestsU4.crash_oracle import count
from TestsU4.image import Image
from TestsU4.model import World, summary
from TestsU4.oracle import configure, id128
from TestsU4.transport import Case, Harness, check, equal

MUTATION_TARGETS = (
    ("create_file", "object_temp"), ("write", "object_temp"), ("sync_file", "object_temp"),
    ("close", "object_temp"), ("publish_rename", "object_temp"),
    ("sync_directory", "record_shard"), ("sync_file", "generation_temp"),
    ("publish_rename", "generation_temp"), ("write", "current_temp"),
    ("sync_file", "current_temp"), ("close", "current_temp"),
    ("replace_current", "current_temp"), ("sync_directory", "root"),
)
RECOVERY_TARGETS = (
    ("open_root", "root"), ("open_directory", "records"), ("read_file", "lock"),
    ("stat", "lock"), ("lock", "lock"), ("read_file", "current"), ("read", "current"),
    ("sync_directory", "root"),
)


def _terminal(h: Harness, call: str, role: str, failure: dict[str, Any], *, filesystem: str = "rename-noreplace") -> None:
    with h.session() as session:
        w = World(session, configuration=configure(filesystem=filesystem))
        w.batch([w.request(statement="durable acknowledged base")])
        old_summary = summary(w.state)
        old_pin = w.pin()
        before_items = w.page(old_pin, "rows_index")["items"]
        command = w.request(statement="must never falsely succeed")
        ticket = id128(630001)
        equal(session.send({"op": "enqueue", "ticket": ticket, "command": command}).header["decision"], "pending", "accepted fault target")
        before = session.send({"op": "observe"}).ok()
        occurrence = count(before, call, role) + 1
        equal(session.send({"op": "faults", "script": [{"call": call, "role": role, "occurrence": occurrence, "result": failure}]}).ok(),
              {"installed": 1}, "fault installed")
        expected_status = "indeterminate" if call == "replace_current" or (call == "sync_directory" and role == "root") else "known_not_committed"
        terminal_result = {"error": {"tag": "stopped", "status": expected_status}}
        drained = session.send({"op": "drain"}).ok()
        equal(drained, {"settled": [{"ticket": ticket, "result": terminal_result}], "snapshot": old_summary},
              "E-A11 drain stays ok and replaces pending successes with exact stopped outcomes")
        completed = session.send({"op": "completion", "ticket": ticket}).ok()
        equal(completed, {"ticket": ticket, "result": terminal_result}, "completion repeats the identical terminal failure")
        after = session.send({"op": "observe"}).ok()
        check(count(after, call, role) > count(before, call, role), "positive intended target-call count")
        failures = [e for e in after["events"] if e["kind"] == "call_after" and e["call"] == call and e["role"] == role
                    and e["occurrence"] >= occurrence and not e["result"]["ok"]]
        check(bool(failures) or "zero" in failure, "interposer positive control observes actual target failure")
        terminal_occurrence = occurrence + failure.get("eintr", 1) - 1
        terminal = [event for event in after["events"] if event["kind"] == "call_after" and event["call"] == call
                    and event["role"] == role and event["occurrence"] == terminal_occurrence]
        equal(len(terminal), 1, "required terminal attempt reached, including the 65th EINTR")
        check(not any(event["kind"] == "call_before" and event["seq"] > terminal[0]["seq"]
                      and event["call"] in {"publish_rename", "publish_link", "replace_current"} for event in after["events"]),
              "poison issues no later immutable/current publication or rollback")
        for event in after["events"]:
            if event["kind"] == "call_before" and event["call"] == "close":
                description = event["operands"]["description"]
                equal(sum(e["kind"] == "call_before" and e["call"] == "close" and e["operands"]["description"] == description
                          for e in after["events"]), 1, "every owned description closes once, close EINTR included")
        if filesystem == "rename-noreplace":
            equal(count(after, "publish_link") - count(before, "publish_link"), 0, "no no-clobber backend fallback")
        session.send({"op": "enqueue", "ticket": id128(630002), "command": command}).err("busy", resource="poisoned")
        session.send({"op": "batch", "commands": [command]}).err("busy", resource="poisoned")
        session.send({"op": "pin", "pin": id128(630003)}).err("unavailable")
        pinned = w.page(old_pin, "rows_index")
        equal(pinned["items"], before_items, "existing validated pins may finish after poison")
        equal(pinned["snapshot"], old_summary, "poison cannot substitute candidate snapshot")
        session.send({"op": "release", "pin": old_pin}).ok()
        session.send({"op": "release-completion", "ticket": ticket}).ok()
        session.send({"op": "enqueue", "ticket": id128(630002), "command": command}).err("busy", resource="poisoned")
        session.send({"op": "close"}).ok()
        before_closed = session.send({"op": "observe"}).ok()["counts"]
        session.send({"op": "close"}).err("closed")
        session.send({"op": "pin", "pin": id128(630004)}).err("closed")
        equal(session.send({"op": "observe"}).ok()["counts"], before_closed, "post-close no syscall")


def _recover_fault(h: Harness, call: str, role: str, result: dict[str, Any], *, secondary: bool = False) -> None:
    with h.session() as session:
        w = World(session)
        w.batch([w.request(statement="retained recovery control")])
        session.send({"op": "close"}).ok()
        before = session.send({"op": "observe"}).ok()
        occurrence = count(before, call, role) + 1
        script = [{"call": call, "role": role, "occurrence": occurrence, "result": result}]
        if secondary:
            script.append({"call": "close", "role": role, "occurrence": count(before, "close", role) + 1, "result": {"errno": 9}})
        session.send({"op": "faults", "script": script}).ok()
        refused = session.send({"op": "open"})
        equal(refused.header.get("decision"), "error", "recovery required syscall failure refuses service")
        actual = refused.header["error"]
        equal(actual.get("tag"), "io", "operational recovery error distinct from corrupt")
        equal(actual.get("operation"), call, "original failing logical operation")
        if "errno" in result:
            fields: dict[str, Any] = {"operation": call, "cause": "errno", "errno": result["errno"]}
            if secondary:
                fields["secondary"] = {"operation": "close", "errno": 9}
            refused.err("io", **fields)
        after = session.send({"op": "observe"}).ok()
        check(count(after, call, role) > count(before, call, role), "positive recovery target call")
        close_events = [e for e in after["events"] if e["kind"] == "call_before" and e["call"] == "close"]
        descriptions = [e["operands"]["description"] for e in close_events]
        equal(len(descriptions), len(set(descriptions)), "failed open cleanup is close-once")


def cases() -> list[Case]:
    out: list[Case] = []
    for call, role in MUTATION_TARGETS:
        out.append(Case(f"S-error-{call}-{role}-EIO", "T4", "S03–S17/K11",
                        lambda h, c=call, r=role: _terminal(h, c, r, {"errno": 5})))
    for call, role in RECOVERY_TARGETS:
        out.append(Case(f"S-open-error-{call}-{role}", "T4", "P04/S00–S17/K08/K11",
                        lambda h, c=call, r=role: _recover_fault(h, c, r, {"errno": 5})))
    out.append(Case("S-read-primary-close-secondary-not-masked", "T4", "S06/S09/S17/K11",
                    lambda h: _recover_fault(h, "read", "current", {"errno": 5}, secondary=True)))
    for call, role in (("publish_link", "object_temp"), ("unlink_temp", "object_temp")):
        out.append(Case(f"S-link-unlink-error-{call}", "T4", "S11/S12/S17",
                        lambda h, c=call, r=role: _terminal(h, c, r, {"errno": 5}, filesystem="link-unlink")))
    for call, role in (("publish_rename", "object_temp"), ("replace_current", "current_temp"), ("close", "current_temp")):
        out.append(Case(f"S-namespace-close-EINTR-once-{call}", "T4", "S09/S10/S13/S17",
                        lambda h, c=call, r=role: _terminal(h, c, r, {"errno": 4})))
    out.append(Case("S-zero-nonempty-write-no-progress", "T4", "S07/S17", lambda h: _terminal(h, "write", "object_temp", {"zero": True})))
    for call, role in (("write", "object_temp"), ("sync_file", "object_temp"), ("create_file", "object_temp")):
        out.append(Case(f"S-{call}-65-EINTR-exhausts", "T4", "S03/S07/S08/S17",
                        lambda h, c=call, r=role: _terminal(h, c, r, {"eintr": 65})))

    def recovered(h: Harness, call: str, role: str, failure: dict[str, Any]) -> None:
        with h.session() as session:
            w = World(session)
            command = w.request(statement="short/EINTR policy control")
            before = session.send({"op": "observe"}).ok()
            occurrence = count(before, call, role) + 1
            session.send({"op": "faults", "script": [{"call": call, "role": role, "occurrence": occurrence, "result": failure}]}).ok()
            w.batch([command])
            after = session.send({"op": "observe"}).ok()
            expected_attempts = 65 if "eintr" in failure else 2
            check(count(after, call, role) - count(before, call, role) >= expected_attempts, "actual retry/short-progress target attempts")
            w.validate_reads()
            Image.from_export(session.send({"op": "export"})).validate()
            w.close()
    for call, role in (("write", "object_temp"), ("sync_file", "object_temp"), ("create_file", "object_temp")):
        out.append(Case(f"S-{call}-64-EINTR-recovers", "T4", "S03/S07/S08",
                        lambda h, c=call, r=role: recovered(h, c, r, {"eintr": 64})))
    out.append(Case("S-short-positive-write-exact-completion", "T4", "S07", lambda h: recovered(h, "write", "object_temp", {"short": 1})))

    def progress_reset(h: Harness) -> None:
        with h.session() as session:
            w = World(session)
            command = w.request(statement="EINTR budget reset after positive progress")
            before = session.send({"op": "observe"}).ok()
            first = count(before, "write", "object_temp") + 1
            script = [
                {"call": "write", "role": "object_temp", "occurrence": first, "result": {"eintr": 64}},
                {"call": "write", "role": "object_temp", "occurrence": first + 64, "result": {"short": 1}},
                {"call": "write", "role": "object_temp", "occurrence": first + 65, "result": {"eintr": 64}},
            ]
            session.send({"op": "faults", "script": script}).ok()
            w.batch([command])
            after = session.send({"op": "observe"}).ok()
            check(count(after, "write", "object_temp") - count(before, "write", "object_temp") >= 130, "positive progress resets 64-retry budget")
            w.validate_reads()
            w.close()
    out.append(Case("S-write-progress-resets-EINTR-budget", "T4", "S07", progress_reset))

    def read_prefix(h: Harness, terminal: bool) -> None:
        with h.session() as session:
            w = World(session)
            w.batch([w.request(statement="read exact bytes or refuse, never prefix digest")])
            expected = summary(w.state)
            w.close()
            before = session.send({"op": "observe"}).ok()
            first = count(before, "read", "current") + 1
            script = [{"call": "read", "role": "current", "occurrence": first, "result": {"short": 1}}]
            if terminal:
                script.append({"call": "read", "role": "current", "occurrence": first + 1, "result": {"errno": 5}})
            session.send({"op": "faults", "script": script}).ok()
            reply = session.send({"op": "open"})
            if terminal:
                reply.err("io", operation="read", cause="errno", errno=5)
            else:
                equal(reply.ok(), expected, "read short-positive still reaches actual EOF")
                session.send({"op": "close"}).ok()
    out.append(Case("S-read-short-positive-complete", "T4", "S06/P04a", lambda h: read_prefix(h, False)))
    out.append(Case("S-read-prefix-then-error-no-prefix-success", "T4", "S06/P04a", lambda h: read_prefix(h, True)))

    def filesystem_profile(h: Harness) -> None:
        with h.session() as session:
            w = World(session)
            command = w.request(statement="no runtime fallback")
            before = session.send({"op": "observe"}).ok()
            occurrence = count(before, "publish_rename", "object_temp") + 1
            session.send({"op": "faults", "script": [{"call": "publish_rename", "role": "object_temp", "occurrence": occurrence, "result": {"errno": 38}}]}).ok()
            reply = session.send({"op": "batch", "commands": [command]})
            if reply.header["decision"] == "ok":
                check(all("error" in r for r in reply.ok()["results"]), "unsupported profile cannot commit")
            else:
                reply.err("unsupported_filesystem", profile="rename-noreplace")
            after = session.send({"op": "observe"}).ok()
            equal(count(after, "publish_link") - count(before, "publish_link"), 0, "unsupported rename profile has no link fallback")
            session.send({"op": "close"}).ok()
    out.append(Case("S10-unsupported-noreplace-no-silent-fallback", "T4", "S10/K03", filesystem_profile))

    def mixed_failures(h: Harness) -> None:
        with h.session() as session:
            w = World(session)
            w.batch([w.request(statement="original", idempotency_key="key")])
            old = summary(w.state)
            commands = [w.request(statement="first staged success"),
                        w.request(statement="different", idempotency_key="key"), w.request(statement="last staged success")]
            tickets = [id128(631001 + i) for i in range(3)]
            for ticket, command in zip(tickets, commands, strict=True):
                equal(session.send({"op": "enqueue", "ticket": ticket, "command": command}).header["decision"], "pending", "accepted mixed prefix")
            before = session.send({"op": "observe"}).ok()
            occurrence = count(before, "write", "object_temp") + 1
            session.send({"op": "faults", "script": [{"call": "write", "role": "object_temp", "occurrence": occurrence,
                                                       "result": {"errno": 5}}]}).ok()
            stopped = {"error": {"tag": "stopped", "status": "known_not_committed"}}
            results = [stopped, {"error": {"tag": "idempotency_mismatch"}}, stopped]
            settled = [{"ticket": ticket, "result": result} for ticket, result in zip(tickets, results, strict=True)]
            equal(session.send({"op": "drain"}).ok(), {"settled": settled, "snapshot": old}, "E-A11 preserves command-local rejection among stopped successes")
            for item in settled:
                equal(session.send({"op": "completion", "ticket": item["ticket"]}).ok(), item, "same retained terminal outcome")
                session.send({"op": "release-completion", "ticket": item["ticket"]}).ok()
            after = session.send({"op": "observe"}).ok()
            check(count(after, "write", "object_temp") > count(before, "write", "object_temp"), "positive mixed-prefix fault target")
            session.send({"op": "close"}).ok()
    out.append(Case("S-drain-persistence-failure-preserves-local-rejection", "T4", "C21/E-A11/S17", mixed_failures))
    return out
