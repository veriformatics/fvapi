"""E-A41 pure/model exact-H guards and live resumable entropy chronology (R=0)."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.cases_diagnostic import profile
from TestsU4.cases_resources import batch_header, entropy_counts, selected, unchanged
from TestsU4.crash_oracle import count, observation, stopped
from TestsU4.model import SerialOracle, World
from TestsU4.oracle import FOUNDER, MAX, blob, canonical, id128, reference
from TestsU4.transport import Case, Failure, Harness, Reply, check, equal

SCENARIOS = ("fault-EIO", "source-EIO", "short-EIO", "short-fill", "EINTR64", "EINTR65", "collision8")


def configuration(name: str, budget: int) -> dict[str, Any]:
    result = profile(reply_bytes=budget, tail_operations=MAX)
    if name == "collision8":
        result["entropy"]["ids"] = [{"bytes": id128(1)} for _ in range(9)] + [{"bytes": id128(value)} for value in range(2, 1017)]
    elif name == "source-EIO":
        result["entropy"]["ids"][1] = {"error": "entropy_unavailable"}
    return result


def install(w: World, name: str, first: int) -> None:
    fault = ({"errno": 5} if name == "fault-EIO" else {"short": 1} if name in {"short-EIO", "short-fill"} else
             {"eintr": 64 if name == "EINTR64" else 65} if name in {"EINTR64", "EINTR65"} else None)
    script = [{"call": "entropy", "role": "store", "occurrence": first, "result": fault}] if fault is not None else []
    if name == "short-EIO":
        script.append({"call": "entropy", "role": "store", "occurrence": first + 1, "result": {"errno": 5}})
    equal(w.session.send({"op": "faults", "script": script}).ok(), {"installed": len(script)}, "fault occurrences use the real cumulative entropy-attempt baseline")


def effective(oracle: SerialOracle, name: str) -> SerialOracle:
    result = copy.deepcopy(oracle)
    if name in {"fault-EIO", "short-EIO", "EINTR65"}:
        result.ids[result.position] = {"error": "entropy_unavailable"}
    return result


def steps(name: str, *, full: bool) -> list[tuple[int, dict[str, Any]]]:
    ok = {"ok": True, "value": 16}
    if name in {"fault-EIO", "source-EIO"}:
        first = [(16, {"ok": False, "errno": 5})]
    elif name == "short-EIO":
        first = [(16, {"ok": True, "value": 1}), (15, {"ok": False, "errno": 5})]
    elif name == "short-fill":
        first = [(16, {"ok": True, "value": 1}), (15, {"ok": True, "value": 15})]
    elif name in {"EINTR64", "EINTR65"}:
        amount = 64 if name == "EINTR64" else 65
        first = [(16, {"ok": False, "errno": 4}) for _ in range(amount)]
        if amount == 64:
            first.append((16, ok))
    else:
        equal(name, "collision8", "named entropy scenario")
        first = [(16, ok) for _ in range(8)]
    if full and name not in {"short-fill", "EINTR64"}:
        first.append((16, ok))
    return first


def trace(before: dict[str, Any], after: dict[str, Any], name: str, *, full: bool) -> None:
    fresh = [event for event in after["events"] if event["seq"] > before["sequence"] and event.get("call") == "entropy"]
    issued = [event for event in fresh if event["kind"] == "call_before"]
    returned = [event for event in fresh if event["kind"] == "call_after"]
    equal(len(issued), len(returned), "every completed live entropy attempt has one before/after pair")
    identities = [(event["call_id"], event["occurrence"]) for event in issued]
    equal(len(identities), len(set(identities)), "real entropy attempts have distinct call/occurrence identities")
    equal([(event["call_id"], event["occurrence"]) for event in returned], identities, "every real entropy result belongs to its original attempt")
    equal(count(after, "entropy", "store") - count(before, "entropy", "store"), len(issued), "native counters count actual attempts once, including retries")
    expected = steps(name, full=full)
    check(len(returned) >= len(expected), "real allocator reaches all semantic attempts before writer temporary allocation")
    for index, (requested, result) in enumerate(expected):
        start, end = issued[index], returned[index]
        equal((start["call_id"], start["role"], start["occurrence"]), (end["call_id"], "store", count(before, "entropy", "store") + index + 1), "same real call identity/role/cumulative occurrence")
        equal((end["role"], end["occurrence"]), (start["role"], start["occurrence"]), "after hook retains the actual before-hook role/occurrence")
        equal(start["operands"], {"requested": requested, "flags": []}, "private source retries request exactly their remaining bytes")
        equal(end["result"], result, "fixed source/fault state determines the actual native attempt result")


def prepare(w: World) -> tuple[list[dict[str, Any]], int]:
    seed = w.request(statement="occupied seed", idempotency_key="occupied")
    seed_header, _ = batch_header(w.oracle, [seed])
    w.batch([seed])
    commands = [w.request(statement="same forecast intent", idempotency_key="forecast") for _ in range(2)]
    return commands, len(canonical(seed_header))


def remember(w: World, header: dict[str, Any], trial: SerialOracle) -> None:
    w.oracle = trial
    w.effect_records.extend(copy.deepcopy(header["result"]["effects"]))


def canary(w: World, name: str) -> None:
    expected = 3 if name in {"short-fill", "EINTR64", "collision8"} else 4
    result = w.batch([w.request(statement="unused source suffix", idempotency_key="canary")])[0]["result"]["row"]["payload"]
    equal(result["id"], id128(expected), "forecast/retries/refusal leave exactly the next unused live purpose event")


def resume(w: World, request: list[dict[str, Any]], expected: dict[str, Any], hook: str, first: int) -> tuple[Reply, dict[str, Any]]:
    paused = w.session.send({"op": "batch", "commands": request})
    stop = stopped(paused, hook=hook, occurrence=first)
    equal(stop["stop_id"], 1, "forecast/refusal never allocates a real stop identity")
    frozen, _ = observation(paused)
    if hook == "before.entropy":
        check(not any(event["kind"] == "call_after" and event.get("call") == "entropy" and event["occurrence"] >= first for event in frozen["events"]),
              "before cut has not issued/returned its allocator primitive")
    continued = w.session.send({"op": "continue", "stop_id": stop["stop_id"]})
    equal(continued.ok(), {"stop_id": stop["stop_id"], "pending": stop["pending"],
                           "response": {"decision": "ok", "result": expected["result"]}}, "normal operation completes once inside the transient continue wrapper")
    w.session.send({"op": "continue", "stop_id": stop["stop_id"]}).err("invalid")
    after, _ = observation(w.session.send({"op": "observe"}))
    target = next(event for event in reversed(frozen["events"]) if event["kind"] in {"call_before", "call_after"}
                  and event.get("call") == "entropy" and event["occurrence"] == first)
    for kind in ("call_before", "call_after"):
        equal(sum(event["kind"] == kind and event.get("call_id") == target["call_id"] and event.get("occurrence") == first for event in after["events"]), 1,
              "before resume issues once; after resume never repeats a completed primitive")
    return continued, after


def model_reply(h: Harness, name: str, phase: str) -> None:
    with h.session() as control:
        w = World(control, configuration=configuration(name, MAX))
        commands, seed_bytes = prepare(w)
        expected, trial = batch_header(effective(w.oracle, name), commands)
        header_bytes = len(canonical(expected))
        check(seed_bytes < header_bytes, "the occupied-row fixture fits both exact-H boundary profiles")
        before, _ = observation(control.send({"op": "observe"}))
        install(w, name, count(before, "entropy", "store") + 1)
        equal(control.send({"op": "batch", "commands": commands}).header, expected, "generous model control equals the independent failure-dependent serial header")
        after, _ = observation(control.send({"op": "observe"}))
        trace(before, after, name, full=True)
        remember(w, expected, trial)
        canary(w, name)
        w.close()
    for delta in (0, -1):
        with h.session() as session:
            w = World(session, configuration=configuration(name, header_bytes + delta))
            actual, _ = prepare(w)
            equal(actual, commands, "identical source graph and same-key commands across reply profiles")
            predicted, trial = batch_header(effective(w.oracle, name), actual)
            equal(predicted, expected, "canonical H is table-derived, not a guessed favorable branch")
            before_image = selected(w)
            before, _ = observation(session.send({"op": "observe"}))
            first = count(before, "entropy", "store") + 1
            install(w, name, first)
            hook = phase + ".entropy"
            session.send({"op": "cut", "hook": hook, "role": "store", "occurrence": first}).ok()
            if delta == -1:
                session.send({"op": "batch", "commands": actual}).err("busy", resource="driver_reply")
                unchanged(w, before_image, [item for item in before["counts"] if item["call"] == "entropy"])
                refused, _ = observation(session.send({"op": "observe"}))
                check(not any(event["seq"] > before["sequence"] and (event.get("call") == "entropy" or event["kind"] in {"phase", "completion"})
                              for event in refused["events"]), "over-budget forecast emits no allocator/hook/phase/completion event")
                single, first_trial = batch_header(effective(w.oracle, name), actual[:1])
                check(len(canonical(single)) <= header_bytes - 1, "smaller real operation can test the untouched cut/tape without changing limits")
                resume(w, actual[:1], single, hook, first)
                remember(w, single, first_trial)
                second, second_trial = batch_header(w.oracle, actual[1:])
                equal(session.send({"op": "batch", "commands": actual[1:]}).header, second, "later same-key outcome uses the unchanged source/fault suffix")
                remember(w, second, second_trial)
                after, _ = observation(session.send({"op": "observe"}))
                trace(before, after, name, full=True)
            else:
                continued, after = resume(w, actual, predicted, hook, first)
                equal(len(canonical({"op": "batch", **continued.ok()["response"], "blobs": []})), header_bytes, "H is the original normal batch header")
                check(len(canonical(continued.header)) > header_bytes, "V16 control wrapper is transient, not added to exact-H mutation cost")
                trace(before, after, name, full=True)
                remember(w, predicted, trial)
            canary(w, name)
            w.close()


def pure_reply(h: Harness, name: str) -> None:
    with h.session("pure") as control:
        w = World(control, configuration=configuration(name, MAX))
        commands, seed_bytes = prepare(w)
        expected, _ = batch_header(w.oracle, commands)
        cost = len(canonical(expected))
        check(seed_bytes < cost, "pure seed fits both exact response profiles")
        w.close()
    for delta in (0, -1):
        with h.session("pure") as session:
            w = World(session, configuration=configuration(name, cost + delta))
            actual, _ = prepare(w)
            equal(actual, commands, "same explicit pure facts/commands")
            before = selected(w)
            entropy = entropy_counts(w)
            reply = session.send({"op": "batch", "commands": actual})
            if delta:
                reply.err("busy", resource="driver_reply")
                unchanged(w, before, entropy)
                first, trial = batch_header(w.oracle, actual[:1])
                equal(session.send({"op": "batch", "commands": actual[:1]}).header, first, "pure refused frame consumes no fact")
                remember(w, first, trial)
                second, trial = batch_header(w.oracle, actual[1:])
                equal(session.send({"op": "batch", "commands": actual[1:]}).header, second, "pure later same-key outcome remains exact")
                remember(w, second, trial)
            else:
                equal(reply.header, expected, "pure guard fits exactly its explicit-fact canonical header")
                _, trial = batch_header(w.oracle, actual)
                remember(w, expected, trial)
            canary(w, name)
            w.close()


def cases() -> list[Case]:
    return [Case(f"A41-model-exact-H-{name}-{phase}-cut", "T3", "E-A41/E-A14b/E-A26/V16", lambda h, n=name, p=phase: model_reply(h, n, p))
            for name in SCENARIOS for phase in ("before", "after")] + [
            Case(f"A41-pure-exact-H-{name}", "T3", "E-A41/E-A14b", lambda h, n=name: pure_reply(h, n)) for name in ("source-EIO", "collision8")]


def bookkeeping_control() -> None:
    from TestsU4.oracle import decode_canonical

    class ReferenceSession:
        def __init__(self, config: dict[str, Any]):
            self.oracle = SerialOracle(ids=config["entropy"]["ids"])

        def stage(self, data: bytes, kind: str | None = None) -> dict[str, Any]:
            ref = blob(data)
            if kind is not None:
                ref["kind"] = kind
            self.oracle.objects[(kind or "blob", ref["sha256"])] = decode_canonical(data)["payload"] if kind else data
            return ref

        def send(self, request: dict[str, Any]) -> Reply:
            op = request["op"]
            if op == "configure":
                result: dict[str, Any] = {}
            elif op == "init":
                from TestsU4.model import summary
                result = summary(self.oracle.state)
            else:
                equal(op, "batch", "bookkeeping control exposes only the test-owned serial seam")
                header, self.oracle = batch_header(self.oracle, request["commands"])
                return Reply(header, {})
            return Reply({"op": op, "decision": "ok", "result": result, "blobs": []}, {})

    for name in ("source-EIO", "collision8"):
        config = configuration(name, MAX)
        session: Any = ReferenceSession(config)
        w = World(session, configuration=config)
        commands, _ = prepare(w)
        normal, trial = batch_header(w.oracle, commands)
        equal(session.send({"op": "batch", "commands": commands}).header, normal, "test-owned raw batch is exact before bookkeeping")
        remember(w, normal, trial)
        canary(w, name)
        equal([effect["operation"] for effect in w.effect_records], list(range(1, w.state.operation + 1)),
              "all ordinary/raw/canary effect positions stay synchronized")


def oracle_controls() -> None:
    bookkeeping_control()
    for name in SCENARIOS:
        config = configuration(name, MAX)
        equal(len(config["entropy"]["ids"]), 1024, "scenario retains the exact allowed purpose-tape bound")
        full = steps(name, full=True)
        prefix = steps(name, full=False)
        equal(full[:len(prefix)], prefix, "same-key successor follows, never rewinds the first allocator demand")
        equal(len(full) - len(prefix), int(name not in {"short-fill", "EINTR64"}), "failed creation needs a later fresh candidate; success replays without allocation")
        check(all(requested > 0 and (not result["ok"] or result["value"] <= requested) for requested, result in full), "all fault scripts are POSIX-consistent actual attempt results")
        if name == "short-fill":
            equal([result["value"] for _, result in prefix], [1, 15], "positive short-fill preserves one16-byte purpose event")
        if name == "EINTR65":
            equal(len(prefix), 65, "65th EINTR exhausts without fabricating a candidate")
        prior_events = []
        for index in range(3):
            common = {"call": "entropy", "role": "store", "call_id": index + 1, "occurrence": index + 1}
            prior_events.append({**common, "seq": 2 * index + 1, "kind": "call_before", "operands": {"requested": 16, "flags": []}})
            prior_events.append({**common, "seq": 2 * index + 2, "kind": "call_after", "result": {"ok": True, "value": 16}})
        mock_before: dict[str, Any] = {"sequence": 6, "events": prior_events, "counts": [{"call": "entropy", "role": "store", "attempts": 3, "ok": 3, "errors": 0}]}
        events = copy.deepcopy(prior_events)
        for index, (requested, result) in enumerate(full):
            common = {"call": "entropy", "role": "store", "call_id": 4 + index, "occurrence": 4 + index}
            events.append({**common, "seq": 6 + 2 * index + 1, "kind": "call_before", "operands": {"requested": requested, "flags": []}})
            events.append({**common, "seq": 6 + 2 * index + 2, "kind": "call_after", "result": result})
        success_count = sum(int(result["ok"]) for _, result in full)
        mock_after: dict[str, Any] = {"sequence": len(events), "events": events,
                    "counts": [{"call": "entropy", "role": "store", "attempts": 3 + len(full),
                                "ok": 3 + success_count, "errors": len(full) - success_count}]}
        trace(mock_before, mock_after, name, full=True)
        for defect in ("counter", "identity", "requested", "result"):
            bad = copy.deepcopy(mock_after)
            if defect == "counter":
                bad["counts"][0]["attempts"] += 1
            elif defect == "identity":
                bad["events"][7]["call_id"] += 1
            elif defect == "requested":
                bad["events"][6]["operands"]["requested"] += 1
            else:
                bad["events"][7]["result"] = {"ok": True, "value": 16} if not bad["events"][7]["result"]["ok"] else {"ok": False, "errno": 5}
            try:
                trace(mock_before, bad, name, full=True)
            except Failure:
                continue
            raise Failure("live entropy oracle accepted a planted counter/identity/request/result defect")
        oracle = SerialOracle(ids=config["entropy"]["ids"])
        empty = blob(b"")
        actor = {"caller_id": FOUNDER, "principal": "principal", "credential_id": "credential", "scope": empty, "policy": empty}
        def request(statement: str, key: str, oracle: SerialOracle = oracle, empty: dict[str, Any] = empty,
                    actor: dict[str, Any] = actor) -> dict[str, Any]:
            content = {"caller_id": FOUNDER, "route": "request", "body_mode": "json", "captures": empty, "query": empty,
                       "body": blob(canonical({"statement": statement, "idempotency_key": key}))}
            ref = reference("request-content", content)
            oracle.objects[("request-content", ref["sha256"])] = content
            return {"type": "request", "context": {"actor": actor, "received_ms": 0, "content": ref},
                    "statement": statement, "idempotency_key": key}
        oracle.batch([request("occupied seed", "occupied")])
        command = request("same forecast intent", "forecast")
        source = effective(oracle, name)
        expected, trial = batch_header(source, [command, command])
        single, _ = batch_header(source, [command])
        results = expected["result"]["results"]
        if name in {"short-fill", "EINTR64"}:
            equal([item["result"]["tag"] for item in results], ["created", "replay"], "successful first acquisition fixes the later same-key replay")
        else:
            equal(results[0], {"error": {"tag": "collision_exhausted" if name == "collision8" else "entropy_unavailable"}}, "failed first acquisition publishes no binding")
            equal(results[1]["result"]["tag"], "created", "later same-key command creates only when first acquisition failed")
        check(len(canonical(single)) < len(canonical(expected)), "smaller original operation is an admissible live retry below the two-command H")
        equal(trial.allocate(), id128(3 if name in {"short-fill", "EINTR64", "collision8"} else 4), "independent forecast leaves the specified unused suffix")
