"""P22/V12 entry/posting/catalog/match projection and context cases."""

from __future__ import annotations

import copy
from typing import Any

from TestsU4.candidates import Candidates
from TestsU4.image import Image
from TestsU4.model import World, summary, with_world
from TestsU4.oracle import FOUNDER, canonical, id128, sha, target
from TestsU4.transport import Case, check, equal


def populate(w: World) -> tuple[Candidates, list[dict[str, Any]]]:
    facts = Candidates(w)
    facts.provision()
    layouts = [
        ("alpha", 1, [target("shared", 1), target("shared", 2)]),
        ("beta", 1, [target("shared", 1), target("other", 3)]),
        ("alpha", 2, [target("shared", 1), target("other", 4)]),
        ("gamma", 1, [target("shared", 2)]),
    ]
    entries = []
    for entry_id, revision, targets in layouts:
        draft = facts.draft(entry_id, revision, targets=targets)
        w.batch([facts.admit(draft)])
        entries.append(draft.entry)
    return facts, entries


def ref(entry: dict[str, Any]) -> dict[str, Any]:
    return {"id": entry["id"], "revision": entry["revision"]}


def descriptor(w: World, collection: str, filter: dict[str, Any], members: list[dict[str, Any]],
               *, caller: str = FOUNDER, **changes: Any) -> dict[str, Any]:
    p = {"format": "fvapi.dev.collection.v1", "version": 1, "collection": collection,
         "caller_id": caller, "filter": filter, "members": members, **changes}
    return w.stage_blob(canonical(p))


def cases() -> list[Case]:
    out: list[Case] = []

    def add(ident: str, fn: Any, source: str = "P22/V12/V13/C22–C24") -> None:
        out.append(Case(ident, "T3", source, lambda h, f=fn: with_world(h, f)))

    def indexes(w: World) -> None:
        _, entries = populate(w)
        w.validate_reads()
        image = Image.from_export(w.session.send({"op": "export"}))
        independent = image.validate()["projection"]
        pin = w.pin()
        for filter in ({}, {"id": "alpha"}, {"id": "alpha", "revision": 1}, {"id": "alpha", "revision": 2}, {"revision": 1}):
            expected = [item for item in independent["entries"] if all(item["entry"][key] == value for key, value in filter.items())]
            equal(w.page(pin, "entries", filter=filter)["items"], expected, "entry id + numeric revision projection")
        for spec in ("shared", "other", "absent"):
            expected = [item for item in independent["spec"] if item["spec_id"] == spec]
            equal(w.page(pin, "spec", filter={"spec_id": spec})["items"], expected, "spec postings = distinct retained EntryRefs")
        for digest in {claim["statement_digest"] for entry in entries for claim in entry["targets"]} | {"sd1:" + "f" * 64}:
            expected = [item for item in independent["digest"] if item["statement_digest"] == digest]
            equal(w.page(pin, "digest", filter={"statement_digest": digest})["items"], expected, "statement digest postings")
        for subject in {entry["subject"]["artifact_sha256"] for entry in entries} | {"f" * 64}:
            expected = [item for item in independent["subject"] if item["artifact_sha256"] == subject]
            equal(w.page(pin, "subject", filter={"artifact_sha256": subject})["items"], expected, "sole subject artifact postings")
        # Shared library provenance is not a caller-private ACL.
        equal(w.page(pin, "entries", caller="other")["items"], independent["entries"], "shared library entry provenance")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("I1-all-entry-revisions-postings-distinct-source-fold", indexes, "P06/P22/I1/V12")

    def catalog_pin(w: World) -> None:
        facts, _ = populate(w)
        pin = w.pin()
        before = copy.deepcopy(summary(w.state))
        heads = [w.actual_entries[(entry_id, max(revision for identity, revision in w.actual_entries if identity == entry_id))]
                 for entry_id in sorted({entry_id for entry_id, _ in w.actual_entries})]
        first = w.page(pin, "catalog", limit=1)
        equal(first["items"], heads[:1], "catalog structural policy = entry-head id")
        old_cursor = first["next_cursor"]
        newer = facts.draft("alpha", 3, targets=[target("new", 5)])
        w.batch([facts.admit(newer)])
        request = {"op": "page", "cursor": old_cursor, "collection": "catalog", "caller": FOUNDER,
                   "filter": {}, "limit": 1000, "byte_budget": 1048576}
        continued = w.session.send(request).ok()
        equal(continued["snapshot"], before, "catalog cursor cannot refresh from latest root")
        equal(continued["items"], heads[1:], "catalog retained old heads")
        equal(w.page(pin, "entries", filter={"id": "alpha"})["items"],
              [{"entry": {"id": "alpha", "revision": r}, "record": w.actual_entries[("alpha", r)]["record"]} for r in (1, 2)],
              "old read pin excludes later revision")
        w.session.send({"op": "release", "pin": pin}).ok()
        w.close()
        w.session.send({"op": "open"}).ok()
        w.session.send(request).err("invalid")
        fresh = w.pin()
        fresh_page = w.page(fresh, "catalog", limit=1000)
        check(fresh_page["instance_id"] != first["instance_id"], "open changes instance identity")
        equal(fresh_page["items"][0]["payload"]["revision"], 3, "fresh catalog sees retained latest revision")
        w.session.send({"op": "release", "pin": fresh}).ok()
    add("I4-catalog-pinned-heads-cursor-restart-invalid", catalog_pin)

    for collection in ("other_matches", "key_matches"):
        def matches(w: World, collection: str = collection) -> None:
            _, entries = populate(w)
            hit = ref(entries[0])
            # A key-match holds the named key alone; another supplied key can disagree.
            keys = {"spec_id": "shared"}
            if collection == "key_matches":
                keys["artifact_sha256"] = entries[0]["subject"]["artifact_sha256"]
            filter = {"keys": keys, "hit": hit} if collection == "other_matches" else {"keys": keys, "key_name": "spec_id"}
            members = [ref(entry) for entry in reversed(entries) if collection != "other_matches" or ref(entry) != hit]
            owner = descriptor(w, collection, filter, members)
            pin = w.pin()
            first = w.page(pin, collection, filter=filter, owner_collection=owner, limit=1)
            equal(first["items"], members[:1], "captured owner order, not accidental map order")
            equal(first["total"], len(members), "fixed full match count")
            cursor = first["next_cursor"]
            request = {"op": "page", "cursor": cursor, "collection": collection, "caller": FOUNDER,
                       "filter": filter, "limit": 1, "byte_budget": 1048576}
            one = w.session.send(request).ok()
            retry = w.session.send(request).ok()
            equal({key: value for key, value in one.items() if key != "next_cursor"},
                  {key: value for key, value in retry.items() if key != "next_cursor"}, "retry keeps captured order/position")
            larger = w.session.send({**request, "limit": 1000}).ok()
            equal(larger["items"], members[1:], "limit changes only page boundary")
            equal(larger["collection_id"], first["collection_id"], "same captured immutable collection")
            wrong = "key_matches" if collection == "other_matches" else "other_matches"
            wrong_filter = {"keys": keys, "key_name": "spec_id"} if wrong == "key_matches" else {"keys": keys, "hit": hit}
            w.session.send({**request, "collection": wrong, "filter": wrong_filter}).err("invalid")
            w.session.send({**request, "caller": "foreign"}).err("invalid")
            w.session.send({"op": "release", "pin": pin}).ok()
            equal(w.session.send({**request, "limit": 1000}).ok()["items"], members[1:], "match cursor retains its own source pin")
        add(f"I4-{collection}-owner-order-purpose-retry-limit", matches)

    defects = ("caller", "filter", "collection", "duplicate", "unretained", "hit-included", "keys-disagree", "noncanonical", "extra")
    for defect in defects:
        def bad_descriptor(w: World, defect: str = defect) -> None:
            _, entries = populate(w)
            hit = ref(entries[0])
            filter = {"keys": {"spec_id": "shared"}, "hit": hit}
            members = [ref(entry) for entry in entries[1:]]
            p = {"format": "fvapi.dev.collection.v1", "version": 1, "collection": "other_matches", "caller_id": FOUNDER,
                 "filter": copy.deepcopy(filter), "members": members}
            if defect == "caller":
                p["caller_id"] = "foreign"
            elif defect == "filter":
                p["filter"] = {"keys": {"spec_id": "different"}, "hit": hit}
            elif defect == "collection":
                p["collection"] = "key_matches"
            elif defect == "duplicate":
                p["members"] = [members[0], members[0]]
            elif defect == "unretained":
                p["members"] = [{"id": "absent", "revision": 1}]
            elif defect == "hit-included":
                p["members"] = [hit]
            elif defect == "keys-disagree":
                p["filter"]["keys"]["artifact_sha256"] = entries[0]["subject"]["artifact_sha256"]
                filter = p["filter"]
            elif defect == "extra":
                p["unexpected"] = True
            data = canonical(p) + (b"\n" if defect == "noncanonical" else b"")
            owner = w.stage_blob(data)
            pin = w.pin()
            reply = w.session.send({"op": "page", "pin": pin, "collection": "other_matches", "caller": FOUNDER,
                                    "filter": filter, "limit": 1, "byte_budget": 1048576, "owner_collection": owner})
            equal(reply.header.get("decision"), "error", "invalid owner descriptor cannot bind/truncate/recompute a collection")
            equal(reply.header.get("error", {}).get("tag"), "invalid", "malformed descriptor is decided invalid")
            w.session.send({"op": "release", "pin": pin}).ok()
        add(f"I4-match-owner-descriptor-reject-{defect}", bad_descriptor, "V12/V13/E-M1")

    def empty(w: World) -> None:
        _, entries = populate(w)
        filter = {"keys": {"spec_id": "shared"}, "hit": ref(entries[0])}
        pin = w.pin()
        owner = descriptor(w, "other_matches", filter, [])
        page = w.page(pin, "other_matches", filter=filter, owner_collection=owner)
        equal((page["items"], page["total"], page["position"]), ([], 0, 0), "empty captured owner collection is a real final empty page")
        check("next_cursor" not in page, "empty collection has no false continuation")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("I4-match-empty-owner-collection", empty)

    for collection, filter, expected in (
        ("entries", {"id": "absent"}, "missing_entry"),
        ("entries", {"id": "alpha", "revision": 99}, "missing_entry"),
        ("entry-heads", {"id": "absent"}, "missing_entry"),
        ("attempts", {"row": id128(999), "revision": 1}, "missing_row"),
    ):
        def named_missing(w: World, collection: str = collection, filter: dict[str, Any] = filter, expected: str = expected) -> None:
            populate(w)
            pin = w.pin()
            w.session.send({"op": "page", "pin": pin, "collection": collection, "caller": FOUNDER,
                            "filter": filter, "limit": 1, "byte_budget": 1048576}).err(expected)
            w.session.send({"op": "release", "pin": pin}).ok()
        add(f"M1-named-missing-{collection}-{sha(canonical(filter))[:8]}", named_missing, "E-M1/V12")

    def absent_revision(w: World) -> None:
        row = w.batch([w.request()])[0]["result"]["row"]["payload"]
        pin = w.pin()
        w.session.send({"op": "page", "pin": pin, "collection": "attempts", "caller": FOUNDER,
                        "filter": {"row": row["id"], "revision": 2}, "limit": 1, "byte_budget": 1048576}).err("missing_row")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("M1-attempts-absent-revision-of-existing-row", absent_revision, "E-M1/V12")

    def missing_hit(w: World) -> None:
        _, entries = populate(w)
        filter = {"keys": {"spec_id": "shared"}, "hit": {"id": "absent", "revision": 1}}
        owner = descriptor(w, "other_matches", filter, [ref(entry) for entry in entries])
        pin = w.pin()
        w.session.send({"op": "page", "pin": pin, "collection": "other_matches", "caller": FOUNDER,
                        "filter": filter, "limit": 1, "byte_budget": 1048576, "owner_collection": owner}).err("missing_entry")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("M1-other-matches-absent-hit", missing_hit, "E-M1/V12")

    def unrestricted(w: World) -> None:
        pin = w.pin()
        for collection, filter in (("entries", {}), ("entry-heads", {}), ("rows_index", {}),
                                   ("spec", {"spec_id": "absent"}), ("digest", {"statement_digest": "sd1:" + "f" * 64}),
                                   ("subject", {"artifact_sha256": "f" * 64}), ("entries", {"revision": 99})):
            page = w.page(pin, collection, filter=filter)
            equal((page["items"], page["total"]), ([], 0), "unrestricted/non-named query is an empty success")
        w.session.send({"op": "release", "pin": pin}).ok()
    add("M1-unrestricted-and-non-named-filters-empty-success", unrestricted, "E-M1/V12")
    return out
