"""Independent E-A24b/E-A25b descriptor/page consumer; no whole-manifest J1 encoding."""

from __future__ import annotations

import copy
import re
from typing import Any

from TestsU4.image import Image
from TestsU4.oracle import ID, N, P, SHA, canonical, dense_events, id128, sha
from TestsU4.transport import Reply, Session, attachment, check, equal

CAP = 16777216
EXPORT = ("nodes", "files", "data", "acknowledgments")
OBSERVATION = ("model", "counts", "events", "inodes", "bindings", "file_windows", "file_pending",
               "directory_windows", "directory_stable", "directory_pending", "directory_pending_bindings",
               "files", "data", "acknowledgments", "accepted")
SNAPSHOT = {"store_id", "generation", "last_operation", "last_request", "last_answer", "last_change_seq", "catalog_revision"}


def object_keys(value: Any, required: set[str], optional: set[str] | None = None) -> None:
    check(isinstance(value, dict) and required <= value.keys() <= required | (optional or set()), "closed diagnostic object")


def path_valid(path: Any) -> bool:
    if not isinstance(path, str):
        return False
    fixed = {"CURRENT", "LOCK", "records", "blobs", "tmp"}
    return path in fixed or re.fullmatch(r"(?:records|blobs)/[0-9a-f]{2}(?:/[0-9a-f]{62}|/\.fvapi-tmp-[0-9a-f]{32})?", path) is not None or re.fullmatch(r"(?:tmp/)?\.fvapi-tmp-[0-9a-f]{32}", path) is not None


def unique_order(values: list[Any], key: Any) -> None:
    keys = [key(value) for value in values]
    equal(keys, sorted(set(keys)), "diagnostic section unique canonical order")


class Transfer:
    def __init__(self, start: dict[str, Any], session: Session | None = None, *, byte_limit: int = CAP):
        self.start = copy.deepcopy(start)
        self.session = session
        self.byte_limit = byte_limit
        object_keys(start, {"transfer"}, {"snapshot", "include_unselected", "stop_id", "epoch", "after_sequence", "sequence", "model"})
        transfer = start["transfer"]
        object_keys(transfer, {"id", "kind", "chunk_bytes", "sections"})
        check(ID.accepts(transfer["id"]) and int(transfer["id"], 16) > 0, "positive checked diagnostic sequence rendered id128")
        check(isinstance(transfer["kind"], str) and transfer["kind"] in {"export", "observation"}, "closed transfer kind")
        check(P.accepts(transfer["chunk_bytes"]) and transfer["chunk_bytes"] <= 65536, "fixed positive transfer chunk bound")
        self.ident: str = transfer["id"]
        self.kind: str = transfer["kind"]
        self.chunk: int = transfer["chunk_bytes"]
        sections = EXPORT if self.kind == "export" else OBSERVATION
        check(isinstance(transfer["sections"], list), "diagnostic section inventory")
        for section in transfer["sections"]:
            object_keys(section, {"name", "total"})
            check(N.accepts(section["total"]), "bounded section count")
        equal([item["name"] for item in transfer["sections"]], list(sections), "exact transfer-kind inventory order, empty sections included")
        if self.kind == "export":
            object_keys(start, {"transfer", "snapshot", "include_unselected"}, {"stop_id"})
            snapshot = start["snapshot"]
            object_keys(snapshot, SNAPSHOT)
            check(ID.accepts(snapshot["store_id"]) and all(N.accepts(snapshot[key]) for key in SNAPSHOT - {"store_id"}), "snapshot id/counters")
            check(type(start["include_unselected"]) is bool, "export scope Boolean")
        else:
            object_keys(start, {"transfer", "epoch", "after_sequence", "sequence", "model"}, {"stop_id"})
            check(P.accepts(start["epoch"]) and N.accepts(start["after_sequence"]) and N.accepts(start["sequence"])
                  and start["after_sequence"] <= start["sequence"], "bounded named observation epoch interval")
            check(type(start["model"]) is bool, "model presence Boolean")
        if "stop_id" in start:
            check(P.accepts(start["stop_id"]), "positive frozen stop identity")
        self.totals: dict[str, int] = {item["name"]: item["total"] for item in transfer["sections"]}
        if self.kind == "observation":
            equal(self.totals["events"], start["sequence"] - start["after_sequence"], "E-A37 inventory counts the entire dense epoch")
            check(self.totals["events"] <= 65536, "retained whole epoch respects V11's event maximum before paging")
        self.items: dict[str, list[dict[str, Any]]] = {name: [] for name in sections}
        self.frontiers = dict.fromkeys(sections, 0)
        self.pages: dict[tuple[str, int], Reply] = {}
        self.parts: dict[int, bytes] = {}
        self.released = False
        self.acknowledged = False

    @classmethod
    def from_reply(cls, reply: Reply, session: Session | None = None, *, byte_limit: int = CAP) -> Transfer:
        start = reply.header["observation"] if "stopped" in reply.header else reply.ok()
        equal(reply.bodies, {}, "descriptor has no data attachments")
        equal(reply.header["blobs"], [], "descriptor has empty blob inventory")
        check(len(canonical(reply.header)) <= byte_limit, "complete descriptor fits diagnostic allowance")
        return cls(start, session, byte_limit=byte_limit)

    @property
    def complete(self) -> bool:
        return all(self.frontiers[name] == total for name, total in self.totals.items())

    def request(self, section: str, position: int) -> dict[str, Any]:
        return {"op": "diagnostic-page", "transfer_id": self.ident, "section": section, "position": position}

    def accept(self, reply: Reply, section: str, position: int) -> dict[str, Any]:
        check(not self.released and section in self.totals, "live transfer + declared section")
        result = reply.ok()
        object_keys(result, {"transfer_id", "section", "position", "total", "items"}, {"next_position"})
        equal((result["transfer_id"], result["section"], result["position"], result["total"]),
              (self.ident, section, position, self.totals[section]), "page identity/count/position never rebinds")
        check(N.accepts(result["position"]) and N.accepts(result["total"]), "page numeric constructors")
        items = result["items"]
        check(isinstance(items, list) and len(items) <= 1024 and all(isinstance(item, dict) for item in items), "complete section items, at most1024")
        end = position + len(items)
        check(position <= self.frontiers[section] and end <= result["total"], "delivered contiguous frontier, no skipped/extra items")
        if position < result["total"]:
            check(bool(items), "nonfinal section page makes progress")
        more = end < result["total"]
        equal("next_position" in result, more, "next exists iff section remains")
        if more:
            check(N.accepts(result["next_position"]), "next ordinal constructor")
            equal(result["next_position"], end, "next is ordinal end, never byte offset")
        check(len(reply.bodies) <= 1024, "page attachment count bound")
        check(len(canonical(reply.header)) + sum(len(data) for data in reply.bodies.values()) <= min(CAP, self.byte_limit),
              "complete canonical header+raw bytes, not only payload, fits page allowance")
        if section == "events":
            check(dense_events(self.start["after_sequence"], self.start["sequence"], items, position=position, complete=False),
                  "E-A37 unfiltered event page ordinals equal A+position+i+1")
        if section == "data":
            used = []
            for offset, item in enumerate(items, position):
                object_keys(item, {"file", "offset", "data"})
                check(ID.accepts(item["file"]) and ID.accepts(item["data"]) and N.accepts(item["offset"]), "data part scalar domains")
                check(item["data"] in reply.bodies, "part has its same-frame exact attachment")
                used.append(item["data"])
                data = reply.bodies[item["data"]]
                if offset in self.parts:
                    equal(self.parts[offset], data, "retry has byte-identical part")
                else:
                    self.parts[offset] = data
            equal(len(used), len(set(used)), "each part uses one different response-local attachment")
            equal(set(used), set(reply.bodies), "every raw page attachment referenced exactly once")
        else:
            equal(reply.bodies, {}, "metadata page carries no unreferenced bodies")
        key = section, position
        if key in self.pages:
            equal(reply.header, self.pages[key].header, "same page retry has identical header/ids/next")
            equal(reply.bodies, self.pages[key].bodies, "same page retry has identical raw bytes")
        else:
            self.pages[key] = copy.deepcopy(reply)
        old = self.frontiers[section]
        overlap = min(old - position, len(items))
        equal(items[:overlap], self.items[section][position:position + overlap], "overlapping retry preserves section bytes")
        if end > old:
            self.items[section].extend(copy.deepcopy(items[old - position:]))
            self.frontiers[section] = end
        return result

    def page(self, section: str, position: int, *, retry: bool = False) -> dict[str, Any]:
        assert self.session is not None
        result = self.accept(self.session.send(self.request(section, position)), section, position)
        if retry:
            self.accept(self.session.send(self.request(section, position)), section, position)
        return result

    def collect(self, *, retry: bool = True) -> None:
        for section, total in self.totals.items():
            while self.frontiers[section] < total:
                self.page(section, self.frontiers[section], retry=retry)
            self.page(section, total, retry=retry)
        check(self.complete, "every section delivered, not just its descriptor")
        self.maximal_pages()

    def maximal_pages(self) -> None:
        for (section, position), reply in self.pages.items():
            result = reply.header["result"]
            end = position + len(result["items"])
            if end == result["total"] or len(result["items"]) == 1024:
                continue
            candidate = copy.deepcopy(reply.header)
            following = copy.deepcopy(self.items[section][end])
            extra_bytes = 0
            if section == "data":
                if len(reply.bodies) == 1024:
                    continue
                ident = id128(1)
                while ident in reply.bodies:
                    ident = id128(int(ident, 16) + 1)
                following["data"] = ident
                data = self.parts[end]
                candidate["blobs"].append(attachment(ident, data))
                extra_bytes = len(data)
            candidate["result"]["items"].append(following)
            if end + 1 == result["total"]:
                candidate["result"].pop("next_position", None)
            else:
                candidate["result"]["next_position"] = end + 1
            size = len(canonical(candidate)) + sum(len(data) for data in reply.bodies.values()) + extra_bytes
            check(size > min(CAP, self.byte_limit), "page is the longest complete-item prefix fitting all declared limits")

    def files(self) -> dict[str, bytes]:
        check(self.complete, "partial transfer is not a complete artifact")
        descriptors = self.items["files"]
        ids: list[str] = []
        for descriptor in descriptors:
            object_keys(descriptor, {"id", "bytes", "sha256"})
            check(ID.accepts(descriptor["id"]) and int(descriptor["id"], 16) > 0 and N.accepts(descriptor["bytes"]) and SHA.accepts(descriptor["sha256"]), "positive checked whole-file identity + length/hash domains")
            ids.append(descriptor["id"])
        equal(len(ids), len(set(ids)), "whole-file identities unique")
        result: dict[str, bytes] = {}
        ordinal = 0
        for descriptor in descriptors:
            data = bytearray()
            expected_offset = 0
            while True:
                check(ordinal < len(self.items["data"]), "every complete file has all declared parts")
                part = self.items["data"][ordinal]
                equal((part["file"], part["offset"]), (descriptor["id"], expected_offset), "parts in files order, exact contiguous byte offsets")
                raw = self.parts[ordinal]
                amount = min(self.chunk, descriptor["bytes"] - expected_offset)
                equal(len(raw), amount, "fixed chunk_bytes, final shorter, zero-file exactly one zero part")
                data.extend(raw)
                ordinal += 1
                expected_offset += amount
                if expected_offset == descriptor["bytes"]:
                    break
            equal((len(data), sha(bytes(data))), (descriptor["bytes"], descriptor["sha256"]), "independent complete file length/hash")
            result[descriptor["id"]] = bytes(data)
        equal(ordinal, len(self.items["data"]), "no unreferenced/extra data parts")
        return result

    def acknowledgments(self) -> list[dict[str, Any]]:
        result = self.items["acknowledgments"]
        for item in result:
            object_keys(item, {"ticket", "generation"})
            check(ID.accepts(item["ticket"]) and N.accepts(item["generation"]), "ack ticket/generation domains")
        equal(len(result), len({item["ticket"] for item in result}), "success acknowledgment never duplicated")
        return copy.deepcopy(result)

    def image(self) -> Image:
        equal(self.kind, "export", "export section registry")
        files = self.files()
        image = Image(acknowledgments=self.acknowledgments())
        used: list[str] = []
        directories = set()
        nodes = self.items["nodes"]
        unique_order(nodes, lambda item: (len(item["path"].split("/")), item["path"].encode()))
        paths = set()
        for node in nodes:
            check(path_valid(node.get("path")), "owned V08a internal path")
            path = node["path"]
            check(path not in paths, "every namespace path appears once")
            paths.add(path)
            if "/" in path:
                check(path.rsplit("/", 1)[0] in directories, "parent directory precedes every child")
            kind = node.get("kind")
            if kind == "regular":
                object_keys(node, {"path", "kind", "file"})
                check(ID.accepts(node["file"]) and node["file"] in files, "node names a complete whole-file descriptor")
                if node["file"] not in used:
                    used.append(node["file"])
                image.files[path] = files[node["file"]]
            elif kind == "directory":
                object_keys(node, {"path", "kind"})
                directories.add(path)
                image.special[path] = {"kind": "directory"}
            else:
                equal(kind, "symlink", "closed namespace node kind")
                object_keys(node, {"path", "kind", "target"})
                check(isinstance(node["target"], str) and 1 <= len(node["target"].encode()) <= 4096, "symlink target text bound")
                image.special[path] = {"kind": "symlink", "target": node["target"]}
        equal(used, list(files), "file inventory follows first regular-node occurrence, no dropped/digest-dedup bytes")
        return image

    def observation(self) -> tuple[Reply, list[dict[str, Any]], list[str]]:
        equal(self.kind, "observation", "observation section registry")
        files = self.files()
        values = self.items
        used: list[str] = []

        def image(value: Any) -> dict[str, Any]:
            object_keys(value, {"inode", "device", "type", "file"})
            check(N.accepts(value["inode"]) and N.accepts(value["device"]) and ID.accepts(value["file"]), "inode identity domains")
            check(value["file"] in files, "every inode version names a complete whole-file descriptor")
            if value["file"] not in used:
                used.append(value["file"])
            return {key: value[key] for key in ("inode", "device", "type")} | {"data": value["file"]}

        def binding(value: Any) -> dict[str, Any]:
            object_keys(value, {"parent", "name", "inode"})
            check(N.accepts(value["parent"]) and N.accepts(value["inode"]), "binding identities")
            check(isinstance(value["name"], str) and value["name"] not in {"", ".", ".."}
                  and "/" not in value["name"] and chr(0) not in value["name"], "single safe binding component")
            return copy.deepcopy(value)

        result: dict[str, Any] = {"sequence": self.start["sequence"], "counts": copy.deepcopy(values["counts"]),
                                  "events": copy.deepcopy(values["events"])}
        check(dense_events(self.start["after_sequence"], self.start["sequence"], values["events"]),
              "E-A37 complete epoch has S-A events with exact A+i+1 ordinals")
        if self.start["model"]:
            equal(len(values["model"]), 1, "complete model control record")
            control = values["model"][0]
            object_keys(control, {"root", "parent", "lock", "selector"})
            inodes = [image(item) for item in values["inodes"]]
            bindings = [binding(item) for item in values["bindings"]]
            unique_order(inodes, lambda item: item["inode"])
            unique_order(bindings, lambda item: (item["parent"], item["name"].encode()))
            windows = []
            unique_order(values["file_windows"], lambda item: item["inode"])
            for window in values["file_windows"]:
                object_keys(window, {"inode", "pending"}, {"stable"})
                check(N.accepts(window["inode"]) and N.accepts(window["pending"]), "file window identities/counts")
                value: dict[str, Any] = {"inode": window["inode"], "pending": []}
                if "stable" in window:
                    value["stable"] = image(window["stable"])
                windows.append(value)
            unique_order(values["file_pending"], lambda item: (item["inode"], item["position"]))
            by_inode = {item["inode"]: item for item in windows}
            for version in values["file_pending"]:
                object_keys(version, {"inode", "position", "image"})
                check(version["inode"] in by_inode and N.accepts(version["position"]), "declared file version window")
                pending = by_inode[version["inode"]]["pending"]
                equal(version["position"], len(pending), "file pending versions have no missing/extra positions")
                pending.append(image(version["image"]))
            for original, value in zip(values["file_windows"], windows, strict=True):
                equal(len(value["pending"]), original["pending"], "all file pending versions retained")
            directories = []
            unique_order(values["directory_windows"], lambda item: item["directory"])
            for window in values["directory_windows"]:
                object_keys(window, {"directory", "stable", "pending"})
                check(all(N.accepts(window[key]) for key in window), "directory counts/identity domains")
                directories.append({"directory": window["directory"], "stable": [], "pending": []})
            by_directory = {item["directory"]: item for item in directories}
            unique_order(values["directory_stable"], lambda item: (item["directory"], item["position"]))
            for item in values["directory_stable"]:
                object_keys(item, {"directory", "position", "binding"})
                check(item["directory"] in by_directory and N.accepts(item["position"]), "known stable directory position")
                stable = by_directory[item["directory"]]["stable"]
                equal(item["position"], len(stable), "stable directory positions exact")
                stable.append(binding(item["binding"]))
            unique_order(values["directory_pending"], lambda item: (item["directory"], item["version"]))
            counts: dict[tuple[int, int], int] = {}
            for item in values["directory_pending"]:
                object_keys(item, {"directory", "version", "count"})
                check(item["directory"] in by_directory and N.accepts(item["version"]) and N.accepts(item["count"]), "known pending directory version")
                pending = by_directory[item["directory"]]["pending"]
                equal(item["version"], len(pending), "directory version order includes empty alternatives")
                pending.append([])
                counts[(item["directory"], item["version"])] = item["count"]
            unique_order(values["directory_pending_bindings"], lambda item: (item["directory"], item["version"], item["position"]))
            for item in values["directory_pending_bindings"]:
                object_keys(item, {"directory", "version", "position", "binding"})
                check((item["directory"], item["version"]) in counts and N.accepts(item["position"]), "declared pending directory version/position")
                pending = by_directory[item["directory"]]["pending"][item["version"]]
                equal(item["position"], len(pending), "pending directory binding positions exact")
                pending.append(binding(item["binding"]))
            for original, value in zip(values["directory_windows"], directories, strict=True):
                equal((len(value["stable"]), len(value["pending"])), (original["stable"], original["pending"]), "directory stable/pending counts exact")
                for position, version in enumerate(value["pending"]):
                    equal(len(version), counts[(value["directory"], position)], "every directory version binding retained")
            result["model"] = {**copy.deepcopy(control), "live": {"inodes": inodes, "bindings": bindings},
                                 "files": windows, "directories": directories}
        else:
            for section in OBSERVATION[:11]:
                if section not in {"counts", "events"}:
                    equal(values[section], [], "non-model observation has no invented model windows")
        equal(used, list(files), "observation descriptors follow first image.file occurrence")
        metadata = [attachment(ident, data) for ident, data in files.items()]
        result["attachments"] = metadata
        accepted = []
        for position, item in enumerate(values["accepted"]):
            object_keys(item, {"position", "ticket"})
            equal(item["position"], position, "complete saved accepted-ticket order")
            check(ID.accepts(item["ticket"]), "accepted ticket identity")
            accepted.append(item["ticket"])
        equal(len(accepted), len(set(accepted)), "accepted identities unique")
        reply = Reply({"op": "observe", "decision": "ok", "result": result, "blobs": metadata}, files)
        if self.start["model"]:
            from TestsU4.crash_oracle import observation
            observation(reply, after_sequence=self.start["after_sequence"])
        return reply, self.acknowledgments(), accepted

    def release(self, *, ack: bool = True) -> None:
        assert self.session is not None
        if ack:
            check(self.complete, "only fully delivered transfer can be acknowledged")
        result = self.session.send({"op": "diagnostic-release", "transfer_id": self.ident, "ack": ack}).ok()
        equal(result, {"transfer_id": self.ident, "state": "complete" if ack else "aborted"}, "explicit complete/aborted diagnostic release")
        self.released = True
        self.acknowledged = ack


def normalized_observation(reply: Reply) -> Any:
    value = copy.deepcopy(reply.ok())
    value.pop("attachments", None)

    def visit(item: Any) -> Any:
        if isinstance(item, dict):
            if set(item) == {"inode", "device", "type", "data"}:
                return {key: visit(child) for key, child in item.items() if key != "data"} | {"bytes": reply.bodies[item["data"]]}
            return {key: visit(child) for key, child in item.items()}
        if isinstance(item, list):
            return [visit(child) for child in item]
        return item
    return visit(value)


def export(session: Session, *, include_unselected: bool = False, paged: bool = True) -> tuple[Image, dict[str, Any]]:
    reply = session.send({"op": "export", "include_unselected": include_unselected, "paged": paged})
    if "transfer" not in reply.ok():
        check(not paged, "forced paged export always returns a descriptor")
        return Image.from_export(reply), reply.ok()["snapshot"]
    transfer = Transfer.from_reply(reply, session)
    transfer.collect()
    image = transfer.image()
    transfer.release()
    return image, transfer.start["snapshot"]
