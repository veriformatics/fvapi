"""K01–K04 persistence choices constructed after a real V16 pause."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from TestsU4.image import Image
from TestsU4.oracle import ID, N, P, accepts, dense_events, id128, rec
from TestsU4.transport import CALLS, Reply, check, equal

ROLES = {"store", "root_parent", "root", "lock", "records", "blobs", "tmp", "record_shard", "blob_shard",
         "object_temp", "object_final", "generation_temp", "generation_final", "current_temp", "current", "reused_orphan"}
FD_FIELDS = {"description", "fd", "inode"}
OPEN_FIELDS = {"parent", "name", "flags"}
PUBLISH_FIELDS = {"source_parent", "source", "target_parent", "target", "flags"}
OPERANDS = {
    "open_root": OPEN_FIELDS, "open_directory": OPEN_FIELDS, "create_file": OPEN_FIELDS | {"mode"}, "read_file": OPEN_FIELDS,
    "mkdir": {"parent", "name", "mode"}, "stat": FD_FIELDS, "read": FD_FIELDS | {"requested"}, "write": FD_FIELDS | {"requested"},
    "sync_file": FD_FIELDS, "close": FD_FIELDS, "sync_directory": FD_FIELDS, "lock": FD_FIELDS | {"flags"},
    "publish_rename": PUBLISH_FIELDS, "publish_link": PUBLISH_FIELDS, "replace_current": PUBLISH_FIELDS,
    "unlink_temp": OPEN_FIELDS, "entropy": {"requested", "flags"},
}


@dataclass
class Choice:
    persistence: dict[str, Any]
    attachments: list[tuple[str, bytes]]
    image: Image
    selector: dict[str, Any] | None


def observation(reply: Reply, *, after_sequence: int = 0) -> tuple[dict[str, Any], dict[str, bytes]]:
    if "stopped" in reply.header:
        obs = reply.header["observation"]
    else:
        obs = reply.ok()
    check(isinstance(obs, dict), "model observation object")
    equal(set(obs), {"sequence", "counts", "events", "model", "attachments"}, "closed model observation")
    equal(obs["attachments"], reply.header["blobs"], "observation/outer attachments metadata")
    check(N.accepts(obs["sequence"]), "observation natural sequence")
    check(isinstance(obs["counts"], list) and all(isinstance(entry, dict) for entry in obs["counts"]), "syscall count array")
    check(isinstance(obs["events"], list) and all(isinstance(event, dict) for event in obs["events"]), "event array")
    for entry in obs["counts"]:
        equal(set(entry), {"call", "role", "attempts", "ok", "errors"}, "closed syscall count")
        check(isinstance(entry["call"], str) and entry["call"] in CALLS and isinstance(entry["role"], str) and entry["role"] in ROLES, "closed count call/role")
        check(all(N.accepts(entry[field]) for field in ("attempts", "ok", "errors")), "count integers, not Boolean aliases")
        check(entry["ok"] + entry["errors"] <= entry["attempts"], "completed target results do not exceed native attempts")
    for event in obs["events"]:
        check({"kind", "seq"} <= event.keys(), "event discriminants")
        check(isinstance(event["kind"], str) and event["kind"] in {"call_before", "call_after", "phase", "completion"}, "closed event kind")
        check(P.accepts(event["seq"]), "positive event sequence")
        members = {"call_before": {"call_id", "call", "role", "occurrence", "operands"},
                   "call_after": {"call_id", "call", "role", "occurrence", "result"},
                   "phase": {"hook", "role", "occurrence"}, "completion": {"ticket", "generation", "status"}}
        equal(set(event), {"seq", "kind"} | members[event["kind"]], "closed event members")
        if event["kind"] != "completion":
            check(isinstance(event["role"], str) and event["role"] in ROLES, "owned closed event role")
        if event["kind"] in ("call_before", "call_after"):
            check(isinstance(event["call"], str) and event["call"] in CALLS, "closed logical syscall")
            check(P.accepts(event["call_id"]) and P.accepts(event["occurrence"]), "positive native call/attempt identifiers")
            if event["call"] == "entropy":
                equal(event["role"], "store", "E-A12 entropy role")
        if event["kind"] == "call_before":
            args, call = event["operands"], event["call"]
            check(isinstance(args, dict), "native operands object")
            equal(set(args), OPERANDS[call], "exact S-table operands")
            for field in set(args) - {"flags", "name", "source", "target"}:
                check(N.accepts(args[field]), "natural native operand")
            for field in set(args) & {"name", "source", "target"}:
                value = args[field]
                check(isinstance(value, str) and bool(value) and value not in {".", ".."} and "/" not in value and chr(0) not in value, "single no-traversal component")
            if "requested" in args:
                check(0 < args["requested"] <= (16 if call == "entropy" else 2**30), "bounded positive IO request")
            if "mode" in args:
                equal(args["mode"], 0o700 if call == "mkdir" else 0o600, "explicit restrictive creation mode")
            if "flags" in args:
                flags = []
                if call in ("open_root", "open_directory"):
                    flags = ["O_RDONLY", "O_DIRECTORY", "O_CLOEXEC", "O_NOFOLLOW"]
                elif call == "create_file":
                    flags = ["O_WRONLY", "O_CREAT", "O_EXCL", "O_CLOEXEC", "O_NOFOLLOW"]
                elif call == "read_file":
                    flags = ["O_RDWR" if event["role"] == "lock" else "O_RDONLY", "O_CLOEXEC", "O_NOFOLLOW", "O_NONBLOCK"]
                elif call == "publish_rename":
                    flags = ["RENAME_NOREPLACE"]
                elif call == "lock":
                    flags = ["LOCK_EX", "LOCK_NB"]
                equal(args["flags"], flags, "exact symbolic S flags/order")
            if call in ("publish_rename", "publish_link", "replace_current"):
                equal(args["source_parent"], args["target_parent"], "same pinned publication parent")
        if event["kind"] == "call_after":
            result = event["result"]
            check(isinstance(result, dict) and type(result.get("ok")) is bool, "native result Boolean constructor")
            equal(set(result), {"ok", "value"} if result["ok"] else {"ok", "errno"}, "closed native call result")
            check(N.accepts(result["value"]) if result["ok"] else P.accepts(result["errno"]), "native result numeric domain")
        if event["kind"] == "phase":
            check(P.accepts(event["occurrence"]), "positive phase occurrence")
            equal(event["role"], "store", "E-A12 phase hook role")
        if event["kind"] == "completion":
            check(ID.accepts(event["ticket"]) and N.accepts(event["generation"]), "completion ticket/generation domains")
            check(isinstance(event["status"], str) and event["status"] in {"ok", "known_not_committed", "indeterminate"}, "completion status")
    model = obs["model"]
    check(isinstance(model, dict), "model windows object")
    equal(set(model), {"root", "parent", "lock", "live", "files", "directories", "selector"}, "closed model windows")
    check(all(N.accepts(model[field]) for field in ("root", "parent", "lock")), "model identity integers")
    selector = model["selector"]
    check(isinstance(selector, dict) and {"initialized", "renamed", "root_barrier"} <= selector.keys()
          and selector.keys() <= {"initialized", "renamed", "root_barrier", "durable", "replacement"}, "closed selector window")
    check(all(type(selector[field]) is bool for field in ("initialized", "renamed", "root_barrier")), "selector Boolean constructors")
    for field in ("durable", "replacement"):
        if field in selector:
            value = selector[field]
            check(isinstance(value, dict) and set(value) == {"inode", "generation", "number"}, "selector identity members")
            check(N.accepts(value["inode"]) and N.accepts(value["number"]) and accepts(rec("generation"), value["generation"]), "selector numeric/reference domains")
    live = model["live"]
    check(isinstance(live, dict) and set(live) == {"inodes", "bindings"}, "closed live namespace")
    check(isinstance(live["inodes"], list) and isinstance(live["bindings"], list), "live inode/binding arrays")

    def inode_image(value: Any) -> None:
        check(isinstance(value, dict) and set(value) == {"inode", "device", "type", "data"}, "closed inode image")
        check(N.accepts(value["inode"]) and N.accepts(value["device"]), "inode/device numeric domains")
        check(isinstance(value["type"], str) and value["type"] in {"regular", "directory", "symlink"}, "inode node type")
        check(ID.accepts(value["data"]), "inode exact-byte attachment id")

    def bindings(values: Any) -> None:
        check(isinstance(values, list), "binding array")
        for value in values:
            check(isinstance(value, dict) and set(value) == {"parent", "name", "inode"}, "closed binding")
            check(N.accepts(value["parent"]) and N.accepts(value["inode"]), "binding numeric domains")
            name = value["name"]
            check(isinstance(name, str) and bool(name) and name not in {".", ".."} and "/" not in name and chr(0) not in name, "single binding component")
        order = [(value["parent"], value["name"].encode()) for value in values]
        equal(order, sorted(set(order)), "binding order/unique names")

    for image in live["inodes"]:
        inode_image(image)
    bindings(live["bindings"])
    check(isinstance(model["files"], list) and isinstance(model["directories"], list), "persistence window arrays")
    for window in model["files"]:
        check(isinstance(window, dict) and {"inode", "pending"} <= window.keys()
              and window.keys() <= {"inode", "stable", "pending"}, "closed file window")
        check(N.accepts(window["inode"]) and isinstance(window["pending"], list), "file window identity/versions")
        for image in ([window["stable"]] if "stable" in window else []) + window["pending"]:
            inode_image(image)
            equal(image["inode"], window["inode"], "same-inode file versions")
    for window in model["directories"]:
        check(isinstance(window, dict) and set(window) == {"directory", "stable", "pending"}, "closed directory window")
        check(N.accepts(window["directory"]) and isinstance(window["pending"], list), "directory identity/versions")
        for version in [window["stable"], *window["pending"]]:
            bindings(version)
            check(all(value["parent"] == window["directory"] for value in version), "directory version belongs to its identity")
    for kind, key in (("inodes", "inode"),):
        identities = [item[key] for item in model["live"][kind]]
        equal(identities, sorted(set(identities)), "model inode identity order")
    for key, ident in (("files", "inode"), ("directories", "directory")):
        values = [item[ident] for item in model[key]]
        equal(values, sorted(set(values)), "model window identity order")
    used: set[str] = set()
    for image in model["live"]["inodes"]:
        check(image["data"] in reply.bodies, "model exact inode bytes attached")
        used.add(image["data"])
    for window in model["files"]:
        for image in ([window["stable"]] if "stable" in window else []) + window["pending"]:
            check(image["data"] in reply.bodies, "stable/pending exact inode bytes attached")
            used.add(image["data"])
    equal(used, set(reply.bodies), "every observation attachment is referenced")
    count_order = [(item["call"], item["role"]) for item in obs["counts"]]
    equal(count_order, sorted(set(count_order)), "closed count order/uniqueness")
    check(dense_events(after_sequence, obs["sequence"], obs["events"]), "E-A37 complete event density; inline implicit A=0")
    return obs, reply.bodies


def selector_target(selector: dict[str, Any], current: str) -> tuple[str, dict[str, Any] | None]:
    replacement = selector.get("replacement")
    if replacement is not None and selector["renamed"] and selector["root_barrier"]:
        current = "new"
    selected = (replacement or selector.get("durable")) if current == "new" else selector.get("durable")
    check(current != "new" or (selected is not None and (replacement is None or selector["renamed"])),
          "new selector denotes the exposed replacement or sealed durable baseline")
    return current, selected


def choose(reply: Reply, *, current: str = "old", names: str = "stable", torn: str | None = None,
           fill: bytes = b"\x00", after_sequence: int = 0) -> Choice:
    """Complete choice; a reassembled epoch supplies its explicit acknowledged prefix."""
    obs, bodies = observation(reply, after_sequence=after_sequence)
    model = obs["model"]
    selector = model["selector"]
    # A31: sealed old/new labels alias the captured durable target, never its predecessor.
    current, selected = selector_target(selector, current)
    inodes = {item["inode"]: item for item in model["live"]["inodes"]}
    files: list[dict[str, Any]] = []
    selected_bytes: dict[int, bytes] = {}
    attachments: list[tuple[str, bytes]] = []
    torn_done = False
    # Names selected live may expose unbarriered orphans; their bytes can tear.
    live_bindings = {(binding["parent"], binding["name"]): binding["inode"] for binding in model["live"]["bindings"]}
    role_by_inode: dict[int, str] = {}
    for event in obs["events"]:
        operands = event.get("operands", {})
        if "inode" in operands:
            role_by_inode[operands["inode"]] = event.get("role", "")
        if event["kind"] == "call_before" and event.get("call") == "create_file":
            binding = live_bindings.get((operands["parent"], operands["name"]))
            if binding is not None:
                role_by_inode[binding] = event["role"]
    for window in model["files"]:
        inode = window["inode"]
        if "stable" in window:
            files.append({"inode": inode, "persist": "stable"})
            selected_bytes[inode] = bodies[window["stable"]["data"]]
            continue
        live_image = inodes.get(inode)
        role = role_by_inode.get(inode)
        should_tear = (not torn_done and torn is not None and live_image is not None
                       and live_image["type"] == "regular" and (torn == "any" or role == torn))
        if should_tear:
            assert live_image is not None
            data = bodies[live_image["data"]]
            prefix = data[: len(data) // 2]
            if fill != b"":
                prefix += fill * (len(data) - len(prefix))
            ident = id128(990001 + len(attachments))
            attachments.append((ident, prefix))
            files.append({"inode": inode, "persist": "image", "image": ident})
            selected_bytes[inode] = prefix
            torn_done = True
        elif names == "live" and live_image is not None:
            # K01 admits exact live bytes for an unbarriered same inode too.
            ident = id128(990001 + len(attachments))
            data = bodies[live_image["data"]]
            attachments.append((ident, data))
            files.append({"inode": inode, "persist": "image", "image": ident})
            selected_bytes[inode] = data
        else:
            files.append({"inode": inode, "persist": "absent"})
    directories: list[dict[str, Any]] = []
    chosen_bindings: dict[tuple[int, str], int] = {}
    for window in model["directories"]:
        directory = window["directory"]
        known = {binding["name"] for binding in window["stable"]}
        known |= {binding["name"] for version in window["pending"] for binding in version}
        known |= {name for parent, name in live_bindings if parent == directory}
        stable = {binding["name"]: binding["inode"] for binding in window["stable"]}
        chosen = {name: live_bindings[(directory, name)] for name in known if (directory, name) in live_bindings} if names == "live" else stable
        if directory == model["root"] and "CURRENT" in known and (selector["initialized"] or selected is not None):
            if selected is None:
                chosen.pop("CURRENT", None)
            else:
                chosen["CURRENT"] = selected["inode"]
        names_out = []
        for name in sorted(known, key=lambda item: item.encode()):
            binding = {"name": name}
            if name in chosen:
                binding["inode"] = chosen[name]
                chosen_bindings[(directory, name)] = chosen[name]
            names_out.append(binding)
        directories.append({"directory": directory, "names": names_out})
    image = Image()
    # Root/parent reachability is additionally checked by the driver's choice relation.
    visited: set[int] = set()
    def walk(directory: int, prefix: str) -> None:
        if directory in visited:
            return
        visited.add(directory)
        for (parent, name), inode in sorted(chosen_bindings.items(), key=lambda item: (item[0][0], item[0][1].encode())):
            if parent != directory:
                continue
            path = f"{prefix}/{name}" if prefix else name
            metadata = inodes.get(inode)
            if metadata is None:
                continue
            if metadata["type"] == "directory":
                image.special[path] = {"kind": "directory"}
                walk(inode, path)
            elif metadata["type"] == "symlink":
                data = selected_bytes.get(inode, bodies.get(metadata["data"], b""))
                image.special[path] = {"kind": "symlink", "target": data.decode("utf-8", "replace")}
            elif inode in selected_bytes:
                image.files[path] = selected_bytes[inode]
    walk(model["root"], "")
    if torn is not None:
        check(torn_done, f"positive torn-file control: unsynced {torn} inode observed")
    return Choice({"files": files, "directories": directories, "current": current}, attachments, image, selected)


def count(obs: dict[str, Any], call: str, role: str | None = None) -> int:
    return sum(item["attempts"] for item in obs["counts"] if item["call"] == call and (role is None or item["role"] == role))


def stopped(reply: Reply, *, hook: str, occurrence: int) -> dict[str, Any]:
    equal(reply.header.get("decision"), "pending", "cut returns pending, never fabricated completion")
    check("stopped" in reply.header and "result" not in reply.header and "error" not in reply.header, "stopped closed variant")
    stop = reply.header["stopped"]
    equal(stop["hook"], hook, "reached exact hook")
    equal(stop["occurrence"], occurrence, "reached exact occurrence")
    check(type(stop["stop_id"]) is int and stop["stop_id"] > 0, "positive stop id")
    observation(reply)
    return stop
