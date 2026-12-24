#!/usr/bin/env python3
"""P7b systemd cells: keyed read-only trees, fixed caps, parent-owned scratch, pinned classification."""

import functools
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import tempfile
import threading
import time

SCHEMA = "fvapi.mutation.cell.v1"
PROFILE = "p7b-systemd-v1"
EXECUTION = {"manager": "systemd", "user_namespace": "initial", "pid1": "tini", "capabilities": [],
             "hostname": "fvapi-cell", "memory": "cgroup-total", "time": "service-start-includes-setup"}
# The PID-namespace variant (X′, user ruling): the test harness itself is PID 1 and sets the
# namespace's last PID, which needs this one capability; no reaper stands beside it.
PROFILES = {PROFILE: EXECUTION,
            "p7b-systemd-pidns": dict(EXECUTION, pid1="stage", capabilities=["CAP_CHECKPOINT_RESTORE"])}
CORE_ENV = {
    "PATH": "/opt/python/bin:/opt/jq/bin:/opt/lean/bin:/usr/bin:/bin",
    "HOME": "/home/cell", "TMPDIR": "/tmp", "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
    "LEAN_STACK_SIZE_KB": "65536", "LEAN_NUM_THREADS": "2", "LEAN_IMPORT_WORKERS": "1",
    "TZ": "UTC", "SOURCE_DATE_EPOCH": "0",
}
MARKER = b"FVAPI_MUTATION_CELL_STARTED_v1\n"


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def sha256(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for data in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(data)
    return h.hexdigest()


def tree_manifest(path, installed=False):
    """lstat recursion: membership, modes, empty dirs and link targets are first-class inputs.

    A tree this harness writes may share no file with the outside: a hard link there would be a
    second writable name. The installed toolchain is only ever mounted read-only; other projects
    may link its files, and its bytes are hashed all the same.
    """
    root = Path(path)
    entries = []
    inodes = {}

    def visit(node, relative):
        info = node.lstat()
        mode = stat.S_IMODE(info.st_mode)
        if stat.S_ISLNK(info.st_mode):
            entries.append([relative, "symlink", mode, os.readlink(node)])
        elif stat.S_ISREG(info.st_mode):
            inode = (info.st_dev, info.st_ino)
            if inode in inodes:
                first, links, count = inodes[inode]
                inodes[inode] = (first, links, count + 1)
                entries.append([relative, "hardlink", mode, first])
            else:
                inodes[inode] = (relative, info.st_nlink, 1)
                entries.append([relative, "file", mode, sha256(node)])
        elif stat.S_ISDIR(info.st_mode):
            entries.append([relative, "directory", mode, None])
            for child in sorted(node.iterdir(), key=lambda p: os.fsencode(p.name)):
                visit(child, child.name if relative == "." else relative + "/" + child.name)
        else:
            raise ValueError(f"tree contains unsupported node: {relative}")

    visit(root, ".")
    for first, links, count in inodes.values():
        if links != count and not installed:
            raise ValueError(f"tree has an unbound hardlink alias: {root}: {first}")
    return sorted(entries, key=lambda entry: os.fsencode(str(entry[0])))


def tree_sha256(path, installed=False):
    return hashlib.sha256(canonical(tree_manifest(path, installed))).hexdigest()


def safe_relative(value):
    path = Path(value)
    if not value or path.is_absolute() or any(p in (".", "..") for p in path.parts):
        raise ValueError(f"invalid relative path: {value}")
    return path


def view_directory(view, relative):
    current = view
    for component in safe_relative(str(relative)).parts:
        current = current / component
        if current.is_symlink() or (current.exists() and not current.is_dir()):
            raise ValueError(f"synthetic mount parent is not a real directory: {relative}")
        current.mkdir(exist_ok=True)
    return current


def positive(value, name):
    if type(value) is not int or value < 1:
        raise ValueError(f"{name}: positive integer required")
    return value


def tree_ref(value):
    if set(value) != {"path", "sha256"}:
        raise ValueError("tree reference requires path + sha256")
    path = Path(value["path"])
    digest = value["sha256"]
    if not path.is_absolute() or not path.is_dir() or path.is_symlink():
        raise ValueError(f"tree reference is not an absolute directory: {path}")
    if not isinstance(digest, str) or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
        raise ValueError(f"tree reference sha256: {path}")
    return path, digest


def copy_tree(source, destination):
    # GNU cp preserves the validated input shape; reflinks avoid copying immutable artifact bytes.
    destination.mkdir(parents=True)
    subprocess.run(["cp", "-a", "--reflink=auto", str(source) + "/.", str(destination)],
                   check=True, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)


def lifetime():
    path = Path(__file__).resolve().parent / "mutation-parent.py"
    spec = importlib.util.spec_from_file_location("fvapi_mutation_parent", path)
    if spec is None or spec.loader is None:
        raise ValueError("mutation parent helper unavailable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def unit_word(value):
    # systemd list properties use C-quoted words, not shell quoting.
    return '"' + "".join(chr(b) if 32 <= b < 127 and chr(b) not in '\\"' else f"\\x{b:02x}"
                         for b in os.fsencode(value)) + '"'


def unit_bind(source, target):
    return unit_word(str(source)) + ":" + unit_word(target)


def invocation_of(cell, profile_id=PROFILE):
    artifacts = cell.get("artifacts")
    return {"mutant": cell.get("mutant"), "stage": cell.get("stage"),
            "sandbox_profile": profile_id, "key_manifest_refs": cell.get("key_manifest_refs"),
            "inputs_sha256": cell.get("inputs", {}).get("sha256"),
            "artifacts_sha256": artifacts.get("sha256") if artifacts else None,
            "artifact_invalidation": cell.get("artifact_invalidation")}


def invalidate_artifacts(lake, manifest, mutant_file):
    if not isinstance(manifest, dict) or not {"modules", "executables"} <= set(manifest) or set(manifest) - {
            "modules", "executables", "paths"}:
        raise ValueError("mutant build requires complete module/executable artifact_invalidation")
    modules = manifest["modules"]
    executables = manifest["executables"]
    extra_paths = manifest.get("paths", [])
    if not isinstance(modules, list) or mutant_file not in modules or not isinstance(executables, list) or not isinstance(
            extra_paths, list) or not all(isinstance(value, str) for value in [*modules, *executables, *extra_paths]):
        raise ValueError("artifact_invalidation must include the mutated module and string paths")
    removed = []

    def discard(path):
        if not path.parent.resolve().is_relative_to(lake.resolve()):
            raise ValueError("artifact invalidation parent escapes worker tree")
        if path.is_dir() and not path.is_symlink():
            shutil.rmtree(path)
        else:
            path.unlink()
        removed.append(str(path.relative_to(lake)))

    for filename in sorted(set(modules)):
        relative = safe_relative(filename)
        if relative.suffix != ".lean":
            raise ValueError("artifact_invalidation modules must be source-relative Lean files")
        module = relative.with_suffix("")
        for prefix in (lake / "build/lib/lean", lake / "build/ir"):
            parent = prefix / module.parent
            if not parent.resolve().is_relative_to(lake.resolve()):
                raise ValueError("artifact invalidation parent escapes worker tree")
            if parent.is_dir():
                for output in parent.glob(module.name + ".*"):
                    discard(output)
    for name in sorted(set(executables)):
        relative = safe_relative(name)
        if len(relative.parts) != 1:
            raise ValueError("artifact_invalidation executable must be one target name")
        parent = lake / "build/bin"
        if not parent.resolve().is_relative_to(lake.resolve()):
            raise ValueError("artifact invalidation binary parent escapes worker tree")
        for output in [parent / name, *parent.glob(name + ".*")]:
            if output.exists() or output.is_symlink():
                discard(output)
    for name in extra_paths:
        relative = safe_relative(name)
        if not relative.parts or relative.parts[0] != "build":
            raise ValueError("additional invalidation paths must be build-relative artifact nodes")
        output = lake / relative
        if output.exists() or output.is_symlink():
            discard(output)
    return sorted(set(removed))


@functools.lru_cache(maxsize=1)
def runtime_factory():
    """One instance per process: it hashes the toolchain + the userspace once."""
    path = Path(__file__).resolve().parent / "mutation-runtime.py"
    spec = importlib.util.spec_from_file_location("fvapi_mutation_runtime", path)
    if spec is None or spec.loader is None:
        raise ValueError("profile factory unavailable")
    runtime = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runtime)
    return runtime


HASHED = set()  # the profile trees this process hashed itself: no runner hashes them again


def make_profile(tools=None, identity=PROFILE):
    profile = runtime_factory().make_profile(tools, identity)
    HASHED.update((tree["path"], tree["sha256"]) for tree in
                  (profile["rootfs"], profile["toolchain"], *(tool["tree"] for tool in profile["tools"])))
    return profile


def snapshot(root, destination, paths, lakefile, ignore, mode):
    """A stage's complete keyed sources in a directory of their own; the lakefile = its projection.
    Copies keep links + empty directories, each a keyed input; `mode` = the modes a key names."""
    for name in sorted(set(paths)):
        relative = safe_relative(name)
        source = root / relative
        if not source.exists() and not source.is_symlink():
            continue  # absence is keyed
        parent = destination
        for part in relative.parts[:-1]:
            parent /= part
            if parent.is_symlink() or (parent.exists() and not parent.is_dir()):
                raise ValueError(f"source snapshot parent is not a real directory: {name}")
            parent.mkdir(exist_ok=True)
        target = parent / relative.name
        if source.is_symlink():
            if target.is_symlink():
                target.unlink()
            target.symlink_to(source.readlink())
        elif source.is_dir():
            shutil.copytree(source, target, symlinks=True, dirs_exist_ok=True, ignore=ignore)
        else:
            shutil.copy2(source, target)
    (destination / "lakefile.lean").write_text(lakefile)
    for node in [destination, *destination.rglob("*")]:
        if not node.is_symlink():
            node.chmod(mode(node.stat().st_mode))
    return {"path": str(destination), "sha256": tree_sha256(destination)}


class Selector:
    """The pinned engine behind one long-lived process per thread: its import costs seconds."""

    def __init__(self, argv, environment):
        if not isinstance(argv, list) or not argv or not all(isinstance(v, str) for v in argv):
            raise ValueError("selector: nonempty argv required")
        self.argv, self.environment = argv, environment
        self.local = threading.local()

    def ask(self, command, *paths):
        child = getattr(self.local, "child", None)
        if child is None:
            child = subprocess.Popen([*self.argv, "serve"], env=self.environment, stdin=subprocess.PIPE,
                                     stdout=subprocess.PIPE)
            self.local.child = child
        if child.stdin is None or child.stdout is None:
            raise ValueError("selector pipes")
        try:
            child.stdin.write(canonical([command, *map(str, paths)]) + b"\n")
            child.stdin.flush()
            line = child.stdout.readline()
        except OSError as error:
            raise ValueError(f"selector {command}: {error}") from error
        try:
            return json.loads(line)
        except ValueError as error:
            raise ValueError(f"selector {command}: no answer, rc {child.poll()}") from error


class Runner:
    def __init__(self, profile, selector, environment, output_root):
        if profile.get("id") not in PROFILES or profile.get("execution") != PROFILES[profile["id"]]:
            raise ValueError(f"unqualified profile identity/semantics: {profile.get('id')}")
        self.profile = profile
        self.selector = Selector(selector, environment)
        self.output_root = Path(output_root).resolve()
        self.verified = set(HASHED)
        self.parent = lifetime()
        self.parent_unit, self.scratch_root = self.parent.context()
        for tool in ("sudo", "systemd-run", "systemctl", "journalctl"):
            if shutil.which(tool) is None:
                raise ValueError(f"setup: {tool} unavailable; profile incomplete")

    def verify_tree(self, value, installed=False):
        path, want = tree_ref(value)
        cache_key = (str(path), want)
        if cache_key not in self.verified:
            got = tree_sha256(path, installed)
            if got != want:
                raise ValueError(f"tree sha256 mismatch: {path}: {got} != {want}")
            self.verified.add(cache_key)
        return path

    @staticmethod
    def tool_layout(tool):
        target = tool["target"]
        name = tool.get("name")
        if name is None and target in ("/opt/python", "/opt/jq"):
            return target, None
        if not isinstance(name, str) or not name or name in (".", "..") or not name.isascii() or not all(
                c.isalnum() or c in "_.-" for c in name):
            raise ValueError("invalid pinned tool name")
        expected = {"python": "/opt/python", "jq": "/opt/jq"}.get(name, "/workspace/.tools/" + name)
        if target != expected:
            raise ValueError(f"unsupported pinned tool mount: {target}")
        return target, "python3" if name == "python" else name

    def bindings(self):
        self.verify_tree(self.profile["rootfs"])
        mounts = [(self.verify_tree(self.profile["toolchain"], installed=True), "/opt/lean")]
        targets = {"/opt/lean"}
        for tool in self.profile.get("tools", []):
            target, _ = self.tool_layout(tool)
            if target in targets:
                raise ValueError(f"duplicate pinned tool mount: {target}")
            targets.add(target)
            mounts.append((self.verify_tree(tool["tree"]), target))
        return mounts

    def systemd_settings(self, view, lake, deadline, memory):
        mounts = [*self.bindings(), (view, "/workspace")]
        uid, gid = os.getuid(), os.getgid()
        private = f"rw,mode=0700,uid={uid},gid={gid}"
        capabilities = " ".join(self.profile["execution"]["capabilities"])
        return {
            "Type": "oneshot", "RemainAfterExit": "yes", "User": str(uid), "Group": str(gid),
            "SupplementaryGroups": "", "RootDirectory": str(self.verify_tree(self.profile["rootfs"])),
            "WorkingDirectory": "/workspace", "UMask": "0022", "PrivateUsers": "no",
            "PrivateNetwork": "yes", "PrivateDevices": "yes", "PrivateIPC": "yes",
            "PrivateMounts": "yes", "PrivatePIDs": "yes", "ProtectHostname": "private:fvapi-cell",
            "ProtectSystem": "strict", "MountAPIVFS": "yes", "NoNewPrivileges": "yes",
            "CapabilityBoundingSet": capabilities, "AmbientCapabilities": capabilities, "RestrictSUIDSGID": "yes",
            "TemporaryFileSystem": "/tmp:rw,mode=1777 /home/cell:" + private +
                                   " /scratch:" + private + " /run:" + private,
            "BindReadOnlyPaths": " ".join(unit_bind(source, target) for source, target in mounts),
            "BindPaths": unit_bind(lake, "/workspace/.lake"),
            "MemoryAccounting": "yes", "CPUAccounting": "yes", "MemoryMax": str(memory),
            "MemorySwapMax": "0",  # a host with swap would let a cell outgrow its cap
            "TasksMax": "512", "TimeoutStartSec": str(deadline) + "s", "TimeoutStopSec": "10s",
            "KillMode": "control-group", "SendSIGKILL": "yes", "BindsTo": self.parent_unit,
            "LimitCORE": "0", "LimitNOFILE": "4096", "LimitFSIZE": "1G", "LimitSTACK": "64M",
            "StandardInput": "null", "StandardOutput": "journal", "StandardError": "journal",
            "LogRateLimitIntervalSec": "0",
        }

    def init_command(self, env, argv):
        # env clears PID 1 too: /proc/1/environ never exposes manager environment.
        tini = ["/usr/bin/tini", "--"] if self.profile["execution"]["pid1"] == "tini" else []
        return ["/usr/bin/env", "-i", *[key + "=" + value for key, value in sorted(env.items())],
                *tini, "/bin/bash", "-c",
                'umask 022; mkdir -p /run/user || exit 125; command -v -- "$1" >/dev/null || exit 127; '
                'printf "FVAPI_MUTATION_CELL_STARTED_v1\\n"; exec "$@"', "fvapi-cell", *argv]

    def execute_unit(self, work, view, lake, argv, env, deadline, memory, log):
        token = hashlib.sha256(os.fsencode(str(work))).hexdigest()[:16]
        parent_token = self.parent_unit.removeprefix("fvapi-mutation-").removesuffix(".service")
        unit = "fvapi-cell-" + parent_token + "-" + token + ".service"
        settings = self.systemd_settings(view, lake, deadline, memory)
        receipt = work / "unit.json.tmp"
        receipt.write_bytes(canonical({"unit": unit, "parent": self.parent_unit}) + b"\n")
        receipt.replace(work / "unit.json")
        command = ["sudo", "-n", "systemd-run", "--quiet", "--no-block", "--expand-environment=no",
                   "--unit=" + unit, "--slice=fvapi_gate.slice"]
        command += ["--property=" + key + "=" + value for key, value in settings.items()]
        command += ["--", *self.init_command(env, argv)]
        state, raw, detail = {}, b"", b""
        started, error = time.monotonic(), None
        # An abrupt end of this process leaves the unit to the parent's stop hook (BindsTo + cleanup).
        pause = 0.02
        try:
            created = self.parent.command(command)
            if created.returncode:
                raise ValueError(f"unit create rc {created.returncode}: {created.stderr.strip()}")
            while True:
                state = self.parent.properties(unit)
                if state.get("SubState") in ("exited", "failed"):
                    break
                if state.get("LoadState") == "not-found":
                    raise ValueError("cell unit disappeared before its terminal record")
                if time.monotonic() - started > deadline + 20:
                    raise ValueError("cell unit did not terminate within fixed deadline + stop grace")
                time.sleep(pause)
                pause = min(pause * 1.3, 0.5)  # each look is a call to the service manager
            captured = subprocess.run(["sudo", "-n", "journalctl", "--no-pager", "-u", unit,
                                       "_TRANSPORT=stdout", "-o", "cat"], stdin=subprocess.DEVNULL,
                                      capture_output=True, check=False)
            if captured.returncode:
                raise ValueError("cell journal unavailable")
            raw = captured.stdout
            full = subprocess.run(["sudo", "-n", "journalctl", "--no-pager", "-u", unit, "-o", "cat"],
                                  stdin=subprocess.DEVNULL, capture_output=True, check=False)
            if full.returncode:
                raise ValueError("cell setup journal unavailable")
            detail = full.stdout
        except (ValueError, OSError) as exc:
            error = str(exc)
        finally:
            self.parent.command(["sudo", "-n", "systemctl", "stop", unit])
            self.parent.command(["sudo", "-n", "systemctl", "reset-failed", unit])
            stop_deadline = time.monotonic() + 15
            while not self.parent.stopped(unit) and time.monotonic() < stop_deadline:
                time.sleep(0.05)
            clean = self.parent.stopped(unit)
        authentic = raw.startswith(MARKER)
        payload = raw[len(MARKER):] if authentic else raw
        log.write_bytes(payload)
        if error or not clean:
            detail += ("\n" + (error or "cell cleanup incomplete")).encode()
        (work / "setup.log").write_bytes(detail)
        cause = state.get("Result")
        code, status = state.get("ExecMainCode"), int(state.get("ExecMainStatus", "0"))
        rc = status if code == "1" else -status if code in ("2", "3") else None
        kind = "timeout" if cause == "timeout" else "resource" if cause == "oom-kill" else "exit"
        if error or not clean or not authentic or rc in (126, 127) or code not in ("1", "2", "3") or cause not in (
                "success", "exit-code", "signal", "core-dump", "timeout", "oom-kill"):
            kind = "launcher-error"
        metadata = {"wall_ms": round((time.monotonic() - started) * 1000),
                    "memory_peak_bytes": int(state.get("MemoryPeak", "0")),
                    "cpu_ns": int(state.get("CPUUsageNSec", "0")), "host": os.uname().nodename,
                    "unit": unit, "parent_unit": self.parent_unit, "unit_state": state,
                    "unit_properties": settings, "memory_mode": "cgroup-total", "cleanup": clean}
        return {"kind": kind, "rc": rc if authentic else None}, metadata

    def prepare_tool_mounts(self, view):
        for tool in self.profile.get("tools", []):
            target, alias = self.tool_layout(tool)
            source = self.verify_tree(tool["tree"])
            if target.startswith("/workspace/"):
                relative = safe_relative(target.removeprefix("/workspace/"))
                view_directory(view, relative.parent)
                mountpoint = view / relative
                if mountpoint.is_symlink() or (mountpoint.exists() and (
                        not mountpoint.is_dir() or any(mountpoint.iterdir()))):
                    raise ValueError(f"tool mount hides a declared input: {target}")
                mountpoint.mkdir(parents=True, exist_ok=True)
            if alias is not None:
                entrypoint = source / "bin" / alias
                if not entrypoint.is_symlink() and not entrypoint.is_file():
                    raise ValueError(f"tool entrypoint missing: {alias}")
                view_directory(view, Path(".tools/bin"))
                destination = view / ".tools/bin" / alias
                if destination.exists() or destination.is_symlink():
                    raise ValueError(f"tool alias hides a declared input: {alias}")
                virtual = target + "/bin/" + alias
                destination.symlink_to(os.path.relpath(virtual, "/workspace/.tools/bin"))

    def engine(self, command, *paths):
        result = self.selector.ask(command, *paths)
        if command == "apply":
            if result.get("status") != "applied":
                raise ValueError(f"selector apply: {result.get('reason')}")
        elif result.get("status") not in ("pass", "killed", "unviable", "downstream-unviable",
                                          "inconclusive", "setup", "error"):
            raise ValueError("selector classifier status")
        return result

    def run(self, cell):
        stage = cell["stage"]
        deadline = positive(stage["deadline_s"], "deadline_s")
        memory = positive(stage["memory_mib"], "memory_mib") * 1024**2
        argv = stage["argv"]
        if not isinstance(argv, list) or not argv or not all(isinstance(v, str) and "\0" not in v for v in argv):
            raise ValueError("stage argv: nonempty string array required")
        env = dict(CORE_ENV, FVAPI_MUTATION_CELL_PROFILE=self.profile["id"])
        additions = stage.get("env", {})
        for key, value in additions.items():
            if not isinstance(key, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", key) or key in env or not isinstance(value, str) or "\0" in value:
                raise ValueError(f"stage env overrides fixed core or has invalid entry: {key}")
            env[key] = value
        inputs = self.verify_tree(cell["inputs"])
        artifacts = cell.get("artifacts")
        if artifacts is not None:
            artifacts = self.verify_tree(artifacts)
        # Validate immutable sources before any writable worker exists. .lake is always fresh scratch.
        input_lake = inputs / ".lake"
        if input_lake.exists() and (input_lake.is_symlink() or not input_lake.is_dir() or any(input_lake.iterdir())):
            raise ValueError("inputs .lake must be absent or an empty directory")
        record = {"schema": SCHEMA, "id": cell["id"], "invocation": invocation_of(cell, self.profile["id"])}
        with tempfile.TemporaryDirectory(prefix="cell-", dir=self.scratch_root) as temporary:
            work = Path(temporary)
            view, lake = work / "inputs", work / "lake"
            copy_tree(inputs, view)
            (view / ".lake").mkdir(exist_ok=True)
            self.prepare_tool_mounts(view)
            if artifacts is None:
                lake.mkdir()
            else:
                copy_tree(artifacts, lake)
            (lake / "build").mkdir(exist_ok=True)
            (lake / "config").mkdir(exist_ok=True)
            mutant = cell.get("mutant")
            if mutant is not None:
                relative = safe_relative(mutant["file"])
                source = view / relative
                if not source.resolve().is_relative_to(view.resolve()):
                    raise ValueError("mutated source resolves outside the declared input tree")
                if not source.is_file() or source.is_symlink() or source.stat().st_nlink != 1:
                    raise ValueError("mutated source must be a declared independent regular file")
                mutation_file = work / "mutant.json"
                mutation_file.write_bytes(canonical(mutant))
                changed = work / "changed.lean"
                self.engine("apply", mutation_file, source, changed)
                shutil.copymode(source, changed)
                changed.replace(source)
                if stage["kind"] == "build":
                    # H2's import graph supplies every importer/exe; traces prove none of them.
                    record["invalidation_removed"] = invalidate_artifacts(
                        lake, cell.get("artifact_invalidation"), mutant["file"])
            log = work / "cell.log"
            terminal, metrics = self.execute_unit(work, view, lake, argv, env, deadline, memory, log)
            # The unmutated snapshot, never the view: the engine applies the edits itself.
            request = {**cell["classification"], "stage": stage, "terminal": terminal, "mutant": mutant,
                       "log": str(log), "sources": str(inputs)}
            if mutant is not None and stage["kind"] == "build" and terminal["kind"] == "exit" and terminal["rc"]:
                request["ranges"] = cell["ranges"]()
            request_path = work / "classify.json"
            request_path.write_bytes(canonical(request))
            result = self.engine("classify", request_path)
            record.update(terminal=terminal, log_sha256=sha256(log), **result)
            record["provenance"] = metrics
            if stage["kind"] == "build" and record["status"] == "pass" and cell.get("artifacts_out") is not None:
                destination = Path(cell["artifacts_out"])
                if not destination.is_absolute() or destination.exists() or destination.is_symlink():
                    raise ValueError("artifacts_out must be a new absolute path")
                destination = destination.resolve()
                if not destination.is_relative_to(self.output_root) and \
                        not destination.is_relative_to(self.scratch_root):
                    raise ValueError("artifacts_out must be under output_root")
                if destination.is_relative_to(inputs.resolve()) or (
                        artifacts is not None and destination.is_relative_to(artifacts.resolve())):
                    raise ValueError("artifacts_out overlaps an immutable input")
                if destination.parent.stat().st_dev == lake.stat().st_dev:
                    lake.rename(destination)  # the cell is gone: its tree is this process's alone
                else:
                    copy_tree(lake, destination)
                artifact_ref = {"path": str(destination), "sha256": tree_sha256(destination)}
                self.verified.add((artifact_ref["path"], artifact_ref["sha256"]))
                record["outputs"] = {"artifacts": artifact_ref}
            log_out = cell.get("log_out")
            if log_out is not None:
                shutil.copyfile(log, log_out)
                shutil.copyfile(work / "setup.log", str(log_out) + ".unit")
        return record
