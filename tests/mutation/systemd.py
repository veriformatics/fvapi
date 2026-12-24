#!/usr/bin/env python3
"""X′ controls of both profiles: each boundary assertion passes clean + fires on its planted defect;
a cancelled, killed or orphaned run leaves no unit, process or scratch."""

import importlib.util
import json
from pathlib import Path
import signal
import socket
import subprocess
import sys
import threading
import time

SPEC = importlib.util.spec_from_file_location("mutation_support", Path(__file__).with_name("support.py"))
if SPEC is None or SPEC.loader is None:
    raise ValueError("control support unavailable")
S = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(S)
CELL = S.CELL
PARENT = CELL.lifetime()
# Each profile's capability set as the kernel prints it + its first process.
STATED = {"p7b-systemd-v1": (0, "tini"), "p7b-systemd-pidns": (1 << 40, "python3")}
CAPABILITIES = ["CapInh", "CapPrm", "CapEff", "CapBnd", "CapAmb"]


def probes(identity, hidden, port):
    """(assertion, predicate inside the cell, unit settings that plant its defect, planted first process)."""
    bits, first = STATED[identity]
    declared = " ".join(CELL.PROFILES[identity]["capabilities"])
    return [
        ("unbound", "not Path('/scratch/escape/secret').exists()",
         {"extra_bind": CELL.unit_bind(hidden, "/scratch/escape")}, None),
        ("network", f"socket.socket().connect_ex(('127.0.0.1',{port})) != 0", {"PrivateNetwork": "no"}, None),
        ("hostname", "socket.gethostname() == 'fvapi-cell'", {"ProtectHostname": "no"}, None),
        ("capabilities", f"all(int(fields[name],16) == {bits} for name in {CAPABILITIES})",
         {"CapabilityBoundingSet": f"{declared} CAP_CHOWN".strip()}, None),
        ("no-new-privileges", "fields['NoNewPrivs'].strip() == '1'",
         {"NoNewPrivileges": "no", "RestrictSUIDSGID": "no", "PrivateDevices": "no"}, None),
        ("pid1", f"Path('/proc/1/comm').read_text().strip() == '{first}'", {},
         "stage" if first == "tini" else "tini")]


def boundary(work):
    inputs, hidden = work / "inputs", work / "unbound"
    inputs.mkdir()
    hidden.mkdir()
    (hidden / "secret").write_text("positive control: present outside the cell\n")
    if socket.gethostname() == "fvapi-cell":
        raise ValueError("the hostname plant needs another host name")
    server = socket.create_server(("127.0.0.1", 0))
    done = threading.Event()

    def accept():
        while not done.is_set():
            try:
                server.accept()[0].close()
            except OSError:
                return

    thread = threading.Thread(target=accept, daemon=True)
    thread.start()
    port = server.getsockname()[1]
    profiles = {identity: CELL.make_profile(identity=identity) for identity in STATED}
    try:
        socket.create_connection(("127.0.0.1", port), timeout=2).close()
        for identity, profile in profiles.items():
            for name, predicate, patch, pid1 in probes(identity, hidden, port):
                code = ("import socket\nfrom pathlib import Path\n"
                        "fields=dict(line.split(':',1) for line in Path('/proc/self/status').read_text().splitlines() if ':' in line)\n"
                        f"if not ({predicate}): raise SystemExit('boundary:{name}')\n")
                argv = ["python3", "-I", "-B", "-c", code]
                log = work / f"{identity}-{name}"
                clean = S.ControlRunner(profile, work).run(
                    S.request(f"{name}-clean", inputs, argv, log_out=f"{log}.clean.log"))
                if clean["status"] != "pass":
                    raise ValueError(f"{identity} {name} clean: {clean}")
                plant = S.ControlRunner(profile, work, patch, pid1).run(
                    S.request(f"{name}-plant", inputs, argv, log_out=f"{log}.plant.log"))
                if plant["terminal"] != {"kind": "exit", "rc": 1} or \
                        f"boundary:{name}" not in Path(f"{log}.plant.log").read_text():
                    raise ValueError(f"{identity} {name} plant did not fire: {plant}")
                print(f"boundary {identity} {name}: clean passes, plant fires", flush=True)
    finally:
        done.set()
        server.shutdown(socket.SHUT_RDWR)
        server.close()
        thread.join(timeout=2)
    mounted = profiles[CELL.PROFILE]
    for tree in (mounted["rootfs"], mounted["toolchain"], *(tool["tree"] for tool in mounted["tools"])):
        if CELL.tree_sha256(Path(tree["path"]), installed=tree is mounted["toolchain"]) != tree["sha256"]:
            raise ValueError("a control changed an immutable mounted tree: " + tree["path"])


def worker(work):
    inputs = work / "worker-inputs"
    inputs.mkdir()
    code = ("import pathlib,subprocess,time\n"
            "subprocess.Popen(['bash','-c','trap \\\"\\\" TERM; exec sleep 300'],start_new_session=True)\n"
            "pathlib.Path('.lake/ready').write_text('ready')\n"
            "time.sleep(300)\n")
    runner = S.ControlRunner(json.loads((work.parent / "profile.json").read_bytes()), work)
    result = runner.run(S.request("lifecycle-worker", inputs, ["python3", "-I", "-B", "-c", code]))
    raise ValueError(f"lifecycle worker ended before its cancellation: {result['terminal']}")


def until(predicate, seconds, label):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        value = predicate()
        if value:
            return value
        time.sleep(0.05)
    raise ValueError("lifecycle deadline: " + label)


def remove_scratch(scratch):
    token = scratch.name.removeprefix(PARENT.PREFIX)
    if scratch.parent != Path("/run") or len(token) != 24 or any(c not in "0123456789abcdef" for c in token):
        raise ValueError("planted scratch cleanup identity mismatch")
    # Unlinking the preserved top-level directory needs /run's owner, not the directory's owner.
    result = PARENT.command(["sudo", "-n", "rm", "-rf", "--", str(scratch)])
    if result.returncode or scratch.exists():
        raise ValueError("planted scratch cleanup failed")


def interrupted(name, work, parent_path):
    """One running cell, cut off as `name` says; what of it remains."""
    receipt = work / "parent.json"
    argv = [sys.executable, "-I", "-B", str(parent_path), "run", "--deadline", "300", "--receipt", str(receipt),
            "--", sys.executable, "-I", "-B", str(Path(__file__).resolve()), "worker", "--work", str(work)]
    unit = parent_unit = scratch = None
    with (work / "controller.log").open("wb") as log:
        proc = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=log, stderr=log, close_fds=True)
    try:
        until(receipt.exists, 15, "parent receipt")
        parent = json.loads(receipt.read_bytes())
        parent_unit, scratch = parent["unit"], Path(parent["scratch"])
        ready = until(lambda: list(scratch.glob("cell-*/lake/ready")) if scratch.exists() else [], 150, "cell ready")
        unit = json.loads((ready[0].parent.parent / "unit.json").read_bytes())["unit"]
        cgroup = Path("/sys/fs/cgroup") / PARENT.properties(unit)["ControlGroup"].lstrip("/")
        pids = {int(raw): PARENT.process_identity(int(raw)) for path in cgroup.rglob("cgroup.procs")
                for raw in path.read_text().splitlines()}
        if len(pids) < 3:
            raise ValueError("positive control: PID 1 + the worker + its detached child must run")
        if name == "cancel":
            proc.send_signal(signal.SIGTERM)
        elif name == "controller-sigkill":
            proc.kill()
        else:
            killed = PARENT.command(["sudo", "-n", "systemctl", "kill", "--kill-whom=main", "--signal=SIGKILL",
                                     parent_unit])
            if killed.returncode:
                raise ValueError("parent SIGKILL plant failed: " + killed.stderr)
        proc.wait(timeout=75)
        until(lambda: PARENT.stopped(parent_unit), 75, "parent stop + ExecStopPost completion")
        until(lambda: PARENT.stopped(unit), 15, "cell unit cleanup")
        until(lambda: all(PARENT.process_identity(pid) != start for pid, start in pids.items()), 15, "process cleanup")
        return not scratch.exists()
    finally:
        if proc.poll() is None:
            proc.terminate()
            proc.wait(timeout=75)
        for owned in (parent_unit, unit):
            if owned is not None:
                PARENT.command(["sudo", "-n", "systemctl", "stop", owned])
                PARENT.command(["sudo", "-n", "systemctl", "reset-failed", owned])
        if parent_unit is not None:
            until(lambda: PARENT.stopped(parent_unit), 75, "final parent cleanup")
        if scratch is not None and scratch.exists():
            remove_scratch(scratch)


def lifecycle(work):
    profile = CELL.make_profile()
    # Lifetimes need no Lean: an empty tree stands in for the 3.0 GB each worker would hash.
    empty = work / "no-toolchain"
    empty.mkdir()
    profile["toolchain"] = {"path": str(empty), "sha256": CELL.tree_sha256(empty)}
    (work / "profile.json").write_text(json.dumps(profile))
    source = S.ROOT / "tools/mutation-parent.py"
    for name in ("cancel", "controller-sigkill", "parent-sigkill", "scratch-plant"):
        directory, parent_path = work / name, source
        directory.mkdir()
        if name == "scratch-plant":
            before, after = '"RuntimeDirectoryPreserve": "no"', '"RuntimeDirectoryPreserve": "yes"'
            if source.read_text().count(before) != 1:
                raise ValueError("lifecycle plant anchor changed")
            parent_path = directory / "parent-plant.py"
            parent_path.write_text(source.read_text().replace(before, after))
        if interrupted(name, directory, parent_path) != (name != "scratch-plant"):
            raise ValueError(f"lifecycle {name}: scratch " + ("absent under its plant" if name == "scratch-plant"
                                                              else "left behind"))
        print(f"lifecycle {name}: no unit or process left, scratch " +
              ("kept by its plant" if name == "scratch-plant" else "removed"), flush=True)


if __name__ == "__main__":
    raise SystemExit(S.main({"boundary": boundary, "lifecycle": lifecycle, "worker": worker}))
