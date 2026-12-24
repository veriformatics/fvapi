#!/usr/bin/env python3
"""Mutation lifetime: one root-managed parent owns cells + /run scratch, including abrupt stops."""

import argparse
import json
import os
from pathlib import Path
import re
import shlex
import signal
import subprocess
import sys
import time
import uuid

ROOT = Path(__file__).resolve().parent.parent
PREFIX = "fvapi-mutation-"


def command(argv, **options):
    return subprocess.run(argv, stdin=subprocess.DEVNULL, capture_output=True,
                          text=True, check=False, **options)


def properties(unit):
    result = command(["sudo", "-n", "systemctl", "show", unit,
                      "--property=LoadState,ActiveState,SubState,Result,ExecMainCode,ExecMainStatus,ControlGroup,MemoryPeak,CPUUsageNSec,RuntimeDirectory,BindsTo,MainPID"])
    fields = dict(line.split("=", 1) for line in result.stdout.splitlines() if "=" in line)
    if result.returncode and fields.get("LoadState") != "not-found":
        raise ValueError(f"unit inspection {unit}: {result.stderr.strip()}")
    return fields


def current_unit():
    cgroup = next((line.split("::", 1)[1] for line in Path("/proc/self/cgroup").read_text().splitlines()
                   if line.startswith("0::")), "")
    unit = Path(cgroup).name
    return unit if cgroup.startswith("/fvapi_gate.slice/") and unit.endswith(".service") else None


def context():
    unit = os.environ.get("FVAPI_MUTATION_PARENT", "")
    scratch = Path(os.environ.get("FVAPI_MUTATION_SCRATCH", "/missing-mutation-scratch"))
    if not re.fullmatch(PREFIX + r"[0-9a-f]{24}\.service", unit) or current_unit() != unit:
        raise ValueError("mutation parent required: tools/mutation-parent.py -- COMMAND")
    directory = unit.removesuffix(".service")
    if scratch != Path("/run") / directory or scratch.is_symlink() or not scratch.is_dir():
        raise ValueError("parent scratch is not its systemd RuntimeDirectory")
    info = scratch.stat()
    if info.st_uid != os.getuid() or info.st_gid != os.getgid() or info.st_mode & 0o777 != 0o700:
        raise ValueError("parent scratch ownership/mode mismatch")
    state = properties(unit)
    if state.get("RuntimeDirectory") != directory or state.get("ActiveState") not in ("active", "activating"):
        raise ValueError("mutation parent RuntimeDirectory/lifetime unavailable")
    return unit, scratch


def stopped(unit):
    state = properties(unit)
    return state.get("LoadState") == "not-found"


def cleanup(parent, scratch):
    directory = parent.removesuffix(".service")
    if not re.fullmatch(PREFIX + r"[0-9a-f]{24}\.service", parent) or scratch != Path("/run") / directory:
        raise ValueError("invalid parent cleanup identity")
    if not scratch.exists():
        return 0
    prefix = "fvapi-cell-" + directory.removeprefix(PREFIX) + "-"
    units = []
    for receipt in scratch.glob("cell-*/unit.json"):
        record = json.loads(receipt.read_bytes())
        unit = record.get("unit", "")
        if not re.fullmatch(re.escape(prefix) + r"[0-9a-f]{16}\.service", unit):
            raise ValueError("cell receipt has a different parent identity")
        state = properties(unit)
        if state.get("LoadState") != "not-found" and parent not in state.get("BindsTo", "").split():
            # Still stop an owned name: a planted missing-BindsTo defect must not leak its cell.
            print(f"mutation-parent: missing cell lifetime binding: {unit}", file=sys.stderr)
        units.append(unit)
    if units:
        command(["sudo", "-n", "systemctl", "stop", *units])
        command(["sudo", "-n", "systemctl", "reset-failed", *units])
        deadline = time.monotonic() + 15
        remaining = list(units)
        while remaining and time.monotonic() < deadline:
            remaining = [unit for unit in remaining if not stopped(unit)]
            if remaining:
                time.sleep(0.05)
        if remaining:
            raise ValueError("cell cleanup incomplete: " + ",".join(remaining))
    return 0


def process_identity(pid):
    try:
        fields = (Path("/proc") / str(pid) / "stat").read_text().rsplit(") ", 1)[1].split()
        return fields[19] if fields[0] not in ("Z", "X") else None
    except (FileNotFoundError, ProcessLookupError, IndexError):
        return None


def supervise(owner, start, argv):
    if process_identity(owner) != start:
        return 125
    child = subprocess.Popen(argv, stdin=subprocess.DEVNULL, close_fds=True)
    while child.poll() is None:
        if process_identity(owner) != start:
            # The parent's failure path also runs ExecStopPost and removes RuntimeDirectory.
            return 125
        time.sleep(0.1)
    return child.returncode if child.returncode >= 0 else 128 - child.returncode


def run(argv, deadline, memory, receipt=None):
    if not argv:
        raise ValueError("parent command required")
    unit = PREFIX + uuid.uuid4().hex[:24] + ".service"
    scratch = Path("/run") / unit.removesuffix(".service")
    settings = {"Type": "oneshot", "User": str(os.getuid()), "Group": str(os.getgid()),
                "WorkingDirectory": str(Path.cwd()), "UMask": "0022",
                "RuntimeDirectory": scratch.name, "RuntimeDirectoryMode": "0700",
                "RuntimeDirectoryPreserve": "no", "KillMode": "control-group",
                "SendSIGKILL": "yes", "TimeoutStartSec": str(deadline) + "s",
                "TimeoutStopSec": "45s", "MemoryMax": memory,
                "ExecStopPost": shlex.join(["/usr/bin/python3", "-I", "-B", str(Path(__file__).resolve()),
                                            "cleanup", "--parent", unit, "--scratch", str(scratch)])}
    outer = current_unit()
    if outer:
        settings["BindsTo"] = outer
    environment = {key: value for key, value in os.environ.items()
                   if key in ("HOME", "PATH", "ELAN_HOME", "LAKE_HOME", "CI", "GITHUB_ACTIONS", "GITHUB_WORKSPACE")
                   or key.startswith("FVAPI_")}
    environment.update(FVAPI_MUTATION_PARENT=unit, FVAPI_MUTATION_SCRATCH=str(scratch))
    start = process_identity(os.getpid())
    if start is None:
        raise ValueError("controller process identity unavailable")
    launch = ["sudo", "-n", "systemd-run", "--quiet", "--wait", "--pipe", "--collect",
              "--expand-environment=no", "--unit=" + unit, "--slice=fvapi_gate.slice"]
    launch += ["--property=" + key + "=" + value for key, value in settings.items()]
    launch += ["--setenv=" + key + "=" + value for key, value in sorted(environment.items())]
    launch += ["--", "/usr/bin/python3", "-I", "-B", str(Path(__file__).resolve()), "supervise",
               "--owner", str(os.getpid()), "--start", start, "--", *argv]
    if receipt is not None:
        receipt.write_text(json.dumps({"unit": unit, "scratch": str(scratch),
                                       "controller": os.getpid(), "start": start}, sort_keys=True) + "\n")

    def interrupted(signum, _frame):
        raise InterruptedError(f"signal {signum}")

    handlers = {sig: signal.signal(sig, interrupted) for sig in (signal.SIGINT, signal.SIGTERM)}
    proc = None
    try:
        proc = subprocess.Popen(launch, stdin=subprocess.DEVNULL, close_fds=True)
        return proc.wait()
    finally:
        for sig in handlers:
            signal.signal(sig, signal.SIG_IGN)
        command(["sudo", "-n", "systemctl", "stop", unit])
        command(["sudo", "-n", "systemctl", "reset-failed", unit])
        if proc is not None and proc.poll() is None:
            proc.wait(timeout=60)
        for sig, handler in handlers.items():
            signal.signal(sig, handler)
        if scratch.exists() or not stopped(unit):
            raise ValueError("mutation parent cleanup incomplete")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode", required=True)
    execute = commands.add_parser("run")
    execute.add_argument("--deadline", type=int, default=21600)
    execute.add_argument("--memory", default="3G")
    execute.add_argument("--receipt", type=Path)
    execute.add_argument("argv", nargs=argparse.REMAINDER)
    child = commands.add_parser("supervise")
    child.add_argument("--owner", required=True, type=int)
    child.add_argument("--start", required=True)
    child.add_argument("argv", nargs=argparse.REMAINDER)
    stop = commands.add_parser("cleanup")
    stop.add_argument("--parent", required=True)
    stop.add_argument("--scratch", required=True, type=Path)
    args = parser.parse_args()
    if args.mode == "cleanup":
        return cleanup(args.parent, args.scratch)
    argv = args.argv[1:] if args.argv[:1] == ["--"] else args.argv
    if args.mode == "supervise":
        return supervise(args.owner, args.start, argv)
    if args.deadline < 1:
        raise ValueError("parent deadline must be positive")
    return run(argv, args.deadline, args.memory, args.receipt)


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"mutation-parent: {error}", file=sys.stderr)
        raise SystemExit(2) from error
