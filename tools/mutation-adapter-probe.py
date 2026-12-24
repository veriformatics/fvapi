#!/usr/bin/env python3
"""Adapter protocol controls: real process statuses + reports through the production adapter."""

from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
FAILED = "import json; print(json.dumps({'suite':'control','cases':1,'failures':1})); exit(1)"
CASES = [
    ("script", "assertion", "exit(1)", 1), ("script", "assertion-error", "raise AssertionError('observed')", 1),
    ("script", "suite-error", "[][0]", 2), ("script", "crash", "exit(9)", 3), ("script", "reported-crash", "exit(3)", 3),
    ("fail-line", "assertion", "import sys; print('FAIL control', file=sys.stderr); exit(1)", 1),
    ("fail-line", "unexplained", "exit(1)", 3), ("records", "assertion", FAILED, 1), ("records", "no-report", "exit(1)", 2),
    ("records", "crash", "exit(3)", 3),
    ("records", "silent-failure", "import json; print(json.dumps({'suite':'control','cases':1,'failures':1}))", 2),
    ("records", "malformed-record", "import json; print(json.dumps({'id':'control','errors':None})); " + FAILED, 2),
    ("records", "subject-traceback", "import json; print(json.dumps({'id':'control','result':'FAIL','errors':['mismatch'],"
     "'stdout':'Traceback (most recent call last):\\nOSError: payload'})); " + FAILED, 1),
    ("records", "suite-traceback", "print('Traceback (most recent call last):\\n  File test.py\\nFileNotFoundError: "
     "fixture'); " + FAILED, 2),
    ("records", "subject-signal", "import json; print(json.dumps({'id':'signal','cli_rc':143,'result':'FAIL'})); "
     + FAILED, 3)]
for protocol in ("script", "fail-line", "records"):
    CASES += [(protocol, "setup", "exit(2)", 2), (protocol, "spawn", None, 2),
              (protocol, "signal", "import os,signal; os.kill(os.getpid(), signal.SIGTERM)", 3)]
PASS = "import json; print(json.dumps({'suite':'control','cases':1,'failures':0}))"


def verdict(protocol, *commands):
    words = [word for command in commands for word in ("--", *command)][1:]
    return subprocess.run([sys.executable, "-I", "tools/mutation-test.py", protocol, *words], cwd=ROOT,
                          capture_output=True, text=True).returncode


def main():
    failed = 0
    for protocol, name, source, expected in CASES:
        clean = [sys.executable, "-c", PASS]
        planted = ["/fvapi-missing-adapter-input"] if source is None else [sys.executable, "-c", source]
        observed = verdict(protocol, clean, clean), verdict(protocol, clean, planted)
        if observed != (0, expected):
            print(f"mutation-adapter: classification {protocol}/{name}: {observed}, expected (0, {expected})",
                  file=sys.stderr)
            failed += 1
    print(f"mutation-adapter: {len(CASES)} protocol controls; failures={failed}")
    return int(failed > 0)


if __name__ == "__main__":
    sys.exit(main())
