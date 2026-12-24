#!/usr/bin/env python3
"""A suite's commands as a mutation stage: 0 pass, 1 observed assertion, 2 setup, 3 crash. A failure of
the suite itself never becomes a kill.
Usage: mutation-test.py PROTOCOL COMMAND [ARG …] [-- COMMAND [ARG …]] …; the first nonzero verdict ends
the stage. Protocols: script = the exit code is the verdict; fail-line = 1 counts with a FAIL line on
stderr; records = the JSON records of the output decide, the exit code only has to agree."""

import json
import os
import re
import signal
import subprocess
import sys


def broke(transcript):
    """An uncaught Python exception that is no assertion, unless a record quotes it as the subject's."""
    for block in re.split(r"(?m)^Traceback \(most recent call last\):\n", transcript)[1:]:
        terminal = next((line for line in block.splitlines() if line and not line[0].isspace()), "")
        if not re.match(r"^AssertionError(?::|$)", terminal):
            return True
    return False


def script(rc, stdout, stderr):
    if rc == 1 and broke(stdout + "\n" + stderr):
        return 2
    return rc if rc in (0, 1, 2) else 3


def fail_line(rc, stdout, stderr):
    return script(rc, stdout, stderr) if rc != 1 or "FAIL " in stderr else 3


def records(rc, stdout, stderr):
    if rc == 3:
        return 3
    reports, found = [], []
    for line in stdout.splitlines():
        try:
            value = json.loads(line)
        except ValueError:
            continue
        if isinstance(value, dict):
            found.append(value)
            if "suite" in value:
                reports.append(value)
    if any(type(r.get("cli_rc")) is int and (r["cli_rc"] < 0 or r["cli_rc"] >= 128) for r in found):
        return 3
    # The producer normalizes a fixture's OSError to FAIL/1. Its own errors are distinct from the
    # captured output of the subject, whose absent or malformed bytes stay assertion failures.
    if any("errors" in r and not isinstance(r["errors"], list) for r in found):
        return 2
    if any(r.get("result") == "SETUP" or any(
            isinstance(error, str) and re.match(r"^malformed record: \[(?:Errno|WinError) [0-9]+\]", error)
            for error in r.get("errors", [])) for r in found):
        return 2
    if broke(stdout + stderr) or rc == 2 or not reports or "missing worker result" in stdout:
        return 2
    if rc not in (0, 1) or any(type(r.get("cases")) is not int or r["cases"] < 1 or
                             type(r.get("failures")) is not int for r in reports):
        return 2
    failures = sum(r["failures"] for r in reports)
    return int(failures > 0) if bool(rc) == bool(failures) else 2


PROTOCOLS = {"script": script, "fail-line": fail_line, "records": records}


def execute(argv, env):
    proc = subprocess.Popen(argv, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            text=True, errors="replace", start_new_session=True)
    try:
        stdout, stderr = proc.communicate()
        return proc.returncode, stdout, stderr
    finally:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.wait()


def run(protocol, commands, env=None):
    for argv in commands:
        rc, stdout, stderr = execute(argv, env)
        sys.stdout.write(stdout)
        sys.stderr.write(stderr)
        verdict = 3 if rc < 0 or rc >= 128 else PROTOCOLS[protocol](rc, stdout, stderr)
        if verdict:
            return verdict
    return 0


def guarded(main):
    """Only a protocol's explicit assertion earns credit: an exception here is setup."""
    try:
        sys.exit(main())
    except Exception as error:
        print(f"mutation-adapter: setup: {type(error).__name__}: {error}", file=sys.stderr)
        sys.exit(2)


def main():
    protocol, commands = sys.argv[1], [[]]
    for word in sys.argv[2:]:
        if word == "--":
            commands.append([])
        else:
            commands[-1].append(word)
    if protocol not in PROTOCOLS or not all(commands):
        raise ValueError("mutation-test.py PROTOCOL COMMAND [ARG …] [-- COMMAND …]")
    return run(protocol, commands)


if __name__ == "__main__":
    guarded(main)
