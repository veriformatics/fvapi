#!/usr/bin/env python3
"""Real TestsU2 producer controls: fixture OSError is setup; bad subject bytes are assertions."""

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent.parent


def run(argv):
    return subprocess.run(argv, cwd=ROOT, capture_output=True, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("oserror", "empty", "malformed"))
    parser.add_argument("--emit", type=Path)
    args = parser.parse_args()
    if args.emit:
        record = json.loads((args.emit / "args.json").read_text())
        observed = run(["python3", "-I", "TestsU2/assertions.py", "verify", *record["verify"]])
        sys.stdout.write(observed.stdout)
        sys.stderr.write(observed.stderr)
        print(json.dumps({"suite": "profile", "cases": 1, "failures": int(observed.returncode != 0)}))
        return observed.returncode
    build = run(["lake", "build", "fvapi"])
    if build.returncode:
        raise ValueError("positive subject does not build")
    (ROOT / ".lake/build").mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="harness-probe-", dir=ROOT / ".lake/build") as directory:
        base = Path(directory)
        prepared = run(["python3", "-I", "TestsU2/fixtures.py", "prepare", "--root", str(base),
                        "--repo", str(ROOT), "--base", str(ROOT / "verify/profile.json")])
        if prepared.returncode:
            raise ValueError("positive fixture preparation failed")
        case = base / "P2-P01-caller-nanoda"
        argv = [str(ROOT / ".lake/build/bin/fvapi"), "dev", "profile", "--profile",
                str(case / "profile.json"), "--scope", "caller", "--json"]
        subject = run(argv)
        if subject.returncode or json.loads(subject.stdout).get("valid") is not True:
            raise ValueError("positive subject must return valid/rc0 before fixture fault")
        print("mutation-harness: positive subject valid=true, rc=0")
        stdout, stderr, command = case / "stdout", case / "stderr", case / "command.json"
        stdout.write_text(subject.stdout)
        stderr.write_text(subject.stderr)
        command.write_text(json.dumps(argv))
        planted = (ROOT / ".planted").exists()
        if planted:
            if args.case == "oserror":
                command.unlink()
            else:
                stdout.write_text("" if args.case == "empty" else "not-json\n")
        verify = ["--manifest", str(base / "cases.json"), "--case-id", case.name,
                  "--stdout", str(stdout), "--stderr", str(stderr), "--rc", "0",
                  "--command", str(command)]
        (base / "args.json").write_text(json.dumps({"verify": verify}))
        adapter = run(["python3", "-I", "tools/mutation-test.py", "records",
                       "python3", "-I", "tools/mutation-harness-probe.py", args.case, "--emit", str(base)])
        sys.stdout.write(adapter.stdout)
        sys.stderr.write(adapter.stderr)
        if planted:
            expected = 2 if args.case == "oserror" else 1
            if adapter.returncode != expected:
                print(f"mutation-harness: wrong classification {args.case}: "
                      f"rc={adapter.returncode}, expected={expected}")
                return 1
            cause = "fixture setup failure" if args.case == "oserror" else "subject assertion retained"
            print(f"mutation-harness: {cause}: {args.case}, rc={expected}")
            return expected
        return adapter.returncode


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"mutation-harness: setup: {error}", file=sys.stderr)
        sys.exit(2)
