#!/usr/bin/env python3
"""Raw timeout protocol: a signaled child stays distinct from an ordinary exit 15, on the host as in
a cell (the replay suites pass such statuses on)."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys

SPEC = importlib.util.spec_from_file_location("mutation_support", Path(__file__).with_name("support.py"))
if SPEC is None or SPEC.loader is None:
    raise ValueError("control support unavailable")
S = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(S)
EXPECTED = {"signal": -15, "exit": 15}
CONTROL = """import json,subprocess
result = {}
for label, script in [('signal', 'kill -TERM $$'), ('exit', 'exit 15')]:
    child = subprocess.run(['timeout', '10', 'bash', '-c', script],
                           stdin=subprocess.DEVNULL, capture_output=True, check=False)
    result[label] = child.returncode
print(json.dumps(result, sort_keys=True))
"""


def raw_status(work):
    argv = ["-I", "-B", "-c", CONTROL]
    host = json.loads(subprocess.run([sys.executable, *argv], stdin=subprocess.DEVNULL, capture_output=True,
                                     check=True).stdout)
    inputs, log = work / "inputs", work / "cell.log"
    inputs.mkdir()
    record = S.ControlRunner(S.CELL.make_profile(), work).run(
        S.request("raw-timeout", inputs, ["python3", *argv], log_out=str(log)))
    if record["status"] != "pass":
        raise ValueError(f"timeout control setup: {record}")
    observed = {"host": host, "cell": json.loads(log.read_bytes())}
    print(json.dumps(observed, sort_keys=True))
    if any(value != EXPECTED for value in observed.values()):
        raise ValueError(f"raw timeout protocol differs from {EXPECTED}")


if __name__ == "__main__":
    raise SystemExit(S.main(raw_status))
