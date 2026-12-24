#!/usr/bin/env python3
"""The suites that need work before their commands run as mutation stages: a generated corpus, compiled
helpers, a fixture toolchain, a loop that stops at the first failed case. A suite without such needs is
a plain command in its stage file; a new domain brings its own adapter, never a line here."""

import argparse
import importlib.util
import os
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
BINS = ROOT / ".lake/build/bin"
PYTHON = [sys.executable, "-I"]
BINDINGS = ("exit128", "relative", "rc-json", "placeholders", "pin-causes", "decline-cut")


def load(path):
    spec = importlib.util.spec_from_file_location(Path(path).stem, ROOT / path)
    if spec is None or spec.loader is None:
        raise ValueError(f"unavailable: {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def blackbox(group, batch_size):
    # Keep the suite's fixtures + run_case verbatim; replace only its scheduling loop.
    # A survivor executes every selected case. The first assertion already kills a mutant.
    source = (ROOT / "TestsU2/run-blackbox.sh").read_text()
    begin = "# Every worker owns its fixture tree + files. Emit reports only after all workers, in input order.\n"
    end = "wait || true\nfailures=0\n"
    if source.count(begin) != 1 or source.count(end) != 1:
        raise ValueError("blackbox fail-fast scheduling seam changed")
    prefix, remainder = source.split(begin)
    _, suffix = remainder.split(end)
    lines = prefix.splitlines(keepends=True)
    roots = [i for i, line in enumerate(lines) if line.startswith("U2_ROOT=$(")]
    if len(roots) != 1:
        raise ValueError("blackbox root seam changed")
    lines[roots[0]] = 'U2_ROOT="$PWD"\n'
    loop = '''completed=0
batch_rows=()
finish_batch() {
  local row test_id action case_root scope failures=0 setup=0
  wait || true
  for row in "${batch_rows[@]}"; do
    IFS=$'\\t' read -r test_id action case_root scope <<< "$row"
    if [[ ! -s $case_root/status || ! -s $case_root/report ]]; then
      printf 'blackbox: missing worker result for %s\\n' "$test_id" >&2
      setup=1
      failures=$((failures + 1))
    elif [[ $(<"$case_root/status") != 0 ]]; then
      failures=$((failures + 1))
      [[ $(<"$case_root/status") == 1 ]] || setup=1
    fi
  done
  if [[ $failures -ne 0 ]]; then
    for row in "${rows[@]:0:completed}"; do
      IFS=$'\\t' read -r test_id action case_root scope <<< "$row"
      [[ ! -f $case_root/report ]] || cat "$case_root/report"
    done
    printf '{"suite":"%s","cases":%s,"failures":%s}\\n' "$group" "$completed" "$failures"
    [[ $setup -eq 0 ]] && exit 1
    exit 2
  fi
  batch_rows=()
}
for row in "${rows[@]}"; do
  IFS=$'\\t' read -r test_id action case_root scope <<< "$row"
  (
    set +e
    run_case "$test_id" "$action" "$case_root" "$scope" > "$case_root/report" 2>&1
    status=$?
    printf '%s\\n' "$status" > "$case_root/status"
    exit "$status"
  ) &
  completed=$((completed + 1))
  batch_rows+=("$row")
  if [[ ${#batch_rows[@]} -eq BATCH_SIZE ]]; then finish_batch; fi
done
finish_batch
failures=0
'''.replace("BATCH_SIZE", str(batch_size))
    path = ROOT / f".lake/build/mutation-blackbox-{group}-{batch_size}.sh"
    path.write_text("".join(lines) + loop + suffix)
    return ["bash", str(path), group]


def u3(_env):
    prepared = subprocess.run([*PYTHON, "tools/mutation-corpus.py"], cwd=ROOT, capture_output=True, text=True, check=True)
    shutil.copytree(prepared.stdout.strip(), ROOT / ".lake/tests-u3")
    return "script", [["bash", "TestsU3/run.sh", "--prepared", "all"]]


def u3b(domain, env):
    work = ROOT / ".lake/tests-u3b"
    work.mkdir()
    env["FVAPI_U3B_BIN"] = str(BINS / f"fvapi-dev-{domain}")
    if domain == "fsync":  # run.sh's helpers; run.sh itself builds the full binary first
        for output, source, *flags in (("interpose.so", "interpose.c", "-fPIC", "-shared", "-ldl", "-pthread"),
                                       ("probe", "probe.c"), ("race-probe", "race-probe.c", "-pthread")):
            subprocess.run(["cc", "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-O2", f"TestsU3B/{source}", *flags,
                            "-o", str(work / output)], cwd=ROOT, check=True)
    return "script", [[*PYTHON, f"TestsU3B/{domain}.py", *(["--prebuilt"] if domain == "fsync" else [])]]


def profile(env):
    env["U2_FVAPI_BIN"] = str(BINS / "fvapi-dev-profile")
    return "records", [blackbox("profile", 2)]


def replay(kind, env):
    env["U2_FVAPI_BIN"] = env["FVAPI_BIN"] = str(BINS / "fvapi-dev-replay")
    env.update(load("tests/replay/prefix.py").prepare(ROOT / ".lake/replay-prefix"))
    if kind == "groups":
        return "records", [blackbox("replay", 2), blackbox("inventory", 2)]
    if kind == "scripts":
        return "records", [["bash", f"tests/replay/{name}.sh"] for name in ("inventory-copy", "process-tree", "proof-subtree")]
    if kind == "bindings":
        return "records", [[*PYTHON, "tests/replay/bindings.py", name, "--prebuilt"] for name in BINDINGS]
    return "script", [[*PYTHON, "tests/replay/ruled.py", "--prebuilt"]]


SUITES = {
    "u3": u3, "u3b-wire": lambda env: u3b("wire", env), "u3b-fsync": lambda env: u3b("fsync", env), "profile": profile,
    **{"replay" + suffix: lambda env, kind=kind: replay(kind, env) for suffix, kind in (
        ("", "groups"), ("-scripts", "scripts"), ("-bindings", "bindings"), ("-ruled", "ruled"))}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("suite", choices=SUITES)
    args = parser.parse_args()
    os.chdir(ROOT)
    env = dict(os.environ)
    protocol, commands = SUITES[args.suite](env)
    return load("tools/mutation-test.py").run(protocol, commands, env)


if __name__ == "__main__":
    load("tools/mutation-test.py").guarded(main)
