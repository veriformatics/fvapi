"""Native U4B black-box suite. rc 0 pass, 1 contract, 2 setup, 3 crash/timeout.

lake build fvapi fvapi-store-engine-host
FVAPI_NATIVE_DIR=/dev/shm python3 -I -B TestsU4N/suite.py --jobs 4 --record .lake/native.jsonl
--controls reruns each witness clean, then requires its own plant to trip the named check.
--all extends the first/middle/last sample to every insertion site, and crash-image variants.
"""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shlex
import subprocess
import sys
import tempfile
import time
import traceback
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from TestsU4.transport import DriverCrash, Failure, SetupError, check, equal
from TestsU4N import faults, engine, crash, files, cursors, owner, boundary, link_targets, drain, certificates
from TestsU4N.binding import Case, J, Trial

HERE = Path(__file__).resolve().parent

# plant → ordinary case, plant effect, required failing check
CONTROLS = {
    "wrong_suffix": ("owner/prefix-ok", "deliver the first answer to the last suffix ticket", "service FIFO prefix"),
    "last_draw": ("cursor/race-freed", "bind the last draw after the first became eligible", "R8 deciding hold"),
    "restore_blob": ("files/blob/altered", "replace damaged bytes with the original", "damaged selected path"),
    "truncated_part": ("fixture/import", "truncate a received data part", "fixed chunk_bytes"),
    "early_close": ("process/lock", "close the live owner before the competitor", "live owner excludes"),
    "missing_sync": ("order/link-unlink", "erase last root sync success in trace", "K06 no success"),
    "rewind": ("power/rename-noreplace", "restore old CURRENT after a root barrier", "K10 selector"),
    "drop_call": ("order/rename-noreplace", "drop lifetime close from physical trace", "native/observation call count"),
    "swap_rows": ("engine/wave-3-2", "swap two live ticket answers", "N3 serial caller"),
    "wrong_result": ("fault/open/S04/EIO", "change actual entropy count in recorder", "native attempt result"),
    **link_targets.controls(),
    **drain.controls(),
    **certificates.controls(),
}


def inventory() -> dict[str, Case]:
    items = faults.cases() + engine.cases() + crash.cases() + files.cases() + cursors.cases() + owner.cases() + boundary.cases() + link_targets.cases() + drain.cases() + certificates.cases()
    by_name = {case.ident: case for case in items}
    equal(len(by_name), len(items), "unique case ids")
    for ident, _, _ in CONTROLS.values():
        check(ident in by_name, "control names a real case: " + ident)
    return by_name


def rows(cases: dict[str, Case], controls: bool) -> dict[str, str]:
    if controls:
        return {k: "\t".join((k, *v)) for k, v in CONTROLS.items()}
    return {k: "\t".join((k, v.row, v.defect)) for k, v in cases.items()}


def record(key: str, args: argparse.Namespace, so: Path) -> J:
    plant = key if args.controls else ""
    ident = CONTROLS[plant][0] if plant else key
    case = inventory()[ident]
    began = time.monotonic()
    code = 0
    detail = ""
    with tempfile.TemporaryDirectory(prefix="u4n-", dir=args.storage) as name:
        t = Trial(args.driver, args.host, so, Path(name), args.timeout, exhaustive=args.all)
        try:
            case.run(t)
            if plant:
                t.plant = plant
                try:
                    case.run(t)
                except Failure as e:
                    check(CONTROLS[plant][2] in str(e), f"wrong detector for {plant}: {e}")
                    detail = f"caught: {e}"
                else:
                    raise Failure(f"survived: {plant}")
        except AssertionError as exc:
            code, detail = 1, str(exc) or traceback.format_exc(limit=3)
        except (DriverCrash, subprocess.TimeoutExpired) as exc:
            code, detail = 3, str(exc)
        except SetupError as exc:
            code, detail = 2, str(exc)
        except Exception:
            code, detail = 2, traceback.format_exc(limit=5)
        elapsed = round(time.monotonic()-began, 6)
        cmd = ["python3", "-I", "-B", "TestsU4N/suite.py", "--driver", str(args.driver), "--host", str(args.host),
               "--case", "^"+re.escape(key)+"$", "--timeout", str(args.timeout)]
        if args.all:
            cmd.append("--all")
        if plant:
            cmd.append("--controls")
        return dict(id=key, group=ident.split("/")[0], row=case.row, defect=case.defect, detail=detail,
                    suite_rc=code, status=("pass", "fail", "setup", "crash")[code], seconds=elapsed,
                    invocations=t.evidence.invocations, probes=t.probes, revision=args.revision,
                    reproduce="FVAPI_NATIVE_DIR="+shlex.quote(str(args.storage))+" "+shlex.join(cmd))


def run(args: argparse.Namespace, selected: list[str], so: Path) -> int:
    began = time.monotonic()
    worst = 0
    counts: Counter[str] = Counter()
    durations: Counter[str] = Counter()
    if args.record:
        args.record.parent.mkdir(parents=True, exist_ok=True)
    with (args.record or Path(os.devnull)).open("w", encoding="utf-8") as stream:
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.jobs) as pool:
            pending = {pool.submit(record, key, args, so): key for key in selected}
            for f in concurrent.futures.as_completed(pending):
                result = f.result()
                equal(result["id"], pending.pop(f), "one result per requested case")
                code = result["suite_rc"]
                worst = max(worst, code)
                counts[result["status"]] += 1
                durations[result["group"]] += result["seconds"]
                if args.record:
                    print(json.dumps(result, sort_keys=True), file=stream, flush=True)
                print(result["status"].upper(), result["id"], result["detail"][:500].replace("\n", " "), flush=True)
            check(not pending and sum(counts.values()) == len(selected), "incomplete run")
    print(json.dumps(dict(counts=counts, seconds=round(time.monotonic()-began, 3), case_seconds=durations,
                          jobs=args.jobs, count=len(selected), suite_rc=worst), sort_keys=True))
    return worst


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, default=Path(".lake/build/bin/fvapi"))
    parser.add_argument("--host", type=Path, default=Path(".lake/build/bin/fvapi-store-engine-host"))
    parser.add_argument("--case", default=".*", help="regular expression over case id, or plant with --controls")
    parser.add_argument("--list", action="store_true", help="print the selected TSV inventory, no build or execution")
    parser.add_argument("--jobs", type=int, default=1, choices=range(1, 5))
    parser.add_argument("--timeout", type=float, default=40)
    parser.add_argument("--revision", default="working-tree")
    parser.add_argument("--record", type=Path)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--all", action="store_true", help="extended campaigns on the same listed properties")
    args = parser.parse_args()
    try:
        args.storage = Path(os.environ.get("FVAPI_NATIVE_DIR", tempfile.gettempdir())).resolve()
        args.driver = args.driver.resolve(); args.host = args.host.resolve()
        pattern = re.compile(args.case)
        items = inventory()
        listing = rows(items, args.controls)
        selected = [key for key in listing if pattern.search(key)]
        check(selected, "no matching cases")
        if args.list:
            for key in selected:
                print(listing[key])
            return 0
        for controls in (False, True):
            path = HERE/("controls.tsv" if controls else "cases.tsv")
            equal(path.read_text().splitlines(), list(rows(items, controls).values()), path.name + " inventory drift")
        check(args.driver.is_file() and os.access(args.driver, os.X_OK), f"missing driver {args.driver}")
        args.storage.mkdir(exist_ok=True, parents=True)
        Path(".lake").mkdir(exist_ok=True)
        with tempfile.TemporaryDirectory(dir=".lake", prefix="native-probe-") as build:
            so = Path(build).resolve()/"interpose.so"
            subprocess.run(["cc", "-std=gnu11", "-Wall", "-Wextra", "-Werror", "-fPIC", "-O2", "-shared",
                            str(HERE/"interpose.c"), "-ldl", "-o", str(so)], check=True)
            return run(args, selected, so)
    except (OSError, AssertionError, re.error, subprocess.SubprocessError) as e:
        print(f"SETUP {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
