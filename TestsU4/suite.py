"""U4 blind suite. Exit: 0 pass, 1 assertion, 2 setup, 3 crash (fvamut)."""

from __future__ import annotations

import argparse
import json
import logging
import re
import sys
import time
from pathlib import Path
from typing import Any

# -I excludes the script directory; every imported sibling is test-owned.
sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from TestsU4 import (
    cases_analysis,
    cases_catalog,
    cases_certificates,
    cases_checkpoints,
    cases_source_envelope,
    cases_observation_bounds,
    cases_transfer_ids,
    cases_actor_join,
    cases_drain,
    cases_descriptors,
    cases_code,
    cases_codec,
    cases_commands,
    cases_crash,
    cases_domains,
    cases_diagnostic,
    cases_driver,
    cases_epochs,
    cases_errata,
    cases_faults,
    cases_grammar,
    cases_history,
    cases_issue,
    cases_prefix,
    cases_pin_retirement,
    cases_no_normal,
    cases_receipt_time,
    cases_preflight,
    cases_prepared_sources,
    cases_queue,
    cases_proposal_queue,
    cases_resources,
    cases_retention,
    cases_staging,
    cases_views,
    oracle_controls,
)
from TestsU4.transport import (
    Case,
    DriverCrash,
    Evidence,
    Failure,
    Harness,
    SetupError,
    check,
)

logger = logging.getLogger(__name__)


def inventory() -> list[Case]:
    cases = [case for module in (cases_codec, cases_commands, cases_domains, cases_views, cases_analysis, cases_resources, cases_retention, cases_errata, cases_diagnostic, cases_epochs, cases_queue, cases_catalog, cases_history, cases_prefix, cases_preflight, cases_crash, cases_faults, cases_driver, cases_grammar, cases_receipt_time, cases_issue, cases_staging, cases_prepared_sources, cases_pin_retirement, cases_no_normal, cases_checkpoints, cases_descriptors, cases_drain, cases_actor_join, cases_transfer_ids, cases_observation_bounds, cases_source_envelope, cases_proposal_queue, cases_code, cases_certificates)
             for case in module.cases()]
    ids = [case.ident for case in cases]
    check(len(ids) == len(set(ids)), "unique case ids")
    check({case.row for case in cases} == {f"T{i}" for i in range(1, 7)}, "T1–T6 coverage")
    return cases


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--driver", type=Path, default=Path(".lake/build/bin/fvapi"))
    parser.add_argument("--case", default=".*", help="regex over stable case ids")
    parser.add_argument("--row", choices=[f"T{i}" for i in range(1, 7)])
    parser.add_argument("--timeout", type=float, default=60.0)
    parser.add_argument("--record", type=Path, help="per-case JSONL: invocation, rc, bytes/hashes/output, status")
    parser.add_argument("--revision", default="working-tree", help="evidence label; no source inspection")
    parser.add_argument("--list", action="store_true")
    parser.add_argument("--self-test", action="store_true", help="independent oracle controls, no implementation run")
    args = parser.parse_args()
    if args.self_test:
        try:
            for module in (cases_codec, cases_commands, cases_domains, cases_views, cases_analysis, cases_resources, cases_retention, cases_errata, cases_diagnostic, cases_epochs, cases_queue, cases_prefix, cases_preflight, cases_driver, cases_grammar, cases_receipt_time, cases_issue, cases_staging, cases_prepared_sources, cases_pin_retirement, cases_no_normal, cases_checkpoints, cases_descriptors, cases_drain, cases_actor_join, cases_transfer_ids, cases_observation_bounds, cases_source_envelope, cases_proposal_queue, cases_code, cases_certificates):
                module.oracle_controls()
                print(f"ORACLE {module.__name__} PASS")
            oracle_controls.run()
            print("ORACLE selected-authority-checkpoint PASS")
            cases = inventory()
            counts = {row: sum(case.row == row for case in cases) for row in (f"T{i}" for i in range(1, 7))}
            print(json.dumps({"oracle": "pass", "cases": len(cases), "rows": counts}, sort_keys=True))
            return 0
        except Exception:
            logger.exception("U4 test/oracle setup failed")
            return 2
    try:
        pattern = re.compile(args.case)
        cases = [case for case in inventory() if pattern.search(case.ident) and (args.row is None or case.row == args.row)]
    except Exception:
        logger.exception("U4 test/oracle setup failed")
        return 2
    if not cases:
        print("SETUP no matching cases", file=sys.stderr)
        return 2
    if args.list:
        for case in cases:
            print(json.dumps({"id": case.ident, "row": case.row, "source": case.source, "slow": case.slow}, sort_keys=True))
        return 0
    driver = args.driver.resolve()
    if not driver.is_file():
        print(f"SETUP missing executable: {driver}", file=sys.stderr)
        return 2
    record = None
    if args.record is not None:
        args.record.parent.mkdir(parents=True, exist_ok=True)
        record = args.record.open("w", encoding="utf-8")
    worst = 0
    counts = {name: 0 for name in ("pass", "fail", "setup", "crash")}
    timings: list[tuple[float, str]] = []
    started = time.monotonic()
    try:
        for case in cases:
            evidence = Evidence()
            harness = Harness(driver, timeout=args.timeout, evidence=evidence)
            tick = time.monotonic()
            detail = ""
            code = 0
            try:
                case.run(harness)
                status = "pass"
            except (Failure, AssertionError) as exc:
                status, code, detail = "fail", 1, str(exc)
            except SetupError as exc:
                status, code, detail = "setup", 2, str(exc)
            except DriverCrash as exc:
                status, code, detail = "crash", 3, str(exc)
            except Exception as exc:
                status, code, detail = "setup", 2, f"test/oracle {type(exc).__name__}: {exc}"
                logger.exception("U4 test/oracle setup failed")
            counts[status] += 1
            worst = max(worst, code)
            seconds = round(time.monotonic() - tick, 6)
            timings.append((seconds, case.ident))
            result: dict[str, Any] = {
                "id": case.ident, "row": case.row, "source": case.source, "slow": case.slow, "status": status, "suite_rc": code,
                "revision": args.revision, "seconds": seconds, "detail": detail,
                "reproduce": f"python3 -I -B TestsU4/suite.py --driver .lake/build/bin/fvapi --case '^{re.escape(case.ident)}$'",
                "invocations": evidence.invocations,
            }
            if record:
                record.write(json.dumps(result, ensure_ascii=True, sort_keys=True) + "\n")
                record.flush()
            rc = evidence.invocations[-1]["rc"] if evidence.invocations else "not-run"
            print(f"{status.upper()} {case.ident} driver_rc={rc} {detail[:180]}", flush=True)
    finally:
        if record:
            record.close()
    print(json.dumps({"result": counts, "cases": len(cases), "seconds": round(time.monotonic() - started, 3),
                      "slowest": [{"id": ident, "seconds": seconds} for seconds, ident in sorted(timings, reverse=True)[:5]],
                      "suite_rc": worst, "revision": args.revision}, sort_keys=True), flush=True)
    return worst


if __name__ == "__main__":
    raise SystemExit(main())
