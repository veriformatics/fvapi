#!/usr/bin/env python3
"""K6 plants against the real pinned Lake frontend, with a tiny source-only package."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
CASES = ("direct", "helper", "unrelated", "owner", "claim-owner", "package", "input-file",
         "macro", "elab", "missing-import", "m7")


def lakefile(case, changed):
    value = "2000" if changed else "1000"
    auxiliary = 'lean_lib Auxiliary where\n  moreLeanArgs := #["-DmaxRecDepth=' + value + '"]\n'
    if case not in ("direct", "helper"):
        auxiliary = 'lean_lib Auxiliary\n'
    prefix = 'import Lake\nopen Lake DSL\npackage fixture where\n  leanOptions := #[]\n'
    if case == "package" and changed:
        prefix = prefix.replace('leanOptions := #[]', 'leanOptions := #[⟨`maxRecDepth, 2000⟩]')
    helper = 'def flags := Auxiliary.config.moreLeanArgs\n' if case == "helper" else ''
    owner = 'lean_lib Subject\n'
    if case == "owner" and changed:
        owner = 'lean_lib Subject where\n  moreLeanArgs := #["-DmaxRecDepth=2000"]\n'
    if case == "claim-owner" and changed:
        owner += 'lean_lib Replacement where\n  roots := #[`Subject]\n'
    chosen = 'lean_exe chosen where\n  root := `Chosen\n'
    if case in ("direct", "helper"):
        chosen += '  moreLeanArgs := ' + ('flags' if case == "helper" else 'Auxiliary.config.moreLeanArgs') + '\n'
    suffix = 'input_file fixture_input where\n  path := "data.txt"\n' if case == "input-file" else ''
    if changed and case == "unrelated":
        suffix += 'lean_lib Unrelated\nlean_exe unrelated where\n  root := `Unrelated\n'
    if changed and case == "macro":
        suffix += 'macro "unrelatedMacro" : term => `(0)\n'
    if changed and case == "elab":
        suffix += 'elab "unrelatedElab" : term => return Lean.mkNatLit 0\n'
    return prefix + auxiliary + helper + owner + chosen + suffix


def invoke(directory):
    return subprocess.run(["lean", "--run", "tools/lean/LakeProjection.lean",
                           "requests.json"], cwd=directory, capture_output=True, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=CASES)
    parser.add_argument("--plant", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="fvapi-projection-") as name:
        directory = Path(name)
        (directory / "tools/lean").mkdir(parents=True)
        shutil.copyfile(ROOT / "tools/lean/LakeProjection.lean", directory / "tools/lean/LakeProjection.lean")
        shutil.copyfile(ROOT / "lean-toolchain", directory / "lean-toolchain")
        (directory / "Subject.lean").write_text('def value : Nat := 1\n')
        (directory / "Unrelated.lean").write_text('def unused : Nat := 1\n')
        (directory / "Chosen.lean").write_text('import Subject\ndef main : IO Unit := pure ()\n')
        if args.case == "m7":
            (directory / "Y.lean").write_text('def alternate : Nat := 2\n')
            (directory / "Chosen.lean").write_text('import Subject\nimport Y\ndef main : IO Unit := pure ()\n')
        (directory / "data.txt").write_text('input\n')
        (directory / "requests.json").write_text(json.dumps([
            {"id": "chosen", "roots": ["Chosen"], "targets": ["chosen"]}]))
        base_text = lakefile(args.case, False)
        if args.case == "m7":
            base_text += 'lean_lib Y\n'
        (directory / "lakefile.lean").write_text(base_text)
        before = invoke(directory)
        if before.returncode:
            raise ValueError("projection positive control failed: " + before.stdout + before.stderr)
        original = json.loads(before.stdout)["requests"]["chosen"]
        if args.case == "m7" and "Y.lean" not in original["sources"]:
            raise ValueError("M7 alternate module Y missing from conservative closure")
        if args.plant:
            if args.case == "missing-import":
                (directory / "Subject.lean").write_text('import MissingProject\ndef value : Nat := 1\n')
            elif args.case == "m7":
                (directory / "Y.lean").write_text('def alternate : Nat := 3\n')
            elif args.case == "input-file":
                (directory / "data.txt").write_text('changed\n')
            else:
                (directory / "lakefile.lean").write_text(lakefile(args.case, True))
        after = invoke(directory)
        if after.returncode:
            sys.stdout.write(after.stderr)
            return after.returncode
        observed = json.loads(after.stdout)["requests"]["chosen"]
        if args.case in ("input-file", "m7"):
            # Paths enter L/B; the currency module, not Lake, hashes the node bytes.
            key = "inputs" if args.case == "input-file" else "sources"
            expected = "data.txt" if args.case == "input-file" else "Y.lean"
            if expected not in observed[key]:
                raise ValueError(f"projection omits {expected}")
            if args.plant:
                print(f"mutation-projection: stale {args.case} node bytes")
                return 1
        if observed != original:
            if args.case == "unrelated":
                import difflib
                print("".join(difflib.unified_diff(original["lakefile"].splitlines(True),
                                                  observed["lakefile"].splitlines(True))))
            print(f"mutation-projection: stale {args.case}")
            return 1
        if args.plant and args.case not in ("unrelated",):
            raise ValueError(f"projection plant stayed current: {args.case}")
        print(f"mutation-projection: current {args.case}")
        return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"mutation-projection-test: {error}", file=sys.stderr)
        sys.exit(3)
