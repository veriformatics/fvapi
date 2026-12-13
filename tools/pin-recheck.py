#!/usr/bin/env python3
"""D131 profile pin: a profile's `recheck` = the vendored fvaRecheck release, offline.

PROFILE (default verify/profile.json) passes when relocking it is byte-identical; --write relocks it
(mode kept; a profile without `recheck` gets mode full) and recomputes its id (jq owns the
canonical-byte rule). Each run also binds the vendored bytes to the release identity: the source
key recomputed by the release's rule (scripts/make-recheck-key at the tag: sha256sum over SOURCES
in order, piped to sha256sum) = the lock's = FvaRecheck/SourceKey.lean's constant, and every
library module is listed or excluded. files_sha256 = sha256 of the lock's `files` map in jq's
canonical bytes; tools/check-vendor.sh binds that map to the bytes on disk.
Run: python3 -I tools/pin-recheck.py [--write] [PROFILE]. --write writes nothing while a
difference stands. rc 0 ok, 1 a named difference, 2 usage or setup.
"""

import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
VENDOR = ROOT / "vendor/fvaRecheck"
# scripts/make-recheck-key at fvaRecheck-v0.1.0; a release that changes the list fails here first.
SOURCES = ("FvaRecheck.lean", "FvaRecheck/Spec.lean", "FvaRecheck/Spec/Rules.lean",
           "FvaRecheck/Policy.lean", "FvaRecheck/Rules.lean", "FvaRecheck/Regex.lean",
           "FvaRecheck/Json.lean", "FvaRecheck/Sha256.lean", "FvaRecheck/Profile.lean",
           "FvaRecheck/Records.lean", "FvaRecheck/Identity.lean", "FvaRecheck/Launch.lean",
           "FvaRecheck/Cache.lean", "FvaRecheck/Outcome.lean", "FvaRecheck/Bundle.lean",
           "FvaRecheck/Run.lean")
# Whole-name match (tools/vendor-fvarecheck.py's UNKEYED): FvaRecheck/Proof.leanX.lean is keyed.
EXCLUDED = re.compile(r"FvaRecheck/(SourceKey\.lean|Proof\.lean|Proof/.*)")
KEY_DEF = re.compile(r'^def sourceKey : String := "([0-9a-f]{64})"$', re.M)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def canonical(value):
    out = subprocess.check_output(["jq", "-S", "-c", "."], input=json.dumps(value).encode(),
                                  timeout=30)
    return out.removesuffix(b"\n")


def release_problems(lock):
    problems = []
    for name in sorted(str(p.relative_to(VENDOR)) for p in (VENDOR / "FvaRecheck").rglob("*.lean")):
        if not EXCLUDED.fullmatch(name) and name not in SOURCES:
            problems.append(f"{name} is a library module outside the source key's list")
    key = sha(b"".join(f"{sha((VENDOR / f).read_bytes())}  {f}\n".encode() for f in SOURCES))
    if key != lock["source_key"]:
        problems.append(f"source key {key} != lock source_key {lock['source_key']}")
    found = KEY_DEF.findall((VENDOR / "FvaRecheck/SourceKey.lean").read_text())
    if found != [key]:
        problems.append(f"FvaRecheck/SourceKey.lean constant {found} != recomputed {key}")
    if lock["tag"] != f"fvaRecheck-v{lock['version']}":
        problems.append(f"lock tag {lock['tag']} != fvaRecheck-v{lock['version']}")
    return problems


def main():
    args = sys.argv[1:]
    write = args[:1] == ["--write"]
    args = args[1:] if write else args
    if len(args) > 1 or (args and args[0].startswith("-")):
        print("usage: python3 -I tools/pin-recheck.py [--write] [PROFILE]", file=sys.stderr)
        return 2
    path = Path(args[0]) if args else ROOT / "verify/profile.json"
    lock = json.loads((VENDOR / "lock.json").read_text())
    profile = json.loads(path.read_text())
    if not isinstance(lock, dict) or not isinstance(profile, dict):
        raise TypeError("the lock and the profile must be JSON objects")
    problems = release_problems(lock)
    old = profile.get("recheck")
    profile["recheck"] = {
        "package": "fvaRecheck", "version": lock["version"], "tag": lock["tag"],
        "commit": lock["commit"], "tree": lock["tree"], "source_key": lock["source_key"],
        "files_sha256": sha(canonical(lock["files"])),
        "mode": old.get("mode", "full") if isinstance(old, dict) else "full"}
    profile["id"] = "sha256:" + sha(canonical({k: v for k, v in profile.items() if k != "id"}))
    content = json.dumps(profile, indent=2) + "\n"
    if write and not problems:
        path.write_text(content)
    elif not write and path.read_bytes() != content.encode():
        fields = [k for k, v in profile["recheck"].items()
                  if not isinstance(old, dict) or old.get(k) != v]
        problems.append(f"{path.name}: relocking is not byte-identical (recheck fields differing "
                        f"from the lock: {fields or 'none'}; id or layout otherwise)")
    for problem in problems:
        print(f"pin-recheck: {problem}", file=sys.stderr)
    if write and problems:
        print(f"pin-recheck: {path.name} not written", file=sys.stderr)
    if not problems:
        print(f"pin-recheck: {lock['tag']} {lock['commit'][:12]}, {path.name} {profile['id']}")
    return 1 if problems else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, TypeError, AttributeError, OSError,
            subprocess.SubprocessError) as exc:
        print(f"pin-recheck: {exc}", file=sys.stderr)
        sys.exit(2)
