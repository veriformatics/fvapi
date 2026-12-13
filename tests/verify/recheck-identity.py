#!/usr/bin/env python3
"""D131 acceptance: a planted package change under the same names moves the profile identity.

In a scratch copy, one vendored runtime source changes and the lock + FvaRecheck/SourceKey.lean are
relocked under the same tag, version, commit, tree and file names (the strongest silent-reuse
attempt): tools/check-vendor.sh then passes, tools/pin-recheck.py names the stale profile pin, and
only a relock (--write) passes again, with a new profile id. Controls: the pristine copy passes
both; the same change without a relock fails both. rc 0 pass, 1 assertion, 2 setup.
"""

import hashlib
import importlib.util
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SOURCE = "FvaRecheck/Rules.lean"


class SetupError(Exception):
    pass


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(copy, *argv):
    return subprocess.run(list(argv), cwd=copy, capture_output=True, text=True, timeout=300)


def scratch(tmp):
    """tools + vendor + the profile, as a git work tree (check-vendor reads git ls-files)."""
    copy = Path(tmp) / "repo"
    for rel in ("tools/pin-recheck.py", "tools/check-vendor.sh", "verify/profile.json"):
        (copy / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(ROOT / rel, copy / rel)
    shutil.copytree(ROOT / "vendor", copy / "vendor")
    for argv in (["git", "init", "-q"], ["git", "add", "-A"]):
        if run(copy, *argv).returncode:
            raise SetupError("git " + argv[1])
    return copy


def main():
    failed = []

    def need(ok, label, detail=""):
        print(f"PASS recheck-identity: {label}" if ok else
              f"assertion: recheck-identity: {label} {detail}".rstrip())
        if not ok:
            failed.append(label)

    with tempfile.TemporaryDirectory() as tmp:
        copy = scratch(tmp)
        spec = importlib.util.spec_from_file_location("pin_recheck", copy / "tools/pin-recheck.py")
        if spec is None or spec.loader is None:
            raise SetupError("pin-recheck loader")
        pin = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(pin)
        vendor = copy / "vendor/fvaRecheck"
        lock_path, profile_path = vendor / "lock.json", copy / "verify/profile.json"
        old = json.loads(profile_path.read_text())

        def checks():
            return (run(copy, "bash", "tools/check-vendor.sh"),
                    run(copy, "python3", "-I", "tools/pin-recheck.py"))

        vend, pinned = checks()
        need(vend.returncode == 0 and pinned.returncode == 0, "pristine copy passes",
             vend.stderr + pinned.stderr)
        source = vendor / SOURCE
        source.write_bytes(source.read_bytes() + b"\n-- planted\n")
        vend, pinned = checks()
        need(vend.returncode != 0 and "Rules.lean sha256 differs" in vend.stderr,
             "an unrelocked byte fails check-vendor", vend.stderr)
        need(pinned.returncode == 1 and "source key" in pinned.stderr,
             "an unrelocked byte fails pin-recheck", pinned.stderr)
        # Relock under the same names: per-file digests, the release rule's key, the key module.
        lock = json.loads(lock_path.read_text())
        listing = b"".join(f"{sha((vendor / f).read_bytes())}  {f}\n".encode() for f in pin.SOURCES)
        key = sha(listing)
        key_module = vendor / "FvaRecheck/SourceKey.lean"
        key_module.write_text(re.sub(r'"[0-9a-f]{64}"', f'"{key}"', key_module.read_text()))
        lock["source_key"] = key
        for name in (SOURCE, "FvaRecheck/SourceKey.lean"):
            lock["files"][name] = sha((vendor / name).read_bytes())
        lock_path.write_text(json.dumps(lock, indent=2) + "\n")
        vend, pinned = checks()
        need(vend.returncode == 0, "a relocked change satisfies check-vendor", vend.stderr)
        need(pinned.returncode == 1 and "files_sha256" in pinned.stderr and
             "source_key" in pinned.stderr, "the same names leave the profile pin stale",
             pinned.stderr)
        wrote = run(copy, "python3", "-I", "tools/pin-recheck.py", "--write")
        vend, pinned = checks()
        new = json.loads(profile_path.read_text())
        need(wrote.returncode == 0 and pinned.returncode == 0, "a relocked profile passes",
             wrote.stderr + pinned.stderr)
        need(new["id"] != old["id"], "the profile identity moves", new["id"])
        need(new["recheck"]["source_key"] == key and
             all(new["recheck"][k] == old["recheck"][k] for k in ("tag", "version", "commit", "tree")),
             "only the package bytes moved the pin")
        # Review F6b + G6: a non-object profile is a setup error (rc 2); --write writes nothing
        # while a release difference stands (here a stale lock source_key).
        array = copy / "array.json"
        array.write_text("[]\n")
        bad = run(copy, "python3", "-I", "tools/pin-recheck.py", str(array))
        need(bad.returncode == 2, "a non-object profile is a setup error", bad.stderr)
        before = profile_path.read_bytes()
        source.write_bytes(source.read_bytes() + b"\n-- again\n")
        lock["files"][SOURCE] = sha(source.read_bytes())
        lock_path.write_text(json.dumps(lock, indent=2) + "\n")
        refused = run(copy, "python3", "-I", "tools/pin-recheck.py", "--write")
        need(refused.returncode == 1 and profile_path.read_bytes() == before and
             "not written" in refused.stderr, "a failed relock leaves the profile untouched",
             refused.stderr)
    print(f"recheck-identity: {len(failed)} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (SetupError, OSError, subprocess.SubprocessError, KeyError, ValueError) as exc:
        print(f"recheck-identity: setup: {exc}", file=sys.stderr)
        sys.exit(2)
