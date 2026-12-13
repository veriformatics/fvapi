#!/usr/bin/env python3
"""D131: vendors fva's released multi-kernel re-check package into vendor/fvaRecheck/: raw git blobs
of the package tree at the tag's commit minus its tests (object ids authenticate the content), after
checking that the tag peels to one commit, every entry is a plain file, the package toolchain =
lean-toolchain, lakefile.toml's version = the tag's, every runtime module is listed and the source
key the package embeds = fva's rule (scripts/make-recheck-key) over those sources. No argument =
re-vendor the locked tag (files + lock byte-identical); TAG = a pin update, then
`python3 -I tools/pin-recheck.py --write` relocks verify/profile.json.
Run: python3 -I tools/vendor-fvarecheck.py [TAG]."""

import hashlib
import json
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEST = ROOT / "vendor/fvaRecheck"
UPSTREAM = "https://github.com/veriformatics/fva"
SUBDIR = "fvaRecheck"
TAG = re.compile(r"fvaRecheck-v([0-9]+\.[0-9]+\.[0-9]+)")
# fva's scripts/make-recheck-key list at the release: the runtime sources its sourceKey hashes.
SOURCES = ["FvaRecheck.lean", "FvaRecheck/Spec.lean", "FvaRecheck/Spec/Rules.lean",
           "FvaRecheck/Policy.lean", "FvaRecheck/Rules.lean", "FvaRecheck/Regex.lean",
           "FvaRecheck/Json.lean", "FvaRecheck/Sha256.lean", "FvaRecheck/Profile.lean",
           "FvaRecheck/Records.lean", "FvaRecheck/Identity.lean", "FvaRecheck/Launch.lean",
           "FvaRecheck/Cache.lean", "FvaRecheck/Outcome.lean", "FvaRecheck/Bundle.lean",
           "FvaRecheck/Run.lean"]
UNKEYED = re.compile(r"FvaRecheck/(SourceKey\.lean|Proof\.lean|Proof/.*)")
KEY = re.compile(r'^def sourceKey : String := "([0-9a-f]{64})"$', re.M)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def source_key(files):
    """`sha256sum SOURCES | sha256sum` over the package's runtime sources."""
    return sha("".join(f"{sha(files[name])}  {name}\n" for name in SOURCES).encode())


def raw(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True,
                          timeout=600).stdout


def git(repo, *args):
    return raw(repo, *args).decode().strip()


def release(tag, tmp):
    """The allowlist's bytes + the lock, every check applied."""
    match = TAG.fullmatch(tag)
    if not match:
        raise ValueError("TAG = fvaRecheck-v<major>.<minor>.<patch>")
    repo = Path(tmp) / "fva"
    subprocess.run(["git", "init", "-q", str(repo)], check=True, timeout=60)
    git(repo, "remote", "add", "origin", UPSTREAM)
    git(repo, "fetch", "-q", "--depth", "1", "--filter=blob:none", "origin",
        f"refs/tags/{tag}:refs/tags/{tag}")
    commit = git(repo, "rev-parse", f"refs/tags/{tag}^{{commit}}")
    tree = git(repo, "rev-parse", f"{commit}:{SUBDIR}")
    files = {}
    for entry in raw(repo, "ls-tree", "-r", "-z", "--full-tree", commit, "--", SUBDIR).split(b"\0"):
        if not entry:
            continue
        header, name = entry.split(b"\t", 1)
        mode, kind, oid = header.decode().split()
        rel = name.decode()[len(SUBDIR) + 1:]
        if rel == "FvaRecheckTest.lean" or rel.startswith("FvaRecheckTest/"):
            continue
        if kind != "blob" or mode != "100644":
            raise ValueError(f"{rel}: not a plain file (mode {mode})")
        files[rel] = raw(repo, "cat-file", "blob", oid)
    if files.get("lean-toolchain") != (ROOT / "lean-toolchain").read_bytes():
        raise ValueError("package lean-toolchain != lean-toolchain")
    version = re.search(r'^version = "([^"]+)"$', files.get("lakefile.toml", b"").decode(), re.M)
    if not version or version.group(1) != match.group(1):
        raise ValueError(f"lakefile.toml version != the tag's {match.group(1)}")
    modules = {rel for rel in files if rel.startswith("FvaRecheck/") and rel.endswith(".lean")
               and not UNKEYED.fullmatch(rel)}
    if not modules <= set(SOURCES) or not set(SOURCES) <= set(files):
        raise ValueError("runtime modules != the source-key list: "
                         f"{sorted(modules ^ (set(SOURCES) - {'FvaRecheck.lean'}))}")
    embedded = KEY.search(files.get("FvaRecheck/SourceKey.lean", b"").decode())
    key = source_key(files)
    if not embedded or embedded.group(1) != key:
        raise ValueError(f"SourceKey.lean != the source key {key} of the runtime sources")
    lock = {"upstream": UPSTREAM, "tag": tag, "commit": commit, "tree": tree,
            "version": version.group(1), "source_key": key,
            "files": {rel: sha(files[rel]) for rel in sorted(files)}}
    return files, json.dumps(lock, indent=2) + "\n"


def main():
    if len(sys.argv) > 2:
        raise ValueError("usage: python3 -I tools/vendor-fvarecheck.py [TAG]")
    lock_path = DEST / "lock.json"
    tag = sys.argv[1] if len(sys.argv) == 2 else json.loads(lock_path.read_text())["tag"]
    with tempfile.TemporaryDirectory() as tmp:
        files, lock = release(tag, tmp)
    if len(sys.argv) == 1:
        present = {str(p.relative_to(DEST)) for p in DEST.rglob("*") if p.is_file()} - {"lock.json"}
        if present != set(files) or lock_path.read_bytes() != lock.encode() or any(
                (DEST / rel).read_bytes() != data for rel, data in files.items()):
            raise ValueError("re-vendoring is not byte-identical")
    else:
        if DEST.exists():
            shutil.rmtree(DEST)
        for rel, data in files.items():
            (DEST / rel).parent.mkdir(parents=True, exist_ok=True)
            (DEST / rel).write_bytes(data)
        lock_path.write_text(lock)
    print(f"vendor-fvarecheck: {tag} = {json.loads(lock)['commit']}, {len(files)} files")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.SubprocessError) as exc:
        print(f"vendor-fvarecheck: {exc}", file=sys.stderr)
        sys.exit(1)
