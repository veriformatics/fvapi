#!/usr/bin/env python3
"""D131 capsule entries typed git | path (tools/capsule.py): a synthetic fva-shaped repository with
one git package + one nested path package; the clean case yields both typed facts, each planted
violation fails naming its cause. rc 0 pass, 1 assertion failure, 2 setup."""

import importlib.util
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TOOLCHAIN = "leanprover/lean4:v4.35.0\n"


def load():
    spec = importlib.util.spec_from_file_location("capsule", ROOT / "tools/capsule.py")
    if spec is None or spec.loader is None:
        raise RuntimeError("capsule.py loader")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def git(cwd, *args):
    env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
               GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null")
    return subprocess.run(["git", *args], cwd=cwd, env=env, check=True, capture_output=True,
                          text=True).stdout.strip()


def repo(path, files):
    path.mkdir(parents=True)
    git(path, "init", "-q")
    for rel, content in files.items():
        (path / rel).parent.mkdir(parents=True, exist_ok=True)
        (path / rel).write_text(content)
    git(path, "add", "-A")
    git(path, "commit", "-q", "-m", "fixture")
    commit = git(path, "rev-parse", "HEAD")
    git(path, "checkout", "-q", "--detach", commit)
    return commit


def fixture(base, sub_manifest=None):
    dep_rev = repo(base / "dep-src", {"Dep.lean": "def dep := 1\n"})
    manifest = {"version": "1.3.0", "packagesDir": ".lake/packages", "packages": [
        {"type": "git", "name": "dep", "rev": dep_rev, "url": "https://example.invalid/dep"},
        {"type": "path", "name": "sub", "dir": "./sub"}], "name": "fva"}
    nested = sub_manifest if sub_manifest is not None else {"packages": [], "name": "sub"}
    fva = base / "fva"
    commit = repo(fva, {".gitignore": ".lake/\n", "lean-toolchain": TOOLCHAIN,
                        "lake-manifest.json": json.dumps(manifest), "sub/lean-toolchain": TOOLCHAIN,
                        "sub/lake-manifest.json": json.dumps(nested), "sub/Sub.lean": "def s := 2\n"})
    (fva / ".lake/packages").mkdir(parents=True)
    shutil.move(str(base / "dep-src"), str(fva / ".lake/packages/dep"))
    out = fva / "sub/.lake/build/lib/lean/Sub.olean"
    out.parent.mkdir(parents=True)
    out.write_bytes(b"olean")
    return fva, commit, manifest


def main():
    cap = load()
    failed: list[str] = []

    def check(label, ok, detail=""):
        if ok:
            print(f"PASS capsule-typed: {label}")
        else:
            failed.append(label)
            print(f"assertion: capsule-typed: {label} {detail}".rstrip())

    def refuses(label, cause, action):
        try:
            action()
        except ValueError as error:
            check(label, cause in str(error), f"(wrong cause: {error})")
            return
        check(label, False, "(accepted)")

    with tempfile.TemporaryDirectory() as tmp:
        base = Path(tmp) / "clean"
        fva, commit, manifest = fixture(base)
        lock = {"commit": commit, "toolchain_sha256": cap.sha(fva / "lean-toolchain")}
        deps, local = cap.dependencies(fva, lock)
        check("git entry = clean_source facts", deps.get("dep", {}).get("clean") is True and
              deps["dep"]["revision"] == manifest["packages"][0]["rev"])
        sub = local.get("sub", {})
        check("path entry bound to the pinned subtree", sub.get("tree") ==
              git(fva, "rev-parse", f"{commit}:sub") and sub.get("path") == "sub" and
              sub.get("dir") == "./sub" and sub.get("build", {}).get("files") == 1)
        check("whole checkout still clean + pinned", cap.clean_source(
            fva, commit, "fva", git(fva, "rev-parse", "HEAD^{tree}"))["clean"] is True)
        packages = manifest["packages"]
        pkg = dict(packages[1])
        refuses("dir leaving the checkout", "leaves the fva checkout",
                lambda: cap.nested(fva, lock, dict(pkg, dir="../x"), packages))
        refuses("absolute dir", "is not relative",
                lambda: cap.nested(fva, lock, dict(pkg, dir="/sub"), packages))
        (fva / "link").symlink_to("sub")
        refuses("dir through a symlink", "crosses a symlink",
                lambda: cap.nested(fva, lock, dict(pkg, dir="./link"), packages))
        (fva / "link").unlink()
        refuses("missing dir", "missing", lambda: cap.nested(fva, lock, dict(pkg, dir="gone"), packages))
        (fva / "extra").mkdir()
        refuses("dir outside the pinned tree", "is not a tree of the pinned commit",
                lambda: cap.nested(fva, lock, dict(pkg, dir="extra"), packages))
        refuses("unknown manifest type", "unsupported type", lambda: (
            (fva / "lake-manifest.json").write_text(json.dumps(dict(manifest, packages=[
                dict(pkg, type="url")]))), cap.dependencies(fva, lock)))
        (fva / "lake-manifest.json").write_text(json.dumps(manifest))
        built = fva / "sub/.lake/build/lib/lean/Sub.olean"
        before = cap.nested(fva, lock, pkg, packages)["build"]
        built.write_bytes(b"changed")
        check("a changed build output moves the build facts",
              cap.nested(fva, lock, pkg, packages)["build"] != before)
        built.unlink()
        refuses("no build outputs", "no build outputs", lambda: cap.nested(fva, lock, pkg, packages))
        built.write_bytes(b"olean")
        (fva / "sub/lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        refuses("nested toolchain off the pin", "differs from the pinned toolchain",
                lambda: cap.nested(fva, lock, pkg, packages))
        refuses("a changed nested source fails the checkout", "differs from pinned bytes",
                lambda: cap.clean_source(fva, commit, "fva"))
        (fva / "sub/lean-toolchain").write_text(TOOLCHAIN)
        (fva / "sub/Untracked.lean").write_text("x\n")
        refuses("an added nested source fails the checkout", "source not clean",
                lambda: cap.clean_source(fva, commit, "fva"))
        other = Path(tmp) / "unpinned"
        fva2, commit2, _ = fixture(other, {"packages": [
            {"type": "git", "name": "extra", "rev": "0" * 40}], "name": "sub"})
        lock2 = {"commit": commit2, "toolchain_sha256": cap.sha(fva2 / "lean-toolchain")}
        refuses("nested manifest beyond the root pins", "outside the root pins",
                lambda: cap.dependencies(fva2, lock2))
        git_only = Path(tmp) / "gitonly"
        fva3, commit3, manifest3 = fixture(git_only)
        (fva3 / "lake-manifest.json").write_text(json.dumps(dict(manifest3,
                                                               packages=manifest3["packages"][:1])))
        deps3, local3 = cap.dependencies(fva3, {"commit": commit3, "toolchain_sha256": ""})
        check("git-only manifest keeps P5's shape (no local entries)", list(deps3) == ["dep"] and
              local3 == {})
    print(f"capsule-typed: {len(failed)} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, subprocess.SubprocessError, RuntimeError) as error:
        print(f"setup: capsule-typed: {error}", file=sys.stderr)
        sys.exit(2)
