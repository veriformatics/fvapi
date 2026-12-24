#!/usr/bin/env python3
"""P7b userspace pins: deterministic Ubuntu rootfs, full standalone Python tree, static jq."""

import argparse
import copy
from datetime import datetime, timezone
import fcntl
import functools
import gzip
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
from typing import Any
from urllib.parse import unquote, urlparse

ROOT = Path(__file__).resolve().parent.parent
CACHE = ROOT / ".tools/cache/mutation-runtime"
INSTALL = ROOT / ".tools/mutation"
ROOTFS_LOCK = ROOT / "tools/mutation-rootfs.lock"


def helpers():
    spec = importlib.util.spec_from_file_location("fvapi_mutation_cell", ROOT / "tools/mutation-cell.py")
    if spec is None or spec.loader is None:
        raise ValueError("cell identity helpers unavailable")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


CELL = helpers()


def fetch(url, digest):
    if not re.fullmatch("[0-9a-f]{64}", digest):
        raise ValueError("archive sha256 must be 64 lowercase hex")
    archive_dir = CACHE / digest
    archive_dir.mkdir(parents=True, exist_ok=True)
    filename = unquote(Path(urlparse(url).path).name)
    path = archive_dir / filename
    previous = CACHE / (digest + "-" + filename)
    if not path.exists() and previous.is_file() and CELL.sha256(previous) == digest:
        previous.replace(path)
    if not path.is_file() or CELL.sha256(path) != digest:
        part = path.with_name(path.name + ".part")
        try:
            subprocess.run(["curl", "-fsSL", "--retry", "3", "--connect-timeout", "30",
                            "--max-time", "300", "-o", str(part), url], check=True)
            if CELL.sha256(part) != digest:
                raise ValueError(f"archive sha256 mismatch: {url}")
            part.replace(path)
        finally:
            part.unlink(missing_ok=True)
    return path


def pins():
    values = {}
    for line in (ROOT / "tools/tools.lock").read_text().splitlines():
        columns = line.split()
        if len(columns) == 5 and columns[2] == "linux-x86_64":
            name, version, _, digest, url = columns
            values[name] = {"version": version, "sha256": digest, "url": url}
    return values


def extract_tar(archive, target):
    def filtered(member, destination):
        member = copy.copy(member)
        name = str(Path(member.name))
        if any(part == ".." for part in Path(member.name).parts) or member.name.startswith("/"):
            raise ValueError(f"archive path: {member.name}")
        if member.isdev() or any(name.startswith(p + "/") for p in ("dev", "proc", "sys")):
            return None
        # Rootfs absolute links become equivalent root-confined relative links before extraction.
        if member.issym() and member.linkname.startswith("/"):
            member.linkname = os.path.relpath(member.linkname.lstrip("/"), os.path.dirname(name) or ".")
        return tarfile.data_filter(member, destination)

    with tarfile.open(fileobj=archive if hasattr(archive, "read") else None,
                      name=None if hasattr(archive, "read") else str(archive), mode="r:*") as source:
        source.extractall(target, filter=filtered)


def normalize_tree(root):
    root.chmod(0o755)
    for entry in sorted(root.rglob("*"), key=lambda p: len(p.parts), reverse=True):
        info = entry.lstat()
        if stat.S_ISREG(info.st_mode):
            entry.chmod(stat.S_IMODE(info.st_mode) & 0o777)
        elif stat.S_ISDIR(info.st_mode):
            entry.chmod(0o755)
        elif not stat.S_ISLNK(info.st_mode):
            raise ValueError(f"unsupported runtime node: {entry}")
        os.utime(entry, (0, 0), follow_symlinks=False)
    os.utime(root, (0, 0))


def protect_tree(root):
    for entry in root.rglob("*"):
        info = entry.lstat()
        if not stat.S_ISLNK(info.st_mode):
            entry.chmod(stat.S_IMODE(info.st_mode) & ~0o222)
    root.chmod(0o555)


def remove_tree(path):
    if path.is_symlink() or path.is_file():
        path.unlink()
    elif path.exists():
        path.chmod(0o755)
        for entry in path.rglob("*"):
            if stat.S_ISDIR(entry.lstat().st_mode):
                entry.chmod(stat.S_IMODE(entry.stat().st_mode) | 0o700)
        shutil.rmtree(path)


def rootfs_layout(root):
    for name in ("opt/lean", "opt/python", "opt/jq", "capsule", "workspace", "scratch", "home/cell", "run/user", "tmp", "proc", "dev"):
        (root / name).mkdir(parents=True, exist_ok=True)
    (root / "etc/passwd").write_text("root:x:0:0:root:/root:/bin/bash\ncell:x:1000:1000:cell:/home/cell:/bin/bash\n")
    (root / "etc/group").write_text("root:x:0:\ncell:x:1000:\n")
    cc = root / "usr/bin/cc"
    if cc.exists() or cc.is_symlink():
        cc.unlink()
    cc.symlink_to("gcc")
    normalize_tree(root)
    (root / "tmp").chmod(0o1777)


def pack(root, output):
    with output.open("wb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed:
        with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as archive:
            for entry in [root, *sorted(root.rglob("*"), key=lambda p: os.fsencode(str(p.relative_to(root))))]:
                relative = "." if entry == root else str(entry.relative_to(root))
                info = archive.gettarinfo(str(entry), arcname=relative)
                info.uid = info.gid = 0
                info.uname = info.gname = ""
                info.mtime = 0
                info.pax_headers = {}
                with entry.open("rb") if info.isfile() else io.BytesIO() as data:
                    archive.addfile(info, data if info.isfile() else None)


def assemble(base, packages, target):
    extract_tar(fetch(base["url"], base["sha256"]), target)
    for package in packages:
        source = fetch(package["url"], package["sha256"])
        # Maintainer scripts never run. dpkg-deb only decodes the pinned data archive.
        data = subprocess.check_output(["dpkg-deb", "--fsys-tarfile", str(source)])
        extract_tar(io.BytesIO(data), target)
    rootfs_layout(target)


def install_rootfs(pin):
    lock = json.loads(ROOTFS_LOCK.read_bytes())
    if lock.get("schema") != 1 or lock.get("base") != pin:
        raise ValueError("rootfs recipe base differs from tools.lock; re-pin the whole recipe")
    for package in lock["packages"]:
        filename = unquote(Path(urlparse(package["url"]).path).name)
        name, version, _arch = filename.removesuffix(".deb").split("_")
        if name != package["name"] or version != package["version"].split(":")[-1]:
            raise ValueError(f"rootfs package {package['name']}: re-pin the whole recipe")
    archive = CACHE / ("rootfs-" + lock["archive_sha256"] + ".tar.gz")
    if not archive.is_file() or CELL.sha256(archive) != lock["archive_sha256"]:
        with tempfile.TemporaryDirectory(prefix=".assemble-", dir=INSTALL) as temporary:
            tree = Path(temporary) / "tree"
            tree.mkdir()
            assemble(pin, lock["packages"], tree)
            if CELL.tree_sha256(tree) != lock["tree_sha256"]:
                raise ValueError("rootfs recipe tree differs from pin")
            candidate = Path(temporary) / "rootfs.tar.gz"
            pack(tree, candidate)
            if CELL.sha256(candidate) != lock["archive_sha256"]:
                raise ValueError("deterministic rootfs tarball differs from pin")
            candidate.replace(archive)
    target = INSTALL / "rootfs"
    if target.is_dir() and CELL.tree_sha256(target) == lock["tree_sha256"]:
        return target
    with tempfile.TemporaryDirectory(prefix=".install-rootfs-", dir=INSTALL) as temporary:
        tree = Path(temporary) / "tree"
        tree.mkdir()
        extract_tar(archive, tree)
        rootfs_layout(tree)
        if CELL.tree_sha256(tree) != lock["tree_sha256"]:
            raise ValueError("installed rootfs tree differs from pin")
        if target.exists():
            shutil.rmtree(target)
        tree.rename(target)
    return target


def shim(name, executable, arguments=""):
    target = ROOT / ".tools/bin" / name
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text('#!/bin/sh\nexec "$(dirname -- "$0")/../mutation/' + executable + '" ' + arguments + '"$@"\n')
    target.chmod(0o755)


def install_python(pin):
    archive = fetch(pin["url"], pin["sha256"])
    # The archive, not a writable cache stamp, defines the expected whole installation tree.
    with tempfile.TemporaryDirectory(prefix=".python-", dir=INSTALL) as temporary:
        extracted = Path(temporary)
        extract_tar(archive, extracted)
        tree = extracted / "python"
        normalize_tree(tree)
        protect_tree(tree)
        want = CELL.tree_sha256(tree)
        target = INSTALL / "python"
        if not target.is_dir() or CELL.tree_sha256(target) != want:
            remove_tree(target)
            tree.chmod(0o755)
            tree.rename(target)
            target.chmod(0o555)
    shim("python3", "python/bin/python3", "-I -B ")
    return target


def install_jq(pin):
    archive = fetch(pin["url"], pin["sha256"])
    target = INSTALL / "jq"
    expected = [[".", "directory", 0o755, None], ["bin", "directory", 0o755, None],
                ["bin/jq", "file", 0o755, pin["sha256"]]]
    want = hashlib.sha256(CELL.canonical(expected)).hexdigest()
    if not target.is_dir() or CELL.tree_sha256(target) != want:
        if target.exists():
            shutil.rmtree(target)
        (target / "bin").mkdir(parents=True)
        shutil.copyfile(archive, target / "bin/jq")
        (target / "bin/jq").chmod(0o755)
        normalize_tree(target)
    shim("jq", "jq/bin/jq")
    return target


def install(name, pin):
    INSTALL.mkdir(parents=True, exist_ok=True)
    CACHE.mkdir(parents=True, exist_ok=True)
    with (INSTALL / ".lock").open("a") as stream:
        fcntl.flock(stream, fcntl.LOCK_EX)
        if name == "mutation-rootfs":
            target = install_rootfs(pin)
        elif name == "mutation-python":
            target = install_python(pin)
        elif name == "mutation-jq":
            target = install_jq(pin)
        else:
            raise ValueError(f"unsupported runtime: {name}")
        return {"path": str(target), "sha256": CELL.tree_sha256(target)}


def pin_rootfs(snapshot=None):
    base = pins()["mutation-rootfs"]
    if snapshot is None and ROOTFS_LOCK.exists():
        old = json.loads(ROOTFS_LOCK.read_bytes())
        snapshot = old.get("snapshot")
        if snapshot is None and old.get("packages"):
            match = re.search(r"/ubuntu/([0-9]{8}T[0-9]{6}Z)/", old["packages"][0]["url"])
            snapshot = match.group(1) if match else None
    snapshot = snapshot or datetime.now(timezone.utc).strftime("%Y%m%dT000000Z")
    if not re.fullmatch(r"[0-9]{8}T[0-9]{6}Z", snapshot):
        raise ValueError("snapshot must be YYYYMMDDTHHMMSSZ")
    INSTALL.mkdir(parents=True, exist_ok=True)
    CACHE.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".pin-rootfs-", dir=INSTALL) as temporary:
        work = Path(temporary)
        pristine = work / "base"
        pristine.mkdir()
        extract_tar(fetch(base["url"], base["sha256"]), pristine)
        archives = work / "archives"
        (archives / "partial").mkdir(parents=True)
        command = ["apt-get", "-o", "Debug::NoLocking=1", "-o", "Dir::State::status=" +
                   str(pristine / "var/lib/dpkg/status"), "-o", "Dir::Cache::archives=" + str(archives),
                   "--print-uris", "--yes", "--download-only", "--no-install-recommends", "install",
                   "libc6-dev", "git", "strace", "time", "gcc", "bubblewrap", "tini", "rust-coreutils"]
        output = subprocess.check_output(command, text=True)
        packages = []
        for line in output.splitlines():
            if not line.startswith("'"):
                continue
            url, filename, size, _ = shlex.split(line)
            package, version, _arch = unquote(filename).removesuffix(".deb").split("_")
            metadata = subprocess.check_output(["apt-cache", "show", package + "=" + version], text=True)
            digest = None
            for stanza in metadata.split("\n\n"):
                fields = dict(l.split(": ", 1) for l in stanza.splitlines() if ": " in l and not l.startswith(" "))
                if unquote(fields.get("Filename", "")).endswith("/" + unquote(Path(urlparse(url).path).name)):
                    digest = fields["SHA256"]
                    break
            if digest is None:
                raise ValueError(f"signed APT metadata has no SHA256 for {filename}")
            archive_path = urlparse(url).path.removeprefix("/ubuntu/")
            url = f"https://snapshot.ubuntu.com/ubuntu/{snapshot}/{archive_path}"
            packages.append({"name": package, "version": version, "url": url,
                             "sha256": digest, "bytes": int(size)})
        packages.sort(key=lambda p: (p["name"], p["version"]))
        required = {"git", "strace", "libc6-dev", "time", "gcc", "bubblewrap", "tini", "rust-coreutils"}
        if not packages or not required.issubset(p["name"] for p in packages):
            raise ValueError("rootfs package resolution incomplete")
        tree = work / "tree"
        tree.mkdir()
        assemble(base, packages, tree)
        archive = work / "rootfs.tar.gz"
        pack(tree, archive)
        lock = {"schema": 1, "format": "fvapi-rootfs-v1", "snapshot": snapshot,
                "base": base, "packages": packages,
                "archive_sha256": CELL.sha256(archive), "archive_bytes": archive.stat().st_size,
                "tree_sha256": CELL.tree_sha256(tree)}
        ROOTFS_LOCK.write_text(json.dumps(lock, indent=2) + "\n")
        archive.replace(CACHE / ("rootfs-" + lock["archive_sha256"] + ".tar.gz"))
        print(json.dumps({k: lock[k] for k in ("archive_sha256", "archive_bytes", "tree_sha256")}, sort_keys=True))


@functools.lru_cache(maxsize=1)
def toolchain():
    """The installed toolchain as a keyed tree, held to the verification profile's runtime pin (sha256
    over `find . -type f | LC_ALL=C sort` checksum lines) in the same read. The kernels + the
    comparator a replay cell runs live inside it, so no stage names them as tools."""
    verification = json.loads((ROOT / "verify/profile.json").read_bytes())
    if verification.get("version") != 2:
        raise ValueError("unsupported verification-profile version")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()).resolve()
    entries = CELL.tree_manifest(prefix, installed=True)
    own = {name: value for name, kind, _, value in entries if kind == "file"}
    files = {name: own[value] if kind == "hardlink" else value
             for name, kind, _, value in entries if kind in ("file", "hardlink")}
    lines = "".join(f"{files[name]}  ./{name}\n" for name in sorted(files, key=os.fsencode))
    actual = CELL.hashlib.sha256(lines.encode()).hexdigest()
    if actual != verification["runtime"]["sha256"]:
        raise ValueError(f"toolchain runtime manifest differs: {actual}")
    return {"path": str(prefix), "sha256": CELL.hashlib.sha256(CELL.canonical(entries)).hexdigest()}


@functools.lru_cache(maxsize=None)
def installed(name):
    return install("mutation-" + name, pins()["mutation-" + name])


def make_profile(tools=None, identity=CELL.PROFILE) -> dict[str, Any]:
    available = {"python", "jq"}
    requested = sorted({"python" if name == "python3" else name for name in (available if tools is None else tools)})
    missing = set(requested) - available
    if missing:
        raise ValueError(f"unsupported pinned tools: {sorted(missing)}")
    if identity not in CELL.PROFILES:
        raise ValueError(f"unknown execution profile: {identity}")
    return {"id": identity, "execution": CELL.PROFILES[identity], "rootfs": installed("rootfs"),
            "toolchain": toolchain(),
            "tools": [{"name": name, "tree": installed(name), "target": "/opt/" + name} for name in requested]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    setup = commands.add_parser("install")
    setup.add_argument("name", choices=("mutation-rootfs", "mutation-python", "mutation-jq"))
    setup.add_argument("version")
    setup.add_argument("digest")
    setup.add_argument("url")
    relock = commands.add_parser("pin-rootfs")
    relock.add_argument("--snapshot", help="dated Ubuntu APT snapshot; omitted = retain the current pin")
    profile = commands.add_parser("profile")
    profile.add_argument("--identity", default=CELL.PROFILE)
    profile.add_argument("--tools", nargs="+")
    args = parser.parse_args()
    if args.command == "pin-rootfs":
        pin_rootfs(args.snapshot)
    elif args.command == "install":
        print(json.dumps(install(args.name, {"version": args.version, "sha256": args.digest, "url": args.url}), sort_keys=True))
    else:
        print(json.dumps(make_profile(args.tools, args.identity), sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, subprocess.SubprocessError, tarfile.TarError) as error:
        print(f"mutation-runtime: {error}", file=sys.stderr)
        sys.exit(2)
