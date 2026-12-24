#!/usr/bin/env python3
"""Renovate's custom managers extract every pin they own (gate stage `renovate`).

Each customManager's regex is applied to its files the way Renovate's regex manager does (every
matchString over the whole file); the result must equal an independent parse of the same file:
lean-toolchain, tools/tools.lock, tools/afl.lock (the fuzz engine), lake-manifest.json and each
vendor/*/lock.json, plus a synthetic two-package Lake manifest (tests/renovate/lake-manifest.json),
since the real manifest lists no package. Each tools.lock + afl.lock line's URL must name its own
version (a half-applied Renovate bump = re-pin with tools/pin-tool.sh | tools/fuzz.sh pin). Renovate compiles with RE2; the patterns here use no RE2-incompatible syntax
(the config validator in .claude/rules/gate.md checks that). Usage: python3 -I tools/check-renovate.py
"""

import json
import re
import sys
from pathlib import Path
from urllib.parse import unquote, urlparse

ROOT = Path(__file__).resolve().parent.parent
SOURCE_HOSTS = {"github.com", "cdimage.ubuntu.com", "snapshot.ubuntu.com"}


def source_url(url):
    parts = urlparse(url)
    if parts.scheme != "https" or parts.hostname not in SOURCE_HOSTS:
        raise ValueError(f"unsupported source host: {parts.hostname}")
    if parts.netloc != parts.hostname or parts.query or parts.fragment:
        raise ValueError("source URL must have a canonical host and no query/fragment")
    return parts


def tool_source(name, version, url):
    parts = source_url(url)
    if parts.hostname == "github.com":
        match = re.fullmatch(r"/([^/]+)/([^/]+)/releases/download/[^/]+/[^/]+", parts.path)
        if match is None:
            raise ValueError("GitHub source must be a release asset (pin-tool.sh update rule)")
        return {"packageName": "/".join(match.groups()), "_datasource": "github-releases"}
    series = ".".join(version.split(".")[:2])
    image = f"ubuntu-base-{version}-base-amd64.tar.gz"
    if name == "mutation-rootfs" and parts.hostname == "cdimage.ubuntu.com" and (
            parts.path == f"/ubuntu-base/releases/{series}/release/{image}"):
        return {"packageName": "ubuntu-base", "_datasource": "custom.ubuntu-base"}
    raise ValueError(f"unsupported source update rule for {name} on {parts.hostname}")


def package_source(package, snapshot):
    parts = source_url(package["url"])
    prefix = f"/ubuntu/{snapshot}/pool/"
    if parts.hostname != "snapshot.ubuntu.com" or not parts.path.startswith(prefix):
        raise ValueError("Ubuntu package source must use the declared dated snapshot")
    name, version, arch = unquote(Path(parts.path).name).removesuffix(".deb").split("_")
    if name != package["name"] or version != package["version"].split(":")[-1] or arch not in ("amd64", "all"):
        raise ValueError("Ubuntu package source/name/version differ; re-pin the snapshot")
    return {"depName": name, "currentValue": package["version"], "_datasource": "deb"}


def canonical_deps(values):
    return sorted(json.dumps(value, sort_keys=True) for value in values)


def py_pattern(js: str) -> str:
    """Renovate named groups (?<name>…) → Python (?P<name>…)."""
    return re.sub(r"\(\?<([A-Za-z]\w*)>", r"(?P<\1>", js)


def managers():
    config = json.loads((ROOT / "renovate.json").read_text(encoding="utf-8"))
    for m in config.get("customManagers", []):
        files = [re.compile(py_pattern(p.strip("/"))) for p in m["managerFilePatterns"]]
        strings = [re.compile(py_pattern(s)) for s in m["matchStrings"]]
        yield m, files, strings


def extract(path: Path, as_name: str, with_source: bool = False):
    """Deps the managers whose file patterns match `as_name` extract from `path`."""
    text = path.read_text(encoding="utf-8")
    found = []
    for m, files, strings in managers():
        if not any(f.search(as_name) for f in files):
            continue
        for s in strings:
            for hit in s.finditer(text):
                dep = {k: v for k, v in hit.groupdict().items() if v is not None}
                if "depName" not in dep and "depNameTemplate" in m:
                    dep["depName"] = m["depNameTemplate"]
                if with_source:
                    dep["_datasource"] = m.get("datasourceTemplate", "")
                found.append(dep)
    return found


def main() -> int:
    errors = []

    toolchain = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
    want = [{"depName": "leanprover/lean4", "currentValue": toolchain.split(":v", 1)[1]}]
    got = extract(ROOT / "lean-toolchain", "lean-toolchain")
    if got != want:
        errors.append(f"lean-toolchain: extracted {got}, want {want}")

    want, versions = [], {}
    for line in (ROOT / "tools/tools.lock").read_text(encoding="utf-8").splitlines():
        cols = line.split()
        if not cols or line.startswith("#") or len(cols) != 5:
            continue
        name, version, platform, _digest, url = cols
        if version not in url:
            errors.append(f"tools.lock: {name} URL does not name version {version}; "
                          f"re-pin with tools/pin-tool.sh {name} {version}")
        if versions.setdefault(name, version) != version:
            errors.append(f"tools.lock: {name} lines name {versions[name]} and {version}")
        if platform == "linux-x86_64":
            try:
                source = tool_source(name, version, url)
                want.append({"depName": name, "currentValue": version, **source})
            except ValueError as exc:
                errors.append(f"tools.lock: {name}: {exc}")
    got = extract(ROOT / "tools/tools.lock", "tools/tools.lock", with_source=True)
    if canonical_deps(got) != canonical_deps(want):
        errors.append(f"tools/tools.lock: extracted {got}, want {want}")

    want = []
    for line in (ROOT / "tools/afl.lock").read_text(encoding="utf-8").splitlines():
        cols = line.split()
        if not cols or line.startswith("#"):
            continue
        if len(cols) != 5 or cols[2] != "source":
            errors.append(f"tools/afl.lock: not `name version source sha256 url`: {line}")
            continue
        _name, version, _kind, _digest, url = cols
        if not url.endswith(f"/v{version}.tar.gz"):
            errors.append(f"tools/afl.lock: URL does not name version {version}; "
                          f"re-pin with tools/fuzz.sh pin {version}")
        repo = "/".join(url.removeprefix("https://github.com/").split("/")[:2])
        want.append({"currentValue": version, "depName": repo})
    got = extract(ROOT / "tools/afl.lock", "tools/afl.lock")
    if not want or got != want:
        errors.append(f"tools/afl.lock: extracted {got}, want {want}")

    recipe_path = ROOT / "tools/mutation-rootfs.lock"
    if recipe_path.exists():
        try:
            recipe = json.loads(recipe_path.read_text())
            snapshot = recipe["snapshot"]
            if recipe.get("schema") != 1 or not re.fullmatch(r"[0-9]{8}T[0-9]{6}Z", snapshot):
                raise ValueError("rootfs schema/snapshot")
            want = [package_source(package, snapshot) for package in recipe["packages"]]
            if not want:
                raise ValueError("rootfs package inventory empty")
            got = extract(recipe_path, "tools/mutation-rootfs.lock", with_source=True)
            if canonical_deps(got) != canonical_deps(want):
                errors.append(f"tools/mutation-rootfs.lock: extracted {got}, want {want}")
        except (ValueError, KeyError) as exc:
            errors.append(f"tools/mutation-rootfs.lock: {exc}")

    for path in (ROOT / "lake-manifest.json", ROOT / "tests/renovate/lake-manifest.json"):
        packages = json.loads(path.read_text(encoding="utf-8")).get("packages", [])
        want = [{"packageName": re.sub(r"\.git$", "", p["url"].removeprefix("https://github.com/")),
                 "currentDigest": p["rev"], "depName": p["name"], "currentValue": p["inputRev"]}
                for p in packages]
        got = extract(path, "lake-manifest.json")
        if got != want:
            errors.append(f"{path.relative_to(ROOT)}: extracted {got}, want {want}")
    if not json.loads((ROOT / "tests/renovate/lake-manifest.json").read_text())["packages"]:
        errors.append("tests/renovate/lake-manifest.json: the fixture must list packages")

    locks = sorted(ROOT.glob("vendor/*/lock.json"))
    if not locks:
        errors.append("vendor/*/lock.json: none found")
    for path in locks:
        lock = json.loads(path.read_text(encoding="utf-8"))
        want = [{"depName": lock["upstream"].removeprefix("https://github.com/"),
                 "currentDigest": lock["commit"]}]
        if "tag" in lock:  # a released package (D131 fvaRecheck): its tag's version too
            want[0]["currentValue"] = lock["version"]
        rel = str(path.relative_to(ROOT))
        got = extract(path, rel)
        if got != want:
            errors.append(f"{rel}: extracted {got}, want {want}")

    capsule_path = ROOT / "verify/capsule.lock"
    capsule = json.loads(capsule_path.read_text(encoding="utf-8"))
    want = [{"depName": capsule["upstream"].removeprefix("https://github.com/"),
             "currentDigest": capsule["commit"]}]
    got = extract(capsule_path, "verify/capsule.lock")
    if got != want:
        errors.append(f"verify/capsule.lock: extracted {got}, want {want}")

    for e in errors:
        print(f"renovate: {e}", file=sys.stderr)
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
