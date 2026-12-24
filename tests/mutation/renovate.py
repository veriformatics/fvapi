#!/usr/bin/env python3
"""Source-pin checks: clean → named plant failure → byte-restored clean; no tool downloads."""

import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def invoke(root):
    result = subprocess.run([sys.executable, "-I", "-B", str(root / "tools/check-renovate.py")],
                            cwd=root, stdin=subprocess.DEVNULL, capture_output=True, text=True,
                            check=False)
    return result.returncode, result.stdout + result.stderr


def main():
    with tempfile.TemporaryDirectory(prefix="fvapi-renovate-source-") as temporary:
        root = Path(temporary)
        paths = ["tools/check-renovate.py", "tools/tools.lock", "tools/afl.lock", "tools/mutation-rootfs.lock",
                 "renovate.json", "lean-toolchain", "lake-manifest.json",
                 "tests/renovate/lake-manifest.json", "verify/capsule.lock"]
        paths += [str(path.relative_to(ROOT)) for path in ROOT.glob("vendor/*/lock.json")]
        for relative in paths:
            target = root / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(ROOT / relative, target)
        rc, output = invoke(root)
        if rc:
            raise AssertionError(f"clean control rc {rc}: {output}")
        tools = root / "tools/tools.lock"
        recipe = root / "tools/mutation-rootfs.lock"
        config = root / "renovate.json"

        def bad_host():
            tools.write_text(tools.read_text().replace("https://github.com/", "https://invalid.example/", 1))

        def bad_github_rule():
            lines = tools.read_text().splitlines()
            for index, line in enumerate(lines):
                if line.startswith("actionlint "):
                    fields = line.split()
                    fields[4] = "https://github.com/rhysd/actionlint/archive/refs/tags/v" + fields[1] + ".tar.gz"
                    lines[index] = " ".join(fields)
            tools.write_text("\n".join(lines) + "\n")

        def bad_ubuntu_rule():
            tools.write_text(tools.read_text().replace("/ubuntu-base/releases/26.04/", "/ubuntu-base/releases/99.99/"))

        def bad_package_host():
            data = json.loads(recipe.read_bytes())
            data["packages"][0]["url"] = data["packages"][0]["url"].replace("snapshot.ubuntu.com", "invalid.example")
            recipe.write_text(json.dumps(data, indent=2) + "\n")

        def bad_snapshot():
            data = json.loads(recipe.read_bytes())
            data["snapshot"] = "19000101T000000Z"
            recipe.write_text(json.dumps(data, indent=2) + "\n")

        def bad_package_version():
            data = json.loads(recipe.read_bytes())
            data["packages"][0]["version"] = "99.0"
            recipe.write_text(json.dumps(data, indent=2) + "\n")

        def bad_update_datasource():
            data = json.loads(config.read_bytes())
            for manager in data["customManagers"]:
                if manager.get("datasourceTemplate") == "custom.ubuntu-base":
                    manager["datasourceTemplate"] = "github-releases"
            config.write_text(json.dumps(data, indent=2) + "\n")

        cases = [("host", tools, bad_host, "unsupported source host"),
                 ("github-rule", tools, bad_github_rule, "release asset"),
                 ("ubuntu-rule", tools, bad_ubuntu_rule, "unsupported source update rule"),
                 ("package-host", recipe, bad_package_host, "unsupported source host"),
                 ("snapshot", recipe, bad_snapshot, "dated snapshot"),
                 ("package-version", recipe, bad_package_version, "name/version differ"),
                 ("update-datasource", config, bad_update_datasource, "tools/tools.lock")]
        for name, path, plant, reason in cases:
            original = path.read_bytes()
            try:
                plant()
                rc, output = invoke(root)
                if rc != 1 or reason not in output:
                    raise AssertionError(f"{name}: planted rc {rc}, missing {reason}: {output}")
            finally:
                path.write_bytes(original)
            rc, output = invoke(root)
            if rc or path.read_bytes() != original:
                raise AssertionError(f"{name}: restoration rc {rc}: {output}")
            print(f"PROBE renovate-source-{name}: control 0, plant 1 naming {reason}, restored 0")
        original = tools.read_bytes()
        lines = tools.read_text().splitlines()
        tools.write_text("\n".join(reversed(lines)) + "\n")
        rc, output = invoke(root)
        tools.write_bytes(original)
        if rc:
            raise AssertionError(f"source order is not an input: rc {rc}: {output}")
        print("PROBE renovate-source-order: reordered valid pins pass")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
