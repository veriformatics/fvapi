#!/usr/bin/env python3
"""Full Lake graph → stage-local reverse invalidation, aggregate/plugin paths included."""

import argparse
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("mutation_key", ROOT / "tools/mutation-key.py")
if SPEC is None or SPEC.loader is None:
    raise ValueError("mutation keys unavailable")
K = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(K)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--revision", help="unfixed projection revision for the red control")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mutation-invalidation-") as temporary:
        root = Path(temporary)
        (root / "tools/lean").mkdir(parents=True)
        projection = root / "tools/lean/LakeProjection.lean"
        if args.revision:
            projection.write_bytes(subprocess.check_output(
                ["git", "show", args.revision + ":tools/lean/LakeProjection.lean"], cwd=ROOT))
        else:
            shutil.copyfile(ROOT / "tools/lean/LakeProjection.lean", projection)
        shutil.copyfile(ROOT / "lean-toolchain", root / "lean-toolchain")
        (root / "lakefile.lean").write_text('''import Lake
open Lake DSL
package fixture
lean_lib Core
lean_lib Mid
lean_lib Outside
lean_lib Plugin where
  precompileModules := true
lean_exe chosen where
  root := `Chosen
lean_exe outside where
  root := `Outside
''')
        for name, text in {"Core": "def core := 1\n", "Mid": "import Core\ndef mid := core\n",
                           "Chosen": "import Mid\nimport Plugin\ndef main : IO Unit := pure ()\n",
                           "Outside": "import Core\ndef main : IO Unit := pure ()\n",
                           "Plugin": "import Core\ndef plugin := core\n"}.items():
            (root / (name + ".lean")).write_text(text)
        (root / "requests.json").write_text(json.dumps([
            {"id": "chosen", "roots": ["Chosen"], "targets": ["chosen"]}]))
        result = subprocess.run(["lean", "--run", "tools/lean/LakeProjection.lean", "requests.json"],
                                cwd=root, capture_output=True, text=True)
        assert result.returncode == 0, result.stdout + result.stderr
        document = json.loads(result.stdout)
        assert "build_graph" in document, "projection must expose the complete import/build graph"
        graph, current = document["build_graph"], document["requests"]["chosen"]
        assert graph["modules"]["Mid.lean"]["imports"] == ["Core.lean"], graph
        assert "Outside.lean" in graph["modules"] and "outside" in graph["executables"], graph
        assert "Outside.lean" not in current["sources"], current
        invalidation = K.artifact_invalidation(graph, current, "Core.lean")
        assert set(invalidation["modules"]) == {"Core.lean", "Mid.lean", "Plugin.lean", "Chosen.lean"}, invalidation
        assert invalidation["executables"] == ["chosen"], invalidation
        assert "build/lib/lean/fixture_Plugin.so" in invalidation["paths"], invalidation
        assert "build/lib/libfixture_Plugin.a" in invalidation["paths"], invalidation
        assert "build/bin/chosen" in invalidation["paths"], invalidation
        assert not any("Outside" in path or "/outside" in path for path in invalidation["paths"]), invalidation
        # A new unrelated node is present in the full graph but absent from this primary's outputs.
        graph["modules"]["Unrelated.lean"] = {"name": "Unrelated", "imports": [], "paths": []}
        assert K.artifact_invalidation(graph, current, "Core.lean") == invalidation
        try:
            K.artifact_invalidation(graph, current, "Absent.lean")
        except ValueError as error:
            assert "missing" in str(error), str(error)
        else:
            raise AssertionError("mutant absent from build graph accepted")
    print("mutation-invalidation: full reverse closure, selected exe, aggregate + plugin paths; unrelated silent")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
