#!/usr/bin/env python3
"""Cell controls on the real launcher: what a cell sees, what it may write, which trees it accepts,
which artifacts a mutant's build starts without."""

import argparse
import importlib.util
import os
from pathlib import Path
import subprocess
import tempfile
from typing import Any
import unittest

SPEC = importlib.util.spec_from_file_location("mutation_support", Path(__file__).with_name("support.py"))
if SPEC is None or SPEC.loader is None:
    raise ValueError("control support unavailable")
S = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(S)
CELL = S.CELL
KEY = S.load("fvapi_mutation_key", S.ROOT / "tools/mutation-key.py")
PROFILE: dict[str, Any] = {}
WORK = Path("/")


class Boundary(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="cell-", dir=WORK)
        self.addCleanup(self.temporary.cleanup)
        self.work = Path(self.temporary.name)
        self.inputs = self.work / "inputs"
        self.inputs.mkdir()
        (self.inputs / "input").write_text("declared bytes\n")
        self.runner = S.ControlRunner(PROFILE, self.work)

    def cell(self, script, *, deadline=10, **fields) -> dict[str, Any]:
        return S.request(self.id(), self.inputs, ["bash", "-e", "-c", script], deadline=deadline, **fields)

    def passes(self, script, **fields):
        record = self.runner.run(self.cell(script, **fields))
        self.assertEqual(record["status"], "pass", record)
        return record

    def test_source_read_only_and_unbound_path_absent(self):
        hidden = self.work / "hidden"
        hidden.write_text("must stay outside")
        self.passes(f'test "$(cat input)" = "declared bytes"; '
                    'if touch input 2>/dev/null; then exit 1; fi; '
                    f'test ! -e "{hidden}"; test ! -e /opt/python/sibling-tool')
        self.assertEqual((self.inputs / "input").read_text(), "declared bytes\n")

    def test_tool_mount_parent_symlink_is_rejected(self):
        outside = self.work / "outside"
        outside.mkdir()
        (self.inputs / ".tools").symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "synthetic mount parent"):
            self.runner.run(self.cell("true"))
        self.assertEqual(list(outside.iterdir()), [])

    def test_absolute_python_startup_keeps_the_pinned_tree_immutable(self):
        tree = next(tool["tree"] for tool in PROFILE["tools"] if tool["name"] == "python")
        subprocess.run([str(Path(tree["path"]) / "bin/python3"), "-I", "-c",
                        "import argparse,hashlib,json,ssl,sqlite3,ctypes,lzma,subprocess,tempfile"],
                       check=True, stdin=subprocess.DEVNULL)
        self.assertEqual(CELL.tree_sha256(Path(tree["path"])), tree["sha256"])

    def test_profile_factory_rejects_an_unregistered_tool(self):
        with self.assertRaisesRegex(ValueError, "unsupported pinned tools"):
            CELL.make_profile(tools=["fvapi-deliberately-missing-tool"])

    def test_fresh_scratch_per_cell(self):
        self.passes("touch /tmp/earlier /scratch/earlier /home/cell/earlier .lake/earlier")
        self.passes("test ! -e /tmp/earlier; test ! -e /scratch/earlier; "
                    "test ! -e /home/cell/earlier; test ! -e .lake/earlier")

    def test_fixed_environment_and_descriptors(self):
        os.environ["FVAPI_CELL_AMBIENT"] = "secret"
        self.addCleanup(os.environ.pop, "FVAPI_CELL_AMBIENT")
        self.passes('test -z "${FVAPI_CELL_AMBIENT:-}"; test "$HOME" = /home/cell; '
                    'test "$PWD" = /workspace; test "$(umask)" = 0022; '
                    'python3 -I -c \'import os; '
                    'assert all(not os.path.exists("/proc/self/fd/" + str(fd)) '
                    'for fd in range(3, 64))\'')

    def test_network_namespace(self):
        self.passes('python3 -I -c \'import socket; s=socket.socket(); s.settimeout(1); '
                    'assert s.connect_ex(("1.1.1.1",443)) != 0\'')

    def test_deadline_is_fixed_without_probe_calibration(self):
        for script in ("sleep 4", "true; sleep 4"):
            record = self.runner.run(self.cell(script, deadline=1))
            self.assertEqual(record["terminal"]["kind"], "timeout", record)
            self.assertEqual(record["status"], "inconclusive", record)
            self.assertEqual(record["invocation"]["stage"]["deadline_s"], 1)

    def test_memory_exhaustion_is_inconclusive(self):
        record = self.runner.run(self.cell('python3 -I -c \'import time; '
                                          'x=bytearray(256*1024*1024); time.sleep(5)\'', memory=32))
        self.assertEqual(record["terminal"]["kind"], "resource", record)
        self.assertEqual(record["status"], "inconclusive", record)

    def test_missing_executable_is_setup(self):
        cell = self.cell("true")
        cell["stage"]["argv"] = ["fvapi-deliberately-missing"]
        record = self.runner.run(cell)
        self.assertEqual(record["terminal"]["kind"], "launcher-error", record)
        self.assertEqual(record["status"], "setup", record)
        self.assertIsNone(record["witness"])

    def test_corrupt_declared_tree_fails_before_execution(self):
        cell = self.cell("true")
        (self.inputs / "input").write_text("changed bytes")
        with self.assertRaisesRegex(ValueError, "tree sha256 mismatch"):
            self.runner.run(cell)

    def test_mode_links_membership_and_absence_have_identity(self):
        baseline = CELL.tree_sha256(self.inputs)
        (self.inputs / "input").chmod(0o600)
        self.assertNotEqual(CELL.tree_sha256(self.inputs), baseline)
        (self.inputs / "input").chmod(0o644)
        self.assertEqual(CELL.tree_sha256(self.inputs), baseline)
        (self.inputs / "empty").mkdir()
        self.assertNotEqual(CELL.tree_sha256(self.inputs), baseline)
        (self.inputs / "empty").rmdir()
        (self.inputs / "link").symlink_to("input")
        linked = CELL.tree_sha256(self.inputs)
        (self.inputs / "link").unlink()
        (self.inputs / "link").symlink_to("absent")
        self.assertNotEqual(CELL.tree_sha256(self.inputs), linked)
        (self.inputs / "link").unlink()
        self.assertEqual(CELL.tree_sha256(self.inputs), baseline)
        (self.inputs / "absent").write_bytes(b"")
        self.assertNotEqual(CELL.tree_sha256(self.inputs), baseline)

    def test_hardlink_topology_is_keyed_and_external_alias_rejected(self):
        before = CELL.tree_sha256(self.inputs)
        os.link(self.inputs / "input", self.inputs / "alias")
        hardlinked = CELL.tree_sha256(self.inputs)
        self.assertNotEqual(hardlinked, before)
        (self.inputs / "alias").unlink()
        (self.inputs / "alias").write_text("declared bytes\n")
        self.assertNotEqual(CELL.tree_sha256(self.inputs), hardlinked)
        (self.inputs / "alias").unlink()
        os.link(self.inputs / "input", self.work / "outside-alias")
        with self.assertRaisesRegex(ValueError, "unbound hardlink alias"):
            CELL.tree_sha256(self.inputs)
        self.assertEqual(CELL.tree_sha256(self.inputs, installed=True), before)

    def test_build_starts_empty_and_its_tree_is_reused_only_unchanged(self):
        product = "test -z \"$(find .lake/build -mindepth 1 -print -quit)\"; printf built > .lake/build/product"
        record = self.passes(product, kind="build", artifacts_out=str(self.work / "published"))
        artifact = record["outputs"]["artifacts"]
        self.assertEqual(artifact, {"path": str(self.work / "published"),
                                    "sha256": CELL.tree_sha256(self.work / "published")})
        self.passes("test ! -e .lake/build/product")
        reused = "test \"$(cat .lake/build/product)\" = built"
        self.passes(reused, artifacts=artifact)
        (self.work / "published/build/product").write_text("poisoned")
        self.runner = S.ControlRunner(PROFILE, self.work)
        with self.assertRaisesRegex(ValueError, "tree sha256 mismatch"):
            self.runner.run(self.cell(reused, artifacts=artifact))

    def test_failed_or_inconclusive_build_exports_nothing(self):
        for script, deadline in (("false", 10), ("sleep 4", 1)):
            record = self.runner.run(self.cell(script, kind="build", deadline=deadline,
                                               artifacts_out=str(self.work / "not-published")))
            self.assertNotIn("outputs", record)
            self.assertFalse((self.work / "not-published").exists())

    def test_build_output_path_is_new_and_inside_output_root(self):
        for output, cause in ((S.ROOT / ".lake/outside-every-output-root", "under output_root"),
                              (self.inputs / "illegal-output", "overlaps"), (self.inputs, "new absolute")):
            with self.assertRaisesRegex(ValueError, cause):
                self.runner.run(self.cell("true", kind="build", artifacts_out=str(output)))

    def test_primary_inputs_cannot_smuggle_cache(self):
        (self.inputs / ".lake").mkdir()
        (self.inputs / ".lake/poisoned.olean").write_bytes(b"forged")
        with self.assertRaisesRegex(ValueError, "inputs .lake"):
            self.runner.run(self.cell("true"))

    def test_mutated_parent_symlink_stays_inside_declared_tree(self):
        outside = self.work / "outside"
        outside.mkdir()
        (outside / "Subject.lean").write_text("def value := 1\n")
        (self.inputs / "link").symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "outside the declared input tree"):
            self.runner.run(self.cell("true", mutant={"file": "link/Subject.lean"}))
        self.assertEqual((outside / "Subject.lean").read_text(), "def value := 1\n")

    def test_source_snapshot_never_follows_a_link_out(self):
        outside, root, target = self.work / "outside", self.work / "root", self.work / "snapshot"
        for path in (outside, root / "dir", target):
            path.mkdir(parents=True)
        (outside / "marker").write_text("untouched")
        (root / "dir/marker").write_text("planted")
        (target / "dir").symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "not a real directory"):
            CELL.snapshot(root, target, ["dir/marker"], "", None, KEY.source_mode)
        self.assertEqual((outside / "marker").read_text(), "untouched")
        (target / "dir").unlink()
        (root / "dir/marker").chmod(0o600)
        CELL.snapshot(root, target, ["dir/marker", "absent"], "package p\n", None, KEY.source_mode)
        self.assertEqual((target / "dir/marker").read_text(), "planted")
        self.assertEqual((target / "dir/marker").stat().st_mode & 0o777, 0o644)

    def test_fixed_environment_is_not_overridden(self):
        cell = self.cell("true")
        cell["stage"]["env"]["PATH"] = "/host/bin"
        with self.assertRaisesRegex(ValueError, "fixed core"):
            self.runner.run(cell)

    def test_failed_profile_has_no_host_fallback(self):
        with self.assertRaisesRegex(ValueError, "unqualified profile"):
            S.ControlRunner(dict(PROFILE, id="unqualified-host"), self.work)
        empty_root = self.work / "empty-root"
        empty_root.mkdir()
        # A failed RootDirectory setup can create root-owned API mountpoints before exec.
        self.addCleanup(subprocess.run, ["sudo", "-n", "rm", "-rf", "--", str(empty_root)], check=True)
        self.runner.profile = dict(PROFILE, rootfs={"path": str(empty_root), "sha256": CELL.tree_sha256(empty_root)})
        record = self.runner.run(self.cell("true"))
        self.assertEqual(record["status"], "setup", record)
        self.assertEqual(record["terminal"]["kind"], "launcher-error", record)

    def test_stale_artifacts_leave_and_unrelated_ones_stay(self):
        lake = self.work / "lake"
        for name in ("Subject", "Consumer", "Main", "Unrelated"):
            for output in (f"lib/lean/{name}.olean", f"lib/lean/{name}.olean.trace", f"ir/{name}.c", f"ir/{name}.c.o"):
                path = lake / "build" / output
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("cached")
        for output in ("bin/affected", "bin/affected.trace", "bin/unrelated", "lib/libAffected.a"):
            path = lake / "build" / output
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("cached")
        removed = CELL.invalidate_artifacts(lake, {
            "modules": ["Subject.lean", "Consumer.lean", "Main.lean"], "executables": ["affected"],
            "paths": ["build/lib/libAffected.a"]}, "Subject.lean")
        self.assertEqual(len(removed), 15)
        left = {str(p.relative_to(lake / "build")) for p in lake.rglob("*") if p.is_file()}
        self.assertEqual(left, {"bin/unrelated", *(f"{d}/Unrelated{s}" for d, s in (
            ("lib/lean", ".olean"), ("lib/lean", ".olean.trace"), ("ir", ".c"), ("ir", ".c.o")))})

    def test_invalidation_requires_the_mutant_and_rejects_parent_escape(self):
        lake, outside = self.work / "lake", self.work / "outside"
        lake.mkdir()
        outside.mkdir()
        (outside / "Subject.olean").write_text("unchanged")
        with self.assertRaisesRegex(ValueError, "complete"):
            CELL.invalidate_artifacts(lake, None, "Subject.lean")
        with self.assertRaisesRegex(ValueError, "mutated module"):
            CELL.invalidate_artifacts(lake, {"modules": ["Other.lean"], "executables": []}, "Subject.lean")
        (lake / "build/lib").mkdir(parents=True)
        (lake / "build/lib/lean").symlink_to(outside, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "escapes"):
            CELL.invalidate_artifacts(lake, {"modules": ["Subject.lean"], "executables": []}, "Subject.lean")
        self.assertEqual((outside / "Subject.olean").read_text(), "unchanged")


def main():
    global WORK
    rc = S.parented()
    if rc is not None:
        return rc
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", required=True, type=Path)
    WORK = parser.parse_args().work.resolve()
    WORK.mkdir(parents=True, exist_ok=True)
    PROFILE.update(CELL.make_profile())
    result = unittest.TextTestRunner(verbosity=1).run(unittest.defaultTestLoader.loadTestsFromTestCase(Boundary))
    return 0 if result.wasSuccessful() else 1


if __name__ == "__main__":
    raise SystemExit(main())
