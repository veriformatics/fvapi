"""Named test cases for U8 sections D1, D2, and D3."""
from __future__ import annotations

import copy
import os
import shutil
import stat
import subprocess
from collections.abc import Iterator
from pathlib import Path

from TestsU8 import reference as ref
from TestsU8.probe import (
    Case,
    Env,
    J,
    assert_refused,
    check,
    h,
    make_bundle,
    make_bundle_ref,
    make_checker,
    make_code,
    make_entry_revision,
    make_hit_answer,
    make_manifest,
    make_target,
    same,
)


def d1_object_bounds(env: Env) -> None:
    empty_sha = ref.sha256_hex(b"")
    one = b"A"
    one_sha = ref.sha256_hex(one)
    # 4 MiB and 16 MiB payloads
    p4m = b"\x5a" * ref.PIECE_SIZE
    p4m_sha = ref.sha256_hex(p4m)
    p4m1 = p4m + b"\x00"
    p4m1_sha = ref.sha256_hex(p4m1)
    a16m = b"\x3c" * ref.MAX_ARCHIVE
    a16m_sha = ref.sha256_hex(a16m)
    a16m1 = a16m + b"\x00"
    a16m1_sha = ref.sha256_hex(a16m1)

    with env.open_probe() as p:
        # Archive bounds
        same(p.obj("archive", 0, empty_sha, b""), False, "archive 0 bytes")
        same(p.obj("archive", 1, one_sha, one), True, "archive 1 byte")
        same(p.obj("archive", 1, one_sha, b"B"), False, "archive 1 byte flipped")
        same(p.obj("archive", 2, one_sha, one), False, "archive short by 1")
        same(p.obj("archive", 1, one_sha, b"AA"), False, "archive long by 1")
        same(p.obj("archive", 1, one_sha.upper(), one), False, "archive uppercase sha")
        same(p.obj("archive", 1, one_sha[:-1], one), False, "archive 63 hex")
        same(p.obj("archive", 1, one_sha + "0", one), False, "archive 65 hex")
        same(p.obj("archive", ref.MAX_ARCHIVE, a16m_sha, a16m), True, "archive 16 MiB")
        same(p.obj("archive", ref.MAX_ARCHIVE + 1, a16m1_sha, a16m1), False, "archive 16 MiB + 1")

        # Piece bounds
        same(p.obj("piece", 0, empty_sha, b""), False, "piece 0 bytes")
        same(p.obj("piece", 1, one_sha, one), True, "piece 1 byte")
        same(p.obj("piece", 1, one_sha, b"B"), False, "piece 1 byte flipped")
        same(p.obj("piece", 2, one_sha, one), False, "piece short by 1")
        same(p.obj("piece", 1, one_sha, b"AA"), False, "piece long by 1")
        same(p.obj("piece", 1, one_sha.upper(), one), False, "piece uppercase sha")
        same(p.obj("piece", ref.PIECE_SIZE, p4m_sha, p4m), True, "piece 4 MiB")
        same(p.obj("piece", ref.PIECE_SIZE + 1, p4m1_sha, p4m1), False, "piece 4 MiB + 1")


def d1_export_checks(env: Env) -> None:
    p_full_a = b"A" * ref.PIECE_SIZE
    p_full_b = b"B" * ref.PIECE_SIZE
    p_tail = b"C"
    # Export 0: 1 piece (1 B); Export 1: 2 pieces (4 MiB + 1 B); Export 2: 3 pieces (8 MiB + 1 B)
    e0_pieces = [b"X"]
    e1_pieces = [p_full_a, p_tail]
    e2_pieces = [p_full_a, p_full_b, p_tail]

    def mk_exp(ps: list[bytes]) -> J:
        whole = b"".join(ps)
        return {
            "axioms": [],
            "bytes": len(whole),
            "pieces": [ref.sha256_hex(x) for x in ps],
            "sha256": ref.sha256_hex(whole),
        }

    m = make_manifest()
    m["entry"]["targets"] = [make_target(spec_id=f"s{i}") for i in range(3)]
    m["proofs"] = [{"axioms": [], "export": i} for i in range(3)]
    m["exports"] = [mk_exp(e0_pieces), mk_exp(e1_pieces), mk_exp(e2_pieces)]
    raw_m = ref.canonical_json(m)

    # Manifest with valid per-piece sha256s, but WRONG whole-export sha256
    m_bad_whole = copy.deepcopy(m)
    old_sha = m_bad_whole["exports"][1]["sha256"]
    m_bad_whole["exports"][1]["sha256"] = ("0" if old_sha[0] != "0" else "1") + old_sha[1:]
    raw_bad_whole = ref.canonical_json(m_bad_whole)

    with env.open_probe() as p:
        same(p.export(raw_m, 0, e0_pieces), True, "export 0 (1 piece)")
        same(p.export(raw_m, 1, e1_pieces), True, "export 1 (2 pieces 4MiB+1)")
        same(p.export(raw_m, 2, e2_pieces), True, "export 2 (3 pieces 8MiB+1)")
        same(p.export(raw_m, 0, e1_pieces), False, "wrong export files at place 0")
        same(p.export(raw_m, 1, [p_tail, p_full_a]), False, "swapped pieces")
        same(p.export(raw_m, 1, [b"Z" + p_full_a[1:], p_tail]), False, "flipped byte in piece 0")
        same(p.export(raw_m, 1, [p_full_a, b"D"]), False, "flipped byte in piece 1")
        same(p.export(raw_m, 1, [p_full_a, b""]), False, "truncated last piece")
        same(p.export(raw_m, 1, [p_full_a, b"CC"]), False, "extended last piece")
        same(p.export(raw_m, 1, [p_full_a]), False, "missing last piece")
        same(p.export(raw_bad_whole, 1, e1_pieces), False, "wrong whole export sha256 despite valid pieces")


def d1_export_pieces_strict(env: Env) -> None:
    """D1 + E Takes: right bytes cut at another place, equal-size pieces swapped, piece given twice."""
    p0 = b"A" * ref.PIECE_SIZE
    p1 = b"B" * 100
    q0 = b"0" * ref.PIECE_SIZE
    q1 = b"1" * ref.PIECE_SIZE
    small = b"0123456789"

    def mk_exp(ps_sha: list[str], total_bytes: int, whole_sha: str) -> J:
        return {"axioms": [], "bytes": total_bytes, "pieces": ps_sha, "sha256": whole_sha}

    m = make_manifest()
    m["entry"]["targets"] = [make_target(spec_id=f"s{i}") for i in range(6)]
    m["proofs"] = [{"axioms": [], "export": i} for i in range(6)]
    m["exports"] = [
        # 0: 2-piece export (4 MiB + 100 B)
        mk_exp([ref.sha256_hex(p0), ref.sha256_hex(p1)], len(p0) + len(p1), ref.sha256_hex(p0 + p1)),
        # 1: 1-piece small export (10 B)
        mk_exp([ref.sha256_hex(small)], len(small), ref.sha256_hex(small)),
        # 2: 2 equal-size 4 MiB pieces (honest)
        mk_exp([ref.sha256_hex(q0), ref.sha256_hex(q1)], 2 * ref.PIECE_SIZE, ref.sha256_hex(q0 + q1)),
        # 3: 2 equal-size 4 MiB pieces where whole sha256 matches SWAPPED concat q1+q0
        mk_exp([ref.sha256_hex(q0), ref.sha256_hex(q1)], 2 * ref.PIECE_SIZE, ref.sha256_hex(q1 + q0)),
        # 4: 2 equal-size 4 MiB pieces where whole sha256 matches DUPLICATED concat q0+q0 (while pieces[1] expects q1)
        mk_exp([ref.sha256_hex(q0), ref.sha256_hex(q1)], 2 * ref.PIECE_SIZE, ref.sha256_hex(q0 + q0)),
        # 5: 2 equal-size 4 MiB pieces where manifest legitimately names [q1, q1]
        mk_exp([ref.sha256_hex(q1), ref.sha256_hex(q1)], 2 * ref.PIECE_SIZE, ref.sha256_hex(q1 + q1)),
    ]
    raw_m = ref.canonical_json(m)

    checks: list[tuple[str, int, list[bytes], bool]] = [
        # Baseline positives
        ("cut-baseline", 0, [p0, p1], True),
        ("small-baseline", 1, [small], True),
        ("equal-baseline", 2, [q0, q1], True),
        ("legit-dup-baseline", 5, [q1, q1], True),
        # Right bytes cut at another place (same concatenation bytes + sha256!)
        ("cut-shift-minus1", 0, [p0[:-1], p0[-1:] + p1], False),
        ("cut-shift-100", 0, [p0[:100], p0[100:] + p1], False),
        ("cut-shift-mid", 0, [p0[:2_000_000], p0[2_000_000:] + p1], False),
        ("cut-three-pieces", 0, [p0[:1_000_000], p0[1_000_000:], p1], False),
        ("cut-single-over-4m", 0, [p0 + p1], False),
        ("small-cut-two", 1, [small[:5], small[5:]], False),
        ("small-extra-empty", 1, [small, b""], False),
        # Two pieces of equal size swapped (both honest and adversarial concat-matching manifest!)
        ("equal-swapped", 2, [q1, q0], False),
        ("equal-swapped-concat-match", 3, [q1, q0], False),
        # A piece given twice (too many for 1-piece, wrong second piece, and adversarial concat-matching!)
        ("small-given-twice", 1, [small, small], False),
        ("equal-given-twice", 2, [q0, q0], False),
        ("equal-given-twice-concat-match", 4, [q0, q0], False),
    ]
    with env.open_probe() as p:
        for label, place, pieces, want in checks:
            same(ref.check_export(m, place, pieces), want, f"ref export {label}")
            same(p.export(raw_m, place, pieces), want, f"export {label}")


def verify_unpacked(dest: Path, content: list[tuple[str, bytes]]) -> None:
    """Assert exact files, bytes, modes 0600/0700, no symlinks, and nothing extra."""
    plan = ref.plan_result(content)
    st_root = os.lstat(dest)
    check(stat.S_ISDIR(st_root.st_mode), f"root not dir: {dest}")
    same(stat.S_IMODE(st_root.st_mode), 0o700, "root dir mode")

    seen_dirs: set[str] = set()
    seen_files: dict[str, bytes] = {}
    for cur_str, dirnames, filenames in os.walk(dest, followlinks=False):
        cur = Path(cur_str)
        rel_cur = "" if cur == dest else cur.relative_to(dest).as_posix()
        for d in dirnames:
            dp = cur / d
            st = os.lstat(dp)
            check(stat.S_ISDIR(st.st_mode) and not stat.S_ISLNK(st.st_mode), f"expected real dir: {dp}")
            same(stat.S_IMODE(st.st_mode), 0o700, f"dir mode {dp}")
            seen_dirs.add(d if not rel_cur else f"{rel_cur}/{d}")
        for f in filenames:
            fp = cur / f
            st = os.lstat(fp)
            check(stat.S_ISREG(st.st_mode) and not stat.S_ISLNK(st.st_mode), f"expected real file: {fp}")
            same(stat.S_IMODE(st.st_mode), 0o600, f"file mode {fp}")
            seen_files[f if not rel_cur else f"{rel_cur}/{f}"] = fp.read_bytes()

    same(seen_dirs, set(plan.dirs), "unpacked directories set")
    same(seen_files, plan.files, "unpacked files and bytes")


def d2_unpack_clean(env: Env) -> None:
    p100_flat = "f" * 100
    p100_nested = "d/" * 49 + "ab"
    extra = [
        ("A/empty.bin", b""),
        ("A/sub/bin.dat", bytes(range(256)) + b"\x00\xff"),
        (p100_nested, b"deep-100"),
        (p100_flat, b"flat-100"),
    ]
    arch, _, content = make_bundle(extra, full=True)
    arch_file = env.home / "valid.tar"
    arch_file.write_bytes(arch)

    parent = env.home / "u-parent"
    parent.mkdir(mode=0o700)
    dest = parent / ("t" * 100)  # 100-byte destination name too

    with env.open_probe() as p:
        res = p.unpack_file(arch_file, dest)
        same(res, {"done": True}, f"d2 unpack failed: {res!r}")
    # Nothing beside PATH in parent
    same(sorted(os.listdir(parent)), [dest.name], "D2 nothing beside PATH")
    verify_unpacked(dest, content)

    # Cross-check with GNU tar -xf
    tar_exe = shutil.which("tar")
    check(tar_exe is not None, "tar installed")
    assert tar_exe is not None
    tar_dir = env.home / "tar-out"
    tar_dir.mkdir()
    r = subprocess.run([tar_exe, "-xf", str(arch_file), "-C", str(tar_dir)], capture_output=True, timeout=15)
    same(r.returncode, 0, f"tar -xf failed: {r.stderr.decode('utf-8', 'replace')}")
    for path, data in content:
        same((tar_dir / path).read_bytes(), data, f"tar -xf matches {path}")


def d2_unpack_refusals(env: Env) -> None:
    arch, _, _ = make_bundle([("a/b.txt", b"hello")])
    arch_file = env.home / "good.tar"
    arch_file.write_bytes(arch)
    bad_file = env.home / "bad.tar"
    bad_file.write_bytes(arch[:-1024])  # missing end blocks

    with env.open_probe() as p:
        # 1. Existing regular file
        d1 = env.home / "c-file"
        d1.mkdir()
        target1 = d1 / "dst"
        target1.write_bytes(b"sentinel")
        res = p.unpack_file(arch_file, target1)
        check("done" not in res, f"unpack over file must refuse: {res!r}")
        same(target1.read_bytes(), b"sentinel", "existing file preserved")
        same(os.listdir(d1), ["dst"], "nothing beside PATH after file refusal")

        # 2. Existing empty directory
        d2 = env.home / "c-edir"
        d2.mkdir()
        target2 = d2 / "dst"
        target2.mkdir()
        res = p.unpack_file(arch_file, target2)
        check("done" not in res, f"unpack over empty dir must refuse: {res!r}")
        same(os.listdir(target2), [], "empty dir stayed empty")
        same(os.listdir(d2), ["dst"], "nothing beside PATH after empty dir refusal")

        # 3. Existing full directory
        d3 = env.home / "c-fdir"
        d3.mkdir()
        target3 = d3 / "dst"
        target3.mkdir()
        (target3 / "keep").write_bytes(b"stay")
        res = p.unpack_file(arch_file, target3)
        check("done" not in res, f"unpack over full dir must refuse: {res!r}")
        same((target3 / "keep").read_bytes(), b"stay", "full dir preserved")
        same(os.listdir(d3), ["dst"], "nothing beside PATH after full dir refusal")

        # 4. Existing symlink to directory
        d4 = env.home / "c-linkdir"
        d4.mkdir()
        real_dir = env.home / "real-target-dir"
        real_dir.mkdir()
        target4 = d4 / "dst"
        target4.symlink_to(real_dir)
        res = p.unpack_file(arch_file, target4)
        check("done" not in res, f"unpack over dir symlink must refuse: {res!r}")
        check(target4.is_symlink(), "symlink preserved")
        same(os.listdir(real_dir), [], "symlink target untouched")
        same(os.listdir(d4), ["dst"], "nothing beside PATH after dir symlink refusal")

        # 5. Existing symlink to file
        d5 = env.home / "c-linkfile"
        d5.mkdir()
        real_file = env.home / "real-target-file"
        real_file.write_bytes(b"orig")
        target5 = d5 / "dst"
        target5.symlink_to(real_file)
        res = p.unpack_file(arch_file, target5)
        check("done" not in res, f"unpack over file symlink must refuse: {res!r}")
        check(target5.is_symlink(), "file symlink preserved")
        same(real_file.read_bytes(), b"orig", "file symlink target untouched")
        same(os.listdir(d5), ["dst"], "nothing beside PATH after file symlink refusal")

        # 6. Dangling symlink
        d6 = env.home / "c-dangle"
        d6.mkdir()
        ghost = env.home / "never-created"
        target6 = d6 / "dst"
        target6.symlink_to(ghost)
        res = p.unpack_file(arch_file, target6)
        check("done" not in res, f"unpack over dangling symlink must refuse: {res!r}")
        check(target6.is_symlink() and not ghost.exists(), "dangling symlink preserved, ghost uncreated")
        same(os.listdir(d6), ["dst"], "nothing beside PATH after dangling symlink refusal")

        # 7. Missing parent directory
        target7 = env.home / "no-such-parent" / "dst"
        res = p.unpack_file(arch_file, target7)
        check("done" not in res, f"unpack missing parent must refuse: {res!r}")
        check(not target7.parent.exists(), "missing parent stays absent")

        # 8. Parent is a file
        pf = env.home / "parent-file"
        pf.write_bytes(b"x")
        res = p.unpack_file(arch_file, pf / "dst")
        check("done" not in res, f"unpack parent-as-file must refuse: {res!r}")

        # 9. Parent not writable
        ro = env.home / "ro-parent"
        ro.mkdir(mode=0o700)
        ro.chmod(0o500)
        try:
            check(not os.access(ro, os.W_OK), "test must run unprivileged for unwritable parent")
            res = p.unpack_file(arch_file, ro / "dst")
            check("done" not in res, f"unpack unwritable parent must refuse: {res!r}")
            same(os.listdir(ro), [], "unwritable parent stayed empty")
        finally:
            ro.chmod(0o700)

        # 10. Malformed archive leaves parent clean and PATH absent
        d10 = env.home / "c-bad"
        d10.mkdir()
        res = p.unpack_file(bad_file, d10 / "dst")
        check("done" not in res, f"unpack bad archive must refuse: {res!r}")
        same(os.listdir(d10), [], "bad archive left nothing in parent")


def d2_unpack_over_a1_bounds(env: Env) -> None:
    """A1/D2: unpack refuses archives over A1 bounds (4097 files, >16 MiB, device, case collision) and makes nothing."""
    # 1. 4,097 files (valid ustar headers, exceeds A1's 4,096 file cap)
    c_4097 = [("manifest.json", b"{}"), *[(f"f{i:04d}", b"") for i in range(4096)]]
    arch_4097 = env.home / "over-4097.tar"
    arch_4097.write_bytes(ref.pack_raw(c_4097))

    # 2. 16,777,728 bytes (1 file byte over A1's 16,777,216 archive cap)
    max_second = ref.MAX_ARCHIVE - 2048
    c_over_size = [("manifest.json", b""), ("a", b"\x42" * (max_second + 1))]
    arch_over_size = env.home / "over-16m.tar"
    arch_over_size.write_bytes(ref.pack_raw(c_over_size))

    # 3. Windows device name + case collision
    arch_dev = env.home / "over-dev.tar"
    arch_dev.write_bytes(ref.pack_raw([("manifest.json", b"{}"), ("con.txt", b"x")]))
    arch_case = env.home / "over-case.tar"
    arch_case.write_bytes(ref.pack_raw([("manifest.json", b"{}"), ("A", b"1"), ("a", b"2")]))

    with env.open_probe() as p:
        for label, af in [
            ("4097-files", arch_4097),
            ("over-16m", arch_over_size),
            ("device-name", arch_dev),
            ("case-collision", arch_case),
        ]:
            parent = env.home / f"p-{label}"
            parent.mkdir(mode=0o700)
            dest = parent / "dst"
            res = p.unpack_file(af, dest)
            assert_refused(res, f"unpack {label}")
            check(not dest.exists() and not dest.is_symlink(), f"unpack {label} created PATH")
            same(os.listdir(parent), [], f"unpack {label} left files in parent")


def d3_hit_checks(env: Env) -> None:
    arch, man, content = make_bundle([("M.lean", b"def x := 1\n")], full=True)
    good = make_hit_answer(arch, man, content)
    good_raw = ref.canonical_json(good)

    # Additive unknown fields + non-canonical whitespace + non-empty other_matches + empty required_features
    good_extra = copy.deepcopy(good)
    good_extra["future_field"] = {"nested": [1, 2]}
    good_extra["required_features"] = []
    good_extra["bundle"]["extra_b"] = "ok"
    good_extra["other_matches"] = {
        "count": 2,
        "items": [{"id": "other", "revision": 1}],
        "next_cursor": "cur1",
    }
    good_ws = b"  \n" + ref.canonical_json(good_extra).replace(b":", b" : ") + b"\n"

    bad_answers: list[tuple[str, bytes]] = []

    def add_mut(label: str, fn) -> None:
        cp = copy.deepcopy(good)
        fn(cp)
        bad_answers.append((label, ref.canonical_json(cp)))

    add_mut("entry-diff", lambda a: a.__setitem__("entry", "other.entry"))
    add_mut("rev-minus1", lambda a: a.__setitem__("revision", 2))
    add_mut("packed-plus1", lambda a: a["bundle"].__setitem__("packed_bytes", a["bundle"]["packed_bytes"] + 1))
    add_mut("packed-minus1", lambda a: a["bundle"].__setitem__("packed_bytes", a["bundle"]["packed_bytes"] - 1))
    add_mut("unpacked-plus1", lambda a: a["bundle"].__setitem__("unpacked_bytes", a["bundle"]["unpacked_bytes"] + 1))
    add_mut("unpacked-minus1", lambda a: a["bundle"].__setitem__("unpacked_bytes", a["bundle"]["unpacked_bytes"] - 1))
    add_mut("missing-entry", lambda a: a.pop("entry"))

    with env.open_probe() as p:
        same(ref.check_hit(arch, good_raw), True, "ref hit good")
        same(p.hit(arch, good_raw), True, "hit good")
        same(ref.check_hit(arch, good_ws), True, "ref hit additive+ws")
        same(p.hit(arch, good_ws), True, "hit additive+ws")
        for label, raw in bad_answers:
            same(ref.check_hit(arch, raw), False, f"ref hit {label}")
            same(p.hit(arch, raw), False, f"hit {label}")


def d3_entry_checks(env: Env) -> None:
    # Minimal (no artifact_sha256, no checker, no code)
    arch_min, man_min, cont_min = make_bundle([("M.lean", b"x")], full=False)
    rev_min = make_entry_revision(arch_min, man_min, cont_min, admitted_ms=0)
    rev_min_raw = ref.canonical_json(rev_min)

    # Full (all 12 members present, 2 targets)
    def add_two_targets(m: J) -> None:
        m["entry"]["targets"] = [
            make_target("spec.a", "sa", "M.A", "M.A.t"),
            make_target("spec.b", "sb", "M.B", "M.B.t"),
        ]
        m["proofs"] = [{"axioms": ["propext"], "export": 0}, {"axioms": [], "export": 0}]

    arch, man, cont = make_bundle([("M.lean", b"x")], full=True, mutate_manifest=add_two_targets)
    rev = make_entry_revision(arch, man, cont, admitted_ms=999999)
    rev_raw = ref.canonical_json(rev)

    # Different admitted_ms + root additive + whitespace
    rev_root_alt = copy.deepcopy(rev)
    rev_root_alt["admitted_ms"] = 42
    rev_root_alt["future"] = True
    rev_root_alt["required_features"] = []
    rev_root_alt["bundle"]["x"] = 1
    rev_root_alt_raw = b" " + ref.canonical_json(rev_root_alt) + b"\n"

    bad_full: list[tuple[str, J]] = []

    def mut(label: str, fn) -> None:
        cp = copy.deepcopy(rev)
        fn(cp)
        bad_full.append((label, cp))

    mut("id", lambda r: r.__setitem__("id", "other.id"))
    mut("revision", lambda r: r.__setitem__("revision", 2))
    mut("title", lambda r: r.__setitem__("title", "Other Title"))
    mut("kind", lambda r: r.__setitem__("kind", "theorem"))
    mut("claim", lambda r: r.__setitem__("claim", "Other claim"))
    mut("subject.name", lambda r: r["subject"].__setitem__("name", "other"))
    mut("subject.art-diff", lambda r: r["subject"].__setitem__("artifact_sha256", h("other-art")))
    mut("subject.art-absent", lambda r: r["subject"].pop("artifact_sha256"))
    mut("targets-fewer", lambda r: r.__setitem__("targets", r["targets"][:1]))
    mut("targets-order", lambda r: r.__setitem__("targets", list(reversed(r["targets"]))))
    mut("target.spec_id", lambda r: r["targets"][0].__setitem__("spec_id", "spec.z"))
    mut("target.digest", lambda r: r["targets"][0].__setitem__("statement_digest", "sd1:" + h("z")))
    mut("target.module", lambda r: r["targets"][0].__setitem__("module", "Other.M"))
    mut("target.decl", lambda r: r["targets"][0].__setitem__("declaration", "Other.D"))
    mut("toolchain", lambda r: r.__setitem__("toolchain", "lean-4.36.0"))
    mut("licence_spdx", lambda r: r.__setitem__("licence_spdx", "MIT"))
    mut("terms-diff", lambda r: r.__setitem__("terms", "other terms"))
    mut("terms-absent", lambda r: r.pop("terms"))
    mut("checker-absent", lambda r: (r.pop("checker"), r.__setitem__("has_checker", False)))
    mut("checker-spec", lambda r: r["checker"].__setitem__("spec_id", "other"))
    mut("checker-decl", lambda r: r["checker"].__setitem__("declaration", "Other.check"))
    mut("checker-cov", lambda r: r["checker"].__setitem__("coverage", "partial"))
    mut("code-absent", lambda r: r.pop("code"))
    mut("code-imports", lambda r: r["code"].__setitem__("imports", 9))
    mut("code-data_bytes", lambda r: r["code"].__setitem__("data_bytes", 9))
    mut("code-segments-diff", lambda r: r["code"].__setitem__("segments", "32"))
    mut("code-segments-absent", lambda r: r["code"].pop("segments"))
    mut("code-start-diff", lambda r: r["code"].__setitem__("start", 9))
    mut("code-start-absent", lambda r: r["code"].pop("start"))
    mut("code-call_ctors-diff", lambda r: r["code"].__setitem__("call_ctors", 9))
    mut("code-call_ctors-absent", lambda r: r["code"].pop("call_ctors"))
    mut("code-relocs-diff", lambda r: r["code"].__setitem__("apply_data_relocs", 9))
    mut("code-relocs-absent", lambda r: r["code"].pop("apply_data_relocs"))
    mut("code-init-diff", lambda r: r["code"].__setitem__("initialize", 9))
    mut("code-init-absent", lambda r: r["code"].pop("initialize"))
    mut("code-fns-fewer", lambda r: r["code"].__setitem__("functions", r["code"]["functions"][:1]))
    mut("code-fns-order", lambda r: r["code"].__setitem__("functions", list(reversed(r["code"]["functions"]))))
    mut("code-fn-name-diff", lambda r: r["code"]["functions"][0].__setitem__("name", "other"))
    mut("code-fn-name-absent", lambda r: r["code"]["functions"][0].pop("name"))
    mut("code-fn-name-extra", lambda r: r["code"]["functions"][1].__setitem__("name", "added"))
    mut("code-fn-fp", lambda r: r["code"]["functions"][0].__setitem__("fingerprint", "cf1:" + h("other")))
    mut("code-fn-things", lambda r: r["code"]["functions"][0].__setitem__("things", "f9 t9"))
    mut("packed-plus1", lambda r: r["bundle"].__setitem__("packed_bytes", r["bundle"]["packed_bytes"] + 1))
    mut("packed-minus1", lambda r: r["bundle"].__setitem__("packed_bytes", r["bundle"]["packed_bytes"] - 1))
    mut("unpacked-plus1", lambda r: r["bundle"].__setitem__("unpacked_bytes", r["bundle"]["unpacked_bytes"] + 1))
    mut("unpacked-minus1", lambda r: r["bundle"].__setitem__("unpacked_bytes", r["bundle"]["unpacked_bytes"] - 1))

    # Optional present in revision but absent in minimal manifest
    bad_min: list[tuple[str, J]] = []
    for label, fn in [
        ("min-art-added", lambda r: r["subject"].__setitem__("artifact_sha256", h("a"))),
        ("min-checker-added", lambda r: (r.__setitem__("checker", make_checker()), r.__setitem__("has_checker", True))),
        ("min-code-added", lambda r: r.__setitem__("code", make_code())),
    ]:
        cp = copy.deepcopy(rev_min)
        fn(cp)
        bad_min.append((label, cp))

    with env.open_probe() as p:
        same(ref.check_entry(arch_min, rev_min_raw), True, "ref entry min")
        same(p.entry(arch_min, rev_min_raw), True, "entry min")
        same(ref.check_entry(arch, rev_raw), True, "ref entry full")
        same(p.entry(arch, rev_raw), True, "entry full")
        same(ref.check_entry(arch, rev_root_alt_raw), True, "ref entry root-additive+ws")
        same(p.entry(arch, rev_root_alt_raw), True, "entry root-additive+ws")

        for label, obj in bad_full:
            raw = ref.canonical_json(obj)
            same(ref.check_entry(arch, raw), False, f"ref entry {label}")
            same(p.entry(arch, raw), False, f"entry {label}")
        for label, obj in bad_min:
            raw = ref.canonical_json(obj)
            same(ref.check_entry(arch_min, raw), False, f"ref entry {label}")
            same(p.entry(arch_min, raw), False, f"entry {label}")


def d3_entry_nested_additive(env: Env) -> None:
    """docs/api.md + D3: response ignores unknown additive members at every level."""
    arch, man, cont = make_bundle([("M.lean", b"x")], full=True)
    rev = make_entry_revision(arch, man, cont)
    nested_variants: list[tuple[str, J]] = [
        ("subject.extra", {**rev, "subject": {**rev["subject"], "future": 1}}),
        ("target.extra", {**rev, "targets": [{**rev["targets"][0], "future": 1}]}),
        ("checker.extra", {**rev, "checker": {**rev["checker"], "future": 1}}),
        ("code.extra", {**rev, "code": {**rev["code"], "future": 1}}),
        ("code.fn.extra", {**rev, "code": {**rev["code"], "functions": [{**rev["code"]["functions"][0], "future": 1}, rev["code"]["functions"][1]]}}),
    ]
    with env.open_probe() as p:
        for label, obj in nested_variants:
            raw = ref.canonical_json(obj)
            same(ref.check_entry(arch, raw), True, f"ref entry {label}")
            same(p.entry(arch, raw), True, f"entry {label}")


def d3_bundle_other_archive(env: Env) -> None:
    """D3: well-formed bundle ref of ANOTHER archive with equal packed + unpacked sizes fails hit and entry."""
    arch1, man1, cont1 = make_bundle([("M.lean", b"def x := 1\n")], full=True)
    arch2, man2, cont2 = make_bundle([("M.lean", b"def x := 2\n")], full=True)
    bref1 = make_bundle_ref(arch1, cont1)
    bref2 = make_bundle_ref(arch2, cont2)
    same(bref1["packed_bytes"], bref2["packed_bytes"], "equal packed_bytes setup")
    same(bref1["unpacked_bytes"], bref2["unpacked_bytes"], "equal unpacked_bytes setup")
    check(bref1["sha256"] != bref2["sha256"], "distinct archive sha256 setup")

    hit1 = make_hit_answer(arch1, man1, cont1)
    hit_other = {**hit1, "bundle": bref2}
    rev1 = make_entry_revision(arch1, man1, cont1)
    rev_other = {**rev1, "bundle": bref2}

    with env.open_probe() as p:
        same(ref.check_hit(arch1, ref.canonical_json(hit1)), True, "ref hit own bundle")
        same(p.hit(arch1, ref.canonical_json(hit1)), True, "hit own bundle")
        same(ref.check_hit(arch1, ref.canonical_json(hit_other)), False, "ref hit other archive bundle")
        same(p.hit(arch1, ref.canonical_json(hit_other)), False, "hit other archive bundle")

        same(ref.check_entry(arch1, ref.canonical_json(rev1)), True, "ref entry own bundle")
        same(p.entry(arch1, ref.canonical_json(rev1)), True, "entry own bundle")
        same(ref.check_entry(arch1, ref.canonical_json(rev_other)), False, "ref entry other archive bundle")
        same(p.entry(arch1, ref.canonical_json(rev_other)), False, "entry other archive bundle")


def d3_entry_twelve_members(env: Env) -> None:
    """D3: each of E's twelve members varied alone to another valid value, plus checker/code absent on either side."""
    arch_full, man_full, cont_full = make_bundle([("M.lean", b"x")], full=True)
    rev_full = make_entry_revision(arch_full, man_full, cont_full)

    other_code: J = {
        "apply_data_relocs": 14,
        "call_ctors": 13,
        "data_bytes": 256,
        "functions": [{"fingerprint": f"cf1:{h('other-fn')}", "name": "other_calc", "things": "f2 t1"}],
        "imports": 7,
        "initialize": 15,
        "segments": "128 128",
        "start": 2,
    }
    twelve: list[tuple[str, J]] = [
        ("1-id", {**rev_full, "id": "other.entry"}),
        ("2-revision", {**rev_full, "revision": 2}),
        ("3-title", {**rev_full, "title": "Another Valid Title"}),
        ("4-kind", {**rev_full, "kind": "theorem"}),
        ("5-claim", {**rev_full, "claim": "Proves another valid theorem."}),
        ("6-subject", {**rev_full, "subject": {"artifact_sha256": h("other-art"), "name": "other-subject"}}),
        ("7-targets", {**rev_full, "targets": [make_target("spec.other", "stmt-other", "Other.Mod", "Other.Mod.thm")]}),
        ("8-toolchain", {**rev_full, "toolchain": "lean-4.36.0"}),
        ("9-licence_spdx", {**rev_full, "licence_spdx": "MIT"}),
        ("10-terms", {**rev_full, "terms": "provisional: internal evaluation v2"}),
        ("11-checker", {**rev_full, "checker": {"coverage": "partial", "declaration": "Other.check", "spec_id": "spec.other"}}),
        ("12-code", {**rev_full, "code": other_code}),
        # Absent on revision side (present in manifest)
        ("checker-absent-in-rev", {k: v for k, v in {**rev_full, "has_checker": False}.items() if k != "checker"}),
        ("code-absent-in-rev", {k: v for k, v in rev_full.items() if k != "code"}),
    ]

    # Absent on manifest side (present in revision)
    def drop_checker(m: J) -> None:
        m["entry"].pop("checker", None)

    def drop_code(m: J) -> None:
        m["entry"].pop("code", None)

    arch_no_chk, man_no_chk, cont_no_chk = make_bundle([("M.lean", b"x")], full=True, mutate_manifest=drop_checker)
    rev_no_chk_ok = make_entry_revision(arch_no_chk, man_no_chk, cont_no_chk)
    rev_chk_added = {**rev_no_chk_ok, "checker": make_checker(), "has_checker": True}

    arch_no_code, man_no_code, cont_no_code = make_bundle([("M.lean", b"x")], full=True, mutate_manifest=drop_code)
    rev_no_code_ok = make_entry_revision(arch_no_code, man_no_code, cont_no_code)
    rev_code_added = {**rev_no_code_ok, "code": make_code()}

    with env.open_probe() as p:
        same(p.entry(arch_full, ref.canonical_json(rev_full)), True, "entry full baseline")
        for label, obj in twelve:
            raw = ref.canonical_json(obj)
            same(ref.check_entry(arch_full, raw), False, f"ref twelve {label}")
            same(p.entry(arch_full, raw), False, f"twelve {label}")
        same(p.entry(arch_no_chk, ref.canonical_json(rev_no_chk_ok)), True, "no-checker baseline")
        same(ref.check_entry(arch_no_chk, ref.canonical_json(rev_chk_added)), False, "ref checker-absent-in-manifest")
        same(p.entry(arch_no_chk, ref.canonical_json(rev_chk_added)), False, "checker-absent-in-manifest")
        same(p.entry(arch_no_code, ref.canonical_json(rev_no_code_ok)), True, "no-code baseline")
        same(ref.check_entry(arch_no_code, ref.canonical_json(rev_code_added)), False, "ref code-absent-in-manifest")
        same(p.entry(arch_no_code, ref.canonical_json(rev_code_added)), False, "code-absent-in-manifest")


def d3_wire_invalid(env: Env) -> None:
    """D3: non-JSON or W-rejected answers return false for hit and entry."""
    arch, man, cont = make_bundle([("M.lean", b"x")], full=True)
    hit = make_hit_answer(arch, man, cont)
    rev = make_entry_revision(arch, man, cont)

    bad_hits: list[tuple[str, bytes]] = [
        ("not-json", b"{bad"),
        ("empty", b""),
        ("array-root", b"[]"),
        ("outcome-miss", ref.canonical_json({**hit, "outcome": "miss"})),
        ("bundle-path-mismatch", ref.canonical_json({**hit, "bundle": {**hit["bundle"], "path": "/v1/bundles/" + "0" * 64}})),
        ("unknown-feature", ref.canonical_json({**hit, "required_features": ["future"]})),
        ("bad-feature-type", ref.canonical_json({**hit, "required_features": [1]})),
        ("bad-other-matches", ref.canonical_json({**hit, "other_matches": {"count": 1, "items": []}})),
        ("dup-key", b'{"entry":"demo.entry",' + ref.canonical_json(hit)[1:]),
    ]
    bad_revs: list[tuple[str, bytes]] = [
        ("not-json", b"{bad"),
        ("empty", b""),
        ("array-root", b"[]"),
        ("has_checker-false-with-checker", ref.canonical_json({**rev, "has_checker": False})),
        ("has_checker-true-no-checker", ref.canonical_json({k: v for k, v in rev.items() if k != "checker"})),
        ("bundle-path-mismatch", ref.canonical_json({**rev, "bundle": {**rev["bundle"], "path": "/v1/bundles/" + "0" * 64}})),
        ("unknown-feature", ref.canonical_json({**rev, "required_features": ["future"]})),
        ("bad-admitted_ms", ref.canonical_json({**rev, "admitted_ms": -1})),
        ("dup-key", b'{"id":"demo.entry",' + ref.canonical_json(rev)[1:]),
    ]
    with env.open_probe() as p:
        for label, raw in bad_hits:
            same(ref.check_hit(arch, raw), False, f"ref wire-invalid hit {label}")
            same(p.hit(arch, raw), False, f"wire-invalid hit {label}")
        for label, raw in bad_revs:
            same(ref.check_entry(arch, raw), False, f"ref wire-invalid entry {label}")
            same(p.entry(arch, raw), False, f"wire-invalid entry {label}")


def cases() -> Iterator[Case]:
    yield Case("d1.object-bounds", "D1", "archive 1..16MiB and piece 1..4MiB size, hash and case bounds", d1_object_bounds)
    yield Case("d1.export", "D1", "1/2/3-piece export assembly, order, whole-hash and place checks", d1_export_checks)
    yield Case("d1.export-pieces-strict", "D1", "right bytes cut elsewhere, equal-size pieces swapped, piece given twice", d1_export_pieces_strict)
    yield Case("d2.unpack-clean", "D2", "nested, empty, binary, 100B paths, modes 0600/0700, tar -xf match", d2_unpack_clean)
    yield Case("d2.unpack-refusals", "D2", "existing file/dir/links, missing/ro parent, bad archive, clean parent", d2_unpack_refusals)
    yield Case("d2.unpack-over-a1-bounds", "A1/D2", "unpack over A1 bounds (4097 files, >16MiB, device, case) makes nothing", d2_unpack_over_a1_bounds)
    yield Case("d3.hit", "D3", "lookup hit agreement, additive tolerance and every nearest neighbour", d3_hit_checks)
    yield Case("d3.entry", "D3", "entry revision agreement on all 12 E members + sizes + optionals", d3_entry_checks)
    yield Case("d3.entry-nested-additive", "D3/api", "response ignores unknown additive members inside subject/target/checker/code", d3_entry_nested_additive)
    yield Case("d3.bundle-other-archive", "D3", "well-formed bundle of another archive with equal sizes fails hit and entry", d3_bundle_other_archive)
    yield Case("d3.entry-twelve-members", "D3", "each of E's 12 members varied alone to another valid value; checker/code absent on one side", d3_entry_twelve_members)
    yield Case("d3.wire-invalid", "D3", "non-JSON and W-refused answers return false for hit and entry", d3_wire_invalid)
