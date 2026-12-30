"""Named test cases for U8 sections A1, A2, and A3."""
from __future__ import annotations

import shutil
import subprocess
from collections.abc import Iterator

from TestsU8 import reference as ref
from TestsU8.probe import (
    Case,
    Env,
    Probe,
    assert_archive_ok,
    assert_refused,
    check,
    recompute_checksum,
    same,
    signed_checksum,
)


def _both(p: Probe, content: list[tuple[str, bytes]], expect_ok: bool, label: str) -> None:
    """Test both pack and archive (when raw ustar representable) against expect_ok."""
    same(ref.proper_content(content), expect_ok, f"reference mismatch on {label}")
    res_pack, packed = p.pack(content)
    if expect_ok:
        want_bytes = ref.write_archive(content)
        same(res_pack, {"bytes": len(want_bytes)}, f"{label} pack")
        same(packed, want_bytes, f"{label} pack bytes")
        assert_archive_ok(p.archive(want_bytes), content, f"{label} archive")
    else:
        assert_refused(res_pack, f"{label} pack")
        if all(len(name.encode("utf-8")) <= 100 for name, _ in content):
            raw = ref.pack_raw(content)
            assert_refused(p.archive(raw), f"{label} archive")


def a1_count_zero(env: Env) -> None:
    with env.open_probe() as p:
        res_pack, _ = p.pack([])
        assert_refused(res_pack, "pack 0 files")
        assert_refused(p.archive(b"\x00" * 1024), "archive 0 files (1024 zeros)")


def a1_count_one(env: Env) -> None:
    with env.open_probe() as p:
        _both(p, [("manifest.json", b"{}")], True, "1 file manifest-only")


def a1_count_4096_4097_archive(env: Env) -> None:
    others = [f"f{i:04d}" for i in range(4096)]
    c_ok = [("manifest.json", b"{}"), *[(n, b"") for n in others[:4095]]]
    c_bad = [("manifest.json", b"{}"), *[(n, b"") for n in others]]
    with env.open_probe() as p:
        want = ref.write_archive(c_ok)
        same(len(want), 4097 * 512 + 1024, "4096 files + 1 data block archive size")
        assert_archive_ok(p.archive(want), c_ok, "archive 4096 files")
        assert_refused(p.archive(ref.pack_raw(c_bad)), "archive 4097 files")


def a1_count_4096_4097_pack(env: Env) -> None:
    others = [f"f{i:04d}" for i in range(4096)]
    c_ok = [("manifest.json", b"{}"), *[(n, b"") for n in others[:4095]]]
    c_bad = [("manifest.json", b"{}"), *[(n, b"") for n in others]]
    with env.open_probe() as p:
        want = ref.write_archive(c_ok)
        res_pack, packed = p.pack(c_ok)
        same(res_pack, {"bytes": len(want)}, "pack 4096 files")
        same(packed, want, "pack 4096 bytes")
        res_bad, _ = p.pack(c_bad)
        assert_refused(res_bad, "pack 4097 files")


def a1_manifest_position(env: Env) -> None:
    cases = [
        ("missing", [("a.txt", b"1")]),
        ("second", [("a.txt", b"1"), ("manifest.json", b"{}")]),
        ("wrong-case", [("Manifest.json", b"{}")]),
        ("subdir", [("sub/manifest.json", b"{}")]),
        ("twice", [("manifest.json", b"{}"), ("manifest.json", b"{}")]),
        ("case-dup", [("manifest.json", b"{}"), ("MANIFEST.JSON", b"{}")]),
        ("as-dir", [("manifest.json", b"{}"), ("manifest.json/a", b"1")]),
        ("case-as-dir", [("manifest.json", b"{}"), ("Manifest.Json/a", b"1")]),
    ]
    with env.open_probe() as p:
        for label, content in cases:
            _both(p, content, False, f"manifest {label}")


def a1_path_lengths(env: Env) -> None:
    p100_flat = "a" * 100
    p101_flat = "a" * 101
    p100_nested = "a/" * 49 + "ab"
    p101_nested = "a/" * 49 + "abc"
    same(len(p100_nested), 100, "nested 100")
    same(len(p101_nested), 101, "nested 101")
    with env.open_probe() as p:
        _both(p, [("manifest.json", b"{}"), ("a", b"1")], True, "len 1")
        _both(p, [("manifest.json", b"{}"), (p100_flat, b"1")], True, "len 100 flat")
        _both(p, [("manifest.json", b"{}"), (p100_nested, b"1")], True, "len 100 nested")
        _both(p, [("manifest.json", b"{}"), ("", b"1")], False, "len 0")
        _both(p, [("manifest.json", b"{}"), (p101_flat, b"1")], False, "len 101 flat")
        _both(p, [("manifest.json", b"{}"), (p101_nested, b"1")], False, "len 101 nested")


def a1_size_bounds_archive(env: Env) -> None:
    max_single = ref.MAX_ARCHIVE - 1536  # 16,775,680
    max_second = ref.MAX_ARCHIVE - 2048  # 16,775,168 (manifest.json is 0 bytes -> 512 header)
    with env.open_probe() as p:
        c_max2 = [("manifest.json", b""), ("a", b"\x42" * max_second)]
        want2 = ref.write_archive(c_max2)
        same(len(want2), ref.MAX_ARCHIVE, "max 2-file size")
        assert_archive_ok(p.archive(want2), c_max2, "archive max 2-file")

        c_over2 = [("manifest.json", b""), ("a", b"\x42" * (max_second + 1))]
        assert_refused(p.archive(ref.pack_raw(c_over2)), "archive 1B over max 2-file")

        c_max1 = [("manifest.json", b"x" * max_single)]
        want1 = ref.write_archive(c_max1)
        same(len(want1), ref.MAX_ARCHIVE, "max 1-file size")
        assert_archive_ok(p.archive(want1), c_max1, "archive max 1-file")

        c_over1 = [("manifest.json", b"x" * (max_single + 1))]
        assert_refused(p.archive(ref.pack_raw(c_over1)), "archive 1B over max 1-file")


def a1_size_bounds_pack(env: Env) -> None:
    max_second = ref.MAX_ARCHIVE - 2048  # 16,775,168
    with env.open_probe() as p:
        c_max2 = [("manifest.json", b""), ("a", b"\x42" * max_second)]
        want2 = ref.write_archive(c_max2)
        res_pack, packed = p.pack(c_max2)
        same(res_pack, {"bytes": ref.MAX_ARCHIVE}, "pack max 2-file")
        same(packed, want2, "pack max 2-file bytes")

        c_over2 = [("manifest.json", b""), ("a", b"\x42" * (max_second + 1))]
        res_bad, _ = p.pack(c_over2)
        assert_refused(res_bad, "pack 1B over max 2-file")


def a1_block_edges(env: Env) -> None:
    sizes = [0, 1, 511, 512, 513, 1023, 1024, 1025]
    content = [("manifest.json", b"{}"), *[(f"s{n:04d}", bytes((i + n) & 0xFF for i in range(n))) for n in sizes]]
    with env.open_probe() as p:
        _both(p, content, True, "block-edge sizes")


def a1_slashes_segments(env: Env) -> None:
    bad_paths = [
        "/", "/a", "a/", "a//b", "a/b/", "/a/b",
        ".", "..", ".a", "a/.b", "a/..", "a/.",
        "-", "-a", "a/-b", "-a/b",
        "a.", "a..", "a./b", "a/b.", "foo.bar.",
    ]
    good_paths = [
        "0", "9", "A", "Z", "a", "z", "_", "_a", "a_", "a-", "0-._-9",
        "a.b", "a..b", "a--b", "a__b", "d1/d2/d3/f.lean", "a_b/c-d/e.f",
    ]
    with env.open_probe() as p:
        for bp in bad_paths:
            _both(p, [("manifest.json", b"{}"), (bp, b"x")], False, f"bad path {bp!r}")
        for gp in good_paths:
            _both(p, [("manifest.json", b"{}"), (gp, b"x")], True, f"good path {gp!r}")


def a1_char_ranges(env: Env) -> None:
    # Both ends of every allowed range: '-', '.', '0'-'9', 'A'-'Z', '_', 'a'-'z'
    good_chars = ["-", ".", "0", "9", "A", "Z", "_", "a", "z"]
    # Immediate neighbours outside every allowed range + specials + non-ASCII
    bad_bytes = [
        0x01, 0x09, 0x0A, 0x0D, 0x1F, 0x20, 0x21, 0x2A, 0x2B, 0x2C,
        0x3A, 0x3F, 0x40, 0x5B, 0x5C, 0x5D, 0x5E, 0x60, 0x7B, 0x7E, 0x7F,
    ]
    with env.open_probe() as p:
        for ch in good_chars:
            _both(p, [("manifest.json", b"{}"), (f"a{ch}b", b"1")], True, f"good char {ch!r}")
        for b in bad_bytes:
            ch = chr(b)
            _both(p, [("manifest.json", b"{}"), (f"a{ch}b", b"1")], False, f"bad char 0x{b:02x}")
        # UTF-8 multibyte character (é) + raw 0x80 in archive header
        _both(p, [("manifest.json", b"{}"), ("a\u00e9b", b"1")], False, "bad utf8 é")
        hdr = bytearray(ref.header_bytes(b"a\x80b", 1))
        recompute_checksum(hdr)
        raw = ref.header_bytes(b"manifest.json", 0) + bytes(hdr) + b"x" + b"\x00" * 511 + b"\x00" * 1024
        assert_refused(p.archive(raw), "raw 0x80 in path")


def a1_windows_devices(env: Env) -> None:
    stems = sorted(ref.DEVICES)
    same(len(stems), 24, "24 windows devices")
    neighbours = [
        "com", "lpt", "com10", "lpt10", "con0", "cona", "null",
        "prn1", "aux_", "con-1", "a.con", "a.com0", "xcon", "xlpt9",
    ]
    with env.open_probe() as p:
        for s in stems:
            for variant in (s, s + ".txt", s.upper(), s.capitalize() + ".a.b", f"d/{s}/f", f"d/{s.upper()}.x/f"):
                _both(p, [("manifest.json", b"{}"), (variant, b"1")], False, f"device {variant!r}")
        for nb in neighbours:
            _both(p, [("manifest.json", b"{}"), (nb, b"1")], True, f"device neighbour {nb!r}")


def a1_case_and_prefix(env: Env) -> None:
    bad_sets = [
        ("file-case", [("manifest.json", b"{}"), ("A", b"1"), ("a", b"2")]),
        ("nested-file-case", [("manifest.json", b"{}"), ("d/Foo", b"1"), ("d/foo", b"2")]),
        ("dir-case", [("manifest.json", b"{}"), ("Dir/a", b"1"), ("dir/b", b"2")]),
        ("deep-dir-case", [("manifest.json", b"{}"), ("x/Dir/a", b"1"), ("x/dir/b", b"2")]),
        ("file-vs-dir-same", [("manifest.json", b"{}"), ("a", b"1"), ("a/b", b"2")]),
        ("nested-file-vs-dir", [("manifest.json", b"{}"), ("d/a", b"1"), ("d/a/b", b"2")]),
        ("file-vs-dir-case1", [("manifest.json", b"{}"), ("Foo", b"1"), ("foo/bar", b"2")]),
        ("file-vs-dir-case2", [("manifest.json", b"{}"), ("Foo/bar", b"1"), ("foo", b"2")]),
        ("duplicate", [("manifest.json", b"{}"), ("a", b"1"), ("a", b"1")]),
        ("nested-dup", [("manifest.json", b"{}"), ("d/a", b"1"), ("d/a", b"2")]),
    ]
    good_sets = [
        ("same-dir-case", [("manifest.json", b"{}"), ("Dir/a", b"1"), ("Dir/b", b"2"), ("dir2/a", b"3")]),
        ("prefix-not-dir", [("manifest.json", b"{}"), ("a", b"1"), ("a_b", b"2"), ("ab", b"3")]),
    ]
    with env.open_probe() as p:
        for label, content in bad_sets:
            _both(p, content, False, f"collision {label}")
        for label, content in good_sets:
            _both(p, content, True, f"valid {label}")


def a1_order_byte_vs_locale(env: Env) -> None:
    # Strict ASCII byte order: '-' (45) < '.' (46) < '/' (47) < '0' (48) < 'A' (65) < 'Z' (90) < '_' (95) < 'a' (97)
    ordered = [
        "A1", "B1", "Z1", "_", "a-b", "a.b", "a/x", "a0", "aB", "a_", "ac", "b2", "z2",
    ]
    good = [("manifest.json", b"{}"), *[(x, b"1") for x in ordered]]
    bad_pairs = [
        ("a-before-B", ["a", "B"]),
        ("a-before-underscore", ["a", "_"]),
        ("slash-before-dot", ["a/x", "a.b"]),
        ("dot-before-dash", ["a.b", "a-b"]),
        ("zero-before-slash", ["a0", "a/x"]),
        ("underscore-before-slash", ["a_b", "a/x"]),
        ("reverse", ["b", "a"]),
    ]
    with env.open_probe() as p:
        _both(p, good, True, "strict byte order")
        for label, pair in bad_pairs:
            _both(p, [("manifest.json", b"{}"), *[(x, b"1") for x in pair]], False, f"order {label}")


def a2_gnu_tar_match(env: Env) -> None:
    tar_exe = shutil.which("tar")
    check(tar_exe is not None, "GNU tar must be installed on vflab")
    assert tar_exe is not None
    src = env.home / "tar-src"
    src.mkdir()
    p100 = "d/" + "x" * 98
    content = [
        ("manifest.json", b'{"demo":true}'),
        ("A.lean", b""),
        (p100, b"\x00\xff" * 256),  # 512 bytes exact
        ("sub/b.txt", b"hello\n" * 86),  # 516 bytes -> padded
        ("z.bin", bytes(range(256)) + b"!" * 255),  # 511 bytes
    ]
    for path, data in content:
        fp = src / path
        fp.parent.mkdir(parents=True, exist_ok=True)
        fp.write_bytes(data)
    tar_out = env.home / "gnu.tar"
    cmd = [
        tar_exe, "--format=ustar", "-b1", "--mtime=@0", "--owner=0", "--group=0",
        "--numeric-owner", "--mode=u=rw,go=r", "--no-recursion", "--hard-dereference",
        "-cf", str(tar_out), *[p for p, _ in content],
    ]
    res = subprocess.run(cmd, cwd=src, capture_output=True, timeout=15)
    same(res.returncode, 0, f"gnu tar failed: {res.stderr.decode('utf-8', 'replace')}")
    gnu_bytes = tar_out.read_bytes()
    ref_bytes = ref.write_archive(content)
    same(gnu_bytes, ref_bytes, "A2 GNU tar bytes vs reference")
    with env.open_probe() as p:
        res_pack, packed = p.pack(content)
        same(res_pack, {"bytes": len(gnu_bytes)}, "A2 pack size vs GNU tar")
        same(packed, gnu_bytes, "A2 pack bytes vs GNU tar")
        assert_archive_ok(p.archive(gnu_bytes), content, "A3 read GNU tar")


def a2_every_header_byte(env: Env) -> None:
    """Spoil every single byte 0..511 of a file header (with checksum recomputed outside 148..155)."""
    base_content = [("manifest.json", b"{}"), ("a", b"Z")]
    base = ref.write_archive(base_content)
    # File 1 starts at offset 512 + 512 = 1024
    off = 1024
    with env.open_probe() as p:
        assert_archive_ok(p.archive(base), base_content, "baseline")
        for i in range(512):
            hdr = bytearray(base[off:off + 512])
            if i == 0:
                # Changing 'a' to '.' makes invalid path
                hdr[0] = ord(".")
            elif i == 1:
                # Changing first NUL after 'a' to space makes invalid path
                hdr[1] = ord(" ")
            elif 2 <= i < 100:
                # Nonzero byte behind name's NUL
                hdr[i] = ord("x")
            elif 124 <= i < 135:
                # Any octal size digit spoiled to non-octal '8'
                hdr[i] = ord("8")
            elif 148 <= i < 156:
                # Checksum field itself (do NOT recompute)
                hdr[i] = (hdr[i] ^ 0x01) if hdr[i] != 0 else ord("0")
            else:
                # Any other header byte: flip to another ASCII byte (or 0x01 if 0)
                hdr[i] = ord("1") if hdr[i] in (0, ord("0")) else ord("0")
            mut_hdr = bytes(hdr) if (148 <= i < 156) else recompute_checksum(hdr)
            mut_arch = base[:off] + mut_hdr + base[off + 512:]
            same(ref.read_archive(mut_arch), None, f"ref must reject header byte {i}")
            assert_refused(p.archive(mut_arch), f"header byte {i} spoiled")


def a2_octal_forgiven(env: Env) -> None:
    """Space-padded, missing-NUL, non-octal, base-256 and negative numeric fields."""
    base = ref.write_archive([("manifest.json", b"{}"), ("a", b"Z")])
    off = 1024
    mutations: list[tuple[str, int, bytes, bool]] = [
        ("mode-spaces", 100, b"    644\x00", True),
        ("mode-trail-space", 100, b"0000644 ", True),
        ("mode-no-nul", 100, b"00000644", True),
        ("uid-spaces", 108, b"      0\x00", True),
        ("uid-no-nul", 108, b"00000000", True),
        ("gid-spaces", 116, b"      0\x00", True),
        ("gid-no-nul", 116, b"00000000", True),
        ("size-spaces", 124, b"          1\x00", True),
        ("size-trail-space", 124, b"00000000001 ", True),
        ("size-no-nul", 124, b"000000000001", True),
        ("size-non-octal", 124, b"00000000008\x00", True),
        ("size-base256-pos", 124, b"\x80" + b"\x00" * 10 + b"\x01", True),
        ("size-base256-neg", 124, b"\xff" * 12, True),
        ("size-ascii-neg", 124, b"-0000000001\x00", True),
        ("mtime-spaces", 136, b"          0\x00", True),
        ("mtime-trail-space", 136, b"00000000000 ", True),
        ("mtime-no-nul", 136, b"000000000000", True),
    ]
    # Checksum format variants (preserve numeric checksum value, alter formatting)
    hdr0 = bytearray(base[off:off + 512])
    hdr0[148:156] = b"        "
    chk_val = sum(hdr0)
    chk_variants: list[tuple[str, bytes]] = [
        ("chk-plus1", f"{chk_val + 1:06o}".encode() + b"\x00 "),
        ("chk-minus1", f"{chk_val - 1:06o}".encode() + b"\x00 "),
        ("chk-space-nul", f"{chk_val:06o}".encode() + b" \x00"),
        ("chk-nul-nul", f"{chk_val:06o}".encode() + b"\x00\x00"),
        ("chk-lead-space", f"{chk_val:6o}".encode() + b"\x00 "),
        ("chk-7-digits", f"{chk_val:07o}".encode() + b"\x00"),
    ]
    with env.open_probe() as p:
        for label, pos, patch, recomp in mutations:
            hdr = bytearray(base[off:off + 512])
            hdr[pos:pos + len(patch)] = patch
            mut_hdr = recompute_checksum(hdr) if recomp else bytes(hdr)
            mut = base[:off] + mut_hdr + base[off + 512:]
            same(ref.read_archive(mut), None, f"ref {label}")
            assert_refused(p.archive(mut), label)
        for label, patch in chk_variants:
            hdr = bytearray(base[off:off + 512])
            hdr[148:156] = patch
            mut = base[:off] + bytes(hdr) + base[off + 512:]
            same(ref.read_archive(mut), None, f"ref {label}")
            assert_refused(p.archive(mut), label)
        # Signed checksum (non-ASCII 0x80 byte in name-after-NUL and in pad, checksum = signed sum)
        for label, pos in (("signed-chk-name", 5), ("signed-chk-pad", 500)):
            hdr = bytearray(base[off:off + 512])
            hdr[pos] = 0x80
            mut = base[:off] + signed_checksum(hdr) + base[off + 512:]
            same(ref.read_archive(mut), None, f"ref {label}")
            assert_refused(p.archive(mut), label)


def a2_types_and_fields(env: Env) -> None:
    """Tar member types, extensions, permissions, owner, mtime, devices, prefix."""
    m_part = ref.header_bytes(b"manifest.json", 2) + b"{}" + b"\x00" * 510
    end = b"\x00" * 1024

    def one(hdr_mut: bytearray, data: bytes = b"") -> bytes:
        h = recompute_checksum(hdr_mut)
        pad = b"\x00" * ((512 - len(data) % 512) % 512)
        return m_part + h + data + pad + end

    cases: list[tuple[str, bytes]] = []
    # Member types
    for label, tf, link, data in [
        ("type-nul", b"\x00", b"", b"x"),
        ("type-hardlink", b"1", b"manifest.json", b""),
        ("type-symlink", b"2", b"manifest.json", b""),
        ("type-chardev", b"3", b"", b""),
        ("type-blockdev", b"4", b"", b""),
        ("type-dir", b"5", b"", b""),
        ("type-fifo", b"6", b"", b""),
        ("type-contig", b"7", b"", b"x"),
        ("type-gnu-longname", b"L", b"", b"longname.txt\x00"),
        ("type-gnu-longlink", b"K", b"", b"target\x00"),
        ("type-gnu-sparse", b"S", b"", b""),
        ("type-pax-ext", b"x", b"", b"15 path=a.txt\n"),
        ("type-pax-global", b"g", b"", b"15 comment=hi\n"),
    ]:
        hdr = bytearray(ref.header_bytes(b"a", len(data)))
        hdr[156:157] = tf
        if link:
            hdr[157:157 + len(link)] = link
        raw = one(hdr, data)
        if tf in (b"L", b"x"):
            # Realistic GNU longname / pax header followed by a regular file
            raw = raw[:-1024] + ref.header_bytes(b"a", 1) + b"x" + b"\x00" * 511 + end
        cases.append((label, raw))

    # Directory with trailing slash
    hdr_d = bytearray(ref.header_bytes(b"dir/", 0))
    hdr_d[156:157] = b"5"
    cases.append(("type-dir-slash", one(hdr_d)))

    # Field variations
    field_patches: list[tuple[str, int, bytes]] = [
        ("mode-0755", 100, b"0000755\x00"),
        ("mode-0600", 100, b"0000600\x00"),
        ("mode-0444", 100, b"0000444\x00"),
        ("mode-setuid", 100, b"0004644\x00"),
        ("uid-1000", 108, b"0001750\x00"),
        ("gid-1000", 116, b"0001750\x00"),
        ("mtime-1", 136, b"00000000001\x00"),
        ("linkname-on-reg", 157, b"manifest.json"),
        ("gnu-magic", 257, b"ustar  \x00"),
        ("ustar-ver-00-nul", 257, b"ustar\x00\x00\x00"),
        ("ustar-ver-space", 257, b"ustar\x000 "),
        ("uname-root", 265, b"root"),
        ("gname-root", 297, b"root"),
        ("devmajor-zeros-ascii", 329, b"0000000\x00"),
        ("devminor-zeros-ascii", 337, b"0000000\x00"),
        ("devmajor-1", 329, b"0000001\x00"),
        ("prefix-dir", 345, b"dir"),
        ("name-bytes-after-nul", 3, b"hidden"),
    ]
    for label, pos, patch in field_patches:
        hdr = bytearray(ref.header_bytes(b"a", 1))
        hdr[pos:pos + len(patch)] = patch
        cases.append((label, one(hdr, b"x")))

    with env.open_probe() as p:
        for label, raw in cases:
            same(ref.read_archive(raw), None, f"ref {label}")
            assert_refused(p.archive(raw), label)


def a2_framing_padding_ends(env: Env) -> None:
    """End-of-archive blocks, 10,240 padding, trailing bytes, nonzero fill, size past EOF."""
    base = ref.write_archive([("manifest.json", b"{}"), ("a", b"Z")])
    no_end = base[:-1024]
    extra_member = ref.header_bytes(b"b", 1) + b"Y" + b"\x00" * 511
    pad_10240 = base + b"\x00" * (10240 - len(base))

    # Nonzero data padding (first pad byte, middle pad byte, last pad byte)
    nz_first = bytearray(base)
    nz_first[1024 + 512 + 1] = 0x01
    nz_mid = bytearray(base)
    nz_mid[1024 + 512 + 256] = 0x20
    nz_last = bytearray(base)
    nz_last[1024 + 512 + 511] = 0xFF

    # Size past end
    hdr_past = bytearray(ref.header_bytes(b"a", 2048))
    past_end = base[:1024] + bytes(hdr_past) + b"Z" + b"\x00" * 511 + b"\x00" * 1024
    hdr_huge = bytearray(ref.header_bytes(b"a", 16_777_216))
    huge_past = base[:1024] + bytes(hdr_huge) + b"\x00" * 1024

    cases: list[tuple[str, bytes]] = [
        ("empty-bytes", b""),
        ("only-512-zeros", b"\x00" * 512),
        ("only-1024-zeros", b"\x00" * 1024),
        ("no-zero-block", no_end),
        ("one-zero-block", no_end + b"\x00" * 512),
        ("three-zero-blocks", no_end + b"\x00" * 1536),
        ("second-end", base + b"\x00" * 1024),
        ("pad-10240", pad_10240),
        ("one-byte-after-end", base + b"\x00"),
        ("one-nonzero-after-end", base + b"X"),
        ("block-after-end", base + b"X" * 512),
        ("member-behind-end", base + extra_member + b"\x00" * 1024),
        ("truncated-by-1", base[:-1]),
        ("nonzero-pad-first", bytes(nz_first)),
        ("nonzero-pad-mid", bytes(nz_mid)),
        ("nonzero-pad-last", bytes(nz_last)),
        ("size-past-end", past_end),
        ("size-16m-past-end", huge_past),
    ]
    with env.open_probe() as p:
        for label, raw in cases:
            same(ref.read_archive(raw), None, f"ref {label}")
            assert_refused(p.archive(raw), label)


def cases() -> Iterator[Case]:
    yield Case("a1.files-0", "A1", "0-file archive accepted", a1_count_zero)
    yield Case("a1.files-1", "A1", "manifest-only 1-file archive refused", a1_count_one)
    yield Case("a1.files-4096-4097-archive", "A1", "archive file count boundary 4096 vs 4097", a1_count_4096_4097_archive)
    yield Case("a1.files-4096-4097-pack", "A1", "pack file count boundary 4096 vs 4097", a1_count_4096_4097_pack)
    yield Case("a1.manifest-position", "A1", "manifest.json missing, moved, cased, or duplicated", a1_manifest_position)
    yield Case("a1.path-lengths", "A1", "path length bounds 0, 1, 100, 101 flat and nested", a1_path_lengths)
    yield Case("a1.size-bounds-archive", "A1", "archive 16 MiB cap to the exact byte", a1_size_bounds_archive)
    yield Case("a1.size-bounds-pack", "A1", "pack 16 MiB cap to the exact byte", a1_size_bounds_pack)
    yield Case("a1.block-edges", "A1/A2", "file sizes 0, 1, 511, 512, 513, 1023, 1024, 1025", a1_block_edges)
    yield Case("a1.slashes-segments", "A1", "slashes and segment start/end rules", a1_slashes_segments)
    yield Case("a1.char-ranges", "A1", "every allowed character class at both ends and neighbours", a1_char_ranges)
    yield Case("a1.windows-devices", "A1", "all 24 Windows device names bare, ext, caps, dir + neighbours", a1_windows_devices)
    yield Case("a1.case-and-prefix", "A1", "case collisions (file, dir, file-vs-dir), prefix, duplicate", a1_case_and_prefix)
    yield Case("a1.order-byte-vs-locale", "A1", "strict byte order vs locale/case order", a1_order_byte_vs_locale)
    yield Case("a2.gnu-tar", "A2/A3", "exact byte equality with GNU tar A2 options", a2_gnu_tar_match)
    yield Case("a2.every-header-byte", "A2/A3", "every header offset 0..511 spoiled one byte at a time", a2_every_header_byte)
    yield Case("a2.octal-forgiven", "A2/A3", "spaces, missing NUL, base-256, negative, wrong/signed checksum", a2_octal_forgiven)
    yield Case("a2.types-and-fields", "A2/A3", "type NUL, links, dirs, GNU/pax/sparse, uid/gid/mtime/mode/dev/prefix", a2_types_and_fields)
    yield Case("a2.framing-padding-ends", "A2/A3", "empty, 0/1/3/4 zero blocks, 10240 pad, trailing, nonzero fill, EOF", a2_framing_padding_ends)
