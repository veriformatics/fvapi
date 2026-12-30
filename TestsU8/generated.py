"""Generated differential runs for U8: pack, archive/bundle spoils, and unpack."""
from __future__ import annotations

import os
import random
import shutil
import subprocess
from collections.abc import Iterator

from TestsU8 import reference as ref
from TestsU8.cases_d import verify_unpacked
from TestsU8.probe import (
    Case,
    Env,
    J,
    assert_archive_ok,
    assert_refused,
    make_entry_revision,
    make_hit_answer,
    recompute_checksum,
    same,
)

_FIRST_CHARS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789_"
_MID_CHARS = _FIRST_CHARS + ".-"
_LAST_CHARS = _FIRST_CHARS + "-"


def _rand_seg(rng: random.Random, max_len: int = 10) -> str:
    for _ in range(100):
        n = rng.randint(1, max(1, max_len))
        if n == 1:
            seg = rng.choice(_FIRST_CHARS)
        else:
            seg = (
                rng.choice(_FIRST_CHARS)
                + "".join(rng.choice(_MID_CHARS) for _ in range(n - 2))
                + rng.choice(_LAST_CHARS)
            )
        if ref.valid_segment(seg):
            return seg
    return "f0"


def _rand_ident(rng: random.Random) -> str:
    alpha = "abcdefghijklmnopqrstuvwxyz0123456789"
    mid = alpha + "._-"
    n = rng.randint(1, 14)
    if n == 1:
        return rng.choice(alpha)
    return rng.choice(alpha) + "".join(rng.choice(mid) for _ in range(n - 2)) + rng.choice(alpha)


def _rand_text(rng: random.Random, lo: int = 1, hi: int = 32) -> str:
    pool = list('abcXYZ019 /-_."\\\n\t\x00\x7f\u00e9\U0001f600')
    while True:
        s = "".join(rng.choice(pool) for _ in range(rng.randint(lo, min(hi, 18))))
        if lo <= len(s.encode("utf-8")) <= hi:
            return s


def _rand_extra_files(rng: random.Random, max_files: int = 12) -> list[tuple[str, bytes]]:
    count = rng.choice([0, 1, 2, rng.randint(3, max_files)])
    # Reuse a small pool of directory prefixes to exercise shared parent dirs and case consistency
    dir_pool: list[list[str]] = [[]]
    for _ in range(rng.randint(1, 4)):
        base = rng.choice(dir_pool)
        if len(base) < 4:
            cand = [*base, _rand_seg(rng, 7)]
            if len("/".join(cand)) < 60:
                dir_pool.append(cand)

    chosen: list[str] = ["manifest.json"]
    extra: list[tuple[str, bytes]] = []
    for _ in range(count * 8):
        if len(extra) >= count:
            break
        prefix = rng.choice(dir_pool)
        seg = _rand_seg(rng, 10)
        path = "/".join([*prefix, seg])
        if not ref.valid_path(path):
            continue
        if not ref.paths_compatible([*chosen, path]):
            continue
        size = rng.choice([0, 1, 2, 17, 511, 512, 513, rng.randint(3, 1200)])
        data = rng.randbytes(size)
        chosen.append(path)
        extra.append((path, data))
    extra.sort(key=lambda kv: kv[0].encode("ascii"))
    return extra


def _rand_manifest(rng: random.Random, extra: list[tuple[str, bytes]]) -> J:
    n_targets = rng.randint(1, 4)
    targets: list[J] = []
    seen_t: set[tuple[bytes, bytes, bytes, bytes]] = set()
    while len(targets) < n_targets:
        t = {
            "declaration": f"M.{_rand_seg(rng, 6)}",
            "module": f"Mod.{_rand_seg(rng, 6)}",
            "spec_id": _rand_ident(rng),
            "statement_digest": f"sd1:{rng.randbytes(32).hex()}",
        }
        tup = (t["spec_id"].encode(), t["statement_digest"].encode(), t["module"].encode(), t["declaration"].encode())
        if tup not in seen_t:
            seen_t.add(tup)
            targets.append(t)
    targets.sort(key=lambda t: (t["spec_id"].encode(), t["statement_digest"].encode(), t["module"].encode(), t["declaration"].encode()))

    # Assign exports in first-use order
    proof_exps: list[int] = []
    n_exp = 0
    for _ in range(n_targets):
        if n_exp == 0 or (n_exp < 3 and rng.random() < 0.6):
            proof_exps.append(n_exp)
            n_exp += 1
        else:
            proof_exps.append(rng.randrange(n_exp))

    def rand_axioms() -> list[str]:
        k = rng.randint(0, 4)
        pool = sorted({"propext", "Classical.choice", "Quot.sound", "A_ax", "b_ax", "\u00e9.ax"}, key=lambda s: s.encode())
        picked = rng.sample(pool, k)
        picked.sort(key=lambda s: s.encode("utf-8"))
        return picked

    exports: list[J] = []
    seen_exp_sha: set[str] = set()
    for _ in range(n_exp):
        n_pieces = rng.choice([1, 1, 2, 3])
        if n_pieces == 1:
            eb = rng.choice([1, 13, 512, ref.PIECE_SIZE])
        else:
            eb = (n_pieces - 1) * ref.PIECE_SIZE + rng.choice([1, 77, ref.PIECE_SIZE])
        esha = rng.randbytes(32).hex()
        while esha in seen_exp_sha:
            esha = rng.randbytes(32).hex()
        seen_exp_sha.add(esha)
        exports.append({
            "axioms": rand_axioms(),
            "bytes": eb,
            "pieces": [rng.randbytes(32).hex() for _ in range(n_pieces)],
            "sha256": esha,
        })

    entry: J = {
        "claim": _rand_text(rng, 1, 48),
        "id": _rand_ident(rng),
        "kind": rng.choice(["theorem", "checker", "refutation"]),
        "licence_spdx": rng.choice(["Apache-2.0", "MIT", "Apache-2.0 WITH LLVM-exception"]),
        "revision": rng.choice([1, 2, rng.randint(1, 10000), ref.MAX_INT]),
        "subject": {"name": _rand_text(rng, 1, 32)},
        "targets": targets,
        "terms": "provisional: internal evaluation only",
        "title": _rand_text(rng, 1, 32),
        "toolchain": "lean-4.35.0",
    }
    if rng.random() < 0.5:
        entry["subject"]["artifact_sha256"] = rng.randbytes(32).hex()
    if rng.random() < 0.5:
        entry["checker"] = {
            "coverage": rng.choice(["full", "partial"]),
            "declaration": "Check.run",
            "spec_id": targets[0]["spec_id"],
        }
    if rng.random() < 0.5:
        code: J = {
            "data_bytes": rng.randint(0, 10000),
            "functions": [
                {
                    "fingerprint": f"cf1:{rng.randbytes(32).hex()}",
                    "things": "f0 t0",
                    **({"name": f"fn_{j}"} if rng.random() < 0.6 else {}),
                }
                for j in range(rng.randint(1, 3))
            ],
            "imports": rng.randint(0, 10),
        }
        if rng.random() < 0.5:
            code["segments"] = "16 32"
        if rng.random() < 0.5:
            code["start"] = rng.randint(0, 5)
        entry["code"] = code

    m: J = {
        "entry": entry,
        "exports": exports,
        "files": [{"bytes": len(b), "path": p, "sha256": ref.sha256_hex(b)} for p, b in extra],
        "format": "fvapi.bundle.v1",
        "profile": f"sha256:{rng.randbytes(32).hex()}",
        "proofs": [{"axioms": rand_axioms(), "export": k} for k in proof_exps],
    }
    if extra and rng.random() < 0.5:
        chosen_idx = sorted(rng.sample(range(len(extra)), rng.randint(1, min(3, len(extra)))))
        m["third_party"] = [
            {"licence_spdx": "GPL-2.0-or-later", "path": extra[idx][0], "source": f"https://example.org/{idx}"}
            for idx in chosen_idx
        ]
    return m


def gen_bundle(rng: random.Random) -> tuple[bytes, J, list[tuple[str, bytes]]]:
    extra = _rand_extra_files(rng)
    m = _rand_manifest(rng, extra)
    m_bytes = ref.canonical_json(m)
    content = [("manifest.json", m_bytes), *extra]
    arch = ref.write_archive(content)
    return arch, m, content


def run_pack(seed: int, index: int, env: Env) -> None:
    rng = random.Random(f"pack-{seed}-{index}")
    arch, m, content = gen_bundle(rng)
    m_bytes = content[0][1]
    want_bun = ref.read_bundle(arch)
    assert want_bun is not None

    with env.open_probe() as p:
        res_pack, packed = p.pack(content)
        same(res_pack, {"bytes": len(arch)}, f"gen.pack-{index:03d} bytes")
        same(packed, arch, f"gen.pack-{index:03d} exact A2 bytes")
        assert_archive_ok(p.archive(packed), content, f"gen.pack-{index:03d} archive")
        same(p.manifest(m_bytes), {"pieces": want_bun.pieces}, f"gen.pack-{index:03d} manifest")
        same(
            p.bundle(packed),
            {"files": want_bun.files, "pieces": want_bun.pieces, "unpacked_bytes": want_bun.unpacked_bytes},
            f"gen.pack-{index:03d} bundle",
        )
        hit_raw = ref.canonical_json(make_hit_answer(arch, m, content))
        ent_raw = ref.canonical_json(make_entry_revision(arch, m, content))
        same(p.hit(arch, hit_raw), True, f"gen.pack-{index:03d} hit")
        same(p.entry(arch, ent_raw), True, f"gen.pack-{index:03d} entry")

    # Periodically cross-check against GNU tar
    if index % 8 == 0:
        tar_exe = shutil.which("tar")
        if tar_exe is not None:
            src = env.home / "tar-src"
            src.mkdir()
            for path, data in content:
                fp = src / path
                fp.parent.mkdir(parents=True, exist_ok=True)
                fp.write_bytes(data)
            out = env.home / "gnu.tar"
            r = subprocess.run(
                [
                    tar_exe, "--format=ustar", "-b1", "--mtime=@0", "--owner=0", "--group=0",
                    "--numeric-owner", "--mode=u=rw,go=r", "--no-recursion", "--hard-dereference",
                    "-cf", str(out), *[path for path, _ in content],
                ],
                cwd=src,
                capture_output=True,
                timeout=15,
            )
            same(r.returncode, 0, f"gen.pack-{index:03d} gnu tar rc")
            same(out.read_bytes(), arch, f"gen.pack-{index:03d} gnu tar bytes")


def _spoil_variants(rng: random.Random, a: bytes, b: bytes, cont_a: list[tuple[str, bytes]]) -> list[tuple[str, bytes]]:
    out: list[tuple[str, bytes]] = []
    # 1. Random bit flip
    ba = bytearray(a)
    pos = rng.randrange(len(ba))
    ba[pos] ^= 1 << rng.randrange(8)
    out.append(("bit", bytes(ba)))

    # 2. Random byte replace
    ba = bytearray(a)
    pos = rng.randrange(len(ba))
    ba[pos] = (ba[pos] + rng.randint(1, 255)) & 0xFF
    out.append(("byte", bytes(ba)))

    # 3. Header byte mutation WITH checksum recomputed (header of file 0 or another file)
    # Find valid header offsets
    offsets: list[int] = []
    cur = 0
    for _, data in cont_a:
        offsets.append(cur)
        cur += 512 + ref.padded_size(len(data))
    h_off = rng.choice(offsets)
    hdr = bytearray(a[h_off:h_off + 512])
    # Pick a non-checksum offset
    fpos = rng.choice([rng.randrange(0, 148), rng.randrange(156, 512)])
    hdr[fpos] = (hdr[fpos] + rng.randint(1, 255)) & 0xFF
    out.append(("header-recomp", a[:h_off] + recompute_checksum(hdr) + a[h_off + 512:]))

    # 4. Block duplicate / delete / swap (512-byte blocks)
    nblk = len(a) // 512
    i = rng.randrange(nblk)
    out.append(("block-dup", a[:(i + 1) * 512] + a[i * 512:]))
    out.append(("block-del", a[:i * 512] + a[(i + 1) * 512:]))
    if nblk >= 2:
        j = rng.randrange(nblk - 1)
        k = rng.randrange(j + 1, nblk)
        out.append(("block-swap", a[:j * 512] + a[k * 512:(k + 1) * 512] + a[(j + 1) * 512:k * 512] + a[j * 512:(j + 1) * 512] + a[(k + 1) * 512:]))

    # 5. Cut (unaligned + block-aligned)
    cut_pos = rng.randrange(len(a))
    out.append(("cut-any", a[:cut_pos]))
    cut_blk = rng.randrange(nblk) * 512
    out.append(("cut-blk", a[:cut_blk]))

    # 6. Extend (trailing bytes / extra zero block)
    out.append(("ext-1", a + rng.randbytes(1)))
    out.append(("ext-512z", a + b"\x00" * 512))

    # 7. Splice of two archives (block boundary, arbitrary offset, and member concat)
    sb = rng.randint(1, max(1, min(len(a), len(b)) // 512 - 1)) * 512
    out.append(("splice-blk", a[:sb] + b[sb:]))
    sa = rng.randrange(1, len(a))
    out.append(("splice-raw", a[:sa] + b[rng.randrange(len(b)):]))
    out.append(("splice-concat", a[:-1024] + b[512:]))

    # 8. Valid archive whose manifest bytes are spoiled (tests archive accept + bundle reject)
    m_mut = bytearray(cont_a[0][1])
    mp = rng.randrange(len(m_mut))
    m_mut[mp] = ord(" ") if m_mut[mp] != ord(" ") else ord("X")
    c_mut = [("manifest.json", bytes(m_mut)), *cont_a[1:]]
    out.append(("manifest-spoil", ref.write_archive(c_mut)))

    return out


def run_spoil(seed: int, index: int, env: Env) -> None:
    rng = random.Random(f"spoil-{seed}-{index}")
    a, _, cont_a = gen_bundle(rng)
    b, _, _ = gen_bundle(rng)
    variants = _spoil_variants(rng, a, b, cont_a)

    with env.open_probe() as p:
        for label, raw in variants:
            want_arch = ref.read_archive(raw)
            got_arch = p.archive(raw)
            if want_arch is None:
                assert_refused(got_arch, f"gen.spoil-{index:03d}/{label} archive")
            else:
                assert_archive_ok(got_arch, want_arch, f"gen.spoil-{index:03d}/{label} archive")

            want_bun = ref.read_bundle(raw)
            got_bun = p.bundle(raw)
            if want_bun is None:
                assert_refused(got_bun, f"gen.spoil-{index:03d}/{label} bundle")
            else:
                same(
                    got_bun,
                    {"files": want_bun.files, "pieces": want_bun.pieces, "unpacked_bytes": want_bun.unpacked_bytes},
                    f"gen.spoil-{index:03d}/{label} bundle",
                )


def run_unpack(seed: int, index: int, env: Env) -> None:
    rng = random.Random(f"unpack-{seed}-{index}")
    arch, _, content = gen_bundle(rng)
    arch_file = env.home / "in.tar"
    arch_file.write_bytes(arch)
    parent = env.home / "parent"
    parent.mkdir(mode=0o700)
    dest = parent / f"out-{index}"

    with env.open_probe() as p:
        res = p.unpack_file(arch_file, dest)
        same(res, {"done": True}, f"gen.unpack-{index:03d}")
    same(os.listdir(parent), [dest.name], f"gen.unpack-{index:03d} clean parent")
    verify_unpacked(dest, content)


def cases(seed: int, count: int) -> Iterator[Case]:
    for i in range(count):
        yield Case(f"gen.pack-{i:03d}", "A1/A2/B1/B2/D3", "generated pack, archive, manifest, bundle, hit, entry", lambda e, idx=i: run_pack(seed, idx, e))
        yield Case(f"gen.spoil-{i:03d}", "A1/A2/A3/B1/B2", "generated bit/byte/block/cut/splice spoils", lambda e, idx=i: run_spoil(seed, idx, e))
        yield Case(f"gen.unpack-{i:03d}", "D2", "generated unpack tree, bytes and modes", lambda e, idx=i: run_unpack(seed, idx, e))
