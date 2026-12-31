"""A1–A3 differential parser. No Lean parser or client codec in the oracle."""
from __future__ import annotations

import json
import random
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from typing import Any

from TestsU10.common import CAP, MAX_INT, ROOT, Context, canon, case, require, run_ok, same


def package(home: Path) -> Path:
    pkg = home / "pkg"
    pkg.mkdir()
    for file in (ROOT / "FvapiKit.lean", ROOT / "lean-toolchain", ROOT / "TestsU10" / "Synthetic.lean"):
        shutil.copyfile(file, pkg / file.name)
    (pkg / "lakefile.toml").write_text('name = "synthetic"\n\n[[lean_lib]]\nname = "FvapiKit"\n\n[[lean_lib]]\nname = "Synthetic"\n')
    return pkg


def build_program(pkg: Path, checker: str) -> Path:
    path = pkg.parent / checker
    run_ok(["bash", ROOT / "tools" / "checker-program.sh", pkg, "Synthetic", "Synthetic." + checker, path], cwd=ROOT)
    path.chmod(0o555)
    return path


def program(path: Path, input_file: Path, raw: bytes) -> tuple[int, bytes]:
    input_file.write_bytes(raw)
    p = subprocess.run(["bwrap", "--unshare-all", "--die-with-parent", "--new-session", "--cap-drop", "ALL",
                        "--clearenv", "--dev", "/dev", "--setenv", "LEAN_ABORT_ON_PANIC", "1",
                        "--setenv", "LEAN_NUM_THREADS", "1", "--setenv", "LC_ALL", "C", "--ro-bind", "/usr", "/usr",
                        "--symlink", "usr/lib64", "/lib64", "--symlink", "usr/lib", "/lib", "--ro-bind", path,
                        "/program", "--ro-bind", input_file, "/input", "--chdir", "/", "/usr/bin/prlimit",
                        "--stack=268435456", "/program"], stdin=subprocess.DEVNULL, capture_output=True, timeout=15)
    require(not p.stderr, f"program: rc={p.returncode} stderr={p.stderr[:200]!r}")
    return p.returncode, p.stdout


def _invalid(_: str) -> Any:
    raise ValueError


def _integer(token: str) -> int:
    if token == "-0" or len(token) > 17 or abs(int(token)) > MAX_INT:
        raise ValueError
    return int(token)


def _object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    if len(pairs) != len(dict(pairs)):
        raise ValueError
    return dict(pairs)


def depth(value: Any) -> int:
    if not isinstance(value, (dict, list)):
        return 0
    return 1 + max((depth(v) for v in (value.values() if isinstance(value, dict) else value)), default=0)


def read(data: bytes) -> Any:
    # Decode first: json.loads(bytes) would also accept a BOM and UTF-16/32.
    value = json.loads(data.decode("utf-8"), parse_int=_integer, parse_float=_invalid,
                       parse_constant=_invalid, object_pairs_hook=_object)
    if depth(value) > 32:
        raise ValueError
    canon(value)  # A lone escaped surrogate survives json.loads, not UTF-8 emission.
    return value


def printable(value: Any) -> bool:
    if isinstance(value, dict):
        return list(value) == sorted(value) and all(printable(k) and printable(v) for k, v in value.items())
    if isinstance(value, list):
        return all(printable(v) for v in value)
    return not isinstance(value, str) or len(value.encode()) <= CAP


def line(verdict: str, value: Any) -> bytes:
    return canon({"verdict": verdict, "output": value}) + b"\n"


def echo(data: bytes) -> tuple[int, bytes]:
    try:
        value = read(data)
    except (ValueError, RecursionError):
        return 0, line("reject", None)
    # A1 preserves member order. B2 must refuse an unprintable answer, not sort it.
    if depth(value) > 31 or not printable(value):
        return 1, b""
    return 0, line("accept", value)


def edges() -> list[bytes]:
    texts = [b"", b" \t\n\r", b"\xef\xbb\xbfnull", b"\x00", b"\v0", b"null\f", b"true false",
             b"{}[]", b"{}", b"[]", b"[1,]", b'{"k":0,}', b'{a:1}', b'{"":0,"":1}',
             br'{"A":1,"\u0041":2}', br'{"\u0000":2,"\u0000":2}', b'{"b":[],"a":false}',
             br'{"z":[{"b":1,"a":0}]}', br'{"/":0,"\/":1}', b' { "a" : 1 , "b" : [ ] } \r\n',
             '{"🦊":false,"\\uD83E\\uDD8A":null}'.encode(), '{"é":1,"é":2}'.encode(),
             '"\u2028\u2029\ufeff\uffff\U0010ffff"'.encode(), b'"\x7f"', b'"\xff"',
             b"-0", b"0", b"-01", b"01", b"+1", b"1.", b".5", b"0.0", b"1e2", b"1E+0", b"NaN",
             b"-Infinity", b"0" * CAP, b"9" * CAP, b" " * (CAP-1) + b"0", b'"' + b"q" * (CAP-2) + b'"']
    for n in range(MAX_INT - 2, MAX_INT + 4):
        texts += [str(n).encode(), str(-n).encode()]
    for n in [0, 1, 30, 31, 32, 33, 34]:
        for start, end in [(b"[", b"]"), (b'{"k":', b"}")]:
            texts.append(start*n + b"true" + end*n)
    for x in range(32):
        texts += [b'"' + bytes([x]) + b'"', f'"\\u{x:04X}"'.encode()]
    for x in (0x20, 0x7e, 0x7f, 0x80, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xfffe, 0xffff, 0x10000, 0x10ffff):
        texts += [json.dumps(chr(x), ensure_ascii=esc).encode() for esc in [True, False]]
    for hx in ("80", "bf", "c080", "c1bf", "c2", "e09fbf", "eda080", "edbfbf", "efbf", "f08fbfbf", "f4908080", "f5808080", "ff"):
        texts.append(b'"' + bytes.fromhex(hx) + b'"')
    for item in [br"\ud800", br"\uDC00", br"\uDBFFx", br"\uDfff\ud800", br"\uD800\uDBFF",
                 br"\ud800\uDFFF", br"\udbff\udfff", br"\ud800\udc00", br"\uD800 \uDC00", br"\u0g00", br"\uD800\u0000"]:
        texts.append(b'"' + item + b'"')
    # Every prefix and every interior token state exactly across a chunk boundary.
    for token in [b"null", b"true", b"false", b"-9007199254740991", b"9007199254740992", br'"\"\\\/\b\f\n\r\t"',
                  br'"\u0000\uD800\uDC00"', '"\u0080\u0800🐍"'.encode(), br'{ "a" : [true, 0], "b": {} }']:
        for i in range(len(token)+1):
            texts.extend([token[:i], b" "*(1024-i)+token, b"\t"*(2048-i)+token[:i]+b"\xff"+token[i:]])
    return texts


def value(rng: random.Random, fuel: int = 4) -> Any:
    k = rng.randrange(7 if fuel else 5)
    if k == 0:
        return None
    if k == 1:
        return bool(rng.randrange(2))
    if k == 2:
        return rng.choice([rng.randint(-MAX_INT, MAX_INT), MAX_INT, -MAX_INT, 0])
    if k < 5:
        return "".join(rng.choices('xy\0\a\b\t\r\n\f"\\/ \x7f\u0080\ufeff\u2028\u2029\uffff𝄞\U0010ffff', k=rng.randrange(10)))
    if k == 5:
        return [value(rng, fuel-1) for _ in range(rng.randrange(5))]
    return {str(i) + rng.choice(["Ω", "🐍", "\x00"]): value(rng, fuel-1) for i in range(rng.randrange(5))}


def generate(rng: random.Random) -> bytes:
    doc = json.dumps(value(rng), ensure_ascii=rng.choice([True, False]), indent=rng.choice([None, 0, 2])).encode()
    i = rng.randrange(len(doc) + 1)
    mode = rng.randrange(7)
    if mode == 0:
        return doc[:i]
    if mode == 1:
        return doc[:i] + bytes([rng.randrange(256)]) + doc[i+1:]
    if mode == 2:
        return doc[:i] + rng.choice([b" ", b"-", b"\\", b"\0", b"[", b"1"]) + doc[i:]
    if mode == 3:
        return rng.randbytes(rng.randrange(80))
    if mode == 4:
        doc = b'{"q":' + doc + br',"\u0071":null}'
    return rng.choice([b" ", b"\n", b"\t", b"\r"]) * (rng.choice([0, 1024, 2048, 3072])-i) + doc


def judge(raw: bytes, actual: tuple[int, bytes]) -> None:
    same(actual, echo(raw), f"input length={len(raw)} first={raw[:45]!r} last={raw[-45:]!r}")


@case("kit.echo", "A1-A3/B2/U3 J1-J4", "Reader, ordered keys, depth, J4 printing and token boundaries vs independent oracle")
def differential(c: Context) -> str:
    exe = build_program(package(c.home), "echo")
    rng = c.rng()
    corpus = edges() + [generate(rng) for _ in range(c.count)]

    def batch(worker: int) -> None:
        for i in range(worker, len(corpus), 4):
            raw = corpus[i]
            try:
                judge(raw, program(exe, c.home / f"input{worker}", raw))
            except AssertionError as exc:
                raise AssertionError(f"trial={i} {exc}") from exc

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(batch, range(4)))
    return f"vectors={len(corpus)}"


@case("kit.output", "A1/B2", "Program must refuse non-scalars, duplicate keys and out-of-bounds outputs without writing")
def outputs(c: Context) -> None:
    exe = build_program(package(c.home), "limits")
    for n in range(8):
        expected = (1, b"") if 0 < n < 7 else (0, line("accept", "a"*CAP if n == 7 else None))
        same(program(exe, c.home / "input", b"+"*n), expected, f"B2 branch={n}")


@case("kit.readable", "A1-A3/B2", "Judge sees depth 32 and unsorted input; strings beyond wire cap are still reader texts")
def readable(c: Context) -> None:
    exe = build_program(package(c.home), "take")
    for raw in (b"["*32+b"]"*32, b'{"z":0,"a":1}', b'"'+b"x"*(CAP+1)+b'"', b'["'+b"a"*CAP+b'"]',
                b"["*33+b"]"*33, b'{"b":1,"a":2,"b":3}'):
        try:
            read(raw)
        except ValueError:
            verdict = "reject"
        else:
            verdict = "accept"
        same(program(exe, c.home / "input", raw), (0, line(verdict, None)), "readable versus printable")
