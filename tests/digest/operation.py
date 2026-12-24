"""`fvapi digest FILE [THEOREM]` end to end (docs/contracts/U5-lookup.md D1-D8, D10): every cause and
their order, selection, output purity, LEAN_PATH, each digest against this file's own computation of
sd1 from a hand-written term, and the CLI against a stand-in helper that answers wrongly.
Usage: operation.py BIN_DIR [CLI] (the built executables; CLI = the one with `digest`, fvapi).
Exit 0 pass, 1 a case failed, 3 the CLI died."""

import concurrent.futures
import hashlib
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable

BIN = pathlib.Path(sys.argv[1]).resolve()
CLI = sys.argv[2] if len(sys.argv) > 2 else "fvapi"
# The repository's toolchain by its path: elan picks one from the working directory, and the cases
# below compile outside the repository.
LEAN = pathlib.Path(
    subprocess.run(
        ["lean", "--print-prefix"], cwd=pathlib.Path(__file__).parent, capture_output=True, text=True, check=True
    ).stdout.strip()
) / "bin" / "lean"
failed: list[str] = []
died: list[int] = []
later: list[Callable[[], None]] = []  # the independent cases, run together at the end


def check(name: str, ok: bool, detail: str = "") -> None:
    if not ok:
        failed.append(name)
        print(f"digest operation: FAIL {name}: {detail}")


# sd1 over tuples: the oracle (docs/digest-sd1.md).
def uleb(n: int) -> bytes:
    out = bytearray()
    while n >= 128:
        out.append(n % 128 | 128)
        n //= 128
    out.append(n)
    return bytes(out)


def node(family: str, tag: int, payload: bytes) -> bytes:
    return hashlib.sha256(f"fvapi:sd1:{family}\0".encode() + bytes([tag]) + payload).digest()


def name(text: str) -> bytes:
    out = node("name", 0, b"")
    for part in text.split("."):
        raw = part.encode()
        out = node("name", 1, out + uleb(len(raw)) + raw)
    return out


def level(l: tuple) -> bytes:
    if l[0] == "zero":
        return node("level", 0, b"")
    if l[0] == "succ":
        return node("level", 1, level(l[1]))
    return node("level", 4, uleb(l[1]))  # ("param", index)


def expr(e: tuple) -> bytes:
    kind = e[0]
    if kind == "bvar":
        return node("expr", 0, uleb(e[1]))
    if kind == "sort":
        return node("expr", 1, level(e[1]))
    if kind == "const":
        return node("expr", 2, name(e[1]) + uleb(len(e[2])) + b"".join(map(level, e[2])))
    if kind == "app":
        out = expr(e[1])
        for arg in e[2:]:
            out = node("expr", 3, out + expr(arg))
        return out
    return node("expr", 5, expr(e[1]) + expr(e[2]))  # ("forall", domain, body)


def digest(arity: int, e: tuple) -> str:
    root = hashlib.sha256(b"fvapi:sd1:statement\0" + uleb(arity) + expr(e)).hexdigest()
    return f"sd1:{root}"


ZERO = ("zero",)
ONE = ("succ", ZERO)
PROP = ("sort", ZERO)
NAT = ("const", "Nat", [])
SELF_IMPLIES = digest(0, ("forall", PROP, ("forall", ("bvar", 0), ("bvar", 1))))


def eq_nat(a: tuple, b: tuple) -> tuple:
    return ("app", ("const", "Eq", [ONE]), NAT, a, b)


def add(a: tuple, b: tuple) -> tuple:
    instance = ("app", ("const", "instHAdd", [ZERO]), NAT, ("const", "instAddNat", []))
    return ("app", ("const", "HAdd.hAdd", [ZERO, ZERO, ZERO]), NAT, NAT, NAT, instance, a, b)


X, Y = ("bvar", 1), ("bvar", 0)
ADD_COMM = digest(0, ("forall", NAT, ("forall", NAT, eq_nat(add(X, Y), add(Y, X)))))
S = ("const", "S", [])
EXT = digest(  # {x y : S} → x.a = y.a → x = y
    0,
    ("forall", S, ("forall", S, ("forall",
        eq_nat(("app", ("const", "S.a", []), X), ("app", ("const", "S.a", []), Y)),
        ("app", ("const", "Eq", [ONE]), S, ("bvar", 2), ("bvar", 1))))),
)
NONEMPTY_NAT = digest(0, ("app", ("const", "Nonempty", [ONE]), NAT))


def both(n: int) -> tuple:
    return ("app", ("const", "And", []), ("bvar", n), ("bvar", n))


AND_SELF = digest(0, ("forall", PROP, ("forall", both(0), both(1))))
SORT_U = ("sort", ("param", 0))
SORT_V = ("sort", ("param", 1))
K = ("forall", ("bvar", 1), ("forall", ("bvar", 1), ("bvar", 3)))
POLY = digest(2, ("forall", SORT_U, ("forall", SORT_V, K)))


def run(
    *args: str,
    env: dict[str, str] | None = None,
    bindir: pathlib.Path = BIN,
    json_mode: bool = False,
) -> tuple[int, str, str]:
    """A hang or bytes outside UTF-8 fail the case that meets them, never this suite."""
    try:
        done = subprocess.run(
            [str(bindir / CLI), *(["--json"] if json_mode else []), "digest", *args],
            input="not for the helper\n",
            capture_output=True,
            text=True,
            errors="replace",
            timeout=300,
            env={**os.environ, **(env or {})},
        )
    except subprocess.TimeoutExpired:
        return -1, "", "no answer within 300 s"
    if done.returncode < 0 or done.returncode >= 128:
        died.append(done.returncode)
    return done.returncode, done.stdout, done.stderr


def parsed(text: str) -> object:
    try:
        return json.loads(text)
    except ValueError:
        return None


def gives(label: str, want: str, *args: str, env: dict[str, str] | None = None) -> None:
    def case() -> None:
        rc, out, err = run(*args, env=env)
        ok = rc == 0 and out == want + "\n"
        check(label, ok, f"rc {rc}, stdout {out!r}, stderr {err[-300:]!r}")
        rc, out, err = run(*args, env=env, json_mode=True)
        ok = rc == 0 and out == json.dumps({"statement_digest": want}, separators=(",", ":")) + "\n"
        check(f"{label} (--json)", ok, f"rc {rc}, stdout {out!r}, stderr {err[-300:]!r}")

    later.append(case)


CODES = {"usage": "usage", "too_large": "too_large", "internal": "internal"}
CODES |= dict.fromkeys(["unsupported_declaration", "wrong_toolchain"], "unsupported")


def refuses(
    label: str, code: int, cause: str, *args: str, env: dict[str, str] | None = None, says: str = ""
) -> None:
    def case() -> None:
        rc, out, err = run(*args, env=env)
        last = err.strip().splitlines()[-1] if err.strip() else ""
        ok = rc == code and out == "" and last.startswith(f"fvapi: digest: {cause}: ")
        check(label, ok and says in last, f"rc {rc}, stdout {out!r}, last line {last!r}")
        rc, out, _ = run(*args, env=env, json_mode=True)
        answer = parsed(out)
        want = {"cause": cause, "detail": last.removeprefix(f"fvapi: digest: {cause}: ")}
        want["error"] = CODES.get(cause, "malformed")
        check(f"{label} (--json)", rc == code and answer == want, f"rc {rc}, stdout {out!r}")

    later.append(case)


with tempfile.TemporaryDirectory(prefix="fvapi-digest-") as tmp:
    root = pathlib.Path(tmp)

    def lean(file: str, text: str) -> str:
        path = root / file
        path.write_text(text)
        return str(path)

    # Success: selection, erasure, imports.
    one = lean("One.lean", "theorem self (p : Prop) (h : p) : p := sorry\n")
    gives("one theorem", SELF_IMPLIES, one)
    gives("one theorem, named", SELF_IMPLIES, one, "self")
    other = "/-- A doc. -/\ntheorem A.«other name» {q : Prop} ⦃k : q⦄ : q := k\n"
    gives("labels, binder info, name + proof do not count", SELF_IMPLIES, lean("Other.lean", other))
    gives("a quoted name", SELF_IMPLIES, str(root / "Other.lean"), "A.«other name»")
    gives("an axiom", SELF_IMPLIES, lean("Ax.lean", "axiom a : ∀ p : Prop, p → p\n"))
    poly = "axiom t.{a, b} (α : Sort a) (β : Sort b) : α → β → α\n"
    gives("universe labels by position", POLY, lean("Poly.lean", poly))
    swapped = poly.replace("a, b", "z, a").replace("Sort a", "Sort z").replace("Sort b", "Sort a")
    gives("universe label names do not count", POLY, lean("Poly2.lean", swapped))
    generated = (
        "structure S where\n  a : Nat\n  b : Nat\n  deriving DecidableEq\n"
        "inductive T | x | y (n : Nat)\ndef f : Nat → Nat | 0 => 1 | n + 1 => f n\n"
        "theorem t (n m : Nat) : n + m = m + n := sorry\n"
    )
    gives("generated lemmas are no choice", ADD_COMM, lean("Gen.lean", generated))
    private = "private theorem hidden (n m : Nat) : n + m = m + n := sorry\n"
    gives("a private theorem", ADD_COMM, lean("Priv.lean", private))
    gives("a private theorem, named", ADD_COMM, str(root / "Priv.lean"), "hidden")
    empty = lean("Empty.lean", "")
    gives("an imported theorem", ADD_COMM, empty, "Nat.add_comm")
    auto = "theorem t : q ∧ q → q ∧ q := id\n"
    refuses("an unbound name", 2, "elaboration_failed", lean("Auto.lean", auto))
    option = lean("Auto2.lean", "set_option autoImplicit true\n" + auto)
    gives("the file's own options", AND_SELF, option)

    # The choice without a name = the one theorem or axiom with a source range of its own.
    structure = "structure S where\n  a : Nat\n"
    ext = lean("Ext.lean", "@[ext (iff := false)] " + structure)
    gives("a generated lemma with a range counts", EXT, ext)
    twice = lean("Ext2.lean", "@[ext] " + structure)
    refuses(
        "a tie in position goes by name",
        2,
        "ambiguous_declaration",
        twice,
        says="2 statements: S.ext, S.ext_iff",
    )
    gives("a generated lemma, named", EXT, twice, "S.ext")
    instance = lean("Inst.lean", "instance inst : Nonempty Nat := ⟨0⟩\n")
    gives("an instance that is a proof", NONEMPTY_NAT, instance)
    for file, label, text, names in [
        ("Mutual", "a mutual block", "mutual\ntheorem a : True := trivial\ntheorem b : True := trivial\nend\n", "a, b"),
        ("Where", "a where lemma", "theorem t : True ∧ True := ⟨h, h⟩\nwhere h : True := trivial\n", "t, t.h"),
    ]:
        source = lean(f"{file}.lean", text)
        refuses(label, 2, "ambiguous_declaration", source, says=f"2 statements: {names}")
    many = lean("Many.lean", "".join(f"theorem t{i} : True := trivial\n" for i in range(21)))
    shown = "21 statements: " + ", ".join(f"t{i}" for i in range(20))
    refuses("at most 20 names", 2, "ambiguous_declaration", many, says=shown)
    long = [letter * 900 for letter in "abcde"]
    source = lean("Long.lean", "".join(f"theorem {name} : True := trivial\n" for name in long))
    cut = ("name one of the file's 5 statements: " + ", ".join(long))[:1000] + " …"
    refuses("a long list is cut", 2, "ambiguous_declaration", source, says=cut)
    refuses("an example has no name", 2, "missing_declaration", lean("Ex.lean", "example : True := trivial\n"))

    # A built module through LEAN_PATH.
    (root / "lib").mkdir()
    lean("lib/Dep.lean", "theorem Dep.comm (n m : Nat) : n + m = m + n := Nat.add_comm n m\n")
    built = subprocess.run(
        [str(LEAN), "-o", "Dep.olean", "Dep.lean"], cwd=root / "lib", capture_output=True, text=True
    )
    check("build Dep", built.returncode == 0, built.stdout + built.stderr)
    uses = lean("Uses.lean", "import Dep\n")
    found = {"LEAN_PATH": str(root / "lib")}
    gives("LEAN_PATH", ADD_COMM, uses, "Dep.comm", env=found)
    refuses("no LEAN_PATH", 2, "elaboration_failed", uses, "Dep.comm")
    (root / "stamped").mkdir()
    olean = bytearray((root / "lib" / "Dep.olean").read_bytes())
    olean[40:80] = b"0" * 40
    (root / "stamped" / "Dep.olean").write_bytes(olean)
    stamped = {"LEAN_PATH": str(root / "stamped")}
    refuses("another release's dependency", 2, "elaboration_failed", uses, "Dep.comm", env=stamped)

    # A module shows its importers a definition or opaque constant without its value as an axiom.
    exported = (
        "module\npublic def Hidden.d : Nat := 5\npublic opaque Hidden.o : Nat\n"
        "public theorem Hidden.t (n m : Nat) : n + m = m + n := Nat.add_comm n m\n"
    )
    lean("lib/Hidden.lean", exported)
    built = subprocess.run(
        [str(LEAN), "-o", "Hidden.olean", "Hidden.lean"], cwd=root / "lib", capture_output=True, text=True
    )
    check("build Hidden", built.returncode == 0, built.stdout + built.stderr)
    sees = lean("Sees.lean", "module\nimport Hidden\n")
    gives("a module's theorem", ADD_COMM, sees, "Hidden.t", env=found)
    for declared, kind in [("Hidden.d", "definition"), ("Hidden.o", "opaque constant")]:
        label = f"a module's {kind}"
        refuses(label, 6, "unsupported_declaration", sees, declared, env=found, says=f"is a {kind}")

    # Output purity.
    prints = '#eval IO.println "noise"\n#print axioms self\n#check self\n'
    gives("a file that prints", SELF_IMPLIES, lean("Print.lean", pathlib.Path(one).read_text() + prints))
    writes = '#eval show IO Unit from do discard <| (← IO.Process.spawn {cmd := "echo", args := #[NOISE]}).wait\n'
    for file, label, noise in [("Child", "writes", '"noise"'), ("Child2", "writes an empty line", "")]:
        refuses(
            f"a file whose child {label} to standard output",
            5,
            "internal",
            lean(f"{file}.lean", pathlib.Path(one).read_text() + writes.replace("NOISE", noise)),
            says="may have written to standard output",
        )
    unfinished = lean("Open.lean", 'run_cmd IO.print "no line end"\ntheorem t : 1 := sorry\n')
    refuses("an unfinished line on standard error", 2, "elaboration_failed", unfinished)

    # Refusals.
    refuses("no argument", 2, "usage")
    refuses("three arguments", 2, "usage", one, "self", "more")
    refuses("not a name", 2, "usage", one, "a b")
    refuses("an empty name", 2, "usage", one, "")
    refuses("an option", 2, "usage", "--help", says="unknown option --help")
    refuses("a misplaced --json", 2, "usage", "--json", one)
    lean("-dash.lean", pathlib.Path(one).read_text())
    gives("a file whose name starts with -", SELF_IMPLIES, f"{root}/./-dash.lean")
    refuses("no file", 2, "unreadable_file", str(root / "absent.lean"))
    refuses("a directory", 2, "unreadable_file", str(root))
    (root / "Latin.lean").write_bytes(b"theorem t : True := by\xe9\n")
    refuses("not UTF-8", 2, "unreadable_file", str(root / "Latin.lean"))
    refuses("a type error", 2, "elaboration_failed", lean("Bad.lean", "theorem t : 1 := sorry\n"))
    refuses("an unknown import", 2, "elaboration_failed", lean("Imp.lean", "import Nowhere\n"))
    refuses("no statement", 2, "missing_declaration", empty)
    refuses("an unknown name", 2, "missing_declaration", one, "nothing.here")
    two = "theorem b : True := trivial\ntheorem a : True := trivial\nprivate axiom c : False\n"
    several = lean("Two.lean", two)
    refuses("several, in source order", 2, "ambiguous_declaration", several, says="3 statements: b, a, c")
    refuses(
        "a hole in the statement",
        2,
        "incomplete_statement",
        lean("Hole.lean", "theorem t : (sorry : Prop) := sorry\n"),
    )
    kinds = "def d : Nat := 1\nopaque o : Nat\ninductive I | k\n"
    file = lean("Kinds.lean", kinds)
    for declared, kind in [
        ("d", "definition"),
        ("o", "opaque constant"),
        ("I", "inductive type"),
        ("I.k", "constructor"),
        ("I.rec", "recursor"),
        ("Quot.mk", "quotient primitive"),
    ]:
        refuses(f"a {kind}", 6, "unsupported_declaration", file, declared, says=f"is a {kind}")

    # Depth: ¬…¬False has one constructor level per ¬ and one for the constant.
    deep = (
        "import Lean\nopen Lean Elab Command\nset_option maxRecDepth 100000\nrun_cmd liftCoreM do\n"
        "  let mut e := LEAF\n  for _ in [0:COUNT] do e := mkApp (mkConst ``Not) e\n"
        "  addDecl (.axiomDecl { name := `deep, levelParams := [], type := e, isUnsafe := false })\n"
    )
    hole = deep.replace("LEAF", "mkApp2 (mkConst ``sorryAx [1]) (.sort .zero) (toExpr false)")
    deep = deep.replace("LEAF", "mkConst ``False")
    term = expr(("const", "False", []))
    for _ in range(9999):
        term = node("expr", 3, expr(("const", "Not", [])) + term)
    want = "sd1:" + hashlib.sha256(b"fvapi:sd1:statement\0" + uleb(0) + term).hexdigest()
    gives("depth at its limit", want, lean("Deep.lean", deep.replace("COUNT", "9999")), "deep")
    refuses("depth past its limit", 2, "too_large", lean("Deep2.lean", deep.replace("COUNT", "10000")), "deep")

    # The installation.
    refuses("no Lean release", 6, "wrong_toolchain", one, env={"FVAPI_LEAN_SYSROOT": str(root)})
    foreign = root / "foreign" / "lib" / "lean"
    foreign.mkdir(parents=True)
    (foreign / "Init.olean").write_bytes(b"olean\x02\x014.36.0".ljust(40, b"\0") + b"0" * 40)
    another = {"LEAN_PATH": str(foreign)}
    refuses("another release on the path", 6, "wrong_toolchain", one, env=another, says="another Lean")
    gives("lake env's LEAN_SYSROOT is not read", SELF_IMPLIES, one, env={"LEAN_SYSROOT": str(root)})

    # Several faults: the first in D7's order answers.
    bad = str(root / "Bad.lean")
    absent = str(root / "absent.lean")
    refuses("name before file", 2, "usage", absent, "a b")
    refuses("file before release", 2, "unreadable_file", absent, env=another)
    refuses("release before errors", 6, "wrong_toolchain", bad, env=another)
    refuses("errors before selection", 2, "elaboration_failed", bad, "nothing.here")
    typed = lean("Typed.lean", "def d : (sorry : Type) := sorry\n")
    refuses("kind before hole", 6, "unsupported_declaration", typed, "d")
    holed = lean("Holed.lean", hole.replace("COUNT", "10000"))
    refuses("hole before limits", 2, "incomplete_statement", holed, "deep")

    with concurrent.futures.ThreadPoolExecutor(os.cpu_count()) as pool:
        for done in concurrent.futures.as_completed([pool.submit(case) for case in later]):
            done.result()

    # The CLI's side of the pipe: a stand-in helper prints given bytes and ends as told.
    alone = root / "alone"
    alone.mkdir()
    shutil.copy(BIN / CLI, alone)
    stand_in = alone / "fvapi-digest"
    good = f'{{"statement_digest":"{SELF_IMPLIES}"}}\n'.encode()
    refusal = b'{"cause":"too_large","detail":"d","error":"too_large"}\n'

    def answers(label: str, out: bytes, end: str, rc: int) -> None:
        """rc 5 = the CLI must refuse the answer; any other = pass it on unchanged."""
        (alone / "answer").write_bytes(out)
        stand_in.write_text(f'#!/bin/sh\nread -r line && exit 9\ncat "${{0%/*}}/answer"\n{end}\n')
        stand_in.chmod(0o755)
        got, text, err = run(one, bindir=alone, json_mode=True)
        ok = got == rc and (rc == 5 or text.encode() == out)
        if rc == 5:
            answer = parsed(text)
            named = isinstance(answer, dict) and answer.get("cause") == "internal"
            ok = ok and named and text.count("\n") == 1
        check(f"stand-in: {label} (--json)", ok, f"rc {got}, stdout {text!r}")
        got, text, err = run(one, bindir=alone)
        want = SELF_IMPLIES + "\n" if rc == 0 else ""
        ok = got == rc and text == want and (rc == 0 or err.startswith("\nfvapi: digest: "))
        check(f"stand-in: {label}", ok, f"rc {got}, stdout {text!r}, stderr {err!r}")

    def failure(cause: str, why: str, error: str) -> bytes:
        record = {"cause": cause, "detail": why, "error": error}
        text = json.dumps(record, separators=(",", ":"), ensure_ascii=False)
        return text.encode() + b"\n"

    answers("a digest", good, "exit 0", 0)
    answers("a refusal", refusal, "exit 2", 2)
    answers("a detail of 4,096 bytes", failure("too_large", "é" * 2048, "too_large"), "exit 2", 2)
    answers("a detail of quotes", failure("too_large", '"' * 4096, "too_large"), "exit 2", 2)
    for label, out, end in [
        ("nothing", b"", "exit 0"),
        ("no line feed", good[:-1], "exit 0"),
        ("a carriage return", good[:-1] + b"\r\n", "exit 0"),
        ("an empty line first", b"\n" + good, "exit 0"),
        ("a space last", good[:-1] + b" \n", "exit 0"),
        ("two records", good + good, "exit 0"),
        ("a record, then 1 MiB", good + b"x" * 2**20, "exit 0"),
        ("one more member", good[:-2] + b',"x":1}\n', "exit 0"),
        ("an escaped letter", good.replace(b"sd1", b"sd\\u0031"), "exit 0"),
        ("a short digest", good.replace(b'"}', b"}").replace(b"sd1:", b'sd1:"')[:-1], "exit 0"),
        ("63 digits", f'{{"statement_digest":"{SELF_IMPLIES[:-1]}"}}\n'.encode(), "exit 0"),
        ("an upper-case digit", f'{{"statement_digest":"{SELF_IMPLIES[:-1]}A"}}\n'.encode(), "exit 0"),
        ("another tag", good.replace(b"sd1:", b"sd2:"), "exit 0"),
        ("a digest with status 2", good, "exit 2"),
        ("a digest, then a kill", good, "kill -9 $$"),
        ("a refusal with status 0", refusal, "exit 0"),
        ("a refusal with status 6", refusal, "exit 6"),
        ("an unknown cause", failure("odd", "d", "malformed"), "exit 2"),
        ("another cause's code", failure("too_large", "d", "malformed"), "exit 2"),
        ("no detail", b'{"cause":"too_large","error":"too_large"}\n', "exit 2"),
        ("a detail with a line feed", failure("too_large", "a\nb", "too_large"), "exit 2"),
        ("a detail with an escape", failure("too_large", "a\x9bb", "too_large"), "exit 2"),
        ("a detail of 4,097 bytes", failure("too_large", "d" * 4097, "too_large"), "exit 2"),
    ]:
        answers(label, out, end, 5)
    stand_in.chmod(0o644)
    rc, out, err = run(one, bindir=alone)
    check("a helper that cannot run", rc == 5 and out == "", f"rc {rc}, {out!r}, {err!r}")
    stand_in.unlink()
    rc, out, err = run(one, bindir=alone)
    check("no helper", rc == 5 and out == "" and "is missing" in err, f"rc {rc}, {out!r}, {err!r}")
    rc, out, err = run(bindir=alone)
    check("no helper, no FILE", rc == 5 and out == "" and "is missing" in err, f"rc {rc}, {out!r}, {err!r}")
    for mode in ([], ["--json"]):
        with open("/dev/full", "wb") as full:
            done = subprocess.run(
                [str(BIN / CLI), *mode, "digest", one], stdout=full, stderr=subprocess.PIPE
            )
        check(f"a full standard output {mode}", done.returncode == 5, f"rc {done.returncode}, {done.stderr!r}")

print(f"digest operation: {len(failed)} failed")
sys.exit(3 if died else min(len(failed), 1))
