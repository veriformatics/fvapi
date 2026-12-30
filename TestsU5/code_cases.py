"""Named contract probes. The TSV is checked byte for byte before any run."""
from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass

from TestsU5.code_assemble import (
    EMPTY, END, MAGIC, body, data, exp, glob, imp, limits, mem, mod, name, sec, table, typ, u, vec,
)
from TestsU5.code_reference import Module, ORDER


@dataclass(frozen=True)
class Entry:
    ident: str
    raw: bytes
    args: tuple[str, ...]


@dataclass(frozen=True)
class Case:
    ident: str
    clause: str
    risk: str
    raw: bytes | None
    args: tuple[str, ...] = ()
    plain: bool = False
    entries: tuple[Entry, ...] | None = None
    write_error: bool = False
    choices: int = 1

    def inventory(self) -> str:
        return f"{self.ident}\t{self.clause}\t{self.risk}\n"


def instructions() -> Iterator[Case]:
    # All single byte opcodes. Distinct, often padded immediates and a
    # final call make both length errors and wrong index kinds observable.
    wide = u(1, 5)
    addr = mem(1, 1 << 50, 3, 3)
    imm = {
        2: b"\x40", 3: b"\x7b", 4: wide, 6: b"\x69", 7: wide, 8: wide, 9: wide,
        12: wide, 13: wide, 14: u(2, 2) + wide + b"\0" + u(4),
        16: wide, 17: wide + b"\0", 18: wide, 19: b"\0" + wide, 20: wide, 21: wide,
        24: wide, 28: b"\x03\x69\x74\x7f",
        31: wide + b"\4\0" + wide + b"\0\1\0" + wide + b"\2\0\3" + wide,
        **dict.fromkeys(range(32, 39), wide), **dict.fromkeys(range(40, 63), addr),
        63: wide, 64: wide, 65: u(-123, 5, signed=True), 66: u(-42, 10, signed=True),
        67: b"\xff\xfb\x0b\x10", 68: b"\xff\xfe\xfd\xfc" * 2,
        208: wide, 210: wide, 213: wide, 214: wide,
    }
    one = {n: bytes([n]) + imm.get(n, b"") for n in range(256) if n not in (252, 253, 254)}
    skip = {22, 23, 29, 30, 39, *range(197, 208), *range(215, 252), 255}
    # FC, FD and FE: cover each reserved interval and the first past
    # the end. The suffix also tests that an opcode's bytes are kept.
    fc = {8: wide + b"\1", 9: wide, 10: wide + b"\0", 11: wide, 12: wide + b"\0",
          13: wide, 14: b"\0" + wide, 15: wide, 16: wide, 17: wide}
    fd = {**dict.fromkeys([*range(12), 92, 93], addr), 12: bytes(range(240, 256)),
          13: bytes(range(16)), **dict.fromkeys(range(21, 35), b"\xff"),
          **dict.fromkeys(range(84, 92), addr + b"\xfb")}
    fe = {**dict.fromkeys([0, 1, 2, *range(16, 79)], addr), 3: b"\xff"}
    holes = {154, 162, 165, 166, 175, 176, 178, 179, 180, 187, 194, 197, 198, 207, 208,
             210, 211, 212, 226, 238}
    for label, table_, missing in [
        ("single", one, skip),
        ("fc", {i: b"\xfc" + u(i, 3) + fc.get(i, b"") for i in range(19)}, {18}),
        ("fd", {i: b"\xfd" + u(i, 4) + fd.get(i, b"") for i in range(277)}, holes | {276}),
        ("fe", {i: b"\xfe" + u(i, 2) + fe.get(i, b"") for i in range(80)}, {*range(4, 16), 79}),
    ]:
        for bad in (False, True):
            # The first two bodies are call targets at 0,1. Export the tests alone.
            ops = [ins for i, ins in table_.items() if (i in missing) == bad]
            raw = mod([body(), body(b"\x01"), *(body(op + b"\x10\0") for op in ops)],
                      types=[EMPTY, typ(b"\x7f")], tags=[b"\0\0", b"\0\1"],
                      globals_=[glob(), glob(mutable=1)], tables=[table(), table(4)],
                      memories=[limits(), limits(7)],
                      exports=[exp(f"op{i}", j + 2) for j, i in enumerate(i for i in table_ if (i in missing) == bad)])
            report = Module(raw).report()
            assert len(report.rows) == len(ops) and all(r.refused == ("unsupported" if bad else None)
                                                         for r in report.rows), label
            label2 = "reserved" if bad else "immediates"
            risk = "accept a gap or the next opcode" if bad else "skip, shift, or misclassify an operand"
            yield Case(f"opcode/{label}/{label2}", "cf1 opcode table", risk, raw)


def sections() -> Iterator[Case]:
    nothing = b"\0"  # zero count or start index zero (not followed)
    all_sections = b"".join(sec(k, nothing) for k in ORDER)
    yield Case("file/preamble", "cf1 file", "reject an empty module", MAGIC)
    yield Case("file/complete", "cf1 file", "use numeric section order instead of grammar order", MAGIC + all_sections)
    custom = sec(0, b"\xff\x80")
    yield Case("file/custom", "cf1 file", "inspect custom payloads or forbid repeated/interleaved custom sections",
               MAGIC + custom + custom.join(sec(k, nothing) for k in ORDER) + custom + custom)
    for label, raw in [("empty", b""), ("short", MAGIC[:-1]), ("magic", b"x" + MAGIC[1:]),
                       ("version", MAGIC[:4] + b"\2\0\0\0"), ("unknown", MAGIC + sec(14, b"\0")),
                       ("suffix", MAGIC + all_sections + b"\0"), ("length", MAGIC + b"\0\x81"),
                       ("count", MAGIC + sec(1, b"\x80" * 5 + b"\0")),
                       ("overflow", MAGIC + b"\0" + u(1 << 32)),
                       ("custom-length", MAGIC + b"\0\x03\x00"),
                       ("functions-without-code", MAGIC + sec(3, b"\1\0")),
                       ("code-without-functions", MAGIC + sec(10, b"\1\2\0\x0b")),
                       ("body-length", MAGIC + sec(3, b"\1\0") + sec(10, b"\1\3\0\x0b"))]:
        risk = "misclassify an unlisted code: " if label in ("version", "unknown") else "accept a malformed "
        yield Case("file/" + label, "cf1 file", risk + label.replace("-", " "), raw)
    yield Case("file/u32-length", "cf1 numbers", "truncate a 2^32 + 1 section length to one byte",
               MAGIC + b"\0" + u((1 << 32) + 1) + b"\0")
    for i, k in enumerate(ORDER):
        piece = sec(k, nothing)
        yield Case(f"section/{k}/repeated", "cf1 file", "let a custom section reset uniqueness",
                   MAGIC + piece + custom + piece)
        if i:
            yield Case(f"section/{k}/order", "cf1 file", "accept this adjacent inversion across a custom section",
                       MAGIC + piece + custom + sec(ORDER[i - 1], nothing))
        yield Case(f"section/{k}/length", "cf1 file", "allow the envelope past EOF",
                   MAGIC + bytes([k, 2, 0]))
        if k not in (9, 12):
            yield Case(f"section/{k}/trailing", "cf1 file", "discard a byte inside a read section",
                       MAGIC + sec(k, b"\0\0"))
        else:
            yield Case(f"section/{k}/ignored", "cf1 file", "inspect payload of skipped section",
                       MAGIC + sec(k, b"\xff\x80"))


def refusal_scope() -> Iterator[Case]:
    for label, raw in [
        ("type-form", mod(types=[b"\x4e\0"])), ("type-param", mod(types=[typ(b"\x63\x70")])),
        ("type-result", mod(types=[typ(results=b"\x64\x70")])),
        ("import-table", mod(imports=[imp("b", b"\x63\x70\0\1")])),
        ("import-global", mod(imports=[imp("g", b"\x64\x70\0")])),
        ("global-type", mod(globals_=[b"\x63\x70\1\x0b"])),
        ("table-type", mod(tables=[b"\x64\x70\0\1"])),
        ("global-initial", mod([body()], globals_=[glob(init=b"\xfb\0")])),
        ("table-initial", mod([body()], tables=[table(init=b"\xfc\x12")])),
        ("data-initial", mod([body()], segments=[b"\0\xfb\0\x0b\0"])),
        ("import-compact", MAGIC + sec(2, vec([name("m") + name("") + b"\x7e\0"]))),
        ("memory-flags", mod(memories=[limits(2)])), ("table-flags", mod(tables=[table(3)])),
    ]:
        yield Case("unsupported/" + label, "G3,cf1 file", "allow a whole-file unsupported form", raw)
    for label, raw in [
        ("type-value", mod(types=[typ(results=b"\x60")])),
        ("global-value", mod(globals_=[glob(value=0x78)])),
        ("table-element", mod(tables=[table(element=0x60)])),
        ("export-utf8", mod([body()], exports=[exp(b"\xc0\x80", 0)])),
        ("export-kind", MAGIC + sec(7, vec([name("n") + b"\5\0"]))),
        ("import-kind", MAGIC + sec(2, vec([name("n") + name("m") + b"\5"]))),
        ("table-intro", mod(tables=[b"\x40\1" + table() + END])),
        ("tag-attribute", mod(tags=[b"\1\0"])), ("global-mutability", mod(globals_=[glob(mutable=2)])),
        ("no-end", mod(globals_=[glob()[:-1]])), ("data-mode", mod(segments=[b"\3\0"])),
        ("data-length", mod(segments=[b"\1\3xy"])), ("overflow-index", mod(start=1 << 32)),
    ]:
        # Stable pre-erratum ids. G3 classifies unknown codes as unsupported.
        malformed = label in ("export-utf8", "no-end", "data-length", "overflow-index")
        risk = "accept malformed " if malformed else "misclassify an unlisted code: "
        clause = "cf1 file,Core §5" if malformed else "G3,cf1 file"
        yield Case("malformed/" + label, clause, risk + label, raw)
    two = body(locals_=[b"\1\x63\x70"])
    raw = mod([body(), two, body(b"\x10\1"), body(b"\x10\2"), body(b"\x02\x64\x70\x0b"),
               body(b"\x1c\1\x63\x70"), body(b"\xfb\0"), body(b"\x10\6"), b"\0\x41\x0b"])
    for label, args, risk in [
        ("all", (), "fail the file or the exit on an unasked refusal"),
        ("unreached", ("#0",), "read a sibling's unsupported type"),
        ("reached", ("#3", "#0"), "miss a transitive unsupported type or lose success rows"),
        ("named-malformed", ("#8",), "take the byte 0B inside an immediate for end"),
        ("exit-precedence", ("#7", "#8"), "rank exit 6 above 2"),
        ("reverse-precedence", ("#8", "#7"), "use argument order to choose between 6 and 2"),
        ("missing-precedence", ("#7", "missing"), "report rows instead of missing_function"),
    ]:
        yield Case("scope/" + label, "G3,G6", risk, raw, args)
    for label, bad in [("block", body(b"\x02\x7a")), ("heap", body(b"\xd0\x7f")),
                       ("local", body(locals_=[b"\1\x60"]))]:
        yield Case("scope/bad-" + label, "G3,Core §5", "misclassify an invalid one-byte " + label + " type",
                   mod([bad]), ("#0",))
    yield Case("scope/bad-catch", "G3,cf1 catches", "accept an unlisted catch kind or refuse a sibling",
               mod([body(b"\x1f\x40\1\4\0"), body()]), ("#0", "#1"))
    yield Case("scope/u32-count", "cf1 numbers", "accept a 2^32 + 1 run count or reject the 2^32 - 1 boundary",
               mod([body(locals_=[u(n) + b"\x7f"]) for n in ((1 << 32) + 1, (1 << 32) - 1)]), ("#0", "#1"))
    yield Case("scope/type-grammar", "G3,cf1 opcode table", "confuse missing bytes or bad signed indices with codes",
               mod([b"\0\x02", b"\0\xd0", b"\1\1", body(b"\x02" + u(0, 6)),
                    body(b"\xd0" + u(3, signed=True)), body(b"\x02" + u(1 << 32, signed=True)),
                    body(b"\x02" + u(0, 5, signed=True) + b"\x0b")]))
    yield Case("scope/bad-body", "G3,cf1 opcode table", "misclassify bad immediates, locals or final instructions",
               mod([b"", b"\0", b"\0\x0b\1", b"\0\x43\0\0\x0b", b"\0\xfd\x0c" + b"\0" * 15,
                    b"\1\1", b"\0\x1f\x40\1\4\0\x0b", b"\0\x0e\1\x0b", b"\0\xfc\x80",
                    body(b"\x10" + u(1 << 32)),
                    body(b"\xfc\x09" + u(1 << 32)), body(b"\xd0" + u(1 << 32, signed=True)),
                    *(body(bytes([op]) + u(0, size + 1)) for op, size in [(32, 5), (65, 5), (66, 10)]),
                    body(b"\x28\0" + u(1, 11))], memories=[limits()]))
    yield Case("scope/absent-indices", "G3,cf1 file", "ignore a followed index or follow data/element indices",
               mod([body(ops) for ops in (b"\x10\x7f", b"\x14\x01", b"\x25\0", b"\x28\0\0", b"\x23\0",
                                           b"\x08\0", b"\xfc\x09" + u(2**32-1), b"\xfc\x0d\0")]))
    yield Case("scope/absent-type", "G3", "check a signature before the function is reached",
               mod([body(), body(), body(b"\x10\1")], functions=[0, 2, 0]))
    yield Case("scope/flags", "cf1 memory argument", "accept reserved address forms or reject alignment 15",
               mod([body(b"\x28" + u(flags) + b"\0\0") for flags in
                    (15, 16, 32, 48, 64, 79, 80, 96, 127, 128)], memories=[limits()]))


def several_faults() -> Iterator[Case]:
    yield Case("faults/unknown-order", "G3,G6", "miss an unlisted section and an independent order fault",
               MAGIC + sec(2, b"\0") + sec(14, b"") + sec(1, b"\0"), choices=2)
    yield Case("faults/payload-order", "G3,G6", "miss unlisted limits or a duplicate table section",
               MAGIC + sec(4, vec([table(2)])) + sec(4, b"\0"), choices=2)
    raw = mod([body(b"\x10\1\x10\2"), body(b"\xff"), b"\0", body()])
    yield Case("faults/reached", "G3,G6", "choose a non-reached cause or lose a successful sibling",
               raw, ("#0", "#3"), choices=2)
    yield Case("faults/precedence", "G3,G6", "let a choice of root cause override another row's exit 2",
               raw, ("#0", "#2", "#3"), choices=2)


def omissions() -> Iterator[Case]:
    # Each pair shares the root listing. A companion assertion keeps the fixture honest.
    for label, a, b in [
        ("global", mod([body(b"\x23\0")], globals_=[glob()]),
         mod([body(b"\x23\0")], globals_=[glob(init=b"\x41\x57")])),
        ("table", mod([body(b"\x11\0\0"), body()], tables=[table()], elements=[b"\1\0\1\1"]),
         mod([body(b"\x11\0\0"), body(b"\x01")], tables=[table(1, init=b"\xd2\1")], elements=[b"\0\0"])),
        ("limits", mod([body(b"\x3f\0")], memories=[limits()]),
         mod([body(b"\x3f\0")], memories=[limits(1, 5, 12)])),
        ("start", mod([body(), body()], start=1), mod([body(), body(b"\x01")], start=1)),
        ("segments", mod([body(b"\xfc\x09\0\xfc\x0d\0")]),
         mod([body(b"\xfc\x09\0\xfc\x0d\0")], segments=[data(b"HELLO", 25)], elements=[b"\xff"])),
        ("custom-export", mod([body()]), mod([body()], custom=b"\xff", exports=[exp("renamed", 0)])),
        ("envelopes", mod([body()]), mod([body()], width=5)),
    ]:
        assert Module(a).listing(0) == Module(b).listing(0)
        yield Case("omit/" + label, "G3,cf1 omissions", "include " + label + " in the fingerprint", a,
                   entries=(Entry("also", b, ("0",)),))
    yield Case("skip/not-validation", "cf1 file", "validate block nesting, stack, total locals, LEB spare bits or fence",
               mod([body(b"\x0b\x05\x03\x40\x41\xff\xff\xff\xff\x7f\xfe\3\xfb"),
                    body(b"\x20\xff\xff\xff\xff\x7f", [u(2**32-1) + b"\x7f", b"\1\x7f"]),
                    body(b"\x42" + b"\xff" * 9 + b"\x7f"), body(b"\x28\0" + b"\xff" * 9 + b"\x7f")],
                   memories=[b"\x04" + b"\xff" * 9 + b"\x7f"], count=13, elements=[b"\xff"]))
    yield Case("skip/import-utf8", "cf1 file", "decode imported names as UTF-8",
               mod([body(b"\x10\0")], imports=[imp("f", b"\0", b"\xc0", b"\xff")], exports=[exp("root", 1)]))
    yield Case("skip/limits-u64", "Core §5.3,cf1 file", "limit a 32-bit address type's limit to five bytes",
               mod([body(b"\x3f\0\x25\0")], memories=[b"\0" + u(1, 10)], tables=[b"\x70\1" + u(1, 10) * 2]))


def graph() -> Iterator[Case]:
    yield Case("graph/recursion", "G3", "loop or unfold a cycle, lose repeated references or do DFS",
               mod([body(b"\x10\0"), body(b"\x10\2\x10\3\x10\2"), body(b"\x10\1\x10\4"),
                    body(b"\x10\0"), body(b"\x10\2")]))
    yield Case("graph/equal", "G3,G9", "merge duplicate types, callees or equally named imports",
               mod([body(b"\x10\0\x10\1\x10\3\x10\4\x14\1"), body(), body(),
                    body(b"\x10\0\x10\0\x10\3\x10\3\x14\0")], types=[EMPTY] * 2,
                   imports=[imp("f", b"\0")] * 2, exports=[exp("A", 2), exp("B", 5), exp("alias", 2)]))
    yield Case("graph/origin", "G3", "conflate import and own, module and field, mutability, shared or address flags",
               mod([body(b"\x10\0\x10\1\x10\2\x10\4" +
                         b"".join(bytes([op, i]) for op in [37, 63, 35, 8] for i in range(3))), body()],
                   imports=[imp("f", b"\0", x, y) for x, y in [("a", "bc"), ("ab", "c"), ("c", "ab")]] +
                           [imp("b", table()), imp("m", limits(3)), imp("g", b"\x7f\0"), imp("x", b"\0\0")],
                   tables=[table(), table(5)], memories=[limits(3), limits(4)], globals_=[glob(), glob(mutable=1)],
                   tags=[b"\0\0", b"\0\1"], types=[EMPTY, typ(b"\x7e")], exports=[exp("root", 3)]))
    yield Case("graph/indices", "G3", "take a signed block index for its low byte, or preserve index padding",
               mod([body(b"\x02" + u(112, signed=True) + b"\xd0" + u(128, signed=True) +
                         b"\x0b\x14" + u(128, 5) + b"\x10" + u(0, 5))], types=[EMPTY] * 129))
    yield Case("graph/one-byte-types", "cf1 opcode table", "lose an abstract heap type or value-type boundary",
               mod([body(b"".join(bytes([208, x]) for x in range(105, 117)))],
                   types=[typ(bytes(range(105, 117)), bytes(range(123, 128)))]))
    yield Case("graph/long-names", "cf1 listing", "encode a length over 127 as one byte or keep its spelling",
               mod([body(b"\x10\0")], imports=[imp("f", b"\0", "μ" * 130, "n" * 128)],
                   types=[typ(b"\x7f" * 128)], exports=[exp("n", 1)]))
    # Types, constants, locals etc. that look alike to Wasm but not to cf1.
    byte_cases = [body(b"\x41\1"), body(b"\x41\2"), body(b"\x41" + u(1, 3)),
                  body(b"\x41\1", [b"\2\x7f"]), body(b"\x41\1", [b"\1\x7f"] * 2),
                  body(b"\x20\0"), body(b"\x20\x80\0"), body(b"\x0c\0"), body(b"\x0c\x80\0"),
                  body(b"\xfc\0"), body(b"\xfc\x80\0"), body(b"\x28\0\0"), body(b"\x28\0\x80\0"),
                  body(b"\x41\x10\x28\0\0"), body(b"\x41\x11\x28\0\0"), body(b"\x41\x10\x28\0\1")]
    values = mod(byte_cases, memories=[limits()], segments=[data(b"x", 16)])
    assert len({r.fingerprint for r in Module(values).report().rows}) == len(byte_cases)
    yield Case("graph/byte-exact", "G3,G9", "normalize constants, moved addresses, locals, labels, offsets or opcodes",
               values)
    memory = mod([body(b"\x28" + mem(i, 1234, 3, w)) for i, w in
                  [(None, 1), (0, 1), (1, 1), (0, 5), (None, 3), (2, 1), (3, 1)]],
                 memories=[limits(), limits(1), limits(4), limits(7)])
    fp = [r.fingerprint for r in Module(memory).report().rows]
    assert len(set(fp[:5])) == 1 and len(set(fp)) == 3
    yield Case("graph/memory", "G3,cf1 memory argument", "omit implicit memory or keep its number, flag or padding",
               memory)
    full = mod([body(b"".join(b"\xfc\x09" + u(i) for i in range(count))) for count in (254, 255)])
    reach = Module(full).report().rows
    assert len(reach[0].things) == 256 and reach[1].refused == "too_large"
    yield Case("limit/things", "G3", "off-by-one at 256 things, or encode listing number 128 wrongly", full,
               ("#1", "#0"))
    chain = mod([body(b"\x10" + u(i + 1)) for i in range(255)] + [body()], exports=[exp("c", 0), exp("b", 1)])
    yield Case("limit/chain", "G3", "bound call depth instead of distinct things", chain)
    # Empty function = 22 bytes, NOP = 2. For the odd size add 13:
    # memory.size + ref (4), memory description (9).
    exact = body(b"\1" * ((2097152 - 22) // 2))
    extra = body(b"\1" * ((2097153 - 22 - 13) // 2) + b"\x3f\0")
    yield Case("limit/listing", "G3", "reject 2,097,152 B or take 2,097,153 B",
               mod([exact, extra], memories=[limits()]), ("#0", "#1"))


def cli() -> Iterator[Case]:
    raw = mod([body()] * 8, imports=[imp("f", b"\0")], tables=[table()],
              exports=[exp("#7", 1), exp("#x", 2), exp("f", 3), exp("alias", 3), exp("imported", 0),
                       exp("tab", 0, "b"), exp("#", 4), exp("七", 7), exp("#-1", 5), exp("8", 8)])
    for key, args, risk in [
        ("exported", (), "include an import or hidden body, repeat aliases or sort by name"),
        ("decimal", ("#7", "#007", "#1", "#6"), "use an export named #7, forbid leading zeros or hide an index"),
        ("hash-name", ("#x",), "parse any initial # as an index"),
        ("hash-alone", ("#",), "treat # without digits as an index"),
        ("hash-sign", ("#-1",), "treat a sign as decimal digits"),
        ("order", ("七", "f", "alias", "#3", "8", "#1"), "repeat one index or preserve argument order"),
        ("import", ("imported",), "accept imported function by name"),
        ("import-index", ("#0",), "accept imported function by index"),
        ("not-function", ("tab",), "select a table by name"),
        ("absent", ("#99999999999999999999999",), "accept an index past the last definition"),
        ("option", ("--other",), "treat a missing export after FILE as an option"),
    ]:
        yield Case("cli/" + key, "G6", risk, raw, args)
    yield Case("cli/option-export", "G6", "fail to select a real export that looks like an option",
               mod([body()], exports=[exp("--other", 0)]), ("--other",))
    controls = mod([body()], exports=[exp("A\0\n\x1fλ\x7f\x80\x85\x9f\xa0Z", 0)])
    yield Case("cli/control-plain", "G6", "drop or retain C0, DEL or C1 rather than one space apiece",
               controls, plain=True)
    yield Case("cli/control-json", "G6,J4", "alter the same control characters in the JSON name", controls)
    yield Case("cli/plain", "G6", "print a chosen alias instead of the minimum, or lose the unnamed fallback",
               raw, ("#6", "f", "#7"), True)
    yield Case("cli/refused-plain", "G6", "put row failures on stderr, use wrong spacing or lose success rows",
               mod([body(), body(b"\xff"), b"\0"]), ("#2", "#1", "#0"), True)
    yield Case("cli/failure-plain", "G6", "print failure to stdout, omit a diagnostic or print more than a line",
               raw, ("no-such",), True)
    yield Case("cli/no-file", "G6", "omit usage cause or accept missing FILE", None)
    yield Case("cli/option-file", "G6", "open an option as FILE", None, ("--other",))
    yield Case("cli/unreadable", "G6", "classify absent FILE as usage or a transport error", None, ("missing.wasm",))
    yield Case("cli/duplicate-export", "G2,G6", "validate export uniqueness or report only one exported index",
               mod([body(), body()], exports=[exp("same", 1), exp("same", 0), exp("same", 0)]))
    for plain in (False, True):
        yield Case("cli/full-" + ("plain" if plain else "json"), "G6,API CLI", "return success after a write error",
                   mod([body()]), plain=plain, write_error=True)
    yield Case("cli/no-exports", "G6", "include unexported definitions", mod([body()], exports=[]))
    yield Case("cli/plain-empty", "G6", "print a blank line for zero rows", MAGIC, plain=True)
    yield Case("cli/names", "G2,G6", "select empty, overlong, first, UTF-16-lowest or argument name",
               mod([body()] * 6, exports=[exp("", 0), exp("a" * 257, 0), exp("b", 0), exp("é" * 128, 1),
                                          exp("é" * 128 + "e", 2), exp("\U00010000", 3), exp("\ue000", 3),
                                          exp("", 4)]), ("#5", "#3", "#1", "#2", "#0", "#4"))
    yield Case("cli/canonical", "G6,J1–4", "output noncanonical escapes, ASCII-only text, extra space or missing LF",
               mod([body()], exports=[exp('"/\\\x00\x01\b\f\n\r\t\x1f\x7f\u2028\u2029λ😀', 0)]))
    yield Case("module/complete", "G2,G6", "lose zeros, imported special functions, start or a data segment mode",
               mod([body()] * 2, imports=[imp("m", limits()), imp("f", b"\0")], start=0,
                   exports=[exp("__wasm_call_ctors", 0), exp("__wasm_apply_data_relocs", 1), exp("_initialize", 2)],
                   segments=[data(b"abc"), data(b"", 0), data(b"xyz", 50, 0)]))
    yield Case("module/absent", "G2,G6", "report null, empty, or a nonfunction special name",
               mod([body()], memories=[limits()], exports=[exp("_initialize", 0, "m"), exp("abc", 0)]))
    for n in (1024, 1025):
        parts = [data(b"")] * 511 + [data(b"a" * (10 if n == 1024 else 100))]
        yield Case(f"module/segments-{n}", "G2", "count segments instead of characters, truncate, or drop the total",
                   mod(segments=parts))


def ranking() -> Iterator[Case]:
    few = mod([body(), body(), body(b"\x01")])
    yield Case("near/empty", "G5", "invent a match in an empty catalog", few, entries=())
    yield Case("near/none", "G5", "keep an entry with no pair", few,
               entries=(Entry("alien", mod([body(b"\0")]), ("r0",)),))
    shifted = mod([body(b"\x01"), body(), body()], imports=[imp("f", b"\0")],
                  exports=[exp("_initialize", 2)], start=1, segments=[data(b"123")])
    yield Case("near/order", "G4,G5", "duplicate common bytes, count derived or module fields per pair, reverse ties",
               few, entries=(Entry("z", few, ("0", "1")), Entry("p", shifted, ("1", "2", "3")),
                             Entry("a", few, ("r0", "r1")), Entry("q", shifted, ("_initialize",)),
                             Entry("y", few, ("2",)), Entry("x", few, ("1", "2"))))
    # Greatest byte count beats both more listings and fewer substitutions.
    large = mod([body(), body(b"\x01"), body(b"\x01" * 17)])
    moved = mod([body(b"\x01" * 17)], start=0, segments=[data(b"1")])
    yield Case("near/bytes", "G5", "rank by count of matches instead of total distinct listing bytes", large,
               entries=(Entry("two", large, ("0", "1")), Entry("big", moved, ("0",))))
    both = mod([body(), body(), body()], exports=[exp("low", 0), exp("high", 2), exp("alias", 2)])
    yield Case("near/minimum", "G5", "use first or one best pair rather than minimum per proven function",
               both, entries=(Entry("x", both, ("0", "1", "2")), Entry("y", both, ("high",))))
    def reached(k: int) -> bytes:
        i = u(k)
        code = b"".join(op + i for op in (b"\x14", b"\x25", b"\x3f", b"\x23", b"\x08", b"\xfc\x09", b"\xfc\x0d"))
        return mod([body()] * k + [body(code)], types=[EMPTY] * 2, functions=[k] * (1 + k),
                   tables=[table()] * 2, memories=[limits()] * 2, globals_=[glob()] * 2, tags=[b"\0" + i] * 2,
                   imports=[imp("f", b"\0")] * k, exports=[exp("root", k * 2), exp("__wasm_call_ctors", k * 2),
                       exp("__wasm_apply_data_relocs", k * 2), exp("_initialize", k * 2)],
                   segments=[data(b"a")] * (1 + k), start=2 * k)
    yield Case("near/every-number", "G2,G4,G5", "omit or misname an index, reorder numbers, reverse build sides",
               reached(0), entries=(Entry("all", reached(1), ("root",)),))
    yield Case("near/only-derived", "G4,G5", "omit changed defined index when function index did not move",
               mod([body(), body()], exports=[exp("r", 1)]), entries=(Entry("a", mod([body()],
                   imports=[imp("f", b"\0")], exports=[exp("r", 1)]), ("r",)),))


def cases() -> Iterator[Case]:
    yield from graph()
    yield from ranking()
    yield from instructions()
    yield from sections()
    yield from refusal_scope()
    yield from several_faults()
    yield from omissions()
    yield from cli()
