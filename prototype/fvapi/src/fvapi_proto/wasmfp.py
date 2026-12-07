"""PROTOTYPE code fingerprint `cf0` of a WebAssembly function: SHA-256 over its signature, locals and
body with every numbering erased that a rebuild of the same source moves — a called function becomes
its own fingerprint (an import: module + name + signature), a type index its signature, a global its
import name or value type. Two builds give one fingerprint iff the function and every function it
calls hold the same code modulo that numbering. Routing key only: it proves nothing (a proof about
another build never answers a lookup); data addresses, table contents + data bytes are not covered.
Subset: MVP + sign-extension, saturating conversions, bulk memory, tail calls; anything else
(SIMD, GC, exceptions, threads) = Unsupported, that function gets no fingerprint."""

import hashlib

VALTYPES = {0x7F, 0x7E, 0x7D, 0x7C, 0x7B, 0x70, 0x6F}
PLAIN = {0x00, 0x01, 0x05, 0x0F, 0x1A, 0x1B, 0xD1} | set(range(0x45, 0xC5))
LOADER_EXPORTS = ("__wasm_call_ctors", "__wasm_apply_data_relocs")


class Unsupported(ValueError):
    pass


class Reader:
    def __init__(self, data, at=0):
        self.b, self.i = data, at

    def byte(self):
        if self.i >= len(self.b):
            raise Unsupported("truncated module")
        self.i += 1
        return self.b[self.i - 1]

    def u(self):
        value = shift = 0
        while True:
            x = self.byte()
            value |= (x & 0x7F) << shift
            shift += 7
            if x < 0x80:
                return value

    def s(self):
        value = shift = 0
        while True:
            x = self.byte()
            value |= (x & 0x7F) << shift
            shift += 7
            if x < 0x80:
                return value - (1 << shift) if x & 0x40 else value

    def take(self, n):
        if self.i + n > len(self.b):
            raise Unsupported("truncated module")
        self.i += n
        return bytes(self.b[self.i - n:self.i])

    def name(self):
        return self.take(self.u())

    def valtypes(self):
        result = self.take(self.u())
        if not set(result) <= VALTYPES:
            raise Unsupported("value type outside the subset")
        return result

    def limits(self):
        flags = self.u()
        self.u()
        if flags & 1:
            self.u()


def walk(r, out):
    """One expression up to its closing `end`: raw bytes, with ('call' | 'type' | 'global', index)
    in place of each function, type and global index."""
    depth, mark = 0, r.i

    def cut(kind, value, at):
        nonlocal mark
        out.append(bytes(r.b[mark:at]))
        out.append((kind, value))
        mark = r.i

    while True:
        op = r.byte()
        if op in (0x02, 0x03, 0x04):
            at = r.i
            if 0x40 <= r.b[r.i] < 0x80:
                r.i += 1
            else:
                cut("type", r.s(), at)
            depth += 1
        elif op == 0x0B:
            if depth == 0:
                break
            depth -= 1
        elif op in (0x0C, 0x0D, 0x20, 0x21, 0x22, 0x25, 0x26, 0x3F, 0x40):
            r.u()
        elif op == 0x0E:
            for _ in range(r.u() + 1):
                r.u()
        elif op in (0x10, 0x12, 0xD2):
            at = r.i
            cut("call", r.u(), at)
        elif op in (0x11, 0x13):
            at = r.i
            cut("type", r.u(), at)
            r.u()
        elif op == 0x1C:
            r.valtypes()
        elif op in (0x23, 0x24):
            at = r.i
            cut("global", r.u(), at)
        elif 0x28 <= op <= 0x3E:
            if r.u() & 0x40:
                r.u()
            r.u()
        elif op in (0x41, 0x42):
            r.s()
        elif op == 0x43:
            r.take(4)
        elif op == 0x44:
            r.take(8)
        elif op == 0xD0:
            r.byte()
        elif op == 0xFC:
            sub = r.u()
            if sub > 17:
                raise Unsupported(f"opcode 0xfc {sub}")
            for _ in range(0 if sub <= 7 else 2 if sub in (8, 10, 12, 14) else 1):
                r.u()
        elif op not in PLAIN:
            raise Unsupported(f"opcode 0x{op:02x}")
    out.append(bytes(r.b[mark:r.i]))


class Module:
    def __init__(self, data):
        if data[:8] != b"\0asm\x01\0\0\0":
            raise Unsupported("not a WebAssembly 1 binary module")
        self.data = data
        self.types, self.imports, self.import_globals, self.func_types = [], [], [], []
        self.globals, self.exports, self.bodies, self.data_sizes = [], {}, [], []
        r = Reader(data, 8)
        while r.i < len(data):
            section, size = r.byte(), r.u()
            end = r.i + size
            getattr(self, f"section_{section}", lambda _r: None)(r)
            r.i = end

    def section_1(self, r):
        for _ in range(r.u()):
            if r.byte() != 0x60:
                raise Unsupported("type form outside the subset")
            self.types.append((r.valtypes(), r.valtypes()))

    def section_2(self, r):
        for _ in range(r.u()):
            module, name, kind = r.name(), r.name(), r.byte()
            if kind == 0:
                self.imports.append((module, name, r.u()))
            elif kind == 1:
                r.byte()
                r.limits()
            elif kind == 2:
                r.limits()
            elif kind == 3:
                self.import_globals.append((module, name, r.take(2)))
            else:
                raise Unsupported("import kind outside the subset")

    def section_3(self, r):
        self.func_types = [r.u() for _ in range(r.u())]

    def section_6(self, r):
        for _ in range(r.u()):
            self.globals.append(r.take(2))
            walk(r, [])

    def section_7(self, r):
        for _ in range(r.u()):
            name, kind, index = r.name().decode(), r.byte(), r.u()
            if kind == 0:
                self.exports[name] = index

    def section_10(self, r):
        for _ in range(r.u()):
            size = r.u()
            self.bodies.append(r.i)
            r.i += size

    def section_11(self, r):
        for _ in range(r.u()):
            flag = r.u()
            if flag == 2:
                r.u()
            if flag in (0, 2):
                walk(r, [])
            size = r.u()
            self.data_sizes.append(size)
            r.i += size

    def signature(self, type_index):
        if not 0 <= type_index < len(self.types):
            raise Unsupported("type index out of range")
        params, results = self.types[type_index]
        return bytes([len(params)]) + params + bytes([len(results)]) + results

    def type_of(self, func):
        n = len(self.imports)
        return self.imports[func][2] if func < n else self.func_types[func - n]

    def tokens(self, func):
        r = Reader(self.data, self.bodies[func - len(self.imports)])
        out, start = [], r.i
        for _ in range(r.u()):
            r.u()
            if r.byte() not in VALTYPES:
                raise Unsupported("local type outside the subset")
        out.append(bytes(self.data[start:r.i]))
        walk(r, out)
        return out

    def closure(self, func):
        """`func` + every defined function it reaches, in first-call order; the imports it calls."""
        n, order, called = len(self.imports), [], []
        todo = [func]
        while todo:
            f = todo.pop(0)
            if f in order:
                continue
            order.append(f)
            for token in self.tokens(f):
                if isinstance(token, tuple) and token[0] == "call":
                    if token[1] < n:
                        if token[1] not in called:
                            called.append(token[1])
                    elif token[1] not in order:
                        todo.append(token[1])
        return order, called

    def fingerprint(self, func, memo, stack=()):
        """(digest, clean): clean = no recursion marker below, so the digest is memoised."""
        n = len(self.imports)
        if func < n:
            module, name, type_index = self.imports[func]
            return b"I" + module + b"\0" + name + b"\0" + self.signature(type_index), True
        if func in memo:
            return memo[func], True
        if func in stack:
            return b"R%d" % (len(stack) - stack.index(func)), False
        if not 0 <= func - n < len(self.bodies):
            raise Unsupported("function index out of range")
        h, clean = hashlib.sha256(b"cf0\0" + self.signature(self.type_of(func))), True
        for token in self.tokens(func):
            if isinstance(token, bytes):
                part = b"B" + token
            elif token[0] == "call":
                digest, ok = self.fingerprint(token[1], memo, stack + (func,))
                clean, part = clean and ok, b"C" + digest
            elif token[0] == "type":
                part = b"T" + self.signature(token[1])
            else:
                g, m = token[1], len(self.import_globals)
                if g < m:
                    part = b"GI" + self.import_globals[g][0] + b"\0" + self.import_globals[g][1] + b"\0" + self.import_globals[g][2]
                elif g - m < len(self.globals):
                    part = b"GD" + self.globals[g - m]
                else:
                    raise Unsupported("global index out of range")
            h.update(len(part).to_bytes(4, "little") + part)
        if clean:
            memo[func] = h.digest()
        return h.digest(), clean


def fingerprints(data, names=None):
    """{export name: "cf0:<hex>"} for the function exports (`names`: these alone) + the skipped ones."""
    module, memo, result, skipped = Module(data), {}, {}, {}
    for name, index in sorted(module.exports.items()):
        if names is not None and name not in names:
            continue
        try:
            result[name] = "cf0:" + module.fingerprint(index, memo)[0].hex()
        except (Unsupported, IndexError, RecursionError) as exc:
            skipped[name] = str(exc) or type(exc).__name__
    return result, skipped


def facts(data, export):
    """The numbering of one build that a proof about `export` can mention."""
    module = Module(data)
    order, called = module.closure(module.exports[export])
    n = len(module.imports)
    return {"function": export,
            "closure": [{"index": f, "defined_index": f - n, "type_index": module.type_of(f)} for f in order],
            "imports_called": [{"module": module.imports[f][0].decode(), "name": module.imports[f][1].decode(), "index": f} for f in called],
            "imported_functions": n, "data_segments": module.data_sizes,
            "loader_exports": {k: module.exports[k] for k in LOADER_EXPORTS if k in module.exports}}


def changes(old, new):
    """What differs between the proven build's numbering (`old`) and the caller's (`new`)."""
    lines = []

    def differ(label, a, b):
        lines.append(f"{label}: {a} → {b}" if a != b else f"{label}: {a} (same)")

    for k, (a, b) in enumerate(zip(old["closure"], new["closure"])):
        who = old["function"] if k == 0 else f"called function #{k}"
        differ(f"{who}, function index", a["index"], b["index"])
        differ(f"{who}, defined-function index", a["defined_index"], b["defined_index"])
        differ(f"{who}, type index", a["type_index"], b["type_index"])
    for a, b in zip(old["imports_called"], new["imports_called"]):
        differ(f"import {a['module']}.{a['name']}, function index", a["index"], b["index"])
    differ("imported functions (first defined function index)", old["imported_functions"], new["imported_functions"])
    for name in LOADER_EXPORTS:
        if name in old["loader_exports"] or name in new["loader_exports"]:
            differ(f"export {name}, function index", old["loader_exports"].get(name), new["loader_exports"].get(name))
    differ("data segments (bytes)", old["data_segments"], new["data_segments"])
    return lines
