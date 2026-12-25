"""E-A40 allocation-site census over compiled Lean C (`.lake/build/ir/**/*.c`).

Usage: alloc-census.py IR_DIR ROOT... [--externals] [--sites] [--dump] | --show NAME...
ROOT = a C function name (`lp_fvapi_Fvapi_Store_traverseFast`) or a prefix ending in `*`.
Reachability follows direct calls, closure references (`lean_alloc_closure((void*)(f)…)`) and
lazily initialized closed terms (`_init_` bodies of every `___closed__` read). Per reachable
function: allocation primitives by name; `--externals` lists callees defined outside IR_DIR
(Init/Std library + runtime: each needs its own charge model); `--sites` prints every allocation
line; `--dump` prints each allocating function's body; `--show` prints the named
functions' bodies without reference-count noise. Exit 2 when a root matches nothing.
"""

import re
import sys
from pathlib import Path

ALLOC = re.compile(
    r"\b(lean_alloc_ctor|lean_alloc_closure|lean_alloc_object|lean_alloc_small_object|"
    r"lean_mk_string\w*|lean_alloc_sarray|lean_alloc_array|lean_mk_empty_array_with_capacity|"
    r"lean_mk_empty_byte_array|lean_array_push|lean_byte_array_push|lean_string_push|"
    r"lean_string_append|lean_mk_array|lean_copy_\w+|lean_cstr_to_nat|lean_big_\w+|"
    r"lean_nat_big_\w+|lean_box_uint64|lean_box_usize|lean_box_float|lean_box_uint32|"
    r"lean_string_data|lean_io_\w+|lean_array_mk|lean_list_to_array|lean_array_to_list\w*|"
    r"lean_mk_thunk|lean_task_\w+)\s*\(")
DEF = re.compile(r"^(?:LEAN_EXPORT |static )?[a-z_0-9]+\*? ?\*?\s*(\w+)\(.*\)\{\s*$")
CALL = re.compile(r"\b((?:lp|l|lean|_init)_\w+)\s*\(")
REF = re.compile(r"\(void\*\)\((\w+)\)|\b(\w+___closed__\d+)\b")
STRING = re.compile(r'"(?:[^"\\]|\\.)*"')


def parse(ir: Path) -> dict[str, tuple[str, list[str]]]:
    functions: dict[str, tuple[str, list[str]]] = {}
    for path in sorted(ir.rglob("*.c")):
        lines = path.read_text(errors="replace").split("\n")
        i = 0
        while i < len(lines):
            m = DEF.match(lines[i])
            if not m:
                i += 1
                continue
            # Blocks of if/else sit at column 0 too: the body ends where brace depth returns to 0
            # (string literals stripped first; the printer's literals hold braces).
            name, body, depth = m[1], [], 1
            i += 1
            while i < len(lines) and depth > 0:
                code = STRING.sub('""', lines[i])
                depth += code.count("{") - code.count("}")
                body.append(lines[i])
                i += 1
            functions[name] = (str(path.relative_to(ir)), body)
    return functions


def main() -> int:
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    flags = {a for a in sys.argv[1:] if a.startswith("--")}
    ir, roots = Path(args[0]), args[1:]
    functions = parse(ir)
    if "--show" in flags:
        noise = re.compile(r"^(lean_dec|lean_inc|lean_ctor_set_tag|[a-z_0-9]+\*? v\w+(; [a-z_0-9]+\*? v\w+)*;|\{|\}|_start:)")
        for root in roots:
            for line in functions.get(root, ("", [f"alloc-census: no function {root}"]))[1]:
                if not noise.match(line.strip()):
                    print(re.sub(r"lp_fvapi_(Fvapi_Store_|Fvapi_Json_)?", "", line.strip()))
        return 0
    start: list[str] = []
    for root in roots:
        hits = [n for n in functions if (n.startswith(root[:-1]) if root.endswith("*")
                                         else n == root)]
        if not hits:
            print(f"alloc-census: no function matches {root}")
            return 2
        start += hits
    seen, stack, externals = set(start), list(start), {}
    while stack:
        name = stack.pop()
        for line in functions[name][1]:
            targets = [c for c in CALL.findall(line)]
            for a, b in REF.findall(line):
                targets += [t for t in (a, b) if t]
            for t in targets:
                for cand in (t, "_init_" + t):
                    if cand in functions and cand not in seen:
                        seen.add(cand)
                        stack.append(cand)
                if t not in functions and "___closed__" not in t and \
                        not t.startswith("_init_") and not ALLOC.match(t + "("):
                    externals.setdefault(t, set()).add(name)
    total: dict[str, int] = {}
    rows = []
    for name in sorted(seen, key=lambda n: (functions[n][0], n)):
        counts: dict[str, int] = {}
        for line in functions[name][1]:
            for prim in ALLOC.findall(line):
                counts[prim] = counts.get(prim, 0) + 1
                total[prim] = total.get(prim, 0) + 1
                if "--sites" in flags:
                    print(f"  site {name}: {line.strip()}")
        if counts:
            rows.append((functions[name][0], name, counts))
    for path, name, counts in rows:
        detail = " ".join(f"{k}={v}" for k, v in sorted(counts.items()))
        print(f"{path} {name} {detail}")
        if "--dump" in flags:
            print("\n".join(functions[name][1]))
    print(f"reachable functions: {len(seen)}; with allocation sites: {len(rows)}")
    print("totals: " + " ".join(f"{k}={v}" for k, v in sorted(total.items())))
    if "--externals" in flags:
        lean_rt = sorted(t for t in externals if t.startswith("lean_"))
        library = sorted(t for t in externals if not t.startswith("lean_"))
        print(f"external library functions ({len(library)}):")
        for t in library:
            print(f"  {t}  <- {len(externals[t])} caller(s)")
        print(f"runtime calls ({len(lean_rt)}): " + " ".join(lean_rt))
    return 0


if __name__ == "__main__":
    sys.exit(main())
