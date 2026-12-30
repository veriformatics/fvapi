# `cf1`: a WebAssembly function's code as a fingerprint

Agent-read. Contract: `docs/contracts/U5-lookup.md` part G; reviewed form: `FvapiSpec/Code.lean`; vectors: `docs/code-cf1/vectors.json`. Frozen: another rule = another tag. Source of the binary format: WebAssembly Core 3.0 ch. 5 (`§` below) + the threads + legacy exceptions proposals.

`cf1:` + lowercase hex of SHA-256 over the function's listing. Two functions with one fingerprint = the same code but for the numbers that the two modules give to their things (`Same`, claim of domain `Code`), SHA-256 collisions aside. A routing key: it says nothing of a proof, of behaviour or of what the listing leaves out (last section).

## Things + their numbers

- Thing = (kind, index) of one module. Kinds with their index spaces (§ 2.5.1; imports first, in the file's order, then the module's own): function, type, table, memory, global, tag, data segment, element segment. Two indices = two things, however alike.
- The function that is asked for = number 0. The things are described in the order of their numbers 0, 1, 2, …; a description names things; one without a number gets the next one there, read front to back. The end: every thing with a number is described.

## Listing

`63 66 31 00` (`cf1`, 0), then each thing's description, number 0 first. A description = its pieces one after another, then `02`:

- `00 b` = the byte b
- `01 N` = the thing with the number N, N in shortest LEB128 (unsigned)

Descriptions; `text` = a count of bytes in shortest LEB128, then those bytes; `origin` = `00` for the module's own, else `01 text text` = the import's module name + its field name, as in the file; `→` = a thing; all else = byte pieces:

| Kind | Pieces |
|---|---|
| function | `01` origin →type; the module's own: then its code |
| type | `02` text (parameters) text (results), a byte a value type |
| table | `03` origin, element type, `01` for 64-bit indices, else `00` |
| memory | `04` origin, `01` for 64-bit addresses, else `00`, `01` if shared, else `00` |
| global | `05` origin, value type, `01` if variable, else `00` |
| tag | `06` origin →type |
| data segment | `07` |
| element segment | `08` |

Code = the function's entry in the code section behind its length (locals, then instructions, the last one `end`): every byte as it is, but

- an index of a thing → the thing in place of the bytes that spell it;
- a memory argument (§ 5.4.6) → its alignment as one byte (the flags modulo 64), then its memory as a thing — also where the file leaves the index out (flags < 64: memory 0) —, then the bytes of its offset. An alignment is below 16 (a valid one is 0–4): 16 + 32 in the flags announce forms that are left out (the order of an atomic, an array in place of a memory).

Labels, locals, constants, offsets, lanes, counts stay as the file spells them: another spelling of the same number = another fingerprint.

## What follows each opcode

`n` = a number (LEB128, at most 5 bytes) · a count or a length, here + in the file = a number below 2^32 · `c5 c10` = a constant of at most so many bytes · `4 8 16 1` = so many bytes · kind names = an index of that kind (LEB128, at most 5 bytes, below 2^32) · `block` = `40`, a value type or a type's index · `heap` = an abstract heap type or a type's index · `mem` = memory argument · `labels` = a count, so many labels + one · `types` = a count, so many value types · `catches` = a count, so many clauses: `00 | 01` tag label, `02 | 03` label. Value type = one byte of `69`–`74`, `7B`–`7F`; abstract heap type = `69`–`74`; a type's index in these places = a signed LEB128 of at most 5 bytes that is not negative, below 2^32.

| Opcodes (hex) | Behind them |
|---|---|
| `00 01 05 0A 0B 0F 19 1A 1B 45`–`C4 D1 D3 D4` | nothing |
| `02 03 04 06` | block |
| `07 08` | tag |
| `09 0C 0D 18 20 21 22 D5 D6` | n |
| `0E` | labels |
| `10 12 D2` | function |
| `11 13` | type, table |
| `14 15` | type |
| `1C` | types |
| `1F` | block, catches |
| `23 24` | global |
| `25 26` | table |
| `28`–`3E` | mem |
| `3F 40` | memory |
| `41` · `42` · `43` · `44` | c5 · c10 · 4 · 8 |
| `D0` | heap |

Behind `FC`, `FD`, `FE` a number (decimal below; it stays as the file spells it) tells the instruction:

| Group | Numbers | Behind them |
|---|---|---|
| `FC` | 0–7 | nothing |
| `FC` | 8 | data segment, memory |
| `FC` | 9 · 13 | data segment · element segment |
| `FC` | 10 · 11 | memory, memory · memory |
| `FC` | 12 · 14 · 15–17 | element segment, table · table, table · table |
| `FD` | 0–11, 92, 93 | mem |
| `FD` | 12, 13 · 21–34 · 84–91 | 16 · 1 · mem, 1 |
| `FD` | 14–20, 35–83, 94–275 without 154 162 165 166 175 176 178–180 187 194 197 198 207 208 210–212 226 238 | nothing |
| `FE` | 0–2, 16–78 · 3 | mem · 1 |

Any other opcode (the group `FB` = objects included) = no listing for a function that reaches it; in a constant expression: no fingerprints for the file.

## The file

`00 61 73 6D 01 00 00 00`, then sections (number, length, contents) to the end of the file: custom ones (0) anywhere, the others each once at most, in the order 1 2 3 4 5 13 6 7 8 9 12 10 11. Read: types (plain function types `60` alone), imports, functions, tables, memories, tags, globals, exports, start, code, data; element + data-count sections are passed over. A table of the module's own = its type, or `40 00`, its type, a constant expression. A constant expression = instructions up to the first `end`. As many code entries as functions of the module's own.

- Limits: flags `00 01 04 05` for tables, `00 01 03 04 05 07` for memories (1 = a maximum follows, 2 = shared, 4 = 64-bit).
- Codes: the version `01 00 00 00`; a section's number as above; what an import brings + an export names: `00` a function, `01` a table, `02` a memory, `03` a global, `04` a tag; a type's form `60`; a value type of one byte; the flags of limits; a global's `00 | 01`, a tag's `00`, the `00` behind a table's `40`; a data segment's `0` (memory 0, its place), `1`, `2` (a memory's index, its place). Another one where one of these stands (a type of two bytes: `63`, `64` with a heap type), or an instruction outside the table in a constant expression (the first value of a global or a table, a data segment's place) = no fingerprints for the file. In a body the same (a local's type, a block's, a catch's kind) = none for the functions that reach it.
- The reader takes what it needs, by the grammar, + follows the indices of functions, types, tables, memories, globals, tags; a data or element segment stays a number: whether the module has it is not asked.
- It validates no module. Not asked either: whether an import's names are UTF-8; what custom, element + data-count sections hold; how blocks nest (a body's last instruction is `end`); how many locals there are together; in a number that stays as bytes (`n`, `c5`, `c10`, offsets, limits) what its last byte's upper bits say; the byte behind `atomic.fence`; types of operands.

## None

- For the file: `malformed` (no module by the forms above) | `unsupported` (a code that this page does not list, wherever one stands outside the functions' bodies; no matter whether the format has it).
- For a function: `malformed` (its code or an index that it follows) | `unsupported` (an opcode, a type, a memory argument's flags or a catch's kind that this page does not list, in the code of any function reached) | `too_large` (more than 256 things, or a listing of more than 2,097,152 bytes).

## What a listing leaves out

Which functions an indirect call or a table holds; contents, sizes + places of data + element segments; initial values of globals; limits of tables + memories; what the host binds to an import; the code that runs at start; everything that the function does not reach. A changed constant, a moved data address among them, is another listing.
