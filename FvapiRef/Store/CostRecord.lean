import FvapiRef.Store.CostGraph

/-! E-A40 slice 2a (record seam): charge of a record read past the digest — `Json.print`,
`GenericValue`, `decodePayload` + `PayloadAdmissible`, `decodeRecord`, `valueEdges` — site by site
from `.lake/build/ir/Fvapi/{Json/Print,Store/Codec,Store/Schema,Store/Payloads,Store/Objects}.c`
with Lean 4.35's runtime rules. -/

namespace Fvapi.Store.Cost

open Fvapi.Json

/-- `pushChar c` (Print.c): the seven short escapes and the `\u00xx` controls push bytes in place;
every other scalar goes through `String.utf8EncodeCharFast`, a fresh `List UInt8` of its UTF-8
bytes folded into the buffer: one cell per byte. -/
def pushCharCells (c : Char) : Nat :=
  if c = '"' ∨ c = '\\' ∨ c.val = 0x08 ∨ c.val = 0x0C ∨ c = '\n' ∨ c = '\r' ∨ c = '\t' ∨
      c.val < 0x20 ∨ c.val = 0x7F then 0
  else c.utf8Size

/-- Cells `pushStr` allocates for `s`. -/
def strCells (s : String) : Nat := (s.toList.map pushCharCells).sum

/-- `pushInt n` (Print.c): `Nat.toDigits 10 n.natAbs` = one `Char` cell per digit, + one libc
limb temporary when the magnitude is GMP-backed (> 2^31 - 1). `lean_nat_abs` of a negative `n`
is `lean_int_neg`: −2^31 negates out of the scalar range (`lean_big_int64_to_int` = `ofNatCharge`'s
`mpz(uint64)` + `mpz_object`), a big `n` gets a negated copy (`mpz_object` + 2 limbs). -/
def printIntCharge (n : Int) : Charge :=
  times (Nat.toDigits 10 n.natAbs).length cell +
    (if n.natAbs ≤ 2147483647 then {} else libc 8) +
    if n < -2147483648 then ⟨1, 2, 40⟩
    else if n = -2147483648 then ofNatCharge 2147483648 else {}

mutual
/-- Charges of `printTo` beyond the buffer's growth. -/
def printExtra : Value → Charge
  | .null | .bool _ => {}
  | .int n => printIntCharge n
  | .str s => times (strCells s) cell
  | .arr xs => printListExtra xs
  | .obj ms => printMembersExtra ms
def printListExtra : List Value → Charge
  | [] => {}
  | v :: vs => printExtra v + printListExtra vs
def printMembersExtra : List (String × Value) → Charge
  | [] => {}
  | (k, v) :: ms => times (strCells k) cell + printExtra v + printMembersExtra ms
end

/-- `print v` = `printTo .empty v`: the buffer grown by pushes, plus `printExtra`. -/
def printCharge (v : Value) : Charge := bufferCharge (print v).size + printExtra v

/-- `n` `lean_array_push`es onto an object-array accumulator. -/
def arrayPushes (acc : Acc) : Nat → Charge × Acc
  | 0 => ({}, acc)
  | k + 1 =>
    let (first, mid) := arrayPush acc
    let (rest, last) := arrayPushes mid k
    (first + rest, last)

/-- `stringList xs` (`filterMapTR`, Payloads.c): the hits pushed onto the shared `#[]`, then
`lean_array_to_list` (one cell each). -/
def stringListCharge (xs : List Value) : Charge :=
  let k := (stringList xs).length
  (arrayPushes emptyAcc k).1 + times k cell

/-- `List.instDecidablePairwise` over `n` elements: one partial application (`R hd`, 1 fixed) per
element. -/
def pairwiseCharge (n : Nat) : Charge := times n (closure 1)

/-- `kindOfName s` (`find?`, Schema.c): the hit's `some`. -/
def kindOfNameCharge (s : String) : Charge := if (kindOfName s).isSome then box1 else {}

/-- `instDecidableGenericValue` (Codec.c): `print v`, the runtime's buffer comparison (no
allocation), then — once the bytes match — the envelope schema, then `requires`' lookup + string
list + `Pairwise`. -/
def genericValueCharge (bytes : Bytes) (v : Value) : Charge :=
  printCharge v +
    if bytes ≠ print v then {} else
      denotesCharge (envelopeSchema .object) v +
        if ¬ Denotes (envelopeSchema .object) v then {} else
          memberCharge v "requires" + stringListCharge (arrayAt v "requires") +
            pairwiseCharge (stringList (arrayAt v "requires")).length

/-! `PayloadLocal` (Payloads.c `payloadLocalDecidable` + helpers): branchy, loop-free arms whose
only allocations are lookups (`member`, `textAt`, `numberAt`, `arrayAt`, `field`, `present`: the
`find?` hit's `some`, rebuilt in place; a miss allocates nothing) and a few closures, plus list
scans. Each arm is bounded by the sum over its compiled sites (every lookup counted as a hit, each
site at most once per call); each scan by its per-element sites × the list length. -/

/-- `n` lookups, each charged as a hit. -/
def lookups (n : Nat) : Charge := times n box1

/-- `lean_nat_pow b e` (object.cpp): `mpz::of_size_t(b).pow(e)` then `mpz_to_nat`: GMP
temporaries even for a scalar result: 4 libc calls; for the powers of 128, 40 | 48 B at the
exponents 1 | 2, 72 B from 3 to 8 (`HeadLocal`'s largest): 72 B charged. -/
def powCharge : Charge := ⟨0, 4, 72⟩

/-- `HeadLocal` (`instDecidableHeadLocal`): 4 lookups in the empty disjunct, 5 in the other (the
compiler shares none across the join point), and both powers. -/
def headLocalCharge : Charge := lookups 9 + powCharge + powCharge

/-- `TypedFormat`: `format` + `version`. -/
def typedFormatCharge : Charge := lookups 2

/-- `KeysNonempty`: up to three `present`s. -/
def keysCharge : Charge := lookups 3

/-- `TargetsLocal v`: `targets`, then `Pairwise` over every pair: per pair 8 lookups + the two
4-cell `LexStrings` lists. -/
def targetsLocalCharge (v : Value) : Charge :=
  let n := (arrayAt v "targets").length
  lookups 1 + pairwiseCharge n + times (n * (n - 1) / 2) (lookups 8 + times 8 cell)

/-- `ChildrenLocal v` (`childrenLocalDecidable`): `children`, 3 lookups per child (`∀`), the
`Nat` equality closure, `head?`'s `some` (rebuilt) + its lookup, `first` + a `some`, `getLast?`'s
`some` (rebuilt) + its lookup, `last` + a `some`, one partial application per `Option` equality,
then 2 lookups per adjacent pair. -/
def childrenLocalCharge (v : Value) : Charge :=
  let n := (arrayAt v "children").length
  lookups 1 + times n (lookups 3) + closure 0 + box1 + lookups 2 + box1 + box1 + lookups 2 +
    box1 + closure 1 + closure 1 + times (n - 1) (lookups 2)

/-- `PackingLocal v` (`packingLocalDecidable`, `edgesPackedDecidable`): `blocks`, `level` in the
capacity, the kind, the full size + the leaf test, `stream` + its `name`, `children` twice; both
powers; `dropLast` above a leaf (an array of `n` + a cell each); a closure + 2 lookups per child for
the kinds, a closure + 1 lookup for the blocks. -/
def packingLocalCharge (v : Value) : Charge :=
  let n := (arrayAt v "children").length
  lookups 9 + powCharge + powCharge + heap 24 + times n ⟨0, 0, 8⟩ + times n cell + closure 1 +
    closure 1 + times n (lookups 3)

/-- `List.zipIdxTR` (Init) over `n` elements: `toArray`, the fold's `(n, acc)` pair (rebuilt in
place after the first), and per element its `(a, i)` pair + cell. -/
def zipIdxCharge (n : Nat) : Charge :=
  heap (24 + 8 * n) + (if n = 0 then {} else pair) + times n (pair + cell)

/-- `AuthorityOrdinals v`: the closure over `v`, `items`, `zipIdxTR`, 2 lookups per item. -/
def authorityOrdinalsCharge (v : Value) : Charge :=
  let n := (arrayAt v "items").length
  closure 1 + lookups 1 + zipIdxCharge n + times n (lookups 2)

/-- `refSchema k` (Schema.c), per call: `literal (kindName k)` (`Scalar.literal` + `Schema.scalar`),
`required`'s `(name, true, schema)` (two pairs), the field-list cell, `Schema.record`. -/
def refSchemaCharge : Charge := box1 + box1 + pair + pair + cell + box1

/-- `List.nodupDecidable` over `n` names (the caller's equality closure apart): one closure with
1 fixed + one with 2 fixed per name. -/
def nodupCharge (n : Nat) : Charge := closure 1 + times n (closure 2)

/-- `PayloadLocal kind v`, bounded per arm (see the section note). -/
def payloadLocalCharge (kind : Kind) (v : Value) : Charge :=
  match kind with
  | .entryRevision => targetsLocalCharge v + lookups 3
  | .rowOrigin => lookups 12
  | .rowRevision => lookups 7 + headLocalCharge
  | .rowAttempt => lookups 5
  | .requestContent => lookups 6
  | .requestRecord => lookups 5
  | .answer => lookups 8
  | .verificationProfile => lookups 10
  | .challenge => lookups 3
  | .evidence =>
    let n := (arrayAt v "kernels").length
    lookups 9 + closure 0 + lookups 1 + times n (cell + box1) + nodupCharge n + closure 1 +
      times n (lookups 2)
  | .admissionReceipt => lookups 6 + targetsLocalCharge (field v "binding") + headLocalCharge
  | .deliveryReceipt => {}
  | .segment =>
    let items := arrayAt v "items"
    let name := textAt (field v "stream") "name"
    lookups 6 +
      if name = "authority" then
        closure 1 + scanAll (fun item => denotesCharge effectSchema item + lookups 2) items +
          authorityOrdinalsCharge v
      else
        closure 1 + match SegmentKind name with
          | some k => refSchemaCharge + closure 1 + lookups 1 +
            scanAll (fun item => denotesCharge (refSchema k) item) items
          | none => {}
  | .historyNode =>
    let n := (arrayAt v "children").length
    lookups 3 + times n (cell + box1) + lookups 1 + times n (cell + box1) + lookups 2 +
      childrenLocalCharge v + packingLocalCharge v
  | .indexChunk => lookups 7 + headLocalCharge
  | .indexCheckpoint => lookups 5 + headLocalCharge + headLocalCharge
  | .generation =>
    closure 1 + closure 1 + lookups 2 + times 4 (lookups 3 + headLocalCharge) +
      times 9 (lookups 7) + lookups 5 + closure 3 + times 9 (lookups 6)
where
  /-- A `∀ x ∈ l` scan charged as if it visits every element. -/
  scanAll (f : Value → Charge) : List Value → Charge
    | [] => {}
    | x :: xs => f x + scanAll f xs

/-- `PayloadAdmissible kind v`: the payload schema, then (once it holds) the local rule. -/
def payloadAdmissibleCharge (kind : Kind) (v : Value) : Charge :=
  denotesCharge (payloadSchema kind) v +
    if Denotes (payloadSchema kind) v then payloadLocalCharge kind v else {}

/-- `decodePayload expected v` (Codec.c): each declaration lookup; an unsupported declaration
returns three fresh cells (the declaration, `unsupported`, `error`) — the version and feature
ones rebuild `kindOfName`'s fresh `some` in place (two); a kind mismatch or an inadmissible
payload returns a closed constant; success rebuilds the `some` as the `ok`. -/
def decodePayloadCharge (payload : Kind → Value → Charge) (expected : Kind) (v : Value) :
    Charge :=
  memberCharge v "format" +
  if textAt v "format" ≠ "fvapi.store.v1" then times 3 box1 else
  memberCharge v "kind" + kindOfNameCharge (textAt v "kind") +
  match kindOfName (textAt v "kind") with
  | none => times 3 box1
  | some kind =>
    memberCharge v "version" +
    if numberAt v "version" ≠ 1 then times 2 box1 else
    memberCharge v "requires" + stringListCharge (arrayAt v "requires") +
    match stringList (arrayAt v "requires") with
    | _ :: _ => times 2 box1
    | [] =>
      if kind ≠ expected then {} else
        memberCharge v "payload" + payload expected (field v "payload")

/-- `decodeRecord expected bytes` (Codec.c): `Json.decode`, then
`GenericValue` and `decodePayload`; every failure is a closed constant. -/
def decodeRecordCharge (payload : Kind → Value → Charge) (expected : Kind) (bytes : Bytes) :
    Charge :=
  decodeCharge bytes +
    match Fvapi.Json.decode bytes with
    | .error _ => {}
    | .ok value =>
      genericValueCharge bytes value +
        if GenericValue bytes value then decodePayloadCharge payload expected value else {}

/-- `readObject sha256 ref source` (Codec.c): validity, the size, the digest, then per
space. A blob's `ObjectValue.blob` reuses the reference cell (caller-held in the DFS: charged), its
`ok` the source cell unless the caller still holds the source (`held`: the DFS miss path keeps it
for `push`). A record frees the source cell, builds `ObjectValue.record` (kind byte) and reuses
`decodeRecord`'s fresh `ok`; a failed decode passes a fresh error (`unsupported`) on in place and
re-wraps a closed one (`corrupt`). Earlier failures return closed constants, an IO failure its
cells. -/
def readObjectCharge (payload : Kind → Value → Charge) (ref : ObjectRef) (source : SourceRead)
    (held : Bool) : Charge :=
  refValidCharge ref +
    if ¬ ref.Valid then {} else
    match source with
    | .io .. => ctor 3 + box1
    | .bytes bytes =>
      if bytes.size ≠ ref.bytes then {} else
        sha256Charge +
          if sha256 bytes ≠ ref.digest then {} else
            match ref with
            | .blob _ => box1 + (if held then box1 else {})
            | .record r =>
              decodeRecordCharge payload r.kind bytes +
                match decodeRecord r.kind bytes with
                | .ok _ => ctorS 1 1
                | .error (.unsupported _) => {}
                | .error _ => box1
    | _ => {}

/-- Whether `readObject sha256 ref source` fails with a fresh (exclusive) error cell, which
`visitListFast` reuses in place: an IO failure or a record's decode failure; every other failure
is a closed constant. -/
def readFresh (ref : ObjectRef) (source : SourceRead) : Bool :=
  match source with
  | .io .. => decide ref.Valid
  | .bytes bytes =>
    decide ref.Valid && bytes.size == ref.bytes && sha256 bytes == ref.digest &&
      match ref with
      | .blob _ => false
      | .record r => match decodeRecord r.kind bytes with
        | .ok _ => false
        | .error _ => true
  | _ => false

/-- `objectRefOf v` (Objects.c): `sha256`, `bytes`, `kind` lookups in turn, each hit a fresh
`some`; the `bytes` one is rebuilt as a blob result, `kindOfName`'s as a record result. A blob
reference builds `BlobRef` + `ObjectRef.blob`, a record one `AnyRecordRef` (kind byte) +
`ObjectRef.record` (the looked-up `Value` cells stay shared with the payload: no reuse). -/
def objectRefOfCharge (v : Value) : Charge :=
  match member v "sha256" with
  | some (.str _) => box1 +
    match member v "bytes" with
    | some (.int _) => box1 +
      match member v "kind" with
      | none => pair + box1
      | some (.str k) => box1 + if (kindOfName k).isSome then box1 + ctorS 2 1 + box1 else {}
      | some _ => box1
    | some _ => box1
    | none => {}
  | some _ => box1
  | none => {}

mutual
/-- `references v`: a reference → one cell; otherwise the children's lists, joined by `appendTR`
over fresh (exclusive) left lists, which reverses them in place: no copy. -/
def referencesCharge (v : Value) : Charge :=
  objectRefOfCharge v +
    match objectRefOf v with
    | some _ => cell
    | none => match v with
      | .arr xs => referencesListCharge xs
      | .obj ms => referencesMembersCharge ms
      | _ => {}
def referencesListCharge : List Value → Charge
  | [] => {}
  | v :: vs => referencesCharge v + referencesListCharge vs
def referencesMembersCharge : List (String × Value) → Charge
  | [] => {}
  | (_, v) :: ms => referencesCharge v + referencesMembersCharge ms
end

/-- `valueEdges` (Objects.c `payloadEdges`): blobs none; a generation's payload drops `previous`
first (`filterTR`: one cell per kept member, reversed in place). -/
def valueEdgesCharge : ObjectValue → Charge
  | .blob _ => {}
  | .record kind p =>
    if kind = .generation then
      match p with
      | .obj ms =>
        let kept := ms.filter fun kv => kv.1 != "previous"
        times kept.length cell + referencesMembersCharge kept
      | _ => {}
    else referencesCharge p

end Fvapi.Store.Cost
