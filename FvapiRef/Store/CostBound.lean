import FvapiRef.Store.CostRecord

/-! E-A40 slice 2a: the read bound the analyzer evaluates before each read, from the reference
alone (declared bytes + kind). Content-dependent charges are bounded per stored byte (`Rate`,
one coefficient per column); size-only charges (`bufferCharge`) and the
reference's own validity check enter exactly. The DFS bound reuses `visitListCharge` with
`readBound` + the record's edge bound as the read charge and no separate edge charge.
Claims (`FvapiProof/Store/CostBound.lean`): `readObjectCharge _ ref source held` + the edges of
its value ≤ `readBound ref` + `edgesBound ref` for every source; the walk's charge ≤ the bound
walk. -/

namespace Fvapi.Store.Cost

open Fvapi.Json

/-- Columnwise maximum. -/
def Charge.max (a b : Charge) : Charge :=
  ⟨Nat.max a.objects b.objects, Nat.max a.others b.others, Nat.max a.bytes b.bytes⟩

/-- Columnwise ⌈a / d⌉. -/
def Charge.ceilDiv (a : Charge) (d : Nat) : Charge :=
  ⟨(a.objects + d - 1) / d, (a.others + d - 1) / d, (a.bytes + d - 1) / d⟩

/-- Rate denominator: `Rate.per` counts 1/`scale` units per byte, rounded up once per evaluation
(`Rate.at`), so a sub-unit per-byte term (5 objects per 8-byte member) keeps its size. -/
def scale : Nat := 1024

/-- `c` spread over `d` bytes, as a `Rate.per` coefficient (1/`scale` units, rounded up). -/
def perBytes (c : Charge) (d : Nat) : Charge := (times scale c).ceilDiv d

/-- A charge linear in a size: `per`/`scale` each unit + `base`. -/
structure Rate where
  per : Charge := {}
  base : Charge := {}

def Rate.at (r : Rate) (n : Nat) : Charge := (times n r.per).ceilDiv scale + r.base

instance : Add Rate := ⟨fun a b => ⟨a.per + b.per, a.base + b.base⟩⟩

/-- `scalarCharge k (.str s)` per printed byte of the string (≥ its UTF-8 bytes): string kinds =
`lean_string_data` (≤ 1 cell, ≤ 1 vector growth, ≤ 41 B per byte; 16 B + the kind's extras:
`ident`/`spdx` 2 `some`s, `spdx` its closure, `source` its `∃` closure); a fixed-size kind its
whole charge at that size (`stringData` of 32 | 64 ASCII bytes) over its ≥ 34 | 66 printed bytes;
`digest`/`profileId` = `splitOn` (≤ one part per byte, cell + 33 B header) or, with two parts,
the parts' data. -/
def scalarRate : Scalar → Rate
  | .id128 => ⟨perBytes ⟨32, 7, 1068⟩ 34, {}⟩
  | .sha256 => ⟨perBytes ⟨64, 8, 2124⟩ 66, {}⟩
  | .ident | .token | .label | .spdx | .source | .leanName =>
    ⟨times scale ⟨1, 1, 41⟩, ⟨2, 3, 72⟩⟩
  | .digest | .profileId => ⟨times scale ⟨1, 1, 58⟩, ⟨2, 6, 146⟩⟩
  | _ => {}

/-- `scalarCharge k v` for every `v`, where a size guard caps it: `stringData` of the largest
admitted ASCII string (+ `ident`'s 2 `some`s, `spdx`'s closure + 2 `some`s); in-place kinds
nothing; `source`, `digest`, `profileId` uncapped (`none`). -/
def scalarMax : Scalar → Option Charge
  | .number | .positive | .boolean | .integer .. | .text .. | .literal _ => some {}
  | .id128 => some ⟨32, 7, 1068⟩
  | .sha256 => some ⟨64, 8, 2124⟩
  | .token => some ⟨128, 9, 4236⟩
  | .ident => some ⟨130, 9, 4268⟩
  | .label => some ⟨256, 10, 8460⟩
  | .spdx => some ⟨258, 11, 8516⟩
  | .leanName => some ⟨1024, 12, 33804⟩
  | .source | .digest | .profileId => none

/-- Columnwise maximum of two rates. -/
def Rate.max (a b : Rate) : Rate := ⟨a.per.max b.per, a.base.max b.base⟩

/-- Fewest printed bytes of a string scalar's value of kind `k` (`Between`/size guards). -/
def scalarMin : Scalar → Nat
  | .id128 => 34
  | .sha256 => 66
  | .digest => 68
  | .profileId => 73
  | .text lo _ => lo + 2
  | .literal s => s.utf8ByteSize + 2
  | .ident | .token | .label | .spdx | .source | .leanName => 3
  | _ => 1

mutual
/-- Fewest printed bytes of a value `s` admits (required members only; separators dropped). -/
def minValid : Schema → Nat
  | .scalar k => scalarMin k
  | .array lo _ item => 2 + lo * minValid item
  | .record fs => 2 + fieldsMin fs
  | .union bs => branchesMin bs
  | .object => 2

def fieldsMin : List Field → Nat
  | [] => 0
  | (name, needed, s) :: fs =>
    (if needed then name.utf8ByteSize + 3 + minValid s else 0) + fieldsMin fs

def branchesMin : List Schema → Nat
  | [] => 0
  | [s] => minValid s
  | s :: ss => Nat.min (minValid s) (branchesMin ss)
end

/-- A union branch's discriminator: its first required field whose schema is a string literal or
an enumeration of them → (field name, position, literals). -/
def tagOf : Schema → Option (String × Nat × List String)
  | .record fs => go 0 fs
  | _ => none
where
  literals : List Schema → Option (List String)
    | [] => some []
    | .scalar (.literal s) :: bs => (literals bs).map (s :: ·)
    | _ :: _ => none
  go (i : Nat) : List Field → Option (String × Nat × List String)
    | [] => none
    | (name, true, .scalar (.literal s)) :: _ => some (name, i, [s])
    | (name, true, .union bs) :: fs =>
      match literals bs with
      | some ls => some (name, i, ls)
      | none => go (i + 1) fs
    | _ :: fs => go (i + 1) fs

/-- Records discriminated by one field name with pairwise disjoint literals: at most one branch's
discriminator admits a given object, every other branch stops at or before its discriminator. -/
def tagged (bs : List Schema) : Bool :=
  match bs.mapM tagOf with
  | some (t :: ts) => ts.all (fun u => u.1 == t.1) && decide ((t :: ts).flatMap (·.2.2)).Nodup
  | _ => false

/-- A branch's discriminator position (fields up to it are checked when the branch fails). -/
def tagPos (b : Schema) : Nat := ((tagOf b).map (·.2.1)).getD 0

mutual
/-- `denotesCharge s v ≤ (schemaRate s).at |print v|`. A record = its field loop: each field's
`some` + its child's base over the member's own key bytes (`"name":` + separator ≥ |name| + 4), the
child's coefficient over the child's bytes; an array each valid item's base over its ≥ `minValid` +
1 bytes and the stopping item's to its own base; a tagged union every branch's prefix up to its
discriminator (a base when its fields are capped) + the costliest whole branch, any other union
every branch. -/
def schemaRate : Schema → Rate
  | .scalar k => scalarRate k
  | .array _ _ item =>
    let r := schemaRate item
    ⟨r.per + perBytes r.base (minValid item + 1), ⟨0, 1, 32⟩ + r.base⟩
  | .record fs => ⟨fieldsPer fs.length fs, {}⟩
  | .union bs => if tagged bs then prefixesRate bs + maxRate bs else branchesRate bs
  | .object => {}

/-- The per-byte coefficient of a record's first `k` fields. -/
def fieldsPer : Nat → List Field → Charge
  | 0, _ | _, [] => {}
  | k + 1, (name, _, s) :: fs =>
    let r := schemaRate s
    ((perBytes (box1 + r.base) (name.utf8ByteSize + 4)).max r.per).max (fieldsPer k fs)

def branchesRate : List Schema → Rate
  | [] => {}
  | s :: ss => schemaRate s + branchesRate ss

/-- Σ of each branch's field loop up to and including its discriminator: a base (each field's
`some` + its child's cap) when every child there is capped, else per byte. -/
def prefixesRate : List Schema → Rate
  | [] => {}
  | .record fs :: ss =>
    let k := tagPos (.record fs) + 1
    let caps := (fs.take k).mapM fun (_, _, s) => match s with
      | .scalar c => scalarMax c
      | _ => none
    (match caps with
      | some cs => ⟨{}, sum (cs.map (box1 + ·))⟩
      | none => ⟨fieldsPer k fs, {}⟩) + prefixesRate ss
  | s :: ss => schemaRate s + prefixesRate ss

/-- Columnwise maximum of the branches' whole rates. -/
def maxRate : List Schema → Rate
  | [] => {}
  | s :: ss => (schemaRate s).max (maxRate ss)
end

/-- `|print (decode b)| ≤ 6 · |b|`: only a raw DEL grows (to `\u007f`). -/
def printedBound (n : Nat) : Nat := 6 * n

/-- `Json.decode` on any `n` bytes: ≤ 2 ctor objects, 2 others, 72 B per byte (`[1,1,…]` ≈ 64 B,
`[-2147483648,…]` ≈ 1.3 others). -/
def decodeRate : Rate := ⟨times scale ⟨2, 2, 72⟩, ⟨4, 4, 160⟩⟩

/-- `printExtra v` for `v` decoded from `n` bytes: ≤ one cell per input byte (unescaped string
bytes + digits), ≤ one GMP-backed integer per 10 input bytes (≤ 1 object, 5 libc, 72 B:
−2^31's `lean_big_int64_to_int` + `natAbs`' limb). -/
def printRate : Rate := ⟨perBytes ⟨11, 5, 312⟩ 10, ⟨1, 6, 80⟩⟩

/-- `printCharge v` for `v` decoded from `n` bytes: the buffer at ≤ 6n bytes + `printRate`. -/
def printBound (n : Nat) : Charge := bufferCharge (printedBound n) + printRate.at n

/-- `GenericValue`'s `requires` tail (≤ 32 idents: lookup, string list, `Pairwise`) +
`decodePayload`'s header lookups, kind name, string list and error cells. -/
def headerBound : Charge :=
  times 2 (stringListCharge (List.replicate 32 (.str ""))) + pairwiseCharge 32 + lookups 12

/-- A segment item (`segmentPayload`'s `items`): an authority effect or a typed reference. -/
def segmentItem : Schema :=
  .union [effectSchema, refsSchema [.requestRecord, .answer, .rowRevision, .rowAttempt, .evidence]]

/-- `targetsLocalCharge` over schema-valid targets: ≤ 256, each ≥ `minValid targetSchema` + 1
printed bytes. -/
def targetsBound (n : Nat) : Charge :=
  let t := Nat.min 256 (n / (minValid targetSchema + 1))
  lookups 1 + pairwiseCharge t + times (t * (t - 1) / 2) (lookups 8 + times 8 cell)

/-- `payloadLocalCharge kind p` for a schema-valid payload of a record of `n` bytes (counts
bounded by their schema caps or by the bytes each element needs). -/
def localBound (kind : Kind) (n : Nat) : Charge :=
  match kind with
  | .entryRevision => targetsBound n + lookups 3
  | .rowOrigin => lookups 12
  | .rowRevision => lookups 7 + headLocalCharge
  | .rowAttempt => lookups 5
  | .requestContent => lookups 6
  | .requestRecord => lookups 5
  | .answer => lookups 8
  | .verificationProfile => lookups 10
  | .challenge => lookups 3
  | .evidence =>
    lookups 9 + closure 0 + lookups 1 + times 16 (cell + box1) + nodupCharge 16 + closure 1 +
      times 16 (lookups 2)
  | .admissionReceipt => lookups 6 + targetsBound n + headLocalCharge
  | .deliveryReceipt => {}
  | .segment =>
    let k := Nat.min 1024 (n / (minValid segmentItem + 1))
    let effect := schemaRate effectSchema
    let ref := schemaRate (refSchema .answer)
    lookups 6 + closure 1 + Charge.max
      (effect.at n + times k (effect.base + lookups 2) + closure 1 + lookups 1 +
        zipIdxCharge k + times k (lookups 2))
      (refSchemaCharge + closure 1 + lookups 1 + ref.at n + times k ref.base)
  | .historyNode =>
    let c := Nat.min 128 (n / (minValid edgeSchema + 1))
    lookups 3 + times c (cell + box1) + lookups 1 + times c (cell + box1) + lookups 2 +
      lookups 1 + times c (lookups 3) + closure 0 + box1 + lookups 2 + box1 + box1 + lookups 2 +
      box1 + closure 1 + closure 1 + times c (lookups 2) +
      (lookups 9 + powCharge + powCharge + heap 24 + times c ⟨0, 0, 8⟩ + times c cell + closure 1 +
        closure 1 + times c (lookups 3))
  | .indexChunk => lookups 7 + headLocalCharge
  | .indexCheckpoint => lookups 5 + headLocalCharge + headLocalCharge
  | .generation =>
    closure 1 + closure 1 + lookups 2 + times 4 (lookups 3 + headLocalCharge) +
      times 9 (lookups 7) + lookups 5 + closure 3 + times 9 (lookups 6)

/-- `decodeRecordCharge payloadAdmissibleCharge kind bytes` for any `n` bytes, + `readObject`'s
record result (`ObjectValue.record` + a re-wrapped closed error, whichever is charged). -/
def recordReadBound (kind : Kind) (n : Nat) : Charge :=
  decodeRate.at n + printBound n +
    (schemaRate (envelopeSchema (payloadSchema kind))).at n + headerBound + localBound kind n +
    ctorS 1 1 + box1

/-- `readObjectCharge _ ref source held` for every source and `held`. -/
def readBound (ref : ObjectRef) : Charge :=
  refValidCharge ref + sha256Charge +
    match ref with
    | .blob _ => ctor 3 + box1
    | .record r => recordReadBound r.kind r.bytes

/-- `valueEdgesCharge` per printed byte of a record: an `objectRefOf` hit + its cell ≤ 5 objects /
96 B over ≥ 23 bytes (`{"bytes":0,"sha256":""}`; with a kind: 7 / 136 B over ≥ 39), a miss ≤ 3
objects over its ≥ 24 key bytes; a generation's `previous` filter adds one cell per ≥ 5-byte
member. -/
def edgesRate (kind : Kind) : Rate :=
  ⟨perBytes ⟨5, 0, 96⟩ 23 + (if kind = .generation then perBytes cell 5 else {}), {}⟩

/-- `valueEdgesCharge` of the value read through `ref`: a blob none. -/
def edgesBound : ObjectRef → Charge
  | .blob _ => {}
  | .record r => (edgesRate r.kind).at r.bytes

/-- The DFS bound: `visitListCharge` with each read charged its reference's bound + the edge
bound and no separate edge charge. -/
def visitListBound (hash : Hash) (observed : ObjectObservations)
    (observeCost : ObjectKey → Charge) (references : List ObjectRef) : Charge :=
  visitListCharge hash observed observeCost (fun ref _ _ => readBound ref + edgesBound ref)
    (fun _ => {}) readFresh references

end Fvapi.Store.Cost
