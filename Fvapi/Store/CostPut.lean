import Fvapi.Store.CostTree
import Fvapi.Store.CostBound

/-! E-A40 putRecord slice: charge of `CandidateData.putRecord sha256 kind p`, site by site from
`.lake/build/ir/Fvapi/Store/{Candidates,Codec,Envelope}.c` + `Fvapi/Json/Value.c`. The object
map's insert path enters as `nodes` (the TreeMap slice's `insertTwin` count on the actual tree:
`FvapiProof/Store/CostPut.lean` binds it; the probe mirrors the tree). Shared-input fallbacks
(the `CandidateData` wrapper, the decode/insert results) are charged as their reuse-fail
allocations whenever the compiled code can reach one, so every sharing pattern stays covered. -/

namespace Fvapi.Store.Cost

open Fvapi.Json

/-- `makeEnvelope kind p` (Envelope.c): `Value.str (kindName kind)`, the `kind` + `payload`
member pairs, five list cells, then `Value.object`: `mergeSortTR₂` over the exclusive 5-member
list (`sortCharge`) + the `.obj`. The `format`/`version`/`requires` members are closed constants. -/
def makeEnvelopeCharge : Charge := box1 + pair + pair + times 5 cell + sortCharge 5 + box1

/-- `encodeRecord kind p` (Codec.c): the envelope, `print`, `lean_byte_array_data` (an object
array of `m` boxed bytes, consumed by the next call) and `lean_array_to_list` (one cell per
byte), `m` = the printed size. -/
def encodeRecordCharge (kind : Kind) (p : Value) : Charge :=
  let m := (print (makeEnvelope kind p)).size
  makeEnvelopeCharge + printCharge (makeEnvelope kind p) + arrayObj m + times m cell

/-- `insertObject data ref bytes` + `putRecord`'s result (Candidates.c), `nodes` = the insert
path: the `objectKey` (freed after `objectAddress`), the address pair, then a miss = `nodes`
tree nodes + the `CandidateData` wrapper (reuse-fail) + `.ok` + `putRecord`'s `Prod` (the `.ok`
reused in place); a hit = `get?`'s `some` + the `UInt8` decEq closure, + the `Prod` when the bytes
are equal (`some` reused as `.ok`), a closed error otherwise. -/
def insertObjectCharge (nodes : Nat) (data : CandidateData) (ref : ObjectRef) (bytes : Bytes) :
    Charge :=
  objectKeyCharge + pair +
    match data.observe (objectKey ref) with
    | .bytes existing => box1 + closure 0 + if existing = bytes then pair else {}
    | _ => times nodes treeNode + pair + box1 + pair

/-- `putRecord sha256 kind p` (Candidates.c): `encodeRecord`, `sha256` (`lean_apply_1` of the
closed `sha256` closure), `lengthTR` (scalar), the `AnyRecordRef` (2 fields + kind byte), its
`Valid` check (a closed error when false), `decodeRecord` of the encoded bytes (its result freed;
a failure passes a fresh error on in place, re-wraps a closed one), then `ObjectRef.record` and
`insertObject`. -/
def putRecordCharge (nodes : Nat) (data : CandidateData) (kind : Kind) (p : Value) : Charge :=
  let bytes := encodeRecord kind p
  let reference : AnyRecordRef := ⟨kind, sha256 bytes, bytes.length⟩
  encodeRecordCharge kind p + sha256Charge bytes.length + ctorS 2 1 +
    refValidCharge (.record reference) +
    if ¬ reference.Valid then {} else
      decodeRecordCharge payloadAdmissibleCharge kind bytes +
        match decodeRecord kind bytes with
        | .ok _ => box1 + insertObjectCharge nodes data (.record reference) bytes
        | .error (.unsupported _) => {}
        | .error _ => box1

/-- `putRecord`'s result beside its charge (the twin; erasure = `putRecord` by construction). -/
def putRecordTwin (nodes : Nat) (data : CandidateData) (kind : Kind) (p : Value) :
    Except ReadError (CandidateData × AnyRecordRef) × Charge :=
  (data.putRecord sha256 kind p, putRecordCharge nodes data kind p)

/-- `hexCheckCharge` of a 64-byte ASCII digest + the `2^53 - 1` literal. -/
def validBound : Charge := stdStringCopy 64 + vectorGrowth 64 + times 64 cell + maxIntLiteral

/-- `encodeRecordCharge` from the printed size `m` alone: printed cells ≤ printed bytes, a GMP
integer per ≥ 10 of them. -/
def encodeBound (m : Nat) : Charge :=
  makeEnvelopeCharge + toByteArrayCharge m + times m cell + times (m / 10) ⟨1, 5, 72⟩ +
    arrayObj m + times m cell

/-- `insertObjectCharge` on a map of `n` entries: the miss branch + the hit branch. -/
def insertObjectBound (n : Nat) : Charge :=
  objectKeyCharge + pair + ((insertBound n + pair + box1 + pair) + (box1 + closure 0 + pair))

/-- Charge of `putRecord` from the encoded size `m` + the map's entry count `n` alone. -/
def putRecordBound (kind : Kind) (m n : Nat) : Charge :=
  encodeBound m + sha256Charge m + ctorS 2 1 + validBound +
    (recordReadBound kind m + box1 + insertObjectBound n)

end Fvapi.Store.Cost
