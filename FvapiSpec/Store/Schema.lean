import Std
import FvapiSpec.Json

/-! Independent strict schema language + format bounds; U4-tables P00–P04. -/
namespace FvapiSpec.Store

open Fvapi.Json

abbrev Bytes := List UInt8

def maxNumber : Nat := 9007199254740991

def lowerDigit (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9')

def lowerHex (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'f') || ('0' ≤ c && c ≤ '9')

def unreserved (c : Char) : Bool :=
  lowerDigit c || ('A' ≤ c && c ≤ 'Z') || c == '.' || c == '_' || c == '~' || c == '-'

def Between (lo hi : Nat) (s : String) : Prop :=
  lo ≤ s.utf8ByteSize ∧ s.utf8ByteSize ≤ hi

def Hex (n : Nat) (s : String) : Prop :=
  s.utf8ByteSize = n ∧ s.toList.all lowerHex = true

inductive Scalar where
  | number | positive | boolean | ident | token | id128 | sha256 | profileId | digest
  | label | spdx | source | leanName
  | text (lo hi : Nat)
  | integer (lo hi : Int)
  | literal (value : String)
  deriving Repr, DecidableEq

def ScalarDenotes : Scalar → Value → Prop
  | .number, .int n => 0 ≤ n ∧ n ≤ maxNumber
  | .positive, .int n => 1 ≤ n ∧ n ≤ maxNumber
  | .boolean, .bool _ => True
  | .ident, .str s => Between 1 128 s ∧
      s.toList.all (fun c => lowerDigit c || c == '.' || c == '_' || c == '-') = true ∧
      (s.toList.head?.map lowerDigit).getD false = true ∧
      (s.toList.getLast?.map lowerDigit).getD false = true
  | .token, .str s => Between 1 128 s ∧ s.toList.all unreserved = true
  | .id128, .str s => Hex 32 s
  | .sha256, .str s => Hex 64 s
  | .profileId, .str s => match s.splitOn ":" with
      | ["sha256", h] => Hex 64 h
      | _ => False
  | .digest, .str s => match s.splitOn ":" with
      | [tag, h] => Between 1 16 tag ∧ tag.toList.all lowerDigit = true ∧ Hex 64 h
      | _ => False
  | .label, .str s => Between 1 256 s ∧
      s.toList.all (fun c => 0x21 ≤ c.toNat && c.toNat ≤ 0x7e) = true
  | .spdx, .str s => Between 1 256 s ∧
      s.toList.all (fun c => 0x20 ≤ c.toNat && c.toNat ≤ 0x7e) = true ∧
      s.toList.head? ≠ some ' ' ∧ s.toList.getLast? ≠ some ' '
  | .source, .str s => Between 1 65536 s ∧ '\x00' ∉ s.toList ∧
      ∃ c ∈ s.toList, c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '\n' ∧ c ≠ '\r'
  | .leanName, .str s => Between 1 1024 s ∧
      ∀ c ∈ s.toList, 0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7f
  | .text lo hi, .str s => Between lo hi s
  | .integer lo hi, .int n => lo ≤ n ∧ n ≤ hi
  | .literal s, .str t => s = t
  | _, _ => False

inductive Schema where
  | scalar (kind : Scalar)
  | array (lo hi : Nat) (item : Schema)
  | record (fields : List (String × Bool × Schema))
  | union (branches : List Schema)
  | object
  deriving Repr

abbrev Field := String × Bool × Schema

def required (name : String) (schema : Schema) : Field := (name, true, schema)
def optional (name : String) (schema : Schema) : Field := (name, false, schema)
def atom (kind : Scalar) : Schema := .scalar kind
def literal (s : String) : Schema := atom (.literal s)
def enumeration (names : List String) : Schema := .union (names.map literal)

def member (v : Value) (name : String) : Option Value :=
  match v with
  | .obj ms => (ms.find? (fun kv => kv.1 == name)).map Prod.snd
  | _ => none

def textAt (v : Value) (name : String) : String :=
  match member v name with | some (.str s) => s | _ => ""

def numberAt (v : Value) (name : String) : Nat :=
  match member v name with | some (.int n) => n.toNat | _ => 0

def arrayAt (v : Value) (name : String) : List Value :=
  match member v name with | some (.arr xs) => xs | _ => []

def present (v : Value) (name : String) : Prop := (member v name).isSome = true

mutual
/-- Strict records at every level; complete-message J1 validity is a separate conjunct. -/
def Denotes : Schema → Value → Prop
  | .scalar k, v => ScalarDenotes k v
  | .array lo hi item, .arr xs => lo ≤ xs.length ∧ xs.length ≤ hi ∧
      ∀ x ∈ xs, Denotes item x
  | .record fs, .obj ms => (ms.map Prod.fst).Nodup ∧
      (∀ kv ∈ ms, kv.1 ∈ fs.map Prod.fst) ∧ FieldsDenote fs (.obj ms)
  | .union bs, v => BranchDenotes bs v
  | .object, .obj _ => True
  | _, _ => False

def FieldsDenote : List Field → Value → Prop
  | [], _ => True
  | (name, needed, schema) :: fs, v =>
      (match member v name with
       | none => needed = false
       | some child => Denotes schema child) ∧ FieldsDenote fs v

def BranchDenotes : List Schema → Value → Prop
  | [], _ => False
  | s :: ss, v => Denotes s v ∨ BranchDenotes ss v
end

def scalarBound : Scalar → Nat
  | .number | .positive => 16
  | .boolean => 5
  | .ident | .token => 6 * 128 + 2
  | .id128 => 34
  | .sha256 => 66
  | .profileId => 73
  | .digest => 6 * 81 + 2
  | .label | .spdx => 6 * 256 + 2
  | .source => 6 * 65536 + 2
  | .leanName => 6 * 1024 + 2
  | .text _ hi => 6 * hi + 2
  | .integer lo hi => max (toString lo).utf8ByteSize (toString hi).utf8ByteSize
  | .literal s => (FvapiSpec.Json.canonical (.str s)).length

mutual
/-- `object` is generic-header-only; its bound is supplied by each supported payload schema. -/
def schemaBound : Schema → Nat
  | .scalar k => scalarBound k
  | .array _ hi item => 2 + hi * schemaBound item + (hi - 1)
  | .record fs => 2 + fieldsBound fs + (fs.length - 1)
  | .union bs => branchesBound bs
  | .object => 0

def fieldsBound : List Field → Nat
  | [] => 0
  | (name, _, schema) :: fs =>
      (FvapiSpec.Json.canonical (.str name)).length + 1 + schemaBound schema + fieldsBound fs

def branchesBound : List Schema → Nat
  | [] => 0
  | s :: ss => max (schemaBound s) (branchesBound ss)
end

inductive Kind where
  | entryRevision | rowOrigin | rowRevision | rowAttempt | requestContent | requestRecord
  | answer | verificationProfile | challenge | evidence | admissionReceipt | deliveryReceipt
  | segment | historyNode | indexChunk | indexCheckpoint | generation
  deriving Repr, DecidableEq

def kindName : Kind → String
  | .entryRevision => "entry-revision" | .rowOrigin => "row-origin"
  | .rowRevision => "row-revision" | .rowAttempt => "row-attempt"
  | .requestContent => "request-content" | .requestRecord => "request-record"
  | .answer => "answer" | .verificationProfile => "verification-profile"
  | .challenge => "challenge" | .evidence => "evidence"
  | .admissionReceipt => "admission-receipt" | .deliveryReceipt => "delivery-receipt"
  | .segment => "segment" | .historyNode => "history-node" | .indexChunk => "index-chunk"
  | .indexCheckpoint => "index-checkpoint" | .generation => "generation"

def kinds : List Kind := [.entryRevision, .rowOrigin, .rowRevision, .rowAttempt,
  .requestContent, .requestRecord, .answer, .verificationProfile, .challenge, .evidence,
  .admissionReceipt, .deliveryReceipt, .segment, .historyNode, .indexChunk,
  .indexCheckpoint, .generation]

def kindOfName (s : String) : Option Kind := kinds.find? (fun k => kindName k == s)

structure Digest where
  hex : String
  deriving Repr, DecidableEq

structure BlobRef where
  digest : Digest
  bytes : Nat
  deriving Repr, DecidableEq

structure RecordRef (kind : Kind) where
  digest : Digest
  bytes : Nat
  deriving Repr, DecidableEq

structure AnyRecordRef where
  kind : Kind
  digest : Digest
  bytes : Nat
  deriving Repr, DecidableEq

def RecordRef.erase {kind : Kind} (r : RecordRef kind) : AnyRecordRef :=
  ⟨kind, r.digest, r.bytes⟩

def BlobRef.Valid (r : BlobRef) : Prop := Hex 64 r.digest.hex ∧ r.bytes ≤ maxNumber

def AnyRecordRef.Valid (r : AnyRecordRef) : Prop :=
  Hex 64 r.digest.hex ∧ 1 ≤ r.bytes ∧ r.bytes ≤ maxNumber

inductive ObjectRef where
  | blob (ref : BlobRef)
  | record (ref : AnyRecordRef)
  deriving Repr, DecidableEq

def ObjectRef.Valid : ObjectRef → Prop
  | .blob r => r.Valid
  | .record r => r.Valid

def ObjectRef.digest : ObjectRef → Digest
  | .blob r => r.digest | .record r => r.digest

def ObjectRef.bytes : ObjectRef → Nat
  | .blob r => r.bytes | .record r => r.bytes

/-- Configured digest observation; no functional-spec or collision-resistance axiom. -/
abbrev Hash := Bytes → Digest

def address (hash : Hash) (bytes : Bytes) : Digest := hash bytes

def blobSchema : Schema := .record [required "sha256" (atom .sha256),
  required "bytes" (atom .number)]

def refSchema (k : Kind) : Schema := .record [required "kind" (literal (kindName k)),
  required "sha256" (atom .sha256), required "bytes" (atom .positive)]

def refsSchema (ks : List Kind) : Schema := .union (ks.map refSchema)

end FvapiSpec.Store
