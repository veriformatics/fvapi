import Std
import Fvapi.Json.Ascii
import Fvapi.Json.Print
import Fvapi.Wire.Equality
import Fvapi.Store.Packed

/-! Strict storage schema + typed addresses; Payloads-v1 P00–P04. -/
namespace Fvapi.Store

open Fvapi.Json

/-- `@[noinline]`: one initialized constant; an inlined big literal is re-parsed
(`lean_cstr_to_nat`, GMP temporaries) at every use, e.g. per revision in the overflow check
(Tier B T2, F4). -/
@[noinline] def maxNumber : Nat := 9007199254740991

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
  | .literal s => ((Fvapi.Json.print (.str s)).data.toList).length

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
      (Fvapi.Json.print (.str name)).size + 1 + schemaBound schema + fieldsBound fs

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

def blobSchema : Schema := .record [required "sha256" (atom .sha256),
  required "bytes" (atom .number)]

def refSchema (k : Kind) : Schema := .record [required "kind" (literal (kindName k)),
  required "sha256" (atom .sha256), required "bytes" (atom .positive)]

def refsSchema (ks : List Kind) : Schema := .union (ks.map refSchema)

/-- No member of `ms` named `k`; with `keysNodup`, `keysKnown`: the record decision's key checks as
Bool loops — `List.nodupDecidable` + `∈ fs.map Prod.fst` allocated the key list, its closures and
the name list per member. -/
def keyAbsent (k : String) : List (String × Value) → Bool
  | [] => true
  | (k', _) :: rest => k' != k && keyAbsent k rest

def keysNodup : List (String × Value) → Bool
  | [] => true
  | (k, _) :: rest => keyAbsent k rest && keysNodup rest

def fieldNamed (k : String) : List Field → Bool
  | [] => false
  | (name, _, _) :: fs => name == k || fieldNamed k fs

def keysKnown (fs : List Field) : List (String × Value) → Bool
  | [] => true
  | (k, _) :: rest => fieldNamed k fs && keysKnown fs rest

theorem keyAbsent_iff (k : String) (ms : List (String × Value)) :
    keyAbsent k ms = true ↔ k ∉ ms.map Prod.fst := by
  induction ms with
  | nil => simp [keyAbsent]
  | cons kv rest ih =>
    obtain ⟨k', v⟩ := kv
    simp only [keyAbsent, Bool.and_eq_true, bne_iff_ne, ne_eq, ih, List.map_cons, List.mem_cons,
      not_or]
    exact ⟨fun ⟨a, b⟩ => ⟨fun h => a h.symm, b⟩, fun ⟨a, b⟩ => ⟨fun h => a h.symm, b⟩⟩

theorem keysNodup_iff (ms : List (String × Value)) :
    keysNodup ms = true ↔ (ms.map Prod.fst).Nodup := by
  induction ms with
  | nil => simp [keysNodup]
  | cons kv rest ih =>
    obtain ⟨k, v⟩ := kv
    simp only [keysNodup, Bool.and_eq_true, keyAbsent_iff, ih, List.map_cons, List.nodup_cons]

theorem fieldNamed_iff (k : String) (fs : List Field) :
    fieldNamed k fs = true ↔ k ∈ fs.map Prod.fst := by
  induction fs with
  | nil => simp [fieldNamed]
  | cons f rest ih =>
    obtain ⟨name, needed, schema⟩ := f
    simp only [fieldNamed, Bool.or_eq_true, beq_iff_eq, ih, List.map_cons, List.mem_cons]
    exact ⟨fun h => h.imp (fun e => e.symm) id, fun h => h.imp (fun e => e.symm) id⟩

theorem keysKnown_iff (fs : List Field) (ms : List (String × Value)) :
    keysKnown fs ms = true ↔ ∀ kv ∈ ms, kv.1 ∈ fs.map Prod.fst := by
  induction ms with
  | nil => simp [keysKnown]
  | cons kv rest ih =>
    simp only [keysKnown, Bool.and_eq_true, fieldNamed_iff, ih, List.mem_cons,
      forall_eq_or_imp]

/-! ### Scalars, decided over a text's bytes (cost close C10): a character list per text was most of
a record's check. -/

def identChar (c : Char) : Bool := lowerDigit c || c == '.' || c == '_' || c == '-'

def printable (c : Char) : Bool := 0x21 ≤ c.toNat && c.toNat ≤ 0x7e

def blank (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- A character test over a range of ASCII characters refuses every other character. -/
theorem outside_ascii {c : Char} (wide : 0x80 ≤ c.val) :
    lowerDigit c = false ∧ lowerHex c = false ∧ unreserved c = false ∧ identChar c = false ∧
      printable c = false ∧ blank c = false := by
  have high : 128 ≤ c.toNat := UInt32.le_iff_toNat_le.mp wide
  have above : ∀ d : Char, d.toNat < 128 → ¬ c ≤ d := fun d small below => by
    have order : c.toNat ≤ d.toNat := UInt32.le_iff_toNat_le.mp below
    omega
  have other : ∀ d : Char, d.toNat < 128 → (c == d) = false := fun d small =>
    beq_eq_false_iff_ne.mpr fun same => by rw [same] at high; omega
  simp [lowerDigit, lowerHex, unreserved, identChar, printable, blank, above _, other _,
    show ¬ c.toNat ≤ 0x7e by omega]

def hexFast (n : Nat) (s : String) : Bool := s.utf8ByteSize == n && asciiAll lowerHex s

theorem hexFast_iff (n : Nat) (s : String) : hexFast n s = true ↔ Hex n s := by
  simp only [hexFast, Hex, Bool.and_eq_true, beq_iff_eq,
    asciiAll_eq lowerHex fun _ wide => (outside_ascii wide).2.1]

def betweenFast (lo hi : Nat) (s : String) : Bool :=
  Decidable.decide (lo ≤ s.utf8ByteSize) && Decidable.decide (s.utf8ByteSize ≤ hi)

theorem betweenFast_iff (lo hi : Nat) (s : String) :
    betweenFast lo hi s = true ↔ Between lo hi s := by
  simp [betweenFast, Between]

/-- The rule itself, which a proof can compute; a program runs `scalarFast` in its place. -/
instance scalarDecidable (kind : Scalar) (v : Value) : Decidable (ScalarDenotes kind v) := by
  cases kind <;> cases v <;> simp only [ScalarDenotes, Between, Hex]
  all_goals first | infer_instance | (split <;> infer_instance)

def scalarFast (kind : Scalar) (v : Value) : Bool :=
  match kind, v with
  | .ident, .str s => betweenFast 1 128 s && asciiAll identChar s && asciiAt lowerDigit s 0 &&
      asciiAt lowerDigit s (s.utf8ByteSize - 1)
  | .token, .str s => betweenFast 1 128 s && asciiAll unreserved s
  | .id128, .str s => hexFast 32 s
  | .sha256, .str s => hexFast 64 s
  | .label, .str s => betweenFast 1 256 s && asciiAll printable s
  | .source, .str s => betweenFast 1 65536 s && without 0 0 s && !asciiAll blank s
  | .literal s, .str t => s == t
  | kind, v => @Decidable.decide _ (scalarDecidable kind v)

theorem scalarFast_iff (kind : Scalar) (v : Value) :
    scalarFast kind v = true ↔ ScalarDenotes kind v := by
  unfold scalarFast
  split
  · simp only [ScalarDenotes, Bool.and_eq_true, betweenFast_iff, and_assoc,
      asciiAll_eq identChar fun _ wide => (outside_ascii wide).2.2.2.1,
      asciiAt_head lowerDigit fun _ wide => (outside_ascii wide).1,
      asciiAt_last lowerDigit fun _ wide => (outside_ascii wide).1]
    rfl
  · simp only [ScalarDenotes, Bool.and_eq_true, betweenFast_iff,
      asciiAll_eq unreserved fun _ wide => (outside_ascii wide).2.2.1]
  · exact hexFast_iff 32 _
  · exact hexFast_iff 64 _
  · simp only [ScalarDenotes, Bool.and_eq_true, betweenFast_iff,
      asciiAll_eq printable fun _ wide => (outside_ascii wide).2.2.2.2.1]
    rfl
  · rename_i s
    have zero : without 0 0 s = true ↔ '\x00' ∉ s.toList ∧ '\x00' ∉ s.toList :=
      without_eq '\x00' '\x00' (by decide) (by decide) s
    simp only [ScalarDenotes, Bool.and_eq_true, betweenFast_iff, zero, and_self, and_assoc,
      asciiAll_eq blank fun _ wide => (outside_ascii wide).2.2.2.2.2]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    simp [blank, not_or, and_assoc]
  · simp only [ScalarDenotes, beq_iff_eq]
  · exact @decide_eq_true_iff _ (scalarDecidable _ _)

def scalarBytesDecidable (kind : Scalar) (v : Value) : Decidable (ScalarDenotes kind v) :=
  decidable_of_iff _ (scalarFast_iff kind v)

@[csimp] theorem scalarDecidable_eq_bytes : @scalarDecidable = @scalarBytesDecidable := by
  funext kind v
  exact Subsingleton.elim _ _

mutual
def denotesDecidable (schema : Schema) (v : Value) : Decidable (Denotes schema v) := by
  cases schema with
  | scalar k => exact scalarDecidable k v
  | array lo hi item =>
    letI : DecidablePred (Denotes item) := fun x => denotesDecidable item x
    cases v <;> simp only [Denotes] <;> infer_instance
  | record fields =>
    cases v with
    | obj ms =>
      -- Fields first: a failing union branch stops at its discriminator before any key check.
      letI := fieldsDecidable fields (.obj ms)
      exact decidable_of_iff (FieldsDenote fields (.obj ms) ∧ keysNodup ms = true ∧
          keysKnown fields ms = true) (by
        simp only [Denotes, keysNodup_iff, keysKnown_iff]
        exact ⟨fun ⟨f, n, k⟩ => ⟨n, k, f⟩, fun ⟨n, k, f⟩ => ⟨f, n, k⟩⟩)
    | null | bool _ | int _ | str _ | arr _ => exact inferInstanceAs (Decidable False)
  | union branches => exact branchesDecidable branches v
  | object => cases v <;> simp only [Denotes] <;> infer_instance

def fieldsDecidable (fields : List Field) (v : Value) : Decidable (FieldsDenote fields v) :=
  match fields with
  | [] => inferInstanceAs (Decidable True)
  | (name, needed, schema) :: rest => by
    simp only [FieldsDenote]
    letI := fieldsDecidable rest v
    match member v name with
    | none => infer_instance
    | some child => letI := denotesDecidable schema child; infer_instance

def branchesDecidable (branches : List Schema) (v : Value) : Decidable (BranchDenotes branches v) :=
  match branches with
  | [] => inferInstanceAs (Decidable False)
  | schema :: rest => by
    simp only [BranchDenotes]
    letI := denotesDecidable schema v
    letI := branchesDecidable rest v
    infer_instance
end

instance (s : Schema) (v : Value) : Decidable (Denotes s v) := denotesDecidable s v
instance (v : Value) (name : String) : Decidable (present v name) :=
  inferInstanceAs (Decidable ((member v name).isSome = true))
instance (r : BlobRef) : Decidable r.Valid := by unfold BlobRef.Valid Hex; infer_instance
instance (r : AnyRecordRef) : Decidable r.Valid := by
  unfold AnyRecordRef.Valid Hex
  infer_instance
instance (r : ObjectRef) : Decidable r.Valid := by
  cases r <;> simp only [ObjectRef.Valid] <;> infer_instance

/-- `Hex 64` decided in place: the instances above decide `Hex` through `String.toList`, a 64-char
list per reference = ≈ 2,140 B per edge occurrence of every closure walk (memo experiment
residual; store walks SW-V). -/
def hex64Fast (s : String) : Bool := hexFast 64 s

theorem hex64Fast_iff (s : String) : hex64Fast s = true ↔ Hex 64 s := hexFast_iff 64 s

def blobRefValidFast (r : BlobRef) : Bool :=
  hex64Fast r.digest.hex && Decidable.decide (r.bytes ≤ maxNumber)

def anyRecordRefValidFast (r : AnyRecordRef) : Bool :=
  hex64Fast r.digest.hex && Decidable.decide (1 ≤ r.bytes) &&
    Decidable.decide (r.bytes ≤ maxNumber)

def objectRefValidFast : ObjectRef → Bool
  | .blob r => blobRefValidFast r
  | .record r => anyRecordRefValidFast r

theorem blobRefValidFast_iff (r : BlobRef) : blobRefValidFast r = true ↔ r.Valid := by
  simp [blobRefValidFast, BlobRef.Valid, hex64Fast_iff]

theorem anyRecordRefValidFast_iff (r : AnyRecordRef) :
    anyRecordRefValidFast r = true ↔ r.Valid := by
  simp [anyRecordRefValidFast, AnyRecordRef.Valid, hex64Fast_iff, and_assoc]

theorem objectRefValidFast_iff (r : ObjectRef) : objectRefValidFast r = true ↔ r.Valid := by
  cases r with
  | blob r => exact blobRefValidFast_iff r
  | record r => exact anyRecordRefValidFast_iff r

def blobRefValidDecidable (r : BlobRef) : Decidable r.Valid :=
  decidable_of_iff _ (blobRefValidFast_iff r)

def anyRecordRefValidDecidable (r : AnyRecordRef) : Decidable r.Valid :=
  decidable_of_iff _ (anyRecordRefValidFast_iff r)

def objectRefValidDecidable (r : ObjectRef) : Decidable r.Valid :=
  decidable_of_iff _ (objectRefValidFast_iff r)

@[csimp] theorem instDecidableValid_eq_fast : @instDecidableValid = @blobRefValidDecidable := by
  funext r
  exact Subsingleton.elim _ _

@[csimp] theorem instDecidableValid_1_eq_fast :
    @instDecidableValid_1 = @anyRecordRefValidDecidable := by
  funext r
  exact Subsingleton.elim _ _

@[csimp] theorem instDecidableValid_2_eq_fast :
    @instDecidableValid_2 = @objectRefValidDecidable := by
  funext r
  exact Subsingleton.elim _ _

end Fvapi.Store
