import FvapiSpec.Store.Payloads

/-! Full-domain staged outcomes; P04 precedence is not a decoder implementation. -/
namespace FvapiSpec.Store

open Fvapi.Json

inductive Declaration where
  | format (value : String)
  | kind (value : String)
  | version (value : Nat)
  | feature (value : String)
  deriving Repr, DecidableEq

inductive CorruptStage where
  | reference | node | length | digest | genericEnvelope | expectedKind | payload | graph | current
  deriving Repr, DecidableEq

inductive ReadError where
  | corrupt (stage : CorruptStage)
  | unsupported (declaration : Declaration)
  | io (operation : String) (errno : Nat) (secondary : Option (String × Nat))
  deriving Repr, DecidableEq

def GenericEnvelope (bytes : Bytes) (v : Value) : Prop :=
  FvapiSpec.Json.Outcome bytes (.ok v) ∧ FvapiSpec.Json.Valid v ∧
  bytes = FvapiSpec.Json.canonical v ∧ Denotes (envelopeSchema .object) v ∧
  (stringList (arrayAt v "requires")).Pairwise (fun a b => a < b)

/-- Header declarations are considered only after complete generic canonical validation. -/
inductive Unsupported (v : Value) : Declaration → Prop
  | format : textAt v "format" ≠ "fvapi.store.v1" →
      Unsupported v (.format (textAt v "format"))
  | kind : textAt v "format" = "fvapi.store.v1" → kindOfName (textAt v "kind") = none →
      Unsupported v (.kind (textAt v "kind"))
  | version {k : Kind} : textAt v "format" = "fvapi.store.v1" →
      kindOfName (textAt v "kind") = some k → numberAt v "version" ≠ 1 →
      Unsupported v (.version (numberAt v "version"))
  | feature {k : Kind} {name : String} : textAt v "format" = "fvapi.store.v1" →
      kindOfName (textAt v "kind") = some k → numberAt v "version" = 1 →
      stringList (arrayAt v "requires") = name ::
        (stringList (arrayAt v "requires")).tail →
      Unsupported v (.feature name)

def Supported (v : Value) (k : Kind) : Prop :=
  textAt v "format" = "fvapi.store.v1" ∧ kindOfName (textAt v "kind") = some k ∧
  numberAt v "version" = 1 ∧ arrayAt v "requires" = []

inductive EnvelopeOutcome (expected : Kind) (bytes : Bytes) : Except ReadError Value → Prop
  | generic : (∀ v, ¬ GenericEnvelope bytes v) →
      EnvelopeOutcome expected bytes (.error (.corrupt .genericEnvelope))
  | unsupported {v : Value} {d : Declaration} : GenericEnvelope bytes v → Unsupported v d →
      EnvelopeOutcome expected bytes (.error (.unsupported d))
  | wrongKind {v : Value} {k : Kind} : GenericEnvelope bytes v → Supported v k → k ≠ expected →
      EnvelopeOutcome expected bytes (.error (.corrupt .expectedKind))
  | badPayload {v : Value} : GenericEnvelope bytes v → Supported v expected →
      ¬ PayloadAdmissible expected (field v "payload") →
      EnvelopeOutcome expected bytes (.error (.corrupt .payload))
  | ok {v : Value} : GenericEnvelope bytes v → Supported v expected →
      PayloadAdmissible expected (field v "payload") →
      EnvelopeOutcome expected bytes (.ok (field v "payload"))

def RecordEncoding (k : Kind) (p : Value) (bytes : Bytes) : Prop :=
  ∃ v, GenericEnvelope bytes v ∧ Supported v k ∧ field v "payload" = p ∧
    PayloadAdmissible k p

def CurrentEncoding (v : Value) (bytes : Bytes) : Prop :=
  FvapiSpec.Json.Outcome bytes (.ok v) ∧ FvapiSpec.Json.Valid v ∧
  bytes = FvapiSpec.Json.canonical v ∧ Denotes currentSchema v

inductive CurrentOutcome (bytes : Bytes) : Except ReadError Value → Prop
  | bad : (∀ v, ¬ CurrentEncoding v bytes) →
      CurrentOutcome bytes (.error (.corrupt .current))
  | ok {v : Value} : CurrentEncoding v bytes → CurrentOutcome bytes (.ok v)

inductive SourceRead where
  | missing
  | wrongNode
  | io (operation : String) (errno : Nat) (secondary : Option (String × Nat))
  | bytes (bytes : Bytes)
  deriving Repr, DecidableEq

inductive ObjectValue where
  | blob (bytes : Bytes)
  | record (kind : Kind) (payload : Value)
  deriving Repr

/-- Reference/node → exact bytes/length/hash → blob/record branch; no prefix result. -/
inductive ObjectRead (hash : Hash) (ref : ObjectRef) :
    SourceRead → Except ReadError ObjectValue → Prop
  | invalid {source : SourceRead} : ¬ ref.Valid →
      ObjectRead hash ref source (.error (.corrupt .reference))
  | missing : ref.Valid → ObjectRead hash ref .missing (.error (.corrupt .node))
  | wrongNode : ref.Valid → ObjectRead hash ref .wrongNode (.error (.corrupt .node))
  | io {op : String} {err : Nat} {secondary : Option (String × Nat)} : ref.Valid →
      ObjectRead hash ref (.io op err secondary) (.error (.io op err secondary))
  | length {bytes : Bytes} : ref.Valid → bytes.length ≠ ref.bytes →
      ObjectRead hash ref (.bytes bytes) (.error (.corrupt .length))
  | digest {bytes : Bytes} : ref.Valid → bytes.length = ref.bytes → hash bytes ≠ ref.digest →
      ObjectRead hash ref (.bytes bytes) (.error (.corrupt .digest))
  | blob {r : BlobRef} {bytes : Bytes} : ref = .blob r → ref.Valid →
      bytes.length = r.bytes → hash bytes = r.digest →
      ObjectRead hash ref (.bytes bytes) (.ok (.blob bytes))
  | record {r : AnyRecordRef} {bytes : Bytes} {result : Except ReadError Value} :
      ref = .record r → ref.Valid → bytes.length = r.bytes → hash bytes = r.digest →
      EnvelopeOutcome r.kind bytes result →
      ObjectRead hash ref (.bytes bytes)
        (result.map (fun p => ObjectValue.record r.kind p))

end FvapiSpec.Store
