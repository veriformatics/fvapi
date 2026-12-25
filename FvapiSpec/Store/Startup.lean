import FvapiSpec.Store.Graph

/-! P04e/K11: ordered observations retain IO errors; byte-cache reuse rechecks every typed edge.
Only the native acquisition/adoption execution remains a B refinement. -/
namespace FvapiSpec.Store

open Fvapi.Json

inductive Space where
  | blob | record
  deriving Repr, DecidableEq

structure ObjectKey where
  space : Space
  digest : Digest
  deriving Repr, DecidableEq

def objectKey : ObjectRef → ObjectKey
  | .blob r => ⟨.blob, r.digest⟩
  | .record r => ⟨.record, r.digest⟩

inductive Shade where
  | gray | black
  deriving Repr, DecidableEq

structure CacheEntry where
  key : ObjectKey
  bytes : Bytes
  shade : Shade
  deriving Repr, DecidableEq

abbrev ReadCache := List CacheEntry

def cached (cache : ReadCache) (key : ObjectKey) : Option CacheEntry :=
  cache.find? (fun item => item.key == key)

def blacken (cache : ReadCache) (key : ObjectKey) : ReadCache :=
  cache.map fun item => if item.key = key then { item with shade := .black } else item

def valueEdges : ObjectValue → List ObjectRef
  | .blob _ => []
  | .record kind payload => payloadEdges kind payload

abbrev ObjectObservations := ObjectKey → SourceRead

mutual
inductive Visit (hash : Hash) (observed : ObjectObservations) :
    ReadCache → ObjectRef → Except ReadError (ReadCache × ObjectValue) → List ObjectKey → Prop
  | invalid {cache : ReadCache} {ref : ObjectRef} : ¬ ref.Valid →
      Visit hash observed cache ref (.error (.corrupt .reference)) []
  | cacheError {cache : ReadCache} {ref : ObjectRef} {item : CacheEntry} {error : ReadError} :
      ref.Valid → cached cache (objectKey ref) = some item →
      ObjectRead hash ref (.bytes item.bytes) (.error error) →
      Visit hash observed cache ref (.error error) []
  | cycle {cache : ReadCache} {ref : ObjectRef} {item : CacheEntry} {value : ObjectValue} :
      ref.Valid → cached cache (objectKey ref) = some item → item.shade = .gray →
      ObjectRead hash ref (.bytes item.bytes) (.ok value) →
      Visit hash observed cache ref (.error (.corrupt .graph)) []
  | reuse {cache : ReadCache} {ref : ObjectRef} {item : CacheEntry} {value : ObjectValue} :
      ref.Valid → cached cache (objectKey ref) = some item → item.shade = .black →
      ObjectRead hash ref (.bytes item.bytes) (.ok value) →
      Visit hash observed cache ref (.ok (cache, value)) []
  | firstError {cache : ReadCache} {ref : ObjectRef} {error : ReadError} :
      ref.Valid → cached cache (objectKey ref) = none →
      ObjectRead hash ref (observed (objectKey ref)) (.error error) →
      Visit hash observed cache ref (.error error) [objectKey ref]
  | childError {cache : ReadCache} {ref : ObjectRef} {bytes : Bytes} {value : ObjectValue}
      {error : ReadError} {reads : List ObjectKey} :
      ref.Valid → cached cache (objectKey ref) = none →
      observed (objectKey ref) = .bytes bytes → ObjectRead hash ref (.bytes bytes) (.ok value) →
      VisitList hash observed (cache ++ [⟨objectKey ref, bytes, .gray⟩]) (valueEdges value)
        (.error error) reads →
      Visit hash observed cache ref (.error error) (objectKey ref :: reads)
  | fresh {cache final : ReadCache} {ref : ObjectRef} {bytes : Bytes} {value : ObjectValue}
      {reads : List ObjectKey} :
      ref.Valid → cached cache (objectKey ref) = none →
      observed (objectKey ref) = .bytes bytes → ObjectRead hash ref (.bytes bytes) (.ok value) →
      VisitList hash observed (cache ++ [⟨objectKey ref, bytes, .gray⟩]) (valueEdges value)
        (.ok final) reads →
      Visit hash observed cache ref (.ok (blacken final (objectKey ref), value)) (objectKey ref
        :: reads)

inductive VisitList (hash : Hash) (observed : ObjectObservations) :
    ReadCache → List ObjectRef → Except ReadError ReadCache → List ObjectKey → Prop
  | nil {cache : ReadCache} : VisitList hash observed cache [] (.ok cache) []
  | firstError {cache : ReadCache} {ref : ObjectRef} {rest : List ObjectRef}
      {error : ReadError} {reads : List ObjectKey} :
      Visit hash observed cache ref (.error error) reads →
      VisitList hash observed cache (ref :: rest) (.error error) reads
  | restError {cache next : ReadCache} {ref : ObjectRef} {rest : List ObjectRef}
      {value : ObjectValue} {error : ReadError} {firstReads restReads : List ObjectKey} :
      Visit hash observed cache ref (.ok (next, value)) firstReads →
      VisitList hash observed next rest (.error error) restReads →
      VisitList hash observed cache (ref :: rest) (.error error) (firstReads ++ restReads)
  | cons {cache next final : ReadCache} {ref : ObjectRef} {rest : List ObjectRef}
      {value : ObjectValue} {firstReads restReads : List ObjectKey} :
      Visit hash observed cache ref (.ok (next, value)) firstReads →
      VisitList hash observed next rest (.ok final) restReads →
      VisitList hash observed cache (ref :: rest) (.ok final) (firstReads ++ restReads)
end

inductive CurrentRead : SourceRead → Except ReadError Value → Prop
  | missing : CurrentRead .missing (.error (.corrupt .current))
  | wrongNode : CurrentRead .wrongNode (.error (.corrupt .current))
  | io {op : String} {errno : Nat} {secondary : Option (String × Nat)} :
      CurrentRead (.io op errno secondary) (.error (.io op errno secondary))
  | bytes {bytes : Bytes} {result : Except ReadError Value} : CurrentOutcome bytes result →
      CurrentRead (.bytes bytes) result

structure StartupObservations where
  beforeRead : Except ReadError Unit
  current : SourceRead
  objects : ObjectObservations
  adoption : Except ReadError Unit

inductive StartupEvent where
  | beforeRead | currentRead | objectRead (key : ObjectKey) | globalValidation | adoption
  deriving Repr, DecidableEq

def CacheWorld (cache : ReadCache) (world : World) : Prop :=
  (∀ ref, world.bytes ref = (cached cache (objectKey ref)).map CacheEntry.bytes) ∧
  (∀ ref payload, world.records ref = some payload ↔ ∃ bytes,
    world.bytes (.record ref) = some bytes ∧ EnvelopeOutcome ref.kind bytes (.ok payload))

def WorldBound (world : World) : Prop := ∃ cache : ReadCache, CacheWorld cache world

def PostReadValid (hash : Hash) (limits : Limits) (current : Value)
    (root : RecordRef .generation) (cache : ReadCache) (state : State) : Prop :=
  numberAt current "number" = state.generation ∧
  ∃ address world, CacheWorld cache world ∧ Representation hash limits state address world root

/-- No global/index check can replace an earlier child-byte refusal. The successful adoption
barrier follows complete validation; a failing adoption never creates a read-success base. -/
inductive StartupOutcome (hash : Hash) (limits : Limits) (observed : StartupObservations) :
    Except ReadError State → List StartupEvent → Prop
  | beforeError {error : ReadError} : observed.beforeRead = .error error →
      StartupOutcome hash limits observed (.error error) [.beforeRead]
  | currentError {error : ReadError} : observed.beforeRead = .ok () →
      CurrentRead observed.current (.error error) →
      StartupOutcome hash limits observed (.error error) [.beforeRead, .currentRead]
  | closureError {current : Value} {root : RecordRef .generation} {error : ReadError}
      {reads : List ObjectKey} : observed.beforeRead = .ok () →
      CurrentRead observed.current (.ok current) → field current "generation" = refValue
        root.erase →
      Visit hash observed.objects [] (.record root.erase) (.error error) reads →
      StartupOutcome hash limits observed (.error error)
        ([.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead)
  | numberError {current generation : Value} {root : RecordRef .generation} {cache : ReadCache}
      {reads : List ObjectKey} : observed.beforeRead = .ok () →
      CurrentRead observed.current (.ok current) → field current "generation" = refValue
        root.erase →
      Visit hash observed.objects [] (.record root.erase) (.ok (cache, .record .generation
        generation)) reads →
      numberAt current "number" ≠ numberAt generation "number" →
      StartupOutcome hash limits observed (.error (.corrupt .current))
        ([.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++ [.globalValidation])
  | graphError {current generation : Value} {root : RecordRef .generation} {cache : ReadCache}
      {reads : List ObjectKey} : observed.beforeRead = .ok () →
      CurrentRead observed.current (.ok current) → field current "generation" = refValue
        root.erase →
      Visit hash observed.objects [] (.record root.erase) (.ok (cache, .record .generation
        generation)) reads →
      numberAt current "number" = numberAt generation "number" →
      (∀ state, ¬ PostReadValid hash limits current root cache state) →
      StartupOutcome hash limits observed (.error (.corrupt .graph))
        ([.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++ [.globalValidation])
  | adoptionError {current generation : Value} {root : RecordRef .generation} {cache : ReadCache}
      {state : State} {reads : List ObjectKey} {error : ReadError} : observed.beforeRead = .ok () →
      CurrentRead observed.current (.ok current) → field current "generation" = refValue
        root.erase →
      Visit hash observed.objects [] (.record root.erase) (.ok (cache, .record .generation
        generation)) reads →
      PostReadValid hash limits current root cache state → observed.adoption = .error error →
      StartupOutcome hash limits observed (.error error)
        ([.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++ [.globalValidation,
          .adoption])
  | ok {current generation : Value} {root : RecordRef .generation} {cache : ReadCache}
      {state : State} {reads : List ObjectKey} : observed.beforeRead = .ok () →
      CurrentRead observed.current (.ok current) → field current "generation" = refValue
        root.erase →
      Visit hash observed.objects [] (.record root.erase) (.ok (cache, .record .generation
        generation)) reads →
      PostReadValid hash limits current root cache state → observed.adoption = .ok () →
      StartupOutcome hash limits observed (.ok state)
        ([.beforeRead, .currentRead] ++ reads.map StartupEvent.objectRead ++ [.globalValidation,
          .adoption])

end FvapiSpec.Store
