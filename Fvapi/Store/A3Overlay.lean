import Fvapi.Store.DescriptorPoints
import Fvapi.Store.OverflowNew
import Fvapi.Store.ProposalBy
import Fvapi.Store.Seal

/-! Store walks section A (`docs/contracts/U4A-storewalk.md`; SW-A3 first, then SW-A2, SW-A4): the
typed chain's state scans at points. SW-A3 = current-row, coalescing and open-binding call sites +
the N6a build/checker's old row and attempt positions; SW-A2 = request replay (`idempotentOrigin`)
and the id allocator's namespace (`allocatedHas`); SW-A4 = the overflow check over the proposal's
NEW part (`overflowingNew`, no overlay state); SW-A7 = the attempt-append decision from the point
sidecars' attempt facts + the successor's shape on its appended attempt alone; SW-A1 = the typed
entry reads (`entryAt`), the admission CAS (`latestEntryRevision`), C07 (`IssueEntryRetained`) and
the `.issue` receipt duplicate test from the point sidecars + K2's `.entryHeads`; SW-A5 = the basis
guard from the root's basis index + the overlay's last-entry scalar; SW-A8 = C06's committed
challenge from the root's N6a `GenIndex` + C09's descriptor membership from that index and the
overlay's NEW descriptor key set (`DescriptorPoints.lean`). The
per-evaluation overlay = the root's committed N6a `RowIndex`, K2 `.openMiss`, `.idempotency` +
`.entryHeads` chunks, attempt-position sidecar and point sidecars, persistently extended by each
accepted step's NEW suffixes (the root's own structures stay as installed);
`FvapiProof.Store.A3Agrees` proves the fields = the frozen expressions on the exact serial
prefix. -/
namespace Fvapi.Store

structure A3Overlay where
  rows : RowIndex
  openMiss : IndexChunks
  positions : PositionIndex
  idempotency : IndexChunks
  points : PointSidecars
  entryHeads : IndexChunks
  basis : BasisIndex
  /-- SW-A8: the root's committed generation index, as installed (never extended here). -/
  gens : GenIndex
  /-- SW-A8: the descriptor keys of the NEW authority events this overlay observed = the carried
  prefix's accepted steps (the checker's tentative overlay also holds the proposal under check;
  only an accepted step carries it on). -/
  descNew : KeySet

/-- Chronological NEW suffixes: each revision consed onto its row's spine + K2's open-miss edit
rule + the positions it crosses; each origin through K2's idempotency edit rule (a request's key
binds its first origin); the point sidecars' own extension; each entry through K2's entry-heads
edit rule (an id's item keeps its highest revision). -/
def A3Overlay.extend (ov : A3Overlay) (delta : StateDelta) : A3Overlay :=
  ⟨ov.rows.extend delta.revisions,
    delta.revisions.foldl (IndexChunks.applyRow .openMiss) ov.openMiss,
    ov.positions.extend delta.revisions,
    delta.origins.foldl (IndexChunks.applyOrigin .idempotency) ov.idempotency,
    ov.points.extend delta,
    delta.entries.foldl (IndexChunks.applyEntry .entryHeads) ov.entryHeads,
    ov.basis, ov.gens, ov.descNew⟩

def A3Overlay.ofRoot (root : SealedRoot) : A3Overlay :=
  ⟨root.rows, root.chunks.openMiss, root.positions, root.chunks.idempotency, root.points,
    root.chunks.entryHeads, root.basisIdx, root.gens, {}⟩

/-- An accepted step from `pre` to `next`: its NEW suffixes (O(1 + NEW), SW-K8); its NEW authority
events advance the basis index's entry scalar alone (SW-A5) and add their descriptor roots' keys
(SW-A8). -/
def A3Overlay.observe (pre next : State) (ov : A3Overlay) : A3Overlay :=
  let fresh := next.authority.drop pre.authority.length
  { ov.extend (StateDelta.of pre next) with
    basis := ov.basis.observe fresh
    descNew := ov.descNew.observe fresh }

def openMissKey (caller : String) (keys : Keys) : List KeyAtom :=
  [.text caller, optionAtom keys.spec, optionAtom keys.artifact, optionAtom keys.statement]

def latestRowA3 (ov : A3Overlay) (caller id : String) : Option Row :=
  (ov.rows.get? (caller, id)).bind List.head?

/-- The row id that (caller, keys)'s open-miss binding names. -/
def bindingA3 (ov : A3Overlay) (caller : String) (keys : Keys) : Option String :=
  match ov.openMiss.find? (openMissKey caller keys) with
  | some (.openMiss _ _ id _) => some id
  | _ => none

def coalescingRowA3 (ov : A3Overlay) (caller : String) (keys : Keys) : Option Row :=
  (bindingA3 ov caller keys).bind (latestRowA3 ov caller)

/-- `OpenBindingPreserved`'s decision at its point: opening a miss (queued | being proved) is
refused exactly when its (caller, keys) binding names another row. -/
def openBindingA3 (ov : A3Overlay) (old : Row) (u : Update) : Bool :=
  if old.origin.kind == .miss && (u.state == .queued || u.state == .beingProved) then
    match bindingA3 ov old.caller old.origin.keys with
    | some id => id == old.id
    | none => true
  else true

def idempotencyKey (caller key : String) : List KeyAtom := [.text caller, .text key]

/-- `idempotentOrigin`'s point: K2's `.idempotency` binding of (caller, key) names the row of the
first request origin with that key; that row's head carries the origin (one origin per
(caller, id), every revision's origin = its row's). -/
def idempotentOriginA2 (ov : A3Overlay) (caller key : String) : Option Origin :=
  match ov.idempotency.find? (idempotencyKey caller key) with
  | some (.idempotency _ _ row) => (latestRowA3 ov caller row).map Row.origin
  | _ => none

def allocatedHasA2 (ov : A3Overlay) (id : String) : Bool := ov.points.allocated id

/-- SW-A1 `entryAt`: the oldest entry holding the identity (the point sidecars' entry map). -/
def entryAtA1 (ov : A3Overlay) (e : EntryId) : Option Entry :=
  ov.points.entries.get? (e.id, e.revision)

/-- SW-A1 `latestEntryRevision`: K2's `.entryHeads` item for `id` = its highest revision; no item
⇒ 0 (the frozen fold's start). -/
def latestEntryRevisionA1 (ov : A3Overlay) (id : String) : Nat :=
  match ov.entryHeads.find? [.text id] with
  | some (.entryHead identity) => identity.revision
  | _ => 0

/-- SW-A1 `.issue` receipt duplicate: the receipt's canonical print among every delivery's (the
print is injective: exact full receipt equality). -/
def deliveryDuplicateA1 (ov : A3Overlay) (receipt : Fvapi.Json.Value) : Bool :=
  ov.points.receipts.contains (Fvapi.Json.print receipt)

/-- SW-A1 C07: the receipt's exact entry tuple names an accepted identity. -/
def issueEntryRetainedA1 (ov : A3Overlay) (receipt : Fvapi.Json.Value) : Bool :=
  match entryKeyOf? (field receipt "entry") with
  | some key => ov.points.entries.contains key
  | none => false

/-- SW-A7 `AttemptAppend old a` from the prestate facts of `old`'s row: the appended event's shape
+ ordinal (`Hist.length`, O(1)), then its number's newest event (none ⇒ a new number = the
maximum + 1 at version 1). -/
def attemptAppendA7 (ov : A3Overlay) (old : Row) (a : Attempt) : Bool :=
  let f := ov.points.facts.get old.caller old.id
  a.shapeFast && (a.event == old.attempts.length + 1 &&
    match f.latest.get? a.number with
    | none => a.number == f.max + 1 && a.version == 1
    | some p => a.version == p.version + 1 && (a.claimed == p.claimed && a.expires == p.expires))

/-- `Row.Shape`'s conjuncts without its two history ones (`∀ a ∈ attempts, a.Shape`,
`EventsExact`). -/
def Row.ScalarShape (r : Row) : Prop :=
  r.caller = r.origin.caller ∧ r.id = r.origin.id ∧ Hex 32 r.id ∧
  0 < r.revision ∧ 0 < r.seq ∧ 0 < r.count ∧
  r.origin.created ≤ r.updated ∧ r.updated ≤ maxNumber ∧
  (r.entry.isSome = true ↔ r.state = .added) ∧
  (r.reason.isSome = true ↔ r.state = .declined) ∧
  (∀ s ∈ r.reason, Between 1 4096 s) ∧
  (r.origin.kind = .request → r.count = 1 ∧ r.resolved = none)

instance rowScalarShapeDecidable (r : Row) : Decidable r.ScalarShape := by
  unfold Row.ScalarShape Between
  infer_instance

/-- The successor's shape over a valid `old`: every scalar conjunct on the successor itself + the
appended attempt's shape and ordinal (`old`'s attempts satisfy both by `old.Valid`). -/
@[inline] def appendedShape (old next : Row) (appended : Option Attempt) : Bool :=
  Decidable.decide next.ScalarShape && match appended with
    | none => true
    | some a => a.shapeFast && a.event == old.attempts.length + 1

def updateShapeA7 (s : State) (old : Row) (u : Update) (now : Nat) : Bool :=
  appendedShape old (updateRow s old u now) u.attempt

def admitShapeA7 (s : State) (old : Row) (a : Admission) (now : Nat) : Bool :=
  appendedShape old (admitRow s old a now) a.attempt

/-- Every field = a section A twin (SW-A3, A2, A1, A5, A8, A4, A7). A plain literal: a field
cannot fall back to `StateOracle.frozen`'s scan unnoticed (the frozen oracle = the proof-side
reference, `FvapiProof.Store.A3Agrees.a3_agrees`). -/
def a3Oracle (state : State) (ov : A3Overlay) : StateOracle :=
  { latestRow := latestRowA3 ov
    coalescingRow := coalescingRowA3 ov
    openBinding := openBindingA3 ov
    idempotentOrigin := idempotentOriginA2 ov
    allocatedHas := allocatedHasA2 ov
    entryAt := entryAtA1 ov
    latestEntryRevision := latestEntryRevisionA1 ov
    deliveryDuplicate := deliveryDuplicateA1 ov
    issueEntryRetained := issueEntryRetainedA1 ov
    basisInvalid := basisInvalidA5 ov.basis state
    committedChallenge := committedChallengeA8 ov.gens
    descriptorHas := descriptorHasA8 ov.gens ov.descNew
    overflowing := overflowingNew state
    attemptAppend := attemptAppendA7 ov
    updateShape := updateShapeA7 state
    admitShape := admitShapeA7 state }

def a3Source : OracleSource A3Overlay := ⟨a3Oracle, A3Overlay.observe⟩

/-- The driver's construction checker: the K7 step checker with the `.attempts` positions read
from `ov` (the decision's tentative overlay = the proposal's). -/
def constructionValidA3 (gens : GenIndex) (base : State) (ov : A3Overlay) : ConstructionChecker :=
  fun hash input proposal cache => constructionValidStepK
    (expectedStreamGenerationBy ov.positions.first? (introducedGenerationIdx gens base proposal)
      proposal) hash input proposal cache

/-- SW-A6: the driver's construction checker = `constructionValidA3` with the NEW-root meaning over
the serial step's delta + SW-A7's exact row encoder (count = the tentative overlay's attempt facts;
`FvapiProof.Store.A6Meaning`). -/
def constructionValidA6 (gens : GenIndex) (base : State) (ov : A3Overlay) : ConstructionChecker :=
  fun hash input proposal cache => constructionValidA6K
    (expectedStreamGenerationBy ov.positions.first? (introducedGenerationIdx gens base proposal)
      proposal) (fun row => ov.points.facts.countAfter row) hash input proposal cache

/-- SW-A1 P17: `deliveryBinding`'s per-entry predicate verbatim on the one entry the payload's exact
`entry` tuple names (`entries` = the tentative overlay's entry map; identities are unique on a valid
proposal, so the frozen `any` = this one entry; `FvapiProof.Store.A1Bind`). -/
def deliveryBindingA1 (entries : EntryKey → Option Entry) (world : World)
    (payload : Fvapi.Json.Value) : Bool :=
  ((entryKeyOf? (field payload "entry")).bind entries).any fun entry =>
    Decidable.decide (entryValue entry.identity = field payload "entry" ∧
      textAt entry.payload "terms" = textAt payload "terms") &&
    ((Decidable.decide (field payload "offered" = .arr [field entry.payload "archive"]) &&
      (member payload "answer").all (fun reference =>
        (world.recordAt reference).all (fun answer =>
          Decidable.decide (textAt (field (field answer "result") "verification") "status" ≠
            "kernel_certificate")))) ||
      (member payload "answer").any (fun reference =>
        recordCheck world reference fun answer =>
          Decidable.decide (field (field answer "result") "entry" = field payload "entry" ∧
            textAt (field (field answer "result") "verification") "status" =
              "kernel_certificate" ∧
            field payload "offered" = .arr [field entry.payload "archive",
              field (field (field answer "result") "verification") "certificate"])))

/-- SW-A1: `crossRecordBy` with the delivery receipt's entry binding by key (`deliveryBindingA1`);
the receipt's audit + answer checks and every other kind unchanged. -/
def crossRecordA1 (gen : GenOracle) (entries : EntryKey → Option Entry) (hash : Hash)
    (state : State) (world : World) (kind : Kind) (payload : Fvapi.Json.Value) : Bool :=
  match kind with
  | .deliveryReceipt => recordCheck world (field payload "request") fun audit =>
      ["caller_id", "principal", "credential_id", "scope", "policy"].all (fun name =>
        Decidable.decide (field audit name = field payload name)) &&
      (member payload "answer").all (fun ref => recordCheck world ref fun answer =>
        Decidable.decide (field answer "request" = field payload "request" ∧
          textAt answer "caller_id" = textAt payload "caller_id")) &&
      deliveryBindingA1 entries world payload
  | _ => crossRecordBy gen hash state world kind payload

def recordCrossValidA1 (gen : GenOracle) (entries : EntryKey → Option Entry) (hash : Hash)
    (state : State) (world : World) (entry : CacheEntry) : Bool :=
  match entry.key.space with
  | .blob => true
  | .record =>
    match Fvapi.Json.decode entry.bytes.toByteArray with
    | .error _ => false
    | .ok envelope =>
      match kindOfName (textAt envelope "kind") with
      | none => false
      | some kind =>
        match decodeRecord kind entry.bytes with
        | .error _ => false
        | .ok payload => crossRecordA1 gen entries hash state world kind payload

/-- SW-A1: `constructionValidA6K` with P17's entry binding by key at both sites (the command values'
cross check + every reachable record's); every other conjunct, the visit, the keyed cache and the
order kept (K7's delivery step + A6's NEW-root meaning included). -/
def constructionValidA1K (gen : GenOracle) (count : Row → Nat) (entries : EntryKey → Option Entry)
    (hash : Hash) (input : CheckedInput) (proposal : State) (cache : ReadCache) : Bool :=
  let index := cacheIndexOf cache
  match (visitList hash (cacheSourceIdx index) [] (candidateRoots input proposal)).1 with
  | .error _ => false
  | .ok reachable =>
    let world := cacheWorldIdx index
    (commandValues input.command).all (fun value =>
        Decidable.decide (PayloadAdmissible value.1 value.2) &&
          crossRecordA1 gen entries hash proposal world value.1 value.2) &&
      ((proposal.authority.drop input.before.authority.length).flatMap Event.roots).all
        (logicalMeaningStep gen input.before proposal input.address world count) &&
      deliveryEventsStep input.before proposal input.address &&
      reachable.all (recordCrossValidA1 gen entries hash proposal world) &&
      Decidable.decide (ProvisionPayloadExact input.before input.command world) &&
      reachable.all (structuralCallerMatches world input.before.founder)

/-- SW-A1: the driver's construction checker = `constructionValidA6` with P17 by key over the
tentative overlay's entry map (the decision's overlay observed the step: exact for the proposal). -/
def constructionValidA1 (gens : GenIndex) (base : State) (ov : A3Overlay) : ConstructionChecker :=
  fun hash input proposal cache => constructionValidA1K
    (expectedStreamGenerationBy ov.positions.first? (introducedGenerationIdx gens base proposal)
      proposal) (fun row => ov.points.facts.countAfter row) (fun key => ov.points.entries.get? key)
      hash input proposal cache

/-- The driver's build: `prepareRecordsIdx` with the old row + its attempt positions read from
`ov` (the serial prestate's overlay). -/
def prepareRecordsA3 (gens : GenIndex) (base : State) (founder : String) (hash : Hash)
    (ov : A3Overlay) : State → CandidateData → State → Result → Except ReadError CandidateData :=
  prepareRecordsBy (fun _ => latestRowA3 ov)
    (fun state => expectedStreamGenerationBy ov.positions.first?
      (introducedGenerationIdx gens base state) state)
    (introducedGenerationIdx gens base) founder hash

/-- SW-A7 build: `prepareRecordsA3` with each NEW row's `attempt_count` from the prestate overlay's
attempt facts + its appended attempts (`AttemptFacts.countAfter`: 0 without attempts, else one
keyed facts lookup (an ordered-map path over the row keys) + the NEW suffix walk); tentative and
private to this build (the overlay observes accepted steps alone). -/
def prepareRecordsA7 (gens : GenIndex) (base : State) (founder : String) (hash : Hash)
    (ov : A3Overlay) : State → CandidateData → State → Result → Except ReadError CandidateData :=
  prepareRecordsCountBy (fun _ => latestRowA3 ov)
    (fun state => expectedStreamGenerationBy ov.positions.first?
      (introducedGenerationIdx gens base state) state)
    (introducedGenerationIdx gens base) (fun _ row => ov.points.facts.countAfter row) founder hash

end Fvapi.Store
