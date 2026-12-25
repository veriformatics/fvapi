import FvapiProof.Store.SurfaceIndex

open private FvapiSpec.Store.req from FvapiSpec.Store.Payloads

namespace FvapiProof.Store.CheckpointCounterexample

open FvapiSpec.Store FvapiSpec.StoreModel Fvapi.Json

private def id (last : Char) : String := String.ofList (List.replicate 31 '0' ++ [last])
private def digest : Digest := ⟨String.ofList (List.replicate 64 '0')⟩
private def blob : BlobRef := ⟨digest, 0⟩
private def keys : Keys := ⟨some "x", none, none⟩
private def content : Value := .obj [
  ("caller_id", .str "founder"), ("route", .str "lookup"), ("body_mode", .str "json"),
  ("captures", blobValue blob), ("query", blobValue blob), ("body", blobValue blob)]
private def context : Context := ⟨⟨"founder", "founder", "key", blob, blob⟩, 0, content⟩
private def audit (ordinal : Nat) : Audit := ⟨ordinal, context, "lookup", 404, "miss"⟩
private def origin (last : Char) (request : Nat) : Origin :=
  ⟨"founder", id last, .miss, keys, none, none, 0, request⟩
private def rowA : Row :=
  ⟨"founder", id '1', 1, origin '1' 1, .queued, 1, none, [], none, none, 1, 0⟩
private def rowB : Row :=
  ⟨"founder", id '2', 1, origin '2' 2, .queued, 1, none, [], none, none, 2, 0⟩
private def closedA : Row := { rowA with
  revision := 2, state := .declined, reason := some "closed", seq := 3 }
private def answer (last : Char) (request : Nat) : Answer :=
  ⟨"founder", id last, request, 0, ⟨id '0', 0, 0, 0, 0⟩, .lookup keys none⟩
private def firstEvent : Event := ⟨1, 1, "lookup-miss-new", "founder",
  [.audit 1, .origin "founder" (id '1'), .row "founder" (id '1') 1,
    .answer "founder" (id '3')]⟩
private def secondEvent : Event := ⟨2, 1, "lookup-miss-new", "founder",
  [.audit 2, .origin "founder" (id '2'), .row "founder" (id '2') 1,
    .answer "founder" (id '4')]⟩
private def thirdEvent : Event := ⟨3, 1, "row-update", "founder",
  [.audit 3, .row "founder" (id '1') 2]⟩

def state : State := {
  store := id '0'
  founder := "founder"
  generation := 1
  counters := ⟨3, 3, 2, 3, 0⟩
  origins := [origin '1' 1, origin '2' 2]
  revisions := [rowA, rowB, closedA]
  audits := [audit 1, audit 2, audit 3]
  answers := [answer '3' 1, answer '4' 2]
  authority := [firstEvent, secondEvent, thirdEvent] }

theorem contentValid : PayloadAdmissible .requestContent content := by
  simp [PayloadAdmissible, payloadSchema, contentPayload, payload, FvapiSpec.Store.req, atom,
    required, enumeration, FvapiSpec.Store.literal, blobSchema, Denotes, FieldsDenote,
    BranchDenotes, ScalarDenotes, Between, Hex, member, content, blobValue, blob, digest,
    PayloadLocal, textAt, bodyMode, field, numberAt, maxNumber, jsonObject, routeNames]
  decide

theorem authorityValid : AuthorityExact state := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro family member
    have bound : family < 8 := List.mem_range.mp member
    have cases : family = 0 ∨ family = 1 ∨ family = 2 ∨ family = 3 ∨ family = 4 ∨
        family = 5 ∨ family = 6 ∨ family = 7 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro event member
    simp only [state, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;>
      simp [Event.Valid, firstEvent, secondEvent, thirdEvent, logicalFamily, ScalarDenotes,
        Between] <;> decide

theorem contextValid : context.Valid "lookup" := by
  refine ⟨?_, by decide, contentValid, rfl⟩
  simp [Actor.Valid, context, blob, digest, BlobRef.Valid, Hex, ScalarDenotes,
    Between, maxNumber]
  decide

theorem currentUnique : ∀ a b, a ∈ currentRows state → b ∈ currentRows state →
    a.origin.kind = .miss → b.origin.kind = .miss → a.Open → b.Open → a.caller = b.caller →
      a.origin.keys = b.origin.keys → a.id = b.id := by
  have current : currentRows state = [rowB, closedA] := by rfl
  intro a b left right _ _ openedA openedB _ _
  rw [current] at left right
  simp only [List.mem_cons, List.not_mem_nil, or_false] at left right
  rcases left with rfl | rfl <;> rcases right with rfl | rfl
  · rfl
  · simp [Row.Open, closedA] at openedB
  · simp [Row.Open, closedA] at openedA
  · rfl

theorem stateInvalid : ¬ state.Valid := by
  intro valid
  have history := FvapiProof.Store.Model.stateOpenMissHistory state valid
  have conflicting := history 2 (by decide)
  have same := conflicting rowA rowB (by decide) (by decide) rfl rfl
    (Or.inl rfl) (Or.inl rfl) rfl rfl
  have different : rowA.id ≠ rowB.id := by decide
  exact different same

private def firstItem : Fvapi.Store.IndexItem :=
  .openMiss "founder" (fromKeys keys) (id '1') 1

private def secondItem : Fvapi.Store.IndexItem :=
  .openMiss "founder" (fromKeys keys) (id '2') 1

theorem prefixCandidates :
    Fvapi.Store.indexCandidates (Fvapi.Store.restrict (fromState state) 2) .openMiss =
      [firstItem, secondItem] := by rfl

theorem prefixIndex :
    Fvapi.Store.index (Fvapi.Store.restrict (fromState state) 2) .openMiss =
      [firstItem, secondItem] := by
  rw [Fvapi.Store.index, prefixCandidates]
  have erased : [firstItem, secondItem].eraseDups = [firstItem, secondItem] := by rfl
  rw [erased]
  simp [Fvapi.Store.indexKey, firstItem, secondItem, Fvapi.Store.KeyLess,
    Fvapi.Store.AtomLess, Fvapi.Store.optionAtom, fromKeys, keys]

def checkpoint : Fvapi.Store.Checkpoint := {
  kind := .openMiss
  covered := 2
  source := (fromState state).authority.take 2
  chunks := [[firstItem, secondItem]]
  tail := (fromState state).authority.drop 2 }

theorem actualCheckpoint :
    Fvapi.Store.checkpoint (fun _ => .null) (fromState state) .openMiss 2 100 100 =
      .ok checkpoint := by
  unfold Fvapi.Store.checkpoint
  split
  · rw [prefixIndex]
    rfl
  · rename_i refused
    exact False.elim (refused (by decide))

theorem checkpointWrong :
    ¬ CheckpointExact (fun _ => .null) state (toCheckpoint checkpoint) 100 100 := by
  intro exactness
  have unique := exactness.2.2.2.2.2.1.1
  simp [toCheckpoint, checkpoint, firstItem, secondItem, toIndexItem, indexKey] at unique

def limits : Limits := ⟨100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100, 100⟩

theorem requestValid : limits.Valid ∧ CheckpointRequest (fun _ => .null) state 2 limits := by
  constructor
  · simp [Limits.Valid, limits, maxNumber]
  · unfold CheckpointRequest
    decide

theorem historicalPrefixRejected :
    ¬ state.Valid ∧ OpenMissUnique state ∧
      Fvapi.Store.checkpoint (fun _ => .null) (fromState state) .openMiss 2 100 100 =
        .ok checkpoint ∧
      ¬ CheckpointExact (fun _ => .null) state (toCheckpoint checkpoint) 100 100 :=
  ⟨stateInvalid, currentUnique, actualCheckpoint, checkpointWrong⟩

#print axioms historicalPrefixRejected
#print axioms requestValid
#print axioms stateInvalid
#print axioms actualCheckpoint
#print axioms checkpointWrong

end FvapiProof.Store.CheckpointCounterexample
