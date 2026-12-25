import FvapiSpec.Store
import Fvapi.Wire.Equality

/-! Review-round-1 contract witnesses; standalone audit target, not a shipped implementation. -/
namespace FvapiSpec.Store.Review1

open Fvapi.Json

def id (last : Char) : String := String.ofList (List.replicate 31 '0' ++ [last])
def digest (last : Char) : Digest := ⟨String.ofList (List.replicate 63 '0' ++ [last])⟩
def blob : BlobRef := ⟨digest '0', 0⟩
def actor : Actor := ⟨"founder", "founder", "key", blob, blob⟩
def context : Context := ⟨actor, 0, .null⟩
def keys : Keys := ⟨some "x", none, none⟩
def originA : Origin := ⟨"founder", id '1', .miss, keys, none, none, 0, 1⟩
def originB : Origin := ⟨"founder", id '2', .miss, keys, none, none, 0, 3⟩
def queuedA : Row := ⟨"founder", id '1', 1, originA, .queued, 1, none, [], none, none, 1, 0⟩
def declinedA : Row := { queuedA with
  revision := 2
  state := .declined
  reason := some "no"
  seq := 2 }
def queuedB : Row := ⟨"founder", id '2', 1, originB, .queued, 1, none, [], none, none, 3, 0⟩
def reopen : Update := ⟨context, id '1', 2, "claim", .beingProved, none, none, none, none⟩
def facts : Facts := ⟨0, []⟩
def missCloseMiss : State := {
  store := id '0'
  founder := "founder"
  generation := 3
  counters := ⟨3, 3, 2, 3, 0⟩
  origins := [originA, originB]
  revisions := [queuedA, declinedA, queuedB] }

/-- F4: A queued → declined, same-key B queued, attempted claim/reopen of A is rejected. -/
example : ¬ UpdateStructure missCloseMiss facts declinedA reopen := by
  simp [UpdateStructure, updateRow, Row.Shape, Hex, facts, declinedA, reopen, queuedA,
    originA, id, lowerHex]
  all_goals decide

def requestState : State := {
  store := id '0'
  founder := "founder"
  generation := 1
  counters := ⟨1, 1, 0, 1, 0⟩
  authority := [⟨1, 1, "request-created", "founder", []⟩] }
def impossibleBasis : Basis := ⟨id '0', 0, 1, 1, 0⟩

/-- F3: generation 0 cannot contain operation 1 of an already committed request. -/
example : ¬ impossibleBasis.ValidAt requestState := by
  unfold Basis.ValidAt
  decide

def selector (inode number : Nat) : Selector := ⟨inode, ⟨digest '0', 1⟩, number⟩
def pendingOne : Persistence := {
  live := ⟨[], [⟨1, "CURRENT", 11⟩]⟩
  files := []
  directories := [⟨1, [⟨1, "CURRENT", 11⟩], []⟩]
  selector := ⟨true, some (selector 10 0), some (selector 11 1), true, false⟩
  root := 1
  parent := 2
  lock := 3 }
def committedOne : Persistence := { pendingOne with
  selector := ⟨true, some (selector 11 1), none, false, true⟩ }

/-- F6: root durability seals generation 1 as the next replacement's old alternative. -/
example : PersistenceStep pendingOne committedOne := by
  apply PersistenceStep.rootBarrier
  exact ⟨⟨1, [⟨1, "CURRENT", 11⟩], []⟩, by simp [pendingOne], rfl, rfl⟩

def emptyFile : Inode := ⟨4, 1, .regular, []⟩
def abcFile : Inode := ⟨4, 1, .regular, [0x41, 0x42, 0x43]⟩
def prefixFile : Inode := ⟨4, 1, .regular, [0x41]⟩

/-- F7: one three-byte write permits the one-byte prefix, even without that write boundary. -/
example : Torn [emptyFile, abcFile] prefixFile := by
  refine ⟨abcFile, by simp, rfl, rfl, rfl, by decide, ?_⟩
  intro index byte observed
  cases index with
  | zero =>
      simp [prefixFile] at observed
      subst byte
      exact Or.inr ⟨abcFile, by simp, rfl⟩
  | succ n => simp [prefixFile] at observed

def admittedState : State := {
  store := id '0'
  founder := "founder"
  generation := 1
  counters := ⟨1, 1, 0, 0, 1⟩
  authority := [⟨1, 1, "admit", "founder", [.entry ⟨"demo", 1⟩]⟩] }

/-- F3: a catalog publication cannot be attributed to genesis. -/
example : ¬ (Basis.mk (id '0') 0 0 1 1).ValidAt admittedState := by
  unfold Basis.ValidAt
  decide

def stagedState : State := { requestState with
  counters := ⟨2, 2, 0, 2, 0⟩
  authority := requestState.authority ++ [⟨2, 2, "request-created", "founder", []⟩] }

example : (Basis.mk (id '0') 1 1 1 0).ValidAt requestState := by
  unfold Basis.ValidAt
  decide

example : (Basis.mk (id '0') 2 2 2 0).ValidAt stagedState := by
  unfold Basis.ValidAt
  decide

/-- F4: the dev policy is intentionally not a live U13 owner-law witness. -/
example : ¬ structuralPolicy.Laws := by
  intro law
  have impossible := law missCloseMiss declinedA reopen (by trivial)
    (by simp [Row.Open, declinedA])
  exact impossible.2 rfl

/-- F6: second replacement, without an intervening open, admits both generation1 and2. -/
def replacingTwo : SelectorWindow := { committedOne.selector with
  replacement := some (selector 12 2)
  renamed := true
  rootBarrier := false }
def oldImage : Image := ⟨[], [⟨1, "CURRENT", 11⟩]⟩
def newImage : Image := ⟨[], [⟨1, "CURRENT", 12⟩]⟩
def staleImage : Image := ⟨[], [⟨1, "CURRENT", 10⟩]⟩

example : SelectorCrashChoice replacingTwo 1 oldImage := by
  simp [SelectorCrashChoice, replacingTwo, committedOne, selector, Image.binding, oldImage]

example : SelectorCrashChoice replacingTwo 1 newImage := by
  simp [SelectorCrashChoice, replacingTwo, committedOne, selector, Image.binding, newImage]

example : ¬ SelectorCrashChoice replacingTwo 1 staleImage := by
  simp [SelectorCrashChoice, replacingTwo, committedOne, selector, Image.binding, staleImage]

def secondDirectoryWindow : DirectoryWindow :=
  ⟨1, [⟨1, "CURRENT", 11⟩], [[⟨1, "CURRENT", 12⟩]]⟩

example : DirectoryCrashChoice secondDirectoryWindow oldImage := by
  dsimp only [DirectoryCrashChoice]
  intro name
  refine ⟨[⟨1, "CURRENT", 11⟩], by simp [secondDirectoryWindow], ?_⟩
  simp [Image.binding, oldImage, secondDirectoryWindow]

example : DirectoryCrashChoice secondDirectoryWindow newImage := by
  dsimp only [DirectoryCrashChoice]
  intro name
  refine ⟨[⟨1, "CURRENT", 12⟩], by simp [secondDirectoryWindow], ?_⟩
  simp [Image.binding, newImage, secondDirectoryWindow]

/-- F7: all prefix lengths of the single write are permitted; a completed barrier stays exact. -/
example : Torn [emptyFile, abcFile] emptyFile := by
  refine ⟨abcFile, by simp, rfl, rfl, rfl, by decide, ?_⟩
  simp [emptyFile]

example : Torn [emptyFile, abcFile] ⟨4, 1, .regular, [0x41, 0x42]⟩ := by
  refine ⟨abcFile, by simp, rfl, rfl, rfl, by decide, ?_⟩
  intro index byte observed
  cases index with
  | zero => simp at observed; subst byte; exact Or.inr ⟨abcFile, by simp, rfl⟩
  | succ n => cases n with
    | zero => simp at observed; subst byte; exact Or.inr ⟨abcFile, by simp, rfl⟩
    | succ n => simp at observed

example : Torn [emptyFile, abcFile] abcFile := by
  refine ⟨abcFile, by simp, rfl, rfl, rfl, by decide, ?_⟩
  intro index byte observed
  exact Or.inr ⟨abcFile, by simp, observed⟩

example : ¬ FileCrashChoice ⟨4, some abcFile, []⟩ (some prefixFile) := by
  simp [FileCrashChoice, abcFile, prefixFile]

def rawProfile : Value := jsonObject [
  ("runtime", jsonObject [("sha256", .str (digest '4').hex)]),
  ("comparator", jsonObject [("sha256", .str (digest '1').hex),
    ("source_sha256", .str (digest '2').hex), ("targets", .arr [.str "Nat.add"])])]
def profileId : Value := .str ("sha256:" ++ (digest '0').hex)
def identityDescriptor (binary runtime : BlobRef) : Value := jsonObject [
  ("profile_id", profileId),
  ("build", jsonObject [("label", .str "svc"), ("binary", blobValue binary), ("runtime",
    blobValue runtime)]),
  ("comparator", jsonObject [("label", .str "cmp"), ("executable", blobValue ⟨digest '1', 1⟩),
    ("source", blobValue ⟨digest '2', 1⟩)])]
def capturedExecution : Value := jsonObject [("profile_id", profileId),
  ("build", jsonObject [("label", .str "svc"), ("binary", blobValue ⟨digest '3', 1⟩)]),
  ("runtime", blobValue ⟨digest '4', 1⟩),
  ("comparator", jsonObject [("label", .str "cmp"), ("executable", blobValue ⟨digest '1', 1⟩),
    ("source", blobValue ⟨digest '2', 1⟩), ("targets", .arr [.str "Nat.add"])])]
def targetSet (name : String) : Value := jsonObject [("targets", .arr [.str name])]

def expect (label : String) (wanted actual : Bool) : IO Unit := do
  unless wanted = actual do throw (IO.userError
    s!"review1 {label}: expected {wanted}, got {actual}")
  IO.println s!"review1 {label}: PASS"

def profileCheck (descriptor raw execution targets : Value) : Bool :=
  @decide (ProfileIdentities descriptor raw execution targets) (by
    unfold ProfileIdentities; infer_instance)

/- F1: executed specification predicates; no native_decide proof/axiom is introduced. -/
#eval expect "F1 positive" true (profileCheck (identityDescriptor ⟨digest '3', 1⟩ ⟨digest '4', 1⟩)
  rawProfile capturedExecution (targetSet "Nat.add"))
#eval expect "F1 build substitution" false (profileCheck (identityDescriptor ⟨digest '8', 1⟩
  ⟨digest '4', 1⟩)
  rawProfile capturedExecution (targetSet "Nat.add"))
#eval expect "F1 runtime substitution" false (profileCheck (identityDescriptor ⟨digest '3', 1⟩
  ⟨digest '8', 1⟩)
  rawProfile capturedExecution (targetSet "Nat.add"))
#eval expect "F1 targets substitution" false (profileCheck (identityDescriptor ⟨digest '3', 1⟩
  ⟨digest '4', 1⟩)
  rawProfile capturedExecution (targetSet "Nat.mul"))

/-- F2: the second bad digest/IO is not visited after the first unsupported child. -/
example (hash : Hash) (observed : ObjectObservations) (first second : ObjectRef)
    (valid : first.Valid)
    (unsupported : ObjectRead hash first (observed (objectKey first))
      (.error (.unsupported (.format "future")))) :
    VisitList hash observed [] [first, second] (.error (.unsupported (.format "future")))
      [objectKey first] := by
  exact .firstError (.firstError valid rfl unsupported)

example (hash : Hash) (observed : ObjectObservations) (first second : ObjectRef)
    (valid : first.Valid)
    (badDigest : ObjectRead hash first (observed (objectKey first)) (.error (.corrupt .digest))) :
    VisitList hash observed [] [first, second] (.error (.corrupt .digest)) [objectKey first] := by
  exact .firstError (.firstError valid rfl badDigest)

example (hash : Hash) (observed : ObjectObservations) (first second : ObjectRef)
    (valid : first.Valid) (io : observed (objectKey first) = .io "read" 5 none) :
    VisitList hash observed [] [first, second] (.error (.io "read" 5 none)) [objectKey first] := by
  apply VisitList.firstError
  apply Visit.firstError valid rfl
  rw [io]
  exact .io valid

/-- F8: an accepted typed provision cannot bypass a missing raw object. -/
example (policy : OwnerPolicy) (hash : Hash) (input : CheckedInput) (proposal : State)
    (result : Result) (reference : AnyRecordRef)
    (accepted : Apply policy input.before input.command input.facts proposal (.ok result))
    (roots : candidateRoots input proposal = [.record reference, .record reference])
    (valid : reference.Valid) (missing : input.objects (objectKey (.record reference)) = .missing) :
    PublicDecision policy hash input (.error (.object (.corrupt .node))) [objectKey (.record
      reference)] := by
  apply PublicDecision.objectError accepted
  rw [roots]
  apply VisitList.firstError
  apply Visit.firstError (ref := .record reference) valid rfl
  rw [missing]
  exact .missing valid

/-- F8: a wrong receipt→audit/answer association is command-local, not deferred to commit. -/
example (policy : OwnerPolicy) (hash : Hash) (input : CheckedInput) (proposal : State)
    (result : Result) (cache : ReadCache) (reads : List ObjectKey)
    (accepted : Apply policy input.before input.command input.facts proposal (.ok result))
    (loaded : VisitList hash input.objects [] (candidateRoots input proposal) (.ok cache) reads)
    (foreignReceipt : ¬ DeliveryEventExact proposal input.address) :
    PublicDecision policy hash input (.error (.semantic .callerReference)) reads := by
  apply PublicDecision.constructionError accepted loaded
  intro valid
  obtain ⟨world, _, _, _, _, delivery, _⟩ := valid
  exact foreignReceipt delivery

def entryIdentity : EntryId := ⟨"demo", 1⟩
def ref (kind : Kind) (last : Char) : AnyRecordRef := ⟨kind, digest last, 1⟩
def attempt : Attempt := ⟨1, 1, 1, .active, 0, 1, none⟩
def attemptedRow : Row := { queuedA with revision := 2, attempts := [attempt] }
def streamsState : State := {
  store := id '0'
  founder := "founder"
  generation := 3
  counters := ⟨3, 2, 0, 2, 1⟩
  authority := [⟨1, 1, "provision", "founder", [.descriptor (ref .verificationProfile '8')]⟩,
    ⟨2, 2, "admit", "founder", [.admission entryIdentity]⟩,
    ⟨3, 3, "row-update", "founder", [.row "founder" (id '1') 2]⟩]
  revisions := [queuedA, attemptedRow] }
def segmentPayloadFor (stream : Stream) (generation first : Nat) (items : List Value) : Value :=
  jsonObject [("stream", streamValue stream), ("generation", .int generation),
    ("first", .int first), ("last", .int first), ("count", .int 1), ("items", .arr items)]
def authorityBlocks : List Block := [⟨.authority, ⟨1, 1, 1⟩, ref .segment '1'⟩,
  ⟨.authority, ⟨2, 2, 1⟩, ref .segment '2'⟩, ⟨.authority, ⟨3, 3, 1⟩, ref .segment '3'⟩]
def authorityDirectory : Directory := .leaf ⟨digest '0', 1⟩ .authority ⟨1, 3, 3⟩ authorityBlocks
def evidenceDirectory : Directory := .leaf ⟨digest '4', 1⟩ (.evidence entryIdentity) ⟨1, 1, 1⟩
  [⟨.evidence entryIdentity, ⟨1, 1, 1⟩, ref .segment '5'⟩]
def attemptDirectory : Directory := .leaf ⟨digest '6', 1⟩ (.attempts "founder" (id '1')) ⟨1, 1, 1⟩
  [⟨.attempts "founder" (id '1'), ⟨1, 1, 1⟩, ref .segment '7'⟩]
def projectionWorld : World := {
  bytes := fun _ => none
  records := fun record =>
    if record = ref .segment '1' then some (segmentPayloadFor .authority 1 1 [])
    else if record = ref .segment '2' then some (segmentPayloadFor .authority 2 2
      [jsonObject [("entry", refValue (ref .entryRevision '9'))]])
    else if record = ref .segment '3' then some (segmentPayloadFor .authority 3 3
      [jsonObject [("row", refValue (ref .rowRevision 'a'))]])
    else if record = authorityDirectory.ref.erase then some (jsonObject [
      ("children", .arr authorityDirectory.childrenValue)])
    else if record = ref .entryRevision '9' then some (jsonObject [
      ("admission", refValue (ref .admissionReceipt 'b'))])
    else if record = ref .admissionReceipt 'b' then some (jsonObject [
      ("evidence", jsonObject [("root", refValue evidenceDirectory.ref.erase)])])
    else if record = ref .rowRevision 'a' then some (jsonObject [
      ("attempts", jsonObject [("root", refValue attemptDirectory.ref.erase)])])
    else if record = evidenceDirectory.ref.erase then some (jsonObject [
      ("children", .arr evidenceDirectory.childrenValue)])
    else if record = attemptDirectory.ref.erase then some (jsonObject [
      ("children", .arr attemptDirectory.childrenValue)])
    else if record = ref .segment '5' then some (segmentPayloadFor (.evidence entryIdentity) 2 1 [])
    else if record = ref .segment '7' then some (segmentPayloadFor (.attempts "founder"
      (id '1')) 3 1 [])
    else none }

def blockDecision (state : State) (world : World) (stream : Stream) (block : Block) :
    Decidable (BlockGeneration state world stream block) := by
  unfold BlockGeneration
  cases observed : world.records block.ref with
  | none => infer_instance
  | some segment =>
      dsimp only
      by_cases kind : block.ref.kind = .segment
      · rw [ite_eq_left kind]
        infer_instance
      · rw [ite_eq_right kind]
        cases stream <;> infer_instance

def historyCheck (state : State) (world : World) (stream : Stream) (directory : Directory) :
  Bool := by
  letI (block : Block) : Decidable (BlockGeneration state world stream block) :=
    blockDecision state world stream block
  exact @decide (HistoryGenerations state world stream directory) (by
    unfold HistoryGenerations; infer_instance)

/- F5: actual own-block generation predicate, with nested evidence/attempt refs in the world. -/
#eval expect "F5 authority generations1-3" true
  (historyCheck streamsState projectionWorld .authority authorityDirectory)
#eval expect "F5 evidence local ordinal1 generation2" true
  (historyCheck streamsState projectionWorld (.evidence entryIdentity) evidenceDirectory)
#eval expect "F5 attempt local ordinal1 generation3" true
  (historyCheck streamsState projectionWorld (.attempts "founder" (id '1')) attemptDirectory)

/-- F8: a builder dropping an authoritative item cannot satisfy the bound checkpoint target. -/
example (state : State) (kind : IndexKind) (items : List IndexItem) (missing : IndexItem)
    (authorityMember : IndexDenotes state kind missing) (dropped : missing ∉ items) :
    ¬ IndexExact state kind items := by
  intro exact
  exact dropped ((exact.2.2 missing).mpr authorityMember)

/-- F8: the actual seek field cannot implement always-none for an in-range declarative path. -/
example (surface : PureSurface) (directory : Directory) (position : Nat)
    (path : List (RecordRef .historyNode)) (block : Block)
    (valid : directory.RootValid) (found : Seek position directory path block)
    (binding : HistoryExactFor surface) (alwaysNone : surface.seek directory position = none) :
      False := by
  have actual := ((binding.2 directory position valid).2 path block).mpr found
  rw [alwaysNone] at actual
  cases actual

def cursorContext : CursorContext := {
  store := id '0'
  instanceId := id '0'
  collectionId := id '1'
  generation := 0
  root := Fixtures.genesisReference
  caller := "founder"
  purpose := .answers
  consumingRoute := "answers"
  filters := jsonObject []
  resource := none
  orderVersion := 1 }

/-- F8: transport limit cannot become part of immutable semantic filters. -/
example : ¬ ({ cursorContext with filters := jsonObject [("limit", .int 1)] } :
  CursorContext).Valid := by
  simp [CursorContext.Valid, cursorContext, purposeFilterSchema, Denotes, jsonObject]

/-- F8: a page wrapper cannot substitute a newer-state item for its one bound old item. -/
example (pin : PinnedCollection) (old newer : Value) (budget now : Nat)
    (encodedSize : List Value → Bool → Nat) (bound : pin.items = [old]) (different : newer ≠ old) :
    ¬ PinnedPage pin [] now none 1 budget encodedSize (.ok ⟨[newer], none, 1⟩) := by
  intro page
  cases page with
  | first _ _ exact =>
      have item := exact.2.2.2.2.2.1
      have equal : newer = old := by simpa [bound] using item
      exact different equal
  | continued _ handle _ _ => cases handle

end FvapiSpec.Store.Review1
