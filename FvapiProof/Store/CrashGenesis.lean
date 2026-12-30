import FvapiProof.Json.Emit
import FvapiProof.Json.Size
import FvapiProof.Store.BuiltRecord
import FvapiProof.Store.Formats.Bounds
import FvapiProof.Store.N4Spine
import FvapiProof.Store.NodeText
import FvapiProof.Store.StartupRetain

open private Fvapi.Store.viewValue Fvapi.Store.compatibility from Fvapi.Store.Seal
open private Fvapi.Store.req Fvapi.Store.opt from Fvapi.Store.Payloads

/-! U4B, B5: an init's first root can always be sealed (contract `docs/contracts/U4B-native.md` §
4): its one record is admissible + reads back, whatever the store is called. -/
namespace FvapiProof.Store.CrashGenesis

open Fvapi.Json Fvapi.Store

/-! The first generation's record, its keys in order. -/

abbrev head : Value := .obj [("blocks", .int 0), ("count", .int 0)]

abbrev view : Value := .obj [("covered_operation", .int 0), ("tail_bytes", .int 0),
  ("tail_count", .int 0)]

abbrev views : Value := .obj [("digest", view), ("entries", view), ("entry-heads", view),
  ("idempotency", view), ("open-miss", view), ("rows", view), ("spec", view), ("subject", view)]

abbrev format : Value := .obj [("authority", .str "effects-v1"), ("commit", .str "root-last-v1"),
  ("format", .str "fvapi.store.write.v1"), ("history", .str "append128-v1"),
  ("lock", .str "flock-v1"), ("namespace", .str "sha256-v1"), ("requires", .arr []),
  ("version", .int 1)]

def genesis (founder store : String) (now : Nat) : Value :=
  .obj [("answers", head), ("authority", head), ("caller_id", .str founder),
    ("catalog_revision", .int 0), ("changes", head), ("compatibility", format),
    ("created_ms", .int now), ("last_answer", .int 0), ("last_change_seq", .int 0),
    ("last_operation", .int 0), ("last_request", .int 0), ("number", .int 0), ("requests", head),
    ("store_id", .str store), ("views", views)]

theorem genesis_is (founder store : String) (now : Nat) :
    generationValue founder { store, founder, generation := 0, counters := {} } {} none now =
      genesis founder store now := by
  simp [generationValue, genesis, Fvapi.Store.compatibility, Fvapi.Store.viewValue, headValue,
    optionalValue, indexKinds, indexName, IndexViews.get, Value.object, Value.sortMembers,
    List.mergeSort, List.MergeSort.Internal.splitInTwo, List.splitAt, List.splitAt.go]

variable {founder store : String} {now : Nat}

theorem genesis_admissible (storeValid : ScalarDenotes .id128 (.str store))
    (founderValid : ScalarDenotes .token (.str founder)) (clock : now ≤ maxNumber) :
    PayloadAdmissible .generation (genesis founder store now) := by
  have number : Denotes (.scalar .number) (.int now) := by
    show 0 ≤ (now : Int) ∧ (now : Int) ≤ maxNumber
    omega
  have zero : Denotes (.scalar .number) (.int 0) := by decide
  have headIs : Denotes headSchema head := by decide
  have formatIs : Denotes compatibilitySchema format := by decide
  have viewsAre : Denotes (.record (indexNames.map fun name => required name viewSchema)) views :=
    by
    decide
  refine ⟨⟨?_, ?_, founderValid, storeValid, zero, rfl, formatIs, zero, zero, zero, zero, zero,
    headIs, headIs, headIs, headIs, viewsAre, number, trivial⟩, ?_⟩
  · show (["answers", "authority", "caller_id", "catalog_revision", "changes", "compatibility",
      "created_ms", "last_answer", "last_change_seq", "last_operation", "last_request", "number",
      "requests", "store_id", "views"] : List String).Nodup
    decide
  · intro kv inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> exact List.mem_of_elem_eq_true rfl
  · have viewed : field (genesis founder store now) "views" = views := rfl
    have still : numberAt (genesis founder store now) "last_operation" = 0 := rfl
    have local' : HeadLocal head := by decide
    refine ⟨?_, fun pair inside => ?_, ?_, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
    · show false = true ↔ (0 : Nat) ≠ 0
      decide
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl <;> exact ⟨local', rfl⟩
    · rw [viewed, still]
      decide
    · rw [viewed]
      decide

theorem envelope_valid (storeValid : ScalarDenotes .id128 (.str store))
    (founderValid : ScalarDenotes .token (.str founder)) (clock : now ≤ maxNumber) :
    Fvapi.Json.valid (makeEnvelope .generation (genesis founder store now)) = true := by
  have storeSize : store.utf8ByteSize = 32 := storeValid.1
  have founderSize : founder.utf8ByteSize ≤ 128 := founderValid.1.2
  rw [FvapiProof.Store.NodeText.envelope_sorted]
  simp only [maxNumber] at clock
  simp [genesis, valid, maxDepth, validIn, validMembers, validList, maxStringBytes, maxInt,
    kindName]
  repeat' apply And.intro
  all_goals first | decide | exact decide_eq_true (by omega)

theorem envelope_denotes {schema : Schema} {payload : Value} (is : Denotes schema payload) :
    Denotes (envelopeSchema schema) (makeEnvelope .generation payload) := by
  rw [FvapiProof.Store.NodeText.envelope_sorted]
  have format : Denotes (.scalar .label) (.str "fvapi.store.v1") := by decide
  have kind : Denotes (.scalar .ident) (.str (kindName .generation)) := by decide
  have version : Denotes (.scalar .positive) (.int 1) := by decide
  have requires : Denotes (.array 0 32 (.scalar .ident)) (.arr []) := by decide
  refine ⟨?_, ?_, format, kind, version, requires, is, trivial⟩
  · show (["format", "kind", "payload", "requires", "version"] : List String).Nodup
    decide
  · intro kv inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl <;> exact List.mem_of_elem_eq_true rfl

/-- It is written + read back as it is. -/
theorem genesis_built (storeValid : ScalarDenotes .id128 (.str store))
    (founderValid : ScalarDenotes .token (.str founder)) (clock : now ≤ maxNumber) :
    decodeBuilt .generation (genesis founder store now)
      (encodeRecord .generation (genesis founder store now)) = .ok (genesis founder store now) := by
  unfold decodeBuilt
  simp only [envelope_valid storeValid founderValid clock,
    envelope_denotes (schema := .object) (payload := genesis founder store now) trivial,
    genesis_admissible storeValid founderValid clock, and_self, ↓reduceIte]

theorem genesis_size (storeValid : ScalarDenotes .id128 (.str store))
    (founderValid : ScalarDenotes .token (.str founder)) (clock : now ≤ maxNumber) :
    1 ≤ (encodeRecord .generation (genesis founder store now)).size ∧
      (encodeRecord .generation (genesis founder store now)).size ≤ maxNumber := by
  have whole := envelope_denotes (genesis_admissible storeValid founderValid clock).1
  have short := Formats.schema_length_bound _ _ (by decide) ((Formats.schema_exact _ _).mp whole)
  rw [← FvapiProof.Json.Emit.print_text] at short
  refine ⟨?_, Nat.le_trans short (by decide)⟩
  show 1 ≤ (Fvapi.Json.print _).size
  rw [← FvapiProof.Json.Size.printSize_eq, FvapiProof.Store.NodeText.envelope_sorted]
  unfold Fvapi.Json.printSize
  omega

theorem genesis_edges : valueEdges (.record .generation (genesis founder store now)) = [] := by
  simp [valueEdges, payloadEdges, genesis, referencesMembers, references, referencesList,
    objectRefOf,
    member]

/-- The root of an empty store can be sealed. -/
theorem genesis_total {hash : Hash} (shape : FvapiSpec.Store.Formats.HashShape hash)
    (storeValid : ScalarDenotes .id128 (.str store))
    (founderValid : ScalarDenotes .token (.str founder)) (clock : now ≤ maxNumber) :
    ∃ root, sealGenesisLive founder hash store now = .ok root := by
  have built := genesis_built storeValid founderValid clock
  obtain ⟨some', small⟩ := genesis_size storeValid founderValid clock
  have record := built
  rw [FvapiProof.Store.BuiltRecord.decodeBuilt_eq] at record
  have valid : (FvapiProof.Store.N4Spine.recordRef hash .generation
      (genesis founder store now)).Valid := ⟨shape _ small, some', small⟩
  obtain ⟨after, put, _⟩ := FvapiProof.Store.StartupRetain.put_record_ok {} hash .generation
    (genesis founder store now) _ rfl ⟨_, record⟩ valid (fun _ there => by cases there)
  obtain ⟨-, -, -, held⟩ := FvapiProof.Store.N4Spine.putRecord_held put
  have read : readObject hash (.record (FvapiProof.Store.N4Spine.recordRef hash .generation
      (genesis founder store now)))
        (.bytes (encodeRecord .generation (genesis founder store now))) =
        .ok (.record .generation (genesis founder store now)) := by
    unfold readObject
    rw [ite_eq_right (not_not_intro (show ObjectRef.Valid (.record _) from valid))]
    have size : (encodeRecord .generation (genesis founder store now)).size = (ObjectRef.record
        (FvapiProof.Store.N4Spine.recordRef hash .generation (genesis founder store now))).bytes :=
          rfl
    have digest : hash (encodeRecord .generation (genesis founder store now)) = (ObjectRef.record
        (FvapiProof.Store.N4Spine.recordRef hash .generation (genesis founder store now))).digest :=
          rfl
    dsimp only
    rw [ite_eq_right (not_not_intro size), ite_eq_right (not_not_intro digest)]
    show (decodeRecord .generation _).map _ = _
    rw [record]
    rfl
  have walk : ∃ cache found, traverseLive hash after.observe {} addressKeyBudget {}
      [.enter (.record (FvapiProof.Store.N4Spine.recordRef hash .generation
        (genesis founder store now)))] [] = (.ok cache, found) := by
    obtain ⟨n, budget⟩ : ∃ n, addressKeyBudget = n + 1 := ⟨_, rfl⟩
    rw [budget, traverseLive]
    rw [ite_eq_right (not_not_intro (show ObjectRef.Valid (.record _) from valid))]
    have free : ∀ key, ({} : LiveSet).find? key = none := fun key => by simp [LiveSet.find?]
    have new : ∀ key, ({} : FastCache).find? key = none := fun key => by simp [FastCache.find?]
    dsimp only
    rw [free, new]
    dsimp only
    unfold FvapiProof.Store.N4Spine.recordRef at read ⊢
    rw [held, read]
    dsimp only
    rw [genesis_edges, List.map_nil, List.nil_append, traverseLive, traverseLive]
    exact ⟨_, _, rfl⟩
  obtain ⟨cache, found, walk⟩ := walk
  unfold sealGenesisLive finishLive
  unfold FvapiProof.Store.N4Spine.recordRef at walk
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.map_none, Option.getD_none, genesis_is,
    put,
    walk, bind, Except.bind]
  exact ⟨_, rfl⟩

end FvapiProof.Store.CrashGenesis
