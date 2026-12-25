import FvapiProof.Store.StartupViews
import FvapiProof.Store.StartupCurrent

open private Fvapi.Store.Startup.chunkOccupancy Fvapi.Store.Startup.view Fvapi.Store.Startup.graph
  Fvapi.Store.Startup.required Fvapi.Store.Startup.history Fvapi.Store.Startup.record
  from Fvapi.Store.Startup

/-! S3 completeness, views: a reviewed `ViewRepresentation` is a view `reconstruct` accepts.
The do-notation steps go forward through `bind_into` / `guard_into` / `forIn_into`. -/
namespace FvapiProof.Store.StartupViewsComplete

open FvapiSpec.Store Fvapi.Json

theorem bind_into {ε α β : Type} {P : β → Prop} {e : Except ε α} {f : α → Except ε β} {a : α}
    (first : e = .ok a) (rest : ∃ b, f a = .ok b ∧ P b) : ∃ b, (e >>= f) = .ok b ∧ P b := by
  rw [first]
  exact rest

/-- A do-notation guard `if c then graph` before the rest `k` (a join point), passed. -/
theorem guard_into {β : Type} {P : β → Prop} {c : Prop} [Decidable c]
    {k : PUnit → Except Fvapi.Store.ReadError β} (pass : ¬c) (rest : ∃ b, k () = .ok b ∧ P b) :
    ∃ b, (have jp := k; if c then Fvapi.Store.Startup.graph >>= jp else jp ()) = .ok b ∧ P b := by
  simp only [pass, reduceIte]
  exact rest

theorem forIn_into {α β γ : Type} {P : γ → Prop}
    {f : α → β → Except Fvapi.Store.ReadError (ForInStep β)}
    {g : β → Except Fvapi.Store.ReadError γ} (rest : ∀ out, ∃ b, g out = .ok b ∧ P b) :
    ∀ (xs : List α) (init : β), (∀ x ∈ xs, ∀ acc, ∃ next, f x acc = .ok (.yield next)) →
      ∃ b, (forIn xs init f >>= g) = .ok b ∧ P b
  | [], init, _ => by
    rw [List.forIn_nil]
    exact rest init
  | x :: more, init, step => by
    obtain ⟨next, nextAt⟩ := step x (List.mem_cons_self ..) init
    rw [List.forIn_cons, nextAt]
    exact forIn_into rest more next fun y inside => step y (List.mem_cons_of_mem _ inside)

theorem optional_member {fields : List Field} {parent : Value} {name : String} {schema : Schema}
    (shape : FieldsDenote fields parent) (included : optional name schema ∈ fields)
    {child : Value} (found : member parent name = some child) : Denotes schema child := by
  induction fields with
  | nil => simp at included
  | cons head rest ih =>
    obtain ⟨headName, needed, headSchema⟩ := head
    simp only [FieldsDenote] at shape
    rcases List.mem_cons.mp included with same | later
    · cases same
      simpa only [found] using shape.1
    · exact ih shape.2 later

/-- A value denoting an index-checkpoint reference names an index-checkpoint record. -/
theorem checkpoint_ref {v : Value} (shape : Denotes (refSchema .indexCheckpoint) v) :
    ∃ ref : Fvapi.Store.AnyRecordRef, Fvapi.Store.objectRefOf v = some (.record ref) ∧
      ref.kind = .indexCheckpoint := by
  cases v with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj members =>
    have fields := shape.2.2
    obtain ⟨tagValue, tagAt, tagShape⟩ := FvapiProof.Store.Startup.required_member fields
      (show required "kind" (literal (kindName .indexCheckpoint)) ∈ _ from List.mem_cons_self ..)
    obtain ⟨hashValue, hashAt, hashShape⟩ := FvapiProof.Store.Startup.required_member fields
      (show required "sha256" (atom .sha256) ∈ _ from
        List.mem_cons_of_mem _ (List.mem_cons_self ..))
    obtain ⟨sizeValue, sizeAt, sizeShape⟩ := FvapiProof.Store.Startup.required_member fields
      (show required "bytes" (atom .positive) ∈ _ from
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    cases tagValue <;>
      simp only [FvapiSpec.Store.literal, atom, Denotes, ScalarDenotes] at tagShape
    rename_i tag
    cases hashValue <;> simp only [atom, Denotes, ScalarDenotes] at hashShape
    rename_i hash
    cases sizeValue <;> simp only [atom, Denotes, ScalarDenotes] at sizeShape
    rename_i size
    subst tagShape
    have hashP : Fvapi.Store.member (.obj members) "sha256" = some (.str hash) := hashAt
    have sizeP : Fvapi.Store.member (.obj members) "bytes" = some (.int size) := sizeAt
    have tagP : Fvapi.Store.member (.obj members) "kind" =
        some (.str (kindName .indexCheckpoint)) := tagAt
    have named : Fvapi.Store.kindOfName (kindName .indexCheckpoint) =
        some .indexCheckpoint := rfl
    refine ⟨⟨.indexCheckpoint, ⟨hash⟩, size.toNat⟩, ?_, rfl⟩
    simp [Fvapi.Store.objectRefOf, hashP, sizeP, tagP, named]

/-- The generation payload's schema fixes each view's checkpoint reference to an
index-checkpoint record. -/
theorem checkpoint_kind {generation : Value}
    (shape : Denotes (payloadSchema .generation) generation) {name : String}
    (named : name ∈ indexNames) {reference : Value}
    (found : member (field (field generation "views") name) "checkpoint" = some reference) :
    ∃ ref : Fvapi.Store.AnyRecordRef, Fvapi.Store.objectRefOf reference = some (.record ref) ∧
      ref.kind = .indexCheckpoint := by
  cases generation with
  | null | bool _ | int _ | str _ | arr _ => cases shape
  | obj members =>
    obtain ⟨views, viewsAt, viewsShape⟩ := FvapiProof.Store.Startup.required_member shape.2.2
      (show required "views" (.record (indexNames.map fun n => required n viewSchema)) ∈ _ from
        List.mem_of_getElem? (i := 14) rfl)
    cases views with
    | null | bool _ | int _ | str _ | arr _ => cases viewsShape
    | obj entries =>
      obtain ⟨view, viewAt, viewShape⟩ := FvapiProof.Store.Startup.required_member
        viewsShape.2.2 (show required name viewSchema ∈
          indexNames.map (fun n => required n viewSchema) from List.mem_map_of_mem named)
      cases view with
      | null | bool _ | int _ | str _ | arr _ => cases viewShape
      | obj parts =>
        have viewField : field (field (.obj members) "views") name = .obj parts := by
          simp only [field, viewsAt, viewAt, Option.getD_some]
        rw [viewField] at found
        exact checkpoint_ref (optional_member viewShape.2.2 (List.mem_cons_self ..) found)

theorem atom_irrefl : ∀ a : KeyAtom, ¬ AtomLess a a
  | .absent => id
  | .text s => String.lt_irrefl s
  | .number n => Nat.lt_irrefl n

theorem atom_asymm : ∀ {a b : KeyAtom}, AtomLess a b → ¬ AtomLess b a
  | .absent, .absent, h, _ => h
  | .absent, .text _, _, h' => h'
  | .absent, .number _, h, _ => h
  | .text _, .absent, h, _ => h
  | .text _, .text _, h, h' => String.lt_asymm h h'
  | .text _, .number _, h, _ => h
  | .number _, .absent, h, _ => h
  | .number _, .text _, h, _ => h
  | .number _, .number _, h, h' => Nat.lt_asymm h h'

theorem key_irrefl : ∀ key : List KeyAtom, ¬ KeyLess key key
  | [] => id
  | a :: rest => fun less => by
    rcases less with atom | ⟨_, tail⟩
    · exact atom_irrefl a atom
    · exact key_irrefl rest tail

theorem key_asymm : ∀ {x y : List KeyAtom}, KeyLess x y → ¬ KeyLess y x
  | [], [], h, _ => h
  | [], _ :: _, _, h' => h'
  | _ :: _, [], h, _ => h
  | a :: as, b :: bs, h, h' => by
    rcases h with atom | ⟨same, tail⟩ <;> rcases h' with atom' | ⟨same', tail'⟩
    · exact atom_asymm atom atom'
    · subst same'
      exact atom_irrefl _ atom
    · subst same
      exact atom_irrefl _ atom'
    · exact key_asymm tail tail'

/-- Two lists, each strictly sorted by an irreflexive asymmetric relation, with the same
members are equal. -/
theorem sorted_unique {α : Type} (R : α → α → Prop) (irrefl : ∀ a, ¬ R a a)
    (asymm : ∀ {a b}, R a b → ¬ R b a) :
    ∀ {xs ys : List α}, xs.Pairwise R → ys.Pairwise R → (∀ x, x ∈ xs ↔ x ∈ ys) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, same => (List.not_mem_nil ((same y).mpr (List.mem_cons_self ..))).elim
  | x :: _, [], _, _, same => (List.not_mem_nil ((same x).mp (List.mem_cons_self ..))).elim
  | x :: xs, y :: ys, px, py, same => by
    have pxs := List.pairwise_cons.mp px
    have pys := List.pairwise_cons.mp py
    have heads : x = y := by
      rcases List.mem_cons.mp ((same x).mp (List.mem_cons_self ..)) with equal | later
      · exact equal
      · rcases List.mem_cons.mp ((same y).mpr (List.mem_cons_self ..)) with equal' | later'
        · exact equal'.symm
        · exact absurd (pxs.1 y later') (asymm (pys.1 x later))
    subst heads
    congr 1
    refine sorted_unique R irrefl asymm pxs.2 pys.2 fun z => ⟨fun inside => ?_, fun inside => ?_⟩
    · rcases List.mem_cons.mp ((same z).mp (List.mem_cons_of_mem _ inside)) with equal | later
      · subst equal
        exact absurd (pxs.1 _ inside) (irrefl _)
      · exact later
    · rcases List.mem_cons.mp ((same z).mpr (List.mem_cons_of_mem _ inside)) with equal | later
      · subst equal
        exact absurd (pys.1 _ inside) (irrefl _)
      · exact later

theorem index_unique {s : State} {kind : IndexKind} {left right : List IndexItem}
    (exactLeft : IndexExact s kind left) (exactRight : IndexExact s kind right) : left = right :=
  sorted_unique (fun a b => KeyLess (indexKey a) (indexKey b)) (fun a => key_irrefl (indexKey a))
    key_asymm exactLeft.2.1 exactRight.2.1
    fun item => (exactLeft.2.2 item).trans (exactRight.2.2 item).symm

theorem history_of_items {state : Fvapi.Store.State} {world : Fvapi.Store.World} {head : Value}
    {stream : Fvapi.Store.Stream} {items : List Value}
    (found : Fvapi.Store.historyItems? state world head stream = some items) :
    ∃ selected, Fvapi.Store.Startup.history state world head stream items = .ok selected := by
  unfold Fvapi.Store.historyItems? at found
  cases chosen : Fvapi.Store.historyHead? state world head stream with
  | none =>
    rw [chosen] at found
    cases found
  | some selected =>
    rw [chosen] at found
    have actual : (selected.root.toList.flatMap fun directory =>
        directory.flatten.flatMap (Fvapi.Store.blockItems world)) = items :=
      Option.some.inj found
    refine ⟨selected, ?_⟩
    unfold Fvapi.Store.Startup.history
    simp only [chosen, Fvapi.Store.Startup.required, bind, Except.bind, actual, reduceIte, pure,
      Except.pure]

open FvapiSpec.Store.Formats FvapiSpec.StoreModel in
theorem history_complete {state : Fvapi.Store.State} {world : Fvapi.Store.World}
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    {head : Value} (headLocal : Fvapi.Store.HeadLocal head) {stream : Fvapi.Store.Stream}
    {items : List Value}
    (history : HistoryAt (toState state) (Convert.world world) head (toStream stream) items) :
    ∃ selected, Fvapi.Store.Startup.history state world head stream items = .ok selected :=
  history_of_items (FvapiProof.Store.Formats.history_items_complete state world locals head
    headLocal stream items history)

open FvapiSpec.Store.Formats FvapiSpec.StoreModel in
/-- The reviewed `ChunkOccupancy` over the valid stored chunk directories is production's
one-directory occupancy check (the selected directory is valid + stored at the head's root). -/
theorem chunk_occupancy_complete {state : Fvapi.Store.State} {world : Fvapi.Store.World}
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    {head : Value} {kind : Fvapi.Store.IndexKind} {items : List Value}
    (headLocal : Fvapi.Store.HeadLocal head)
    (history : HistoryAt (toState state) (Convert.world world) head
      (toStream (.checkpoint kind)) items)
    (occupancy : ChunkOccupancy (Convert.world world) head) :
    Fvapi.Store.Startup.chunkOccupancy world head kind = .ok () := by
  unfold Fvapi.Store.Startup.chunkOccupancy
  by_cases zero : Fvapi.Store.numberAt head "count" = 0
  · simp only [zero, reduceIte, pure, Except.pure]
  · rcases history with ⟨_, zero', _⟩ | ⟨directory, history, generations⟩
    · exact absurd zero' zero
    have selectedAt := FvapiProof.Store.Formats.history_head_complete state world locals head
      headLocal (.checkpoint kind) items (fromDirectory directory)
      (by rw [directorySpecRoundTrip]; exact history)
      (by rw [directorySpecRoundTrip]; exact generations)
    obtain ⟨rootValid, _, stored, rootAt, _⟩ := history
    simp only [zero, reduceIte]
    cases refAt : Fvapi.Store.historyRef? (Fvapi.Store.field head "root") with
    | none => simp [Fvapi.Store.historyHead?, headLocal, zero, refAt] at selectedAt
    | some reference =>
      cases dirAt : Fvapi.Store.directoryAt? 6 world (.checkpoint kind) reference with
      | none => simp [Fvapi.Store.historyHead?, headLocal, zero, refAt, dirAt] at selectedAt
      | some decoded =>
        have same : decoded = fromDirectory directory := by
          simp [Fvapi.Store.historyHead?, headLocal, zero, refAt, dirAt] at selectedAt
          exact selectedAt.2.2.2
        subst same
        have counted := occupancy directory rootValid.1 stored rootAt
        have short : ((fromDirectory directory).flatten.filter fun block =>
            block.range.count < 512).length ≤ 1 := by
          have flat := FvapiProof.Store.Formats.directory_flatten_exact (fromDirectory directory)
          rw [directorySpecRoundTrip] at flat
          rw [flat, StartupViews.short_count, List.map_map] at counted
          have mapped : (fromDirectory directory).flatten.map
              ((fun block : FvapiSpec.Store.Block => block.range.count) ∘ toBlock) =
              (fromDirectory directory).flatten.map (fun block => block.range.count) := rfl
          rw [mapped, ← StartupViews.short_count] at counted
          exact counted
        simp only [dirAt, Fvapi.Store.Startup.required, bind, Except.bind, short, reduceIte, pure,
          Except.pure]

theorem record_complete {world : Fvapi.Store.World} {value : Value} {kind : Fvapi.Store.Kind}
    {reference : Fvapi.Store.AnyRecordRef} {payload : Value}
    (objectAt : Fvapi.Store.objectRefOf value = some (.record reference))
    (kindAt : reference.kind = kind) (found : world.records reference = some payload) :
    Fvapi.Store.Startup.record world value kind = .ok (reference, payload) := by
  subst kindAt
  unfold Fvapi.Store.Startup.record
  simp only [objectAt, found, Fvapi.Store.Startup.required, bind, Except.bind, pure,
    Except.pure, ne_eq, not_true_eq_false, reduceIte]

open FvapiSpec.Store.Formats FvapiSpec.StoreModel in
/-- A reviewed view representation (the checkpoint reference's kind supplied by the generation
schema) is a view `reconstruct` accepts. -/
theorem view_complete {limits : Limits} {state : Fvapi.Store.State}
    {data : Fvapi.Store.CandidateData} {world : Fvapi.Store.World} {kind : Fvapi.Store.IndexKind}
    {value : Value} (valid : (toState state).Valid)
    (locals : ∀ ref payload, world.records ref = some payload →
      Fvapi.Store.PayloadAdmissible ref.kind payload)
    (checkpointKind : ∀ reference, Fvapi.Store.member value "checkpoint" = some reference →
      ∃ ref : Fvapi.Store.AnyRecordRef, Fvapi.Store.objectRefOf reference = some (.record ref) ∧
        ref.kind = .indexCheckpoint)
    (represented : ViewRepresentation limits (toState state)
      (StartupSound.modelAddress data.address) (Convert.world world) (toIndexKind kind) value) :
    ∃ result, Fvapi.Store.Startup.view (fromLimits limits) state data world kind value =
      .ok result := by
  have mapping := StartupSound.model_mapping data.address
  have tailExact : tailBytes (eventValue (StartupSound.modelAddress data.address))
      ((toState state).authority.drop (Fvapi.Store.numberAt value "covered_operation")) =
      Fvapi.Store.tailBytes (Fvapi.Store.eventValue data.address)
        (state.authority.drop (Fvapi.Store.numberAt value "covered_operation")) := by
    rw [FvapiProof.Store.Hist.drop_eq,
      show (toState state).authority = state.authority.toList.map toEvent from rfl, ← List.map_drop,
      ← FvapiProof.Store.Model.tailBytesExact]
    simp only [FvapiProof.Store.Formats.event_value_exact _ _ mapping]
  unfold ViewRepresentation at represented
  simp only [FvapiProof.Store.Formats.number_equal, FvapiProof.Store.Formats.member_equal,
    FvapiProof.Store.Formats.text_equal, FvapiProof.Store.Formats.field_equal] at represented
  obtain ⟨coveredLe, countEq, bytesEq, countLe, bytesLe, checkpoint⟩ := represented
  obtain ⟨result, ran, _⟩ : ∃ result, Fvapi.Store.Startup.view (fromLimits limits) state data
      world kind value = .ok result ∧ True := by
    unfold Fvapi.Store.Startup.view
    refine guard_into ?_ ?_
    · exact not_not_intro ⟨coveredLe, countEq, bytesEq.trans tailExact, countLe, bytesLe⟩
    rcases checkpoint with ⟨absent, zero⟩ | ⟨reference, checkpoint, items, referenceAt,
      recordAt, indexAt, operationAt, sourceHistory, chunksHistory, occupancy, exact⟩
    · simp only [absent, zero, reduceIte]
      exact ⟨_, rfl, trivial⟩
    obtain ⟨ref, objectAt, refKind⟩ := checkpointKind reference referenceAt
    have found : world.records ref = some checkpoint := by
      unfold World.recordAt at recordAt
      rw [← FvapiProof.Store.Formats.object_ref_of, objectAt] at recordAt
      simpa [Convert.object, Convert.world, FvapiProof.Store.Formats.record_roundtrip_prod]
        using recordAt
    obtain ⟨_, checkpointLocal⟩ := locals ref checkpoint found
    rw [refKind] at checkpointLocal
    obtain ⟨chunksLocal, sourceLocal, _⟩ :=
      (checkpointLocal : Fvapi.Store.PayloadLocal .indexCheckpoint checkpoint)
    have indexP : Fvapi.Store.textAt checkpoint "index" = Fvapi.Store.indexName kind :=
      indexAt.trans (by cases kind <;> rfl)
    have sourceItems : ((toState state).authority.take
        (Fvapi.Store.numberAt value "covered_operation")).map
        (eventValue (StartupSound.modelAddress data.address)) =
        (state.authority.take (Fvapi.Store.numberAt value "covered_operation")).map
          (Fvapi.Store.eventValue data.address) := by
      rw [FvapiProof.Store.Hist.take_eq,
        show (toState state).authority = state.authority.toList.map toEvent from rfl,
        ← List.map_take]
      simp only [List.map_map, Function.comp_def,
        FvapiProof.Store.Formats.event_value_exact _ _ mapping]
    rw [sourceItems] at sourceHistory
    obtain ⟨_, sourceOk⟩ := history_complete locals sourceLocal (stream := .authority)
      sourceHistory
    have itemsAt : items = (Fvapi.Store.index (Fvapi.Store.restrict state
        (Fvapi.Store.numberAt value "covered_operation")) kind).map toIndexItem :=
      index_unique exact (FvapiProof.Store.Model.restrictIndexOfOpenMiss state valid _ kind
        (FvapiProof.Store.Model.restrictOpenMissUnique (toState state) valid _))
    have chunkItems : items.map (indexItemValue (StartupSound.modelAddress data.address)) =
        (Fvapi.Store.index (Fvapi.Store.restrict state
          (Fvapi.Store.numberAt value "covered_operation")) kind).map
          (Fvapi.Store.indexItemValue data.address) := by
      rw [itemsAt]
      simp only [List.map_map, Function.comp_def, StartupViews.index_item_value_exact]
    rw [chunkItems] at chunksHistory
    obtain ⟨_, chunksOk⟩ := history_complete locals chunksLocal (stream := .checkpoint kind)
      chunksHistory
    have occupancyOk := chunk_occupancy_complete locals chunksLocal (kind := kind) chunksHistory
      occupancy
    simp only [referenceAt]
    refine bind_into (record_complete objectAt refKind found) ?_
    refine guard_into ?_ ?_
    · exact not_or.mpr ⟨not_not_intro indexP, not_not_intro operationAt⟩
    refine bind_into sourceOk ?_
    refine bind_into chunksOk ?_
    refine bind_into occupancyOk ?_
    exact ⟨_, rfl, trivial⟩
  exact ⟨result, ran⟩

end FvapiProof.Store.StartupViewsComplete
