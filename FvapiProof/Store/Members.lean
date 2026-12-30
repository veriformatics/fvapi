import FvapiProof.Store.N6Index
import FvapiProof.Store.OpeningKeys
import FvapiProof.Store.ReadPages
import FvapiProof.Store.SnapshotCollections
import FvapiProof.Store.SnapshotFactoryStructural

open private Fvapi.Store.latestAttempts Fvapi.Store.matchedMembers from Fvapi.Store.Members
open private Fvapi.Store.rowSnapshot Fvapi.Store.matchCollection Fvapi.Store.knownMembers
  Fvapi.Store.selectedRows from FvapiRef.Store.ReadValues

/-! C7: the members that a first page finds, built into values = the reference's list of values
(`readCollection`, whose kernel `readCollectionWithSelector` the reviewed reads speak about), on
every root that represents its own state: the same refusals, and no member without its value. -/
namespace FvapiProof.Store.Members

open Fvapi.Store Fvapi.Json
open FvapiProof.Store.ReadPages (listOf)
open FvapiProof.Store.N6Index (RowExact)
open FvapiSpec.StoreModel (toState toRow toAddress)
open FvapiSpec.Store.Formats (Convert.hashBack Convert.recordBack Convert.world)

/-! ### Rows -/

/-- What `currentRowsOf` takes of one row's revisions. -/
def pick (caller : String) (filter : Value) (entry : (String × String) × List Row) : Option Row :=
  match entry.2 with
  | [] => none
  | row :: _ =>
    if entry.1.1 == caller && optionalEqual filter "state" (.str (rowStateName row.state)) then
      some row
    else none

theorem currentRowsOf_list (rows : RowIndex) (caller : String) (filter : Value) :
    (currentRowsOf rows caller filter).toList = rows.toList.filterMap (pick caller filter) := by
  unfold currentRowsOf
  rw [Std.TreeMap.foldl_eq_foldl_toList]
  have general : ∀ (entries : List ((String × String) × List Row)) (found : Array Row),
      (entries.foldl (fun found entry => match entry.2 with
        | [] => found
        | row :: _ =>
          if entry.1.1 == caller &&
              optionalEqual filter "state" (.str (rowStateName row.state)) then found.push row
          else found) found).toList = found.toList ++ entries.filterMap (pick caller filter) := by
    intro entries
    induction entries with
    | nil => intro found; simp
    | cons entry rest ih =>
      intro found
      rw [List.foldl_cons, ih, List.filterMap_cons]
      obtain ⟨key, revisions⟩ := entry
      cases revisions with
      | nil => simp [pick]
      | cons row older =>
        by_cases holds : (key.1 == caller &&
            optionalEqual filter "state" (.str (rowStateName row.state))) = true
        · simp [pick, holds]
        · simp [pick, holds]
  exact (general rows.toList #[]).trans (by simp)

theorem index_head {rows : RowIndex} {state : State} (exact : RowExact rows state)
    {key : String × String} {revisions : List Row} (inside : (key, revisions) ∈ rows.toList) :
    revisions =
      state.revisions.newest.filter fun row => row.caller == key.1 && row.id == key.2 := by
  have found := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp inside
  have same := exact key.1 key.2
  rw [Std.TreeMap.get?_eq_getElem?, found] at same
  simpa using same

theorem unique_key {state : State} (valid : (toState state).Valid) {first second : Row}
    (firstIn : first ∈ state.revisions.toList) (secondIn : second ∈ state.revisions.toList)
    (caller : first.caller = second.caller) (id : first.id = second.id)
    (revision : first.revision = second.revision) : first = second := by
  have same := SnapshotCollections.row_key_unique valid (first := toRow first)
    (second := toRow second) (List.mem_map_of_mem firstIn) (List.mem_map_of_mem secondIn)
    caller id revision
  have back := congrArg FvapiSpec.StoreModel.fromRow same
  simpa only [FvapiSpec.StoreModel.rowRoundTrip] using back

/-- The newest revision with a row's key is current, no other. -/
theorem current_iff {state : State} (valid : (toState state).Valid) (row : Row) :
    row ∈ currentRows state ↔ state.revisions.newest.find? (fun other =>
      other.caller == row.caller && other.id == row.id) = some row := by
  have scan : ∀ (xs : List Row), rowIsCurrentScan row xs =
      ((xs.find? fun x => x.caller == row.caller && x.id == row.id).map Row.revision ==
        some row.revision) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rest ih =>
      rw [rowIsCurrentScan, List.find?_cons]
      split
      · rename_i same
        simp [same]
      · rename_i other
        simp only [Bool.not_eq_true] at other
        rw [ih, other]
  unfold currentRows rowIsCurrent
  rw [FvapiProof.Store.Hist.filter_eq, List.mem_filter, scan]
  constructor
  · rintro ⟨inside, current⟩
    cases found : state.revisions.newest.find? (fun x => x.caller == row.caller && x.id == row.id)
      with
    | none => simp [found] at current
    | some newest =>
      simp only [found, Option.map_some, beq_iff_eq, Option.some.injEq] at current
      have key := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at key
      have newestIn : newest ∈ state.revisions.toList := by
        simpa [Hist.toList] using List.mem_of_find?_eq_some found
      rw [unique_key valid newestIn inside key.1 key.2 current]
  · intro found
    refine ⟨by simpa [Hist.toList] using List.mem_of_find?_eq_some found, ?_⟩
    simp [found]

theorem rows_eq {rows : RowIndex} {state : State} (exact : RowExact rows state)
    (valid : (toState state).Valid) (caller : String) (filter : Value) :
    (currentRowsOf rows caller filter).toList =
      (Fvapi.Store.selectedRows state caller filter).mergeSort
        (fun first second => first.id ≤ second.id) := by
  rw [currentRowsOf_list]
  have members : ∀ row, row ∈ rows.toList.filterMap (pick caller filter) ↔
      row ∈ Fvapi.Store.selectedRows state caller filter := by
    intro row
    unfold Fvapi.Store.selectedRows
    rw [List.mem_filterMap, List.mem_filter, current_iff valid]
    constructor
    · rintro ⟨⟨key, revisions⟩, inside, picked⟩
      cases revisions with
      | nil => simp [pick] at picked
      | cons newest older =>
        simp only [pick] at picked
        split at picked
        · rename_i holds
          cases picked
          simp only [Bool.and_eq_true, beq_iff_eq] at holds
          have all := index_head exact inside
          have head := congrArg List.head? all
          rw [List.head?_cons, List.head?_filter] at head
          have own := List.find?_some head.symm
          simp only [Bool.and_eq_true, beq_iff_eq] at own
          refine ⟨?_, ?_⟩
          · rw [own.1, own.2]
            exact head.symm
          · simp [own.1, holds.1, holds.2]
        · cases picked
    · rintro ⟨newest, chosen⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at chosen
      have some' := exact row.caller row.id
      rw [← List.head?_filter] at newest
      cases found : rows.get? (row.caller, row.id) with
      | none =>
        rw [found, Option.getD_none] at some'
        rw [← some'] at newest
        cases newest
      | some revisions =>
        rw [found, Option.getD_some] at some'
        refine ⟨((row.caller, row.id), revisions),
          Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr (by
            rw [← Std.TreeMap.get?_eq_getElem?, found]), ?_⟩
        rw [← some'] at newest
        cases revisions with
        | nil => cases newest
        | cons first older =>
          simp only [List.head?_cons, Option.some.injEq] at newest
          subst newest
          simp [pick, chosen.1, chosen.2]
  have key : ∀ (entry : (String × String) × List Row) row, entry ∈ rows.toList →
      pick caller filter entry = some row → entry.1.1 = caller ∧ row.id = entry.1.2 := by
    rintro ⟨key, revisions⟩ row inside picked
    cases revisions with
    | nil => simp [pick] at picked
    | cons newest older =>
      simp only [pick] at picked
      split at picked
      · rename_i holds
        cases picked
        simp only [Bool.and_eq_true, beq_iff_eq] at holds
        have head := congrArg List.head? (index_head exact inside)
        rw [List.head?_cons, List.head?_filter] at head
        have own := List.find?_some head.symm
        simp only [Bool.and_eq_true, beq_iff_eq] at own
        exact ⟨holds.1, own.2⟩
      · cases picked
  have ascending : (rows.toList.filterMap (pick caller filter)).Pairwise
      fun first second => first.id < second.id := by
    rw [List.pairwise_filterMap]
    refine Std.TreeMap.ordered_keys_toList.imp_of_mem
      fun {first second} firstIn secondIn less a pickedA b pickedB => ?_
    obtain ⟨callerA, idA⟩ := key first a firstIn pickedA
    obtain ⟨callerB, idB⟩ := key second b secondIn pickedB
    rw [idA, idB]
    unfold rowCompare at less
    rw [callerA, callerB] at less
    exact compareOfLessAndEq_eq_lt.mp (show compare first.1.2 second.1.2 = .lt by simpa using less)
  have distinct : (Fvapi.Store.selectedRows state caller filter).Nodup := by
    have listed : (state.revisions.toList.map toRow).Nodup := by
      simpa [toState] using FvapiProof.Store.Snapshot.stateRowsNodup valid
    have revisions : state.revisions.toList.Nodup := List.Pairwise.of_map toRow
      (fun a b different (same : a = b) => different (congrArg toRow same)) listed
    unfold Fvapi.Store.selectedRows currentRows
    rw [FvapiProof.Store.Hist.filter_eq]
    exact (revisions.filter _).filter _
  apply List.Perm.eq_of_pairwise (le := fun first second : Row => first.id ≤ second.id)
  · intro a b aIn bIn ab ba
    have ids := String.le_antisymm ab ba
    have aCurrent := (members a).mp aIn
    have bCurrent := List.mem_mergeSort.mp bIn
    unfold Fvapi.Store.selectedRows at aCurrent bCurrent
    simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq] at aCurrent bCurrent
    have aNewest := (current_iff valid a).mp aCurrent.1
    have bNewest := (current_iff valid b).mp bCurrent.1
    rw [ids, aCurrent.2.1, ← bCurrent.2.1, bNewest, Option.some.injEq] at aNewest
    exact aNewest.symm
  · exact ascending.imp fun less => Std.le_of_lt less
  · exact (List.pairwise_mergeSort
      (fun a b c first second => by
        simp only [decide_eq_true_eq] at first second ⊢
        exact String.le_trans first second)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact String.le_total a.id b.id) _).imp (by simp)
  · refine (List.perm_ext_iff_of_nodup ?_ ((List.mergeSort_perm _ _).nodup_iff.mpr distinct)).mpr
      fun row => by rw [List.mem_mergeSort, members]
    exact ascending.imp (S := (· ≠ ·)) fun {a b} less (same : a = b) =>
      String.lt_irrefl b.id (same ▸ less)

/-! ### Changes -/

/-- The n-th revision has the sequence number n ⇒ what follows `since` is a suffix. -/
theorem changes_eq {state : State} (valid : (toState state).Valid) (caller : String) (since : Nat) :
    (state.revisions.filter fun row => row.caller == caller && since < row.seq) =
      (state.revisions.drop since).filter fun row => row.caller == caller := by
  have sequence : state.revisions.toList.map Row.seq =
      List.range' 1 state.revisions.toList.length := by
    obtain ⟨_, _, _, _, _, _, _, _, _, numbered, _⟩ := valid
    simpa [toState, List.map_map, Function.comp_def, toRow] using numbered
  rw [FvapiProof.Store.Hist.filter_eq, FvapiProof.Store.Hist.drop_eq]
  generalize state.revisions.toList = rows at sequence ⊢
  have number : ∀ (i : Nat) (h : i < rows.length), rows[i].seq = i + 1 := by
    intro i h
    have at_ := congrArg (·[i]?) sequence
    simp only [List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some] at at_
    rw [List.getElem?_range' h] at at_
    simp only [Option.some.injEq] at at_
    omega
  conv => lhs; rw [← List.take_append_drop since rows]
  rw [List.filter_append]
  have low : (rows.take since).filter (fun row => row.caller == caller &&
      decide (since < row.seq)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro row inside
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    rw [List.length_take] at h
    rw [List.getElem_take, number i (by omega)]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [low, List.nil_append]
  apply List.filter_congr
  intro row inside
  obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
  rw [List.length_drop] at h
  rw [List.getElem_drop, number (since + i) (by omega)]
  have : decide (since < since + i + 1) = true := decide_eq_true (by omega)
  rw [this, Bool.and_true]

/-! ### Attempts -/

theorem flatMap_mapM {α β γ : Type} {f : α → Option β} {g : α → List γ} {h : β → List γ} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      (∀ x ∈ xs, ∀ y, f x = some y → g x = h y) → xs.flatMap g = ys.flatMap h
  | [], ys, all, _ => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at all
    subst all
    rfl
  | x :: xs, ys, all, each => by
    rw [List.mapM_cons] at all
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at all
    obtain ⟨y, first, zs, rest, rfl⟩ := all
    rw [List.flatMap_cons, List.flatMap_cons, each x List.mem_cons_self y first,
      flatMap_mapM rest fun x inside => each x (List.mem_cons_of_mem _ inside)]

/-- The unchecked walk reads what a checked directory lists. -/
theorem items_under (world : World) (caller id : String) : ∀ (fuel : Nat)
    (ref : RecordRef .historyNode) (directory : Directory) (node : Value),
    directoryAt? fuel world (.attempts caller id) ref = some directory →
    objectRefOf node = some (.record ref.erase) →
    historyItemsUnder (fuel + 1) world node = directory.flatten.flatMap (blockItems world)
  | 0, _, _, _, selected, _ => by simp [directoryAt?] at selected
  | fuel + 1, ref, directory, node, selected, named => by
    rw [historyItemsUnder, named]
    unfold directoryAt? at selected
    cases found : world.records ref.erase with
    | none => simp [found] at selected
    | some payload =>
      have kind : ¬ ref.erase.kind = Kind.segment := by simp [RecordRef.erase]
      simp only [found, kind, ↓reduceIte]
      simp only [found, bind, Option.bind_some] at selected
      split at selected
      · cases selected
      split at selected
      · cases selected
      split at selected
      · simp only [Option.bind_eq_some_iff] at selected
        obtain ⟨blocks, mapped, leaf⟩ := selected
        split at leaf
        case isFalse => cases leaf
        split at leaf
        case isFalse => cases leaf
        cases leaf
        rw [Directory.flatten]
        refine flatMap_mapM mapped fun edge _ block at_ => ?_
        unfold leafBlock? at at_
        simp only [bind, Option.bind_eq_some_iff] at at_
        obtain ⟨object, shape, at_⟩ := at_
        cases object with
        | blob _ => cases at_
        | record blockRef =>
          dsimp only at at_
          split at at_
          · rename_i segment
            cases at_
            rw [historyItemsUnder, shape]
            unfold blockItems
            cases stored : world.records blockRef with
            | none => simp [stored]
            | some items => simp [stored, segment]
          · cases at_
      · simp only [Option.bind_eq_some_iff] at selected
        obtain ⟨children, mapped, branch⟩ := selected
        split at branch
        case isFalse => cases branch
        cases branch
        rw [Directory.flatten, List.flatMap_assoc]
        refine flatMap_mapM mapped fun edge _ child at_ => ?_
        simp only [Option.bind_eq_some_iff] at at_
        obtain ⟨childRef, named, selected⟩ := at_
        unfold historyRef? at named
        simp only [bind, Option.bind_eq_some_iff] at named
        obtain ⟨object, shape, named⟩ := named
        cases object with
        | blob _ => cases named
        | record original =>
          dsimp only at named
          split at named
          · rename_i node
            cases named
            exact items_under world caller id fuel _ child _ selected (by
              rw [shape]
              cases original
              cases node
              rfl)
          · cases named

theorem under_head {state : State} {world : World} {head : Value} {caller id : String}
    {items : List Value} (headLocal : HeadLocal head)
    (read : historyItems? state world head (.attempts caller id) = some items) :
    historyItemsUnder 9 world (field head "root") = items := by
  unfold historyItems? historyHead? at read
  simp only [headLocal, not_true_eq_false, ↓reduceIte, bind, Option.bind_eq_some_iff, pure,
    Option.some.injEq] at read
  obtain ⟨selected, headed, rfl⟩ := read
  split at headed
  · rename_i empty
    cases headed
    have absent : ¬ present head "root" := by
      rcases headLocal with none' | some'
      · exact none'.2.2.1
      · omega
    have missing : field head "root" = .null := by
      unfold present at absent
      unfold field
      cases found : member head "root" with
      | none => rfl
      | some value => simp [found] at absent
    rw [missing]
    rfl
  · simp only [Option.bind_eq_some_iff] at headed
    obtain ⟨ref, named, directory, selectedAt, kept⟩ := headed
    split at kept
    case isFalse => cases kept
    cases kept
    unfold historyRef? at named
    simp only [bind, Option.bind_eq_some_iff] at named
    obtain ⟨object, shape, named⟩ := named
    cases object with
    | blob _ => cases named
    | record original =>
      dsimp only at named
      split at named
      · rename_i node
        cases named
        rw [items_under world caller id 8 _ directory _ selectedAt (by
          rw [shape]
          cases original
          cases node
          rfl)]
        simp
      · cases named

theorem mapM_through {α β γ ε : Type} {f : α → Except ε γ} {g : α → Except ε β}
    {s : β → Except ε γ} : ∀ (xs : List α), (∀ x ∈ xs, ∃ y, g x = .ok y ∧ f x = s y) →
      ∃ ys, xs.mapM g = .ok ys ∧ ys.mapM s = xs.mapM f
  | [], _ => ⟨[], rfl, rfl⟩
  | x :: xs, each => by
    obtain ⟨y, made, same⟩ := each x List.mem_cons_self
    obtain ⟨ys, rest, others⟩ := mapM_through xs fun x inside =>
      each x (List.mem_cons_of_mem _ inside)
    refine ⟨y :: ys, ?_, ?_⟩
    · rw [List.mapM_cons, made, rest]
      rfl
    · rw [List.mapM_cons, List.mapM_cons, same, others]

/-- What the shipped search finds for a row's attempts = what the reference finds by event. -/
theorem attempts_eq {hash : FvapiSpec.Store.Hash} {root : SealedRoot} {row : Row}
    {payload : Value} {items : List Value}
    (facts : SnapshotCollections.AttemptFacts hash root row payload items) :
    ∃ references,
      Fvapi.Store.latestAttempts root row (Convert.hashBack hash) = .ok references ∧
      references.mapM (fun reference =>
          recordSnapshot root.data reference (Convert.hashBack hash)) =
        ((row.attempts.filter fun attempt =>
          latestAttempt row.attempts attempt.number == some attempt).mergeSort
            fun a b => b.number ≤ a.number).mapM (fun attempt => do
          let some reference := items.find? (fun reference =>
            match objectRefOf reference with
            | some (.record reference) => match root.data.world.records reference with
              | some payload => numberAt payload "event" == attempt.event
              | _ => false
            | _ => false) | throw (RuntimeError.object (.corrupt .graph))
          let some (.record reference) := objectRefOf reference |
            throw (.object (.corrupt .graph))
          recordSnapshot root.data reference (Convert.hashBack hash)) := by
  obtain ⟨value, snapshotRow, attemptsField⟩ := facts.snapshot
  have shown : logicalSnapshot root (.row row.caller row.id row.revision)
      (Convert.hashBack hash) = .ok value := snapshotRow
  unfold Fvapi.Store.latestAttempts
  simp only [shown, attemptsField, under_head facts.headLocal facts.native, bind, Except.bind]
  apply mapM_through
  intro a aIn
  have aRow : a ∈ row.attempts.toList := (List.mem_filter.mp
    (by simpa only [FvapiProof.Store.Hist.filter_eq] using List.mem_mergeSort.mp aIn)).1
  have aSpec : FvapiSpec.StoreModel.toAttempt a ∈ (toRow row).attempts :=
    List.mem_map_of_mem aRow
  obtain ⟨hj, atJ⟩ : ∃ h : a.event - 1 < (toRow row).attempts.length,
      (toRow row).attempts[a.event - 1] = FvapiSpec.StoreModel.toAttempt a :=
    SnapshotCollections.attempt_at_event facts.numbered aSpec
  have eventAt : a.event = a.event - 1 + 1 := by
    have numbered := SnapshotCollections.attempt_events facts.numbered _ hj
    rw [atJ] at numbered
    exact show (FvapiSpec.StoreModel.toAttempt a).event = _ by simpa using numbered
  have inside : a.event - 1 < items.length := by
    rw [facts.length]
    exact hj
  obtain ⟨r, stored, attempt, atAttempt, shape, present, storedEq, snap⟩ := facts.reads _ inside
  refine ⟨Convert.recordBack r, ?_, ?_⟩
  · simp only [List.getElem?_toArray, List.getElem?_eq_getElem inside, Option.bind_some,
      SnapshotCollections.native_ref_of shape]
  · rw [SnapshotCollections.find_index (j := a.event - 1) inside]
    · simp only [SnapshotCollections.native_ref_of shape]
    · intro i other
      obtain ⟨r, stored, attempt, atI, shape, storedAt, storedEq, _⟩ := facts.reads i other
      have nativeStored : root.data.world.records (Convert.recordBack r) = some stored := storedAt
      have hi : i < (toRow row).attempts.length := by
        rw [← facts.length]
        exact other
      have eventI := SnapshotCollections.attempt_events facts.numbered i hi
      rw [List.getElem?_eq_getElem hi, Option.some.injEq] at atI
      simp only [List.length_nil, atI] at eventI
      simp only [SnapshotCollections.native_ref_of shape, nativeStored, storedEq,
        SnapshotCollections.attempt_value_event]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, decide_eq_true_eq]
      omega

/-! ### Every collection but the matches -/

/-- What a root must satisfy for its pages: the reviewed representation of its own state, payloads
that their kinds admit, canonical records, an exact row index. -/
structure Served (hash : FvapiSpec.Store.Hash) (root : SealedRoot) : Prop where
  represented : ∃ limits rootRef, FvapiSpec.Store.Representation hash limits (toState root.state)
    (toAddress root.data.address) (Convert.world root.data.world) rootRef
  locals : ∀ ref payload, root.data.world.records ref = some payload →
    PayloadAdmissible ref.kind payload
  ascend : ∀ ref payload, root.data.world.records ref = some payload →
    FvapiSpec.Json.keysAscend payload = true
  rows : RowExact root.rows root.state

theorem conclude {root : SealedRoot} {hash : Hash} {old : Except RuntimeError (List Value)}
    {new : Except RuntimeError Members} {items : List Value} (read : old = .ok items)
    (made : ∃ members, new = .ok members ∧
      (listOf members).mapM (PageItem.value root hash) = .ok items) :
    (∀ error, old = .error error → new = .error error) ∧
      ∀ items, old = .ok items → ∃ members, new = .ok members ∧
        (listOf members).mapM (PageItem.value root hash) = .ok items := by
  subst read
  refine ⟨fun error other => (by cases other), fun others same => ?_⟩
  cases same
  exact made

theorem refused {root : SealedRoot} {hash : Hash} (cause : RuntimeError)
    (rest : PUnit → Except RuntimeError (List Value))
    (rest' : PUnit → Except RuntimeError Members) :
    (∀ error, (throw cause >>= rest : Except RuntimeError (List Value)) = .error error →
      (throw cause >>= rest' : Except RuntimeError Members) = .error error) ∧
      ∀ items, (throw cause >>= rest : Except RuntimeError (List Value)) = .ok items →
        ∃ members, (throw cause >>= rest' : Except RuntimeError Members) = .ok members ∧
          (listOf members).mapM (PageItem.value root hash) = .ok items := by
  refine ⟨fun error same => ?_, fun items same => ?_⟩
  · have same : (Except.error cause : Except RuntimeError (List Value)) = .error error := same
    cases same
    rfl
  · have same : (Except.error cause : Except RuntimeError (List Value)) = .ok items := same
    cases same

/-- A valid filter names one of the reviewed collections. -/
theorem named_collection {collection : String} {filter : Value}
    (valid : collectionFilterValid collection filter = true) :
    ∃ named : Collection, collection = named.name := by
  by_cases named : collection ∈ collectionNames
  · simp only [collectionNames, List.mem_cons, List.not_mem_nil, or_false] at named
    rcases named with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl
    all_goals first
      | exact ⟨.entries, rfl⟩ | exact ⟨.entryHeads, rfl⟩ | exact ⟨.spec, rfl⟩
      | exact ⟨.digest, rfl⟩ | exact ⟨.subject, rfl⟩ | exact ⟨.rowsIndex, rfl⟩
      | exact ⟨.openMiss, rfl⟩ | exact ⟨.idempotency, rfl⟩ | exact ⟨.requests, rfl⟩
      | exact ⟨.changes, rfl⟩ | exact ⟨.catalog, rfl⟩ | exact ⟨.rows, rfl⟩
      | exact ⟨.answers, rfl⟩ | exact ⟨.attempts, rfl⟩ | exact ⟨.otherMatches, rfl⟩
      | exact ⟨.keyMatches, rfl⟩
  · simp only [collectionNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at named
    simp [collectionFilterValid, collectionFilterSchema, purposeOfCollection, named] at valid

theorem index_items (root : SealedRoot) (hash : Hash) (items : List IndexItem) :
    (listOf (.index items.toArray)).mapM (PageItem.value root hash) =
      .ok (items.map (indexItemValue root.data.address)) := by
  show (items.map PageItem.index).mapM (PageItem.value root hash) = _
  induction items with
  | nil => rfl
  | cons item rest ih =>
    rw [List.map_cons, List.mapM_cons, ih]
    rfl

theorem listed {α : Type} (root : SealedRoot) (hash : Hash) (xs : List α) (name : α → LogicalRef) :
    (xs.map fun x => PageItem.object (name x)).mapM (PageItem.value root hash) =
      xs.mapM fun x => logicalSnapshot root (name x) hash :=
  SnapshotCollections.mapM_map _ _ xs

/-- The row index names the revision that the reference scans for. -/
theorem row_found {rows : RowIndex} {state : State} (exact : RowExact rows state)
    (valid : (toState state).Valid) (caller id : String) (revision : Nat) :
    ((rows.get? (caller, id)).getD []).find? (fun row => row.revision == revision) =
      state.revisions.find? fun row =>
        row.caller == caller && row.id == id && row.revision == revision := by
  have predicate : (fun row : Row => decide ((row.caller == caller && row.id == id) = true ∧
      (row.revision == revision) = true)) = fun row =>
        row.caller == caller && row.id == id && row.revision == revision := by
    funext row
    rw [Bool.decide_and, Bool.decide_eq_true, Bool.decide_eq_true]
  rw [exact, List.find?_filter, predicate, FvapiProof.Store.Hist.find?_eq]
  cases newest : state.revisions.newest.find? fun row =>
      row.caller == caller && row.id == id && row.revision == revision with
  | none =>
    refine (List.find?_eq_none.mpr fun row inside => ?_).symm
    exact List.find?_eq_none.mp newest row (by simpa [Hist.toList] using inside)
  | some first =>
    cases oldest : state.revisions.toList.find? fun row =>
        row.caller == caller && row.id == id && row.revision == revision with
    | none =>
      have inside := List.mem_of_find?_eq_some newest
      exact absurd (List.find?_some newest)
        (List.find?_eq_none.mp oldest first (by simpa [Hist.toList] using inside))
    | some second =>
      have one := List.find?_some newest
      have two := List.find?_some oldest
      simp only [Bool.and_eq_true, beq_iff_eq] at one two
      rw [unique_key valid (by simpa [Hist.toList] using List.mem_of_find?_eq_some newest)
        (List.mem_of_find?_eq_some oldest) (one.1.1.trans two.1.1.symm)
        (one.1.2.trans two.1.2.symm) (one.2.trans two.2.symm)]

theorem ok_bind {α β ε : Type} (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

/-- The posting lists + indexes: one keyed read on both sides. -/
theorem index_exact {root : SealedRoot} {hash : Hash} {data : CandidateData}
    {caller collection : String} {filter : Value} {owner : Option BlobRef} {kind : IndexKind}
    (guard : ¬ (¬ ScalarDenotes .token (.str caller) ∨
      ¬ collectionFilterValid collection filter ∨ ¬ JsonValid filter))
    (plain : collection ∉ ["other_matches", "key_matches"])
    (kinded : internalKind collection = some kind) (other : collection ≠ "attempts") :
    (∀ error, readCollectionWithSelector root caller collection filter
        structuralCollectionSelector hash = .error error →
      readMembers root data caller collection filter owner hash = .error error) ∧
    ∀ items, readCollectionWithSelector root caller collection filter
        structuralCollectionSelector hash = .ok items →
      ∃ members, readMembers root data caller collection filter owner hash = .ok members ∧
        (listOf members).mapM (PageItem.value root hash) = .ok items := by
  cases missing : collectionMissingTarget root.state caller collection filter with
  | some error =>
    unfold readCollectionWithSelector readMembers
    simp only [guard, plain, other, missing, ↓reduceIte]
    exact refused _ _ _
  | none =>
    have read : readCollectionWithSelector root caller collection filter
        structuralCollectionSelector hash = .ok (((index root.state kind).filter
          (matchesIndex caller filter)).map (indexItemValue root.data.address)) := by
      unfold readCollectionWithSelector
      simp only [guard, missing, kinded, ↓reduceIte]
      rfl
    refine conclude read ⟨.index _, by
      unfold readMembers
      simp only [guard, plain, other, missing, kinded, ↓reduceIte]
      rfl, index_items root _ _⟩

section Main

variable {hash : FvapiSpec.Store.Hash} {root : SealedRoot}

/-- The reference answers every valid query whose target the root holds. -/
theorem reference_ok (served : Served hash root) (named : Collection) {caller : String}
    {filter : Value} (valid : (⟨named, caller, filter⟩ : Fvapi.Store.Query).Valid)
    (here : collectionMissingTarget root.state caller named.name filter = none) :
    ∃ items, readCollectionWithSelector root caller named.name filter
      structuralCollectionSelector (Convert.hashBack hash) = .ok items := by
  obtain ⟨limits, rootRef, rep⟩ := served.represented
  have specValid := (FvapiProof.Store.Snapshot.queryValidExact ⟨named, caller, filter⟩).mp valid
  have names : (FvapiSpec.StoreModel.fromCollection
      (FvapiSpec.StoreModel.toQuery ⟨named, caller, filter⟩).collection).name = named.name := by
    cases named <;> rfl
  have found : FvapiSpec.Store.missingTarget (toState root.state)
      (FvapiSpec.StoreModel.toQuery ⟨named, caller, filter⟩) = none := by
    rw [← SnapshotCollections.missing_exact root.state _ specValid, names]
    show (collectionMissingTarget root.state caller named.name filter).map _ = none
    rw [here]
    rfl
  obtain ⟨items, read, _⟩ := SnapshotCollections.read_exact rep served.locals served.ascend
    (FvapiSpec.StoreModel.toCollectionSelector structuralCollectionSelector)
    FvapiProof.Store.Snapshot.structuralCollectionPolicy
    FvapiProof.Store.Snapshot.structuralCollectionLaws
    FvapiProof.Store.Snapshot.structuralCollectionBridge _ specValid found
  rw [names, FvapiSpec.StoreModel.collectionSelectorRoundTrip] at read
  exact ⟨items, read⟩

/-- Every collection but the matches: the members refuse what the reference refuses + otherwise
name exactly its values, none of them missing. -/
theorem members_exact (served : Served hash root) {collection : String}
    (plain : collection ∉ ["other_matches", "key_matches"]) (data : CandidateData)
    (caller : String) (filter : Value) (owner : Option BlobRef) :
    (∀ error, readCollectionWithSelector root caller collection filter
        structuralCollectionSelector (Convert.hashBack hash) = .error error →
      readMembers root data caller collection filter owner (Convert.hashBack hash) =
        .error error) ∧
    ∀ items, readCollectionWithSelector root caller collection filter
        structuralCollectionSelector (Convert.hashBack hash) = .ok items →
      ∃ members, readMembers root data caller collection filter owner (Convert.hashBack hash) =
          .ok members ∧
        (listOf members).mapM (PageItem.value root (Convert.hashBack hash)) = .ok items := by
  by_cases guard : ¬ ScalarDenotes .token (.str caller) ∨
      ¬ collectionFilterValid collection filter ∨ ¬ JsonValid filter
  · unfold readCollectionWithSelector readMembers
    simp only [guard, ↓reduceIte]
    exact refused _ _ _
  have passed := guard
  simp only [not_or, Decidable.not_not] at passed
  obtain ⟨token, filterOk, json⟩ := passed
  obtain ⟨named, rfl⟩ := named_collection filterOk
  have valid : (⟨named, caller, filter⟩ : Fvapi.Store.Query).Valid := ⟨token, json, filterOk⟩
  have stateValid : (toState root.state).Valid := by
    obtain ⟨_, _, rep⟩ := served.represented
    exact rep.2.1.1
  cases named
  case otherMatches | keyMatches => exact absurd (by decide) plain
  case requests =>
    simp only [Collection.name] at guard plain ⊢
    have here : collectionMissingTarget root.state caller "requests" filter = none := by
      simp [collectionMissingTarget]
    have kind : internalKind "requests" = none := rfl
    obtain ⟨items, read⟩ := reference_ok served .requests valid here
    simp only [Collection.name] at read
    refine conclude read ⟨.audits _, by
      unfold readMembers
      simp only [guard, plain, here, kind, ↓reduceIte]
      rfl, ?_⟩
    unfold readCollectionWithSelector at read
    simp only [guard, here, kind, ↓reduceIte, bind_pure] at read
    exact (listed root _ _ fun audit : Audit => .audit audit.ordinal).trans read
  case answers =>
    simp only [Collection.name] at guard plain ⊢
    have here : collectionMissingTarget root.state caller "answers" filter = none := by
      simp [collectionMissingTarget]
    have kind : internalKind "answers" = none := rfl
    obtain ⟨items, read⟩ := reference_ok served .answers valid here
    simp only [Collection.name] at read
    refine conclude read ⟨.answers _, by
      unfold readMembers
      simp only [guard, plain, here, kind, ↓reduceIte]
      rfl, ?_⟩
    unfold readCollectionWithSelector at read
    simp only [guard, here, kind, ↓reduceIte, bind_pure] at read
    exact (listed root _ _ fun answer : Answer => .answer answer.caller answer.id).trans read
  case changes =>
    simp only [Collection.name] at guard plain ⊢
    have here : collectionMissingTarget root.state caller "changes" filter = none := by
      simp [collectionMissingTarget]
    have kind : internalKind "changes" = none := rfl
    obtain ⟨items, read⟩ := reference_ok served .changes valid here
    simp only [Collection.name] at read
    refine conclude read ⟨.rows _, by
      unfold readMembers
      simp only [guard, plain, here, kind, ↓reduceIte]
      rfl, ?_⟩
    unfold readCollectionWithSelector at read
    simp only [guard, here, kind, ↓reduceIte, bind_pure] at read
    rw [changes_eq stateValid] at read
    exact (listed root _ _ fun row : Row => .row row.caller row.id row.revision).trans read
  case catalog =>
    simp only [Collection.name] at guard plain ⊢
    have here : collectionMissingTarget root.state caller "catalog" filter = none := by
      simp [collectionMissingTarget]
    have kind : internalKind "catalog" = none := rfl
    obtain ⟨items, read⟩ := reference_ok served .catalog valid here
    simp only [Collection.name] at read
    refine conclude read ⟨.catalog _, by
      unfold readMembers
      simp only [guard, plain, here, kind, ↓reduceIte]
      rfl, ?_⟩
    unfold readCollectionWithSelector at read
    simp only [guard, here, kind, ↓reduceIte, bind_pure] at read
    split at read
    · cases read
    · exact (listed root _ _ LogicalRef.entry).trans read
  case rows =>
    simp only [Collection.name] at guard plain ⊢
    have here : collectionMissingTarget root.state caller "rows" filter = none := by
      simp [collectionMissingTarget]
    have kind : internalKind "rows" = none := rfl
    obtain ⟨items, read⟩ := reference_ok served .rows valid here
    simp only [Collection.name] at read
    refine conclude read ⟨.rows _, by
      unfold readMembers
      simp only [guard, plain, here, kind, ↓reduceIte]
      rfl, ?_⟩
    unfold readCollectionWithSelector at read
    simp only [guard, here, kind, ↓reduceIte, bind_pure] at read
    split at read
    · cases read
    · have listing : listOf (.rows (currentRowsOf root.rows caller filter)) =
          ((Fvapi.Store.selectedRows root.state caller filter).mergeSort
            (fun first second => first.id ≤ second.id)).map
              fun row => .object (.row row.caller row.id row.revision) := by
        rw [← rows_eq served.rows stateValid]
        rfl
      rw [listing]
      exact (listed root _ _ fun row : Row => .row row.caller row.id row.revision).trans read
  case attempts =>
    simp only [Collection.name] at guard plain ⊢
    have kind : internalKind "attempts" = none := rfl
    have search := row_found served.rows stateValid caller (textAt filter "row")
      (numberAt filter "revision")
    cases found : root.state.revisions.find? fun row => row.caller == caller &&
        row.id == textAt filter "row" && row.revision == numberAt filter "revision" with
    | none =>
      have missing : collectionMissingTarget root.state caller "attempts" filter =
          some .missingRow := by
        rw [FvapiProof.Store.Hist.find?_eq] at found
        have never := List.find?_eq_none.mp found
        unfold collectionMissingTarget
        rw [ite_eq_left rfl, ite_eq_right]
        rw [FvapiProof.Store.Hist.any_eq, List.any_eq_true]
        rintro ⟨row, inside, holds⟩
        exact never row inside holds
      rw [found] at search
      unfold readCollectionWithSelector readMembers
      simp only [guard, plain, missing, search, ↓reduceIte]
      exact refused _ _ _
    | some row =>
      rw [found] at search
      have foundList := found
      rw [FvapiProof.Store.Hist.find?_eq] at foundList
      have rowIn := List.mem_of_find?_eq_some foundList
      have own := List.find?_some foundList
      simp only [Bool.and_eq_true, beq_iff_eq] at own
      have here : collectionMissingTarget root.state caller "attempts" filter = none := by
        unfold collectionMissingTarget
        rw [ite_eq_left rfl, ite_eq_left]
        rw [FvapiProof.Store.Hist.any_eq, List.any_eq_true]
        exact ⟨row, rowIn, by simpa using List.find?_some foundList⟩
      obtain ⟨items, read⟩ := reference_ok served .attempts valid here
      simp only [Collection.name] at read
      obtain ⟨limits, rootRef, rep⟩ := served.represented
      obtain ⟨payload, records, facts⟩ :=
        SnapshotCollections.attempt_facts rep served.locals served.ascend rowIn
      obtain ⟨references, searched, same⟩ := attempts_eq facts
      refine conclude read ⟨.attempts references.toArray, by
        unfold readMembers
        simp only [guard, plain, search, searched, ↓reduceIte]
        rfl, ?_⟩
      obtain ⟨value, snapshotRow, attemptsField⟩ := facts.snapshot
      have native := facts.native
      rw [own.1.1] at native
      unfold readCollectionWithSelector at read
      simp only [guard, here, kind, found, snapshotRow, ok_bind, attemptsField, native,
        ↓reduceIte, bind_pure] at read
      refine Eq.trans ?_ (same.trans read)
      exact SnapshotCollections.mapM_map _ _ references
  all_goals exact index_exact guard plain rfl (by decide)

end Main

end FvapiProof.Store.Members
