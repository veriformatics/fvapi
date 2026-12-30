import FvapiProof.Store.LiveExact

/-! Cost close C2: the walk that takes the writer's new nodes as they are (`traverseRenewed`) = the
full walk (`traverseLive`): a reference that is its live entry's own passes without work, so the
shared references of a renewed node need no entry. -/
namespace FvapiProof.Store.RenewWalk

open Fvapi.Store FvapiProof.Store.LiveWalk FvapiProof.Store.LiveSeal FvapiProof.Store.LiveExact

/-- `ref` is a live entry's own validated reference. -/
def Own (live : LiveSet) (ref : ObjectRef) : Prop :=
  ref.Valid ∧ ∃ entry, live.find? (objectKey ref) = some entry ∧ entry.ref = ref

/-- Every reference of a sound live entry is `Own`. -/
theorem own_edges {hash : Hash} {observe : ObjectObservations} {live : LiveSet}
    {rank : ObjectKey → Nat} (sound : LiveSound hash observe live rank) {key : ObjectKey}
    {entry : LiveEntry} (found : live.find? key = some entry) :
    ∀ ref ∈ entry.edges, Own live ref := by
  intro ref member
  obtain ⟨child, childFound, same, -⟩ := sound.closed key entry found ref member
  obtain ⟨-, bytes, value, -, read, -⟩ := sound.entry _ child childFound
  refine ⟨?_, child, childFound, same⟩
  rw [← same]
  exact readObject_valid read

/-- What a renewal says of the live set: its item + the old object start with the same
references. -/
def RenewalOk (live : LiveSet) (renewal : Renewal) : Prop :=
  ∃ shared, renewal.item.edges = shared ++ renewal.changed ∧
    match renewal.old with
    | none => shared = [] ∧ renewal.gone = []
    | some old => ∃ entry, live.find? old = some entry ∧ entry.edges = shared ++ renewal.gone

theorem whole_ok (live : LiveSet) (item : LiveNew) : RenewalOk live item.whole :=
  ⟨[], rfl, rfl, rfl⟩

theorem pastShared_split : ∀ (nexts olds : List ObjectRef),
    ∃ shared, nexts = shared ++ (pastShared nexts olds).1 ∧
      olds = shared ++ (pastShared nexts olds).2
  | [], olds => ⟨[], by simp [pastShared], by simp [pastShared]⟩
  | next :: nexts, [] => ⟨[], by simp [pastShared], by simp [pastShared]⟩
  | next :: nexts, old :: olds => by
    unfold pastShared
    by_cases same : next = old
    · obtain ⟨shared, first, second⟩ := pastShared_split nexts olds
      subst same
      simp only [↓reduceIte]
      exact ⟨next :: shared, by rw [List.cons_append, ← first], by rw [List.cons_append, ← second]⟩
    · simp only [same, ↓reduceIte]
      exact ⟨[], rfl, rfl⟩

theorem renewal_ok (live : LiveSet) (item : LiveNew) (old : Option ObjectKey) :
    RenewalOk live (live.renewal item old) ∧ (live.renewal item old).item = item := by
  unfold LiveSet.renewal
  cases old with
  | none => exact ⟨whole_ok live item, rfl⟩
  | some old =>
    dsimp only
    cases found : live.find? old with
    | none => exact ⟨whole_ok live item, rfl⟩
    | some entry =>
      obtain ⟨shared, first, second⟩ := pastShared_split item.edges entry.edges
      exact ⟨⟨shared, first, entry, found, second⟩, rfl⟩

/-- The writer's word for a node: its bytes are stored, its reference reads them, its references are
the decoded ones. -/
def KnownOk (hash : Hash) (observe : ObjectObservations) (item : LiveNew) : Prop :=
  objectKey item.ref = item.key ∧ observe item.key = .bytes item.bytes ∧
    ∃ value, readObject hash item.ref (.bytes item.bytes) = .ok value ∧
      valueEdges value = item.edges

/-- `thin` = `tasks` without some entries of `Own` references. -/
inductive Thin (live : LiveSet) : List VisitTask → List VisitTask → Prop
  | nil : Thin live [] []
  | keep {task : VisitTask} {thin tasks : List VisitTask} : Thin live thin tasks →
      Thin live (task :: thin) (task :: tasks)
  | skip {ref : ObjectRef} {thin tasks : List VisitTask} : Own live ref → Thin live thin tasks →
      Thin live thin (.enter ref :: tasks)

theorem Thin.refl (live : LiveSet) : ∀ tasks, Thin live tasks tasks
  | [] => .nil
  | _ :: rest => .keep (Thin.refl live rest)

theorem Thin.append_same {live : LiveSet} (front : List VisitTask) {thin tasks : List VisitTask}
    (rest : Thin live thin tasks) : Thin live (front ++ thin) (front ++ tasks) := by
  induction front with
  | nil => exact rest
  | cons task front ih => exact .keep ih

theorem Thin.append_own {live : LiveSet} (shared : List ObjectRef)
    (own : ∀ ref ∈ shared, Own live ref) {thin tasks : List VisitTask}
    (rest : Thin live thin tasks) : Thin live thin (shared.map VisitTask.enter ++ tasks) := by
  induction shared with
  | nil => exact rest
  | cons ref shared ih =>
    exact .skip (own ref (by simp)) (ih fun other member => own other (by simp [member]))

/-- The two walks' answers agree: the same end, the same items in the same order, each renewal true
of the live set. -/
def Agrees (live : LiveSet) (renewed : Except ReadError FastCache × List Renewal)
    (full : Except ReadError FastCache × List LiveNew) : Prop :=
  renewed.1 = full.1 ∧ renewed.2.map Renewal.item = full.2 ∧ ∀ r ∈ renewed.2, RenewalOk live r

theorem agrees_end {live : LiveSet} {result : Except ReadError FastCache} {found : List Renewal}
    (okay : ∀ r ∈ found, RenewalOk live r) :
    Agrees live (result, found.reverse) (result, (found.map Renewal.item).reverse) :=
  ⟨rfl, by simp, fun r member => okay r (by simpa using member)⟩

theorem traverseRenewed_agrees {hash : Hash} {observe : ObjectObservations}
    {share : ObjectRef → ObjectRef} {live : LiveSet} {known : List Renewal}
    (shares : ∀ ref, share ref = ref)
    (closed : ∀ key entry, live.find? key = some entry → ∀ ref ∈ entry.edges, Own live ref)
    (knownOk : ∀ r ∈ known, KnownOk hash observe r.item ∧ RenewalOk live r)
    (fuel : Nat) (cache : FastCache) (tasks thin : List VisitTask) (found : List Renewal)
    (thinned : Thin live thin tasks) (okay : ∀ r ∈ found, RenewalOk live r) :
    Agrees live (traverseRenewed hash observe share live known fuel cache thin found)
      (traverseLive hash observe live fuel cache tasks (found.map Renewal.item)) := by
  match tasks, thinned with
  | [], .nil =>
    rw [live_nil]
    unfold traverseRenewed
    exact agrees_end okay
  | .enter ref :: rest, .skip own thinned =>
    obtain ⟨valid, entry, held, same⟩ := own
    rw [live_own (valid := valid) (entry := entry) (hf := held) (own := same)]
    exact traverseRenewed_agrees shares closed knownOk fuel cache rest thin found thinned okay
  | .finish key :: rest, .keep (thin := thin') thinned =>
    rw [live_finish]
    unfold traverseRenewed
    exact traverseRenewed_agrees shares closed knownOk fuel _ rest thin' found thinned okay
  | .enter ref :: rest, .keep (thin := thin') thinned =>
    unfold traverseRenewed
    by_cases valid : ref.Valid
    case neg =>
      rw [live_invalid (h := valid)]
      simp only [valid, not_false_eq_true, ↓reduceIte]
      exact agrees_end okay
    simp only [valid, not_true_eq_false, ↓reduceIte]
    cases hf : live.find? (objectKey ref) with
    | some entry =>
      dsimp only
      by_cases own : entry.ref = ref
      · rw [live_own (valid := valid) (entry := entry) (hf := hf) (own := own)]
        simp only [own, ↓reduceIte]
        exact traverseRenewed_agrees shares closed knownOk fuel cache rest thin' found thinned okay
      · simp only [own, ↓reduceIte]
        cases hr : readObject hash ref (live.backing.observe (objectKey ref)) with
        | error e =>
          rw [live_alias_error (valid := valid) (entry := entry) (hf := hf) (other := own)
            (he := hr)]
          exact agrees_end okay
        | ok v =>
          rw [live_alias_cont hash observe live fuel cache ref rest _ valid entry hf own v hr]
          exact traverseRenewed_agrees shares closed knownOk fuel cache rest thin'
            found thinned okay
    | none =>
      dsimp only
      cases hc : cache.find? (objectKey ref) with
      | some cachedEntry =>
        dsimp only
        cases hr : cache.recheck hash ref cachedEntry.bytes with
        | error e =>
          rw [live_hit_error (valid := valid) (hf := hf) (hc := hc) (he := hr)]
          exact agrees_end okay
        | ok next =>
          dsimp only
          by_cases gray : cachedEntry.shade = .gray
          · rw [live_hit_gray (valid := valid) (hf := hf) (hc := hc) (hv := hr) (hg := gray)]
            simp only [gray, ↓reduceIte]
            exact agrees_end okay
          · rw [live_hit_cont (valid := valid) (hf := hf) (hc := hc) (hv := hr) (hg := gray)]
            simp only [gray, ↓reduceIte]
            exact traverseRenewed_agrees shares closed knownOk fuel next rest thin'
              found thinned okay
      | none =>
        dsimp only
        cases named : known.find? (fun renewal => renewal.item.ref == ref) with
        | some renewal =>
          dsimp only
          have member := List.mem_of_find?_eq_some named
          have same : renewal.item.ref = ref := by simpa using List.find?_some named
          obtain ⟨⟨keyOf, stored, value, read, edges⟩, renewalOk⟩ := knownOk renewal member
          subst same
          rw [← keyOf] at stored
          have readStored : readObject hash renewal.item.ref
              (observe (objectKey renewal.item.ref)) = .ok value := by rw [stored]; exact read
          cases fuel with
          | zero =>
            rw [live_miss_zero hash observe live cache _ rest _ valid hf hc value readStored _
              stored]
            exact agrees_end okay
          | succ remaining =>
            rw [live_miss_read (valid := valid) (hf := hf) (hc := hc) (v := value)
              (hv := readStored) (b := renewal.item.bytes) (hs := stored) (m := remaining)]
            have itemIs : (⟨objectKey renewal.item.ref, renewal.item.ref, renewal.item.bytes,
                valueEdges value⟩ : LiveNew) = renewal.item := by
              rw [keyOf, edges]
            rw [itemIs, edges]
            refine traverseRenewed_agrees shares closed knownOk remaining _ _ _
              (renewal :: found) ?_ ?_
            · obtain ⟨shared, split, rest'⟩ := renewalOk
              rw [split, List.map_append, List.append_assoc]
              refine Thin.append_own shared ?_ (Thin.append_same _ (.keep thinned))
              cases oldAt : renewal.old with
              | none =>
                rw [oldAt] at rest'
                obtain ⟨rfl, -⟩ := rest'
                simp
              | some old =>
                rw [oldAt] at rest'
                obtain ⟨entry, held, oldEdges⟩ := rest'
                intro ref' inside
                exact closed old entry held ref' (by rw [oldEdges]; simp [inside])
            · intro r inside
              rcases List.mem_cons.mp inside with rfl | older
              · exact renewalOk
              · exact okay r older
        | none =>
          dsimp only
          cases hr : readObject hash ref (observe (objectKey ref)) with
          | error e =>
            rw [live_miss_error (valid := valid) (hf := hf) (hc := hc) (he := hr)]
            exact agrees_end okay
          | ok v =>
            obtain ⟨b, hs⟩ := FvapiProof.Store.AdmissionWalk.readObject_ok_bytes hr
            have plain : (valueEdges v).map share = valueEdges v := by
              rw [show share = id from funext shares, List.map_id]
            simp only [hs, plain]
            cases fuel with
            | zero =>
              rw [live_miss_zero hash observe live cache ref rest _ valid hf hc v hr b hs]
              exact agrees_end okay
            | succ remaining =>
              rw [live_miss_read (valid := valid) (hf := hf) (hc := hc) (v := v) (hv := hr) (b := b)
                (hs := hs) (m := remaining)]
              refine traverseRenewed_agrees shares closed knownOk remaining _ _ _
                (LiveNew.whole ⟨objectKey ref, ref, b, valueEdges v⟩ :: found) ?_ ?_
              · exact Thin.append_same _ (.keep thinned)
              · intro r inside
                rcases List.mem_cons.mp inside with rfl | older
                · exact whole_ok live _
                · exact okay r older
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

end FvapiProof.Store.RenewWalk
