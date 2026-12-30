import FvapiProof.Store.N22Crash
import Fvapi.Store.DevFixture

open private Fvapi.Store.pathParent Fvapi.Store.pathName Fvapi.Store.nodeId
  from Fvapi.Store.Fixture

/-! Store walks SW-N22, admitted fixture import (reviewer-34 S2): `fixturePersistence` validates
paths (`Nodup`, grammar, parent directory listed first) and numbers nodes `index + 2`; a binding
key `(parent id, basename)` then names one path, so every runtime identity of the imported value is
unique. Rests on `pathParts` (core `String.split`): `intercalate "/" (pathParts s) = s`. -/
namespace FvapiProof.Store.N22Fixture

open Fvapi.Store Fvapi.Json FvapiProof.Store.N22Unique FvapiProof.Store.N22Crash

section Paths

theorem pathParts_intercalate (s : String) : String.intercalate "/" (pathParts s) = s := by
  apply String.toList_injective
  rw [String.toList_intercalate, pathParts, String.toList_split_char, List.map_map]
  have slash : "/".toList = ['/'] := rfl
  rw [slash]
  have e : (String.toList ∘ String.ofList) = id := funext fun l => String.toList_ofList
  rw [e, List.map_id]
  exact List.intercalate_splitOn '/'

/-! `String.splitOn` for one character of one byte. Its loop reads raw byte
positions through the reference definitions of `get`, `next`, `extract`; `width l` = the position
after the characters `l`; the loop's state = a split `l ++ (m ++ r)` of the string: `l` consumed
parts + separators, `m` the part being read, `r` the rest. -/
namespace Split

/-- UTF-8 bytes of a character list = the raw position after it. -/
def width : List Char → Nat
  | [] => 0
  | c :: cs => c.utf8Size + width cs

theorem width_append (l r : List Char) : width (l ++ r) = width l + width r := by
  induction l with
  | nil => simp [width]
  | cons c l ih => simp only [List.cons_append, width, ih]; omega

theorem utf8ByteSize_ofList (l : List Char) : (String.ofList l).utf8ByteSize = width l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have e : String.ofList (c :: l) = String.singleton c ++ String.ofList l :=
      String.toList_injective (by simp)
    rw [e, String.utf8ByteSize_append, String.utf8ByteSize_singleton, ih, width]

theorem getAux_at (l : List Char) (c : Char) (r : List Char) (i : Nat) :
    String.Pos.Raw.utf8GetAux (l ++ c :: r) ⟨i⟩ ⟨i + width l⟩ = c := by
  induction l generalizing i with
  | nil => simp [String.Pos.Raw.utf8GetAux, width]
  | cons d l ih =>
    have pos := Char.utf8Size_pos d
    rw [List.cons_append, String.Pos.Raw.utf8GetAux, ite_eq_right]
    · have e : (⟨i⟩ : String.Pos.Raw) + d = ⟨i + d.utf8Size⟩ := rfl
      have w : i + width (d :: l) = i + d.utf8Size + width l := by simp only [width]; omega
      rw [e, w]
      exact ih _
    · intro eq
      have := congrArg String.Pos.Raw.byteIdx eq
      simp only [width] at this
      omega

theorem get_at (l : List Char) (c : Char) (r : List Char) :
    String.Pos.Raw.get (String.ofList (l ++ c :: r)) ⟨width l⟩ = c := by
  have := getAux_at l c r 0
  rw [Nat.zero_add] at this
  rw [String.Pos.Raw.get, String.toList_ofList]
  exact this

theorem go₂_at (m r : List Char) (i : Nat) :
    String.Pos.Raw.extract.go₂ (m ++ r) ⟨i⟩ ⟨i + width m⟩ = m := by
  induction m generalizing i with
  | nil =>
    cases r with
    | nil => rfl
    | cons c r => simp [String.Pos.Raw.extract.go₂, width]
  | cons d m ih =>
    have pos := Char.utf8Size_pos d
    rw [List.cons_append, String.Pos.Raw.extract.go₂, ite_eq_right]
    · have e : (⟨i⟩ : String.Pos.Raw) + d = ⟨i + d.utf8Size⟩ := rfl
      have w : i + width (d :: m) = i + d.utf8Size + width m := by simp only [width]; omega
      rw [e, w, ih]
    · intro eq
      have := congrArg String.Pos.Raw.byteIdx eq
      simp only [width] at this
      omega

theorem go₁_at (l m r : List Char) (i : Nat) (ne : m ≠ []) :
    String.Pos.Raw.extract.go₁ (l ++ (m ++ r)) ⟨i⟩ ⟨i + width l⟩ ⟨i + width l + width m⟩ = m := by
  induction l generalizing i with
  | nil =>
    cases m with
    | nil => exact absurd rfl ne
    | cons d m =>
      have := go₂_at (d :: m) r i
      simp only [List.nil_append, width, Nat.add_zero, List.cons_append] at this ⊢
      rw [String.Pos.Raw.extract.go₁, ite_eq_left rfl]
      exact this
  | cons d l ih =>
    have pos := Char.utf8Size_pos d
    rw [List.cons_append, String.Pos.Raw.extract.go₁, ite_eq_right]
    · have e : (⟨i⟩ : String.Pos.Raw) + d = ⟨i + d.utf8Size⟩ := rfl
      have w : i + width (d :: l) = i + d.utf8Size + width l := by simp only [width]; omega
      rw [e, w]
      exact ih _
    · intro eq
      have := congrArg String.Pos.Raw.byteIdx eq
      simp only [width] at this
      omega

theorem width_pos {m : List Char} (ne : m ≠ []) : 0 < width m := by
  cases m with
  | nil => exact absurd rfl ne
  | cons c m =>
    have := Char.utf8Size_pos c
    simp only [width]
    omega

theorem extract_at (l m r : List Char) :
    String.Pos.Raw.extract (String.ofList (l ++ (m ++ r))) ⟨width l⟩ ⟨width l + width m⟩ =
      String.ofList m := by
  by_cases ne : m = []
  · subst ne
    rw [String.Pos.Raw.extract, ite_eq_left (by simp [width])]
  · have pos := width_pos ne
    rw [String.Pos.Raw.extract, ite_eq_right (by simp only [ge_iff_le]; omega),
      String.toList_ofList]
    have := go₁_at l m r 0 ne
    rw [Nat.zero_add] at this
    exact congrArg String.ofList this

theorem next_at (l : List Char) (c : Char) (r : List Char) :
    String.Pos.Raw.next (String.ofList (l ++ c :: r)) ⟨width l⟩ = ⟨width l + c.utf8Size⟩ := by
  rw [String.Pos.Raw.next, get_at]
  rfl

theorem split_loop {sep : Char} (small : sep.utf8Size = 1) (r : List Char) :
    ∀ (l m : List Char) (acc : List String),
      String.splitOnAux (String.ofList (l ++ (m ++ r))) (String.ofList [sep]) ⟨width l⟩
        ⟨width l + width m⟩ 0 acc =
          acc.reverse ++ (List.splitOnPPrepend (· == sep) r m.reverse).map String.ofList := by
  have sepGet : String.Pos.Raw.get (String.ofList [sep]) 0 = sep := get_at [] sep []
  have sepNext : String.Pos.Raw.next (String.ofList [sep]) 0 = ⟨1⟩ :=
    (next_at [] sep []).trans (by simp only [width, Nat.zero_add, small])
  have sepEnd : String.Pos.Raw.atEnd (String.ofList [sep]) ⟨1⟩ = true := by
    simp only [String.Pos.Raw.atEnd, utf8ByteSize_ofList, width, small, decide_eq_true_eq]
    omega
  induction r with
  | nil =>
    intro l m acc
    rw [String.splitOnAux, ite_eq_left]
    · have := extract_at l m []
      simp only [this, List.splitOnPPrepend_nil, List.reverse_cons, List.reverse_reverse,
        List.map_cons, List.map_nil]
    · simp only [String.Pos.Raw.atEnd, utf8ByteSize_ofList, width_append, width, decide_eq_true_eq]
      omega
  | cons c r ih =>
    intro l m acc
    have cpos := Char.utf8Size_pos c
    have shape : l ++ (m ++ c :: r) = (l ++ m) ++ c :: r := by simp
    have size : (⟨width l + width m⟩ : String.Pos.Raw) = ⟨width (l ++ m)⟩ := by rw [width_append]
    have got : String.Pos.Raw.get (String.ofList (l ++ (m ++ c :: r))) ⟨width l + width m⟩ = c := by
      rw [shape, size, get_at]
    have step : String.Pos.Raw.next (String.ofList (l ++ (m ++ c :: r))) ⟨width l + width m⟩ =
        ⟨width l + width m + c.utf8Size⟩ := by
      rw [shape, size, next_at, width_append]
    rw [String.splitOnAux, ite_eq_right]
    · rw [got, sepGet]
      by_cases is : c = sep
      · subst is
        simp only [beq_self_eq_true, ite_true, step, sepNext, sepEnd]
        have back : (⟨width l + width m + c.utf8Size⟩ : String.Pos.Raw).unoffsetBy ⟨1⟩ =
            ⟨width l + width m⟩ := by
          simp only [String.Pos.Raw.ext_iff, String.Pos.Raw.byteIdx_unoffsetBy, small]
          omega
        rw [back, extract_at]
        have := ih (l ++ m ++ [c]) [] (String.ofList m :: acc)
        have w : width (l ++ m ++ [c]) = width l + width m + c.utf8Size := by
          simp only [width_append, width]
          omega
        have shape2 : l ++ m ++ [c] ++ ([] ++ r) = l ++ (m ++ c :: r) := by simp
        rw [shape2, w] at this
        simp only [width, Nat.add_zero] at this
        rw [this, List.splitOnPPrepend_cons_pos (by simp)]
        simp
      · have ne : (c == sep) = false := by simpa using is
        simp only [ne, Bool.false_eq_true, ite_false, String.Pos.Raw.unoffsetBy_zero, step]
        have := ih l (m ++ [c]) acc
        have w : width (m ++ [c]) = width m + c.utf8Size := by
          simp only [width_append, width]
          omega
        have shape2 : l ++ (m ++ [c] ++ r) = l ++ (m ++ c :: r) := by simp
        rw [shape2, w, ← Nat.add_assoc] at this
        rw [this, List.splitOnPPrepend_cons_neg (by simpa using is)]
        simp
    · simp only [String.Pos.Raw.atEnd, utf8ByteSize_ofList, width_append, width, decide_eq_true_eq]
      omega

theorem split_is {sep : Char} (small : sep.utf8Size = 1) (s : String) :
    s.splitOn (String.ofList [sep]) = (s.toList.splitOn sep).map String.ofList := by
  have aux := split_loop small s.toList [] [] []
  simp only [List.nil_append, width, Nat.add_zero, String.ofList_toList, List.reverse_nil,
    List.splitOnPPrepend_nil_right] at aux
  have some' : ¬ (String.ofList [sep] == "") = true := by
    intro same
    have := congrArg String.toList (eq_of_beq same)
    rw [String.toList_ofList] at this
    cases this
  rw [String.splitOn, ite_eq_right some', List.splitOn_eq_splitOnP]
  exact aux

end Split

/-- The splitter keeps the frozen grammar's reading of a path: core `split` = legacy `splitOn`. -/
theorem pathParts_splitOn (s : String) : pathParts s = s.splitOn "/" := by
  rw [pathParts, String.toList_split_char]
  exact (Split.split_is (sep := '/') (by decide) s).symm

theorem pathParts_ne_nil (s : String) : pathParts s ≠ [] := by
  intro empty
  have := pathParts_intercalate s
  rw [empty, String.intercalate_nil] at this
  have parts : pathParts "" = [""] := by
    rw [pathParts, String.toList_split_char]
    rfl
  rw [← this, parts] at empty
  cases empty

/-- A path = its parent ++ "/" ++ its name, or its name when it has no parent component. -/
theorem rebuild (s : String) :
    s = if (pathParts s).dropLast = [] then Fvapi.Store.pathName s
      else Fvapi.Store.pathParent s ++ "/" ++ Fvapi.Store.pathName s := by
  have ne := pathParts_ne_nil s
  have whole : pathParts s = (pathParts s).dropLast ++ [(pathParts s).getLast ne] :=
    (List.dropLast_concat_getLast ne).symm
  have name : Fvapi.Store.pathName s = (pathParts s).getLast ne := by
    unfold Fvapi.Store.pathName
    rw [List.getLast?_eq_some_getLast ne]
    rfl
  have parent : Fvapi.Store.pathParent s = String.intercalate "/" (pathParts s).dropLast := rfl
  conv => lhs; rw [← pathParts_intercalate s, whole]
  split
  · rename_i empty
    rw [empty, List.nil_append, String.intercalate_singleton, name]
  · rename_i nonempty
    rw [String.intercalate_append_of_ne_nil nonempty (List.cons_ne_nil _ _),
      String.intercalate_singleton, parent, name]

/-- `intercalate "/"` is empty only on `[]` and `[""]`. -/
theorem intercalate_empty {l : List String} (h : String.intercalate "/" l = "") :
    l = [] ∨ l = [""] := by
  match l, h with
  | [], _ => exact Or.inl rfl
  | [x], h =>
    rw [String.intercalate_singleton] at h
    exact Or.inr (by rw [h])
  | x :: y :: rest, h =>
    have := congrArg String.toList h
    rw [String.toList_intercalate] at this
    simp at this

/-- A valid fixture path's parent components are never the single empty component. -/
theorem fixturePath_dropLast {s : String} (h : fixturePath s = true) :
    (pathParts s).dropLast ≠ [""] := by
  unfold fixturePath at h
  split at h <;> simp_all
  rcases h with ⟨rfl | rfl, -⟩ <;> decide

/-- Two valid paths with the same parent + name are the same path. -/
theorem path_inj {a b : String} (va : fixturePath a = true) (vb : fixturePath b = true)
    (parent : Fvapi.Store.pathParent a = Fvapi.Store.pathParent b)
    (name : Fvapi.Store.pathName a = Fvapi.Store.pathName b) : a = b := by
  have ra := rebuild a
  have rb := rebuild b
  have pa : Fvapi.Store.pathParent a = String.intercalate "/" (pathParts a).dropLast := rfl
  have pb : Fvapi.Store.pathParent b = String.intercalate "/" (pathParts b).dropLast := rfl
  by_cases da : (pathParts a).dropLast = []
  · by_cases db : (pathParts b).dropLast = []
    · simp only [da, ↓reduceIte] at ra
      simp only [db, ↓reduceIte] at rb
      rw [ra, rb, name]
    · exfalso
      have : String.intercalate "/" (pathParts b).dropLast = "" := by
        rw [← pb, ← parent, pa, da, String.intercalate_nil]
      rcases intercalate_empty this with e | e
      · exact db e
      · exact fixturePath_dropLast vb e
  · by_cases db : (pathParts b).dropLast = []
    · exfalso
      have : String.intercalate "/" (pathParts a).dropLast = "" := by
        rw [← pa, parent, pb, db, String.intercalate_nil]
      rcases intercalate_empty this with e | e
      · exact da e
      · exact fixturePath_dropLast va e
    · simp only [da, ↓reduceIte] at ra
      simp only [db, ↓reduceIte] at rb
      rw [ra, rb, parent, name]

end Paths

section Import

/-- A loop whose body never stops early: success = every body call succeeded. -/
theorem forIn_ok {α : Type} {f : α → PUnit → Except Unit (ForInStep PUnit)}
    (yields : ∀ x r, f x PUnit.unit = .ok r → r = .yield PUnit.unit) :
    ∀ {l : List α} {u : PUnit}, forIn l PUnit.unit f = .ok u →
      ∀ x ∈ l, ∃ r, f x PUnit.unit = .ok r
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | a :: as, u, ran, x, hx => by
    rw [List.forIn_cons] at ran
    cases hf : f a PUnit.unit with
    | error e =>
      rw [hf] at ran
      cases ran
    | ok r =>
      have yr := yields a r hf
      subst yr
      rw [hf] at ran
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, hf⟩
      · exact forIn_ok yields ran x hx

theorem nodeId_some {nodes : List FixtureNode} {used : Nat} {x : String} {k : Nat}
    (h : Fvapi.Store.nodeId nodes used x = some k) :
    ∃ i node, nodes[i]? = some node ∧ node.path = x ∧ k = i + used + 2 := by
  unfold Fvapi.Store.nodeId at h
  cases hf : (nodes.zipIdx).find? (fun y => y.1.path == x) with
  | none =>
    rw [hf] at h
    cases h
  | some y =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hp := List.find?_some hf
    have hm := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hf)
    exact ⟨y.2, y.1, hm, by simpa using hp, h.symm⟩

theorem nodeId_isSome {nodes : List FixtureNode} {c : FixtureNode} (used : Nat) (hc : c ∈ nodes) :
    (Fvapi.Store.nodeId nodes used c.path).isSome := by
  unfold Fvapi.Store.nodeId
  cases hf : (nodes.zipIdx).find? (fun y => y.1.path == c.path) with
  | none =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    have := List.find?_eq_none.mp hf (c, i) (List.mem_zipIdx_iff_getElem?.mpr hi)
    simp at this
  | some y => rfl

/-- The parent key (the parent's id, else the root's) names one path among validated ones. -/
theorem parentKey_inj {nodes : List FixtureNode} {used : Nat} {a b : String}
    (ha : a ≠ "" → ∃ c ∈ nodes, c.path = a) (hb : b ≠ "" → ∃ c ∈ nodes, c.path = b)
    (same : (Fvapi.Store.nodeId nodes used a).getD (used + 1) =
      (Fvapi.Store.nodeId nodes used b).getD (used + 1)) :
    a = b := by
  cases hia : Fvapi.Store.nodeId nodes used a with
  | some ka =>
    obtain ⟨i, node, hi, pa, rfl⟩ := nodeId_some hia
    cases hib : Fvapi.Store.nodeId nodes used b with
    | some kb =>
      obtain ⟨j, node', hj, pb, rfl⟩ := nodeId_some hib
      rw [hia, hib, Option.getD_some, Option.getD_some] at same
      have ij : i = j := by omega
      subst ij
      rw [hi] at hj
      cases hj
      rw [← pa, ← pb]
    | none =>
      rw [hia, hib, Option.getD_some, Option.getD_none] at same
      omega
  | none =>
    cases hib : Fvapi.Store.nodeId nodes used b with
    | some kb =>
      obtain ⟨j, node', hj, pb, rfl⟩ := nodeId_some hib
      rw [hia, hib, Option.getD_some, Option.getD_none] at same
      omega
    | none =>
      have ea : a = "" := Classical.byContradiction fun ne => by
        obtain ⟨c, hc, rfl⟩ := ha ne
        have := nodeId_isSome used hc
        rw [hia] at this
        cases this
      have eb : b = "" := Classical.byContradiction fun ne => by
        obtain ⟨c, hc, rfl⟩ := hb ne
        have := nodeId_isSome used hc
        rw [hib] at this
        cases this
      rw [ea, eb]

/-- The shape import + crash install share: one stable window per inode, one stable version per
directory inode (its parent's bindings), no pending versions. -/
theorem image_unique (I : List Inode) (B : List Binding) (sel : SelectorWindow) (r pa lk : Nat)
    (ids : (I.map (·.id)).Nodup)
    (names : ∀ q, ((B.filter (·.parent == q)).map (·.name)).Nodup) :
    UniqueIds ⟨⟨I, B⟩, I.map (fun inode => ⟨inode.id, some inode, []⟩),
      (I.filter fun inode => inode.kind == .directory).map
        (fun inode => ⟨inode.id, B.filter (fun binding => binding.parent == inode.id), []⟩),
      sel, r, pa, lk⟩ ∧
    FileIdsP ⟨⟨I, B⟩, I.map (fun inode => ⟨inode.id, some inode, []⟩),
      (I.filter fun inode => inode.kind == .directory).map
        (fun inode => ⟨inode.id, B.filter (fun binding => binding.parent == inode.id), []⟩),
      sel, r, pa, lk⟩ := by
  refine ⟨⟨ids, names, ?_, ?_, ?_⟩, ?_⟩
  · show ((I.map fun inode => (⟨inode.id, some inode, []⟩ : FileWindow)).map (·.inode)).Nodup
    rw [List.map_map]
    exact ids
  · show (((I.filter fun inode => inode.kind == .directory).map fun inode =>
      (⟨inode.id, B.filter (fun binding => binding.parent == inode.id), []⟩ :
        DirectoryWindow)).map (·.directory)).Nodup
    rw [List.map_map]
    exact ids.sublist (List.filter_sublist.map _)
  · intro w inside
    have inside' : w ∈ (I.filter fun inode => inode.kind == .directory).map
        fun inode => (⟨inode.id, B.filter (fun binding => binding.parent == inode.id), []⟩ :
          DirectoryWindow) := inside
    obtain ⟨inode, _, rfl⟩ := List.mem_map.mp inside'
    exact ⟨names inode.id, fun v hv => absurd hv List.not_mem_nil⟩
  · intro w inside
    have inside' : w ∈ I.map fun inode => (⟨inode.id, some inode, []⟩ : FileWindow) := inside
    obtain ⟨inode, _, rfl⟩ := List.mem_map.mp inside'
    exact ⟨fun n hn => by cases hn; rfl, fun n hn => absurd hn List.not_mem_nil⟩

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, inj, nd => by
    rw [List.map_cons, List.nodup_cons]
    rw [List.nodup_cons] at nd
    refine ⟨fun inside => ?_, nodup_map_on (fun x hx y hy =>
      inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)) nd.2⟩
    obtain ⟨b, hb, same⟩ := List.mem_map.mp inside
    exact nd.1 (inj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self same ▸ hb)

theorem nodup_of_map {α β : Type} (f : α → β) : ∀ {l : List α}, (l.map f).Nodup → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun inside => h.1 (List.mem_map_of_mem inside), nodup_of_map f h.2⟩

theorem inj_on_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | [], _, _, _, hx, _, _ => absurd hx List.not_mem_nil
  | a :: l, h, x, y, hx, hy, same => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with ex | xl <;> rcases List.mem_cons.mp hy with ey | yl
    · rw [ex, ey]
    · subst ex
      exact absurd (by rw [same]; exact List.mem_map_of_mem yl) h.1
    · subst ey
      exact absurd (by rw [← same]; exact List.mem_map_of_mem xl) h.1
    · exact inj_on_nodup_map h.2 xl yl same

/-- The imported inode ids: the parent, the root after the run's last one, the nodes after it. -/
theorem fixture_ids (nodes : List FixtureNode) (used : Nat) :
    ((([⟨0, 1, .directory, .empty⟩, ⟨used + 1, 1, .directory, .empty⟩] : List Inode) ++
      nodes.zipIdx.map fun x =>
        (⟨x.2 + used + 2, 1, x.1.kind, x.1.bytes⟩ : Inode)).map (·.id)).Nodup := by
  have e : (nodes.zipIdx.map fun x =>
      (⟨x.2 + used + 2, 1, x.1.kind, x.1.bytes⟩ : Inode)).map (·.id) =
      (List.range' 0 nodes.length).map (· + used + 2) := by
    rw [List.map_map, ← List.zipIdx_map_snd 0 nodes, List.map_map]
    rfl
  rw [List.map_append, e, List.nodup_append]
  refine ⟨by simp, nodup_map_on (fun x _ y _ h => by omega) List.nodup_range', ?_⟩
  intro a ha b hb same
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ha
  omega

/-- Every node's parent key is ≥ 1. -/
theorem key_pos (nodes : List FixtureNode) (used : Nat) (x : String) :
    1 ≤ (Fvapi.Store.nodeId nodes used x).getD (used + 1) := by
  cases h : Fvapi.Store.nodeId nodes used x with
  | none => exact Nat.succ_pos used
  | some k =>
    obtain ⟨i, _, _, _, rfl⟩ := nodeId_some h
    rw [Option.getD_some]
    omega

theorem fixture_unique {nodes : List FixtureNode} {used : Nat} {p : Persistence}
    (ran : fixturePersistence nodes used = .ok p) : UniqueIds p ∧ FileIdsP p := by
  simp only [fixturePersistence] at ran
  split at ran
  · exact (throw_bind_ne_ok ran).elim
  · rename_i valid
    obtain ⟨_, loop, ran⟩ := FvapiProof.Store.N22Cuts.bind_ok ran
    simp only [pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    simp only [not_or, Classical.not_not, List.all_eq_true] at valid
    obtain ⟨paths, grammar⟩ := valid
    have body := forIn_ok (fun x r h => by
      try dsimp only at h
      split at h
      · exact (throw_bind_ne_ok h).elim
      · split at h
        · exact (throw_bind_ne_ok h).elim
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          exact h.symm) loop
    have parents : ∀ node ∈ nodes, Fvapi.Store.pathParent node.path ≠ "" →
        ∃ c ∈ nodes, c.path = Fvapi.Store.pathParent node.path := by
      intro node inside ne
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp inside
      obtain ⟨r, hr⟩ := body (node, i) (List.mem_zipIdx_iff_getElem?.mpr hi)
      try dsimp only at hr
      split at hr
      · exact (throw_bind_ne_ok hr).elim
      · rename_i ok
        have any : ((nodes.take i).any fun candidate => candidate.path ==
            Fvapi.Store.pathParent node.path && candidate.kind == .directory) = true := by
          simp only [not_and, Classical.not_not] at ok
          exact ok ne
        obtain ⟨c, hc, hcp⟩ := List.any_eq_true.mp any
        simp only [Bool.and_eq_true, beq_iff_eq] at hcp
        exact ⟨c, List.mem_of_mem_take hc, hcp.1⟩
    have nodup : nodes.Nodup := nodup_of_map FixtureNode.path paths
    refine image_unique _ _ _ _ _ _ (fixture_ids nodes used) fun q => ?_
    rw [List.filter_append, List.map_append]
    by_cases zero : q = 0
    · subst zero
      have gone : (nodes.map fun node => (⟨(Fvapi.Store.nodeId nodes used
          (Fvapi.Store.pathParent node.path)).getD (used + 1), Fvapi.Store.pathName node.path,
          (Fvapi.Store.nodeId nodes used node.path).getD 0⟩ : Binding)).filter
          (·.parent == 0) = [] :=
        List.filter_eq_nil_iff.mpr fun b hb => by
          obtain ⟨node, _, rfl⟩ := List.mem_map.mp hb
          have := key_pos nodes used (Fvapi.Store.pathParent node.path)
          simp only [beq_iff_eq]
          omega
      rw [gone]
      simp
    · have first : ([(⟨0, "store", used + 1⟩ : Binding)].filter (·.parent == q)) = [] := by
        simp only [List.filter_cons, List.filter_nil, beq_iff_eq]
        split
        · rename_i h
          exact absurd h.symm zero
        · rfl
      rw [first, List.map_nil, List.nil_append, List.filter_map, List.map_map]
      refine nodup_map_on (fun a ha b hb same => ?_) (nodup.sublist List.filter_sublist)
      have ha' := List.mem_filter.mp ha
      have hb' := List.mem_filter.mp hb
      simp only [Function.comp_def, beq_iff_eq] at ha' hb' same
      have parent := parentKey_inj (parents a ha'.1) (parents b hb'.1) (ha'.2.trans hb'.2.symm)
      have path := path_inj (grammar a ha'.1) (grammar b hb'.1) parent same
      exact inj_on_nodup_map paths ha'.1 hb'.1 path

/-- The import arm's persistence is `fixturePersistence` of the decoded nodes. -/
theorem decode_fixture {header : Value} {attachments : List DevProtocol.Attachment} {used : Nat}
    {fx : Persistence × List Acknowledgment}
    (ran : DevFixture.decode header attachments used = .ok fx) :
    ∃ nodes, fixturePersistence nodes used = .ok fx.1 := by
  simp only [DevFixture.decode] at ran
  split at ran
  · exact (throw_bind_ne_ok ran).elim
  · obtain ⟨nodes, _, ran⟩ := FvapiProof.Store.N22Cuts.bind_ok ran
    split at ran
    · exact (throw_bind_ne_ok ran).elim
    · obtain ⟨q, hq, ran⟩ := FvapiProof.Store.N22Cuts.bind_ok ran
      simp only [pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact ⟨nodes, hq⟩

/-- The admitted import's tables (`Tables.ofPersistence` of the decoded persistence, the import
arm's constructor) carry the runtime invariant and project back to that persistence. -/
theorem import_runtime {header : Value} {attachments : List DevProtocol.Attachment} {used : Nat}
    {fx : Persistence × List Acknowledgment}
    (ran : DevFixture.decode header attachments used = .ok fx) :
    RuntimeInv (Fvapi.Store.ModelTables.Core.ofPersistence fx.1) ∧
      (Fvapi.Store.ModelTables.Tables.ofPersistence fx.1).project = fx.1 := by
  obtain ⟨nodes, built⟩ := decode_fixture ran
  obtain ⟨u, f⟩ := fixture_unique built
  exact ⟨ofPersistence_runtime (FvapiProof.Store.N22Cuts.fixture_owned built) u f,
    FvapiProof.Store.N22Cuts.import_exact built⟩

end Import

end FvapiProof.Store.N22Fixture
