import FvapiSelf.Digest
import FvapiProof.Hash

/-! Proofs of the statement-digest claims. -/

namespace FvapiProof.Digest

open Lean FvapiLean.Digest FvapiSelf.Digest
open FvapiSpec.Digest (onBytes refusal Agrees Answers levelNodes nodes levelHeight height)

variable {H : ByteArray → ByteArray}

private abbrev lst (b : ByteArray) : List UInt8 := b.data.toList

theorem lst_append (a b : ByteArray) : lst (a ++ b) = lst a ++ lst b := by
  simp [lst, ByteArray.data_append]

theorem lst_push (a : ByteArray) (x : UInt8) : lst (a.push x) = lst a ++ [x] := by
  simp [lst]

theorem lst_pushNat (out : ByteArray) (n : Nat) :
    lst (pushNat out n) = lst out ++ FvapiSpec.Digest.uleb n := by
  induction n using Nat.strongRecOn generalizing out with
  | _ n ih =>
    rw [pushNat, FvapiSpec.Digest.uleb]
    by_cases small : n < 128
    · simp only [small, ↓reduceIte, lst_push]
    · simp only [small, ↓reduceIte]
      rw [ih (n / 128) (by omega), lst_push, List.append_assoc]
      rfl

theorem lst_pushString (out : ByteArray) (s : String) :
    lst (pushString out s) = lst out ++ FvapiSpec.Digest.str s := by
  rw [pushString, lst_append, lst_pushNat, List.append_assoc]
  rfl

theorem hash_lst (b : ByteArray) : lst (H b) = onBytes H (lst b) := by
  simp only [onBytes, lst, Array.toArray_toList]

theorem node_exact (family : String) (domain : ByteArray)
    (h : lst domain = FvapiSpec.Digest.domain family) (tag : UInt8) (payload : ByteArray) :
    lst (node H domain tag payload) =
      FvapiSpec.Digest.node (onBytes H) family tag (lst payload) := by
  rw [node, hash_lst, lst_append, lst_push, h, FvapiSpec.Digest.node, List.append_assoc]
  rfl

theorem lst_domain (s : String) : lst (("fvapi:sd1:" ++ s).toUTF8.push 0) =
    FvapiSpec.Digest.domain s := by
  rw [lst_push, FvapiSpec.Digest.domain]

theorem nameDomain_exact : lst nameDomain = FvapiSpec.Digest.domain "name" := lst_domain "name"
theorem levelDomain_exact : lst levelDomain = FvapiSpec.Digest.domain "level" := lst_domain "level"
theorem exprDomain_exact : lst exprDomain = FvapiSpec.Digest.domain "expr" := lst_domain "expr"
theorem statementDomain_exact : lst statementDomain = FvapiSpec.Digest.domain "statement" :=
  lst_domain "statement"

theorem name_exact (n : Name) : lst (name H n) = FvapiSpec.Digest.name (onBytes H) n := by
  induction n with
  | anonymous => exact node_exact _ _ nameDomain_exact _ _
  | str p s ih =>
    rw [name, node_exact _ _ nameDomain_exact, lst_pushString, ih, FvapiSpec.Digest.name]
  | num p k ih =>
    rw [name, node_exact _ _ nameDomain_exact, lst_pushNat, ih, FvapiSpec.Digest.name]

/-- The plain recursion's result in the reviewed vocabulary. -/
def conv : Except Refusal ByteArray → Except FvapiSpec.Digest.Refusal (List UInt8)
  | .ok x => .ok (lst x)
  | .error r => .error (refusal r)

theorem conv_bind (v : Except Refusal ByteArray) (k : ByteArray → Except Refusal ByteArray)
    (g : List UInt8 → Except FvapiSpec.Digest.Refusal (List UInt8))
    (h : ∀ x, conv (k x) = g (lst x)) : conv (v >>= k) = conv v >>= g := by
  cases v with
  | ok x => exact h x
  | error r => rfl

theorem level_exact (us : List Name) (l : Level) :
    conv (Direct.level H us l) = FvapiSpec.Digest.level (onBytes H) us l := by
  induction l with
  | zero => exact congrArg Except.ok (node_exact _ _ levelDomain_exact _ _)
  | succ l ih =>
    rw [Direct.level, FvapiSpec.Digest.level, ← ih]
    exact conv_bind _ _ _ fun x => congrArg Except.ok (node_exact _ _ levelDomain_exact _ _)
  | max a b iha ihb =>
    rw [Direct.level, FvapiSpec.Digest.level, ← iha, ← ihb]
    refine conv_bind _ _ _ fun x => conv_bind _ _ _ fun y => congrArg Except.ok ?_
    rw [node_exact _ _ levelDomain_exact, lst_append]
  | imax a b iha ihb =>
    rw [Direct.level, FvapiSpec.Digest.level, ← iha, ← ihb]
    refine conv_bind _ _ _ fun x => conv_bind _ _ _ fun y => congrArg Except.ok ?_
    rw [node_exact _ _ levelDomain_exact, lst_append]
  | param n =>
    rw [Direct.level, FvapiSpec.Digest.level]
    cases us.idxOf? n with
    | none => rfl
    | some i =>
      refine congrArg Except.ok ?_
      rw [node_exact _ _ levelDomain_exact, lst_pushNat]
      rfl
  | mvar m => rfl

theorem levels_exact (us : List Name) (ls : List Level) (out : ByteArray) :
    conv (Direct.levels H us out ls) =
      FvapiSpec.Digest.levels (onBytes H) us ls >>= fun x => .ok (lst out ++ x) := by
  induction ls generalizing out with
  | nil =>
    simp only [Direct.levels, FvapiSpec.Digest.levels, conv]
    exact congrArg Except.ok (List.append_nil _).symm
  | cons l ls ih =>
    rw [Direct.levels, FvapiSpec.Digest.levels, ← level_exact]
    rw [conv_bind _ _ (fun x => FvapiSpec.Digest.levels (onBytes H) us ls >>= fun y =>
      .ok (lst out ++ (x ++ y))) fun x => (ih (out ++ x)).trans (by
        rw [lst_append]
        exact congrArg _ (funext fun y => congrArg Except.ok (List.append_assoc _ _ _)))]
    cases conv (Direct.level H us l) with
    | error r => rfl
    | ok x => cases FvapiSpec.Digest.levels (onBytes H) us ls <;> rfl

theorem expr_exact (us : List Name) (e : Expr) (d : Nat) :
    conv (Direct.expr H us d e) = FvapiSpec.Digest.expr (onBytes H) us d e := by
  induction e generalizing d with
  | bvar i =>
    rw [Direct.expr, FvapiSpec.Digest.expr]
    by_cases lt : i < d
    · simp only [lt, ↓reduceIte, conv]
      rw [node_exact _ _ exprDomain_exact, lst_pushNat]
      rfl
    · simp only [lt, ↓reduceIte, conv, refusal]
  | sort l =>
    rw [Direct.expr, FvapiSpec.Digest.expr, ← level_exact]
    exact conv_bind _ _ _ fun x => congrArg Except.ok (node_exact _ _ exprDomain_exact _ _)
  | const n ls =>
    rw [Direct.expr, FvapiSpec.Digest.expr]
    rw [conv_bind _ (fun x => .ok (node H exprDomain 2 x))
      (fun x => .ok (FvapiSpec.Digest.node (onBytes H) "expr" 2 x)) fun x =>
        congrArg Except.ok (node_exact _ _ exprDomain_exact _ _)]
    rw [levels_exact, lst_pushNat, name_exact]
    cases FvapiSpec.Digest.levels (onBytes H) us ls <;> rfl
  | app f a ihf iha =>
    rw [Direct.expr, FvapiSpec.Digest.expr, ← ihf, ← iha]
    refine conv_bind _ _ _ fun x => conv_bind _ _ _ fun y => congrArg Except.ok ?_
    rw [node_exact _ _ exprDomain_exact, lst_append]
  | lam _ t b _ iht ihb =>
    rw [Direct.expr, FvapiSpec.Digest.expr, ← iht, ← ihb]
    refine conv_bind _ _ _ fun x => conv_bind _ _ _ fun y => congrArg Except.ok ?_
    rw [node_exact _ _ exprDomain_exact, lst_append]
  | forallE _ t b _ iht ihb =>
    rw [Direct.expr, FvapiSpec.Digest.expr, ← iht, ← ihb]
    refine conv_bind _ _ _ fun x => conv_bind _ _ _ fun y => congrArg Except.ok ?_
    rw [node_exact _ _ exprDomain_exact, lst_append]
  | letE _ t v b _ iht ihv ihb =>
    rw [Direct.expr, FvapiSpec.Digest.expr, ← iht, ← ihv, ← ihb]
    refine conv_bind _ _ _ fun x => conv_bind _ _ _ fun y => conv_bind _ _ _ fun z =>
      congrArg Except.ok ?_
    rw [node_exact _ _ exprDomain_exact, lst_append, lst_append]
  | lit l =>
    cases l with
    | natVal n =>
      refine congrArg Except.ok ?_
      rw [node_exact _ _ exprDomain_exact, lst_pushNat]
      rfl
    | strVal s =>
      refine congrArg Except.ok ?_
      rw [node_exact _ _ exprDomain_exact, lst_pushString]
      rfl
  | mdata _ e ih => rw [Direct.expr, FvapiSpec.Digest.expr, ih]
  | proj s i e ih =>
    rw [Direct.expr, FvapiSpec.Digest.expr, ← ih]
    refine conv_bind _ _ _ fun x => congrArg Except.ok ?_
    rw [node_exact _ _ exprDomain_exact, lst_append, lst_pushNat, name_exact]
  | fvar f => rfl
  | mvar m => rfl

theorem statement_exact (us : List Name) (type : Expr) :
    conv (Direct.statement H us type) = FvapiSpec.Digest.statement (onBytes H) us type := by
  rw [Direct.statement, FvapiSpec.Digest.statement]
  by_cases distinct : us.Nodup
  · simp only [distinct, ↓reduceIte]
    rw [← expr_exact]
    refine conv_bind _ _ _ fun x => congrArg Except.ok ?_
    rw [root, hash_lst, lst_append, lst_pushNat, statementDomain_exact]
  · simp only [distinct, ↓reduceIte, conv, refusal]

theorem digest_exact : DigestExact := by
  intro H us type lim
  have exact := statement_exact (H := H) us type
  unfold Agrees
  cases FvapiLean.Digest.statement H us type lim with
  | ok x h => rw [h] at exact; exact exact.symm
  | refused r h => rw [h] at exact; exact exact.symm
  | tooLarge => trivial

/-! ## Erasure -/

/-- The universe labels `canon` uses. -/
def labels : Nat → List Name
  | 0 => []
  | n + 1 => labels n ++ [.num .anonymous n]

theorem labels_length (n : Nat) : (labels n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [labels, ih]

theorem mem_labels (n i : Nat) : .num .anonymous i ∈ labels n ↔ i < n := by
  induction n with
  | zero => simp [labels]
  | succ n ih => simp only [labels, List.mem_append, ih, List.mem_singleton, Name.num.injEq,
      true_and]; omega

theorem labels_nodup (n : Nat) : (labels n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    refine List.nodup_append.2 ⟨ih, by simp, ?_⟩
    intro a ha b hb same
    rw [List.mem_singleton] at hb
    rw [same, hb, mem_labels] at ha
    exact Nat.lt_irrefl _ ha

theorem labels_idxOf (n i : Nat) :
    (labels n).idxOf? (.num .anonymous i) = if i < n then some i else none := by
  induction n with
  | zero => simp [labels]
  | succ n ih =>
    rw [List.idxOf?] at ih ⊢
    rw [labels, List.findIdx?_append, ih, labels_length]
    by_cases below : i < n
    · simp only [below, ↓reduceIte, Nat.lt_succ_of_lt below]
      rfl
    · by_cases same : i = n
      · simp [same]
      · have beyond : ¬ i < n + 1 := by omega
        have other : ¬ n = i := fun h => same h.symm
        simp [below, beyond, other]

theorem canonLevel_exact (H : List UInt8 → List UInt8) (us : List Name) (l : Level) :
    FvapiSpec.Digest.level H (labels us.length) (FvapiSpec.Digest.canonLevel us l) =
      FvapiSpec.Digest.level H us l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [FvapiSpec.Digest.canonLevel, FvapiSpec.Digest.level, ih,
      FvapiSpec.Digest.level]
  | max a b iha ihb => rw [FvapiSpec.Digest.canonLevel, FvapiSpec.Digest.level, iha, ihb,
      FvapiSpec.Digest.level]
  | imax a b iha ihb => rw [FvapiSpec.Digest.canonLevel, FvapiSpec.Digest.level, iha, ihb,
      FvapiSpec.Digest.level]
  | param n =>
    rw [FvapiSpec.Digest.canonLevel, FvapiSpec.Digest.level, FvapiSpec.Digest.level,
      labels_idxOf]
    cases found : us.idxOf? n with
    | none => simp
    | some i =>
      have below : i < us.length := by
        obtain ⟨h, -⟩ := List.findIdx?_eq_some_iff_getElem.1 found
        exact h
      simp [below]
  | mvar m => rfl

theorem canonLevels_exact (H : List UInt8 → List UInt8) (us : List Name) (ls : List Level) :
    FvapiSpec.Digest.levels H (labels us.length) (ls.map (FvapiSpec.Digest.canonLevel us)) =
      FvapiSpec.Digest.levels H us ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.map_cons, FvapiSpec.Digest.levels, canonLevel_exact, ih,
      FvapiSpec.Digest.levels]

theorem canon_exact (H : List UInt8 → List UInt8) (us : List Name) (e : Expr) (d : Nat) :
    FvapiSpec.Digest.expr H (labels us.length) d (FvapiSpec.Digest.canon us e) =
      FvapiSpec.Digest.expr H us d e := by
  induction e generalizing d with
  | sort l => rw [FvapiSpec.Digest.canon, FvapiSpec.Digest.expr, canonLevel_exact,
      FvapiSpec.Digest.expr]
  | const n ls => rw [FvapiSpec.Digest.canon, FvapiSpec.Digest.expr, canonLevels_exact,
      List.length_map, FvapiSpec.Digest.expr]
  | app f a ihf iha => rw [FvapiSpec.Digest.canon, FvapiSpec.Digest.expr, ihf, iha,
      FvapiSpec.Digest.expr]
  | lam _ t b _ iht ihb => rw [FvapiSpec.Digest.canon, FvapiSpec.Digest.expr, iht, ihb,
      FvapiSpec.Digest.expr]
  | forallE _ t b _ iht ihb => rw [FvapiSpec.Digest.canon, FvapiSpec.Digest.expr, iht, ihb,
      FvapiSpec.Digest.expr]
  | letE _ t v b _ iht ihv ihb => rw [FvapiSpec.Digest.canon, FvapiSpec.Digest.expr, iht, ihv,
      ihb, FvapiSpec.Digest.expr]
  | mdata _ e ih => rw [FvapiSpec.Digest.canon, ih, FvapiSpec.Digest.expr]
  | proj s i e ih => rw [FvapiSpec.Digest.canon, FvapiSpec.Digest.expr, ih,
      FvapiSpec.Digest.expr]
  | lit l => cases l <;> rfl
  | _ => rfl

theorem canon_statement (H : List UInt8 → List UInt8) (us : List Name) (type : Expr)
    (distinct : us.Nodup) : FvapiSpec.Digest.statement H us type =
      FvapiSpec.Digest.statement H (labels us.length) (FvapiSpec.Digest.canon us type) := by
  rw [FvapiSpec.Digest.statement, FvapiSpec.Digest.statement]
  simp only [distinct, labels_nodup, ↓reduceIte, canon_exact, labels_length]

theorem distinct_of_ok {H : List UInt8 → List UInt8} {us : List Name} {type : Expr}
    {x : List UInt8} (h : FvapiSpec.Digest.statement H us type = .ok x) : us.Nodup := by
  rw [FvapiSpec.Digest.statement] at h
  by_cases distinct : us.Nodup
  · exact distinct
  · simp only [distinct, ↓reduceIte, reduceCtorEq] at h

theorem answers_exact {v : Except Refusal ByteArray} {a : Out v} {x : ByteArray}
    {r : Except FvapiSpec.Digest.Refusal (List UInt8)} (agrees : Agrees a r)
    (answers : Answers a x) : r = .ok (lst x) := by
  cases a with
  | ok y h =>
    have answers : y = x := answers
    subst answers
    exact agrees
  | refused r h => exact answers.elim
  | tooLarge => exact answers.elim

theorem digest_erasure : DigestErasure := by
  intro H us vs s t lim lim' x y size same hx hy
  have ex := answers_exact (digest_exact H us s lim) hx
  have ey := answers_exact (digest_exact H vs t lim') hy
  have hu := distinct_of_ok ex
  have hv := distinct_of_ok ey
  rw [canon_statement _ us s hu, size, same, ← canon_statement _ vs t hv, ey] at ex
  have bytes : lst y = lst x := Except.ok.inj ex
  exact (ByteArray.ext (Array.toList_inj.1 bytes)).symm

/-! ## Text -/

theorem hexChars_length (bs : List UInt8) :
    (FvapiSpec.Hash.hexChars bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [FvapiSpec.Hash.hexChars, List.flatMap_cons, List.length_append]
    rw [FvapiSpec.Hash.hexChars] at ih
    rw [ih]
    simp only [List.length_cons, List.length_nil]
    omega

theorem digest_text : DigestText := by
  intro digest
  have chars : (FvapiLean.Digest.text digest).toList =
      FvapiSpec.Digest.text digest.data.toList := by
    rw [FvapiLean.Digest.text, String.toList_append, FvapiProof.Hash.hex_exact,
      FvapiSpec.Digest.text]
  refine ⟨chars, fun size => ?_⟩
  rw [← String.length_toList, chars, FvapiSpec.Digest.text, List.length_append, hexChars_length]
  have : digest.data.toList.length = 32 := by simpa using size
  rw [this]
  rfl

/-! ## The limits -/

/-- `s` answers, and visits at most `cost` nodes, when that many visits are left. -/
def Within {us : List Name} {v : Except Refusal ByteArray} (lim : Limits) (cost : Nat)
    (s : Step H us v) : Prop :=
  ∀ m, m.visits + cost ≤ lim.visits → (s m).1 ≠ .tooLarge ∧ (s m).2.visits ≤ m.visits + cost

theorem Within.mono {us : List Name} {v : Except Refusal ByteArray} {lim : Limits} {a b : Nat}
    {s : Step H us v} (h : Within lim a s) (le : a ≤ b) : Within lim b s := by
  intro m room
  have := h m (by omega)
  exact ⟨this.1, by omega⟩

theorem within_ok {us : List Name} (lim : Limits) (x : ByteArray) :
    Within lim 0 (Step.ok (H := H) (us := us) x) := fun _ _ => ⟨nofun, Nat.le_refl _⟩

theorem within_of {us : List Name} (lim : Limits) (v : Except Refusal ByteArray) :
    Within lim 0 (Step.of (H := H) (us := us) v) := by
  intro _ _
  refine ⟨?_, Nat.le_refl _⟩
  cases v <;> exact nofun

theorem within_bind {us : List Name} {v : Except Refusal ByteArray}
    {k : ByteArray → Except Refusal ByteArray} {lim : Limits} {a b : Nat} {s : Step H us v}
    {f : (x : ByteArray) → Step H us (k x)} (hs : Within lim a s) (hf : ∀ x, Within lim b (f x)) :
    Within lim (a + b) (s.bind f) := by
  intro m room
  have first := hs m (by omega)
  unfold Step.bind
  rcases out : s m with ⟨o, m'⟩
  rw [out] at first
  cases o with
  | tooLarge => exact absurd rfl first.1
  | refused r h => exact ⟨nofun, by have := first.2; dsimp only at this ⊢; omega⟩
  | ok x h =>
    have second := hf x m' (by have := first.2; simp only at this; omega)
    dsimp only
    rcases out' : f x m' with ⟨o', m''⟩
    rw [out'] at second
    have low := first.2
    have high := second.2
    simp only at low high
    cases o' with
    | tooLarge => exact absurd rfl second.1
    | refused r h' => exact ⟨nofun, by dsimp only; omega⟩
    | ok y h' => exact ⟨nofun, by dsimp only; omega⟩

theorem within_visit {us : List Name} {v : Except Refusal ByteArray} {lim : Limits}
    {nest cost : Nat} {body : Step H us v} (deep : nest ≤ lim.depth) (h : Within lim cost body) :
    Within lim (cost + 1) (visit lim nest body) := by
  intro m room
  have open' : ¬ (lim.visits ≤ m.visits ∨ lim.depth < nest) := by omega
  simp only [visit, open', ↓reduceIte]
  have := h { m with visits := m.visits + 1 } (by dsimp only; omega)
  exact ⟨this.1, by have := this.2; dsimp only at this; omega⟩

theorem within_remember {us : List Name} {lim : Limits} {cost : Nat} {e : Expr} {d : Nat}
    {body : Step H us (Direct.expr H us d e)} (h : Within lim cost body) :
    Within lim cost (remember e d body) := by
  intro m room
  unfold remember
  cases m.find? e d with
  | some found => exact ⟨nofun, by dsimp only; omega⟩
  | none =>
    have := h m room
    dsimp only
    rcases out : body m with ⟨o, m'⟩
    rw [out] at this
    cases o with
    | tooLarge => exact absurd rfl this.1
    | refused r h => exact this
    | ok x h => exact ⟨nofun, this.2⟩

/-- One child, then the node's hash. -/
theorem within_one {us : List Name} {lim : Limits} {v : Except Refusal ByteArray} {a : Nat}
    {s : Step H us v} (g : ByteArray → ByteArray) (hs : Within lim a s) :
    Within lim a (s.bind fun x => Step.ok (g x)) :=
  within_bind (b := 0) hs fun x => within_ok lim (g x)

/-- Two children, then the node's hash. -/
theorem within_two {us : List Name} {lim : Limits} {v w : Except Refusal ByteArray} {a b : Nat}
    {s : Step H us v} {t : Step H us w} (g : ByteArray → ByteArray → ByteArray)
    (hs : Within lim a s) (ht : Within lim b t) :
    Within lim (a + b) (s.bind fun x => t.bind fun y => Step.ok (g x y)) :=
  within_bind hs fun x => within_one (g x) ht

/-- Three children, then the node's hash. -/
theorem within_three {us : List Name} {lim : Limits} {v w z : Except Refusal ByteArray}
    {a b c : Nat} {s : Step H us v} {t : Step H us w} {r : Step H us z}
    (g : ByteArray → ByteArray → ByteArray → ByteArray) (hs : Within lim a s)
    (ht : Within lim b t) (hr : Within lim c r) :
    Within lim (a + b + c)
      (s.bind fun x => t.bind fun y => r.bind fun z => Step.ok (g x y z)) :=
  (within_bind hs fun x => within_two (g x) ht hr).mono (by omega)

theorem levelHeight_pos (l : Level) : 0 < levelHeight l := by
  cases l <;> simp [levelHeight]

theorem within_level (us : List Name) (lim : Limits) (l : Level) (nest : Nat)
    (deep : nest + levelHeight l ≤ lim.depth + 1) :
    Within lim (levelNodes l) (goLevel H us lim l nest) := by
  induction l generalizing nest with
  | succ l ih =>
    simp only [levelHeight] at deep
    have := levelHeight_pos l
    have body := within_one (fun x => node H levelDomain 1 x) (ih (nest + 1) (by omega))
    exact within_visit (v := Direct.level H us (.succ l)) (by omega) body
  | max a b iha ihb =>
    simp only [levelHeight] at deep
    have := levelHeight_pos a
    have body := within_two (fun x y => node H levelDomain 2 (x ++ y))
      (iha (nest + 1) (by omega)) (ihb (nest + 1) (by omega))
    exact within_visit (v := Direct.level H us (.max a b)) (by omega) body
  | imax a b iha ihb =>
    simp only [levelHeight] at deep
    have := levelHeight_pos a
    have body := within_two (fun x y => node H levelDomain 3 (x ++ y))
      (iha (nest + 1) (by omega)) (ihb (nest + 1) (by omega))
    exact within_visit (v := Direct.level H us (.imax a b)) (by omega) body
  | zero => exact within_visit (by simp only [levelHeight] at deep; omega) (within_ok lim _)
  | _ => exact within_visit (by simp only [levelHeight] at deep; omega) (within_of lim _)

theorem within_levels (us : List Name) (lim : Limits) (nest : Nat) (ls : List Level)
    (out : ByteArray) (deep : nest + (ls.map levelHeight).foldr max 0 ≤ lim.depth + 1) :
    Within lim (ls.map levelNodes).sum (goLevels H us lim nest out ls) := by
  induction ls generalizing out with
  | nil => exact within_ok lim _
  | cons l ls ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons] at deep ⊢
    exact within_bind (k := fun x => Direct.levels H us (out ++ x) ls)
      (within_level us lim l nest (by omega)) fun x => ih (out ++ x) (by omega)

theorem height_pos (e : Expr) : 0 < height e := by
  cases e <;> simp [height]

theorem within_expr (us : List Name) (lim : Limits) (e : Expr) (d nest : Nat)
    (deep : nest + height e ≤ lim.depth + 1) :
    Within lim (nodes e) (goExpr H us lim e d nest) := by
  induction e generalizing d nest with
  | sort l =>
    simp only [height] at deep
    have body := within_one (fun x => node H exprDomain 1 x)
      (within_level (H := H) us lim l (nest + 1) (by omega))
    exact within_visit (by omega) (within_remember (e := .sort l) (d := d) body)
  | const n ls =>
    simp only [height] at deep
    have body := within_one (fun x => node H exprDomain 2 x)
      (within_levels (H := H) us lim (nest + 1) ls (pushNat (name H n) ls.length) (by omega))
    exact within_visit (by omega) (within_remember (e := .const n ls) (d := d) body)
  | app f a ihf iha =>
    simp only [height] at deep
    have := height_pos f
    have body := within_two (fun x y => node H exprDomain 3 (x ++ y))
      (ihf d (nest + 1) (by omega)) (iha d (nest + 1) (by omega))
    exact within_visit (by omega) (within_remember (e := .app f a) (d := d) body)
  | lam n t b i iht ihb =>
    simp only [height] at deep
    have := height_pos t
    have body := within_two (fun x y => node H exprDomain 4 (x ++ y))
      (iht d (nest + 1) (by omega)) (ihb (d + 1) (nest + 1) (by omega))
    exact within_visit (by omega) (within_remember (e := .lam n t b i) (d := d) body)
  | forallE n t b i iht ihb =>
    simp only [height] at deep
    have := height_pos t
    have body := within_two (fun x y => node H exprDomain 5 (x ++ y))
      (iht d (nest + 1) (by omega)) (ihb (d + 1) (nest + 1) (by omega))
    exact within_visit (by omega) (within_remember (e := .forallE n t b i) (d := d) body)
  | letE n t v b i iht ihv ihb =>
    simp only [height] at deep
    have := height_pos t
    have body := within_three (fun x y z => node H exprDomain 6 (x ++ y ++ z))
      (iht d (nest + 1) (by omega)) (ihv d (nest + 1) (by omega))
      (ihb (d + 1) (nest + 1) (by omega))
    exact within_visit (by omega) (within_remember (e := .letE n t v b i) (d := d) body)
  | mdata m e ih =>
    simp only [height] at deep
    have := height_pos e
    exact within_visit (by omega)
      (within_remember (e := .mdata m e) (d := d) (ih d (nest + 1) (by omega)))
  | proj s i e ih =>
    simp only [height] at deep
    have := height_pos e
    have body := within_one (fun x => node H exprDomain 9 (pushNat (name H s) i ++ x))
      (ih d (nest + 1) (by omega))
    exact within_visit (by omega) (within_remember (e := .proj s i e) (d := d) body)
  | lit l =>
    have here : nest ≤ lim.depth := by simp only [height] at deep; omega
    cases l with
    | natVal n => exact within_visit here (within_remember (within_ok lim _))
    | strVal s => exact within_visit here (within_remember (within_ok lim _))
  | bvar i =>
    exact within_visit (by simp only [height] at deep; omega)
      (within_remember (e := .bvar i) (d := d) (within_of lim _))
  | fvar f =>
    exact within_visit (by simp only [height] at deep; omega)
      (within_remember (e := .fvar f) (d := d) (within_of lim _))
  | mvar m =>
    exact within_visit (by simp only [height] at deep; omega)
      (within_remember (e := .mvar m) (d := d) (within_of lim _))

theorem digest_answered : DigestAnswered := by
  intro H us type lim few flat
  have run := within_expr (H := H) us lim type 0 1 (by omega) {} (by dsimp only; omega)
  unfold FvapiLean.Digest.statement
  by_cases distinct : us.Nodup
  · simp only [distinct, ↓reduceDIte]
    have run : (goExpr H us lim (ShareCommon.shareCommon' type) 0 1 {}).1 ≠ .tooLarge := run.1
    split
    · exact nofun
    · exact nofun
    · rename_i none
      exact absurd none run
  · simp only [distinct, ↓reduceDIte]
    exact nofun

end FvapiProof.Digest

#print axioms FvapiProof.Digest.digest_exact
#print axioms FvapiProof.Digest.digest_answered
#print axioms FvapiProof.Digest.digest_erasure
#print axioms FvapiProof.Digest.digest_text
