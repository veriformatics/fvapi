import FvapiLean.Digest.Direct
import Init.ShareCommon
import Std.Data.HashMap

/-! The shipped `sd1` encoder (`docs/contracts/U5-lookup.md` D5): `Direct`'s recursion with a memo
table over the term's shared subterms and two limits. Every answer carries the proof that it is
`Direct`'s (`Out`), a remembered digest included, so sharing, allocation and visit order cannot
change a digest. -/

namespace FvapiLean.Digest

open Lean

/-- Limits that depend on the term alone. -/
structure Limits where
  /-- Term + level nodes visited; a remembered node counts once per use. -/
  visits : Nat := 10000000
  /-- Constructor levels from the type's root, metadata included. -/
  depth : Nat := 10000

/-! ## The memo table's equality test -/

def eqLevel : Level → Level → Bool
  | .zero, .zero => true
  | .succ a, .succ b => eqLevel a b
  | .max a b, .max c d => eqLevel a c && eqLevel b d
  | .imax a b, .imax c d => eqLevel a c && eqLevel b d
  | .param m, .param n => m == n
  | .mvar _, .mvar _ => true
  | _, _ => false

def eqLevels : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => eqLevel a b && eqLevels as bs
  | _, _ => false

/-- Equal terms, up to labels, binder info, the nondependency flag and the contents of metadata. -/
def eqExpr : Expr → Expr → Bool
  | .bvar i, .bvar j => i == j
  | .sort l, .sort m => eqLevel l m
  | .const n ls, .const m ms => n == m && eqLevels ls ms
  | .app f a, .app g b => eqExpr f g && eqExpr a b
  | .lam _ t b _, .lam _ u c _ => eqExpr t u && eqExpr b c
  | .forallE _ t b _, .forallE _ u c _ => eqExpr t u && eqExpr b c
  | .letE _ t v b _, .letE _ u w c _ => eqExpr t u && eqExpr v w && eqExpr b c
  | .lit (.natVal m), .lit (.natVal n) => m == n
  | .lit (.strVal s), .lit (.strVal t) => s == t
  | .proj s i e, .proj t j f => s == t && i == j && eqExpr e f
  | .mdata _ e, .mdata _ f => eqExpr e f
  | .fvar _, .fvar _ => true
  | .mvar _, .mvar _ => true
  | _, _ => false

theorem eqLevel_refl (l : Level) : eqLevel l l = true := by
  induction l <;> simp_all [eqLevel]

theorem eqLevels_refl (ls : List Level) : eqLevels ls ls = true := by
  induction ls <;> simp_all [eqLevels, eqLevel_refl]

theorem eqExpr_refl (e : Expr) : eqExpr e e = true := by
  induction e with
  | lit l => cases l <;> simp [eqExpr]
  | _ => simp_all [eqExpr, eqLevel_refl, eqLevels_refl]

/-- `eqExpr` with a pointer test first at every level: equal pointers need no comparison. -/
def same (a b : Expr) : { r : Bool // r = eqExpr a b } :=
  let body : Unit → { r : Bool // r = eqExpr a b } := fun _ =>
    match a, b with
    | .app f x, .app g y =>
      ⟨(same f g).1 && (same x y).1, by rw [(same f g).2, (same x y).2, eqExpr]⟩
    | .lam _ t e _, .lam _ u f _ =>
      ⟨(same t u).1 && (same e f).1, by rw [(same t u).2, (same e f).2, eqExpr]⟩
    | .forallE _ t e _, .forallE _ u f _ =>
      ⟨(same t u).1 && (same e f).1, by rw [(same t u).2, (same e f).2, eqExpr]⟩
    | .letE _ t v e _, .letE _ u w f _ =>
      ⟨(same t u).1 && (same v w).1 && (same e f).1, by
        rw [(same t u).2, (same v w).2, (same e f).2, eqExpr]⟩
    | .proj s i e, .proj t j f =>
      ⟨s == t && i == j && (same e f).1, by rw [(same e f).2, eqExpr]⟩
    | .mdata _ e, .mdata _ f => ⟨(same e f).1, by rw [(same e f).2, eqExpr]⟩
    | a, b => ⟨eqExpr a b, rfl⟩
  ⟨withPtrEq a b (fun u => (body u).1) fun h => by rw [(body ()).2, h, eqExpr_refl], (body ()).2⟩
termination_by structural a

variable {H : ByteArray → ByteArray}

theorem eqLevel_sound (us : List Name) (a b : Level) (h : eqLevel a b = true) :
    Direct.level H us a = Direct.level H us b := by
  induction a generalizing b with
  | zero => cases b <;> simp_all [eqLevel]
  | succ a ih =>
    cases b <;> simp only [eqLevel, Bool.false_eq_true] at h
    rw [Direct.level, Direct.level, ih _ h]
  | max a b iha ihb =>
    cases ‹Level› <;> simp only [eqLevel, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Direct.level, Direct.level, iha _ h.1, ihb _ h.2]
  | imax a b iha ihb =>
    cases ‹Level› <;> simp only [eqLevel, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Direct.level, Direct.level, iha _ h.1, ihb _ h.2]
  | param n => cases b <;> simp_all [eqLevel]
  | mvar m => cases b <;> simp_all [eqLevel, Direct.level]

theorem eqLevels_sound (us : List Name) (as bs : List Level) (out : ByteArray)
    (h : eqLevels as bs = true) : Direct.levels H us out as = Direct.levels H us out bs := by
  induction as generalizing bs out with
  | nil => cases bs <;> simp_all [eqLevels]
  | cons a as ih =>
    cases bs with
    | nil => simp [eqLevels] at h
    | cons b bs =>
      simp only [eqLevels, Bool.and_eq_true] at h
      rw [Direct.levels, Direct.levels, eqLevel_sound us a b h.1]
      exact congrArg _ (funext fun x => ih bs (out ++ x) h.2)

theorem eqLevels_length (as bs : List Level) (h : eqLevels as bs = true) :
    as.length = bs.length := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [eqLevels]
  | cons a as ih =>
    cases bs with
    | nil => simp [eqLevels] at h
    | cons b bs =>
      simp only [eqLevels, Bool.and_eq_true] at h
      simp [ih bs h.2]

theorem eqExpr_sound (us : List Name) (a b : Expr) (d : Nat) (h : eqExpr a b = true) :
    Direct.expr H us d a = Direct.expr H us d b := by
  induction a generalizing b d with
  | bvar i => cases b <;> simp_all [eqExpr]
  | sort l =>
    cases b <;> simp only [eqExpr, Bool.false_eq_true] at h
    rw [Direct.expr, Direct.expr, eqLevel_sound us _ _ h]
  | const n ls =>
    cases b <;> simp only [eqExpr, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [Direct.expr, Direct.expr, h.1, eqLevels_length _ _ h.2, eqLevels_sound us _ _ _ h.2]
  | app f x ihf ihx =>
    cases b <;> simp only [eqExpr, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Direct.expr, Direct.expr, ihf _ _ h.1, ihx _ _ h.2]
  | lam _ t e _ iht ihe =>
    cases b <;> simp only [eqExpr, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Direct.expr, Direct.expr, iht _ _ h.1, ihe _ _ h.2]
  | forallE _ t e _ iht ihe =>
    cases b <;> simp only [eqExpr, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Direct.expr, Direct.expr, iht _ _ h.1, ihe _ _ h.2]
  | letE _ t v e _ iht ihv ihe =>
    cases b <;> simp only [eqExpr, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [Direct.expr, Direct.expr, iht _ _ h.1.1, ihv _ _ h.1.2, ihe _ _ h.2]
  | lit l =>
    cases b with
    | lit k => cases l <;> cases k <;> simp_all [eqExpr]
    | _ => cases l <;> simp [eqExpr] at h
  | mdata _ e ih =>
    cases b <;> simp only [eqExpr, Bool.false_eq_true] at h
    rw [Direct.expr, Direct.expr, ih _ _ h]
  | proj s i e ih =>
    cases b <;> simp only [eqExpr, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rw [Direct.expr, Direct.expr, h.1.1, h.1.2, ih _ _ h.2]
  | fvar _ => cases b <;> simp_all [eqExpr, Direct.expr]
  | mvar _ => cases b <;> simp_all [eqExpr, Direct.expr]

theorem bind_ok {α β : Type} {x : Except Refusal α} {f : α → Except Refusal β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error r => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A digest under `d` binders holds under more. -/
theorem expr_mono (us : List Name) (e : Expr) (d k : Nat) (le : d ≤ k) (x : ByteArray)
    (h : Direct.expr H us d e = .ok x) : Direct.expr H us k e = .ok x := by
  induction e generalizing d k x with
  | bvar i =>
    simp only [Direct.expr] at h ⊢
    by_cases lt : i < d
    · simp only [lt, ↓reduceIte] at h
      simpa only [Nat.lt_of_lt_of_le lt le, ↓reduceIte] using h
    · simp only [lt, ↓reduceIte, reduceCtorEq] at h
  | app f a ihf iha =>
    rw [Direct.expr] at h ⊢
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    rw [ihf d k le y hy, iha d k le z hz]
    exact h
  | lam _ t b _ iht ihb =>
    rw [Direct.expr] at h ⊢
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    rw [iht d k le y hy, ihb (d + 1) (k + 1) (by omega) z hz]
    exact h
  | forallE _ t b _ iht ihb =>
    rw [Direct.expr] at h ⊢
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    rw [iht d k le y hy, ihb (d + 1) (k + 1) (by omega) z hz]
    exact h
  | letE _ t v b _ iht ihv ihb =>
    rw [Direct.expr] at h ⊢
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨z, hz, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    rw [iht d k le y hy, ihv d k le z hz, ihb (d + 1) (k + 1) (by omega) w hw]
    exact h
  | mdata _ e ih => exact ih d k le x h
  | proj s i e ih =>
    rw [Direct.expr] at h ⊢
    obtain ⟨y, hy, h⟩ := bind_ok h
    rw [ih d k le y hy]
    exact h
  | lit l => cases l <;> exact h
  | _ => exact h

/-! ## Answers with their proof -/

/-- What the encoder returns for a term whose plain result is `v`: `v` with its proof, or no
answer because a limit was met. -/
inductive Out (v : Except Refusal ByteArray) where
  | ok (digest : ByteArray) (h : v = .ok digest)
  | refused (r : Refusal) (h : v = .error r)
  | tooLarge

def Out.of : (v : Except Refusal ByteArray) → Out v
  | .ok x => .ok x rfl
  | .error r => .refused r rfl

/-- A digest under `depth` binders that was computed once. -/
structure Entry (H : ByteArray → ByteArray) (us : List Name) where
  e : Expr
  depth : Nat
  digest : ByteArray
  ok : Direct.expr H us depth e = .ok digest

/-- The visits so far + the remembered digests, by the term's cached hash. -/
structure Memo (H : ByteArray → ByteArray) (us : List Name) where
  visits : Nat := 0
  table : Std.HashMap UInt64 (List (Entry H us)) := {}

/-- The first entry of the same term under no more binders. -/
def scan {us : List Name} (e : Expr) (d : Nat) :
    List (Entry H us) → Option { x : ByteArray // Direct.expr H us d e = .ok x }
  | [] => none
  | c :: cs =>
    if h : c.depth ≤ d ∧ (same c.e e).1 = true then
      some ⟨c.digest, by
        rw [← eqExpr_sound us c.e e d ((same c.e e).2 ▸ h.2)]
        exact expr_mono us c.e c.depth d h.1 _ c.ok⟩
    else scan e d cs

def Memo.find? {us : List Name} (m : Memo H us) (e : Expr) (d : Nat) :
    Option { x : ByteArray // Direct.expr H us d e = .ok x } :=
  scan e d (m.table.getD e.hash [])

def Memo.insert {us : List Name} (m : Memo H us) (c : Entry H us) : Memo H us :=
  let bucket := m.table.getD c.e.hash []
  { m with table := m.table.insert c.e.hash (c :: bucket) }

/-- An encoding step: from the memo so far to an answer for `v` + the memo after it. -/
abbrev Step (H : ByteArray → ByteArray) (us : List Name) (v : Except Refusal ByteArray) :=
  Memo H us → Out v × Memo H us

/-- One step after another; the first refusal or limit ends both. -/
@[inline] def Step.bind {us : List Name} {v : Except Refusal ByteArray}
    {k : ByteArray → Except Refusal ByteArray} (s : Step H us v)
    (f : (x : ByteArray) → Step H us (k x)) : Step H us (v >>= k) := fun m =>
  match s m with
  | (.ok x h, m) =>
    match f x m with
    | (.ok y h', m) => (.ok y (h ▸ h'), m)
    | (.refused r h', m) => (.refused r (h ▸ h'), m)
    | (.tooLarge, m) => (.tooLarge, m)
  | (.refused r h, m) => (.refused r (by rw [h]; rfl), m)
  | (.tooLarge, m) => (.tooLarge, m)

@[inline] def Step.ok {us : List Name} (x : ByteArray) : Step H us (.ok x) :=
  fun m => (.ok x rfl, m)

@[inline] def Step.of {us : List Name} (v : Except Refusal ByteArray) : Step H us v :=
  fun m => (Out.of v, m)

/-- One visited node: the limits first, then `body`. -/
@[inline] def visit {us : List Name} {v : Except Refusal ByteArray} (lim : Limits) (nest : Nat)
    (body : Step H us v) : Step H us v := fun m =>
  if lim.visits ≤ m.visits ∨ lim.depth < nest then (.tooLarge, m)
  else body { m with visits := m.visits + 1 }

/-- A term's digest from the memo table, else from `body`, remembered. -/
@[inline] def remember {us : List Name} (e : Expr) (d : Nat)
    (body : Step H us (Direct.expr H us d e)) : Step H us (Direct.expr H us d e) := fun m =>
  match m.find? e d with
  | some ⟨x, h⟩ => (.ok x h, m)
  | none =>
    match body m with
    | (.ok x h, m) => (.ok x h, m.insert ⟨e, d, x, h⟩)
    | r => r

/-! ## The encoder -/

def goLevel (H : ByteArray → ByteArray) (us : List Name) (lim : Limits) (l : Level) (nest : Nat) :
    Step H us (Direct.level H us l) :=
  visit lim nest <|
    match l with
    | .succ l => (goLevel H us lim l (nest + 1)).bind fun x => .ok (node H levelDomain 1 x)
    | .max a b => (goLevel H us lim a (nest + 1)).bind fun x =>
      (goLevel H us lim b (nest + 1)).bind fun y => .ok (node H levelDomain 2 (x ++ y))
    | .imax a b => (goLevel H us lim a (nest + 1)).bind fun x =>
      (goLevel H us lim b (nest + 1)).bind fun y => .ok (node H levelDomain 3 (x ++ y))
    | .zero => .ok (node H levelDomain 0 .empty)
    | .param n =>
      .of (match us.idxOf? n with
        | some i => .ok (node H levelDomain 4 (pushNat .empty i))
        | none => .error .unboundLevel)
    | .mvar _ => .of (.error .levelMVar)
termination_by structural l

def goLevels (H : ByteArray → ByteArray) (us : List Name) (lim : Limits) (nest : Nat)
    (out : ByteArray) : (ls : List Level) → Step H us (Direct.levels H us out ls)
  | [] => .ok out
  | l :: ls => (goLevel H us lim l nest).bind fun x => goLevels H us lim nest (out ++ x) ls

def goExpr (H : ByteArray → ByteArray) (us : List Name) (lim : Limits) (e : Expr) (d nest : Nat) :
    Step H us (Direct.expr H us d e) :=
  visit lim nest <| remember e d <|
    match e with
    | .sort l => (goLevel H us lim l (nest + 1)).bind fun x => .ok (node H exprDomain 1 x)
    | .const n ls => (goLevels H us lim (nest + 1) (pushNat (name H n) ls.length) ls).bind fun x =>
      .ok (node H exprDomain 2 x)
    | .app f a => (goExpr H us lim f d (nest + 1)).bind fun x =>
      (goExpr H us lim a d (nest + 1)).bind fun y => .ok (node H exprDomain 3 (x ++ y))
    | .lam _ t b _ => (goExpr H us lim t d (nest + 1)).bind fun x =>
      (goExpr H us lim b (d + 1) (nest + 1)).bind fun y => .ok (node H exprDomain 4 (x ++ y))
    | .forallE _ t b _ => (goExpr H us lim t d (nest + 1)).bind fun x =>
      (goExpr H us lim b (d + 1) (nest + 1)).bind fun y => .ok (node H exprDomain 5 (x ++ y))
    | .letE _ t v b _ => (goExpr H us lim t d (nest + 1)).bind fun x =>
      (goExpr H us lim v d (nest + 1)).bind fun y =>
        (goExpr H us lim b (d + 1) (nest + 1)).bind fun z => .ok (node H exprDomain 6 (x ++ y ++ z))
    | .proj s i e => (goExpr H us lim e d (nest + 1)).bind fun x =>
      .ok (node H exprDomain 9 (pushNat (name H s) i ++ x))
    | .mdata _ e => goExpr H us lim e d (nest + 1)
    | .bvar i =>
      .of (if i < d then .ok (node H exprDomain 0 (pushNat .empty i)) else .error .looseBVar)
    | .lit (.natVal n) => .ok (node H exprDomain 7 (pushNat .empty n))
    | .lit (.strVal s) => .ok (node H exprDomain 8 (pushString .empty s))
    | .fvar _ => .of (.error .exprFVar)
    | .mvar _ => .of (.error .exprMVar)
termination_by structural e

/-- A statement's digest. The type is shared to the full first (`shareCommon'` = the identity), so
equal subterms are one object and the memo table's pointer test finds them. -/
def statement (H : ByteArray → ByteArray) (us : List Name) (type : Expr) (lim : Limits := {}) :
    Out (Direct.statement H us type) :=
  if distinct : us.Nodup then
    match (goExpr H us lim (ShareCommon.shareCommon' type) 0 1 {}).1 with
    | .ok x h => .ok (root H us x) (by
        have h : Direct.expr H us 0 type = .ok x := h
        simp only [Direct.statement, distinct, ↓reduceIte, h]
        rfl)
    | .refused r h => .refused r (by
        have h : Direct.expr H us 0 type = .error r := h
        simp only [Direct.statement, distinct, ↓reduceIte, h]
        rfl)
    | .tooLarge => .tooLarge
  else .refused .duplicateLevel (by simp only [Direct.statement, distinct, ↓reduceIte])

end FvapiLean.Digest
