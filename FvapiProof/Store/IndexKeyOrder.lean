import FvapiSpec.Store.IndexKey

/-! E-A56 P21 (steward A63 Q2): the local chunk rule compares adjacent keys only; on any key
list this is the P22 strict order between every pair (transitive, irreflexive `KeyLess`), so no
key repeats. -/
namespace FvapiProof.Store.IndexKeyOrder

open FvapiSpec.Store

theorem atomLess_irrefl (a : KeyAtom) : ¬ AtomLess a a := by
  cases a <;> simp [AtomLess]

theorem atomLess_trans {a b c : KeyAtom} (first : AtomLess a b) (second : AtomLess b c) :
    AtomLess a c := by
  cases a <;> cases b <;> cases c <;> simp_all [AtomLess]
  · exact String.lt_trans first second
  · omega

theorem keyLess_irrefl (a : List KeyAtom) : ¬ KeyLess a a := by
  induction a with
  | nil => simp [KeyLess]
  | cons head tail ih => simp [KeyLess, atomLess_irrefl, ih]

theorem keyLess_trans {a b c : List KeyAtom} (first : KeyLess a b) (second : KeyLess b c) :
    KeyLess a c := by
  induction a generalizing b c with
  | nil => cases b <;> cases c <;> simp_all [KeyLess]
  | cons head tail ih =>
    cases b <;> cases c <;> simp_all [KeyLess]
    grind [atomLess_trans]

/-- Adjacent strict keys = strict between every pair (P22's order on the whole chunk). -/
theorem keysAscending_iff_pairwise : ∀ keys : List (List KeyAtom),
    KeysAscending keys ↔ keys.Pairwise KeyLess
  | [] => by simp [KeysAscending]
  | [_] => by simp [KeysAscending]
  | a :: b :: rest => by
    have tail := keysAscending_iff_pairwise (b :: rest)
    simp only [KeysAscending, tail, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨ab, bRest, pairs⟩
      exact ⟨⟨ab, fun c member => keyLess_trans ab (bRest c member)⟩, bRest, pairs⟩
    · rintro ⟨⟨ab, _⟩, bRest, pairs⟩
      exact ⟨ab, bRest, pairs⟩

/-- No key repeats within an ascending chunk. -/
theorem keysAscending_nodup {keys : List (List KeyAtom)} (ascending : KeysAscending keys) :
    keys.Nodup := by
  show keys.Pairwise fun a b => a ≠ b
  refine ((keysAscending_iff_pairwise keys).mp ascending).imp ?_
  intro a b less same
  subst same
  exact keyLess_irrefl a less

#print axioms keysAscending_iff_pairwise
#print axioms keysAscending_nodup

end FvapiProof.Store.IndexKeyOrder
