import FvapiProof.Store.StartupStep
import FvapiProof.Store.SnapshotLocal

/-! The store only appends: what a stored record + a logical reference mean at a state, they mean
at every state that extends it. -/
namespace FvapiProof.Store.WriterCarry

open FvapiSpec.Store Fvapi.Json
open FvapiProof.Store.StartupStep (Grows)

variable {a b : State} {w : World}

theorem at_grows {α : Type} {xs ys : List α} (grown : xs <+: ys) {i : Nat} {x : α}
    (found : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨more, rfl⟩ := grown
  have inside : i < xs.length := by
    rcases List.getElem?_eq_some_iff.mp found with ⟨h, _⟩
    exact h
  rw [List.getElem?_append_left inside]
  exact found

theorem find_grows {α : Type} {xs ys : List α} (grown : xs <+: ys) {p : α → Bool} {x : α}
    (found : xs.find? p = some x) : ys.find? p = some x := by
  obtain ⟨more, rfl⟩ := grown
  rw [List.find?_append, found]
  rfl

theorem introduced_grows (grown : a.authority <+: b.authority) {ref : LogicalRef} {g : Nat}
    (found : introducedGeneration a ref = some g) : introducedGeneration b ref = some g := by
  unfold introducedGeneration at *
  cases event : a.authority.find? (fun event => event.roots.contains ref) with
  | none => rw [event] at found; cases found
  | some e =>
    rw [event] at found
    rw [find_grows grown event]
    exact found

theorem expected_grows (grows : Grows a b) {stream : Stream} {position g : Nat}
    (found : ExpectedStreamGeneration a stream position = some g) :
    ExpectedStreamGeneration b stream position = some g := by
  obtain ⟨audits, _, revisions, _, answers, _, _, _, authority⟩ := grows
  unfold ExpectedStreamGeneration at *
  by_cases zero : position = 0
  · simp [zero] at found
  rw [ite_eq_right zero] at found ⊢
  cases stream with
  | authority =>
    simp only [Option.map_eq_some_iff] at found ⊢
    obtain ⟨x, get, same⟩ := found
    exact ⟨x, at_grows authority get, same⟩
  | requests =>
    simp only [Option.bind_eq_some_iff] at found ⊢
    obtain ⟨x, get, same⟩ := found
    exact ⟨x, at_grows audits get, introduced_grows authority same⟩
  | answers =>
    simp only [Option.bind_eq_some_iff] at found ⊢
    obtain ⟨x, get, same⟩ := found
    exact ⟨x, at_grows answers get, introduced_grows authority same⟩
  | changes =>
    simp only [Option.bind_eq_some_iff] at found ⊢
    obtain ⟨x, get, same⟩ := found
    exact ⟨x, at_grows revisions get, introduced_grows authority same⟩
  | attempts caller id =>
    simp only [Option.bind_eq_some_iff] at found ⊢
    obtain ⟨x, get, same⟩ := found
    exact ⟨x, find_grows revisions get, introduced_grows authority same⟩
  | evidence entry => exact introduced_grows authority found
  | checkpoint kind => simp at found

theorem block_grows (grows : Grows a b) {stream : Stream} {block : Block}
    (exact_ : BlockGeneration a w stream block) : BlockGeneration b w stream block := by
  obtain ⟨same, rest⟩ := exact_
  refine ⟨same, ?_⟩
  cases found : w.records block.ref with
  | none => simp [found] at rest
  | some segment =>
    simp only [found] at rest ⊢
    split at rest <;> rename_i kind
    · rw [ite_eq_left kind]
      exact ⟨rest.1, fun offset inside => expected_grows grows (rest.2 offset inside)⟩
    · rw [ite_eq_right kind]
      exact rest

theorem history_grows (grows : Grows a b) {head : Value} {stream : Stream} {items : List Value}
    (stored : HistoryAt a w head stream items) : HistoryAt b w head stream items := by
  rcases stored with empty | ⟨d, directory, same, blocks⟩
  · exact .inl empty
  · exact .inr ⟨d, directory, same, fun block inside => block_grows grows (blocks block inside)⟩

theorem cross_grows (grows : Grows a b) {hash : Hash} {kind : Kind} {p : Value}
    (cross : CrossRecord hash a w kind p) : CrossRecord hash b w kind p := by
  cases kind with
  | admissionReceipt =>
    obtain ⟨evidence, stored, rest⟩ := cross
    exact ⟨evidence, history_grows grows stored, rest⟩
  | deliveryReceipt =>
    obtain ⟨audit, found, names, answers, e, inside, rest⟩ := cross
    exact ⟨audit, found, names, answers, e, grows.2.2.2.1.subset inside, rest⟩
  | _ => exact cross

theorem meaning_grows (grows : Grows a b) (founder : a.founder = b.founder) {A : AddressMap}
    {logical : LogicalRef} {ref : AnyRecordRef} {p : Value}
    (means : Meaning a A w logical ref p) : Meaning b A w logical ref p := by
  obtain ⟨audits, origins, revisions, entries, answers, admissions, deliveries, descriptors, _⟩ :=
    id grows
  obtain ⟨same, found, rest⟩ := means
  refine ⟨same, found, ?_⟩
  cases logical with
  | entry id =>
    obtain ⟨kind, e, inside, rest⟩ := rest
    exact ⟨kind, e, entries.subset inside, rest⟩
  | origin caller id =>
    obtain ⟨kind, o, inside, rest⟩ := rest
    exact ⟨kind, o, origins.subset inside, rest⟩
  | row caller id revision =>
    obtain ⟨kind, r, inside, isCaller, isId, isRevision, payload, items, stored, related⟩ := rest
    exact ⟨kind, r, revisions.subset inside, isCaller, isId, isRevision, payload, items,
      history_grows grows stored, related⟩
  | audit ordinal =>
    obtain ⟨kind, x, inside, rest⟩ := rest
    exact ⟨kind, x, audits.subset inside, rest⟩
  | answer caller id =>
    obtain ⟨kind, x, inside, rest⟩ := rest
    exact ⟨kind, x, answers.subset inside, rest⟩
  | admission id => exact ⟨rest.1, admissions.subset rest.2⟩
  | delivery operation => exact ⟨rest.1, deliveries.subset rest.2⟩
  | descriptor original =>
    exact ⟨rest.1, descriptors.subset rest.2.1, founder ▸ rest.2.2⟩

end FvapiProof.Store.WriterCarry
