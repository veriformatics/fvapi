import FvapiProof.Store.CrashTurn
import FvapiProof.Store.NativeKernel

/-! U4B, B5: a machine whose storage works answers what the store asks (contract
`docs/contracts/U4B-native.md` § 4): every legal call has a healthy answer, one that takes a name
away or gives a file another name while that name is there. -/
namespace FvapiProof.Store.CrashServed

open Fvapi.Sys FvapiSpec.StoreNative FvapiRef.Store.NativeCalls
open FvapiProof.Store.CrashTurn (Served)

variable {k : Kernel}

/-- Calls that need a name to be there. -/
def Named : Call → Bool
  | .renameNew _ _ _ | .link _ _ _ | .unlink _ _ | .replace _ _ _ => true
  | _ => false

theorem fresh_file (k : Kernel) : ∃ file, k.descriptor file = none := by
  obtain ⟨n, past⟩ : ∃ n, ∀ d ∈ k.held, d.file < n := by
    induction k.held with
    | nil => exact ⟨0, fun _ h => by cases h⟩
    | cons d rest ih =>
      obtain ⟨n, past⟩ := ih
      refine ⟨max n (d.file + 1), fun other inside => ?_⟩
      rcases List.mem_cons.mp inside with rfl | inside
      · omega
      · have := past other inside
        omega
  refine ⟨n, List.find?_eq_none.mpr fun d inside => ?_⟩
  have := past d inside
  simp only [beq_iff_eq]
  omega

theorem opened_fresh {file inode : Nat} (free : k.descriptor file = none) :
    { k with held := k.held ++ [⟨file, inode, 0⟩] } ∈ opened k file inode := by
  unfold opened
  rw [free]
  exact List.mem_singleton.mpr rfl

theorem kind_node {file : Nat} {kind : FvapiSpec.Store.NodeKind} (is : k.kind file = some kind) :
    ∃ held node, k.descriptor file = some held ∧ k.node file = some node ∧ node.kind = kind := by
  obtain ⟨node, there, same⟩ := Option.map_eq_some_iff.mp is
  obtain ⟨held, found, _⟩ := Option.bind_eq_some_iff.mp there
  exact ⟨held, node, found, there, same⟩

theorem legal_served {call : Call} (legal : Legal k call) (free : Named call = false) :
    Served k call := by
  obtain ⟨file', fresh⟩ := fresh_file k
  cases call with
  | openParent => exact ⟨.opened file', _, opened_fresh fresh, trivial⟩
  | openAt directory name mode =>
    obtain ⟨folder, below⟩ := Option.isSome_iff_exists.mp legal.1
    cases there : (k.disk.live.binding folder.id name).bind k.disk.live.inode with
    | none =>
      refine ⟨.errno 2, k, List.mem_cons_self, ?_⟩
      simp only [replyOf, Healthy, below, Option.bind_some, there]
    | some node =>
      by_cases fits : opens mode node.kind = true
      · refine ⟨.opened file', { k with held := k.held ++ [⟨file', node.id, 0⟩] }, ?_, trivial⟩
        simp only [replyOf, after, below, Option.bind_some, there, fits, ↓reduceIte]
        exact opened_fresh fresh
      · refine ⟨.errno (if mode = .lock then 21 else 20), k, ?_, ?_⟩
        · cases mode <;> exact List.mem_cons_self
        · simp only [replyOf, Healthy, below, Option.bind_some, there]
          cases mode with
          | directory => exact ⟨by simpa [opens] using fits, .inl rfl⟩
          | read => exact absurd rfl fits
          | lock => exact .inr ⟨by simpa [opens] using fits, rfl⟩
  | createFile directory name =>
    obtain ⟨folder, below⟩ := Option.isSome_iff_exists.mp legal.1
    by_cases there : (k.disk.live.binding folder.id name).isSome = true
    · exact ⟨.errno 17, k, List.mem_cons_self, rfl, folder, below, there⟩
    · have changed : renamed k (.createFile directory name) =
          some (made k folder name .regular) := by
        simp only [renamed, below, Option.bind_eq_bind, Option.bind_some, there,
          Bool.false_eq_true, ↓reduceIte]
      refine ⟨.opened file', { made k folder name .regular with
        held := (made k folder name .regular).held ++ [⟨file', k.next, 0⟩] }, ?_, trivial⟩
      simp only [replyOf, after, changed]
      exact opened_fresh fresh
  | makeDirectory directory name =>
    obtain ⟨folder, below⟩ := Option.isSome_iff_exists.mp legal.1
    by_cases there : (k.disk.live.binding folder.id name).isSome = true
    · exact ⟨.errno 17, k, List.mem_cons_self, rfl, folder, below, there⟩
    · have changed : renamed k (.makeDirectory directory name) =
          some (made k folder name .directory) := by
        simp only [renamed, below, Option.bind_eq_bind, Option.bind_some, there,
          Bool.false_eq_true, ↓reduceIte]
      exact ⟨.done, made k folder name .directory, by
        simp only [replyOf, after, changed]; exact List.mem_singleton.mpr rfl, trivial⟩
  | stat file =>
    obtain ⟨kind, is⟩ := Option.isSome_iff_exists.mp legal
    obtain ⟨held, node, _, there, _⟩ := kind_node is
    refine ⟨.facts { kind := (match node.kind with
      | .regular => .regular | .directory => .directory | .symlink => .other)
                     device := node.device, inode := 0, size := node.bytes.length }, k, ?_, trivial⟩
    simp only [replyOf, after, there]
    rw [ite_eq_left]
    · exact List.mem_singleton.mpr rfl
    · refine ⟨?_, trivial, fun _ => trivial⟩
      cases node.kind <;> rfl
  | read file count =>
    obtain ⟨held, node, found, there, kind⟩ := kind_node legal.1
    have some' := legal.2.1
    let bytes := (node.bytes.drop held.position).take count
    refine ⟨.bytes ⟨bytes.toArray⟩, advanced k file bytes.length, ?_, ?_⟩
    · simp only [replyOf, after, found, there]
      rw [ite_eq_left]
      · exact List.mem_singleton.mpr rfl
      · refine ⟨kind, List.length_take_le _ _, ?_⟩
        show bytes = _
        rw [List.length_take, List.take_eq_take_iff.mpr]
        simp
    · by_cases empty : bytes = []
      · refine .inr ⟨held, node, found, there, ?_⟩
        rcases List.take_eq_nil_iff.mp empty with none' | past
        · omega
        · exact List.drop_eq_nil_iff.mp past
      · exact .inl empty
  | write file bytes =>
    obtain ⟨held, node, found, there, kind⟩ := kind_node legal.1
    have some' := legal.2.1
    have changed : ∃ next, put k file (bytes.take bytes.length) = some next := by
      simp only [put, found, there, kind, Option.bind_eq_bind, Option.bind_some, ne_eq,
        not_true_eq_false, ↓reduceIte]
      exact ⟨_, rfl⟩
    obtain ⟨next, changed⟩ := changed
    refine ⟨.wrote bytes.length, advanced next file bytes.length, ?_, some'⟩
    simp only [replyOf, after, legal.1, Nat.lt_irrefl, ne_eq, not_true_eq_false, or_self,
      ↓reduceIte, Nat.ne_of_gt some', changed, Option.map_some]
    exact List.mem_singleton.mpr rfl
  | sync file =>
    obtain ⟨node, there⟩ : ∃ node, k.node file = some node := by
      rcases legal with is | is <;> obtain ⟨_, node, _, there, _⟩ := kind_node is <;>
        exact ⟨node, there⟩
    refine ⟨.done, if k.honest then { k with disk := barrier k.disk node } else k, ?_, trivial⟩
    simp only [replyOf, after, there]
    exact List.mem_singleton.mpr rfl
  | close file =>
    obtain ⟨kind, is⟩ := Option.isSome_iff_exists.mp legal
    obtain ⟨held, node, found, _, _⟩ := kind_node is
    refine ⟨.done, { k with
      held := k.held.filter fun held => held.file != file
      locked := k.locked.filter fun holder => holder != file }, ?_, trivial⟩
    simp only [replyOf, after, found, Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_singleton.mpr rfl
  | lock file =>
    obtain ⟨held, node, found, _, _⟩ := kind_node legal.1
    refine ⟨.done, { k with locked := some file }, ?_, trivial⟩
    have idle : k.locked.any (fun holder => holder != file) = false := by
      rcases legal.2 with is | is <;> rw [is] <;> simp
    simp only [replyOf, after, found, idle, Option.isNone_some, Bool.false_eq_true, or_self,
      ↓reduceIte]
    exact List.mem_singleton.mpr rfl
  | random count =>
    refine ⟨.bytes ⟨#[0]⟩, k, ?_, by simp [Healthy, replyOf]⟩
    have some' := legal.1
    simp only [replyOf, after]
    rw [ite_eq_left (by simpa using Nat.succ_le_of_lt some')]
    exact List.mem_singleton.mpr rfl
  | renameNew | link | unlink | replace => cases free

end FvapiProof.Store.CrashServed
