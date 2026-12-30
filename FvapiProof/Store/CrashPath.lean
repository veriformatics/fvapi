import FvapiProof.Store.N22Fixture
import FvapiProof.Store.CrashTable
import FvapiProof.Store.CrashCalls
import FvapiProof.DigestAnswer

open private Fvapi.Store.ModelIO.joined from Fvapi.Store.ModelIO

/-! U4B, B5: the paths of the store's files, taken apart: every one is a folder that is open + one
component in it (contract `docs/contracts/U4B-native.md` § 4, N4). -/
namespace FvapiProof.Store.CrashPath

open Fvapi.Store Fvapi.Store.ModelIO Fvapi.Sys FvapiProof.Store.CrashTable

theorem components_parts {path : String} (some' : path ≠ "") : components path = pathParts path :=
    by
  rw [components, ite_eq_right some', ← N22Fixture.pathParts_splitOn]

theorem parts_split (path : String) :
    pathParts path = (path.toList.splitOn '/').map String.ofList := by
  rw [pathParts, String.toList_split_char]

section Joined

variable {parent name : String}

theorem components_joined (slash : '/' ∉ name.toList) (named : name ≠ "") :
    components (Fvapi.Store.ModelIO.joined parent name) = components parent ++ [name] := by
  unfold Fvapi.Store.ModelIO.joined
  have one : name.toList.splitOn '/' = [name.toList] := List.splitOn_eq_singleton slash
  split
  · next root =>
    rw [root, components_parts named, parts_split, one]
    simp [components]
  · next root =>
    have whole : (parent ++ "/" ++ name).toList = parent.toList ++ '/' :: name.toList := by
      simp [String.toList_append]
    have some' : parent ++ "/" ++ name ≠ "" := by
      intro none
      rw [none] at whole
      simp at whole
    rw [components_parts some', components_parts root, parts_split, parts_split, whole,
      List.splitOn_append_cons_self, one, List.map_append]
    simp

theorem intercalate_components (path : String) :
    String.intercalate "/" (components path) = path := by
  by_cases none : path = ""
  · rw [none]; rfl
  · rw [components_parts none, N22Fixture.pathParts_intercalate]

theorem parentPath_joined (slash : '/' ∉ name.toList) (named : name ≠ "") :
    parentPath (Fvapi.Store.ModelIO.joined parent name) = parent := by
  rw [parentPath, components_joined slash named, List.dropLast_concat, intercalate_components]

/-- No path of a file is one of the store's two directories that go by a sign. -/
theorem joined_plain (dollar : '$' ∉ name.toList) (named : name ≠ "") :
    Fvapi.Store.ModelIO.joined parent name ≠ "" ∧
      Fvapi.Store.ModelIO.joined parent name ≠ "$root" ∧
      Fvapi.Store.ModelIO.joined parent name ≠ "$parent" := by
  unfold Fvapi.Store.ModelIO.joined
  split
  · exact ⟨named, by rintro rfl; exact dollar (by decide), by rintro rfl; exact dollar (by decide)⟩
  · have inside : '/' ∈ (parent ++ "/" ++ name).toList := by simp [String.toList_append]
    refine ⟨?_, ?_, ?_⟩ <;>
      · intro is
        rw [is] at inside
        exact absurd inside (by decide)

/-- Nor is such a path the root's. -/
theorem joined_inner (named : name ≠ "") (other : name ≠ "$root") :
    own (Fvapi.Store.ModelIO.joined parent name) ≠ "" := by
  have apart : Fvapi.Store.ModelIO.joined parent name ≠ "" ∧
      Fvapi.Store.ModelIO.joined parent name ≠ "$root" := by
    unfold Fvapi.Store.ModelIO.joined
    split
    · exact ⟨named, other⟩
    · have inside : '/' ∈ (parent ++ "/" ++ name).toList := by simp [String.toList_append]
      constructor <;>
        · intro is
          rw [is] at inside
          exact absurd inside (by decide)
  unfold own
  rw [ite_eq_right apart.2]
  exact apart.1

/-- The kernel's text + the shipped one speak of the same names. -/
theorem component_iff {name : String} :
    FvapiSpec.StoreNative.Component name ↔ Files.Component name := Iff.rfl

/-- The open folder + the name behind a path in it. -/
theorem place_joined {m : MachineOf Held} {k : FvapiSpec.StoreNative.Kernel} {t : List Open}
    {o : Open} (table : Table m k t) (latest : t.reverse.find? (·.path == own parent) = some o)
    (component : Files.Component name) (other : name ≠ "$root") :
    ∃ d, Held.place m (Fvapi.Store.ModelIO.joined parent name) = some (d, name) ∧
      view d = o.view := by
  obtain ⟨d, holder, same⟩ := table.holder latest
  refine ⟨d, ?_, same⟩
  have root : Fvapi.Store.ModelIO.joined parent name ≠ "$root" := by
    intro is
    have parts := components_joined (parent := parent) component.2.2.2.1 component.1
    rw [is, show components "$root" = ["$root"] by
      rw [components_parts (by decide), parts_split]; rfl] at parts
    have := (List.append_eq_singleton_iff.mp parts.symm)
    rcases this with ⟨_, last⟩ | ⟨_, last⟩
    · exact other (List.cons.inj last).1
    · cases last
  unfold Held.place
  rw [ite_eq_right root]
  simp only [parentPath_joined component.2.2.2.1 component.1,
    components_joined component.2.2.2.1 component.1, List.getLast?_concat, Option.getD_some,
    component, not_true_eq_false, ↓reduceIte, holder]
  rfl

end Joined

/-! The names. -/

theorem hex_free {n : Nat} {s : String} (hex : Hex n s) {c : Char} (other : lowerHex c = false) :
    c ∉ s.toList := by
  intro inside
  have := List.all_eq_true.mp hex.2 c inside
  rw [other] at this
  cases this

theorem hex_component {n : Nat} {s : String} (hex : Hex n s) (some' : 0 < n) :
    Files.Component s := by
  refine ⟨?_, ?_, ?_, hex_free hex (by decide), hex_free hex (by decide)⟩
  · rintro rfl
    have := hex.1
    simp at this
    omega
  · rintro rfl
    exact hex_free hex (c := '.') (by decide) (by decide)
  · rintro rfl
    exact hex_free hex (c := '.') (by decide) (by decide)

theorem temporary_component {id : String} (hex : Hex 32 id) :
    Files.Component (".fvapi-tmp-" ++ id) := by
  have whole : (".fvapi-tmp-" ++ id).toList = ".fvapi-tmp-".toList ++ id.toList :=
    String.toList_append
  have long : 11 ≤ (".fvapi-tmp-" ++ id).toList.length := by
    rw [whole, List.length_append]
    have : ".fvapi-tmp-".toList.length = 11 := by decide
    omega
  have inside : ∀ c, c ∉ ".fvapi-tmp-".toList → lowerHex c = false →
      c ∉ (".fvapi-tmp-" ++ id).toList := by
    intro c first other
    rw [whole, List.mem_append]
    exact fun h => h.elim first (hex_free hex other)
  refine ⟨?_, ?_, ?_, inside '/' (by decide) (by decide), inside '\x00' (by decide) (by decide)⟩ <;>
    · intro is
      rw [is] at long
      exact absurd long (by decide)

theorem temporary_name {id : String} : CrashCalls.Temporary (".fvapi-tmp-" ++ id) := ⟨id, rfl⟩

theorem temporary_other {id : String} : ".fvapi-tmp-" ++ id ≠ "$root" := by
  intro is
  have := congrArg String.toList is
  rw [String.toList_append] at this
  have := congrArg List.head? this
  simp at this

theorem temporary_starts {name : String} (temporary : CrashCalls.Temporary name) :
    name.toList.head? = some '.' := by
  obtain ⟨id, rfl⟩ := temporary
  rw [String.toList_append]
  simp

theorem temporary_plain {name : String} (temporary : CrashCalls.Temporary name) :
    name ≠ "CURRENT" := by
  rintro rfl
  exact absurd (temporary_starts temporary) (by decide)

/-- An object's own name is a lasting one. -/
theorem hex_lasting {n : Nat} {s : String} (hex : Hex n s) : ¬ CrashCalls.Temporary s := by
  intro temporary
  have := temporary_starts temporary
  exact hex_free hex (c := '.') (by decide) (List.mem_of_head? this)

end FvapiProof.Store.CrashPath
