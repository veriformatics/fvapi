import FvapiSelf.Bundle
import FvapiProof.Bundle.Claims
import FvapiProof.Json.Access
import FvapiProof.Json.Corollaries
import FvapiProof.Json.ValidIff
import FvapiProof.Wire.Model

/-! The manifest's reader + the bundle's. -/
namespace FvapiProof.Bundle

open Fvapi.Bundle
open Fvapi.Json (Value)

theorem get_object (members : List (String × Value)) (name : String) :
    (Value.object members).get? name = (members.find? (·.1 == name)).map (·.2) := by
  obtain ⟨sorted, same, _, _, kept⟩ := FvapiProof.Json.object_law members
  rw [same, Value.get?, ← List.head?_filter, kept name, List.head?_filter]

theorem text_back {members : List (String × Value)} {name text : String}
    (there : (Value.object members).get? name = some (.str text)) :
    Manifest.text? (.object members) name = some text := by
  rw [Manifest.text?, there]; rfl

theorem number_back {members : List (String × Value)} {name : String} {number : Nat}
    (there : (Value.object members).get? name = some (.int number)) :
    Manifest.number? (.object members) name = some number := by
  rw [Manifest.number?, there]; rfl

theorem list_back {α : Type} {item? : Value → Option α} {item : α → Value}
    (back : ∀ each, item? (item each) = some each) {members : List (String × Value)}
    {name : String} {list : List α}
    (there : (Value.object members).get? name = some (.arr (list.map item))) :
    Manifest.list? item? (.object members) name = some list := by
  rw [Manifest.list?, there]
  show (list.map item).mapM item? = some list
  clear there
  induction list with
  | nil => rfl
  | cons first rest more => rw [List.map_cons, List.mapM_cons, back, more]; rfl

theorem texts_back {members : List (String × Value)} {name : String} {list : List String}
    (there : (Value.object members).get? name = some (Manifest.texts list)) :
    Manifest.list? Value.asStr? (.object members) name = some list :=
  list_back (item := Value.str) (fun _ => rfl) there

theorem file_back (file : Listed) : Manifest.file? (Manifest.fileValue file) = some file := by
  rw [Manifest.file?, Manifest.fileValue,
    text_back (name := "path") (text := file.path) (by rw [get_object]; rfl),
    number_back (name := "bytes") (number := file.bytes) (by rw [get_object]; rfl),
    text_back (name := "sha256") (text := file.sha256) (by rw [get_object]; rfl)]
  rfl

theorem proof_back (proof : Proved) :
    Manifest.proof? (Manifest.proofValue proof) = some proof := by
  rw [Manifest.proof?, Manifest.proofValue,
    texts_back (name := "axioms") (list := proof.axioms) (by rw [get_object]; rfl),
    number_back (name := "export") (number := proof.place) (by rw [get_object]; rfl)]
  rfl

theorem export_back (each : Export) :
    Manifest.export? (Manifest.exportValue each) = some each := by
  rw [Manifest.export?, Manifest.exportValue,
    texts_back (name := "axioms") (list := each.axioms) (by rw [get_object]; rfl),
    number_back (name := "bytes") (number := each.bytes) (by rw [get_object]; rfl),
    texts_back (name := "pieces") (list := each.pieces) (by rw [get_object]; rfl),
    text_back (name := "sha256") (text := each.sha256) (by rw [get_object]; rfl)]
  rfl

theorem foreign_back (part : Foreign) :
    Manifest.foreign? (Manifest.foreignValue part) = some part := by
  rw [Manifest.foreign?, Manifest.foreignValue,
    text_back (name := "path") (text := part.path) (by rw [get_object]; rfl),
    text_back (name := "licence_spdx") (text := part.licence) (by rw [get_object]; rfl),
    text_back (name := "source") (text := part.source) (by rw [get_object]; rfl)]
  rfl

theorem parts_back (manifest : Manifest) :
    Manifest.parts? (Manifest.value manifest) = some manifest.foreign := by
  obtain ⟨entry, files, profile, proofs, exports, foreign⟩ := manifest
  cases foreign with
  | nil =>
    have none_ : (Manifest.value ⟨entry, files, profile, proofs, exports, []⟩).get? "third_party" =
        none := by rw [Manifest.value, get_object]; rfl
    rw [Manifest.parts?, none_]
  | cons part parts =>
    have there : (Manifest.value ⟨entry, files, profile, proofs, exports, part :: parts⟩).get?
        "third_party" = some (.arr ((part :: parts).map Manifest.foreignValue)) := by
      rw [Manifest.value, get_object]; rfl
    rw [Manifest.parts?, there]
    exact list_back foreign_back there

theorem view_back (manifest : Manifest) :
    Manifest.view? (Manifest.value manifest) = some manifest := by
  rw [Manifest.view?, parts_back, Manifest.value,
    show (Value.object _).get? "entry" = some manifest.entry from by rw [get_object]; rfl,
    list_back file_back (name := "files") (list := manifest.files) (by rw [get_object]; rfl),
    text_back (name := "profile") (text := manifest.profile) (by rw [get_object]; rfl),
    list_back proof_back (name := "proofs") (list := manifest.proofs) (by rw [get_object]; rfl),
    list_back export_back (name := "exports") (list := manifest.exports)
      (by rw [get_object]; rfl)]
  rfl

/-! The rules. -/

theorem value_same (manifest : Manifest) :
    Manifest.value manifest = FvapiSpec.Bundle.value manifest := rfl

theorem table_same : Manifest.table = FvapiSpec.Bundle.manifestTable := rfl

theorem used_same : ∀ (seen : Nat) (places : List Nat),
    Manifest.used seen places = FvapiSpec.Bundle.used seen places
  | _, [] => rfl
  | seen, place :: rest => by
    rw [Manifest.used, FvapiSpec.Bundle.used, used_same seen rest, used_same (seen + 1) rest]

theorem print_length (manifest : Manifest) :
    (Manifest.print manifest).data.toList = FvapiSpec.Bundle.print manifest :=
  FvapiProof.Json.print_exact _

theorem fine_iff (manifest : Manifest) :
    Manifest.fine manifest = true ∧ ¬ Manifest.limit < (Manifest.print manifest).size ↔
      FvapiSpec.Bundle.Fine manifest := by
  have long : (Manifest.print manifest).size = (FvapiSpec.Bundle.print manifest).length := by
    rw [← print_length, Array.length_toList]; rfl
  rw [long, Nat.not_lt]
  simp only [Manifest.fine, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    ascending_iff, List.isSublist_iff_sublist, FvapiProof.Json.valid_iff,
    FvapiProof.Wire.shape_denotation, FvapiProof.Wire.known_denotation, used_same]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨shape, known⟩, valid⟩, targets⟩, proofs⟩, rests⟩, uses⟩, apart⟩, holds⟩,
      foreign⟩, once⟩, size⟩
    exact ⟨shape, known, valid, size, targets, proofs, rests, uses, apart, holds, foreign, once⟩
  · rintro ⟨shape, known, valid, size, targets, proofs, rests, uses, apart, holds, foreign, once⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨shape, known⟩, valid⟩, targets⟩, proofs⟩, rests⟩, uses⟩, apart⟩, holds⟩,
      foreign⟩, once⟩, size⟩

end FvapiProof.Bundle

namespace FvapiProof.Bundle.Claims

open Fvapi.Bundle
open FvapiProof.Bundle

theorem manifests : FvapiSelf.Bundle.Manifests := by
  intro text manifest
  have same : text.data.toList = FvapiSpec.Bundle.print manifest ↔
      Manifest.print manifest = text := by
    rw [← print_length]
    exact ⟨fun h => oct_inj h.symm, fun h => by rw [h]⟩
  rw [same]
  constructor
  · intro taken
    rw [Manifest.read] at taken
    split at taken
    · cases taken
    · rename_i within
      split at taken
      · cases taken
      · split at taken
        · cases taken
        · split at taken
          · rename_i right
            cases taken
            exact ⟨(fine_iff manifest).mp ⟨right.1, right.2 ▸ within⟩, right.2⟩
          · cases taken
  · rintro ⟨fine, rfl⟩
    obtain ⟨right, within⟩ := (fine_iff manifest).mpr fine
    have back : Fvapi.Json.decode (Manifest.print manifest) = .ok (Manifest.value manifest) :=
      FvapiProof.Json.print_decode _ fine.valid
    simp only [Manifest.read, within, ite_false, back, view_back, right, and_self, ite_true]

theorem bundles : FvapiSelf.Bundle.Bundles := by
  intro hash bytes bundle
  constructor
  · intro taken
    rw [Fvapi.Bundle.read] at taken
    split at taken
    · cases taken
    · cases taken
    · rename_i first files found
      split at taken
      · cases taken
      · rename_i manifest understood
        split at taken
        · rename_i listed_
          cases taken
          obtain ⟨proper, same⟩ := (reads bytes _).mp found
          obtain ⟨fine, text⟩ := (manifests first.bytes manifest).mp understood
          have head : first :: files = FvapiSpec.Bundle.content ⟨manifest, files⟩ := by
            have named := proper.first
            simp only [List.head?_cons, Option.map_some, Option.some.injEq] at named
            rw [FvapiSpec.Bundle.content, ← named, ← text]
          rw [head] at proper same
          exact ⟨⟨fine, proper, listed_⟩, same⟩
        · cases taken
  · rintro ⟨⟨fine, proper, files⟩, same⟩
    have found := (reads bytes (FvapiSpec.Bundle.content bundle)).mpr ⟨proper, same⟩
    have understood := (manifests ⟨(FvapiSpec.Bundle.print bundle.manifest).toArray⟩
      bundle.manifest).mpr ⟨fine, rfl⟩
    rw [Fvapi.Bundle.read, found]
    simp only [FvapiSpec.Bundle.content, understood]
    exact ite_eq_left files

end FvapiProof.Bundle.Claims
