import Fvapi.Serve.Core
import FvapiProof.Json.Print
import FvapiProof.Store.ReadCell
import FvapiProof.Wire.Request
import FvapiSpec.Serve

/-! The lookup that the program makes of a request = the one that the reviewed text says that the
request brings. -/
namespace FvapiProof.Serve

open Fvapi.Json Fvapi.Serve
open Fvapi.Http (Bytes Head)
open Fvapi.Wire (Route HasShape HasKnown ScalarAccepts)
open FvapiSpec.Serve

/-! ## The keys in a lookup's body -/

def wireKeys : Fvapi.Wire.Schema := .record [("spec_id", false, .scalar .ident),
  ("artifact_sha256", false, .scalar .sha256), ("statement_digest", false, .scalar .digest)] []

theorem key_kept (members : List (String × Value)) {name : String}
    (inside : name ∈ ["spec_id", "artifact_sha256", "statement_digest"]) :
    (Fvapi.Wire.project wireKeys (.obj members)).get? name = (Value.obj members).get? name := by
  simp only [wireKeys, Fvapi.Wire.project, Fvapi.Wire.projectFields]
  have at_ : ∀ given : List (String × Value), (Value.object given).get? name =
      (given.find? (·.1 == name)).map (·.2) :=
    fun given => FvapiProof.Store.ReadCell.object_member given name
  rw [at_]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  cases one : (Value.obj members).get? "spec_id" <;>
    cases two : (Value.obj members).get? "artifact_sha256" <;>
      cases three : (Value.obj members).get? "statement_digest" <;>
        rcases inside with rfl | rfl | rfl <;> simp [one, two, three]

theorem key_text {members : List (String × Value)}
    (shape : HasShape wireKeys (.obj members)) :
    (∀ child ∈ (Value.obj members).get? "spec_id", ScalarAccepts .ident child) ∧
    (∀ child ∈ (Value.obj members).get? "artifact_sha256", ScalarAccepts .sha256 child) ∧
    ∀ child ∈ (Value.obj members).get? "statement_digest", ScalarAccepts .digest child := by
  simp only [wireKeys, HasShape, Fvapi.Wire.FieldsHasShape] at shape
  obtain ⟨one, two, three, _⟩ := shape
  refine ⟨fun child is => ?_, fun child is => ?_, fun child is => ?_⟩
  · rw [Option.mem_def.mp is] at one
    exact one
  · rw [Option.mem_def.mp is] at two
    exact two
  · rw [Option.mem_def.mp is] at three
    exact three

theorem text_there {value : Value} {name text : String}
    (is : text ∈ textOf? value name) : value.get? name = some (.str text) := by
  unfold textOf? at is
  cases found : value.get? name with
  | none => rw [found] at is; cases is
  | some child =>
    rw [found] at is
    cases child with
    | str own => cases is; rfl
    | null | bool _ | int _ | arr _ | obj _ => cases is

private theorem scalar_text {kind : Fvapi.Wire.Scalar} {child : Value}
    (is : kind = .ident ∨ kind = .sha256 ∨ kind = .digest) (own : ScalarAccepts kind child) :
    ∃ text, child = .str text := by
  cases child with
  | str text => exact ⟨text, rfl⟩
  | null | bool _ | int _ | arr _ | obj _ => rcases is with rfl | rfl | rfl <;> exact own.elim

private theorem text_or_none {value : Value} {name : String}
    (text : ∀ child ∈ value.get? name, ∃ own, child = .str own) :
    value.get? name = (textOf? value name).map Value.str := by
  unfold textOf?
  cases found : value.get? name with
  | none => rfl
  | some child =>
    obtain ⟨own, rfl⟩ := text child found
    rfl

private theorem text_back {value : Value} {name : String} {text : Option String}
    (is : value.get? name = text.map Value.str) : textOf? value name = text := by
  unfold textOf?
  rw [is]
  cases text <;> rfl

/-- The keys of a body that the route takes: each a text, or it is not there. -/
theorem keys_texts {query body : ByteArray} {wire : Fvapi.Wire.Request} {keys : Value}
    (told : FvapiSpec.Wire.RequestOutcome .lookup query body (.ok wire))
    (is : wire.body = .json keys) {name : String}
    (inside : name ∈ ["spec_id", "artifact_sha256", "statement_digest"]) :
    keys.get? name = (textOf? keys name).map Value.str := by
  cases told with
  | @ok pairs read _ body_ _ known _ shape rule =>
    cases body_ with
    | @jsonOk _ members _ =>
      obtain ⟨shape, _⟩ := shape
      have shape : HasShape wireKeys (.obj members) := (Wire.shape_denotation _ _).mpr shape
      have same : keys = Fvapi.Wire.project wireKeys (.obj members) := by
        rw [Wire.projection_denotation]
        exact (Fvapi.Wire.Body.json.inj is).symm
      subst same
      refine text_or_none ?_
      rw [key_kept members inside]
      obtain ⟨one, two, three⟩ := key_text shape
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl
      · exact fun child is => scalar_text (.inl rfl) (one child is)
      · exact fun child is => scalar_text (.inr (.inl rfl)) (two child is)
      · exact fun child is => scalar_text (.inr (.inr rfl)) (three child is)

/-! ## The lookup -/

section

variable {hash : Fvapi.Store.Hash} {founder : Founder} {query body : ByteArray} {keys : Value}
  {limit now : Nat}

theorem brings_own {wire : Fvapi.Wire.Request}
    (told : FvapiSpec.Wire.RequestOutcome .lookup query body (.ok wire))
    (is : wire.body = .json keys) :
    Brings hash founder query body keys limit now
      (askOf hash founder query body keys limit now) where
  spec := keys_texts told is (by simp)
  artifact := keys_texts told is (by simp)
  statement := keys_texts told is (by simp)
  limit := rfl
  record := ⟨_, Json.print_exact _, rfl, rfl⟩

theorem brings_one {ask : Fvapi.Lookup.Ask}
    (brings : Brings hash founder query body keys limit now ask) :
    ask = askOf hash founder query body keys limit now := by
  obtain ⟨spec, artifact, statement, limit_, content, text, context, sources⟩ := brings
  have same : content = Fvapi.Store.encodeRecord .requestContent (.object [
      ("caller_id", .str founder.caller), ("route", .str "lookup"), ("body_mode", .str "json"),
      ("captures", Fvapi.Store.blobValue ⟨hash noCaptures, noCaptures.size⟩),
      ("query", Fvapi.Store.blobValue ⟨hash query, query.size⟩),
      ("body", Fvapi.Store.blobValue ⟨hash body, body.size⟩)]) :=
    ByteArray.ext (Array.toList_inj.mp (text.trans (Json.print_exact _).symm))
  subst same
  obtain ⟨⟨spec', artifact', statement'⟩, limit', context', sources'⟩ := ask
  simp only at spec artifact statement limit_ context sources
  subst limit_ context sources
  rw [← text_back spec, ← text_back artifact, ← text_back statement]
  rfl

end

end FvapiProof.Serve
