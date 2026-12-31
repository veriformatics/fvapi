import FvapiProof.Check.Submits
import FvapiProof.Serve.Reply
import FvapiSelf.Check

/-! A check's reply is one that a client of the page reads (contract `docs/contracts/U10-check.md`
E4; claim `Fits`). -/
open private Fvapi.Wire.items Fvapi.Wire.text from Fvapi.Wire.Model

namespace FvapiProof.Check

open Fvapi.Check
open Fvapi.Json (Value)
open Fvapi.Store (SealedRoot)
open Fvapi.Wire (Field FieldsHasRefinements FieldsHasShape HasRefinements HasShape Schema)
open FvapiSpec.Check
open FvapiSpec.Store hiding Event Field Schema
open FvapiSpec.StoreModel (toEntry toState)
open FvapiSpec.StoreReads (Ground Shown)
open FvapiProof.Lookup.Forms

/-! ## Member by member -/

theorem with_shape {name : String} {required : Bool} {schema : Schema} {rest : List Field}
    {value child : Value} (there : value.get? name = some child) (fits : HasShape schema child)
    (after : FieldsHasShape rest value) :
    FieldsHasShape ((name, required, schema) :: rest) value := by
  simp only [FieldsHasShape]
  rw [there]
  exact ⟨fits, after⟩

theorem without_shape {name : String} {schema : Schema} {rest : List Field} {value : Value}
    (there : value.get? name = none) (after : FieldsHasShape rest value) :
    FieldsHasShape ((name, false, schema) :: rest) value := by
  simp only [FieldsHasShape]
  rw [there]
  exact ⟨trivial, after⟩

theorem with_refined {name : String} {required : Bool} {schema : Schema} {rest : List Field}
    {value child : Value} (there : value.get? name = some child)
    (fits : HasRefinements schema child) (after : FieldsHasRefinements rest value) :
    FieldsHasRefinements ((name, required, schema) :: rest) value := by
  simp only [FieldsHasRefinements]
  rw [there]
  exact ⟨fun _ is => by cases is; exact fits, after⟩

theorem without_refined {name : String} {required : Bool} {schema : Schema} {rest : List Field}
    {value : Value} (there : value.get? name = none) (after : FieldsHasRefinements rest value) :
    FieldsHasRefinements ((name, required, schema) :: rest) value := by
  simp only [FieldsHasRefinements]
  rw [there]
  exact ⟨nofun, after⟩

/-- A record put together by name. -/
theorem object_shape {fields : List Field} {rules : List Fvapi.Wire.Rule}
    {given : List (String × Value)} (all : FieldsHasShape fields (Value.object given)) :
    HasShape (.record fields rules) (Value.object given) := by
  obtain ⟨sorted, is, -⟩ := FvapiProof.Json.object_law given
  rw [is] at all ⊢
  simpa only [HasShape] using all

theorem at_ (given : List (String × Value)) (name : String) :
    (Value.object given).get? name = (given.find? (·.1 == name)).map (·.2) :=
  FvapiProof.Bundle.get_object given name

/-! ## What an answer says -/

/-- The path that a name of bytes has. -/
theorem path_short {name : String} (hex : Hex 64 name) :
    Fvapi.Wire.ScalarAccepts (.text 1 128) (.str ("/v1/bundles/" ++ name)) := by
  have size : ("/v1/bundles/" ++ name).utf8ByteSize = 76 := by
    rw [String.utf8ByteSize_append, hex.1]
    decide
  exact ⟨by rw [size]; decide, by rw [size]; decide⟩

theorem text_there {value : Value} {name word : String}
    (there : value.get? name = some (.str word)) : Fvapi.Wire.text value name = word := by
  simp only [Fvapi.Wire.text, there]
  rfl

theorem tagged_fits {tag word : String} {branches : List (String × Schema)} {value : Value}
    (there : value.get? tag = some (.str word))
    (fits : Fvapi.Wire.BranchHasShape word branches value ∧
      Fvapi.Wire.BranchHasRefinements word branches value) :
    HasShape (.tagged tag branches) value ∧ HasRefinements (.tagged tag branches) value := by
  simp only [HasShape, HasRefinements, text_there there]
  exact fits

theorem label_fits {known : Known} (name : ∀ sha256, known = .certificate sha256 → Hex 64 sha256) :
    HasShape Fvapi.Wire.verification (label known) ∧
      HasRefinements Fvapi.Wire.verification (label known) := by
  cases known with
  | certificate sha256 =>
    have hex := name sha256 rfl
    refine tagged_fits (word := "kernel_certificate") ((at_ _ _).trans rfl) ?_
    simp only [Fvapi.Wire.BranchHasShape, Fvapi.Wire.BranchHasRefinements, ↓reduceIte]
    constructor
    · exact object_shape <|
        with_shape ((at_ _ _).trans rfl) (List.mem_singleton.mpr rfl) <|
        with_shape ((at_ _ _).trans rfl) (List.mem_singleton.mpr rfl) <|
        with_shape ((at_ _ _).trans rfl) (object_shape <|
          with_shape ((at_ _ _).trans rfl) (hex_iff.mpr hex) <|
          with_shape ((at_ _ _).trans rfl) (path_short hex) trivial) trivial
    · refine ⟨nofun, with_refined ((at_ _ _).trans rfl) trivial <|
        with_refined ((at_ _ _).trans rfl) trivial <|
        with_refined ((at_ _ _).trans rfl) ⟨fun rule inside => ?_,
          with_refined ((at_ _ _).trans rfl) trivial <|
          with_refined ((at_ _ _).trans rfl) trivial trivial⟩ trivial⟩
      cases List.mem_singleton.mp inside
      simp only [Fvapi.Wire.RuleAccepts]
      change Fvapi.Wire.text (Value.object _) "path" =
        "/v1/bundles/" ++ Fvapi.Wire.text (Value.object _) "export_sha256"
      rw [text_there (name := "path") (word := "/v1/bundles/" ++ sha256) ((at_ _ _).trans rfl),
        text_there (name := "export_sha256") (word := sha256) ((at_ _ _).trans rfl)]
  | compiled =>
    refine tagged_fits (word := "compiled_evaluation") ((at_ _ _).trans rfl) ?_
    simp only [Fvapi.Wire.BranchHasShape, Fvapi.Wire.BranchHasRefinements, String.reduceEq,
      ↓reduceIte]
    exact ⟨object_shape <|
      with_shape ((at_ _ _).trans rfl) (List.mem_singleton.mpr rfl) <|
      with_shape ((at_ _ _).trans rfl) (List.mem_singleton.mpr rfl) trivial, nofun,
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial trivial⟩
  | failed =>
    refine tagged_fits (word := "failed") ((at_ _ _).trans rfl) ?_
    simp only [Fvapi.Wire.BranchHasShape, Fvapi.Wire.BranchHasRefinements, String.reduceEq,
      ↓reduceIte]
    exact ⟨object_shape <|
      with_shape ((at_ _ _).trans rfl) (List.mem_singleton.mpr rfl) <|
      with_shape ((at_ _ _).trans rfl) (List.mem_singleton.mpr rfl) trivial, nofun,
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial trivial⟩

/-- In the profile of the page's JSON. -/
theorem label_valid {known : Known} (name : ∀ sha256, known = .certificate sha256 → Hex 64 sha256) :
    Fits 31 (label known) := by
  cases known with
  | certificate sha256 =>
    have hex := name sha256 rfl
    refine object_fits ["status", "label", "certificate"] rfl (by decide) (by decide)
      fun given inside => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact fits_str (by decide)
    · exact fits_str (by decide)
    · refine object_fits ["export_sha256", "path"] rfl (by decide) (by decide)
        fun given inside => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact fits_str (by rw [hex.1]; decide)
      · exact fits_str (Nat.le_trans (path_short hex).2 (by decide))
  | compiled | failed =>
    refine object_fits ["status", "label"] rfl (by decide) (by decide) fun given inside => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl <;> exact fits_str (by decide)

/-- Where the entry's finished proof is. -/
theorem bundle_fits {payload : Value} (held : PayloadAdmissible .entryRevision payload)
    (some_ : field (field payload "archive") "bytes" ≠ .int 0) :
    HasShape Fvapi.Wire.bundleRef (FvapiSpec.Lookup.bundleText payload) ∧
      HasRefinements Fvapi.Wire.bundleRef (FvapiSpec.Lookup.bundleText payload) ∧
      Fits 31 (FvapiSpec.Lookup.bundleText payload) := by
  have archive := (Lookup.Record.has held.1 (List.mem_of_getElem? (i := 12) rfl)).2
  obtain ⟨name, isName, hex⟩ := Lookup.Record.hash_text
    (Lookup.Record.has archive (List.mem_of_getElem? (i := 0) rfl)).2
  obtain ⟨size, isSize, small⟩ := Lookup.Record.number_value
    (Lookup.Record.has archive (List.mem_of_getElem? (i := 1) rfl)).2
  obtain ⟨whole, isWhole, more, less⟩ := Lookup.Record.positive_value
    (Lookup.Record.has held.1 (List.mem_of_getElem? (i := 13) rfl)).2
  have most : maxNumber = 9007199254740991 := rfl
  have one : 1 ≤ size := by
    refine Nat.pos_of_ne_zero fun none_ => some_ ?_
    rw [isSize, none_]
    rfl
  have is : FvapiSpec.Lookup.bundleText payload = .object [("sha256", .str name),
      ("path", .str ("/v1/bundles/" ++ name)), ("packed_bytes", .int size),
      ("unpacked_bytes", .int whole)] := by
    unfold FvapiSpec.Lookup.bundleText
    dsimp only
    rw [Lookup.Record.text_back isName, isName, isSize, isWhole]
    rfl
  rw [is]
  refine ⟨object_shape <|
      with_shape ((at_ _ _).trans rfl) (hex_iff.mpr hex) <|
      with_shape ((at_ _ _).trans rfl) (path_short hex) <|
      with_shape ((at_ _ _).trans rfl) (show 1 ≤ (size : Int) ∧ (size : Int) ≤ 9007199254740991
        by omega) <|
      with_shape ((at_ _ _).trans rfl) (show 1 ≤ (whole : Int) ∧ (whole : Int) ≤ 9007199254740991
        by omega) trivial, ⟨fun rule inside => ?_,
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial trivial⟩, ?_⟩
  · cases List.mem_singleton.mp inside
    simp only [Fvapi.Wire.RuleAccepts]
    rw [text_there (name := "path") (word := "/v1/bundles/" ++ name) ((at_ _ _).trans rfl),
      text_there (name := "sha256") (word := name) ((at_ _ _).trans rfl)]
  · refine object_fits ["sha256", "path", "packed_bytes", "unpacked_bytes"] rfl (by decide)
      (by decide) fun given inside => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · exact fits_str (by rw [hex.1]; decide)
    · exact fits_str (Nat.le_trans (path_short hex).2 (by decide))
    · exact fits_int small
    · exact fits_int less

section

variable {hash : Fvapi.Store.Hash} {ask : Ask}

theorem conforms_object {given : List (String × Value)} {schema : Schema}
    (table : Fvapi.Wire.responseTable .check 200 = some { status := 200, schema })
    (ok : Fvapi.Json.valid (Value.object given) = true)
    (features : (Value.object given).get? "required_features" = none)
    (shape : HasShape schema (Value.object given))
    (refined : HasRefinements schema (Value.object given)) :
    Fvapi.Serve.conforms .check 200 (Value.object given) = true := by
  obtain ⟨sorted, is, -⟩ := FvapiProof.Json.object_law given
  rw [is] at ok features shape refined ⊢
  simp only [Fvapi.Serve.conforms, table]
  exact decide_eq_true ⟨by simp, ok, by simp only [Fvapi.Wire.featureNames?, features], shape,
    refined⟩

theorem reply_reads (shape : Formats.HashShape hash) (proper : Proper hash ask) {entry : Entry}
    (id : entryIdValid entry.identity) (held : PayloadAdmissible .entryRevision entry.payload)
    (there : (member entry.payload "checker").isSome)
    (some_ : field (field entry.payload "archive") "bytes" ≠ .int 0) {made : Made}
    {line : ByteArray} (says : Line made.verdict made.output line)
    (name : ∀ sha256, made.known = .certificate sha256 → Hex 64 sha256) :
    FvapiSpec.Serve.Reads .check 200 (FvapiSpec.Check.reply hash ask entry made) := by
  obtain ⟨labelled, refined⟩ := label_fits name
  obtain ⟨bundled, bundled', bundled_⟩ := bundle_fits held some_
  have output : Fits 31 made.output := by
    have whole := fits_valid.mpr says.1
    cases is : made.verdict <;> rw [is] at whole <;>
      exact member_fits (name := "output") whole rfl
  have coverage : ∃ text, field (checker entry) "coverage" = .str text ∧
      text ∈ ["full", "partial"] := by
    have good := covers held there
    cases is : field (checker entry) "coverage" with
    | str text =>
      rw [is] at good
      rcases good with same | same | none_
      · exact ⟨text, rfl, by rw [← show "full" = text from same]; decide⟩
      · exact ⟨text, rfl, by rw [← show "partial" = text from same]; decide⟩
      · exact none_.elim
    | null | bool _ | int _ | arr _ | obj _ =>
      rw [is] at good
      rcases good with same | same | none_
      · cases same
      · cases same
      · exact none_.elim
  obtain ⟨covered, isCovered, covered_⟩ := coverage
  have input := shape ask.input (Nat.le_trans proper.input (by decide))
  have verdict : FvapiSpec.Client.word made.verdict ∈ ["accept", "reject"] := by
    cases made.verdict <;> decide
  have is : FvapiSpec.Check.reply hash ask entry made = .object [
      ("verdict", .str (FvapiSpec.Client.word made.verdict)), ("output", made.output),
      ("input_sha256", .str (hash ask.input).hex), ("verification", label made.known),
      ("coverage", .str covered), ("entry", .str entry.identity.id),
      ("revision", .int entry.identity.revision),
      ("bundle", FvapiSpec.Lookup.bundleText entry.payload)] := by
    unfold FvapiSpec.Check.reply
    rw [isCovered]
    rfl
  rw [is]
  refine (FvapiProof.Serve.conforms_iff ..).mp ?_
  have valid : Fvapi.Json.valid (.object [
      ("verdict", .str (FvapiSpec.Client.word made.verdict)), ("output", made.output),
      ("input_sha256", .str (hash ask.input).hex), ("verification", label made.known),
      ("coverage", .str covered), ("entry", .str entry.identity.id),
      ("revision", .int entry.identity.revision),
      ("bundle", FvapiSpec.Lookup.bundleText entry.payload)]) = true := by
    refine Json.valid_iff.mpr (fits_valid.mp (object_fits ["verdict", "output", "input_sha256",
      "verification", "coverage", "entry", "revision", "bundle"] rfl (by decide) (by decide)
      fun given inside => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fits_str (by cases made.verdict <;> decide)
    · exact output
    · exact fits_str (by rw [input.1]; decide)
    · exact label_valid name
    · refine fits_str ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at covered_
      rcases covered_ with rfl | rfl <;> decide
    · exact fits_str (Nat.le_trans id.1.1.2 (by decide))
    · exact fits_int id.2.2
    · exact bundled_
  have most : maxNumber = 9007199254740991 := rfl
  have number := id.2
  refine conforms_object rfl valid ((at_ _ _).trans rfl) (object_shape ?_) ⟨fun rule inside => ?_,
    ?_⟩
  · exact with_shape ((at_ _ _).trans rfl) verdict <|
      with_shape ((at_ _ _).trans rfl) trivial <|
      with_shape ((at_ _ _).trans rfl) (hex_iff.mpr input) <|
      with_shape ((at_ _ _).trans rfl) labelled <|
      with_shape ((at_ _ _).trans rfl) covered_ <|
      with_shape ((at_ _ _).trans rfl) id.1 <|
      with_shape ((at_ _ _).trans rfl) (show 1 ≤ (entry.identity.revision : Int) ∧
        (entry.identity.revision : Int) ≤ 9007199254740991 by omega) <|
      with_shape ((at_ _ _).trans rfl) bundled <|
      without_shape ((at_ _ _).trans rfl) trivial
  · cases List.mem_singleton.mp inside
    simp only [Fvapi.Wire.RuleAccepts, Fvapi.Wire.items]
    rw [at_]
    exact List.nodup_nil
  · exact with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) refined <|
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) trivial <|
      with_refined ((at_ _ _).trans rfl) bundled' <|
      without_refined ((at_ _ _).trans rfl) trivial

end

theorem fits : FvapiSelf.Check.Fits := by
  intro hash dir limits engine budget ask before root sources command status value ground shown
    proper submits
  have rep := FvapiProof.Store.ReadRoot.represented (FvapiProof.Store.ReadRoot.stood ground shown)
    ground.limits
  cases submits with
  | @refusal why _ detail meets short stands =>
    have own := FvapiProof.Serve.refusal_reads .check why detail short
    rcases meets_lacks meets with rfl | rfl | rfl <;> exact own (by decide) (by decide)
  | answer meets brought looked offers stands =>
    cases meets with
    | found inside _ _ there _ =>
      obtain ⟨_, _, _, -, -, says, -, known⟩ := brought
      obtain ⟨id, held, -⟩ := FvapiProof.Lookup.Record.entry_kept rep inside
      have some' : field (FvapiSpec.Lookup.archived _) "bytes" ≠ .int 0 := fun none_ =>
        absurd (FvapiProof.Lookup.Record.number_back none_) (Nat.ne_of_gt held.2.2.1)
      exact reply_reads ground.digest proper id held there some' says (known_hex known)

end FvapiProof.Check
