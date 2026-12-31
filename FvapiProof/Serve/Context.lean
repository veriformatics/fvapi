import FvapiProof.Lookup.Record
import FvapiProof.Lookup.Sizes
import FvapiProof.Serve.Access

/-! What goes on record of a request (`FvapiSpec.Serve.Records`): who asks, when it came, what
came, as every command of the store wants it. -/
namespace FvapiProof.Serve

open Fvapi.Json Fvapi.Serve
open FvapiSpec.Serve
open FvapiSpec.Store (Denotes maxNumber)
open FvapiProof.Lookup.Forms

/-- The names of a key's file are tokens of the store. -/
theorem token_of {n : Nat} {text : String} (hex : Fvapi.Serve.Hex n text)
    (some' : 0 < n) (small : 4 * n ≤ 128) :
    FvapiSpec.Store.ScalarDenotes .token (.str text) := by
  refine ⟨⟨Nat.pos_of_ne_zero fun none => ?_, Nat.le_trans (hex_size hex) small⟩, ?_⟩
  · rw [String.utf8ByteSize_eq_zero_iff.mp none] at hex
    have := hex.1
    simp at this
    omega
  · refine List.all_eq_true.mpr fun c inside => ?_
    have own := List.all_eq_true.mp hex.2 c inside
    simp only [hexDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at own
    have wide : 'f' ≤ 'z' := by decide
    have own : ('a' ≤ c ∧ c ≤ 'z') ∨ ('0' ≤ c ∧ c ≤ '9') := by
      rcases own with own | own
      · exact .inr own
      · exact .inl ⟨own.1, Char.le_trans own.2 wide⟩
    simp only [FvapiSpec.Store.unreserved, FvapiSpec.Store.lowerDigit, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    simp [own]

/-- The name of a route or of a body's kind. -/
def Short (text : String) : Prop := printSize (.str text) ≤ 64

theorem named_lookup : Short "lookup" := by
  rw [Short, Json.Size.printSize_canonical]; decide

theorem named_json : Short "json" := by
  rw [Short, Json.Size.printSize_canonical]; decide

theorem named_check : Short "check" := by
  rw [Short, Json.Size.printSize_canonical]; decide

theorem named_bytes : Short "bytes" := by
  rw [Short, Json.Size.printSize_canonical]; decide

/-- Six bytes a character are the most (`\u00xx`). -/
theorem text_size (text : String) : printSize (.str text) ≤ 6 * text.toList.length + 2 := by
  have each (c : Char) : (FvapiSpec.Json.escapeChar c).length ≤ 6 := by
    unfold FvapiSpec.Json.escapeChar
    repeat' split
    all_goals simp
    exact Nat.le_trans (Char.utf8Size_le_four c) (by decide)
  rw [Json.Size.printSize_canonical, FvapiSpec.Json.canonical, FvapiSpec.Json.strText]
  simp only [List.length_append, List.length_cons, List.length_nil]
  suffices all : ∀ chars : List Char,
      (chars.flatMap FvapiSpec.Json.escapeChar).length ≤ 6 * chars.length by
    have := all text.toList
    omega
  intro chars
  induction chars with
  | nil => simp
  | cons c rest ih =>
    have := each c
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

section

variable {hash : Fvapi.Store.Hash} (shape : FvapiSpec.Store.Formats.HashShape hash)
include shape

theorem blob_good {bytes : ByteArray} (small : bytes.size ≤ maxNumber) :
    Denotes FvapiSpec.Store.blobSchema (blob hash bytes) :=
  Lookup.Record.blob_denotes ⟨shape bytes small, small⟩

theorem blob_fits {d : Nat} {bytes : ByteArray} (small : bytes.size ≤ maxNumber) :
    Fits (d + 1) (blob hash bytes) := by
  refine object_fits ["sha256", "bytes"] rfl (by decide) (by decide) fun given inside => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact fits_str (Nat.le_trans (Nat.le_of_eq (shape bytes small).1) (by decide))
  · exact fits_int small

private theorem blob_size {bytes : ByteArray} (small : bytes.size ≤ maxNumber) :
    printSize (blob hash bytes) ≤ 144 := by
  have whole := Lookup.Sizes.object_size
    (given := [("sha256", .str (hash bytes).hex), ("bytes", .int bytes.size)])
    ["sha256", "bytes"] rfl (by decide)
  have one := Lookup.Sizes.hex_size (shape bytes small)
  have two := Lookup.Sizes.number_size small
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at whole
  exact Nat.le_trans whole (by omega)


/-- The record of what came: its digest + its size are a reference's. -/
private theorem content_good {founder : Founder} (fine : founder.Fine) {route mode : String}
    (route_ : Short route) (mode_ : Short mode) {captures query body content : ByteArray}
    (few : captures.size ≤ maxNumber) (small : query.size ≤ maxNumber)
    (short : body.size ≤ maxNumber)
    (is : content.data.toList = FvapiSpec.Json.canonical (FvapiSpec.Store.makeEnvelope
      .requestContent (FvapiSpec.Store.jsonObject [("caller_id", .str founder.caller),
        ("route", .str route), ("body_mode", .str mode), ("captures", blob hash captures),
        ("query", blob hash query), ("body", blob hash body)]))) :
    1 ≤ content.size ∧ content.size ≤ maxNumber := by
  have caller := Lookup.Sizes.token_size (token_of fine.1 (by decide) (by decide))
  have captures_ := blob_size shape few
  have query_ := blob_size shape small
  have body_ := blob_size shape short
  have inner : printSize (FvapiSpec.Store.jsonObject _) ≤ _ :=
    Lookup.Sizes.object_size (given := [("caller_id", .str founder.caller),
      ("route", .str route), ("body_mode", .str mode), ("captures", blob hash captures),
      ("query", blob hash query), ("body", blob hash body)])
    ["caller_id", "route", "body_mode", "captures", "query", "body"] rfl (by decide)
  have format : printSize (.str "fvapi.store.v1") = 16 := by
    rw [Json.Size.printSize_canonical]; decide
  have kind : printSize (.str (FvapiSpec.Store.kindName .requestContent)) ≤ 40 := by
    rw [Json.Size.printSize_canonical]; decide
  have one : printSize (.int 1) = 1 := by rw [Json.Size.printSize_canonical]; decide
  have none_ : printSize (.arr []) = 2 := by rw [Json.Size.printSize_canonical]; decide
  have outer := Lookup.Sizes.object_size (given := [("format", .str "fvapi.store.v1"),
      ("kind", .str (FvapiSpec.Store.kindName .requestContent)), ("version", .int 1),
      ("requires", .arr []), ("payload", FvapiSpec.Store.jsonObject [
        ("caller_id", .str founder.caller), ("route", .str route), ("body_mode", .str mode),
        ("captures", blob hash captures), ("query", blob hash query),
        ("body", blob hash body)])])
    ["format", "kind", "version", "requires", "payload"] rfl (by decide)
  have same := congrArg List.length is
  rw [← FvapiProof.Bytes.size_toList, ← Json.Size.printSize_canonical] at same
  simp only [Short] at route_ mode_
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at inner outer
  have limit : maxNumber = 9007199254740991 := rfl
  constructor
  · rw [same]
    change 1 ≤ printSize (Value.object _)
    rw [Json.Size.printSize_object]
    omega
  · rw [same]
    refine Nat.le_trans outer ?_
    omega

theorem records_proper {founder : Founder} (fine : founder.Fine) {route mode : String}
    (route_ : Short route) (mode_ : Short mode) {captures query body : ByteArray}
    (few : captures.size ≤ maxNumber) (small : query.size ≤ maxNumber)
    (short : body.size ≤ maxNumber) {now : Nat} (time : now ≤ maxNumber) {context : Value}
    {sources : List Fvapi.Store.Session.Source}
    (is : Records hash founder route mode captures query body now context sources) :
    Denotes FvapiSpec.StoreServe.contextSchema context ∧ FvapiSpec.Json.Valid context := by
  obtain ⟨content, bytes, rfl, -⟩ := is
  have caller := token_of fine.1 (by decide) (by decide)
  have id := token_of fine.2.2.1 (by decide) (by decide)
  obtain ⟨some', fits_⟩ := content_good shape fine route_ mode_ few small short bytes
  have scope_ : scope.size ≤ maxNumber := by decide
  have policy_ : policy.size ≤ maxNumber := by decide
  constructor
  · let names := ["actor", "received_ms", "content"]
    let own := ["caller_id", "principal", "credential_id", "scope", "policy"]
    exact object_denotes names names rfl rfl (by decide) (by decide) <|
      with_field ((at_json _ _).trans rfl)
        (object_denotes own own rfl rfl (by decide) (by decide) <|
          with_field ((at_json _ _).trans rfl) caller <|
          with_field ((at_json _ _).trans rfl) caller <|
          with_field ((at_json _ _).trans rfl) id <|
          with_field ((at_json _ _).trans rfl) (blob_good shape scope_) <|
          with_field ((at_json _ _).trans rfl) (blob_good shape policy_) trivial) <|
      with_field ((at_json _ _).trans rfl) (Lookup.Record.number_denotes time) <|
      with_field ((at_json _ _).trans rfl)
        (Lookup.Record.ref_denotes (kind := .requestContent)
          (reference := ⟨.requestContent, ⟨(hash _).hex⟩, _⟩) rfl
          ⟨shape _ fits_, some', fits_⟩) trivial
  · refine fits_valid.mp (object_fits ["actor", "received_ms", "content"] rfl (by decide)
      (by decide) fun given inside => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · refine object_fits ["caller_id", "principal", "credential_id", "scope", "policy"] rfl
        (by decide) (by decide) fun given inside => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl | rfl | rfl
      · exact fits_str (Nat.le_trans caller.1.2 (by decide))
      · exact fits_str (Nat.le_trans caller.1.2 (by decide))
      · exact fits_str (Nat.le_trans id.1.2 (by decide))
      · exact blob_fits shape scope_
      · exact blob_fits shape policy_
    · exact fits_int time
    · exact Lookup.Record.ref_fits (reference := ⟨.requestContent, ⟨(hash _).hex⟩, _⟩)
        ⟨shape _ fits_, some', fits_⟩

end

end FvapiProof.Serve
