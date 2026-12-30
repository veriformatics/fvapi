import FvapiProof.Lookup.Command
import FvapiProof.Lookup.Record
import FvapiProof.Lookup.Sizes
import FvapiProof.Serve.Run

/-! A lookup that the service asks for is always one that the claims of domain Lookup speak of. -/
namespace FvapiProof.Serve

open Fvapi.Json Fvapi.Serve
open Fvapi.Http (Bytes Head)
open Fvapi.Wire (Route HasShape HasKnown ScalarAccepts)
open FvapiSpec.Serve
open FvapiSpec.StoreModel (toKeys)
open FvapiSpec.Store (Denotes maxNumber Between lowerHex)
open FvapiProof.Lookup.Forms

/-! ## Its keys -/

private theorem lower_hex {text : String}
    (is : ScalarAccepts .sha256 (.str text)) : FvapiSpec.Store.Hex 64 text := by
  obtain ⟨size, all⟩ : text.utf8ByteSize = 64 ∧ text.toList.all (fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')) = true := is
  refine ⟨size, ?_⟩
  have same : lowerHex = fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') := by
    funext c
    exact Bool.or_comm ..
  rw [same]
  exact all

private theorem digest_same {text : String} (is : ScalarAccepts .digest (.str text)) :
    FvapiSpec.Store.ScalarDenotes .digest (.str text) := by
  simp only [ScalarAccepts] at is
  simp only [FvapiSpec.Store.ScalarDenotes]
  split at is
  · rename_i tag hash parts
    simp only [parts]
    exact ⟨is.1, is.2.1, lower_hex is.2.2⟩
  · exact is.elim

/-- What a lookup's body says, as the route reads it. -/
theorem keys_proper {query body : ByteArray} {wire : Fvapi.Wire.Request} {keys : Value}
    (told : FvapiSpec.Wire.RequestOutcome .lookup query body (.ok wire))
    (is : wire.body = .json keys) :
    (toKeys ⟨textOf? keys "spec_id", textOf? keys "artifact_sha256",
        textOf? keys "statement_digest"⟩).Valid ∧
      (toKeys ⟨textOf? keys "spec_id", textOf? keys "artifact_sha256",
        textOf? keys "statement_digest"⟩).Nonempty := by
  cases told with
  | @ok pairs read _ body_ _ known _ shape rule =>
    cases body_ with
    | @jsonOk _ members _ =>
      obtain ⟨shape, _⟩ := shape
      have shape : HasShape wireKeys (.obj members) := (Wire.shape_denotation _ _).mpr shape
      have known : HasKnown wireKeys (.obj members) := (Wire.known_denotation _ _).mpr known
      have same : keys = Fvapi.Wire.project wireKeys (.obj members) := by
        rw [Wire.projection_denotation]
        exact (Fvapi.Wire.Body.json.inj is).symm
      subst same
      have kept {name : String}
          (inside : name ∈ ["spec_id", "artifact_sha256", "statement_digest"]) :
          textOf? (Fvapi.Wire.project wireKeys (.obj members)) name =
            textOf? (.obj members) name := by
        unfold textOf?
        rw [key_kept members inside]
      obtain ⟨one, two, three⟩ := key_text shape
      rw [kept (by simp), kept (by simp), kept (by simp)]
      refine ⟨⟨fun text is => one _ (text_there is), fun text is => lower_hex (two _
        (text_there is)), fun text is => digest_same (three _ (text_there is))⟩, fun all => ?_⟩
      have some' : members ≠ [] := by
        rintro rfl
        simp [FvapiSpec.Wire.lookupRule, Value.asObj?] at rule
      obtain ⟨⟨name, value⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil some'
      have own := known.1 (name, value) (by simp)
      have there : (Value.obj ((name, value) :: rest)).get? name = some value := by
        simp [Value.get?]
      have none_ : textOf? (.obj ((name, value) :: rest)) name = none := by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at own
        simp only [toKeys, FvapiSpec.Store.Keys.mk.injEq] at all
        rcases own with rfl | rfl | rfl
        · exact all.1
        · exact all.2.1
        · exact all.2.2
      have text : ∃ own, value = .str own := by
        simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at own
        rcases own with rfl | rfl | rfl
        · have is := one _ there
          cases value with
          | str own => exact ⟨own, rfl⟩
          | null | bool _ | int _ | arr _ | obj _ => exact is.elim
        · have is := two _ there
          cases value with
          | str own => exact ⟨own, rfl⟩
          | null | bool _ | int _ | arr _ | obj _ => exact is.elim
        · have is := three _ there
          cases value with
          | str own => exact ⟨own, rfl⟩
          | null | bool _ | int _ | arr _ | obj _ => exact is.elim
      obtain ⟨own, rfl⟩ := text
      rw [textOf?, there] at none_
      cases none_

/-! ## Who asks, when, with what -/

private theorem token_of {n : Nat} {text : String} (hex : Fvapi.Serve.Hex n text)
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

section

variable {hash : Fvapi.Store.Hash} (shape : FvapiSpec.Store.Formats.HashShape hash)
include shape

private theorem blob_good {bytes : ByteArray} (small : bytes.size ≤ maxNumber) :
    Denotes FvapiSpec.Store.blobSchema (Fvapi.Store.blobValue ⟨hash bytes, bytes.size⟩) :=
  Lookup.Record.blob_denotes (reference := ⟨⟨(hash bytes).hex⟩, bytes.size⟩)
    ⟨shape bytes small, small⟩

private theorem blob_fits {d : Nat} {bytes : ByteArray} (small : bytes.size ≤ maxNumber) :
    Fits (d + 1) (Fvapi.Store.blobValue ⟨hash bytes, bytes.size⟩) := by
  refine object_fits ["sha256", "bytes"] rfl (by decide) (by decide) fun given inside => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl
  · exact fits_str (Nat.le_trans (Nat.le_of_eq (shape bytes small).1) (by decide))
  · exact fits_int small

private theorem blob_size {bytes : ByteArray} (small : bytes.size ≤ maxNumber) :
    printSize (Fvapi.Store.blobValue ⟨hash bytes, bytes.size⟩) ≤ 144 := by
  have whole := Lookup.Sizes.object_size
    (given := [("sha256", .str (hash bytes).hex), ("bytes", .int bytes.size)])
    ["sha256", "bytes"] rfl (by decide)
  have one := Lookup.Sizes.hex_size (shape bytes small)
  have two := Lookup.Sizes.number_size small
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at whole
  exact Nat.le_trans whole (by omega)

/-- The record of what came: its digest + its size are a reference's. -/
private theorem content_good {founder : Founder} (fine : founder.Fine) {query body : ByteArray}
    (small : query.size ≤ maxNumber) (short : body.size ≤ maxNumber) :
    let blob (bytes : ByteArray) := Fvapi.Store.blobValue ⟨hash bytes, bytes.size⟩
    let content := Fvapi.Store.encodeRecord .requestContent (.object [
      ("caller_id", .str founder.caller), ("route", .str "lookup"), ("body_mode", .str "json"),
      ("captures", blob noCaptures), ("query", blob query), ("body", blob body)])
    1 ≤ content.size ∧ content.size ≤ maxNumber := by
  intro blob content
  have caller := Lookup.Sizes.token_size (token_of fine.1 (by decide) (by decide))
  have captures := blob_size shape (bytes := noCaptures) (by decide)
  have query_ := blob_size shape small
  have body_ := blob_size shape short
  have route : printSize (.str "lookup") = 8 := by rw [Json.Size.printSize_canonical]; decide
  have mode : printSize (.str "json") = 6 := by rw [Json.Size.printSize_canonical]; decide
  have inner := Lookup.Sizes.object_size (given := [
      ("caller_id", .str founder.caller), ("route", .str "lookup"), ("body_mode", .str "json"),
      ("captures", blob noCaptures), ("query", blob query), ("body", blob body)])
    ["caller_id", "route", "body_mode", "captures", "query", "body"] rfl (by decide)
  have format : printSize (.str "fvapi.store.v1") = 16 := by
    rw [Json.Size.printSize_canonical]; decide
  have kind : printSize (.str (Fvapi.Store.kindName .requestContent)) ≤ 40 := by
    rw [Json.Size.printSize_canonical]; decide
  have one : printSize (.int 1) = 1 := by rw [Json.Size.printSize_canonical]; decide
  have none_ : printSize (.arr []) = 2 := by rw [Json.Size.printSize_canonical]; decide
  have outer := Lookup.Sizes.object_size (given := [("format", .str "fvapi.store.v1"),
      ("kind", .str (Fvapi.Store.kindName .requestContent)), ("version", .int 1),
      ("requires", .arr []), ("payload", .object [
        ("caller_id", .str founder.caller), ("route", .str "lookup"),
        ("body_mode", .str "json"), ("captures", blob noCaptures), ("query", blob query),
        ("body", blob body)])])
    ["format", "kind", "version", "requires", "payload"] rfl (by decide)
  have same : content.size = printSize (Fvapi.Store.makeEnvelope .requestContent (.object [
      ("caller_id", .str founder.caller), ("route", .str "lookup"), ("body_mode", .str "json"),
      ("captures", blob noCaptures), ("query", blob query), ("body", blob body)])) :=
    (Json.Size.printSize_eq _).symm
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil] at inner outer
  have limit : maxNumber = 9007199254740991 := rfl
  constructor
  · rw [same, Fvapi.Store.makeEnvelope, Json.Size.printSize_object]
    omega
  · rw [same]
    refine Nat.le_trans outer ?_
    simp only [blob] at inner ⊢
    omega

/-- Who asks, when it came, what came: as every command of the store wants it. -/
theorem context_proper {founder : Founder} (fine : founder.Fine) {query body : ByteArray}
    (small : query.size ≤ maxNumber) (short : body.size ≤ maxNumber) {now : Nat}
    (time : now ≤ maxNumber) (keys : Value) (limit : Nat) :
    let ask := askOf hash founder query body keys limit now
    Denotes FvapiSpec.StoreServe.contextSchema ask.context ∧
      FvapiSpec.Json.Valid ask.context := by
  intro ask
  have caller := token_of fine.1 (by decide) (by decide)
  have id := token_of fine.2.2.1 (by decide) (by decide)
  obtain ⟨some', fits_⟩ := content_good shape fine small short
  have scope_ : scope.size ≤ maxNumber := by decide
  have policy_ : policy.size ≤ maxNumber := by decide
  constructor
  · let names := ["actor", "received_ms", "content"]
    let own := ["caller_id", "principal", "credential_id", "scope", "policy"]
    exact object_denotes names names rfl rfl (by decide) (by decide) <|
      with_field ((Lookup.at_name _ _).trans rfl)
        (object_denotes own own rfl rfl (by decide) (by decide) <|
          with_field ((Lookup.at_name _ _).trans rfl) caller <|
          with_field ((Lookup.at_name _ _).trans rfl) caller <|
          with_field ((Lookup.at_name _ _).trans rfl) id <|
          with_field ((Lookup.at_name _ _).trans rfl) (blob_good shape scope_) <|
          with_field ((Lookup.at_name _ _).trans rfl) (blob_good shape policy_) trivial) <|
      with_field ((Lookup.at_name _ _).trans rfl) (Lookup.Record.number_denotes time) <|
      with_field ((Lookup.at_name _ _).trans rfl)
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

/-- A lookup that is asked for a request which some judge let in, with the body that its head spoke
of. -/
theorem asks_proper {house : String × String} {script : Script} {head : Head} {length : Nat}
    {request : Admitted} {calls : List Call} {body : ByteArray} {wire : Fvapi.Wire.Request}
    {now : Nat} {ask : Fvapi.Lookup.Ask}
    (judges : Judges hash house script head length (.admitted request) calls)
    (target : head.target.length ≤ maxNumber) (size : body.size = length)
    (time : now ≤ maxNumber)
    (told : FvapiSpec.Wire.RequestOutcome request.route request.query body (.ok wire))
    (means : Means hash request body wire now (.ask (.lookup ask))) :
    FvapiSpec.Lookup.Proper ask := by
  cases judges with
  | @admitted path query founder calls route captures parts enters finds first room =>
    cases means with
    | @lookup founder' keys limit _ is own body_ limit_ low high brings =>
      rw [brings_one brings]
      subst is
      cases own
      cases enters with
      | founder _ granted =>
        have length_ : length ≤ 1048576 := by
          cases first with
          | fine _ less => exact less
        have query_ : query.toByteArray.size ≤ maxNumber := by
          rw [List.size_toByteArray]
          have whole := parts.2
          rcases whole with is | ⟨_, rfl⟩
          · rw [is] at target
            simp only [List.length_append, List.length_cons] at target
            omega
          · exact Nat.zero_le _
        obtain ⟨valid, some'⟩ := keys_proper told body_
        exact ⟨valid, some', ⟨low, high⟩, context_proper shape granted.fine query_
          (by rw [size]; exact Nat.le_trans length_ (by decide)) time keys limit⟩

end

end FvapiProof.Serve
