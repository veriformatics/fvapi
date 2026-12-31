import FvapiProof.Serve.Context
import FvapiProof.Serve.Run
import FvapiSpec.Check.Answer

/-! A lookup that the service asks for is always one that the claims of domain Lookup speak of, a
check one that those of domain Check do. -/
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

/-! ## What is asked for -/

theorem parts_short {target path query : Bytes} (parts : Splits target path query) :
    path.length ≤ target.length ∧ query.toByteArray.size ≤ target.length := by
  rw [List.size_toByteArray]
  rcases parts.2 with is | ⟨is, rfl⟩
  · rw [is]
    simp only [List.length_append, List.length_cons]
    omega
  · rw [is]
    exact ⟨Nat.le_refl _, Nat.zero_le _⟩

theorem among_short {segment : Bytes} : ∀ {segments : List Bytes}, segment ∈ segments →
    segment.length ≤ (segments.flatMap (47 :: ·)).length
  | first :: rest, inside => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rcases List.mem_cons.mp inside with rfl | inside
    · omega
    · have := among_short inside
      omega

theorem finds_short {head : Head} {path : Bytes} {route : Route} {captures : List Bytes}
    (finds : Finds head path (some (route, captures))) :
    ∀ segment ∈ captures, segment.length ≤ path.length := by
  have among {pattern : List (Option String)} {segments captures : List Bytes}
      (fits : FvapiSpec.Serve.Fits pattern segments captures) :
      ∀ segment ∈ captures, segment ∈ segments := by
    induction fits with
    | done => exact fun _ inside => inside
    | word _ ih => exact fun segment inside => List.mem_cons_of_mem _ (ih segment inside)
    | capture _ _ ih =>
      intro segment inside
      rcases List.mem_cons.mp inside with rfl | inside
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih segment inside)
  cases finds with
  | found _ fits _ =>
    obtain ⟨-, segments, fits, -, rfl⟩ := fits
    exact fun segment inside => among_short (among fits segment inside)

section

variable {hash : Fvapi.Store.Hash} (shape : FvapiSpec.Store.Formats.HashShape hash)
include shape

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
      have record := brings.record
      rw [brings_one brings] at record ⊢
      subst is
      cases own
      cases enters with
      | founder _ granted =>
        have length_ : length ≤ 1048576 := by
          cases first with
          | fine _ less => exact less
        obtain ⟨valid, some'⟩ := keys_proper told body_
        exact ⟨valid, some', ⟨low, high⟩, records_proper shape granted.fine named_lookup named_json
          (by decide) (Nat.le_trans (parts_short parts).2 target)
          (by rw [size]; exact Nat.le_trans length_ (by decide)) time record⟩

omit shape in
/-- So with a check. -/
theorem checks_proper {house : String × String} {script : Script} {head : Head} {length : Nat}
    {request : Admitted} {calls : List Call} {body : ByteArray} {wire : Fvapi.Wire.Request}
    {now : Nat} {ask : Fvapi.Check.Ask}
    (judges : Judges hash house script head length (.admitted request) calls)
    (target : head.target.length ≤ Fvapi.Http.headLimit) (size : body.size = length)
    (time : now ≤ maxNumber)
    (told : FvapiSpec.Wire.RequestOutcome request.route request.query body (.ok wire))
    (means : Means hash request body wire now (.ask (.check ask))) :
    FvapiSpec.Check.Proper hash ask := by
  cases judges with
  | @admitted path query founder calls route captures parts enters finds first room =>
    cases means with
    | @check founder' segment _ is own captured checks =>
      cases is
      cases own
      cases captured
      cases enters with
      | founder _ granted =>
        have short : body.size ≤ 65536 := by
          cases first with
          | fine _ less => exact size ▸ less
        obtain ⟨path_, query_⟩ := parts_short parts
        have segment_ := finds_short finds segment (List.mem_singleton_self _)
        obtain ⟨⟨spec, spec_, ident⟩, revision, revision_, low, high⟩ := check_query told
        obtain ⟨id, own, number, input, name, captures, letters, text, record⟩ := checks
        cases spec_.symm.trans own
        cases revision_.symm.trans number
        cases input
        have few : captures.size ≤ maxNumber := by
          have whole := congrArg List.length text
          rw [← FvapiProof.Bytes.size_toList, ← Json.Size.printSize_canonical] at whole
          have most : printSize (FvapiSpec.Store.jsonObject _) ≤ _ :=
            Lookup.Sizes.object_size (given := [("format", .str "fvapi.captures.v1"),
              ("id", .str name)]) ["format", "id"] rfl (by decide)
          have format : printSize (.str "fvapi.captures.v1") = 19 := by
            rw [Json.Size.printSize_canonical]; decide
          have name_ := text_size name
          have letters := congrArg List.length letters
          rw [List.length_map, List.length_map] at letters
          simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil] at most
          have limit : maxNumber = 9007199254740991 := rfl
          have head_ : Fvapi.Http.headLimit = 16384 := rfl
          omega
        exact ⟨fun one inside => ((id one).mp inside).2, ident, ⟨low, high⟩, short, _,
          captures, _, now, granted.fine, time, few,
          Nat.le_trans query_ (Nat.le_trans target (by decide)), record⟩

end

end FvapiProof.Serve
