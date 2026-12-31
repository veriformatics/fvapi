import FvapiProof.Json.Access
import FvapiProof.Serve.Access
import FvapiProof.Serve.Brought

/-! What a request comes to is what the reviewed text says that it means. -/
namespace FvapiProof.Serve

open Fvapi.Http Fvapi.Json Fvapi.Serve
open Fvapi.Wire hiding Bytes
open FvapiSpec.Serve

/-! ## What a query that was read holds -/

/-- Of a query that has its shape: each field is there as its kind, or it may be missing. -/
theorem field_holds {fields : List QueryField} {query : Value}
    (shape : HasShape (querySchema fields) query) {field : QueryField} (inside : field ∈ fields) :
    match query.get? field.name with
    | none => field.required = false
    | some child => ScalarAccepts field.kind child := by
  cases query with
  | obj members =>
    simp only [querySchema, HasShape] at shape
    induction fields with
    | nil => cases inside
    | cons first rest ih =>
      simp only [List.map_cons, FieldsHasShape] at shape
      rcases List.mem_cons.mp inside with rfl | later
      · have own := shape.1
        split at own <;> rename_i found
        · simp only [found]
          exact own
        · simp only [found]
          simpa only [HasShape] using own
      · exact ih later shape.2
  | null | bool _ | int _ | str _ | arr _ => simp only [querySchema, HasShape] at shape

/-- A field with a default is there in every query that was read. -/
theorem default_there {fields : List QueryField} {pairs : List (String × String)}
    {field : QueryField} (inside : field ∈ fields) (has : field.default?.isSome = true) :
    ∃ value, (normalizedQuery fields pairs).get? field.name = some value := by
  cases found : (normalizedQuery fields pairs).get? field.name with
  | some value => exact ⟨value, rfl⟩
  | none =>
    exfalso
    simp only [normalizedQuery] at found
    obtain ⟨sorted, equal, perm, _, _⟩ := Json.object_law _
    rw [equal] at found
    have absent := (Json.get_law.2.1 _ _).mp found
    by_cases supplied : pairs.any (·.1 == field.name) = true
    · obtain ⟨pair, there, same⟩ := List.any_eq_true.mp supplied
      refine absent (pair.1, _) (perm.mem_iff.mpr (List.mem_append_left _
        (List.mem_map.mpr ⟨pair, there, rfl⟩))) (eq_of_beq same)
    · obtain ⟨text, is⟩ := Option.isSome_iff_exists.mp has
      refine absent (field.name, queryScalar field.kind text) (perm.mem_iff.mpr
        (List.mem_append_right _ (List.mem_filterMap.mpr ⟨field, inside, ?_⟩))) rfl
      simp only [supplied, is, Option.map_some, Bool.false_eq_true, ite_false]

section

variable {route : Route} {raw body : ByteArray} {wire : Fvapi.Wire.Request}

theorem query_read (told : FvapiSpec.Wire.RequestOutcome route raw body (.ok wire)) :
    HasShape (querySchema (FvapiSpec.Wire.reviewedTable route).query) wire.query ∧
      ∃ pairs, wire.query = normalizedQuery (FvapiSpec.Wire.reviewedTable route).query pairs := by
  cases told with
  | @ok pairs _ _ _ _ _ shape _ _ =>
    exact ⟨(Wire.shape_denotation _ _).mpr shape, pairs, rfl⟩

private def limitField : QueryField := ⟨"limit", .boundedNat 1 1000, false, some "100"⟩

theorem limit_there (told : FvapiSpec.Wire.RequestOutcome route raw body (.ok wire))
    (inside : limitField ∈ (FvapiSpec.Wire.reviewedTable route).query) :
    ∃ limit : Nat, wire.query.get? "limit" = some (.int limit) ∧ 1 ≤ limit ∧ limit ≤ 1000 := by
  obtain ⟨shape, pairs, read⟩ := query_read told
  obtain ⟨value, there⟩ := default_there (pairs := pairs) inside rfl
  rw [← read] at there
  have own := field_holds shape inside
  change wire.query.get? "limit" = some value at there
  change (match wire.query.get? "limit" with
    | none => false = false
    | some child => ScalarAccepts (.boundedNat 1 1000) child) at own
  rw [there] at own
  cases value with
  | int number =>
    obtain ⟨low, high⟩ : (1 : Int) ≤ number ∧ number ≤ 1000 := own
    refine ⟨number.toNat, ?_, by omega, by omega⟩
    rw [there, Int.toNat_of_nonneg (by omega)]
  | null | bool _ | str _ | arr _ | obj _ => exact own.elim

theorem cursor_text (told : FvapiSpec.Wire.RequestOutcome route raw body (.ok wire))
    {required : Bool}
    (inside : ⟨"cursor", .cursor, required, none⟩ ∈ (FvapiSpec.Wire.reviewedTable route).query) :
    ∃ cursor : Option String, wire.query.get? "cursor" = cursor.map Value.str ∧
      (required = true → cursor.isSome = true) := by
  have own := field_holds (query_read told).1 inside
  change (match wire.query.get? "cursor" with
    | none => required = false
    | some child => ScalarAccepts .cursor child) at own
  cases there : wire.query.get? "cursor" with
  | none =>
    rw [there] at own
    exact ⟨none, rfl, fun wants => by simp [own] at wants⟩
  | some value =>
    rw [there] at own
    cases value with
    | str text => exact ⟨some text, rfl, fun _ => rfl⟩
    | null | bool _ | int _ | arr _ | obj _ => exact own.elim

theorem revision_number (told : FvapiSpec.Wire.RequestOutcome route raw body (.ok wire))
    (inside : ⟨"revision", .pos, false, none⟩ ∈ (FvapiSpec.Wire.reviewedTable route).query) :
    ∃ revision : Option Nat, wire.query.get? "revision" =
      revision.map fun number => .int number := by
  have own := field_holds (query_read told).1 inside
  change (match wire.query.get? "revision" with
    | none => false = false
    | some child => ScalarAccepts .pos child) at own
  cases there : wire.query.get? "revision" with
  | none => exact ⟨none, rfl⟩
  | some value =>
    rw [there] at own
    cases value with
    | int number =>
      obtain ⟨low, _⟩ : 1 ≤ number ∧ number ≤ 9007199254740991 := own
      refine ⟨some number.toNat, ?_⟩
      rw [Option.map_some, Int.toNat_of_nonneg (by omega)]
    | null | bool _ | str _ | arr _ | obj _ => exact own.elim

end

/-! ## What it comes to -/

theorem read_iff {segment : Bytes} {text : String} :
    String.fromUTF8? segment.toByteArray = some text ↔ text.toUTF8.data.toList = segment := by
  constructor
  · intro found
    simp only [String.fromUTF8?] at found
    split at found
    · cases found
      exact List.toList_data_toByteArray
    · cases found
  · rintro rfl
    have same : text.toUTF8.data.toList.toByteArray = text.toUTF8 :=
      ByteArray.ext (Array.ext' List.toList_data_toByteArray)
    rw [same]
    simp [String.fromUTF8?, String.fromUTF8, text.isValidUTF8]

theorem named_iff {segment : Bytes} {id : String} : named? [segment] = some id ↔
    id.toUTF8.data.toList = segment ∧ ScalarAccepts .ident (.str id) := by
  simp only [named?, bind, Option.bind]
  constructor
  · intro found
    split at found
    · cases found
    · rename_i read
      dsimp only at found
      split at found
      · cases found
        exact ⟨read_iff.mp read, ‹_›⟩
      · cases found
  · rintro ⟨is, fits⟩
    rw [read_iff.mpr is]
    exact ite_eq_left fits

theorem digest_iff {segment : Bytes} {name : String} : digest? segment = some name ↔
    ascii name = segment ∧ Hex 64 name := by
  simp only [digest?, bind, Option.bind]
  constructor
  · intro found
    split at found
    · cases found
    · rename_i read
      dsimp only at found
      split at found
      · rename_i hex
        cases found
        exact ⟨(hex_utf8 hex).symm.trans (read_iff.mp read), hex⟩
      · cases found
  · rintro ⟨is, hex⟩
    rw [read_iff.mpr ((hex_utf8 hex).trans is)]
    exact ite_eq_left hex

theorem digest_none {segment : Bytes} (never : ∀ name, Hex 64 name → ascii name ≠ segment) :
    digest? segment = none := by
  cases found : digest? segment with
  | none => rfl
  | some name => exact (never name (digest_iff.mp found).2 (digest_iff.mp found).1).elim

/-! ### A check -/

section

variable {hash : Fvapi.Store.Hash} {founder : Founder} {segment : Bytes} {query body : ByteArray}
  {now : Nat}

private theorem byte_char : ∀ value : Fin 256, (Char.ofNat value.val).toNat = value.val := by
  decide +kernel

theorem chars_segment (segment : Bytes) :
    (charsOf segment).map Char.toNat = segment.map UInt8.toNat := by
  rw [charsOf, List.map_map]
  exact List.map_congr_left fun b _ => byte_char ⟨b.toNat, b.toNat_lt⟩

/-- What its query says. -/
theorem check_query {wire : Fvapi.Wire.Request}
    (told : FvapiSpec.Wire.RequestOutcome .check query body (.ok wire)) :
    (∃ spec, wire.query.get? "spec" = some (.str spec) ∧ ScalarAccepts .ident (.str spec)) ∧
      ∃ revision : Nat, wire.query.get? "revision" = some (.int revision) ∧ 1 ≤ revision ∧
        revision ≤ 9007199254740991 := by
  constructor
  · have own := field_holds (query_read told).1 (field := ⟨"spec", .ident, true, none⟩) (.head _)
    change (match wire.query.get? "spec" with
      | none => true = false
      | some child => ScalarAccepts .ident child) at own
    cases there : wire.query.get? "spec" with
    | none =>
      rw [there] at own
      cases own
    | some value =>
      rw [there] at own
      cases value with
      | str text => exact ⟨text, rfl, own⟩
      | null | bool _ | int _ | arr _ | obj _ => exact own.elim
  · have own := field_holds (query_read told).1 (field := ⟨"revision", .pos, true, none⟩)
      (.tail _ (.head _))
    change (match wire.query.get? "revision" with
      | none => true = false
      | some child => ScalarAccepts .pos child) at own
    cases there : wire.query.get? "revision" with
    | none =>
      rw [there] at own
      cases own
    | some value =>
      rw [there] at own
      cases value with
      | int number =>
        obtain ⟨low, high⟩ : 1 ≤ number ∧ number ≤ 9007199254740991 := own
        exact ⟨number.toNat, by rw [Int.toNat_of_nonneg (by omega)], by omega, by omega⟩
      | null | bool _ | str _ | arr _ | obj _ => exact own.elim

theorem checks_own {wire : Fvapi.Wire.Request}
    (told : FvapiSpec.Wire.RequestOutcome .check query body (.ok wire)) :
    Checks hash founder segment query body wire.query now
      (checkOf hash founder (String.ofList (charsOf segment)) (named? [segment]) query body
        wire.query now) := by
  obtain ⟨⟨spec, spec_, -⟩, revision, revision_, -⟩ := check_query told
  exact {
    id := fun id => named_iff
    spec := by simp [checkOf, textOf?, spec_, Value.asStr?]
    revision := by simp [checkOf, revision_, Value.asInt?]
    input := rfl
    record := ⟨String.ofList (charsOf segment), _, by
      rw [String.toList_ofList, chars_segment], Json.print_exact _, _, Json.print_exact _, rfl,
        rfl⟩ }

theorem checks_one {named : Value} {ask : Fvapi.Check.Ask}
    (checks : Checks hash founder segment query body named now ask) :
    ask = checkOf hash founder (String.ofList (charsOf segment)) (named? [segment]) query body named
      now := by
  obtain ⟨id, spec, revision, input, name, captures, letters, text, content, text_, context,
    sources⟩ := checks
  have same : name = String.ofList (charsOf segment) := by
    refine String.toList_inj.mp ?_
    rw [String.toList_ofList]
    exact (List.map_inj_right fun _ _ => Char.toNat_inj.mp).mp
      (letters.trans (chars_segment segment).symm)
  subst same
  have same : captures = capturesOf (String.ofList (charsOf segment)) :=
    ByteArray.ext (Array.toList_inj.mp (text.trans (Json.print_exact _).symm))
  subst same
  have same : content = Fvapi.Store.encodeRecord .requestContent (.object [
      ("caller_id", .str founder.caller), ("route", .str "check"), ("body_mode", .str "bytes"),
      ("captures", Fvapi.Store.blobValue ⟨hash (capturesOf (String.ofList (charsOf segment))),
        (capturesOf (String.ofList (charsOf segment))).size⟩),
      ("query", Fvapi.Store.blobValue ⟨hash query, query.size⟩),
      ("body", Fvapi.Store.blobValue ⟨hash body, body.size⟩)]) :=
    ByteArray.ext (Array.toList_inj.mp (text_.trans (Json.print_exact _).symm))
  subst same
  have id : ask.id = named? [segment] := Option.ext fun one => (id one).trans named_iff.symm
  obtain ⟨id', spec', revision', input', context', sources'⟩ := ask
  simp only at id spec revision input context sources
  subst id input context sources
  simp [checkOf, recordOf, textOf?, spec, revision, Value.asStr?, Value.asInt?]
  rfl

end

/-- What a judge makes sure of in what it lets in. -/
structure Fine (request : Admitted) : Prop where
  route : request.route ∈ [.health, .me, .catalog, .entry, .lookup, .matches, .bundle, .check]
  founder : request.route ≠ .health → ∃ founder, request.founder = some founder
  capture : request.route = .entry ∨ request.route = .check →
    ∃ segment, request.captures = [segment]
  names : request.route = .bundle → (∃ archive, request.captures = [archive]) ∨
    ∃ archive piece, request.captures = [archive, piece]

theorem means_step (hash : Fvapi.Store.Hash) {request : Admitted} {body : ByteArray}
    {wire : Fvapi.Wire.Request} {now : Nat} {step : Step} (fine : Fine request)
    (means : Means hash request body wire now step) :
    stepOf hash request wire body now = step := by
  cases means with
  | health route => simp only [stepOf, route]
  | me route founder => simp only [stepOf, route, founder]
  | @catalog _ cursor _ route founder cursor_ limit low high =>
    cases cursor <;> simp [stepOf, route, founder, textOf?, numberOf?, cursor_, limit,
      Value.asInt?, Value.asStr?]
  | @entry id revision route captures ident revision_ =>
    have named := named_iff.mpr ⟨rfl, ident⟩
    obtain ⟨founder, is⟩ := fine.founder (by simp [route])
    simp only [stepOf, route, is, captures, named]
    cases revision <;> simp [numberOf?, revision_, Value.asInt?]
  | @noEntry segment route captures never =>
    have named : named? [segment] = none := by
      cases found : named? [segment] with
      | none => rfl
      | some id =>
        obtain ⟨is, ident⟩ := named_iff.mp found
        exact (never id is ident).elim
    obtain ⟨founder, is⟩ := fine.founder (by simp [route])
    simp only [stepOf, route, is, captures, named]
  | lookup route founder body_ limit low high brings =>
    rw [brings_one brings]
    simp [stepOf, route, founder, body_, numberOf?, limit, Value.asInt?]
  | «matches» route founder cursor limit low high =>
    simp [stepOf, route, founder, textOf?, numberOf?, cursor, limit, Value.asInt?, Value.asStr?]
  | check route is captures checks =>
    rw [checks_one checks]
    simp only [stepOf, route, is, captures, List.headD_cons]
  | archive route is captures hex =>
    simp only [stepOf, route, is, captures, List.map_cons, List.map_nil,
      digest_iff.mpr ⟨rfl, hex⟩]
  | piece route is captures hex hex_ =>
    simp only [stepOf, route, is, captures, List.map_cons, List.map_nil,
      digest_iff.mpr ⟨rfl, hex⟩, digest_iff.mpr ⟨rfl, hex_⟩]
  | noBundle route inside never =>
    obtain ⟨founder, is⟩ := fine.founder (by simp [route])
    have none_ := digest_none never
    rcases fine.names route with ⟨archive, captures⟩ | ⟨archive, piece, captures⟩
    · rw [captures, List.mem_singleton] at inside
      subst inside
      simp only [stepOf, route, is, captures, List.map_cons, List.map_nil, none_]
    · rw [captures] at inside
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      simp only [stepOf, route, is, captures, List.map_cons, List.map_nil]
      rcases inside with rfl | rfl
      · rw [none_]
      · rw [none_]
        cases digest? archive <;> rfl

/-- Every request that the page's relation takes means something. -/
theorem means_there (hash : Fvapi.Store.Hash) {request : Admitted} {body : ByteArray}
    {wire : Fvapi.Wire.Request} (now : Nat) (fine : Fine request)
    (told : FvapiSpec.Wire.RequestOutcome request.route request.query body (.ok wire)) :
    ∃ step, Means hash request body wire now step := by
  obtain ⟨route, captures, query, founder⟩ := request
  have listed := fine.route
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, .health rfl⟩
  · obtain ⟨own, is⟩ := fine.founder (by simp)
    exact ⟨_, .me rfl is⟩
  · obtain ⟨own, is⟩ := fine.founder (by simp)
    obtain ⟨limit, limit_, low, high⟩ := limit_there told (.tail _ (.head _))
    obtain ⟨cursor, cursor_, _⟩ := cursor_text (required := false) told (.head _)
    exact ⟨_, .catalog rfl is cursor_ limit_ low high⟩
  · obtain ⟨segment, is⟩ := fine.capture (.inl rfl)
    obtain ⟨revision, revision_⟩ := revision_number told (.head _)
    cases found : named? [segment] with
    | some id =>
      obtain ⟨same, ident⟩ := named_iff.mp found
      exact ⟨_, .entry rfl (is.trans (by rw [same])) ident revision_⟩
    | none =>
      refine ⟨_, .noEntry rfl is fun id same ident => ?_⟩
      rw [named_iff.mpr ⟨same, ident⟩] at found
      cases found
  · obtain ⟨own, is⟩ := fine.founder (by simp)
    obtain ⟨limit, limit_, low, high⟩ := limit_there told (.head _)
    have mode : ∃ keys, wire.body = .json keys := by
      cases told with
      | ok _ body_ _ _ _ _ _ => cases body_ with
        | jsonOk _ => exact ⟨_, rfl⟩
    obtain ⟨keys, body_⟩ := mode
    exact ⟨_, .lookup rfl is body_ limit_ low high (brings_own told body_)⟩
  · obtain ⟨own, is⟩ := fine.founder (by simp)
    obtain ⟨limit, limit_, low, high⟩ := limit_there told (.tail _ (.head _))
    obtain ⟨cursor, cursor_, must⟩ := cursor_text (required := true) told (.head _)
    obtain ⟨text, rfl⟩ := Option.isSome_iff_exists.mp (must rfl)
    exact ⟨_, .matches rfl is cursor_ limit_ low high⟩
  · have never : ∀ {segment : Bytes}, digest? segment = none →
        ∀ name, Hex 64 name → ascii name ≠ segment := fun none_ name hex same => by
      rw [digest_iff.mpr ⟨same, hex⟩] at none_
      cases none_
    obtain ⟨own, founder_⟩ := fine.founder (by simp)
    rcases fine.names rfl with ⟨first, is⟩ | ⟨first, second, is⟩
    · cases one : digest? first with
      | none => exact ⟨_, .noBundle rfl (is ▸ .head _) (never one)⟩
      | some archive =>
        obtain ⟨same, hex⟩ := digest_iff.mp one
        exact ⟨_, .archive rfl founder_ (is.trans (by rw [same])) hex⟩
    · cases one : digest? first with
      | none => exact ⟨_, .noBundle rfl (is ▸ .head _) (never one)⟩
      | some archive =>
        obtain ⟨same, hex⟩ := digest_iff.mp one
        cases other : digest? second with
        | none => exact ⟨_, .noBundle rfl (is ▸ .tail _ (.head _)) (never other)⟩
        | some piece =>
          obtain ⟨same_, hex_⟩ := digest_iff.mp other
          exact ⟨_, .piece rfl founder_ (is.trans (by rw [same, same_])) hex hex_⟩
  · obtain ⟨own, founder_⟩ := fine.founder (by simp)
    obtain ⟨segment, is⟩ := fine.capture (.inr rfl)
    exact ⟨_, .check rfl founder_ is (checks_own told)⟩

theorem step_iff (hash : Fvapi.Store.Hash) {request : Admitted} {body : ByteArray}
    {wire : Fvapi.Wire.Request} {now : Nat} {step : Step} (fine : Fine request)
    (told : FvapiSpec.Wire.RequestOutcome request.route request.query body (.ok wire)) :
    Means hash request body wire now step ↔ stepOf hash request wire body now = step := by
  refine ⟨means_step hash fine, ?_⟩
  rintro rfl
  obtain ⟨step, means⟩ := means_there hash now fine told
  rw [means_step hash fine means]
  exact means

/-! ## What becomes of an outcome -/

theorem passing_iff (error : Value) :
    Passing error ↔ (textOf? error "tag").getD "" ∈ passing := by
  unfold Passing textOf?
  constructor
  · rintro ⟨tag, inside, is⟩
    rw [is]
    exact inside
  · intro inside
    cases is : error.get? "tag" with
    | none => rw [is] at inside; exact absurd inside (by decide)
    | some value => cases value with
      | str text => rw [is] at inside; exact ⟨text, inside, rfl⟩
      | null | bool _ | int _ | arr _ | obj _ =>
        rw [is] at inside; exact absurd (show "" ∈ passing from inside) (by decide)

theorem invalid_iff (error : Value) :
    error.get? "tag" = some (.str "invalid") ↔ (textOf? error "tag").getD "" = "invalid" := by
  unfold textOf?
  constructor
  · intro is
    rw [is]
    rfl
  · intro same
    cases is : error.get? "tag" with
    | none => rw [is] at same; exact absurd same (by decide)
    | some value => cases value with
      | str text => rw [is] at same; exact congrArg (some ∘ Value.str) same
      | null | bool _ | int _ | arr _ | obj _ =>
        rw [is] at same; exact absurd (show "" = "invalid" from same) (by decide)

theorem conclude_iff (route : Route) (cursor : Bool) {outcome : Outcome} (made : Nat × Value)
    (other : ∀ bytes, outcome ≠ .object bytes) :
    Concludes route (cursor = true) outcome made ↔ conclude route cursor outcome = made := by
  constructor
  · intro concludes
    cases concludes with
    | told => rfl
    | nothing own => rw [conclude, ite_eq_right own]
    | noBundle own => rw [conclude, ite_eq_left own]
    | unsure => rfl
    | passing own =>
      have own := (passing_iff _).mp own
      simp only [conclude, Bool.false_eq_true, ite_false, own, ite_true]
    | noCursor brought own =>
      have own := (invalid_iff _).mp own
      have other : "invalid" ∉ passing := by decide
      simp only [conclude, Bool.false_eq_true, ite_false, own, other, brought, and_self, ite_true]
    | @failed error no none =>
      have no : (textOf? error "tag").getD "" ∉ passing := fun own =>
        no ((passing_iff _).mpr own)
      have none : ¬(cursor = true ∧ (textOf? error "tag").getD "" = "invalid") := fun own =>
        none ⟨own.1, (invalid_iff _).mpr own.2⟩
      simp only [conclude, Bool.false_eq_true, ite_false, no, none]
  · rintro rfl
    cases outcome with
    | told status value => exact .told
    | object bytes => exact (other bytes rfl).elim
    | nothing =>
      by_cases own : route = .bundle
      · rw [conclude, ite_eq_left own]
        exact .noBundle own
      · rw [conclude, ite_eq_right own]
        exact .nothing own
    | failed error unsure =>
      cases unsure with
      | true => exact .unsure
      | false =>
        simp only [conclude, Bool.false_eq_true, ite_false]
        split
        · rename_i own
          exact .passing ((passing_iff _).mpr own)
        · rename_i no
          split
          · rename_i own
            exact .noCursor own.1 ((invalid_iff _).mpr own.2)
          · rename_i none
            exact .failed (fun own => no ((passing_iff _).mp own))
              fun own => none ⟨own.1, (invalid_iff _).mp own.2⟩

end FvapiProof.Serve
