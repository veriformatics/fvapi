import Fvapi.Serve.Core
import FvapiProof.Json.Corollaries
import FvapiProof.Json.ValidIff
import FvapiProof.Wire.Response
import FvapiSpec.Serve

/-! What is sent is what a client of the page reads. -/
namespace FvapiProof.Serve

open Fvapi.Http Fvapi.Json Fvapi.Serve
open Fvapi.Wire hiding Bytes
open FvapiSpec.Serve

theorem conforms_iff (route : Route) (status : Nat) (value : Value) :
    conforms route status value = true ↔ Reads route status value := by
  constructor
  · intro good
    unfold conforms at good
    split at good
    · rename_i members table named
      obtain ⟨raw, ok, features, shape, refined⟩ := of_decide_eq_true good
      refine ⟨Json.valid_sound ok, _, .ok raw
        ((Json.decode_exact _ _).mp (Json.decode_print ok)) (Wire.feature_sound features)
        ((Wire.response_table ..).symm.trans named)
        ((Wire.shape_denotation _ _).mp shape) ((Wire.refinements_denotation _ _).mp refined)⟩
    · exact absurd good (by simp)
  · rintro ⟨ok, read, told⟩
    have ok := Json.valid_iff.mpr ok
    cases told with
    | @ok members table raw text features named shape refined =>
      have same : value = .obj members := Except.ok.inj
        ((Json.decode_print ok).symm.trans ((Json.decode_exact _ _).mpr text))
      subst same
      have named := (Wire.response_table route status).trans named
      simp only [conforms, named]
      exact decide_eq_true ⟨raw, ok, Wire.feature_complete features,
        (Wire.shape_denotation _ _).mpr shape, (Wire.refinements_denotation _ _).mpr refined⟩

theorem send_iff (route : Route) (made : Nat × Value) (told : Told) :
    Sends route made told ↔ send route made = told := by
  obtain ⟨status, value⟩ := made
  unfold send
  constructor
  · intro sends
    cases sends with
    | own reads => rw [ite_eq_left ((conforms_iff ..).mpr reads)]
    | finding none => rw [ite_eq_right (fun good => none ((conforms_iff ..).mp good))]
  · rintro rfl
    split
    · rename_i good
      exact .own ((conforms_iff ..).mp good)
    · rename_i bad
      exact .finding fun reads => bad ((conforms_iff ..).mpr reads)

/-! ## Errors -/

/-- An error of the route, with a text of at most 4,096 bytes. -/
theorem error_reads {route : Route} {status : Nat} {codes : List String} {code detail : String}
    (named : responseTable route status = some { status, schema := errorBody codes })
    (raw : ¬(route = .bundle ∧ status = 200)) (inside : code ∈ codes)
    (short : detail.utf8ByteSize ≤ 4096) (brief : code.utf8ByteSize ≤ 65536) :
    Reads route status (errorValue code detail) := by
  refine (conforms_iff ..).mp ?_
  have ok : valid (errorValue code detail) = true := by
    have less : ("detail" : String) < "error" := by decide
    have long : detail.utf8ByteSize ≤ maxStringBytes := Nat.le_trans short (by decide)
    have brief : code.utf8ByteSize ≤ maxStringBytes := brief
    simp [errorValue, valid, maxDepth, validIn, validMembers, less, long, brief]
    decide
  have detail_ : (errorValue code detail).get? "detail" = some (.str detail) := by rfl
  have error_ : (errorValue code detail).get? "error" = some (.str code) := by rfl
  have features_ : (errorValue code detail).get? "required_features" = none := by rfl
  simp only [conforms, errorValue, named]
  refine decide_eq_true ⟨raw, ok, ?_, ?_, ?_⟩
  · change featureNames? (errorValue code detail) = some []
    simp only [featureNames?, features_]
  · change HasShape (.record [("error", true, .scalar (.oneOf codes)),
      ("detail", true, .scalar (.text 0 4096)),
      ("required_features", false, .array 0 32 (.scalar .ident))]
      [.uniqueStrings "required_features"]) (.obj [("detail", .str detail), ("error", .str code)])
    simp only [HasShape, FieldsHasShape]
    refine ⟨?_, ?_, ?_, trivial⟩
    · change (match (errorValue code detail).get? "error" with
        | none => true = false
        | some child => HasShape (.scalar (.oneOf codes)) child)
      simp only [error_, HasShape]
      exact inside
    · change (match (errorValue code detail).get? "detail" with
        | none => true = false
        | some child => HasShape (.scalar (.text 0 4096)) child)
      simp only [detail_, HasShape]
      exact ⟨Nat.zero_le _, short⟩
    · exact trivial
  · change HasRefinements (.record [("error", true, .scalar (.oneOf codes)),
      ("detail", true, .scalar (.text 0 4096)),
      ("required_features", false, .array 0 32 (.scalar .ident))]
      [.uniqueStrings "required_features"]) (errorValue code detail)
    simp only [HasRefinements, FieldsHasRefinements, error_, detail_, features_]
    refine ⟨?_, ?_⟩
    · intro rule inside
      cases List.mem_singleton.mp inside
      exact List.nodup_nil
    · simp

/-- Each refusal but the two that say more than an error does. -/
theorem refusal_reads (route : Route) (failure : Failure) (detail : String)
    (short : detail.utf8ByteSize ≤ 4096) (miss : failure ≠ .lookupMiss)
    (kept : failure ≠ .notAdmitted) :
    Reads route (refusal route failure detail).1 (refusal route failure detail).2 := by
  cases failure <;> first
    | exact absurd rfl miss
    | exact absurd rfl kept
    | (cases route <;> exact error_reads
        (status := ((renderError _ _).getD ⟨500, "internal"⟩).status)
        (code := ((renderError _ _).getD ⟨500, "internal"⟩).code)
        rfl (by decide) (by decide) short (by decide))

theorem explained_short (failure : Failure) : (explained failure).utf8ByteSize ≤ 4096 := by
  cases failure <;> decide

theorem broken_reads (route : Route) :
    Reads route 500 (errorValue "internal" (explained .internal)) :=
  refusal_reads route .internal _ (explained_short _) (by simp) (by simp)

/-! ## What goes out -/

/-- Whatever was made: a client of the page reads what is sent. -/
theorem told_reads (route : Route) (made : Nat × Value) :
    ∃ read, FvapiSpec.Wire.ResponseOutcome route (send route made).reply.status
      (send route made).reply.body (.ok (.json read)) := by
  unfold send
  split
  · rename_i good
    exact ((conforms_iff ..).mp good).2
  · exact (broken_reads route).2

/-! ## Bytes that a name stands for -/

theorem hand_iff (hash : Fvapi.Store.Hash) (request : Admitted) (bytes : ByteArray) (told : Told) :
    Hands hash request bytes told ↔ hand hash request bytes = told := by
  unfold hand
  constructor
  · intro hands
    cases hands with
    | own route is => rw [ite_eq_left ⟨route, List.getLast?_eq_some_iff.mpr ⟨_, is⟩⟩]
    | finding never =>
      refine ite_eq_right fun own => ?_
      obtain ⟨before, is⟩ := List.getLast?_eq_some_iff.mp own.2
      exact never own.1 before is
  · rintro rfl
    split
    · rename_i own
      obtain ⟨before, is⟩ := List.getLast?_eq_some_iff.mp own.2
      exact .own own.1 is
    · rename_i no
      exact .finding fun route before is =>
        no ⟨route, List.getLast?_eq_some_iff.mpr ⟨before, is⟩⟩

/-- A client of the page reads them as they are, or the service's own failure. -/
theorem hand_reads (hash : Fvapi.Store.Hash) (request : Admitted) (bytes : ByteArray) :
    FvapiSpec.Wire.ResponseOutcome request.route (hand hash request bytes).reply.status
        (hand hash request bytes).reply.body (.ok (.bytes bytes)) ∧
      (hand hash request bytes).reply.kind = .octets ∨
    ∃ read, FvapiSpec.Wire.ResponseOutcome request.route (hand hash request bytes).reply.status
        (hand hash request bytes).reply.body (.ok (.json read)) ∧
      (hand hash request bytes).reply.kind = .json ∧ (hand hash request bytes).sound = false := by
  unfold hand
  split
  · rename_i own
    exact .inl ⟨.raw own.1 rfl, rfl⟩
  · obtain ⟨read, told⟩ := (broken_reads request.route).2
    exact .inr ⟨read, told, rfl, rfl⟩

theorem status_listed {route : Route} {status : Nat} {table : ResponseTable}
    (named : responseTable route status = some table) :
    status ∈ [200, 202, 400, 401, 404, 409, 413, 422, 500, 503] := by
  have all : ∀ table ∈ (routeTable route).responses,
      table.status ∈ [200, 202, 400, 401, 404, 409, 413, 422, 500, 503] := by
    cases route <;> decide
  have same := List.find?_some named
  have inside := all table (List.mem_of_find?_eq_some named)
  rwa [eq_of_beq same] at inside

theorem read_listed {route : Route} {status : Nat} {body : ByteArray} {read : Value}
    (told : FvapiSpec.Wire.ResponseOutcome route status body (.ok (.json read))) :
    status ∈ [200, 202, 400, 401, 404, 409, 413, 422, 500, 503] := by
  cases told with
  | ok _ _ _ named _ _ => exact status_listed ((Wire.response_table ..).trans named)

/-- The reply to one without a key, as every route that wants one has it. -/
theorem nobody_body :
    nobody.body = print (errorValue "unauthorized" "no key that is good here") := by
  refine ByteArray.ext (Array.ext' ?_)
  rw [Json.print_exact]
  decide +kernel

theorem nobody_reads (route : Route) (wants : route ≠ .health) :
    Reads route 401 (errorValue "unauthorized" "no key that is good here") := by
  cases route <;> first
    | exact absurd rfl wants
    | exact error_reads rfl (by decide) (by decide) (by decide) (by decide)

end FvapiProof.Serve
