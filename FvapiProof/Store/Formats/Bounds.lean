import FvapiProof.Store.Formats.Fixtures

namespace FvapiProof.Store.Formats

open Fvapi.Json FvapiSpec.Json FvapiSpec.Store

theorem escape_length_le (c : Char) : (escapeChar c).length ≤ 6 := by
  have raw := c.utf8Size_le_four
  unfold escapeChar
  repeat' split
  all_goals simp_all only [List.length_cons, List.length_nil, String.length_utf8EncodeChar]
  all_goals omega

theorem escape_list_length_le (cs : List Char) :
    (cs.flatMap escapeChar).length ≤ 6 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have head := escape_length_le c
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

theorem utf8_list_length_le (cs : List Char) :
    cs.length ≤ (cs.flatMap String.utf8EncodeChar).length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have positive := c.utf8Size_pos
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      String.length_utf8EncodeChar]
    omega

theorem string_chars_le_bytes (s : String) : s.toList.length ≤ s.utf8ByteSize := by
  have size := congrArg ByteArray.size (String.utf8Encode_toList (b := s))
  have encoded : (s.toList.flatMap String.utf8EncodeChar).length = s.utf8ByteSize := by
    simpa [List.utf8Encode] using size
  rw [← encoded]
  exact utf8_list_length_le s.toList

theorem string_canonical_length_le (s : String) :
    (canonical (.str s)).length ≤ 6 * s.utf8ByteSize + 2 := by
  have escaped := escape_list_length_le s.toList
  have chars := string_chars_le_bytes s
  simp only [canonical, strText, List.length_cons, List.length_append, List.length_nil]
  omega

theorem nonnegative_int_length_le (n : Int) (domain : 0 ≤ n ∧ n ≤ maxNumber) :
    (canonical (.int n)).length ≤ 16 := by
  cases n with
  | ofNat value =>
    have digits : (Nat.toDigits 10 value).length ≤ 16 := by
      apply (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr
      have bound := Int.toNat_le_toNat domain.2
      have natural : value ≤ maxNumber := by simpa using bound
      simp only [maxNumber] at natural
      omega
    have nonnegative : ¬ Int.ofNat value < 0 := by omega
    have absolute : (Int.ofNat value).natAbs = value := rfl
    simpa only [canonical, intText, ite_eq_right nonnegative, List.nil_append,
      List.length_map, absolute] using digits
  | negSucc value => omega

#print axioms string_canonical_length_le
#print axioms nonnegative_int_length_le

theorem weighted_budget (actual limits : List (String × Nat))
    (unique : (actual.map Prod.fst).Nodup)
    (matched : ∀ item ∈ actual, ∃ cap ∈ limits, item.1 = cap.1 ∧ item.2 ≤ cap.2) :
    (actual.map Prod.snd).sum ≤ (limits.map Prod.snd).sum := by
  induction actual generalizing limits with
  | nil => simp
  | cons item rest ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    obtain ⟨cap, capMember, same, bounded⟩ := matched item (by simp)
    obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp capMember
    have remaining : ∀ next ∈ rest, ∃ bound ∈ left ++ right,
        next.1 = bound.1 ∧ next.2 ≤ bound.2 := by
      intro next member
      obtain ⟨bound, boundMember, sameNext, boundedNext⟩ := matched next (by simp [member])
      simp only [List.mem_append, List.mem_cons] at boundMember
      rcases boundMember with before | onCap | after
      · exact ⟨bound, List.mem_append_left _ before, sameNext, boundedNext⟩
      · subst bound
        have repeated : item.1 ∈ rest.map Prod.fst := by
          rw [same, ← sameNext]
          exact List.mem_map.mpr ⟨next, member, rfl⟩
        exact False.elim (unique.1 repeated)
      · exact ⟨bound, List.mem_append_right _ after, sameNext, boundedNext⟩
    have tail := ih (left ++ right) unique.2 remaining
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append] at tail ⊢
    omega

theorem member_of_mem (members : List (String × Value))
    (unique : (members.map Prod.fst).Nodup) (item : String × Value) (found : item ∈ members) :
    member (.obj members) item.1 = some item.2 := by
  induction members with
  | nil => simp at found
  | cons head rest ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp found with same | later
    · subst item
      simp [member]
    · have different : head.1 ≠ item.1 := by
        intro same
        apply unique.1
        rw [same]
        exact List.mem_map.mpr ⟨item, later, rfl⟩
      have tail := ih unique.2 later
      simpa [member, beq_eq_false_iff_ne.mpr different] using tail

theorem fields_member {fields : List Field} {value : Value}
    (valid : FieldsDenote fields value) {field : Field} (found : field ∈ fields)
    {child : Value} (present : member value field.1 = some child) : Denotes field.2.2 child := by
  induction fields with
  | nil => simp at found
  | cons head rest ih =>
    rcases List.mem_cons.mp found with same | later
    · subst field
      obtain ⟨name, needed, schema⟩ := head
      simp only [FieldsDenote, present] at valid
      exact valid.1
    · exact ih valid.2 later

def memberCost (item : String × Value) : Nat :=
  (strText item.1).length + 1 + (canonical item.2).length

theorem canonical_members_length : ∀ members : List (String × Value),
    (canonicalMembers members).length =
      (members.map memberCost).sum + (members.length - 1)
  | [] => by simp [canonicalMembers]
  | [(name, value)] => by simp [canonicalMembers, memberCost]; omega
  | (name, value) :: next :: rest => by
    rw [canonicalMembers]
    simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    rw [canonical_members_length (next :: rest)]
    simp only [memberCost, List.length_cons, List.map_cons, List.sum_cons]
    omega
    all_goals simp

theorem field_budget_sum (fields : List Field) :
    (fields.map fun field => (strText field.1).length + 1 + schemaBound field.2.2).sum =
      fieldsBound fields := by
  induction fields with
  | nil => rfl
  | cons field rest ih =>
    obtain ⟨name, needed, schema⟩ := field
    simpa only [fieldsBound, canonical, List.map_cons, List.sum_cons] using
      congrArg (fun n => (strText name).length + 1 + schemaBound schema + n) ih

theorem record_length_bound (fields : List Field) (members : List (String × Value))
    (valid : Denotes (.record fields) (.obj members))
    (bounded : ∀ field ∈ fields, ∀ child,
      member (.obj members) field.1 = some child →
        (canonical child).length ≤ schemaBound field.2.2) :
    (canonical (.obj members)).length ≤ schemaBound (.record fields) := by
  let actual := members.map fun item => (item.1, memberCost item)
  let limits := fields.map fun field =>
    (field.1, (strText field.1).length + 1 + schemaBound field.2.2)
  have unique : (actual.map Prod.fst).Nodup := by
    simpa only [actual, List.map_map, Function.comp_def] using valid.1
  have matched : ∀ item ∈ actual, ∃ cap ∈ limits, item.1 = cap.1 ∧ item.2 ≤ cap.2 := by
    intro item membership
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp membership
    have known := valid.2.1 original originalMember
    obtain ⟨field, fieldMember, name⟩ := List.mem_map.mp known
    have lookup := member_of_mem members valid.1 original originalMember
    have cost := bounded field fieldMember original.2 (by rw [name]; exact lookup)
    refine ⟨(field.1, (strText field.1).length + 1 + schemaBound field.2.2),
      List.mem_map.mpr ⟨field, fieldMember, rfl⟩, name.symm, ?_⟩
    simp only [memberCost]
    rw [name]
    omega
  have budget := weighted_budget actual limits unique matched
  have sumBound : (members.map memberCost).sum ≤ fieldsBound fields := by
    simpa only [actual, limits, List.map_map, Function.comp_def, field_budget_sum] using budget
  have keys : members.map Prod.fst ⊆ fields.map Prod.fst := by
    intro name membership
    obtain ⟨item, present, rfl⟩ := List.mem_map.mp membership
    exact valid.2.1 item present
  have count := valid.1.length_le_of_subset keys
  simp only [List.length_map] at count
  simp only [canonical, List.length_cons, List.length_append, List.length_nil,
    canonical_members_length, schemaBound]
  omega

private theorem hex_escape_small : ∀ value : Fin 128,
    lowerHex (Char.ofNat value.val) = true →
      escapeChar (Char.ofNat value.val) = String.utf8EncodeChar (Char.ofNat value.val) := by
  decide

theorem hex_ascii (c : Char) (hex : lowerHex c = true) : c.toNat < 128 := by
  simp only [lowerHex, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hex
  rcases hex with ⟨_, upper⟩ | ⟨_, upper⟩
  · change c.toNat ≤ 102 at upper
    omega
  · change c.toNat ≤ 57 at upper
    omega

theorem hex_escape (c : Char) (hex : lowerHex c = true) :
    escapeChar c = String.utf8EncodeChar c := by
  have observed := hex_escape_small ⟨c.toNat, hex_ascii c hex⟩
  simp only [Char.ofNat_toNat] at observed
  exact observed hex

theorem hex_flatMap (chars : List Char) (hex : ∀ c ∈ chars, lowerHex c = true) :
    chars.flatMap escapeChar = chars.flatMap String.utf8EncodeChar := by
  induction chars with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.flatMap_cons]
    rw [hex_escape c (hex c (by simp)), ih (fun x hx => hex x (by simp [hx]))]

theorem hex_string_length (bytes : Nat) (s : String) (hex : Hex bytes s) :
    (canonical (.str s)).length = bytes + 2 := by
  have encoded := congrArg ByteArray.size (String.utf8Encode_toList (b := s))
  have length : (s.toList.flatMap String.utf8EncodeChar).length = s.utf8ByteSize := by
    simpa [List.utf8Encode] using encoded
  simp only [canonical, strText]
  rw [hex_flatMap s.toList (List.all_eq_true.mp hex.2)]
  have size := hex.1
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

def generationScalar : Scalar → Bool
  | .number | .positive | .boolean | .ident | .token | .id128 | .sha256 | .label | .spdx
  | .source | .leanName | .text _ _ | .literal _ => true
  | .integer lo hi => decide (lo = 1 ∧ hi = 1)
  | .profileId | .digest => false

theorem generation_scalar_bound (kind : Scalar) (value : Value)
    (allowed : generationScalar kind = true) (valid : ScalarDenotes kind value) :
    (canonical value).length ≤ scalarBound kind := by
  cases kind <;> cases value <;>
    simp only [generationScalar, ScalarDenotes, scalarBound] at allowed valid ⊢
  all_goals try contradiction
  case number.int n => exact nonnegative_int_length_le n valid
  case positive.int n => exact nonnegative_int_length_le n ⟨by omega, valid.2⟩
  case boolean.bool b => cases b <;> decide
  case ident.str s => have bound := string_canonical_length_le s; have hi := valid.1.2; omega
  case token.str s => have bound := string_canonical_length_le s; have hi := valid.1.2; omega
  case id128.str s => have length := hex_string_length 32 s valid; omega
  case sha256.str s => have length := hex_string_length 64 s valid; omega
  case label.str s => have bound := string_canonical_length_le s; have hi := valid.1.2; omega
  case spdx.str s => have bound := string_canonical_length_le s; have hi := valid.1.2; omega
  case source.str s => have bound := string_canonical_length_le s; have hi := valid.1.2; omega
  case leanName.str s => have bound := string_canonical_length_le s; have hi := valid.1.2; omega
  case text.str lo hi s => have bound := string_canonical_length_le s; have hi := valid.2; omega
  case integer.int lo hi n =>
    simp only [decide_eq_true_eq] at allowed
    obtain ⟨rfl, rfl⟩ := allowed
    have same : n = 1 := by omega
    subst n
    decide
  case literal.str literal s => cases valid; exact Nat.le_refl _

theorem canonical_list_length_le (bound : Nat) : ∀ values : List Value,
    (∀ value ∈ values, (canonical value).length ≤ bound) →
      (canonicalList values).length ≤ values.length * bound + (values.length - 1)
  | [], _ => by simp [canonicalList]
  | [value], bounded => by
    have item := bounded value (by simp)
    simpa only [canonicalList, List.length_singleton, Nat.one_mul, Nat.sub_self, Nat.add_zero]
      using item
  | value :: next :: rest, bounded => by
    have item := bounded value (by simp)
    have tail := canonical_list_length_le bound (next :: rest)
      (fun x hx => bounded x (by simp [hx]))
    rw [canonicalList]
    simp only [List.length_append, List.length_cons]
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at tail ⊢
    omega
    all_goals simp

mutual
def generationSchema : Schema → Bool
  | .scalar kind => generationScalar kind
  | .array _ _ item => generationSchema item
  | .record fields => generationFields fields
  | .union branches => generationBranches branches
  | .object => false

def generationFields : List Field → Bool
  | [] => true
  | (_, _, item) :: rest => generationSchema item && generationFields rest

def generationBranches : List Schema → Bool
  | [] => true
  | item :: rest => generationSchema item && generationBranches rest
end

mutual
theorem schema_length_bound (schema : Schema) (value : Value)
    (allowed : generationSchema schema = true) (valid : Denotes schema value) :
    (canonical value).length ≤ schemaBound schema := by
  cases schema with
  | scalar kind => exact generation_scalar_bound kind value allowed valid
  | array lo hi item =>
    cases value with
    | null | bool _ | int _ | str _ | obj _ => cases valid
    | arr values =>
      have items : ∀ value ∈ values, (canonical value).length ≤ schemaBound item := by
        intro value found
        exact schema_length_bound item value allowed (valid.2.2 value found)
      have encoded := canonical_list_length_le (schemaBound item) values items
      have count := valid.2.1
      have multiplied := Nat.mul_le_mul_right (schemaBound item) count
      simp only [canonical, List.length_cons, List.length_append, List.length_nil, schemaBound]
      omega
  | record fields =>
    cases value with
    | null | bool _ | int _ | str _ | arr _ => cases valid
    | obj members =>
      exact record_length_bound fields members valid
        (fields_length_bound fields (.obj members) allowed valid.2.2)
  | union branches => exact branches_length_bound branches value allowed valid
  | object => cases allowed

theorem fields_length_bound (fields : List Field) (value : Value)
    (allowed : generationFields fields = true) (valid : FieldsDenote fields value) :
    ∀ field ∈ fields, ∀ child, member value field.1 = some child →
      (canonical child).length ≤ schemaBound field.2.2 := by
  cases fields with
  | nil => simp
  | cons head rest =>
    obtain ⟨name, needed, item⟩ := head
    have all : generationSchema item = true ∧ generationFields rest = true := by
      simpa only [generationFields, Bool.and_eq_true] using allowed
    intro field found child present
    rcases List.mem_cons.mp found with same | later
    · subst field
      exact schema_length_bound item child all.1 (fields_member valid (by simp) present)
    · exact fields_length_bound rest value all.2 valid.2 field later child present

theorem branches_length_bound (branches : List Schema) (value : Value)
    (allowed : generationBranches branches = true) (valid : BranchDenotes branches value) :
    (canonical value).length ≤ branchesBound branches := by
  cases branches with
  | nil => cases valid
  | cons head rest =>
    have all : generationSchema head = true ∧ generationBranches rest = true := by
      simpa only [generationBranches, Bool.and_eq_true] using allowed
    cases valid with
    | inl chosen =>
      exact Nat.le_trans (schema_length_bound head value all.1 chosen) (Nat.le_max_left _ _)
    | inr later =>
      exact Nat.le_trans (branches_length_bound rest value all.2 later) (Nat.le_max_right _ _)
end

theorem envelope_payload_denotes {value : Value} {schema : Schema}
    (generic : Denotes (envelopeSchema .object) value)
    (payload : Denotes schema (field value "payload")) :
    Denotes (envelopeSchema schema) value := by
  cases value with
  | null | bool _ | int _ | str _ | arr _ => cases generic
  | obj members =>
    rcases generic with ⟨unique, known, format, kind, version, requires, contents, last⟩
    refine ⟨unique, known, format, kind, version, requires, ?_, last⟩
    cases hp : member (.obj members) "payload" with
    | none => simp only [hp] at contents; cases contents
    | some child => simpa only [field, hp, Option.getD_some] using payload

theorem generation_bound : FvapiSpec.StoreCoherence.GenerationBound := by
  intro payload bytes encoding
  obtain ⟨value, generic, _, same, admissible⟩ := encoding
  have schema : Denotes (envelopeSchema (payloadSchema .generation)) value := by
    apply envelope_payload_denotes generic.2.2.2.1
    rw [same]
    exact admissible.1
  have allowed : generationSchema (envelopeSchema (payloadSchema .generation)) = true := by
    decide
  rw [generic.2.2.1]
  exact schema_length_bound _ value allowed schema

theorem generation_bound_value : generationBound = 31335 := by decide

#print axioms generation_bound
#print axioms generation_bound_value

end FvapiProof.Store.Formats
