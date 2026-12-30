import FvapiProof.Http.Frame

/-! What is said, read back by one who knows the grammar (domain Http, claim `Replies`). -/
namespace FvapiProof.Http

open Fvapi.Http FvapiSpec.Http

/-! ## Numbers -/

theorem ascii_append (a b : String) : ascii (a ++ b) = ascii a ++ ascii b := by
  simp [ascii]

theorem ascii_number (n : Nat) :
    ascii (toString n) = (Nat.toDigits 10 n).map fun c => c.toNat.toUInt8 := by
  change (String.ofList (Nat.toDigits 10 n)).toList.map _ = _
  rw [String.toList_ofList]

theorem digit_char {n : Nat} {c : Char} (h : c ∈ Nat.toDigits 10 n) :
    48 ≤ c.toNat ∧ c.toNat ≤ 57 ∧ (c.toNat.toUInt8).toNat = c.toNat := by
  have := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) h
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
    UInt32.le_iff_toNat_le] at this
  have lo : 48 ≤ c.toNat := this.1
  have hi : c.toNat ≤ 57 := this.2
  exact ⟨lo, hi, UInt8.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hi (by decide))⟩

theorem digits_all (n : Nat) : (ascii (toString n)).all digit := by
  rw [ascii_number, List.all_map, List.all_eq_true]
  intro c h
  obtain ⟨lo, hi, same⟩ := digit_char h
  simp only [Function.comp_apply, digit, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, same]
  exact ⟨lo, hi⟩

theorem digits_some (n : Nat) : ascii (toString n) ≠ [] := by
  rw [ascii_number]
  exact fun h => Nat.toDigits_ne_nil (List.map_eq_nil_iff.mp h)

theorem number_digits (n : Nat) : number (ascii (toString n)) = n := by
  have step : ∀ (cs : List Char) (init : Nat),
      (∀ c ∈ cs, (c.toNat.toUInt8).toNat = c.toNat) →
      (cs.map fun c => c.toNat.toUInt8).foldl (fun n b => 10 * n + (b.toNat - 48)) init =
        Nat.ofDigitChars 10 cs init := by
    intro cs
    induction cs with
    | nil => exact fun _ _ => rfl
    | cons c cs ih =>
      intro init all
      rw [List.map_cons, List.foldl_cons, all c List.mem_cons_self,
        ih _ fun d h => all d (List.mem_cons_of_mem _ h)]
      rfl
  rw [number, ascii_number, step _ _ fun c h => (digit_char h).2.2, Nat.ofDigitChars_ten_toDigits]

theorem digits_three {n : Nat} (lo : 100 ≤ n) (hi : n < 1000) :
    (ascii (toString n)).length = 3 := by
  rw [ascii_number, List.length_map]
  have three := (Nat.length_toDigits_le_iff (b := 10) (n := n) (k := 3)
    (by decide) (by decide)).mpr (by omega)
  have more : ¬(Nat.toDigits 10 n).length ≤ 2 := fun h =>
    absurd ((Nat.length_toDigits_le_iff (b := 10) (n := n) (k := 2)
      (by decide) (by decide)).mp h) (by omega)
  omega

/-! ## One reading -/

theorem reply_first {digits phrase : Bytes} (all : digits.all digit)
    (words : phrase.all valueByte) :
    First (ascii "HTTP/1.1 " ++ digits ++ ascii " " ++ phrase) := by
  refine ⟨by simp [ascii], fun b h => ?_⟩
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact clean_all (p := fun b => b != 13) (by decide) (by decide) b h
  · exact clean_all all (by decide) b h
  · have : b = 32 := by simpa [ascii] using h
    subst this
    decide
  · exact clean_all words (by decide) b h

theorem hears_one {toHead : Prop} {stream body body' rest rest' : Bytes} {status status' : Nat}
    {fields fields' : List Field} (one : Hears toHead stream status fields body rest)
    (other : Hears toHead stream status' fields' body' rest') :
    status' = status ∧ fields' = fields ∧ body' = body ∧ rest' = rest := by
  obtain ⟨digits, phrase, lines, fields, body, rest, three, all, words, own, bare, full⟩ := one
  generalize shape : ascii "HTTP/1.1 " ++ digits ++ ascii " " ++ phrase ++ crlf ++ lines ++ crlf ++
    body ++ rest = stream at other
  obtain ⟨digits', phrase', lines', fields', body', rest', three', all', words', own', bare',
    full'⟩ := other
  have same : block (ascii "HTTP/1.1 " ++ digits ++ ascii " " ++ phrase) lines ++ (body ++ rest) =
      block (ascii "HTTP/1.1 " ++ digits' ++ ascii " " ++ phrase') lines' ++ (body' ++ rest') := by
    rw [← List.append_assoc, ← List.append_assoc]
    exact shape
  obtain ⟨first, rfl, behind⟩ := block_one (reply_first all words) (reply_first all' words')
    own own' same
  simp only [List.append_assoc, List.append_cancel_left_eq] at first
  obtain ⟨rfl, _⟩ := List.append_inj first (by omega)
  have size : body.length = body'.length := by
    by_cases short : Bare toHead (number digits)
    · rw [bare short, bare' short]
    · obtain ⟨_, length, is, _, _, value⟩ := full short
      obtain ⟨_, length', is', _, _, value'⟩ := full' short
      rw [is] at is'
      simp only [List.cons.injEq, and_true] at is'
      rw [← value, ← value', is']
  obtain ⟨rfl, rfl⟩ := List.append_inj behind size
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The reading of what is said -/

instance (text : Bytes) : Decidable (Token text) := inferInstanceAs (Decidable (_ ∧ _))

instance (text : Bytes) : Decidable (Value text) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def toldFields (toHead : Bool) (kind : Kind) (status length : Nat) (close : Bool) :
    List (String × String) :=
  [("content-type", kind.text)] ++
  (if toHead then [] else [("content-length", toString length)]) ++
  [("cache-control", "no-store")] ++
  (if status = 401 then [("www-authenticate", "Bearer realm=\"fvapi\"")] else []) ++
  (if status = 503 then [("retry-after", "1")] else []) ++
  (if close then [("connection", "close")] else [])

def fieldsOf (told : List (String × String)) : List Field :=
  told.map fun (name, value) => ⟨ascii name, ascii value⟩

def linesOf (told : List (String × String)) : Bytes :=
  (told.map fun (name, value) => headLine (name ++ ": " ++ value)).flatten

theorem lines_told {told : List (String × String)}
    (fine : ∀ one ∈ told, Token (ascii one.1) ∧ Value (ascii one.2)) :
    Lines (linesOf told) (fieldsOf told) := by
  induction told with
  | nil => exact .none
  | cons one told ih =>
    obtain ⟨name, value⟩ := one
    have own := fine _ List.mem_cons_self
    have shape : linesOf ((name, value) :: told) =
        ascii name ++ ascii ":" ++ ascii " " ++ ascii value ++ [] ++ crlf ++ linesOf told := by
      -- `rfl` here overflows the stack of nanoda.
      have : ascii ": " = ascii ":" ++ ascii " " := by decide
      simp [linesOf, headLine, ascii_append, this]
    rw [shape]
    exact .more (.line ⟨ascii name, ascii value⟩ (ascii " ") [] own.1 own.2 (by decide) rfl)
      (ih fun one h => fine one (List.mem_cons_of_mem _ h))

theorem told_fine (toHead : Bool) (kind : Kind) (status length : Nat) (close : Bool) :
    ∀ one ∈ toldFields toHead kind status length close,
      Token (ascii one.1) ∧ Value (ascii one.2) := by
  have digits : Value (ascii (toString length)) := by
    have all := digits_all length
    rw [List.all_eq_true] at all
    have plain : ∀ b, digit b → valueByte b ∧ blank b = false := by
      intro b h
      simp only [digit, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at h
      have lo : 48 ≤ b.toNat := h.1
      have hi : b.toNat ≤ 57 := h.2
      constructor
      · simp only [valueByte, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          UInt8.le_iff_toNat_le]
        exact .inl (.inr ⟨by change 32 ≤ b.toNat; omega, by change b.toNat ≤ 126; omega⟩)
      · simp only [blank, Bool.or_eq_false_iff, decide_eq_false_iff_not]
        refine ⟨?_, ?_⟩ <;>
        · rintro rfl
          revert lo
          decide
    refine ⟨List.all_eq_true.mpr fun b h => (plain b (all b h)).1, ?_, ?_⟩
    · cases is : (ascii (toString length)).head? with
      | none => simp
      | some b => simp [(plain b (all b (List.mem_of_head? is))).2]
    · cases is : (ascii (toString length)).getLast? with
      | none => simp
      | some b => simp [(plain b (all b (List.mem_of_getLast? is))).2]
  intro one h
  simp only [toldFields, List.mem_append, List.mem_singleton] at h
  rcases h with ((((rfl | h) | rfl) | h) | h) | h
  · cases kind <;> exact ⟨by decide, by decide⟩
  · split at h
    · simp at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨(by decide : Token (ascii "content-length")), digits⟩
  · exact ⟨by decide, by decide⟩
  all_goals
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact ⟨by decide, by decide⟩
    · simp at h

theorem lead_shape (toHead : Bool) (kind : Kind) (status length : Nat) (close : Bool) :
    lead toHead kind status length close =
      ascii "HTTP/1.1 " ++ ascii (toString status) ++ ascii " " ++ ascii (reason status) ++ crlf ++
        linesOf (toldFields toHead kind status length close) ++ crlf := by
  have a : headLine ("content-type: " ++ kind.text) =
    headLine ("content-type" ++ ": " ++ kind.text) := rfl
  have b : headLine ("content-length: " ++ toString length) =
    headLine ("content-length" ++ ": " ++ toString length) := rfl
  have c : headLine "cache-control: no-store" =
    headLine ("cache-control" ++ ": " ++ "no-store") := rfl
  have d : headLine "www-authenticate: Bearer realm=\"fvapi\"" =
    headLine ("www-authenticate" ++ ": " ++ "Bearer realm=\"fvapi\"") := rfl
  have e : headLine "retry-after: 1" = headLine ("retry-after" ++ ": " ++ "1") := rfl
  have f : headLine "connection: close" = headLine ("connection" ++ ": " ++ "close") := rfl
  unfold lead toldFields linesOf
  rw [a, b, c, d, e, f]
  have first : headLine ("HTTP/1.1 " ++ toString status ++ " " ++ reason status) =
      ascii "HTTP/1.1 " ++ ascii (toString status) ++ ascii " " ++ ascii (reason status) ++
      crlf := by
    simp only [headLine, ascii_append]
  rw [first]
  cases toHead <;> cases close <;> by_cases s : status = 401 <;> by_cases t : status = 503 <;>
    simp [s, t]

theorem reason_words (status : Nat) : (ascii (reason status)).all valueByte := by
  unfold reason
  split <;> decide

theorem told_length (kind : Kind) (status length : Nat) (close : Bool) :
    valuesOf (fieldsOf (toldFields false kind status length close)) "content-length" =
      [ascii (toString length)] ∧
    valuesOf (fieldsOf (toldFields false kind status length close)) "transfer-encoding" = [] := by
  unfold toldFields
  cases close <;> by_cases s : status = 401 <;> by_cases t : status = 503 <;>
    simp only [s, t, ite_true, ite_false] <;> exact ⟨rfl, rfl⟩

/-- What the body is stands there once, in the reply's own words. -/
theorem told_kind (toHead : Bool) (kind : Kind) (status length : Nat) (close : Bool) :
    valuesOf (fieldsOf (toldFields toHead kind status length close)) "content-type" =
      [mediaType kind] := by
  unfold toldFields
  cases toHead <;> cases kind <;> cases close <;> by_cases s : status = 401 <;>
    by_cases t : status = 503 <;> simp only [s, t, ite_true, ite_false] <;> rfl

theorem told_close (toHead : Bool) (kind : Kind) (status length : Nat) (close : Bool) :
    Names (valuesOf (fieldsOf (toldFields toHead kind status length close)) "connection") "close" ↔
      close := by
  have is : valuesOf (fieldsOf (toldFields toHead kind status length close)) "connection" =
      if close then [ascii "close"] else [] := by
    unfold toldFields
    cases toHead <;> cases close <;> by_cases s : status = 401 <;> by_cases t : status = 503 <;>
      simp only [s, t, ite_true, ite_false] <;> rfl
  rw [is]
  cases close with
  | true => exact ⟨fun _ => rfl, fun _ => (named_iff (by decide) (by decide)).mp (by decide)⟩
  | false => exact ⟨fun ⟨_, h, _⟩ => by simp at h, fun h => by simp at h⟩

theorem hears_said {method : Bytes} {reply : Reply} (close : Bool) (rest : Bytes)
    (lo : 200 ≤ reply.status) (hi : reply.status < 1000) (some : reply.status ≠ 204)
    (new : reply.status ≠ 304) : Hears (method = ascii "HEAD") (said method reply close ++ rest)
      reply.status (fieldsOf (toldFields (method = ascii "HEAD") reply.kind
        reply.status (if method = ascii "HEAD" then 0 else reply.body.size) close))
      (if method = ascii "HEAD" then [] else reply.body.data.toList) rest := by
  have status := number_digits reply.status
  have three := digits_three (n := reply.status) (by omega) hi
  have lines := fun toHead length =>
    lines_told (told_fine toHead reply.kind reply.status length close)
  by_cases head : method = ascii "HEAD"
  · have := Hears.hears (toHead := method = ascii "HEAD") (ascii (toString reply.status))
      (ascii (reason reply.status)) _ _ [] rest three (digits_all _) (reason_words _)
      (lines true 0) (fun _ => rfl) (fun full => absurd (.inl head) full)
    rw [status] at this
    simp only [said, head, ite_true, decide_true, lead_shape]
    simpa [head] using this
  · have := Hears.hears (toHead := method = ascii "HEAD") (ascii (toString reply.status))
      (ascii (reason reply.status)) _ _ reply.body.data.toList rest three (digits_all _)
      (reason_words _) (lines false reply.body.size)
      (fun bare => by
        rw [status] at bare
        rcases bare with h | h | h | h
        · exact absurd h head
        · omega
        · exact absurd h some
        · exact absurd h new)
      (fun _ => by
        have own := told_length reply.kind reply.status reply.body.size close
        refine ⟨own.2, _, own.1, digits_some _, digits_all _, ?_⟩
        rw [number_digits, Array.length_toList]
        rfl)
    rw [status] at this
    simp only [said, head, ite_false, decide_false, lead_shape]
    simpa [head] using this

/-- Exactly the reply that was given is read, whatever comes behind it. -/
theorem replies {method : Bytes} {reply : Reply} {close : Bool} {rest : Bytes}
    (lo : 200 ≤ reply.status) (hi : reply.status < 1000) (some : reply.status ≠ 204)
    (new : reply.status ≠ 304) : ∃ fields, (Names (valuesOf fields "connection") "close" ↔ close) ∧
      valuesOf fields "content-type" = [mediaType reply.kind] ∧
      ∀ status heard body behind,
        Hears (method = ascii "HEAD") (said method reply close ++ rest) status heard body behind ↔
          status = reply.status ∧ heard = fields ∧
            body = (if method = ascii "HEAD" then [] else reply.body.data.toList) ∧
            behind = rest := by
  refine ⟨fieldsOf (toldFields (method = ascii "HEAD") reply.kind reply.status
    (if method = ascii "HEAD" then 0 else reply.body.size) close), told_close _ _ _ _ close,
    told_kind _ _ _ _ close, fun status heard body behind => ⟨fun h => ?_, ?_⟩⟩
  · exact hears_one (hears_said close rest lo hi some new) h
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact hears_said close behind lo hi some new

/-- The word for a peer that waits is a reply of its own, without fields or body. -/
theorem goes_on {toHead : Prop} {rest : Bytes} {status : Nat} {fields : List Field}
    {body behind : Bytes} : Hears toHead (goOn ++ rest) status fields body behind ↔
      status = 100 ∧ fields = [] ∧ body = [] ∧ behind = rest := by
  have own : Hears toHead (goOn ++ rest) 100 [] [] rest := by
    have := Hears.hears (toHead := toHead) (ascii "100") (ascii "Continue") [] [] [] rest rfl
      (by decide) (by decide) .none (fun _ => rfl)
      (fun full => absurd (.inr (.inl (by decide))) full)
    rw [show number (ascii "100") = 100 from rfl] at this
    simpa [goOn, headLine, ascii] using this
  constructor
  · exact hears_one own
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact own

end FvapiProof.Http
