import FvapiSpec.Http
import Fvapi.Http.Head

/-! The reader of a head against the grammar (domain Http, claim `Heads`). -/
namespace FvapiProof.Http

open Fvapi.Http FvapiSpec.Http

/-! ## Lines -/

theorem lines_ne (text : Bytes) : lines text ≠ [] := by
  fun_induction lines text <;> simp_all

theorem lines_join (a b : Bytes) : lines (a ++ crlf ++ b) = lines a ++ lines b := by
  fun_induction lines a with
  | case1 => simp [crlf, lines]
  | case2 rest ih => simpa [lines] using ih
  | case3 x rest other line more is ih =>
    have next : ∀ tail, x = 13 → rest ++ crlf ++ b = 10 :: tail → False := by
      intro tail is13 at10
      cases rest with
      | nil => simp [crlf] at at10
      | cons y rest =>
        simp only [List.cons_append, List.cons.injEq] at at10
        exact other rest is13 (by rw [at10.1])
    rw [is] at ih
    simp only [List.append_assoc, List.cons_append] at ih ⊢
    rw [lines.eq_3 _ _ (by simpa using next), ih]
  | case4 x rest other is ih => exact absurd is (lines_ne rest)

theorem lines_content {a : Bytes} (clean : ∀ b ∈ a, b ≠ 13) : lines a = [a] := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    have := ih fun b h => clean b (List.mem_cons_of_mem _ h)
    rw [lines.eq_3 _ _ (fun _ is _ => clean x List.mem_cons_self is), this]

theorem lines_back {text first : Bytes} {more : List Bytes} (is : lines text = first :: more) :
    (more = [] ∧ text = first) ∨ ∃ rest, text = first ++ crlf ++ rest ∧ lines rest = more := by
  fun_induction lines text generalizing first more with
  | case1 => simp_all
  | case2 rest ih =>
    simp only [List.cons.injEq] at is
    exact .inr ⟨rest, by simp [crlf, ← is.1], is.2⟩
  | case3 x rest other line more' was ih =>
    simp only [List.cons.injEq] at is
    rcases ih was with ⟨none, same⟩ | ⟨tail, same, tail'⟩
    · exact .inl ⟨by rw [← is.2, none], by rw [← is.1, same]⟩
    · exact .inr ⟨tail, by rw [← is.1, same]; simp, by rw [← is.2, tail']⟩
  | case4 x rest other was ih => exact absurd was (lines_ne rest)

/-! ## Runs of bytes -/

theorem run_stops {p : UInt8 → Bool} {a : Bytes} (all : a.all p) {b : UInt8} (stop : p b = false)
    (rest : Bytes) :
    (a ++ b :: rest).takeWhile p = a ∧ (a ++ b :: rest).dropWhile p = b :: rest := by
  induction a with
  | nil => simp [stop]
  | cons x a ih =>
    simp only [List.all_cons, Bool.and_eq_true] at all
    simp [all.1, ih all.2]

theorem all_takeWhile (p : UInt8 → Bool) (a : Bytes) : (a.takeWhile p).all p := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    by_cases own : p x = true
    · simp only [List.takeWhile_cons, own, ite_true, List.all_cons, ih, Bool.and_self]
    · simp [own]

theorem head_dropWhile (p : UInt8 → Bool) (a : Bytes) : ¬(a.dropWhile p).head?.any p := by
  induction a with
  | nil => simp
  | cons x a ih =>
    by_cases own : p x = true
    · simpa [List.dropWhile_cons, own] using ih
    · simp [own]

/-! ## The request line -/

theorem requestLine_iff {line method target : Bytes} : requestLine line = some (method, target) ↔
    Token method ∧ Target target ∧ line = method ++ ascii " " ++ target ++ ascii " HTTP/1.1" := by
  constructor
  · intro is
    unfold requestLine at is
    split at is
    · rename_i b name rest before behind
      split at is
      · rename_i version
        simp only [Option.some.injEq, Prod.mk.injEq] at is
        obtain ⟨rfl, rfl⟩ := is
        have whole := List.takeWhile_append_dropWhile (p := tokenByte) (l := line)
        have path := List.takeWhile_append_dropWhile (p := targetByte) (l := rest)
        rw [before, behind] at whole
        rw [version] at path
        refine ⟨⟨by simp, before ▸ all_takeWhile _ _⟩, ⟨rfl, ?_⟩, ?_⟩
        · simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨by decide, all_takeWhile _ _⟩
        · rw [← whole]
          conv => lhs; rw [← path]
          simp [ascii]
      · simp at is
    · simp at is
  · rintro ⟨⟨some, token⟩, ⟨slash, path⟩, rfl⟩
    cases target with
    | nil => simp at slash
    | cons x path' =>
      simp only [List.head?_cons, Option.some.injEq] at slash
      subst slash
      simp only [List.all_cons, Bool.and_eq_true] at path
      have shape : method ++ ascii " " ++ 47 :: path' ++ ascii " HTTP/1.1" =
          method ++ 32 :: (47 :: (path' ++ 32 :: ascii "HTTP/1.1")) := by simp [ascii]
      have first := run_stops token (b := 32) (by decide) (47 :: (path' ++ 32 :: ascii "HTTP/1.1"))
      have second := run_stops path.2 (b := 32) (by decide) (ascii "HTTP/1.1")
      cases method with
      | nil => exact absurd rfl some
      | cons b name =>
        unfold requestLine
        rw [shape, first.1, first.2]
        simp only [second.1, second.2]
        rw [ite_eq_left (by simp [ascii])]

/-! ## A field line -/

theorem trim_split (text : Bytes) : ∃ before after, text = before ++ trim text ++ after ∧
    before.all blank ∧ after.all blank ∧ ¬(trim text).head?.any blank ∧
      ¬(trim text).getLast?.any blank := by
  have front := List.takeWhile_append_dropWhile (p := blank) (l := text)
  have back := List.takeWhile_append_dropWhile (p := blank)
    (l := (text.dropWhile blank).reverse)
  have back' : trim text ++ ((text.dropWhile blank).reverse.takeWhile blank).reverse =
      text.dropWhile blank := by
    have := congrArg List.reverse back
    rwa [List.reverse_append, List.reverse_reverse] at this
  refine ⟨text.takeWhile blank, ((text.dropWhile blank).reverse.takeWhile blank).reverse, ?_,
    all_takeWhile _ _, ?_, ?_, ?_⟩
  · rw [List.append_assoc, back', front]
  · rw [List.all_reverse]
    exact all_takeWhile _ _
  · have clean := head_dropWhile blank text
    intro own
    cases is : trim text with
    | nil => simp [is] at own
    | cons x tail =>
      rw [is] at own back'
      rw [← back'] at clean
      exact clean (by simpa using own)
  · have := head_dropWhile blank (text.dropWhile blank).reverse
    rw [trim, List.getLast?_reverse]
    exact this

theorem trim_of {before value after : Bytes} (front : before.all blank) (back : after.all blank)
    (first : ¬value.head?.any blank) (last : ¬value.getLast?.any blank) :
    trim (before ++ value ++ after) = value := by
  have strip : ∀ {a b : Bytes}, a.all blank → ¬b.head?.any blank →
      (a ++ b).dropWhile blank = b := by
    intro a b all stop
    induction a with
    | nil =>
      cases b with
      | nil => rfl
      | cons x b =>
        have : blank x = false := by simpa using stop
        simp [this]
    | cons x a ih =>
      simp only [List.all_cons, Bool.and_eq_true] at all
      simpa [all.1] using ih all.2
  cases value with
  | nil =>
    have : (before ++ [] ++ after).dropWhile blank = [] := by
      have := strip (a := before ++ after) (b := [])
        (by rw [List.all_append, front, back]; rfl) (by simp)
      simpa using this
    simp only [trim, this]
    rfl
  | cons x tail =>
    have one := strip (a := before) (b := x :: tail ++ after) front (by simpa using first)
    have two := strip (a := after.reverse) (b := (x :: tail).reverse)
      (by rw [List.all_reverse]; exact back) (by rw [List.head?_reverse]; exact last)
    rw [trim, List.append_assoc, one, List.reverse_append, two, List.reverse_reverse]

theorem blank_value {b : UInt8} (is : blank b) : valueByte b := by
  simp only [blank, Bool.or_eq_true, decide_eq_true_eq] at is
  rcases is with rfl | rfl <;> decide

theorem all_blank_value {a : Bytes} (all : a.all blank) : a.all valueByte := by
  rw [List.all_eq_true] at all ⊢
  exact fun b h => blank_value (all b h)

/-- The text of a field line without its end. -/
theorem fieldLine_iff {line : Bytes} {field : Field} : fieldLine line = some field ↔
    ∃ before after, Token field.name ∧ Value field.value ∧ before.all blank ∧ after.all blank ∧
      line = field.name ++ ascii ":" ++ before ++ field.value ++ after := by
  constructor
  · intro is
    unfold fieldLine at is
    split at is
    · rename_i b name rest before behind
      split at is
      · rename_i value
        simp only [Option.some.injEq] at is
        subst is
        have whole := List.takeWhile_append_dropWhile (p := tokenByte) (l := line)
        rw [before, behind] at whole
        obtain ⟨front, back, split, allFront, allBack, first, last⟩ := trim_split rest
        refine ⟨front, back, ⟨by simp, before ▸ all_takeWhile _ _⟩, ⟨?_, first, last⟩, allFront,
          allBack, ?_⟩
        · rw [split, List.all_append, List.all_append] at value
          simp only [Bool.and_eq_true] at value
          exact value.1.2
        · rw [← whole]
          conv => lhs; rw [split]
          simp [ascii]
      · simp at is
    · simp at is
  · rintro ⟨before, after, ⟨some, token⟩, ⟨value, first, last⟩, allFront, allBack, rfl⟩
    obtain ⟨name, own⟩ := field
    simp only at some token value first last ⊢
    have shape : name ++ ascii ":" ++ before ++ own ++ after =
        name ++ 58 :: (before ++ own ++ after) := by simp [ascii]
    have parts := run_stops token (b := 58) (by decide) (before ++ own ++ after)
    cases name with
    | nil => exact absurd rfl some
    | cons b name =>
      unfold fieldLine
      rw [shape, parts.1, parts.2]
      have fine : (before ++ own ++ after).all valueByte := by
        rw [List.all_append, List.all_append, all_blank_value allFront, value,
          all_blank_value allBack]
        rfl
      simp only [fine, ite_true, trim_of allFront allBack first last]

/-! ## The field lines + the whole head -/

theorem clean_all {p : UInt8 → Bool} {a : Bytes} (all : a.all p) (not : p 13 = false) :
    ∀ b ∈ a, b ≠ 13 := by
  rintro b h rfl
  rw [List.all_eq_true] at all
  exact Bool.false_ne_true (not.symm.trans (all _ h))

theorem clean_line {field : Field} {before after : Bytes} (token : Token field.name)
    (value : Value field.value) (front : before.all blank) (back : after.all blank) :
    ∀ b ∈ field.name ++ ascii ":" ++ before ++ field.value ++ after, b ≠ 13 := by
  intro b h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact clean_all token.2 (by decide) b h
  · have : b = 58 := by simpa [ascii] using h
    subst this
    decide
  · exact clean_all front (by decide) b h
  · exact clean_all value.1 (by decide) b h
  · exact clean_all back (by decide) b h

theorem lines_one {a : Bytes} (clean : ∀ b ∈ a, b ≠ 13) (rest : Bytes) :
    lines (a ++ crlf ++ rest) = a :: lines rest := by
  rw [lines_join, lines_content clean]
  rfl

theorem fieldLines_of {body : Bytes} {fields : List Field} (is : Lines body fields) :
    fieldLines (lines (body ++ crlf)) = some fields ∧
      ∃ full, lines (body ++ crlf) = full ++ [[], []] ∧ ∀ l ∈ full, l ≠ [] := by
  induction is with
  | none => exact ⟨rfl, [], rfl, by simp⟩
  | @more _ _ field _ line rest ih =>
    obtain ⟨_, before, after, token, value, front, back⟩ := line
    have clean := clean_line token value front back
    have some : field.name ++ ascii ":" ++ before ++ field.value ++ after ≠ [] := by
      simp [ascii]
    generalize shape : field.name ++ ascii ":" ++ before ++ field.value ++ after = text at *
    rw [List.append_assoc (text ++ crlf), lines_one clean]
    obtain ⟨read, full, shape', filled⟩ := ih
    refine ⟨?_, text :: full, by rw [shape', List.cons_append], ?_⟩
    · have own : fieldLine text = Option.some field :=
        fieldLine_iff.mpr ⟨before, after, token, value, front, back, shape.symm⟩
      rw [fieldLines, own, read]
      · rfl
      · intro is _
        exact some is
    · intro l h
      rcases List.mem_cons.mp h with rfl | h
      · exact some
      · exact filled l h

theorem fieldLines_back {all : List Bytes} {text : Bytes} {fields : List Field}
    (split : lines text = all) (is : fieldLines all = some fields) :
    ∃ body, text = body ++ crlf ∧ Lines body fields := by
  fun_induction fieldLines all generalizing text fields with
  | case1 =>
    simp only [Option.some.injEq] at is
    subst is
    rcases lines_back split with ⟨no, _⟩ | ⟨rest, rfl, behind⟩
    · simp at no
    · rcases lines_back behind with ⟨_, rfl⟩ | ⟨rest', _, no⟩
      · exact ⟨[], rfl, .none⟩
      · exact absurd no (lines_ne rest')
  | case2 => simp at is
  | case3 line rest other ih =>
    rcases lines_back split with ⟨rfl, _⟩ | ⟨tail, rfl, behind⟩
    · simp [fieldLines] at is
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at is
      obtain ⟨field, own, more, read, rfl⟩ := is
      obtain ⟨before, after, token, value, front, back, shape⟩ := fieldLine_iff.mp own
      obtain ⟨body, rfl, lines⟩ := ih behind read
      exact ⟨line ++ crlf ++ body, by simp, .more (shape ▸ .line field before after token value
        front back) lines⟩

/-! ## A first line, field lines, the empty line -/

def block (first body : Bytes) : Bytes := first ++ crlf ++ body ++ crlf

def First (line : Bytes) : Prop := line ≠ [] ∧ ∀ b ∈ line, b ≠ 13

/-- An empty line ends at this place. -/
def At (text : Bytes) (n : Nat) : Prop :=
  ∃ front back, text = front ++ crlf ++ crlf ++ back ∧ front.length + 4 = n

theorem block_split {first : Bytes} (line : First first) (body : Bytes) :
    lines (block first body) = first :: lines (body ++ crlf) := by
  rw [block, List.append_assoc (first ++ crlf), lines_one line.2]

/-- It has one line that is empty, its last. -/
theorem block_lines {first body : Bytes} {fields : List Field} (line : First first)
    (all : Lines body fields) :
    ∃ full, lines (block first body) = full ++ [[], []] ∧ ∀ l ∈ full, l ≠ [] := by
  obtain ⟨_, full, shape, filled⟩ := fieldLines_of all
  rw [block_split line, shape]
  refine ⟨_ :: full, List.cons_append.symm, ?_⟩
  intro l h
  rcases List.mem_cons.mp h with rfl | h
  · exact line.1
  · exact filled l h

theorem block_ends {first body : Bytes} {fields : List Field} (all : Lines body fields) :
    At (block first body) (block first body).length := by
  have last : body = [] ∨ ∃ front, body = front ++ crlf := by
    induction all with
    | none => exact .inl rfl
    | more line _ ih =>
      obtain ⟨field, before, after, token, value, front, back⟩ := line
      rcases ih with rfl | ⟨front, rfl⟩
      · exact .inr ⟨_, by rw [List.append_nil]⟩
      · exact .inr ⟨_, (List.append_assoc _ _ _).symm⟩
  have two : crlf.length = 2 := rfl
  rcases last with rfl | ⟨front, rfl⟩
  · refine ⟨first, [], by simp [block], ?_⟩
    simp only [block, List.length_append, List.length_nil]
    omega
  · refine ⟨first ++ crlf ++ front, [], by simp [block], ?_⟩
    simp only [block, List.length_append]
    omega

/-- No empty line ends inside, whatever comes behind. -/
theorem block_first {first body rest : Bytes} {fields : List Field} {n : Nat} (line : First first)
    (all : Lines body fields) (own : At (block first body ++ rest) n) :
    (block first body).length ≤ n := by
  obtain ⟨full, split, filled⟩ := block_lines line all
  generalize block first body = text at *
  obtain ⟨front, back, shape, size⟩ := own
  refine Nat.le_of_not_lt fun short => ?_
  have four : (front ++ crlf ++ crlf).length = n := by
    simp only [List.length_append]
    have : crlf.length = 2 := rfl
    omega
  obtain ⟨tail, rfl⟩ : ∃ tail, text = front ++ crlf ++ crlf ++ tail :=
    ⟨(text.drop n), by
      have := congrArg (List.take text.length) shape
      rw [List.take_left, List.take_append, List.take_of_length_le (by omega)] at this
      rw [this, List.drop_append_of_le_length (by omega), ← four, List.drop_length]
      simp⟩
  rw [List.append_assoc (front ++ crlf), lines_join] at split
  have second : lines (crlf ++ tail) = [] :: lines tail := rfl
  rw [second] at split
  have : lines tail = [[]] := by
    have := lines_ne front
    have := lines_ne tail
    rcases List.append_eq_append_iff.mp split with ⟨mid, left, right⟩ | ⟨mid, left, right⟩
    · cases mid with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, true_and] at right
        first | exact right | exact right.symm
      | cons x mid =>
        simp only [List.cons_append, List.cons.injEq] at right
        have : [] ∈ full := by rw [left, ← right.1]; simp
        exact absurd rfl (filled _ this)
    · cases mid with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, true_and] at right
        first | exact right | exact right.symm
      | cons x mid =>
        simp only [List.cons_append, List.cons.injEq] at right
        cases mid with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at right
          exact absurd right.2.2.symm (by simpa using ‹lines tail ≠ []›)
        | cons y mid =>
          have := congrArg List.length right.2
          simp at this
  rcases lines_back this with ⟨_, rfl⟩ | ⟨rest', _, no⟩
  · simp only [List.append_nil] at short
    omega
  · exact lines_ne rest' no

theorem lines_fields {body : Bytes} {fields fields' : List Field} (one : Lines body fields)
    (other : Lines body fields') : fields = fields' :=
  Option.some.inj ((fieldLines_of one).1.symm.trans (fieldLines_of other).1)

/-- A stream begins with one block at most. -/
theorem block_one {first first' body body' rest rest' : Bytes} {fields fields' : List Field}
    (line : First first) (line' : First first') (all : Lines body fields)
    (all' : Lines body' fields') (same : block first body ++ rest = block first' body' ++ rest') :
    first = first' ∧ fields = fields' ∧ rest = rest' := by
  have ends : ∀ {a b c : Bytes} {f : List Field}, Lines b f →
      At (block a b ++ c) (block a b).length := by
    intro a b c f all
    obtain ⟨front, back, is, size⟩ := block_ends (first := a) all
    exact ⟨front, back ++ c, by conv => lhs; rw [is]
                                simp, size⟩
  have less := block_first line all (same ▸ ends all')
  have more := block_first line' all' (same ▸ ends all)
  obtain ⟨whole, rfl⟩ := List.append_inj same (by omega)
  have split := (block_split line body).symm.trans
    ((congrArg lines whole).trans (block_split line' body'))
  simp only [List.cons.injEq] at split
  obtain ⟨rfl, _⟩ := split
  simp only [block, List.append_assoc, List.append_cancel_left_eq] at whole
  obtain rfl := List.append_cancel_right whole
  exact ⟨rfl, lines_fields all all', rfl⟩

/-! ## The whole head -/

theorem request_first {method target : Bytes} (token : Token method) (path : Target target) :
    First (method ++ ascii " " ++ target ++ ascii " HTTP/1.1") := by
  refine ⟨by simp [ascii], fun b h => ?_⟩
  simp only [List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact clean_all token.2 (by decide) b h
  · have : b = 32 := by simpa [ascii] using h
    subst this
    decide
  · exact clean_all path.2 (by decide) b h
  · exact clean_all (p := fun b => b != 13) (by decide) (by decide) b h

theorem headOf_iff {text : Bytes} {head : Head} : headOf text = some head ↔ Spells text head := by
  constructor
  · intro is
    unfold headOf at is
    split at is
    · rename_i first rest split
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.exists] at is
      obtain ⟨method, target, own, fields, read, rfl⟩ := is
      obtain ⟨token, path, rfl⟩ := requestLine_iff.mp own
      rcases lines_back split with ⟨rfl, _⟩ | ⟨tail, rfl, behind⟩
      · simp [fieldLines] at read
      · obtain ⟨body, rfl, lines⟩ := fieldLines_back behind read
        have := Spells.spells ⟨method, target, fields⟩ body token path lines
        simpa using this
    · simp at is
  · rintro ⟨head, body, token, path, all⟩
    have split := block_split (request_first token path) body
    rw [block] at split
    rw [headOf, split]
    simp only [requestLine_iff.mpr ⟨token, path, rfl⟩, (fieldLines_of all).1]
    rfl

theorem spells_one {text : Bytes} {a b : Head} (one : Spells text a) (other : Spells text b) :
    a = b :=
  Option.some.inj ((headOf_iff.mpr one).symm.trans (headOf_iff.mpr other))

theorem spells_ends {text : Bytes} {head : Head} (is : Spells text head) : At text text.length := by
  obtain ⟨head, body, _, _, all⟩ := is
  exact block_ends all

/-- No empty line ends inside a head, whatever comes behind it. -/
theorem spells_first {text rest : Bytes} {head : Head} {n : Nat} (is : Spells text head)
    (own : At (text ++ rest) n) : text.length ≤ n := by
  obtain ⟨head, body, token, path, all⟩ := is
  exact block_first (request_first token path) all own

end FvapiProof.Http
