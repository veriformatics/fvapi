import FvapiSpec.Client

/-! The text that goes to curl = B2's list, read as curl reads it. -/
namespace FvapiProof.Client

open Fvapi.Client FvapiSpec.Client

/-- What an option's name is made of. -/
def inName (c : Char) : Bool := c.isLower || c.isDigit || c == '-' || c == '.'

def named : List Char → Bool
  | [] => false
  | first :: rest => first.isLower && (first :: rest).all inName

theorem inName_apart {c : Char} (inside : inName c = true) :
    c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '=' ∧ c ≠ ':' ∧ c ≠ '\n' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert inside <;> decide

theorem lower_apart {c : Char} (lower : c.isLower = true) : c ≠ '#' ∧ c ≠ '-' := by
  refine ⟨?_, ?_⟩ <;> rintro rfl <;> revert lower <;> decide

/-- What stands in a line: a space up to a tilde. -/
def Printed (c : Char) : Prop := 32 ≤ c.toNat ∧ c.toNat < 127

theorem inName_printed {c : Char} (inside : inName c = true) : Printed c := by
  simp only [inName, Char.isLower, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at inside
  rcases inside with ((⟨least, most⟩ | ⟨least, most⟩) | rfl) | rfl
  · exact ⟨Nat.le_trans (by decide) (UInt32.le_iff_toNat_le.mp least),
      Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp most) (by decide)⟩
  · exact ⟨Nat.le_trans (by decide) (UInt32.le_iff_toNat_le.mp least),
      Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp most) (by decide)⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩

theorem named_all {name : List Char} (fine : named name = true) : ∀ c ∈ name, inName c = true := by
  cases name with
  | nil => cases fine
  | cons first rest =>
    simp only [named, Bool.and_eq_true] at fine
    exact List.all_eq_true.mp fine.2

theorem inName_ends {c : Char} (inside : inName c = true) : ends false c = false := by
  obtain ⟨h1, h2, h3, h4, -⟩ := inName_apart inside
  simp [ends, blank, h1, h2, h3, h4]

theorem quoted_plain {value : List Char} (plain : ∀ c ∈ value, c ≠ '"' ∧ c ≠ '\\') :
    quoted (value ++ ['"']) = value := by
  induction value with
  | nil => rfl
  | cons c rest more =>
    obtain ⟨h1, h2⟩ := plain c (by simp)
    have rest' := more fun d inside => plain d (by simp [inside])
    rw [List.cons_append, quoted.eq_def]
    split
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · rename_i same
      cases same
      rw [rest']

theorem option_named {name : List Char} (fine : named name = true) (tail : List Char)
    (behind : ∀ c, tail.head? = some c → ends false c = true) :
    option (name ++ tail) = some (String.ofList name, valued (tail.dropWhile (ends false))) := by
  cases name with
  | nil => cases fine
  | cons first rest =>
    simp only [named, Bool.and_eq_true] at fine
    obtain ⟨lower, inside⟩ := fine
    have inside' : ∀ c ∈ first :: rest, inName c = true := List.all_eq_true.mp inside
    obtain ⟨noHash, noDash⟩ := lower_apart lower
    have first' := inName_ends (inside' first (by simp))
    have noBlank : blank first = false := by
      simp only [ends, Bool.or_eq_false_iff] at first'
      exact first'.1
    have start : (first :: rest ++ tail).dropWhile blank = first :: rest ++ tail := by
      simp [noBlank]
    have dash : decide ((first :: rest ++ tail).head? = some '-') = false := by simp [noDash]
    have take : (first :: rest ++ tail).takeWhile (!ends false ·) = first :: rest := by
      rw [List.takeWhile_append_of_pos fun c h => by simp [inName_ends (inside' c h)]]
      cases tail with
      | nil => simp
      | cons c more => simp [behind c rfl]
    have drop : (first :: rest ++ tail).dropWhile (!ends false ·) = tail := by
      rw [List.dropWhile_append_of_pos fun c h => by simp [inName_ends (inside' c h)]]
      cases tail with
      | nil => simp
      | cons c more => simp [behind c rfl]
    simp only [option, start, dash, take, drop]
    simp [noHash]

theorem option_bare {name : List Char} (fine : named name = true) :
    option name = some (String.ofList name, none) := by
  have := option_named fine [] (by simp)
  simpa [valued] using this

theorem option_value {name value : List Char} (fine : named name = true)
    (plain : ∀ c ∈ value, c ≠ '"' ∧ c ≠ '\\') :
    option (name ++ ' ' :: '=' :: ' ' :: '"' :: (value ++ ['"'])) =
      some (String.ofList name, some (String.ofList value)) := by
  rw [option_named fine _ (by simp [ends, blank])]
  have : (' ' :: '=' :: ' ' :: '"' :: (value ++ ['"'])).dropWhile (ends false) =
      '"' :: (value ++ ['"']) := by simp [ends, blank]
  rw [this]
  simp [valued, quoted_plain plain]

/-- What one option looks like without its line's end. -/
def shape : Curl.Option' → List Char
  | (name, none) => name.toList
  | (name, some value) => name.toList ++ ' ' :: '=' :: ' ' :: '"' :: (value.toList ++ ['"'])

theorem line_shape (one : Curl.Option') : (Curl.line one).toList = shape one ++ ['\n'] := by
  obtain ⟨name, value⟩ := one
  cases value <;> simp [Curl.line, shape]

theorem plain_apart {value : String} (plain : Curl.plain value = true) :
    ∀ c ∈ value.toList, c ≠ '"' ∧ c ≠ '\\' ∧ c ≠ '\n' := by
  intro c inside
  have := List.all_eq_true.mp plain c inside
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this
  refine ⟨this.1.2, this.2, ?_⟩
  rintro rfl
  exact absurd this.1.1.1 (by decide)

theorem option_shape {one : Curl.Option'} (name : named one.1.toList = true)
    (plain : one.2.all Curl.plain = true) : option (shape one) = some one := by
  obtain ⟨text, value⟩ := one
  cases value with
  | none => simpa [shape] using option_bare name
  | some value =>
    have fine : ∀ c ∈ value.toList, c ≠ '"' ∧ c ≠ '\\' := fun c inside =>
      let ⟨one, two, _⟩ := plain_apart (by simpa using plain) c inside
      ⟨one, two⟩
    simpa [shape] using option_value name fine

theorem shape_line {one : Curl.Option'} (name : named one.1.toList = true)
    (plain : one.2.all Curl.plain = true) : '\n' ∉ shape one := by
  obtain ⟨text, value⟩ := one
  have inside : ∀ c ∈ text.toList, c ≠ '\n' :=
    fun c h => (inName_apart (named_all name c h)).2.2.2.2
  cases value with
  | none => exact fun h => inside _ h rfl
  | some value =>
    have fine := plain_apart (value := value) (by simpa using plain)
    intro h
    simp only [shape, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h
    · exact inside _ h rfl
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact (fine _ h).2.2 rfl
    · exact absurd h (by decide)

theorem shape_printed {one : Curl.Option'} (name : named one.1.toList = true)
    (plain : one.2.all Curl.plain = true) : ∀ c ∈ shape one, Printed c := by
  obtain ⟨text, value⟩ := one
  have inside : ∀ c ∈ text.toList, Printed c := fun c h => inName_printed (named_all name c h)
  cases value with
  | none => exact inside
  | some value =>
    have fine : ∀ c ∈ value.toList, Printed c := fun c h => by
      have := List.all_eq_true.mp (show Curl.plain value = true by simpa using plain) c h
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this
      exact this.1.1
    intro c h
    simp only [shape, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h
    · exact inside _ h
    · exact h ▸ ⟨by decide, by decide⟩
    · exact h ▸ ⟨by decide, by decide⟩
    · exact h ▸ ⟨by decide, by decide⟩
    · exact h ▸ ⟨by decide, by decide⟩
    · exact fine _ h
    · exact h ▸ ⟨by decide, by decide⟩

theorem clear_join {all : List Curl.Option'}
    (fine : ∀ one ∈ all, named one.1.toList = true ∧ one.2.all Curl.plain = true) :
    Clear (String.join (all.map Curl.line)) := by
  intro c inside
  rw [String.toList_join, List.flatMap_map] at inside
  obtain ⟨one, member, there⟩ := List.mem_flatMap.mp inside
  rw [line_shape] at there
  rcases List.mem_append.mp there with there | there
  · exact .inr (shape_printed (fine one member).1 (fine one member).2 c there)
  · exact .inl (List.mem_singleton.mp there)

theorem configuration_join {all : List Curl.Option'}
    (fine : ∀ one ∈ all, named one.1.toList = true ∧ one.2.all Curl.plain = true) :
    configuration (String.join (all.map Curl.line)) = all := by
  rw [configuration, String.toList_join, List.flatMap_map]
  induction all with
  | nil => rfl
  | cons one rest more =>
    obtain ⟨name, plain⟩ := fine one (by simp)
    rw [List.flatMap_cons, line_shape, List.append_assoc, List.singleton_append,
      List.splitOn_append_cons_self_of_not_mem (shape_line name plain),
      List.filterMap_cons_some (option_shape name plain),
      more fun other inside => fine other (by simp [inside])]

/-! ## The list itself -/

theorem told_options (service : Service) (request : Request) :
    told service request = Curl.options service request := by
  obtain ⟨⟨text, secure⟩, key, authority⟩ := service
  cases secure <;> cases authority <;> simp [told, Curl.options]

def optionNames : List String :=
  ["url", "proto", "http1.1", "noproxy", "tlsv1.2", "cacert", "capath", "header", "data-binary",
    "user-agent", "connect-timeout", "max-time", "speed-limit", "speed-time", "max-filesize",
    "output", "write-out", "silent", "show-error", "globoff"]

theorem names_named : ∀ name ∈ optionNames, named name.toList = true := by decide

theorem options_names (service : Service) (request : Request) :
    ∀ one ∈ Curl.options service request, one.1 ∈ optionNames := by
  obtain ⟨⟨text, secure⟩, key, authority⟩ := service
  obtain ⟨route, path, body, most⟩ := request
  cases secure <;> cases authority <;> cases body <;> simp [Curl.options, optionNames]

/-- What goes to curl for a request is that request. -/
theorem sent_sends {service : Service} {request : Request} {run : Sent}
    (sent : Curl.sent service request = some run) : Sends service request run := by
  rw [Curl.sent] at sent
  split at sent
  · rename_i plain
    cases Option.some.inj sent
    have fine : ∀ one ∈ Curl.options service request,
        named one.1.toList = true ∧ one.2.all Curl.plain = true := fun one inside =>
      ⟨names_named _ (options_names service request one inside),
        List.all_eq_true.mp plain one inside⟩
    refine ⟨⟨_, rfl, clear_join fine, ?_⟩, rfl, rfl, rfl⟩
    rw [configuration_join fine, told_options]
  · cases sent

end FvapiProof.Client
