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

/-- What the client writes is what all releases of curl read alike. -/
theorem lined_join {all : List Curl.Option'}
    (fine : ∀ one ∈ all, named one.1.toList = true ∧ one.2.all Curl.plain = true) :
    Lined (String.join (all.map Curl.line)) := by
  refine ⟨all.map fun one => (one.1.toList, one.2.map String.toList), ?_, fun line inside => ?_⟩
  · rw [String.toList_join, List.flatMap_map, List.flatMap_map]
    refine congrArg (List.flatMap · all) (funext fun one => ?_)
    rw [line_shape]
    obtain ⟨name, value⟩ := one
    cases value <;> simp [shape]
  · obtain ⟨one, member, rfl⟩ := List.mem_map.mp inside
    obtain ⟨name, plain⟩ := fine one member
    refine ⟨?_, fun c there => ?_, fun value is c there => ?_⟩
    · cases text : one.1.toList with
      | nil =>
        rw [text] at name
        cases name
      | cons first rest =>
        rw [text] at name
        simp only [named, Bool.and_eq_true] at name
        exact ⟨first, rest, rfl, name.1⟩
    · simpa [inName, or_assoc] using named_all name c there
    · obtain ⟨text, same, rfl⟩ := Option.map_eq_some_iff.mp is
      rw [same] at plain
      have := List.all_eq_true.mp (show Curl.plain text = true from plain) c there
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩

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
  have media : Curl.media request.route =
      if request.route = .check then "application/octet-stream" else "application/json" := by
    cases request.route <;> rfl
  cases secure <;> cases authority <;> simp [told, Curl.options, media]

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
    refine ⟨⟨_, rfl, lined_join fine, ?_⟩, rfl, rfl, rfl⟩
    rw [configuration_join fine, told_options]
  · cases sent

end FvapiProof.Client
