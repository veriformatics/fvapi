import FvapiProof.Client.Command
import FvapiProof.Client.Objects
import FvapiProof.Profile

/-! What the caller's variables + files say (contract U9 A). -/
namespace FvapiProof.Client

open Fvapi.Bundle (Bytes)
open Fvapi.Client FvapiSpec.Client

variable {hash : Bytes → String} {args : List String} {now : Log}

/-! ## An address -/

theorem inside_iff (c : Char) : (Origin.hexadecimal c || c == ':' || c == '.') = true →
    c ∈ "0123456789abcdefABCDEF:.".toList := by
  intro inside
  have cases_ : c.toNat < 128 := by
    simp only [Origin.hexadecimal, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at inside
    rcases inside with ((((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩)) | rfl) | rfl
    · exact Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp h) (by decide)
    · exact Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp h) (by decide)
    · exact Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp h) (by decide)
    · decide
    · decide
  have all : ∀ n : Fin 128, (Origin.hexadecimal (Char.ofNat n) || Char.ofNat n == ':' ||
      Char.ofNat n == '.') = true → Char.ofNat n ∈ "0123456789abcdefABCDEF:.".toList := by decide
  have same : Char.ofNat c.toNat = c := Char.ofNat_toNat c
  have one := all ⟨c.toNat, cases_⟩
  simp only [same] at one
  exact one inside

theorem host_fine {host : List Char} (fine : Origin.hostFine host = true) : Host host := by
  rw [Origin.hostFine.eq_def] at fine
  split at fine
  · rename_i rest
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at fine
    obtain ⟨⟨⟨last, least⟩, most⟩, all⟩ := fine
    refine .inr ⟨rest.dropLast, ?_, least, most, fun c inside => inside_iff c (all c inside)⟩
    obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
    simp
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq] at fine
    exact .inl ⟨fine.1.1, fine.1.2, fun c inside => or_assoc.mp (fine.2 c inside)⟩

theorem split_host (text : List Char) :
    (Origin.splitHost text).1 ++ (Origin.splitHost text).2 = text := by
  rw [Origin.splitHost.eq_def]
  split
  · rw [List.append_assoc, List.take_append_drop, List.takeWhile_append_dropWhile]
  · exact List.takeWhile_append_dropWhile

theorem port_fine {port : List Char} (fine : Origin.portFine port = true) :
    port = [] ∨ ∃ number, 1 ≤ number ∧ number ≤ 65535 ∧
      port = ':' :: (toString number).toList := by
  rw [Origin.portFine.eq_def] at fine
  split at fine
  · exact .inl rfl
  · rename_i digits
    obtain ⟨number, same⟩ := Option.isSome_iff_exists.mp fine
    obtain ⟨least, most, text⟩ := number_says same
    exact .inr ⟨number, least, most, by rw [← text, String.toList_ofList]⟩
  · cases fine

theorem slash_off (chars : List Char) : ∃ slash ∈ ["", "/"],
    chars = (if chars.getLast? == some '/' then chars.dropLast else chars) ++ slash.toList := by
  split
  · rename_i last
    obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp (beq_iff_eq.mp last)
    exact ⟨"/", by simp, by simp⟩
  · exact ⟨"", by simp, by simp⟩

theorem origin_read {text : String} {origin : Origin} (same : Origin.read text = some origin) :
    Address origin.text origin.secure ∧ ∃ slash ∈ ["", "/"], text = origin.text ++ slash := by
  rw [Origin.read] at same
  obtain ⟨slash, member, whole⟩ := slash_off text.toList
  dsimp only at same
  generalize (if text.toList.getLast? == some '/' then text.toList.dropLast else text.toList) =
    chars at same whole
  generalize there : chars.drop (if "https://".toList.isPrefixOf chars = true then 8 else 7) =
    rest at same
  split at same
  · rename_i fine
    cases same
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at fine
    obtain ⟨⟨host, port⟩, safe⟩ := fine
    refine ⟨⟨_, _, ?_, host_fine host, fun open_ => ?_, port_fine port⟩, slash, member, ?_⟩
    · rw [String.toList_ofList, List.append_assoc, split_host, ← there]
      cases secure : "https://".toList.isPrefixOf chars with
      | true =>
        obtain ⟨behind, rfl⟩ := List.isPrefixOf_iff_prefix.mp secure
        simp
      | false =>
        rcases safe with safe | ⟨plain, -⟩
        · rw [secure] at safe
          cases safe
        · obtain ⟨behind, rfl⟩ := List.isPrefixOf_iff_prefix.mp plain
          simp
    · rcases safe with safe | ⟨-, loop⟩
      · rw [safe] at open_
        cases open_
      · exact loop
    · rw [← String.toList_inj, String.toList_append, String.toList_ofList]
      exact whole
  · cases same

/-! ## A key -/

theorem hex_digit {c : Char} (fine : (c.isDigit || ('a' ≤ c && c ≤ 'f')) = true) :
    c ∈ "0123456789abcdef".toList := by
  have small : c.toNat < 128 := by
    simp only [Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at fine
    rcases fine with ⟨_, h⟩ | ⟨_, h⟩
    · exact Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp h) (by decide)
    · exact Nat.lt_of_le_of_lt (UInt32.le_iff_toNat_le.mp h) (by decide)
  have all : ∀ n : Fin 128, ((Char.ofNat n).isDigit || ('a' ≤ Char.ofNat n && Char.ofNat n ≤ 'f')) =
      true → Char.ofNat n ∈ "0123456789abcdef".toList := by decide
  have one := all ⟨c.toNat, small⟩
  simp only [Char.ofNat_toNat] at one
  exact one fine

theorem key_fine {text : String} (fine : keyFine text = true) : Key text := by
  rw [keyFine] at fine
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at fine
  obtain ⟨⟨⟨⟨length, front⟩, id⟩, line⟩, secret⟩ := fine
  have behind : (text.toList.drop 6).drop 12 = text.toList.drop 18 := List.drop_drop
  have last : (text.toList.drop 18).drop 1 = text.toList.drop 19 := List.drop_drop
  refine ⟨(text.toList.drop 6).take 12, text.toList.drop 19, ?_, ?_, ?_, fun c inside => ?_⟩
  · change text.toList = "fvapi_".toList ++ _ ++ (['_'] ++ _)
    rw [← front, ← line, ← last, List.take_append_drop, List.append_assoc, ← behind,
      List.take_append_drop, List.take_append_drop]
  · rw [List.length_take, List.length_drop, length]
    rfl
  · rw [List.length_drop, length]
  · rcases List.mem_append.mp inside with inside | inside
    · exact hex_digit (id c inside)
    · exact hex_digit (secret c inside)

/-! ## Files -/

theorem line_words {bytes : Bytes} {text : String} (same : Settings.line bytes = some text) :
    Filed bytes text := by
  rw [Settings.line] at same
  have same := FvapiProof.Bundle.utf8_same same
  split at same
  · rename_i last
    rw [← Array.getLast?_toList] at last
    obtain ⟨front, whole⟩ := List.getLast?_eq_some_iff.mp (beq_iff_eq.mp last)
    refine .inr ?_
    have := congrArg FvapiProof.Bundle.oct same
    rw [FvapiProof.Bundle.oct_extract, List.drop_zero, Nat.sub_zero,
      ← FvapiProof.Bundle.oct_length] at this
    change bytes.data.toList = FvapiProof.Bundle.oct _ ++ _
    rw [this, FvapiProof.Bundle.oct, whole]
    simp
  · rw [← same]
    exact .inl rfl

theorem none_of {α : Type} {found : Option α} (nothing : ∀ one, found = some one → False) :
    found = none := by
  cases found with
  | none => rfl
  | some one => exact (nothing one rfl).elim

theorem below_folder (variables : Variables) (base inHome : String) :
    Settings.below variables base inHome = folder variables base inHome := by
  rw [Settings.below, folder]
  cases variables.lookup base with
  | none => rfl
  | some path =>
    cases absolute : path.startsWith "/" <;>
      simp [absolute, Settings.below.home, Option.filter_some]

/-- Where a file is looked for: where he says, else with the settings. -/
def spot (variables : Variables) (asked : Option (String × String)) (name : String) :
    Option String :=
  asked.map (·.2) <|>
    (folder variables "XDG_CONFIG_HOME" "/.config/fvapi").map (· ++ "/" ++ name)

theorem spot_variable (variables : Variables) (setting name : String) :
    spot variables (Settings.ofVariable variables setting) name = place variables setting name := by
  rw [spot, place, Settings.ofVariable, Option.map_map]
  cases variables.lookup setting <;> rfl

theorem spot_unset {variables : Variables} {setting : String} (name : String)
    (unset : variables.lookup setting = none) :
    spot variables none name = place variables setting name := by
  rw [spot, place, unset]
  rfl

/-- What lies there. -/
def Lying (log : Log) (variables : Variables) (asked : Option (String × String)) (name : String) :
    Option (String × Bytes) → Prop
  | some (path, bytes) => spot variables asked name = some path ∧ ⟨.text path, .bytes bytes⟩ ∈ log
  | none => asked = none ∧ ∀ path, spot variables asked name = some path →
      ⟨.text path, .missing⟩ ∈ log

variable {P : Ask → Prop}

theorem file_does (variables : Variables) (asked : Option (String × String)) (name : String)
    (read_ : ∀ path, spot variables asked name = some path → P (.text path)) :
    Does P (Settings.file variables asked name) fun log found =>
      Lying log variables asked name found := by
  refine .of_goes fun start => ?_
  rw [Settings.file.eq_def]
  split
  · rename_i who path
    refine goes_put (read_ path rfl) .refl fun text grown => ?_
    split
    · exact goes_pure grown ⟨rfl, last_mem⟩
    · exact goes_stop grown trivial
    · exact goes_stop grown trivial
  · rw [below_folder]
    split
    · rename_i below same
      have here : spot variables none name = some (below ++ "/" ++ name) := by
        rw [spot, same]
        rfl
      refine goes_put (read_ _ here) .refl fun text grown => ?_
      split
      · exact goes_pure grown ⟨here, last_mem⟩
      · refine goes_pure grown ⟨rfl, fun path is => ?_⟩
        cases here.symm.trans is
        exact last_mem
      · exact goes_stop grown trivial
    · rename_i nowhere
      refine goes_pure .refl ⟨rfl, fun path is => ?_⟩
      rw [spot, none_of nowhere] at is
      cases is

theorem Lying.holds {log : Log} {variables : Variables} {setting name : String}
    {found : Option (String × Bytes)}
    (lying : Lying log variables (Settings.ofVariable variables setting) name found) :
    Holds log variables setting name (found.map (·.2)) := by
  cases found with
  | none =>
    obtain ⟨unset, missing⟩ := lying
    refine ⟨Option.map_eq_none_iff.mp unset, fun path there => missing path ?_⟩
    rwa [spot_variable]
  | some pair =>
    obtain ⟨there, member⟩ := lying
    exact ⟨pair.1, by rwa [spot_variable] at there, member⟩

/-! ## The parts of the settings -/

/-- The text of the address, as his variable or his file has it. -/
def Named (log : Log) (variables : Variables) (text : String) : Prop :=
  match variables.lookup "FVAPI_URL" with
  | some said => said = text
  | none => ∃ bytes, Holds log variables "FVAPI_URL" "url" (some bytes) ∧ Filed bytes text

theorem address_does (variables : Variables) (read_ : variables.lookup "FVAPI_URL" = none →
    ∀ path, place variables "FVAPI_URL" "url" = some path → P (.text path)) :
    Does P (Settings.address variables) fun log found => ∀ place text, found = some (place, text) →
      Named log variables text ∨ text = "" := by
  refine .of_goes fun start => ?_
  rw [Settings.address]
  split
  · rename_i text same
    refine goes_pure .refl fun place other is => ?_
    cases is
    refine .inl ?_
    rw [Named, same]
  · rename_i unset
    have unset : variables.lookup "FVAPI_URL" = none := none_of unset
    refine goes_bind (file_does variables none "url" fun path there =>
      read_ unset path (spot_unset "url" unset ▸ there)) .refl fun log found _ grown lying => ?_
    split
    · rename_i path bytes
      refine goes_pure grown fun place text is => ?_
      cases is
      cases said : Settings.line bytes with
      | none => exact .inr rfl
      | some text =>
        refine .inl ?_
        rw [Named, unset]
        exact ⟨bytes, ⟨path, spot_unset "url" unset ▸ lying.1, lying.2⟩, line_words said⟩
    · exact goes_pure grown fun _ _ is => by cases is

theorem findOrigin_does (variables : Variables) (read_ : variables.lookup "FVAPI_URL" = none →
    ∀ path, place variables "FVAPI_URL" "url" = some path → P (.text path)) :
    Does P (Settings.findOrigin variables) fun log found => ∀ origin, found = .ok origin →
      Address origin.text origin.secure ∧
        ∃ slash ∈ ["", "/"], Named log variables (origin.text ++ slash) := by
  refine .of_goes fun start => ?_
  rw [Settings.findOrigin]
  refine goes_bind (address_does variables read_) .refl fun log found _ grown holds => ?_
  split
  · exact goes_pure grown fun _ is => by cases is
  · rename_i place text
    split
    · exact goes_stop grown trivial
    · rename_i origin same
      refine goes_pure grown fun other is => ?_
      cases is
      obtain ⟨fine, slash, member, whole⟩ := origin_read same
      refine ⟨fine, slash, member, ?_⟩
      rcases holds place text rfl with there | empty
      · exact whole ▸ there
      · subst empty
        have none_ : Origin.read "" = none := by decide
        rw [none_] at same
        cases same

theorem findKey_does (variables : Variables)
    (read_ : ∀ path, place variables "FVAPI_KEY_FILE" "key" = some path → P (.text path)) :
    Does P (Settings.findKey variables) fun log found => ∀ key, found = .ok key →
      Key key ∧ ∃ bytes, Holds log variables "FVAPI_KEY_FILE" "key" (some bytes) ∧
        Filed bytes key := by
  refine .of_goes fun start => ?_
  rw [Settings.findKey]
  refine goes_bind (file_does variables _ _ fun path there =>
    read_ path (spot_variable .. ▸ there)) .refl fun log found _ grown lying => ?_
  split
  · exact goes_pure grown fun _ is => by cases is
  · rename_i path bytes
    split
    · exact goes_stop grown trivial
    · rename_i key same
      refine goes_pure grown fun other is => ?_
      cases is
      obtain ⟨text, fine⟩ := Option.filter_eq_some_iff.mp same
      exact ⟨key_fine fine, bytes, lying.holds, line_words text⟩

theorem findAuthority_does (variables : Variables)
    (read_ : ∀ path, place variables "FVAPI_CA" "ca.pem" = some path → P (.text path)) :
    Does P (Settings.findAuthority variables) fun log found =>
      Holds log variables "FVAPI_CA" "ca.pem" found := by
  refine .of_goes fun start => ?_
  rw [Settings.findAuthority]
  refine goes_bind (file_does variables _ _ fun path there =>
    read_ path (spot_variable .. ▸ there)) .refl fun log found _ grown lying => ?_
  split
  · exact goes_pure grown lying.holds
  · split
    · exact goes_stop grown trivial
    · exact goes_pure grown lying.holds

theorem findJobs_does (variables : Variables) :
    Does P (Settings.findJobs variables) fun _ _ => True := by
  rw [Settings.findJobs]
  split
  · exact .pure fun _ => trivial
  · split
    · exact .stop trivial
    · exact .pure fun _ => trivial

/-- The installation that he names, if he names one. -/
def Lean_ (log : Log) (variables : Variables) : Option String → Prop
  | some release => ∃ path, variables.lookup "FVAPI_LEAN_SYSROOT" = some path ∧
      ⟨.release (some path), .ok release⟩ ∈ log
  | none => variables.lookup "FVAPI_LEAN_SYSROOT" = none

theorem findRelease_does (variables : Variables)
    (ask_ : ∀ path, variables.lookup "FVAPI_LEAN_SYSROOT" = some path → P (.release (some path))) :
    Does P (Settings.findRelease variables) fun log release => Lean_ log variables release := by
  refine .of_goes fun start => ?_
  rw [Settings.findRelease]
  split
  · rename_i unset
    exact goes_pure .refl unset
  · rename_i path same
    refine goes_put (ask_ path same) .refl fun answer grown => ?_
    split
    · exact goes_pure grown ⟨path, same, last_mem⟩
    · exact goes_stop grown trivial

/-! ## The profile -/

theorem service_caller {kernels : List Fvapi.Verify.KernelId}
    (fine : FvapiSpec.Profile.RunSetOk .service kernels) :
    FvapiSpec.Profile.RunSetOk .caller kernels :=
  ⟨fine.1, fine.2 _, .nanoda, fine.2 _, trivial⟩

/-- `Chosen`, by the option's own value + with the variables at hand. -/
def Held (hash : Bytes → String) (log : Log) (variables : Variables) (option : Option String)
    (profile : Fvapi.Verify.Profile) : Prop :=
  match option with
  | some path => ∃ bytes, ⟨.text path, .bytes bytes⟩ ∈ log ∧
      Settings.readProfile hash .caller bytes = .ok profile
  | none => ∃ file, Holds log variables "FVAPI_PROFILE" "profile.json" file ∧ (match file with
      | some bytes => Settings.readProfile hash .caller bytes
      | none => Settings.readProfile hash .service Settings.builtProfile.toUTF8) = .ok profile

theorem Held.chosen {log : Log} {variables : Variables} {said : Options}
    {profile : Fvapi.Verify.Profile}
    (held : Held hash log variables (said.lookup "--profile") profile)
    (there : ⟨.environment, variables⟩ ∈ log) : Chosen hash log said profile := by
  rw [Chosen]
  cases option : said.lookup "--profile" with
  | none =>
    rw [option] at held
    obtain ⟨file, holds, same⟩ := held
    exact ⟨variables, file, there, holds, same⟩
  | some path => rwa [option] at held

theorem Held.mono {first second : Log} {variables : Variables} {option : Option String}
    {profile : Fvapi.Verify.Profile} (held : Held hash first variables option profile)
    (inside : first ⊆ second) : Held hash second variables option profile := by
  cases option with
  | none =>
    obtain ⟨file, holds, same⟩ := held
    exact ⟨file, Holds.mono holds inside, same⟩
  | some path =>
    obtain ⟨bytes, there, same⟩ := held
    exact ⟨bytes, inside there, same⟩

theorem check_runs {scope : Fvapi.Verify.Scope} {value : Fvapi.Json.Value}
    {profile : Fvapi.Verify.Profile}
    (same : Fvapi.Verify.checkProfile hash scope value = .ok profile) :
    FvapiSpec.Profile.RunSetOk scope (profile.kernels.map (·.id)) := by
  simp only [Fvapi.Verify.checkProfile, bind, Except.bind] at same
  split at same
  · cases same
  · split at same
    · rename_i fine
      cases same
      exact (FvapiProof.Profile.run_set_exact _ _).mp fine
    · cases same

theorem readProfile_runs {scope : Fvapi.Verify.Scope} {bytes : Bytes}
    {profile : Fvapi.Verify.Profile} (same : Settings.readProfile hash scope bytes = .ok profile) :
    FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)) := by
  rw [Settings.readProfile] at same
  split at same
  · cases same
  · split at same
    · cases same
    · rename_i read_
      cases same
      cases scope with
      | service => exact service_caller (check_runs read_)
      | caller => exact check_runs read_

/-- The option's file goes before the variable's. -/
def profileSpot (variables : Variables) (option : Option String) : Option (String × String) :=
  option.map (fun path => ("--profile", path)) <|> Settings.ofVariable variables "FVAPI_PROFILE"

theorem findProfile_does (variables : Variables) (option : Option String)
    (named : ∀ path, option = some path → P (.text path))
    (read_ : ∀ path, place variables "FVAPI_PROFILE" "profile.json" = some path → P (.text path)) :
    Does P (Settings.findProfile hash variables option) fun log profile =>
      Held hash log variables option profile ∧
        FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)) := by
  refine .of_goes fun start => ?_
  rw [Settings.findProfile]
  -- The text of the profile stays out of the kernel's way.
  obtain ⟨own, same⟩ : ∃ own,
      Settings.readProfile hash .service Settings.builtProfile.toUTF8 = own := ⟨_, rfl⟩
  have held : ∀ log profile, Holds log variables "FVAPI_PROFILE" "profile.json" none →
      own = .ok profile → Held hash log variables none profile := by
    rintro log profile holds rfl
    exact ⟨none, holds, same⟩
  have runs : ∀ profile, own = .ok profile →
      FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)) := by
    rintro profile rfl
    exact readProfile_runs same
  rw [same]
  clear same
  change Goes P start (Settings.file variables (profileSpot variables option) "profile.json" >>= _)
    start _
  refine goes_bind (file_does variables _ _ fun path there => ?_) .refl
    fun log found _ grown lying => ?_
  · cases option with
    | none => exact read_ path (spot_variable .. ▸ there)
    | some file => exact named path there
  · cases option with
    | none =>
      have holds := Lying.holds (setting := "FVAPI_PROFILE") lying
      split
      · split
        · exact goes_stop grown trivial
        · exact goes_pure grown ⟨held _ _ holds rfl, runs _ rfl⟩
      · split
        · exact goes_stop grown trivial
        · rename_i path bytes _ profile same
          exact goes_pure grown ⟨⟨some bytes, holds, same⟩, readProfile_runs same⟩
    | some file =>
      split
      · exact absurd lying.1 (by simp [profileSpot])
      · split
        · exact goes_stop grown trivial
        · rename_i path bytes _ profile same
          cases Option.some.inj lying.1
          exact goes_pure grown ⟨⟨bytes, lying.2, same⟩, readProfile_runs same⟩

/-! ## All of them -/

/-- The settings are what the log says of him. -/
structure Known (hash : Bytes → String) (service : Service) (log : Log) (option : Option String)
    (settings : Settings) (variables : Variables) : Prop where
  there : ⟨.environment, variables⟩ ∈ log
  serves : Serves service log settings
  profile : Held hash log variables option settings.profile
  runs : FvapiSpec.Profile.RunSetOk .caller (settings.profile.kernels.map (·.id))
  release : Lean_ log variables settings.release
  cache : (variables.lookup "FVAPI_CACHE" <|>
    folder variables "XDG_CACHE_HOME" "/.cache/fvapi") = some settings.cache

theorem Lean_.mono {first second : Log} {variables : Variables} {release : Option String}
    (lean : Lean_ first variables release) (inside : first ⊆ second) :
    Lean_ second variables release := by
  cases release with
  | none => exact lean
  | some release =>
    obtain ⟨path, same, there⟩ := lean
    exact ⟨path, same, inside there⟩

theorem Known.mono {service : Service} {first second : Log} {option : Option String}
    {settings : Settings} {variables : Variables}
    (known : Known hash service first option settings variables) (inside : first ⊆ second) :
    Known hash service second option settings variables where
  there := inside known.there
  serves := fun own same => (known.serves own same).imp id (Set.mono · inside)
  profile := known.profile.mono inside
  runs := known.runs
  release := known.release.mono inside
  cache := known.cache

/-- Whatever the service is: none of these steps is about it. -/
theorem read_leads {service : Service} (option : Option String)
    (named : ∀ path, option = some path → ∀ log, Looks args log path)
    (clean : Clean hash args service now) (first : ∀ variables, ⟨.environment, variables⟩ ∉ now) :
    Leads hash args service now (Settings.read hash option) fun log settings =>
      (∀ own, settings.service = .ok own → own = service) →
        ∃ variables, Known hash service log option settings variables := by
  rw [Settings.read]
  refine leads_put first clean fun variables clean => ?_
  have env : ⟨.environment, variables⟩ ∈ now ++ [⟨.environment, variables⟩] := last_mem
  have looks : ∀ log, ⟨.environment, variables⟩ ∈ log → ∀ setting ∈ [("FVAPI_KEY_FILE", "key"),
      ("FVAPI_CA", "ca.pem"), ("FVAPI_PROFILE", "profile.json")], ∀ path,
        place variables setting.1 setting.2 = some path → Looks args log path :=
    fun log there setting member path same => .inr ⟨variables, there, .inr ⟨setting, member, same⟩⟩
  refine leads_bind ((findOrigin_does variables fun unset path same =>
    .inr ⟨variables, env, .inl ⟨unset, same⟩⟩).leads clean ⟨_, env⟩)
      fun log₁ origin more₁ clean origins => ?_
  have env := more₁.subset env
  refine leads_bind ((findKey_does variables
    (looks _ env ("FVAPI_KEY_FILE", "key") (by simp))).leads clean ⟨_, env⟩)
    fun log₂ key more₂ clean keys => ?_
  have env := more₂.subset env
  refine leads_bind ((findAuthority_does variables
    (looks _ env ("FVAPI_CA", "ca.pem") (by simp))).leads clean ⟨_, env⟩)
    fun log₃ authority more₃ clean authorities => ?_
  have env := more₃.subset env
  refine leads_bind ((findProfile_does variables option (fun path is => named path is _)
    (looks _ env ("FVAPI_PROFILE", "profile.json") (by simp))).leads clean ⟨_, env⟩)
      fun log₄ profile more₄ clean profiles => ?_
  have env := more₄.subset env
  rw [below_folder]
  split
  · rename_i cache where_
    refine leads_bind ((findJobs_does variables).leads clean ⟨_, env⟩)
      fun log₅ jobs more₅ clean _ => ?_
    have env := more₅.subset env
    refine leads_bind
      ((findRelease_does variables fun path is => ⟨variables, env, is⟩).leads clean ⟨_, env⟩)
      fun log₆ release more₆ clean leans => ?_
    refine leads_pure clean fun one => ⟨variables, {
      there := more₆.subset env
      serves := fun own same => ⟨one own same, ?_⟩
      profile := profiles.1.mono (more₅.trans more₆).subset
      runs := profiles.2
      release := leans
      cache := where_ }⟩
    cases one own same
    cases origin with
    | error => cases same
    | ok origin =>
      cases key with
      | error => cases same
      | ok key =>
        cases same
        obtain ⟨address, slash, member, url⟩ := origins origin rfl
        obtain ⟨fine, bytes, key, same⟩ := keys key rfl
        have last₃ := (more₄.trans (more₅.trans more₆)).subset
        have last₂ := (more₃.trans (more₄.trans (more₅.trans more₆))).subset
        have last₁ := (more₂.trans (more₃.trans (more₄.trans (more₅.trans more₆)))).subset
        refine {
          address
          key := fine
          own := ⟨variables, more₆.subset env, ⟨slash, member, ?_⟩,
            ⟨bytes, Holds.mono key last₂, same⟩, Holds.mono authorities last₃⟩ }
        rw [Named] at url
        cases asked : variables.lookup "FVAPI_URL" with
        | some text => simpa only [asked] using url
        | none =>
          simp only [asked] at url ⊢
          obtain ⟨bytes, holds, same⟩ := url
          exact ⟨bytes, Holds.mono holds last₁, same⟩
  · exact leads_stop clean trivial

end FvapiProof.Client
