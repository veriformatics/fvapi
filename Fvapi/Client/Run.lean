import Fvapi.Client.Verify

/-! The three commands as flows (contract U9 D1, E). -/
namespace Fvapi.Client

open Fvapi.Bundle (Bundle Bytes Content Manifest archiveCounts entryAgrees hitAgrees)
open Fvapi.Json (Value)

/-- An answer's reference to a bundle: its name + its size. -/
def reference (answer : Value) : String × Nat :=
  let bundle := (answer.get? "bundle").getD .null
  (textAt bundle "sha256", ((bundle.get? "packed_bytes").bind Value.asInt?).getD 0 |>.toNat)

/-- A bundle that is not what it is said to be: no verdict on anything else (E1). -/
def mismatched (why : String) : Told :=
  .verdict { causes := ["bundle_mismatch"], diagnostics := [why] }

/-- The archive's bytes as a bundle. What does not hold leaves the cache again (E1). -/
def opened (hash : Bytes → String) (sha256 : String) (agrees : Bytes → Bundle → Bool) :
    Except String Bytes → Flow (Except String (Bundle × String))
  | .error why => return .error why
  | .ok bytes =>
    match Bundle.read hash bytes with
    | .error cause => do
      Flow.put (.forget sha256)
      return .error s!"the archive keeps not the rules of a bundle: {repr cause}"
    | .ok bundle => do
      if agrees bytes bundle then return .ok (bundle, sha256)
      Flow.put (.forget sha256)
      return .error "the bundle is not the one that the service told of"

/-- The archive that an answer speaks of, held against that answer (`Take`). -/
def offered (hash : Bytes → String) (settings : Settings) (answer : Value)
    (agrees : Bytes → Bundle → Bool) : Flow (Except String (Bundle × String)) := do
  let (sha256, size) := reference answer
  opened hash sha256 agrees (← archive settings true sha256 (archiveCounts hash size sha256))

/-- Has the entry each of these keys (E1)? -/
def holds (entry : Value) (keys : List (String × String)) : Bool :=
  keys.all fun (name, text) =>
    if name = "artifact_sha256" then
      Decidable.decide ((entry.get? "subject").bind (·.get? name) = some (.str text))
    else (targetsOf entry).any fun target => Decidable.decide (target.get? name = some (.str text))

/-- D2: the caller's statement, or the end. -/
def stating (settings : Settings) (challenge : Challenge) : Flow Own := do
  let release ← installed settings
  match ← Flow.put (.state challenge.file challenge.name release) with
  | .ok stated => return { challenge, release, stated }
  | .error (cause, why) => .stop (.unstated cause why)

/-- It, where he asks for a re-check. -/
def statingAny (settings : Settings) : Option Challenge → Flow (Option Own)
  | none => return none
  | some challenge => return some (← stating settings challenge)

def lookup (hash : Bytes → String) (settings : Settings) (keys : List (String × String))
    (challenge : Option Challenge) : Flow Told := do
  let service ← settings.needs
  let own ← statingAny settings challenge
  let keys := keys ++ (own.map fun one => ("statement_digest", one.stated.digest)).toList
  let heard ← ask service
    { route := .lookup, path := "/v1/lookup", body := some (Json.print (Command.keyValue keys)) }
  match heard with
  | .answer 200 (.json hit) =>
    match ← offered hash settings hit (fun bytes bundle =>
        hitAgrees hash bytes bundle hit && holds bundle.manifest.entry keys) with
    | .error why => return mismatched why
    | .ok (bundle, sha256) =>
      let path := objectPath settings.cache sha256
      match own with
      | none => return .found hit bundle.manifest.entry path none
      | some own =>
        let judged ← verifying hash settings bundle sha256 own none
        return .found hit bundle.manifest.entry path (some judged)
  | .answer 404 (.json miss) =>
    if textAt miss "error" = "miss" then return .missed (Heard.scrubbed service miss)
    else .stop (heard.told service)
  | _ => .stop (heard.told service)

/-- One revision of an entry as the service shows it: of this entry, the one that was asked for. -/
def shown (settings : Settings) (id : String) (revision : Option Nat) : Flow Value := do
  let service ← settings.needs
  let query := revision.elim "" fun n => s!"?revision={n}"
  let heard ← ask service { route := .entry, path := "/v1/entries/" ++ id ++ query }
  match heard with
  | .answer 200 (.json answer) =>
    if answer.get? "id" = some (.str id) ∧
        revision.all (fun n => answer.get? "revision" = some (.int n)) = true then return answer
    else .stop (.badResponse "an answer about another entry than the one asked for")
  | _ => .stop (heard.told service)

def bundleValue (bundle : Bundle) (sha256 : String) (packed : Nat) : Value :=
  .object [("sha256", .str sha256), ("path", .str ("/v1/bundles/" ++ sha256)),
    ("packed_bytes", .int packed), ("unpacked_bytes", .int (Bundle.unpacked bundle))]

def content (bundle : Bundle) : Content :=
  ⟨"manifest.json", Manifest.print bundle.manifest⟩ :: bundle.files

/-- The archive of this name, or the one of the entry with this id. -/
def named (hash : Bytes → String) (settings : Settings) (what : String) (revision : Option Nat) :
    Flow (Except String (Bundle × String)) :=
  if Decidable.decide (Wire.HasShape (.scalar .sha256) (.str what)) then do
    opened hash what (fun _ _ => true)
      (← archive settings false what (fun bytes => archiveCounts hash bytes.size what bytes))
  else do
    let answer ← shown settings what revision
    offered hash settings answer fun bytes bundle => entryAgrees hash bytes bundle answer

def fetch (hash : Bytes → String) (settings : Settings) (what : String) (revision : Option Nat)
    (folder : String) : Flow Told := do
  match ← Flow.put (.text folder) with
  | .missing =>
    match ← named hash settings what revision with
    | .error why => return mismatched why
    | .ok (bundle, sha256) =>
      match ← Flow.put (.unpack (content bundle) folder) with
      | .error why => .stop (.refused "internal" why)
      | .ok () =>
        return .fetched bundle.manifest.entry
          (bundleValue bundle sha256 (Bundle.write bundle).size)
          (objectPath settings.cache sha256) folder
  | _ => .stop (.usage s!"{folder} is there already")

/-- D1: a directory's files as a bundle, + the name that its archive has. -/
def packed (hash : Bytes → String) (folder : String) : Flow (Except String (Bundle × String)) := do
  match ← Flow.put (.manifest folder) with
  | .missing => .stop (.usage s!"{folder} holds no manifest.json")
  | .unreadable why => .stop (.usage s!"{folder}/manifest.json: {why}")
  | .bytes bytes =>
    let some manifest := Manifest.read bytes |
      match Json.decode bytes with
      | .ok value =>
        let format := textAt value "format"
        if format.startsWith "fvapi.bundle." ∧ format ≠ "fvapi.bundle.v1" then
          .stop (.unsupported s!"this program does not know bundles of the format {format}")
        else return .error "manifest.json is no manifest of a bundle"
      | .error _ => return .error "manifest.json is no manifest of a bundle"
    -- No path is asked of the folder before the archive's own rule has let all of them in (claim
    -- `Asks`).
    let .ok () := Bundle.Archive.ruled
        (⟨"manifest.json", .empty⟩ :: manifest.files.map fun one => ⟨one.path, .empty⟩) |
      return .error "the manifest's paths are not a bundle's"
    match ← Flow.put (.files folder manifest.files) with
    | .error why => return .error why
    | .ok files =>
      let archive := Bundle.Archive.write (⟨"manifest.json", bytes⟩ :: files)
      match Bundle.read hash archive with
      | .error cause => return .error s!"its files keep not the rules of a bundle: {repr cause}"
      | .ok bundle => return .ok (bundle, hash archive)

def verify (hash : Bytes → String) (settings : Settings) (folder : String) (challenge : Challenge)
    (borrowed : Option String) : Flow Told := do
  match ← packed hash folder with
  | .error why => return mismatched why
  | .ok (bundle, sha256) =>
    let own ← stating settings challenge
    return .verdict (← verifying hash settings bundle sha256 own borrowed)

/-- One run. -/
def program (hash : Bytes → String) (args : List String) : Flow Told :=
  match Command.read args with
  | .error why => .stop (.usage why)
  | .ok (command, profile) => do
    let settings ← Settings.read hash profile
    match ← Flow.put (.start settings.cache) with
    | .error why => .stop (.usage s!"FVAPI_CACHE: the cache cannot be there: {why}")
    | .ok () => match command with
      | .lookup keys challenge => lookup hash settings keys challenge
      | .fetch what revision folder => fetch hash settings what revision folder
      | .verify folder challenge borrowed => verify hash settings folder challenge borrowed

end Fvapi.Client
