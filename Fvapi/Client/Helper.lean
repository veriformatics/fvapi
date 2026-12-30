import Fvapi.Client.Names
import Fvapi.Client.Types
import Fvapi.Json

/-! The records between the client + its helper (contract U9 E3): one line of canonical JSON each. A
line counts only as exactly the text of what it says: code in the caller's file may have written to
the same stream. -/
namespace Fvapi.Client

open Fvapi.Bundle (Bytes)
open Fvapi.Json (Value)

/-! ### Causes in words -/

def Unstated.text : Unstated → String
  | .digest cause => cause.text
  | .moduleFile => "module_file"
  | .incompleteEnvironment => "incomplete_environment"

def Unstated.code : Unstated → String
  | .digest cause => cause.code
  | _ => "malformed"

def Unstated.exit : Unstated → UInt32
  | .digest cause => cause.exit
  | _ => 2

def Unstated.all : List Unstated :=
  DigestAnswer.Cause.all.map .digest ++ [.moduleFile, .incompleteEnvironment]

def Unmade.text : Unmade → String
  | .mismatch => "challenge_mismatch"
  | .unprintable => "unprintable_name"
  | .taken => "name_taken"
  | .failed => "challenge_failed"

def Unmade.all : List Unmade := [.mismatch, .unprintable, .taken, .failed]

namespace Helper

def texts (items : List String) : Value := .arr (items.map .str)

def texts? : Value → Option (List String)
  | .arr items => items.mapM Value.asStr?
  | _ => none

/-- The longest line of a record. -/
def limit : Nat := 1048576

def line (value : Value) : Bytes := (Json.print value).push 10

/-- What a line says, if it is exactly the text of that. -/
def exactly {α : Type} (value : α → Value) (named : Value → Option α) (bytes : Bytes) :
    Option α := do
  guard (bytes.size ≤ limit)
  let decoded ← (Json.decode (bytes.extract 0 (bytes.size - 1))).toOption
  let one ← named decoded
  guard (line (value one) = bytes)
  return one

/-- The helper's first word: the caller's statement, or why there is none. -/
abbrev First := Except (Unstated × String) Stated

def firstValue : First → Value
  | .ok one => .obj [("declaration", .str one.declaration), ("imports", texts one.imports),
      ("statement_digest", .str one.digest)]
  | .error (cause, why) =>
    .obj [("cause", .str cause.text), ("detail", .str why), ("error", .str cause.code)]

def firstNamed : Value → Option First
  | .obj [("declaration", .str declaration), ("imports", imports),
      ("statement_digest", .str digest)] => do
      guard (DigestAnswer.isDigest digest)
      return .ok { declaration, digest, imports := ← texts? imports }
  | .obj [("cause", .str cause), ("detail", .str why), ("error", _)] => do
    guard (DigestAnswer.isDetail why)
    return .error (← Unstated.all.find? (·.text = cause), why)
  | _ => none

/-- What the client asks for then, + the bundle's export. -/
structure Order where
  wanted : Wanted
  whole : String

def orderValue (order : Order) : Value :=
  .obj [("axioms", (order.wanted.axioms.map texts).getD .null), ("export", .str order.whole),
    ("paths", texts order.wanted.paths), ("permitted", texts order.wanted.permitted),
    ("targets", texts order.wanted.targets), ("theorem", .str order.wanted.name)]

def orderNamed : Value → Option Order
  | .obj [("axioms", axioms), ("export", .str whole), ("paths", paths), ("permitted", permitted),
      ("targets", targets), ("theorem", .str name)] => do
    let axioms ← match axioms with
      | .null => some none
      | listed => some <$> texts? listed
    let wanted : Wanted := {
      name
      axioms
      permitted := ← texts? permitted
      targets := ← texts? targets
      paths := ← texts? paths }
    return { wanted, whole }
  | _ => none

/-- The helper's last word: the challenge that it made, or why it made none. -/
abbrev Last := Except (Unmade × String) Made

def lastValue : Last → Value
  | .ok one => .obj [("canary", .str one.canary), ("package_modules", texts one.modules),
      ("permitted_axioms", texts one.permitted), ("theorem", .str one.name)]
  | .error (cause, why) => .obj [("cause", .str cause.text), ("detail", .str why)]

def lastNamed : Value → Option Last
  | .obj [("canary", .str canary), ("package_modules", modules), ("permitted_axioms", permitted),
      ("theorem", .str name)] =>
    return .ok { name, canary, permitted := ← texts? permitted, modules := ← texts? modules }
  | .obj [("cause", .str cause), ("detail", .str why)] => do
    guard (DigestAnswer.isDetail why)
    return .error (← Unmade.all.find? (·.text = cause), why)
  | _ => none

/-- What the comparator is told of one theorem (P3); it reads each name with `String.toName`. -/
def configuration (name : String) (permitted : List String) : Value :=
  .object [("challenge_module", .str "Challenge"), ("solution_module", .str "Solution"),
    ("theorem_names", texts [name]), ("definition_names", texts []),
    ("permitted_axioms", texts permitted)]

def first (value : First) : Bytes := line (firstValue value)
def order (value : Order) : Bytes := line (orderValue value)
def last (value : Last) : Bytes := line (lastValue value)
def readFirst : Bytes → Option First := exactly firstValue firstNamed
def readOrder : Bytes → Option Order := exactly orderValue orderNamed
def readLast : Bytes → Option Last := exactly lastValue lastNamed

/-! ### Which modules may come from the bundle (D2) -/

def parts : Lean.Name → List String
  | .anonymous => []
  | .str before part => parts before ++ [part]
  | .num before part => parts before ++ [toString part]

/-- The path that a module has below a directory of sources. -/
def modulePath (module : Lean.Name) : String := "/".intercalate (parts module) ++ ".lean"

/-- The ways to read a path: from its start + from behind each of its slashes. -/
def endings (path : String) : List String :=
  let names := path.splitOn "/"
  (List.range names.length).map fun place => "/".intercalate (names.drop place)

/-- Those of the modules for which the bundle has a file `A/B/C.lean`, wherever below its top. -/
def fromPackage (paths : List String) (modules : List Lean.Name) : List Lean.Name :=
  let there := Std.HashSet.ofList (paths.flatMap endings)
  modules.filter fun module => there.contains (modulePath module)

end Helper

end Fvapi.Client
