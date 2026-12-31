import Fvapi.Check.Text
import Fvapi.Client.Helper

/-! The records of a check between its processes (`docs/contracts/U10-check.md` C1, D5): one line
of canonical JSON each, which counts only as exactly the text of what it says. -/
namespace Fvapi.Check

open Fvapi.Client (Helper.exactly Helper.line Helper.texts Helper.texts?)
open Fvapi.Json (Value)

/-- What the maker of certificates is asked for (C1). -/
structure Asked where
  /-- Those that a proof may rest on. -/
  axioms : List String
  /-- The certificate, if it is there already: then the challenge alone is made. -/
  certificate : Option String
  /-- The checker's name. -/
  declaration : String
  /-- An export that holds the checker with all that it needs. -/
  source : String
  output : Value
  targets : List String
  verdict : FvapiKit.Verdict

namespace Asked

def value (one : Asked) : Value :=
  .obj [("axioms", Helper.texts one.axioms),
    ("certificate", (one.certificate.map Value.str).getD .null),
    ("declaration", .str one.declaration), ("export", .str one.source), ("output", one.output),
    ("targets", Helper.texts one.targets), ("verdict", .str (word one.verdict))]

def named : Value → Option Asked
  | .obj [("axioms", axioms), ("certificate", certificate), ("declaration", .str declaration),
      ("export", .str source), ("output", output), ("targets", targets),
      ("verdict", .str said)] => do
    let certificate ← match certificate with
      | .null => some none
      | .str path => some (some path)
      | _ => none
    return {
      axioms := ← Helper.texts? axioms
      certificate
      declaration
      source
      output
      targets := ← Helper.texts? targets
      verdict := ← verdict? said }
  | _ => none

def line (one : Asked) : ByteArray := Helper.line one.value
def read : ByteArray → Option Asked := Helper.exactly value named

end Asked

/-! ## Between the service + its workers (D5) -/

/-- Where the workers' runs lie, a directory each; its name = 32 hex digits. -/
def runs (state : System.FilePath) : System.FilePath := state / "runs"

/-- What a check hands a worker, in front of the input's bytes. -/
structure Job where
  /-- The archive's name: the checker's program lies under it. -/
  archive : String
  checker : String
  bytes : Nat
  /-- How many ms a certificate may take; 0 = none is wanted. -/
  budget : Nat

namespace Job

def value (one : Job) : Value :=
  .obj [("archive", .str one.archive), ("budget_ms", .int one.budget), ("bytes", .int one.bytes),
    ("checker", .str one.checker)]

def named : Value → Option Job
  | .obj [("archive", .str archive), ("budget_ms", .int budget), ("bytes", .int bytes),
      ("checker", .str checker)] => some ⟨archive, checker, bytes.toNat, budget.toNat⟩
  | _ => none

def line (one : Job) : ByteArray := Helper.line one.value
def read : ByteArray → Option Job := Helper.exactly value named

end Job

/-- The longest line of a program that counts (B4). -/
def longest : Nat := outputLimit + "{\"output\":,\"verdict\":\"accept\"}\n".length

/-- How the checker's program ended: nothing amiss, or a word for it (B4); behind the line come so
many bytes of what it wrote. -/
structure Ended where
  why : Option String
  bytes : Nat
  ms : Nat

namespace Ended

def value (one : Ended) : Value :=
  .obj [("bytes", .int one.bytes), ("ms", .int one.ms),
    ("why", (one.why.map Value.str).getD .null)]

def named : Value → Option Ended
  | .obj [("bytes", .int bytes), ("ms", .int ms), ("why", why)] => do
    let why ← match why with
      | .null => some none
      | .str why => some (some why)
      | _ => none
    return ⟨why, bytes.toNat, ms.toNat⟩
  | _ => none

def line (one : Ended) : ByteArray := Helper.line one.value
def read : ByteArray → Option Ended := Helper.exactly value named

end Ended

/-- What came of a certificate: it lies in its place under this name, or what spoke against it. -/
structure Tried where
  causes : List String
  sha256 : Option String
  ms : Nat

namespace Tried

def value (one : Tried) : Value :=
  .obj [("causes", Helper.texts one.causes), ("ms", .int one.ms),
    ("sha256", (one.sha256.map Value.str).getD .null)]

def named : Value → Option Tried
  | .obj [("causes", causes), ("ms", .int ms), ("sha256", sha256)] => do
    let sha256 ← match sha256 with
      | .null => some none
      | .str name => some (some name)
      | _ => none
    return ⟨← Helper.texts? causes, sha256, ms.toNat⟩
  | _ => none

def line (one : Tried) : ByteArray := Helper.line one.value
def read : ByteArray → Option Tried := Helper.exactly value named

end Tried

/-- What came of an order. -/
inductive Done where
  /-- No worker is left. -/
  | none
  /-- The worker ended, or its time did, before the program's end was told. -/
  | lost
  /-- How the program ended, its line; what was tried of a certificate: `none` = nothing, or its
  worker ended. -/
  | ran (ended : Ended) (line : ByteArray) (tried : Option Tried)

/-- What a worker says, once, of what every certificate rests on (D2): nothing speaks against it, or
these causes do. -/
structure Ground where
  causes : List String

namespace Ground

def value (one : Ground) : Value := .obj [("causes", Helper.texts one.causes)]

def named : Value → Option Ground
  | .obj [("causes", causes)] => return ⟨← Helper.texts? causes⟩
  | _ => none

def line (one : Ground) : ByteArray := Helper.line one.value
def read : ByteArray → Option Ground := Helper.exactly value named

end Ground

/-- What the process of one certificate is told: `until` = the machine's own clock (ms) where its
time ends. The program's line + the input lie beside it. -/
structure Errand where
  /-- As the order had them. -/
  archive : String
  checker : String
  release : String
  until' : Nat

namespace Errand

def value (one : Errand) : Value :=
  .obj [("archive", .str one.archive), ("checker", .str one.checker),
    ("release", .str one.release), ("until_ms", .int one.until')]

def named : Value → Option Errand
  | .obj [("archive", .str archive), ("checker", .str checker), ("release", .str release),
      ("until_ms", .int last)] => some ⟨archive, checker, release, last.toNat⟩
  | _ => none

def line (one : Errand) : ByteArray := Helper.line one.value
def read : ByteArray → Option Errand := Helper.exactly value named

end Errand

end Fvapi.Check
