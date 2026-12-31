import Fvapi.Json

/-! The answer of `fvapi digest` (`docs/contracts/U5-lookup.md` D6–D8). The helper that runs the
caller's file prints it; the CLI reads it back. `read` accepts exactly the record of a well-formed
answer with that answer's exit status: one more byte, a second record or another status states
nothing. -/

namespace Fvapi.DigestAnswer

/-- Why a statement has no digest. The operation answers the first that applies, in this order. -/
inductive Cause where
  | usage
  | unreadableFile
  | wrongToolchain
  | elaborationFailed
  | missingDeclaration
  | ambiguousDeclaration
  | unsupportedDeclaration
  | incompleteStatement
  | tooLarge
  | internal
  deriving DecidableEq, Repr

def Cause.all : List Cause :=
  [.usage, .unreadableFile, .wrongToolchain, .elaborationFailed, .missingDeclaration,
    .ambiguousDeclaration, .unsupportedDeclaration, .incompleteStatement, .tooLarge, .internal]

def Cause.text : Cause → String
  | .usage => "usage"
  | .unreadableFile => "unreadable_file"
  | .wrongToolchain => "wrong_toolchain"
  | .elaborationFailed => "elaboration_failed"
  | .missingDeclaration => "missing_declaration"
  | .ambiguousDeclaration => "ambiguous_declaration"
  | .unsupportedDeclaration => "unsupported_declaration"
  | .incompleteStatement => "incomplete_statement"
  | .tooLarge => "too_large"
  | .internal => "internal"

/-- `docs/api.md`'s outcome code; `usage` = the command line itself. -/
def Cause.code : Cause → String
  | .usage => "usage"
  | .tooLarge => "too_large"
  | .unsupportedDeclaration | .wrongToolchain => "unsupported"
  | .internal => "internal"
  | _ => "malformed"

/-- `docs/api.md` § CLI: 2 = the command or its local input is unusable, 6 = unsupported, 5 = the
operation itself failed. -/
def Cause.exit : Cause → UInt32
  | .unsupportedDeclaration | .wrongToolchain => 6
  | .internal => 5
  | _ => 2

inductive Answer where
  | digest (text : String)
  | failure (cause : Cause) (detail : String)
  deriving DecidableEq, Repr

/-- The characters that end or rewrite a terminal line: C0, DEL, C1. -/
def isControl (c : Char) : Bool := c.toNat < 32 || (127 ≤ c.toNat && c.toNat < 160)

/-- `sd1:` + 64 lowercase hex digits. -/
def isDigest (text : String) : Bool :=
  let chars := text.toList
  chars.length == 68 && chars.take 4 == "sd1:".toList &&
    (chars.drop 4).all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- One line of at most 4,096 bytes: `docs/api.md`'s `detail`. -/
def isDetail (text : String) : Bool :=
  text.utf8ByteSize ≤ 4096 && text.toList.all fun c => !isControl c

/-- `text` as a detail: each control character a space, a longer text cut. -/
def detail (text : String) : String :=
  let line := String.ofList (text.toList.map fun c => if isControl c then ' ' else c)
  if line.utf8ByteSize ≤ 4096 then line else String.ofList (line.toList.take 1000) ++ " …"

def Answer.wellFormed : Answer → Bool
  | .digest text => isDigest text
  | .failure _ why => isDetail why

def Answer.exit : Answer → UInt32
  | .digest _ => 0
  | .failure cause _ => cause.exit

def Answer.value : Answer → Json.Value
  | .digest text => .obj [("statement_digest", .str text)]
  | .failure cause why =>
    .obj [("cause", .str cause.text), ("detail", .str why), ("error", .str cause.code)]

/-- The words by which this program asks the helper for more than a digest (`docs/contracts/
U9-client.md` E3): on a caller's command line they are what any other word with a dash is. -/
def reserved : List String := ["--certificate", "--challenge", "--release"]

def unknownOption (word : String) : String :=
  s!"unknown option {word} (a file of that name is ./{word})"

/-- The record: the answer's canonical JSON + a line feed. -/
def Answer.print (answer : Answer) : ByteArray := (Json.print answer.value).push 10

/-- The answer a decoded object names; `read` checks it against the bytes. -/
def named : Json.Value → Option Answer
  | .obj [("statement_digest", .str text)] => some (.digest text)
  | .obj [("cause", .str cause), ("detail", .str why), ("error", _)] =>
    (Cause.all.find? fun c => c.text == cause).map fun c => .failure c why
  | _ => none

/-- The answer that these bytes + this exit status state. -/
def read (bytes : ByteArray) (exit : UInt32) : Option Answer :=
  match Json.decode (bytes.extract 0 (bytes.size - 1)) with
  | .error _ => none
  | .ok value =>
    match named value with
    | none => none
    | some answer =>
      if answer.wellFormed = true ∧ answer.exit = exit ∧ answer.print = bytes then some answer
      else none

end Fvapi.DigestAnswer
