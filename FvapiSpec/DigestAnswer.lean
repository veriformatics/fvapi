import Fvapi.DigestAnswer

/-! Reviewed meaning of the answer that `fvapi digest`'s helper hands to the CLI
(`docs/contracts/U5-lookup.md` D7 + D8). -/

namespace FvapiSpec.DigestAnswer

open Fvapi.DigestAnswer (Answer Cause)

/-- D7's table: a failure's name, its outcome code, its exit status. -/
def table : Cause → String × String × UInt32
  | .usage => ("usage", "usage", 2)
  | .unreadableFile => ("unreadable_file", "malformed", 2)
  | .wrongToolchain => ("wrong_toolchain", "unsupported", 6)
  | .elaborationFailed => ("elaboration_failed", "malformed", 2)
  | .missingDeclaration => ("missing_declaration", "malformed", 2)
  | .ambiguousDeclaration => ("ambiguous_declaration", "malformed", 2)
  | .unsupportedDeclaration => ("unsupported_declaration", "unsupported", 6)
  | .incompleteStatement => ("incomplete_statement", "malformed", 2)
  | .tooLarge => ("too_large", "too_large", 2)
  | .internal => ("internal", "internal", 5)

/-- An answer's JSON object. -/
def object : Answer → Fvapi.Json.Value
  | .digest text => .obj [("statement_digest", .str text)]
  | .failure cause detail =>
    .obj [("cause", .str (table cause).1), ("detail", .str detail),
      ("error", .str (table cause).2.1)]

/-- An answer's exit status: 0 for a digest alone. -/
def status : Answer → UInt32
  | .digest _ => 0
  | .failure cause _ => (table cause).2.2

/-- An answer's one record: its JSON object + a line feed. -/
def record (answer : Answer) : ByteArray := (Fvapi.Json.print (object answer)).push 10

/-- A digest is `sd1:` + 64 lowercase hex digits; a detail is one line, free of control characters,
of at most 4,096 bytes. -/
def WellFormed : Answer → Prop
  | .digest text => ∃ hex : List Char, text.toList = "sd1:".toList ++ hex ∧ hex.length = 64 ∧
      ∀ c ∈ hex, c ∈ "0123456789abcdef".toList
  | .failure _ detail => detail.utf8ByteSize ≤ 4096 ∧
      ∀ c ∈ detail.toList, 32 ≤ c.toNat ∧ (c.toNat < 127 ∨ 160 ≤ c.toNat)

end FvapiSpec.DigestAnswer
