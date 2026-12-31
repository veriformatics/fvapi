import Fvapi.Client.Helper
import Fvapi.Client.Verify

/-! What a run says + its exit code (contract U9 F). -/
namespace Fvapi.Client

open Fvapi.Json (Value)
open Fvapi.Verify (accepted accepting)

/-- G6: no verdict that is not shown as he wants it, then none for a part of the specification
alone, then the verdict. -/
def Checked.exit (one : Checked) : UInt32 :=
  if one.causes ≠ [] ∨
      textAt ((one.answer.get? "verification").getD .null) "status" = "failed" then 1
  else if textAt one.answer "coverage" ≠ "full" then 7
  else if textAt one.answer "verdict" = "accept" then 0 else 4

/-- F2. -/
def Told.exit : Told → UInt32
  | .usage _ | .taken _ => 2
  | .unstated cause _ => cause.exit
  | .refused .. | .unreachable _ | .badResponse _ => 5
  | .unsupported _ => 6
  | .missed _ => 3
  | .found _ _ _ none | .fetched .. => 0
  | .found _ _ _ (some judged) | .verdict judged => if judged.passed then 0 else 1
  | .checked one => one.exit

namespace Report

def texts (items : List String) : Value := .arr (items.map .str)

def optional (name : String) (value : Option Value) : List (String × Value) :=
  (value.map fun one => (name, one)).toList

/-- The entry's own words, unchecked. -/
def words (entry : Value) : List (String × Value) :=
  ["title", "claim", "terms", "licence_spdx"].flatMap fun name => optional name (entry.get? name)

def kernel (one : Kernel) : Value :=
  let lineage := match one.kernel.lineage with
    | .lean => "lean" | .nanoda => "nanoda" | .con => "con"
  let (status, feature) := match one.status with
    | .accept => ("accept", none)
    | .reject => ("reject", none)
    | .decline feature => ("decline", some feature)
    | .crash => ("crash", none)
    | .timeout => ("timeout", none)
  .object ([("name", .str one.kernel.name), ("lineage", .str lineage), ("status", .str status)] ++
    optional "feature" (feature.map .str))

def said (one : Said) : Value :=
  .object ([("bundle_sha256", .str one.bundle),
    ("entry", .object [("id", one.id), ("revision", one.revision)])] ++
      optional "target" one.target)

def statement (judged : Judged) : Option Value :=
  judged.statement.map fun one => .object [("declaration", .str one.declaration),
    ("statement_digest", .str one.digest), ("imports", texts one.imports),
    ("package_modules", texts judged.modules)]

def acceptedBy (judged : Judged) : List String :=
  (accepting (judged.kernels.map (·.kernel)) judged.kernels).map (·.name)

/-- What was checked, for whoever stores it; only behind a `pass`. -/
def receipt (build : String) (judged : Judged) : Option Value :=
  match judged.passed, judged.whole, judged.challenge, judged.profile with
  | true, some (whole, _), some challenge, some (profile, comparator) =>
    some (.object ([("build", .str build), ("verification_profile", .str profile),
      ("comparator", .str comparator), ("kernels", .arr (judged.kernels.map kernel)),
      ("at_ms", .int judged.atMs), ("challenge_sha256", .str challenge),
      ("export_sha256", .str whole),
      ("export_from", .str (if judged.borrowed then "file" else "bundle")),
      ("permitted_axioms", texts judged.permitted)] ++
      optional "theorem" (judged.name.map .str) ++ optional "statement" (statement judged) ++
      optional "manifest" (judged.said.map said)))
  | _, _, _, _ => none

def judgedValue (build : String) (judged : Judged) : Value :=
  .object ([("verdict", .str (if judged.passed then "pass" else "fail")),
    ("causes", texts judged.causes), ("diagnostics", texts judged.diagnostics)] ++
    optional "statement" (statement judged) ++ optional "theorem" (judged.name.map .str) ++
    optional "axioms" (judged.said.map fun one => .object
      [("permitted", texts judged.permitted), ("bundle", texts one.axioms)]) ++
    optional "export" (judged.whole.map fun (sha256, bytes) => .object [("sha256", .str sha256),
      ("bytes", .int bytes), ("from", .str (if judged.borrowed then "file" else "bundle"))]) ++
    (if judged.kernels.isEmpty then [] else [("kernels", .arr (judged.kernels.map kernel)),
      ("accepted_by", texts (acceptedBy judged))]) ++
    optional "manifest" (judged.said.map said) ++ optional "receipt" (receipt build judged))

/-- What was checked of a checker's answer, for whoever stores it; only behind a `pass` (U10 G5). -/
def answerReceipt (build : String) (one : Rechecked) : Option Value :=
  match one.judged.passed, one.judged.whole, one.judged.challenge, one.judged.profile,
      one.checker with
  | true, some (whole, _), some challenge, some (profile, comparator), some (checker, source) =>
    some (.object ([("build", .str build), ("verification_profile", .str profile),
      ("comparator", .str comparator), ("kernels", .arr (one.judged.kernels.map kernel)),
      ("at_ms", .int one.judged.atMs), ("challenge_sha256", .str challenge),
      ("export_sha256", .str whole), ("permitted_axioms", texts one.judged.permitted),
      ("checker", .object [("declaration", .str checker), ("export_sha256", .str source)]),
      ("input_sha256", .str one.input), ("verdict", .str one.verdict),
      ("output_sha256", .str one.output)] ++
      optional "theorem" (one.judged.name.map .str) ++
      optional "manifest" (one.judged.said.map said)))
  | _, _, _, _, _ => none

def recheckedValue (build : String) (one : Rechecked) : Value :=
  .object ([("verdict", .str (if one.judged.passed then "pass" else "fail")),
    ("causes", texts one.judged.causes), ("diagnostics", texts one.judged.diagnostics)] ++
    optional "checker" (one.checker.map fun (checker, source) =>
      .object [("declaration", .str checker), ("export_sha256", .str source)]) ++
    (if one.judged.passed then
      [("axioms", .object [("permitted", texts one.judged.permitted)])] else []) ++
    optional "export" (one.judged.whole.map fun (sha256, bytes) =>
      .object [("sha256", .str sha256), ("bytes", .int bytes)]) ++
    (if one.judged.kernels.isEmpty then [] else
      [("kernels", .arr (one.judged.kernels.map kernel)),
        ("accepted_by", texts (acceptedBy one.judged))]) ++
    optional "receipt" (answerReceipt build one))

/-- `bundle` + where its archive lies on this machine. -/
def placed (answer : Value) (path : String) : Value :=
  match answer.get? "bundle" with
  | some (.obj members) => .object (members ++ [("local_path", .str path)])
  | other => other.getD .null

def failure (code why : String) (cause : Option String := none) : Value :=
  .object ([("error", .str code), ("detail", .str (DigestAnswer.detail why))] ++
    optional "cause" (cause.map .str))

def members : Value → List (String × Value)
  | .obj members => members
  | _ => []

/-- What an answer has beside the service's own members (E1): none of them is the service's. -/
def added : List String := ["bundle", "title", "claim", "terms", "licence_spdx", "verification"]

/-- How the verdict is known: the service's own words while nothing speaks against them, or
nothing but that it has no certificate (G5). A re-check that ran + failed never leaves them,
whatever its word. -/
def verification (one : Checked) : Value :=
  let own := (one.answer.get? "verification").getD .null
  if one.causes = [] then own
  else if one.causes = ["no_certificate"] ∧ certificateOf one.answer = none then
    .object (members own ++ [("causes", texts one.causes)])
  else .object [("status", .str "failed"), ("label", .str "verification failed"),
    ("causes", texts one.causes)]

/-- The answer's `bundle`, with its place where the archive was taken. -/
def bundleOf (one : Checked) : Option Value :=
  match one.path with
  | some path => some (placed one.answer path)
  | none => one.answer.get? "bundle"

def checkedValue (build : String) (one : Checked) : Value :=
  .object ((members one.answer).filter (·.1 ∉ ["bundle", "verification", "recheck"]) ++
    optional "bundle" (bundleOf one) ++ [("verification", verification one)] ++
    optional "recheck" (one.recheck.map (recheckedValue build)))

/-- F1. -/
def value (build : String) : Told → Value
  | .usage why => failure "usage" why
  | .unstated cause why => failure cause.code why (some cause.text)
  | .taken why => failure "malformed" why (some "name_taken")
  | .refused code why => failure code why
  | .unreachable why => failure "unreachable" why
  | .badResponse why => failure "bad_response" why
  | .unsupported why => failure "unsupported" why
  | .missed answer => answer
  | .found answer entry path judged =>
    .object ((members answer).filter (·.1 ∉ added) ++ [("bundle", placed answer path)] ++
      words entry ++ optional "verification" (judged.map (judgedValue build)))
  | .fetched entry bundle path folder =>
    .object (optional "entry" (entry.get? "id") ++ optional "revision" (entry.get? "revision") ++
      words entry ++ [("bundle", placed (.object [("bundle", bundle)]) path),
        ("directory", .str folder)])
  | .verdict judged => judgedValue build judged
  | .checked one => checkedValue build one

/-! ### For a person (F2): what stands in a line may be another's text, so nothing of it moves the
cursor, + what a reader would not see is shown by its number -/

/-- Unicode 17's `Default_Ignorable_Code_Point` (marks of direction, joiners, fillers, selectors,
tags, …), the line ends beyond ASCII, the marks of annotation. -/
def unseen (c : Char) : Bool :=
  [(0xAD, 0xAD), (0x34F, 0x34F), (0x61C, 0x61C), (0x115F, 0x1160), (0x17B4, 0x17B5),
    (0x180B, 0x180F), (0x200B, 0x200F), (0x2028, 0x202E), (0x2060, 0x206F), (0x3164, 0x3164),
    (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xFFA0, 0xFFA0), (0xFFF0, 0xFFFB), (0x1BCA0, 0x1BCA3),
    (0x1D173, 0x1D17A), (0xE0000, 0xE0FFF)].any fun (low, high) =>
      low ≤ c.toNat && c.toNat ≤ high

def visible (text : String) : String :=
  String.join (text.toList.map fun c =>
    if unseen c then
      let digits := (Nat.toDigits 16 c.toNat).map Char.toUpper
      s!"<U+{String.ofList (List.replicate (4 - digits.length) '0' ++ digits)}>"
    else c.toString)

def row (name value : String) : String :=
  "  " ++ name ++ String.ofList (List.replicate (13 - name.length) ' ') ++
    DigestAnswer.detail value ++ "\n"

def rowOf (name : String) (value : Option Value) : String :=
  match value with
  | some (.str text) => row name text
  | some (.int n) => row name (toString n)
  | _ => ""

def namesOr (none : String) (names : List String) : String :=
  if names.isEmpty then none else ", ".intercalate names

/-- A `pass` is about the statement, never about these words (§ 0). -/
def aboutEntry (entry : Value) : String :=
  "  The entry says of itself, unchecked:\n" ++
    rowOf "title" (entry.get? "title") ++ rowOf "claim" (entry.get? "claim") ++
    rowOf "terms" (entry.get? "terms") ++ rowOf "licence" (entry.get? "licence_spdx")

/-- Whose words the statement is made of: the reader has to know them. -/
def standsOn (stated : Stated) (modules : List String) : String :=
  row "imports" (namesOr "nothing but Lean's Init" stated.imports) ++
    if modules.isEmpty then row "" "none of the bundle's own modules: the statement is all yours"
    else row "" (s!"of the bundle's own modules: {namesOr "" modules}. " ++
      "The statement may use their definitions")

def aboutKernels (judged : Judged) : String :=
  if judged.kernels.isEmpty then "" else
  row "accepted by" (namesOr "no kernel" (acceptedBy judged)) ++
    String.join (judged.kernels.filterMap fun one => match one.status with
      | .accept => none
      | .reject => some (row "refused by" one.kernel.name)
      | .decline feature =>
        some (row "declined by" s!"{one.kernel.name}, which checked nothing: {feature}")
      | .crash => some (row "ended early" one.kernel.name)
      | .timeout => some (row "out of time" one.kernel.name))

def plainJudged (judged : Judged) : String :=
  (if judged.passed then "pass: this export holds a proof of the statement\n"
    else s!"fail: not shown ({", ".intercalate judged.causes})\n") ++
  String.join (judged.diagnostics.map (row "" ·)) ++
  (judged.statement.elim "" fun one => row "statement" s!"{one.declaration}, {one.digest}" ++
    standsOn one judged.modules) ++
  (if judged.passed then row "axioms" (namesOr "none permitted" judged.permitted) else "") ++
  aboutKernels judged ++
  (judged.whole.elim "" fun (sha256, bytes) => row "export" (s!"{sha256}, {bytes} bytes" ++
    if judged.borrowed then ", your own file" else ", from the bundle")) ++
  (judged.said.elim "" fun one => "  The bundle says of itself, unchecked:\n" ++
    rowOf "entry" one.id ++ rowOf "revision" one.revision ++
    rowOf "theorem" (judged.name.map .str) ++ row "bundle" one.bundle)

def plainMiss (answer : Value) : String :=
  let keys := match answer.get? "keys" with
    | some (.arr keys) => keys
    | _ => []
  "miss: no entry has all of these keys\n" ++ String.join (keys.map fun one =>
    let count := ((one.get? "matched_count").bind Value.asInt?).getD 0
    row ((one.get? "key").bind Value.asStr? |>.getD "")
      s!"{((one.get? "value").bind Value.asStr?).getD ""}: {count} entries")

def plainFound (answer entry : Value) (path : String) (judged : Option Judged) : String :=
  let others := (((answer.get? "other_matches").bind (·.get? "count")).bind Value.asInt?).getD 0
  "hit: " ++ DigestAnswer.detail (((answer.get? "entry").bind Value.asStr?).getD "") ++ "\n" ++
    rowOf "revision" (answer.get? "revision") ++ row "bundle" path ++
    (if others = 0 then "" else row "others" s!"{others} more entries have these keys") ++
    aboutEntry entry ++
    match judged with
    | some judged => plainJudged judged
    | none => row "" "Nothing is checked yet: --challenge FILE with a statement of yours does that"

/-- A checker's answer: never a bare verdict where it is not shown as he wants it. -/
def plainChecked (one : Checked) : String :=
  let text (name : String) := textAt one.answer name
  let own := (one.answer.get? "verification").getD .null
  let verdict := DigestAnswer.detail (text "verdict")
  (if one.exit = 1 then
    s!"fail: the service says {verdict}, which is not shown " ++
      s!"({if one.causes.isEmpty then textAt own "label" else ", ".intercalate one.causes})\n"
  else if text "coverage" ≠ "full" then
    s!"{verdict}, of a part of the specification alone\n"
  else verdict ++ "\n") ++
  rowOf "entry" (one.answer.get? "entry") ++ rowOf "revision" (one.answer.get? "revision") ++
  (if one.causes = [] then row "known by" (textAt own "label" ++ match one.recheck with
    | some _ => ", checked on this machine"
    | none => if textAt own "status" = "kernel_certificate" then
        ", not checked here yet: --verify does that" else "") else "") ++
  rowOf "input" (one.answer.get? "input_sha256") ++
  row "output" (((one.answer.get? "output").bind fun output =>
    String.fromUTF8? (Json.print output)).getD "") ++
  match one.recheck with
  | none => ""
  | some done =>
    String.join (done.judged.diagnostics.map (row "" ·)) ++
      (done.checker.elim "" fun (checker, source) =>
        row "checker" s!"{checker}, as the export {source} defines it") ++
      (if done.judged.passed then
        row "axioms" (namesOr "none permitted" done.judged.permitted) else "") ++
      aboutKernels done.judged ++
      (done.judged.whole.elim "" fun (sha256, bytes) =>
        row "certificate" s!"{sha256}, {bytes} bytes") ++
      (one.path.elim "" (row "bundle")) ++
      if done.judged.passed then
        row "" ("What this checker is worth stands in the entry's theorem: " ++
          "fvapi lookup --challenge FILE checks that")
      else ""

/-- What goes to standard output, what to standard error. -/
def lines : Told → String × String
  | .usage why => ("", why)
  | .taken why => ("", s!"name_taken: {why}")
  | .unstated cause why => ("", s!"{cause.text}: {why}")
  | .refused code why => ("", s!"{code}: {why}")
  | .unreachable why => ("", s!"unreachable: {why}")
  | .badResponse why => ("", s!"bad_response: {why}")
  | .unsupported why => ("", s!"unsupported: {why}")
  | .missed answer => (plainMiss answer, "")
  | .found answer entry path judged => (plainFound answer entry path judged, "")
  | .fetched entry _ path folder => (s!"unpacked: {DigestAnswer.detail folder}\n" ++
      rowOf "entry" (entry.get? "id") ++ rowOf "revision" (entry.get? "revision") ++
      row "bundle" path ++ aboutEntry entry ++
      row "" s!"Nothing is checked yet: fvapi verify {folder} --challenge FILE does that", "")
  | .verdict judged => (plainJudged judged, "")
  | .checked one => (plainChecked one, "")

def plain (told : Told) : String × String :=
  (visible (lines told).1, visible (lines told).2)

end Report

end Fvapi.Client
