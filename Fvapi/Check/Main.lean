import Fvapi.Check.Text

/-! The program of an entry's checker (`docs/contracts/U10-check.md` B2): `tools/checker-program.sh`
compiles it together with the entry's own package. -/
namespace Fvapi.Check

/-- The checker's answer about `/input` in one line; nothing + status 1 where it has no text. -/
def main (checker : ByteArray → FvapiKit.Verdict × FvapiKit.Value) : IO UInt32 := do
  match written (checker (← IO.FS.readBinFile "/input")) with
  | none => return 1
  | some line =>
    let out ← IO.getStdout
    out.write line
    out.flush
    return 0

end Fvapi.Check
