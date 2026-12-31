import FvapiLean.Certificate
import FvapiLean.Challenge

/-- The helper that `fvapi` starts: `FILE [THEOREM]` = `fvapi digest`, `--challenge RUN FILE
[THEOREM]` = the statement + the challenge of a re-check, `--certificate RUN` = the statement of a
checker's answer, + its proof, `--release` = the Lean installation that it was built with.
`Fvapi.DigestAnswer.reserved` keeps these words from a caller's command line.
-/
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | ["--release"] =>
    IO.println FvapiLean.Digest.builtWith
    return 0
  | "--challenge" :: rest => FvapiLean.Challenge.run rest
  | ["--certificate", folder] => FvapiLean.Certificate.run folder
  | _ => FvapiLean.Digest.run args
