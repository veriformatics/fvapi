import FvaRecheck.Launch

/-! What a re-check returns (contract Interface + C6 + C8 v2.1): attempts in order (proof attempts
in selection order, then canary attempts canary-major, kernels in selection order), the causes of
an infrastructure failure, and the verdict parts. -/

namespace FvaRecheck

/-- Where an attempt's status came from. -/
inductive Origin where
  /-- A launch observed it. -/
  | run (o : Observation)
  /-- The canary cache held it (no exit code, wall time or bytes). -/
  | cached
  /-- The launch itself failed (spawn or IO): no observation. -/
  | failed (msg : String)
deriving Inhabited

/-- One attempt. `status = none`: an infrastructure end (setup, protocol, a failed launch). -/
structure Attempt where
  phase : Phase
  kernel : String
  /-- From the validated profile, never from an observation. -/
  lineage : String
  origin : Origin
  status : Option Status
  provenance : Option Provenance
  prepared : Prepared
  identity : String
  /-- The rendered config's sha256, when the kernel has a template. -/
  configSha : Option String
  /-- The input's sha256 (the export's or the canary's). -/
  inputSha : String
  /-- Each pinned file: symbolic path, expected + observed sha256. -/
  pins : List (String × String × String)
deriving Inhabited

/-- What kind of infrastructure failed. -/
inductive CauseKind where
  | pin
  | staging
  | setup
  | protocol
  | launch
deriving Repr, DecidableEq, Inhabited

/-- A cause's name. -/
def CauseKind.name : CauseKind → String
  | .pin => "pin"
  | .staging => "staging"
  | .setup => "setup"
  | .protocol => "protocol"
  | .launch => "launch"

/-- An infrastructure failure: no verdict. -/
structure Cause where
  kind : CauseKind
  kernel : Option String := none
  phase : Option Phase := none
  path : Option String := none
  msg : String := ""
deriving Repr, Inhabited

/-- A re-check's result. `missing` = canaries with no attempt (their file missing or off its
sha256). -/
inductive Outcome where
  | invalid (problems : List Problem)
  | infra (causes : List Cause) (attempts : List Attempt) (missing : List String)
  | checked (attempts : List Attempt) (pass : Bool) (covered : Option Bool) (missing : List String)
deriving Inhabited

/-- The kind of a canary specimen in a matrix. -/
inductive Kind where
  | bad
  | good
deriving Repr, DecidableEq, Inhabited

/-- One canary specimen of a matrix. -/
structure Specimen where
  name : String
  kind : Kind
  sha256 : String
  path : String
deriving Repr, DecidableEq, Inhabited

/-- A matrix cell. -/
inductive Cell where
  | status (s : Status)
  /-- The specimen's file is missing or off its sha256. -/
  | missing
  /-- An infrastructure end. -/
  | failed (c : Cause)
deriving Inhabited

/-- One matrix row. -/
structure Row where
  kernel : String
  canary : String
  kind : Kind
  cell : Cell
  attempt : Option Attempt := none
deriving Inhabited

/-- A matrix's result. -/
inductive MatrixOutcome where
  | invalid (problems : List Problem)
  | infra (causes : List Cause)
  | rows (rows : List Row)
deriving Inhabited

/-- How an attempt ended, as a word: its end's kind, `launch`, or `none` for a cache hit. -/
def Attempt.endWord (a : Attempt) : Option String := match a.origin with
  | .run o => some <| match o.end with
    | .exited _ => "exited"
    | .timedOut => "timedOut"
    | .setup _ => "setup"
    | .protocol _ => "protocol"
  | .cached => none
  | .failed _ => some "launch"

end FvaRecheck
