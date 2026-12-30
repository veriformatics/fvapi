import Fvapi.Client.Report
import Fvapi.Client.Run
import FvapiSpec.Client

/-! What is claimed of the client (contract `docs/contracts/U9-client.md` part G): of every run of
its program, whatever the world answers. `hash` = SHA-256 in small hex digits. -/
namespace FvapiSelf.Client

open Fvapi.Bundle (Bytes)
open Fvapi.Client
open FvapiSpec.Client

/-- D: a `pass` rests on one case, all of it in the log of its own run, + names just that. -/
def Passes : Prop := ∀ (hash : Bytes → String) args log told judged,
  Tells (program hash args) log told → judgement told = some judged → judged.causes = [] →
    ∃ said, ∃ case : Case, case.From hash args log told said ∧
      case.Stands hash log said judged.kernels ∧ case.Report hash said judged

/-- D9: under a profile that names its kernels by the rule there is no cause iff nothing has changed
+ what the checkers said, as it is told, amounts to a yes. -/
def Weighs : Prop := ∀ (profile : Fvapi.Verify.Profile) checks unchanged,
  FvapiSpec.Profile.RunSetOk .caller (profile.kernels.map (·.id)) →
    ((weigh profile checks unchanged).1 = [] ↔
      unchanged = true ∧ Convinces profile checks (weigh profile checks unchanged).2.1)

/-- U2 P3 (`fvapi dev replay` rests on it too): no cause + a pass = the facts hold, one as the
other. -/
def Judges : Prop := ∀ expected facts runs,
  ((Fvapi.Verify.Replay.judge expected facts runs).1 = [] ↔ Amounts expected facts runs) ∧
    ((Fvapi.Verify.Replay.judge expected facts runs).2 = .pass ↔ Amounts expected facts runs)

/-- E: what is told of a hit, of an unpacked bundle, of a miss is right. -/
def Answers : Prop := ∀ (hash : Bytes → String) args log told, Tells (program hash args) log told →
  Right hash args log told

/-- B, C, D1: the world is asked for nothing else, however the run ends: what stood in the log
before a question gives the right to it. -/
def Asks : Prop := ∀ (hash : Bytes → String) args log result,
  Runs (program hash args) log result →
    ∀ before one after, log = before ++ one :: after → Allowed hash args before one.question

/-- F: the exit code; the record of a judgement, on its own or behind a hit. -/
def Ends : Prop := ∀ build told, told.exit = exit told ∧
  Records build (Report.value build told) told

end FvapiSelf.Client
