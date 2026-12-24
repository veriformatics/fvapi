import tests.unit.Harness
import Fvapi.Dev.Replay

def main : IO UInt32 := report [
    check "dev: replay rejects an unknown option pair before IO" fun _ =>
      let valid := ["--package", "package", "--inventory", "package/verify/claims.json",
        "--profile", "profile.json", "--expected-source", "expected-source", "--axioms", ""]
      (Fvapi.Dev.replayFlags valid).isSome &&
        (Fvapi.Dev.replayFlags (valid ++ ["--unexpected", "value"])).isNone]
