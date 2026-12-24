import Fvapi.Cli
import Fvapi.Dev

/-- The public command line alone: no developer command is registered. -/
def main (args : List String) : IO UInt32 :=
  Fvapi.Cli.run (fun _ => Fvapi.Dev.refuse) args
