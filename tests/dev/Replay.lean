import Fvapi.Dev.Replay

/-- `fvapi dev replay` alone: the shipped binary's arguments, one command linked. -/
def main : List String → IO UInt32
  | "dev" :: args => Fvapi.Dev.run [("replay", Fvapi.Dev.runReplay)] args
  | _ => Fvapi.Dev.refuse
