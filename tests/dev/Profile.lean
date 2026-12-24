import Fvapi.Dev.Profile

/-- `fvapi dev profile` alone: the shipped binary's arguments, one command linked. -/
def main : List String → IO UInt32
  | "dev" :: args => Fvapi.Dev.run [("profile", Fvapi.Dev.runProfile)] args
  | _ => Fvapi.Dev.refuse
