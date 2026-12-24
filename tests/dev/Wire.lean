import Fvapi.Dev
import Fvapi.Wire.Dev

/-- `fvapi dev wire` alone: the shipped binary's arguments, one command linked. -/
def main : List String → IO UInt32
  | "dev" :: args => Fvapi.Dev.run [("wire", Fvapi.Wire.Dev.run)] args
  | _ => Fvapi.Dev.refuse
