import Fvapi.Dev
import Fvapi.Sys.Fsync.Dev

/-- `fvapi dev fsync` alone: the shipped binary's arguments, one command linked. -/
def main : List String → IO UInt32
  | "dev" :: args => Fvapi.Dev.run [("fsync", Fvapi.Sys.Fsync.Dev.run)] args
  | _ => Fvapi.Dev.refuse
