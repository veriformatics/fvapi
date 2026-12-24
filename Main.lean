import Fvapi

def main (args : List String) : IO UInt32 :=
  Fvapi.Cli.run (args := args) <| Fvapi.Dev.run [("profile", Fvapi.Dev.runProfile),
    ("replay", Fvapi.Dev.runReplay), ("fsync", Fvapi.Sys.Fsync.Dev.run),
    ("wire", Fvapi.Wire.Dev.run)]
