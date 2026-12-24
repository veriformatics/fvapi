/-! Developer commands (`fvapi dev …`): fvapi's own verification tooling, outside the public
CLI surface of `docs/api.md`. Exit codes: 0 valid / pass, 1 invalid / fail, 2 usage. Each
executable's root names the commands it links, so a narrow test binary depends on one alone. -/

namespace Fvapi.Dev

def usage : String :=
  "usage: fvapi dev profile --profile FILE --scope caller|service [--runtime] [--json]\n" ++
  "       fvapi dev replay --package DIR --inventory FILE --profile FILE " ++
    "--expected-source DIR --axioms a,b,c [--json]\n"

/-- A command's name + what it does with the arguments after it. -/
abbrev Command := String × (List String → IO UInt32)

def refuse : IO UInt32 := do
  IO.eprint usage
  return 2

/-- The command the first argument names; an unregistered one exits 2. -/
def run (commands : List Command) : List String → IO UInt32
  | name :: rest => (commands.lookup name).elim refuse (· rest)
  | [] => refuse

end Fvapi.Dev
