namespace Fvapi

/-! Each agrees with the file it is from (gate stage `meta`). -/

/-- `lakefile.lean`. -/
def version : String := "0.1.0"

/-- `lean-toolchain`: the release that this program + the library's proofs are checked with. -/
def toolchain : String := "leanprover/lean4:v4.37.1"

/-- `verify/profile.json`: what a proof is checked by before it enters the library. -/
def profile : String :=
  "sha256:f3105377faaedc46ab37106c9ae2e04ef957c9c82409d7a455bacd543f67552a"

end Fvapi
