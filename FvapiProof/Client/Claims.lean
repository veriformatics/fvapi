import FvapiProof.Client.Ends
import FvapiProof.Client.Run

/-! The claims on the client (contract U9 part G). -/
namespace FvapiProof.Client.Claims

open Fvapi.Bundle (Bytes)
open Fvapi.Client FvapiSpec.Client

theorem told_good {hash : Bytes → String} {args : List String} {log : Log} {told : Told}
    (tells : Tells (program hash args) log told) : Good hash args log told := by
  rcases tells with run | run
  · exact (program_leads log _ run).2.2
  · exact (program_leads log _ run).2.2.good

theorem passes : FvapiSelf.Client.Passes := fun _ _ _ _ judged tells is none_ =>
  (told_good tells).2 judged is none_

theorem answers : FvapiSelf.Client.Answers := fun _ _ _ _ tells => (told_good tells).1

theorem asks : FvapiSelf.Client.Asks := fun _ _ log result run => (program_leads log result run).2.1

end FvapiProof.Client.Claims
