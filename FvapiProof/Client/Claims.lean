import FvapiProof.Client.Ends
import FvapiProof.Client.Walk

/-! The claims on the client (contract U9 part G). -/
namespace FvapiProof.Client.Claims

open Fvapi.Bundle (Bytes)
open Fvapi.Client FvapiSpec.Client

theorem told_good {hash : Bytes → String} {args : List String} {log : Log} {told : Told}
    (tells : Tells (program hash args) log told) : Good hash args log told := by
  rcases tells with run | run
  · exact (program_leads log _ run).2
  · exact (program_leads log _ run).2.good

theorem told_once {hash : Bytes → String} {args : List String} {log : Log} {told : Told}
    (tells : Tells (program hash args) log told) : Once log := by
  rcases tells with run | run
  · exact (program_once run).1
  · exact (program_once run).1

theorem passes : FvapiSelf.Client.Passes := fun _ _ _ _ judged tells is none_ =>
  ⟨told_once tells, (told_good tells).2.1 judged is none_⟩

theorem certifies : FvapiSelf.Client.Certifies := fun _ _ _ one recheck tells there none_ =>
  ⟨told_once tells, (told_good tells).2.2 one recheck rfl there none_⟩

theorem answers : FvapiSelf.Client.Answers := fun _ _ _ _ tells => (told_good tells).1

theorem asks : FvapiSelf.Client.Asks := fun _ _ log result run =>
  ⟨(program_once run).1, (program_once run).2, by
    have ends := program_leads log result run
    cases result with
    | ok => exact ends.1
    | error => exact ends.1⟩

end FvapiProof.Client.Claims
