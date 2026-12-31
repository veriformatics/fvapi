import FvapiProof.Check.Certify
import FvapiProof.Check.Gives
import FvapiProof.Check.Reads
import FvapiProof.Check.Run
import FvapiProof.Check.Statement
import FvapiProof.Check.Taken
import FvapiProof.Kit.Reads

/-! Domain Check's claims whose statements stand in `FvapiSpec/Check.lean` +
`FvapiSpec/Check/Statement.lean`, + how a verdict is known (contract `docs/contracts/U10-check.md`
H1–H5). -/
namespace FvapiProof.Check.Claims

theorem reads : FvapiSelf.Check.Reads := FvapiProof.Kit.reads

theorem cuts : FvapiSelf.Check.Cuts := FvapiProof.Check.cuts

theorem prints : FvapiSelf.Check.Prints := FvapiProof.Check.prints

theorem states : FvapiSelf.Check.States := FvapiProof.Check.Statement.states

theorem labels : FvapiSelf.Check.Labels :=
  ⟨fun tried _ => ⟨fun is => is ▸ known_by tried, known_once (known_by tried)⟩,
    fun _ _ _ _ _ _ log out rule runs => by
      have holds := certifying_ends rule log out runs
      cases out with
      | error => exact holds.elim
      | ok result => exact ⟨result, rfl, holds⟩⟩

end FvapiProof.Check.Claims
