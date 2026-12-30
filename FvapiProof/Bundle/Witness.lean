import FvapiProof.Bundle.Claims
import FvapiProof.Bundle.Plan

/-! The claims on archives + plans speak of something: three files in two directories, one of them
empty, keep every rule. (A manifest's scalars are read by `String.splitOn`, which the kernel cannot
run: its witness = the bundles that the gate's test has read, `tests/bundle/`.) -/
namespace FvapiProof.Bundle.Witness

open Fvapi.Bundle
open FvapiSpec.Bundle (Proper)

def content : Content :=
  [⟨"manifest.json", "{}".toUTF8⟩, ⟨"LICENSES/Apache-2.0.txt", "terms".toUTF8⟩,
    ⟨"Small/One.lean", .empty⟩]

theorem proper : Proper content := by
  have right : (Archive.ruled content).isOk = true := by decide +kernel
  exact (ruled_iff content).mp (by
    cases found : Archive.ruled content with
    | ok _ => rfl
    | error _ => rw [found] at right; cases right)

/-- Its archive is read, by the reader + by an ordinary one, + unpacks. -/
theorem read : Archive.read (Archive.write content) = .ok content :=
  (Claims.reads _ _).mpr ⟨proper, Claims.writes content⟩

theorem ordinary : FvapiSpec.Ustar.members (FvapiSpec.Bundle.archive content) =
    some (content.map FvapiSpec.Bundle.member) := Claims.ordinary content proper

theorem unpacks : ∃ disk, FvapiSpec.Bundle.Disk.Runs {} (plan content) disk ∧
    FvapiSpec.Bundle.Unpacked content disk := (Claims.plans content proper).1

end FvapiProof.Bundle.Witness
