import FvapiSelf.Bundle
import FvapiProof.Bundle.Rules

/-! The claims on the bundles' format. -/
namespace FvapiProof.Bundle.Claims

open Fvapi.Bundle
open Fvapi.Bundle.Archive
open FvapiSpec.Bundle (Proper blocks)
open FvapiProof.Bundle

theorem writes : FvapiSelf.Bundle.Writes := write_words

theorem reads : FvapiSelf.Bundle.Reads := by
  intro bytes content
  suffices Archive.read bytes = .ok content ↔ Proper content ∧ write content = bytes by
    rw [this]
    refine and_congr_right fun _ => ⟨fun same => ?_, fun same => oct_inj ?_⟩
    · rw [← same]; exact write_words content
    · rw [write_words]; exact same.symm
  constructor
  · intro taken
    rw [Archive.read] at taken
    split at taken
    · cases taken
    · split at taken
      · cases taken
      · rename_i found files_
        split at taken
        · cases taken
        · rename_i rules
          cases taken
          obtain ⟨stands, -⟩ := files_only (Nat.zero_le _) files_
          refine ⟨(ruled_iff content).mp rules, oct_inj ?_⟩
          rw [oct_write, ← stands, List.drop_zero]
  · rintro ⟨proper, rfl⟩
    have good := proper_good proper
    have size := write_size good
    have small := proper.size
    have within : ¬ limit < (write content).size := by rw [size, limit]; omega
    have found := files_write good proper.count (start := 0) (bytes := write content)
      (by rw [List.drop_zero, oct_write])
    have rules := (ruled_iff content).mpr proper
    simp only [Archive.read, within, ite_false, most, found, rules]

theorem ordinary : FvapiSelf.Bundle.Ordinary := by
  intro content proper
  have good := proper_good proper
  rw [← write_words, oct_write, FvapiSpec.Ustar.members]
  apply ordinary_from good
  rw [List.length_append, final_length, flat_length good]
  have most : 512 * content.length ≤
      (content.map fun file => 512 + blocks file.bytes.size).sum := by
    clear proper good
    induction content with
    | nil => simp
    | cons file rest more => rw [List.map_cons, List.sum_cons, List.length_cons]; omega
  omega

end FvapiProof.Bundle.Claims
