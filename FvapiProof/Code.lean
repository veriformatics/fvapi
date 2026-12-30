import FvapiProof.Code.Record
import FvapiProof.Code.Near

/-! The claims of domain `Code` (`FvapiSelf/Code.lean`): `reads`, `knows` = `Record.lean`;
`writes`, `returns`, `differs`, `nearest` = `Near.lean`. -/
namespace FvapiProof.Code

theorem same : FvapiSelf.Code.Same := by
  intro file file' m m' source source' function function' own holds read holds' read' is
  obtain ⟨a, taken, rfl⟩ := source_ok read
  obtain rfl := module_one (module_sound taken) holds
  obtain ⟨b, taken', rfl⟩ := source_ok read'
  obtain rfl := module_one (module_sound taken') holds'
  have first := listing_is (file := file) a function
  rw [is] at first
  have second := listing_is (file := file') b function'
  constructor
  · rintro ⟨other, there, same⟩
    rw [there] at second
    have second : some (thingsOf other, other.text.data.toList) = _ := second
    rw [same] at second
    exact listing_same first.symm second.symm
  · intro code
    obtain ⟨things, there⟩ := listing_carries first.symm code
    rw [there] at second
    cases run : (Fvapi.Code.Source.of file' b).listing function' with
    | error cause => rw [run] at second; cases second
    | ok other =>
      rw [run] at second
      have second : some (thingsOf other, other.text.data.toList) = some (things, _) := second
      injection second with second
      injection second with _ text
      exact ⟨other, rfl, ByteArray.ext (Array.toList_inj.mp text)⟩

end FvapiProof.Code
