import FvapiProof.Serve.Carry
import FvapiSelf.Serve

/-! The claims of domain Serve. -/
namespace FvapiProof.Serve.Claims

open Fvapi.Serve FvapiSpec.Serve

theorem keys : FvapiSelf.Serve.Keys :=
  ⟨fun _ _ => keyRead_iff, fun _ _ => founderRead_iff⟩

theorem grants : FvapiSelf.Serve.Grants := fun _ _ _ _ _ => grant_iff

theorem routes : FvapiSelf.Serve.Routes := by
  refine ⟨fun target path query => ⟨splits, ?_⟩, fun _ _ => find_iff⟩
  rintro ⟨rfl, rfl⟩
  exact splits_own target

theorem refuses : FvapiSelf.Serve.Refuses :=
  ⟨fun _ _ _ _ => early_iff,
    fun _ _ _ _ _ is size short => early_decides (early_iff.mp is) size short⟩

theorem dispatches : FvapiSelf.Serve.Dispatches :=
  ⟨fun _ _ _ _ _ _ _ => judge_iff,
    fun _ _ _ _ _ _ _ _ _ _ _ judges => run_iff (admitted_fine judges)⟩

theorem carries : FvapiSelf.Serve.Carries := by
  intro hash house input moments asked told calls turn hand lives
  obtain ⟨answers, waiting, each, serves, run, _⟩ := carried lives
  have story := (Http.follows run).1
  obtain ⟨few, beside⟩ := Http.holds run
  refine ⟨⟨answers, waiting, each, serves, story⟩, ⟨?_, fun head body want => ?_⟩,
    fun shape time => ⟨fun ask inside => ?_, fun ask inside => ?_⟩⟩
  · rcases few with few | ⟨before, said, head, length, rfl, asked, short, _⟩
    · simp only at few ⊢
      omega
    · obtain ⟨_, _, _, _, _, _, _, asked', judges⟩ := serves_let serves
      obtain ⟨_, same⟩ := Http.story_one asked asked'
      cases same
      exact Nat.le_trans (Nat.le_of_lt short) (admitted_short judges)
  · have both := beside head body want
    rw [want] at story
    obtain ⟨_, _, _, _, _, judges⟩ := serves_run serves story
    have := admitted_short judges
    simp only at both ⊢
    omega
  · obtain ⟨moment, there, _, _, _, _, _, _, short, judges, outcome, means⟩ :=
      serves_asked serves inside
    exact asks_proper shape judges (Nat.le_trans short (by decide)) rfl (time moment there)
      outcome means
  · obtain ⟨moment, there, _, _, _, _, _, _, short, judges, outcome, means⟩ :=
      serves_asked serves inside
    exact checks_proper judges short rfl (time moment there) outcome means

theorem conforms : FvapiSelf.Serve.Conforms := by
  refine ⟨fun _ _ _ => (send_iff ..).symm, fun route made => ?_,
    fun _ _ _ _ => (hand_iff ..).symm, hand_reads,
    fun route failure detail short miss kept => ?_, fun route wants => ?_⟩
  · obtain ⟨read, told⟩ := told_reads route made
    exact ⟨read, told, read_listed told⟩
  · rw [send, ite_eq_left ((conforms_iff ..).mpr (refusal_reads route failure detail short miss
      kept))]
  · rw [nobody_body]
    exact (nobody_reads route wants).2

end FvapiProof.Serve.Claims
