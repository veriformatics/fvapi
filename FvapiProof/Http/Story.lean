import FvapiProof.Http.Ends
import FvapiProof.Http.Frame

/-! The story of a connection has one text + one want (domain Http, claim `Follows`). -/
namespace FvapiProof.Http

open Fvapi.Http FvapiSpec.Http

theorem begins_ends {input rest : Bytes} {head : Head} {frame : Frame}
    (is : Begins input head frame rest) : Ended input := by
  obtain ⟨text, rfl, short, spells, _⟩ := is
  exact ended_iff.mpr ⟨_, short, (at_append (Nat.le_refl _)).mpr (spells_ends spells)⟩

/-- Bytes behind a message change nothing about it. -/
theorem begins_more {input rest : Bytes} {head : Head} {frame : Frame}
    (is : Begins input head frame rest) (tail : Bytes) :
    Begins (input ++ tail) head frame (rest ++ tail) := by
  obtain ⟨text, rfl, fine⟩ := is
  exact ⟨text, List.append_assoc _ _ _, fine⟩

theorem begins_one {input rest rest' : Bytes} {head head' : Head} {frame frame' : Frame}
    (one : Begins input head frame rest) (other : Begins input head' frame' rest') :
    head = head' ∧ frame = frame' ∧ rest = rest' := by
  obtain ⟨text, rfl, _, spells, frames⟩ := one
  obtain ⟨text', same, _, spells', frames'⟩ := other
  have less : text.length ≤ text'.length := spells_first spells
    (same ▸ (at_append (Nat.le_refl _)).mpr (spells_ends spells'))
  have more : text'.length ≤ text.length := spells_first spells'
    (same ▸ (at_append (Nat.le_refl _)).mpr (spells_ends spells))
  obtain ⟨rfl, rfl⟩ := List.append_inj same (by omega)
  obtain rfl := spells_one spells spells'
  exact ⟨rfl, Option.some.inj ((frame_iff.mpr frames).symm.trans (frame_iff.mpr frames')), rfl⟩

theorem story_one {input out out' : Bytes} {answers : List Answer} {want want' : Want}
    (one : Story input answers out want) (other : Story input answers out' want') :
    out = out' ∧ want = want' := by
  induction one generalizing out' want' with
  | waits still short =>
    cases other with
    | waits => exact ⟨rfl, rfl⟩
    | large _ long => omega
    | broken ended => exact absurd ended still
    | asks begins => exact absurd (begins_ends begins) still
  | large still long =>
    cases other with
    | waits _ short => omega
    | large => exact ⟨rfl, rfl⟩
    | broken ended => exact absurd ended still
    | asks begins => exact absurd (begins_ends begins) still
  | broken ended no =>
    cases other with
    | waits still => exact absurd ended still
    | large still => exact absurd ended still
    | broken => exact ⟨rfl, rfl⟩
    | asks begins => exact absurd ⟨_, _, _, begins⟩ no
  | asks begins =>
    cases other with
    | waits still => exact absurd (begins_ends begins) still
    | large still => exact absurd (begins_ends begins) still
    | broken _ no => exact absurd ⟨_, _, _, begins⟩ no
    | asks begins' =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      exact ⟨rfl, rfl⟩
  | refused begins last =>
    cases other with
    | refused begins' =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      exact ⟨rfl, rfl⟩
    | passes begins' goes =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      exact absurd last goes
  | passes begins goes _ ih =>
    cases other with
    | refused begins' last =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      exact absurd last goes
    | passes begins' _ story =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      obtain ⟨rfl, rfl⟩ := ih story
      exact ⟨rfl, rfl⟩
  | lets begins short =>
    cases other with
    | lets begins' =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      exact ⟨rfl, rfl⟩
    | runs begins' long =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      omega
  | runs begins long body =>
    cases other with
    | lets begins' short =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      omega
    | runs begins' _ body' =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      obtain rfl := ByteArray.ext (Array.toList_inj.mp (body.trans body'.symm))
      exact ⟨rfl, rfl⟩
  | ends begins long last =>
    cases other with
    | ends begins' =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      exact ⟨rfl, rfl⟩
    | goesOn begins' _ goes =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      exact absurd last goes
  | goesOn begins long goes _ ih =>
    cases other with
    | ends begins' _ last =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      exact absurd last goes
    | goesOn begins' _ _ story =>
      obtain ⟨rfl, rfl, rfl⟩ := begins_one begins begins'
      obtain ⟨rfl, rfl⟩ := ih story
      exact ⟨rfl, rfl⟩

/-! ## The place that a machine has reached -/

/-- Behind so much of a story it goes on with what is pending. -/
def Onto (input : Bytes) (answers : List Answer) (told pending : Bytes) : Prop :=
  ∀ tail more out want, Story (pending ++ tail) more out want →
    Story (input ++ tail) (answers ++ more) (told ++ out) want

theorem onto_start : Onto [] [] [] [] := fun _ _ _ _ story => story

theorem Onto.here {input told pending out : Bytes} {answers now : List Answer} {want : Want}
    (onto : Onto input answers told pending) (story : Story pending now out want) :
    Story input (answers ++ now) (told ++ out) want := by
  have := onto [] now out want (by simpa using story)
  simpa using this

theorem Onto.grows {input told pending : Bytes} {answers : List Answer}
    (onto : Onto input answers told pending) (piece : Bytes) :
    Onto (input ++ piece) answers told (pending ++ piece) := by
  intro tail more out want story
  have := onto (piece ++ tail) more out want (by rwa [← List.append_assoc])
  rwa [← List.append_assoc] at this

theorem Onto.passes {input told pending rest : Bytes} {answers : List Answer} {head : Head}
    {frame : Frame} {reply : Reply} (onto : Onto input answers told pending)
    (begins : Begins pending head frame rest)
    (goes : ¬(reply.last ∨ frame.close ∨ frame.length ≠ 0)) :
    Onto input (answers ++ [.reply reply]) (told ++ said head.method reply false) rest := by
  intro tail more out want story
  have := onto tail _ _ want (.passes (begins_more begins tail) goes story)
  simpa using this

theorem Onto.goesOn {input told pending rest : Bytes} {answers : List Answer} {head : Head}
    {frame : Frame} {reply : Reply} (onto : Onto input answers told pending)
    (begins : Begins pending head frame rest) (long : frame.length ≤ rest.length)
    (goes : ¬(reply.last ∨ frame.close)) :
    Onto input (answers ++ [.take] ++ [.reply reply])
      (told ++ letsIn frame ++ said head.method reply false) (rest.drop frame.length) := by
  intro tail more out want story
  have := onto tail _ _ want (.goesOn (begins_more begins tail)
    (by rw [List.length_append]; omega) goes
    (by rw [List.drop_append_of_le_length long]; exact story))
  simpa using this

end FvapiProof.Http
