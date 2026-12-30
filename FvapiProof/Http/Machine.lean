import FvapiProof.Http.Story
import Fvapi.Http.Machine

/-! The machine of a connection against the story (domain Http, claims `Follows`, `Holds`). -/
namespace FvapiProof.Http

open Fvapi.Http FvapiSpec.Http

/-- `Fvapi.Http.Machine` as the reviewed text speaks of a machine. -/
abbrev machine : Machine Turn :=
  ⟨Fvapi.Http.start, Turn.say, Turn.want, Turn.received, Turn.answered⟩

/-! ## Texts -/

theorem list_bytes (text : Bytes) : text.toByteArray.data.toList = text := by
  rw [List.data_toByteArray]

theorem bytes_append (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  rw [ByteArray.data_append, Array.toList_append]

theorem bytes_length (a : ByteArray) : a.data.toList.length = a.size := by
  rw [Array.length_toList]
  rfl

theorem bytes_empty {a : ByteArray} : a.isEmpty = true ↔ a.data.toList = [] := by
  rw [← List.length_eq_zero_iff, bytes_length, ByteArray.isEmpty]
  exact beq_iff_eq

theorem bytes_front (a : ByteArray) (n : Nat) :
    (a.extract 0 n).data.toList = a.data.toList.take n := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop, List.drop_zero,
    Nat.sub_zero]

theorem bytes_back (a : ByteArray) (n : Nat) :
    (a.extract n a.size).data.toList = a.data.toList.drop n := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (by rw [List.length_drop, bytes_length]; exact Nat.le_refl _)]

theorem replyText_said (method : Bytes) (reply : Reply) (close : Bool) :
    (replyText method reply close).data.toList = said method reply close := by
  unfold replyText said
  split
  · rw [list_bytes]
  · rw [bytes_append, list_bytes]

/-! ## Where a turn stands -/

inductive Stands (input : Bytes) : List Answer → Bytes → Turn → Prop
  | head {answers : List Answer} {told : Bytes} {held say : ByteArray} :
      Onto input answers told held.data.toList → (∀ n ≤ held.size, ¬At held.data.toList n) →
      held.size < headLimit → Stands input answers told
        ⟨held, .head held.size, say, .receive (if held.isEmpty then .idle else .head)⟩
  | judged {answers : List Answer} {told pending : Bytes} {held say : ByteArray} {head : Head}
      {frame : Frame} : Onto input answers told pending →
      Begins pending head frame held.data.toList →
      Stands input answers told ⟨held, .judged head frame, say, .judge head frame.length⟩
  | body {answers : List Answer} {told pending : Bytes} {held say : ByteArray} {head : Head}
      {frame : Frame} : Onto input answers told pending →
      Begins pending head frame held.data.toList → held.size < frame.length →
      Stands input (answers ++ [.take]) (told ++ letsIn frame)
        ⟨held, .body head frame, say, .receive (.body (frame.length - held.size))⟩
  | running {answers : List Answer} {told pending rest : Bytes} {held body say : ByteArray}
      {head : Head} {frame : Frame} : Onto input answers told pending →
      Begins pending head frame rest → frame.length ≤ rest.length →
      body.data.toList = rest.take frame.length → held.data.toList = rest.drop frame.length →
      Stands input (answers ++ [.take]) (told ++ letsIn frame)
        ⟨held, .running head frame, say, .run head body⟩
  | over {answers : List Answer} {told : Bytes} {held say : ByteArray} :
      Story input answers told .close → Stands input answers told ⟨held, .over, say, .close⟩

theorem still_open {held : ByteArray} (none : ∀ n ≤ held.size, ¬At held.data.toList n) :
    ¬Ended held.data.toList := by
  intro ended
  obtain ⟨n, _, own⟩ := ended_iff.mp ended
  exact none n (bytes_length held ▸ (at_four own).2) own

theorem Stands.story {input told : Bytes} {answers : List Answer} {turn : Turn}
    (stands : Stands input answers told turn) : Story input answers told turn.want := by
  cases stands with
  | @head _ _ held _ onto none short =>
    have := onto.here (.waits (still_open none) (bytes_length held ▸ short))
    have same : (if held.isEmpty then Phase.idle else .head) =
        if held.data.toList = [] then .idle else .head := by
      by_cases empty : held.data.toList = []
      · rw [ite_eq_left empty, ite_eq_left (bytes_empty.mpr empty)]
      · rw [ite_eq_right empty, ite_eq_right fun h => empty (bytes_empty.mp h)]
    simp only [List.append_nil] at this
    simpa only [same] using this
  | judged onto begins => simpa using onto.here (.asks begins)
  | @body _ _ _ held _ _ frame onto begins short =>
    have := onto.here (.lets begins (bytes_length held ▸ short))
    rwa [bytes_length held] at this
  | running onto begins long body => exact onto.here (.runs begins long body)
  | over story => exact story

/-! ## The steps -/

theorem look_stands {input all : Bytes} {answers : List Answer} {say held : ByteArray}
    {scanned : Nat} (onto : Onto input answers (all ++ say.data.toList) held.data.toList)
    (none : ∀ n ≤ scanned, ¬At held.data.toList n) :
    Stands input answers (all ++ (look say held scanned).say.data.toList)
      (look say held scanned) := by
  unfold look
  have far : ∀ {n}, At held.data.toList n → scanned - 3 + 4 ≤ n := by
    intro n own
    have := (at_four own).1
    have := Nat.lt_of_not_le fun less => none n less own
    omega
  split
  · rename_i size is
    obtain ⟨there, _, short, _, first⟩ := emptyLine_some is
    have : size ≤ held.size ∧ size ≤ headLimit := by omega
    split
    · rename_i head frame read
      obtain ⟨spells, frames⟩ := readHead_iff.mp read
      rw [bytes_front] at spells
      refine .judged onto ⟨_, ?_, ?_, spells, frames⟩
      · rw [bytes_back, List.take_append_drop]
      · rw [List.length_take]
        omega
    · rename_i no
      simp only [ending, bytes_append, replyText_said, ← List.append_assoc]
      refine .over ?_
      have := onto.here (.broken (ended_iff.mpr ⟨size, this.2, there⟩) ?_)
      · simpa only [List.append_nil] using this
      · rintro ⟨head, frame, rest, text, is, _, spells, frames⟩
        have own : At held.data.toList text.length :=
          is ▸ (at_append (Nat.le_refl _)).mpr (spells_ends spells)
        have less := first _ (far own) own
        have more := spells_first (rest := rest) spells (is ▸ there)
        have same : (held.extract 0 size).data.toList = text := by
          rw [bytes_front, is, Nat.le_antisymm less more, List.take_left]
        rw [readHead_iff.mpr ⟨same ▸ spells, frames⟩] at no
        exact absurd no (Option.some_ne_none _)
  · rename_i no
    have clear := emptyLine_none no (Nat.min_le_left _ _)
    split
    · rename_i long
      simp only [ending, bytes_append, replyText_said, ← List.append_assoc]
      refine .over ?_
      have := onto.here (.large ?_ (by rwa [bytes_length]))
      · simpa only [List.append_nil] using this
      · intro ended
        obtain ⟨n, short, own⟩ := ended_iff.mp ended
        exact clear n (far own) (by omega) own
    · rename_i short
      refine .head onto (fun n inside own => ?_) (Nat.lt_of_not_le short)
      exact clear n (far own) (by omega) own

theorem gather_stands {input all told pending : Bytes} {answers : List Answer}
    {say held : ByteArray} {head : Head} {frame : Frame}
    (onto : Onto input answers told pending) (begins : Begins pending head frame held.data.toList)
    (whole : all ++ say.data.toList = told ++ letsIn frame) :
    Stands input (answers ++ [.take]) (all ++ (gather say held head frame).say.data.toList)
      (gather say held head frame) := by
  unfold gather
  split
  · rename_i same
    simp only [whole]
    refine .running onto begins (by rw [bytes_length, same]; exact Nat.le_refl _) ?_ ?_
    · rw [List.take_of_length_le (by rw [bytes_length, same]; exact Nat.le_refl _)]
    · rw [List.drop_of_length_le (by rw [bytes_length, same]; exact Nat.le_refl _)]
      rfl
  · split
    · rename_i _ more
      simp only [whole]
      exact .running onto begins (by rw [bytes_length]; omega) (bytes_front _ _) (bytes_back _ _)
    · simp only [whole]
      exact .body onto begins (by omega)

theorem run_stands {input told : Bytes} {answers : List Answer} {turn : Turn}
    (run : Run machine input answers told turn) : Stands input answers told turn := by
  induction run with
  | start =>
    exact look_stands (all := []) (say := .empty) (held := .empty) (scanned := 0) onto_start
      fun n none own => by have := (at_four own).1; omega
  | @received _ _ _ _ _ piece _ wants _ _ ih =>
    cases ih with
    | @head _ _ held _ onto none _ =>
      refine look_stands (say := .empty) ?_ ?_
      · have := onto.grows piece.data.toList
        rw [bytes_append]
        simpa using this
      · intro n inside
        rw [bytes_append, at_append (bytes_length held ▸ inside)]
        exact none n inside
    | judged => simp at wants
    | body onto begins _ =>
      refine gather_stands (say := .empty) (onto.grows piece.data.toList) ?_ (by simp)
      rw [bytes_append]
      exact begins_more begins _
    | running => simp at wants
    | over => simp at wants
  | @answered _ _ _ _ answer _ fits ih =>
    cases ih with
    | head => exact fits.elim
    | @judged _ _ _ held _ head frame onto begins =>
      cases answer with
      | take =>
        refine gather_stands onto (by rw [bytes_append]; exact begins) ?_
        unfold letsIn
        split
        · rw [list_bytes]
        · rfl
      | reply reply =>
        simp only [Turn.answered]
        split
        · rename_i last
          simp only [ending, replyText_said]
          exact .over (onto.here (.refused begins last))
        · rename_i goes
          refine look_stands ?_ fun n none own => by have := (at_four own).1; omega
          rw [replyText_said]
          exact onto.passes begins goes
    | body => exact fits.elim
    | @running _ _ _ rest held _ _ head frame onto begins long _ behind =>
      cases answer with
      | take => exact fits.elim
      | reply reply =>
        simp only [Turn.answered]
        split
        · rename_i last
          simp only [ending, replyText_said]
          have := onto.here (.ends begins long last)
          exact .over (by simpa using this)
        · rename_i goes
          refine look_stands ?_ fun n none own => by have := (at_four own).1; omega
          rw [replyText_said, behind]
          exact onto.goesOn begins long goes
    | over => exact fits.elim

/-- What a machine said + wants is the story's, which has one for each. -/
theorem follows {input told : Bytes} {answers : List Answer} {turn : Turn}
    (run : Run machine input answers told turn) : Story input answers told turn.want ∧
      ∀ told' want, Story input answers told' want → told' = told ∧ want = turn.want :=
  have own := (run_stands run).story
  ⟨own, fun _ _ other => story_one other own⟩

/-! ## What a turn keeps -/

def Kept (turn : Turn) : Prop :=
  (turn.held.size ≤ 81920 ∨
    ∃ head frame, turn.stage = .body head frame ∧ turn.held.size < frame.length) ∧
  ∀ head body, turn.want = .run head body → turn.held.size + body.size ≤ max 81920 body.size

theorem look_kept {say held : ByteArray} {scanned : Nat} (few : held.size ≤ 81920) :
    Kept (look say held scanned) := by
  unfold look
  split
  · split
    · refine ⟨.inl ?_, fun _ _ no => by simp at no⟩
      simp only [ByteArray.size_extract]
      omega
    · exact ⟨.inl (Nat.zero_le _), fun _ _ no => by simp [ending] at no⟩
  · split
    · exact ⟨.inl (Nat.zero_le _), fun _ _ no => by simp [ending] at no⟩
    · exact ⟨.inl few, fun _ _ no => by simp at no⟩

theorem gather_kept {say held : ByteArray} {head : Head} {frame : Frame}
    (few : held.size ≤ max 81920 frame.length) : Kept (gather say held head frame) := by
  unfold gather
  split
  · refine ⟨.inl (Nat.zero_le _), fun _ _ is => ?_⟩
    simp only [Want.run.injEq] at is
    rw [← is.2]
    simp only [ByteArray.size_empty]
    omega
  · split
    · refine ⟨.inl ?_, fun _ _ is => ?_⟩
      · simp only [ByteArray.size_extract]
        omega
      · simp only [Want.run.injEq] at is
        rw [← is.2]
        simp only [ByteArray.size_extract]
        omega
    · exact ⟨.inr ⟨head, frame, rfl, by simp only; omega⟩, fun _ _ no => by simp at no⟩

theorem kept {input told : Bytes} {answers : List Answer} {turn : Turn}
    (run : Run machine input answers told turn) : Kept turn := by
  induction run with
  | start => exact look_kept (Nat.zero_le _)
  | @received _ _ _ _ phase piece before wants _ most ih =>
    have stands := run_stands before
    cases stands with
    | @head _ _ held _ _ _ short =>
      refine look_kept ?_
      have : phase.most = 65536 := by
        simp only [Want.receive.injEq] at wants
        rw [← wants]
        split <;> rfl
      rw [ByteArray.size_append]
      have : headLimit = 16384 := rfl
      omega
    | judged => simp at wants
    | body _ _ short =>
      refine gather_kept ?_
      simp only [Want.receive.injEq] at wants
      rw [← wants, Phase.most] at most
      rw [ByteArray.size_append]
      omega
    | running => simp at wants
    | over => simp at wants
  | @answered _ _ _ _ answer before fits ih =>
    have stands := run_stands before
    cases stands with
    | head => exact fits.elim
    | @judged _ _ _ held =>
      have few : held.size ≤ 81920 := by
        rcases ih.1 with few | ⟨_, _, no, _⟩
        · exact few
        · simp at no
      cases answer with
      | take =>
        refine gather_kept ?_
        have none : ∀ n, (ByteArray.emptyWithCapacity n).size = 0 := fun _ => rfl
        rw [ByteArray.size_append, none]
        omega
      | reply reply =>
        simp only [Turn.answered]
        split
        · exact ⟨.inl (Nat.zero_le _), fun _ _ no => by simp [ending] at no⟩
        · exact look_kept few
    | body => exact fits.elim
    | @running _ _ _ _ held =>
      have few : held.size ≤ 81920 := by
        rcases ih.1 with few | ⟨_, _, no, _⟩
        · exact few
        · simp at no
      cases answer with
      | take => exact fits.elim
      | reply reply =>
        simp only [Turn.answered]
        split
        · exact ⟨.inl (Nat.zero_le _), fun _ _ no => by simp [ending] at no⟩
        · exact look_kept few
    | over => exact fits.elim

/-- What waits for a body has the verdict on its head behind it. -/
theorem holds {input told : Bytes} {answers : List Answer} {turn : Turn}
    (run : Run machine input answers told turn) :
    (turn.held.size ≤ 81920 ∨ ∃ before said head length, answers = before ++ [.take] ∧
      Story input before said (.judge head length) ∧ turn.held.size < length ∧
      turn.want = .receive (.body (length - turn.held.size))) ∧
    ∀ head body, turn.want = .run head body → turn.held.size + body.size ≤ max 81920 body.size := by
  obtain ⟨few, beside⟩ := kept run
  refine ⟨?_, beside⟩
  rcases few with few | ⟨head, frame, stage, _⟩
  · exact .inl few
  · cases run_stands run with
    | body onto begins short =>
      have asked := onto.here (.asks begins)
      rw [List.append_nil] at asked
      exact .inr ⟨_, _, _, _, rfl, asked, short, rfl⟩
    | head | judged | running | over => simp at stage

end FvapiProof.Http
