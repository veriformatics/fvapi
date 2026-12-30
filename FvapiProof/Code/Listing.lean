import Fvapi.Code.Listing
import FvapiProof.Code.Module
import FvapiProof.Code.Same

/-! The listing that the program writes = the reviewed one: its numbers are those of first mention,
its bytes the pieces of every description. -/
namespace FvapiProof.Code

open FvapiSpec.Code (Piece meet spell)
open FvapiSpec.Near (space thing)
open Fvapi.Code

variable {α β : Type} {file : ByteArray}

/-! ## Words -/

theorem short_same (n : Nat) : short n = FvapiSpec.Code.short n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [short, FvapiSpec.Code.short]
    split
    · rfl
    · rw [ih (n / 128) (by omega)]

theorem blob_same (bytes : List UInt8) : blob bytes = FvapiSpec.Code.text bytes := by
  simp only [blob, FvapiSpec.Code.text, short_same]

def originIs (own : Origin) : FvapiSpec.Code.Origin :=
  own.map fun (source, name) => (source.data.toList, name.data.toList)

theorem origin_same (own : Origin) : origin own = FvapiSpec.Code.origin (originIs own) := by
  cases own with
  | none => rfl
  | some pair => simp only [origin, FvapiSpec.Code.origin, originIs, Option.map_some, blob_same]

theorem flag_same (own : Bool) : flag own = FvapiSpec.Code.flag own := rfl

/-! ## The listing grows by pieces -/

/-- The things of a listing in the reviewed words. -/
def thingsOf (l : Listing) : List FvapiSpec.Code.Thing := l.things.toList.map thing

/-- Each thing is found by the number that is its place. -/
def Numbered (l : Listing) : Prop := ∀ t : Thing, l.numbers[t]? =
  if thing t ∈ thingsOf l then some ((thingsOf l).idxOf (thing t)) else none

/-- These pieces were added, each thing by its number. -/
def Grows (l : Listing) (ps : List Piece) (l' : Listing) : Prop :=
  thingsOf l' = meet (thingsOf l) ps ∧
    l'.text.data.toList = l.text.data.toList ++ ps.flatMap (spell (thingsOf l')) ∧
    (Numbered l → Numbered l')

theorem Grows.none (l : Listing) : Grows l [] l := ⟨rfl, by simp, id⟩

theorem Grows.then {l l' l'' : Listing} {ps qs : List Piece} (first : Grows l ps l')
    (second : Grows l' qs l'') : Grows l (ps ++ qs) l'' := by
  refine ⟨by rw [second.1, first.1, meet_append], ?_, fun own => second.2.2 (first.2.2 own)⟩
  obtain ⟨more, grown⟩ := meet_extends (thingsOf l') qs
  have known : ∀ x, Piece.thing x ∈ ps → x ∈ thingsOf l' := fun x has =>
    first.1 ▸ meet_has has (thingsOf l)
  rw [second.2.1, first.2.1, List.flatMap_append, List.append_assoc]
  congr 2
  rw [second.1, grown, spell_extends known]

theorem data_push (bytes : ByteArray) (value : UInt8) :
    (bytes.push value).data.toList = bytes.data.toList ++ [value] := by
  cases bytes
  exact Array.toList_push

theorem data_fold (all : List UInt8) (bytes : ByteArray) :
    (all.foldl (·.push ·) bytes).data.toList = bytes.data.toList ++ all := by
  induction all generalizing bytes with
  | nil => simp
  | cons first more ih => rw [List.foldl_cons, ih, data_push, List.append_assoc]; rfl

theorem grows_byte (l : Listing) (value : UInt8) : Grows l [.byte value] (l.byte value) := by
  refine ⟨rfl, ?_, id⟩
  simp [Listing.byte, spell]

theorem grows_bytes (all : List UInt8) (l : Listing) : Grows l (all.map .byte) (l.bytes all) := by
  induction all generalizing l with
  | nil => exact .none l
  | cons first more ih => exact (grows_byte l first).then (ih (l.byte first))

theorem grows_name (l : Listing) (numbered : Numbered l) (t : Thing) :
    Grows l [.thing (thing t)] (l.name t) := by
  have number := numbered t
  unfold Listing.name
  split
  · rename_i n found
    rw [found] at number
    split at number
    · rename_i has
      injection number with number
      refine ⟨by simp only [thingsOf, meet]; exact (ite_eq_left has).symm, ?_, id⟩
      simp only [data_fold, data_push, List.flatMap_cons, List.flatMap_nil, List.append_nil, spell,
        List.append_assoc, ← short_same, number]
      rfl
    · cases number
  · rename_i none_
    rw [none_] at number
    have new : thing t ∉ thingsOf l := fun has => by rw [ite_eq_left has] at number; cases number
    have size : l.things.size = (thingsOf l).length := by simp [thingsOf]
    have things : ∀ numbers text, thingsOf ⟨l.things.push t, numbers, text⟩ =
        thingsOf l ++ [thing t] := by
      intro numbers text
      simp [thingsOf]
    have last : (thingsOf l ++ [thing t]).idxOf (thing t) = l.things.size := by
      rw [List.idxOf_append, ite_eq_right new, size, List.idxOf_cons_self, Nat.zero_add]
    refine ⟨by rw [things]; simp only [meet]; rw [ite_eq_right new], ?_, fun _ other => ?_⟩
    · rw [things]
      simp only [data_fold, data_push, List.flatMap_cons, List.flatMap_nil, List.append_nil, spell,
        List.append_assoc, ← short_same, last]
      rfl
    · rw [things]
      simp only [Std.HashMap.getElem?_insert]
      by_cases same : t = other
      · subst same
        rw [ite_eq_left (beq_self_eq_true t), last,
          ite_eq_left (List.mem_append_right _ (List.mem_singleton.mpr rfl))]
      · have apart : thing other ≠ thing t := fun h => same (thing_injective h).symm
        rw [ite_eq_right (by simpa using same), numbered other]
        simp only [List.mem_append, List.mem_singleton, apart, or_false, List.idxOf_append]
        by_cases has : thing other ∈ thingsOf l <;> simp only [has, ite_true, ite_false]

theorem grows_raw (n : Nat) : (l : Listing) → (place : Nat) →
    Grows l ((slice file place (place + n)).map .byte) (l.raw file place n) := by
  induction n with
  | zero =>
    intro l place
    rw [Nat.add_zero, slice_self]
    exact .none l
  | succ n ih =>
    intro l place
    unfold Listing.raw
    split
    · rename_i inside
      have first := slice_append (file := file) (Nat.le_succ place)
        (show place + 1 ≤ place + (n + 1) by omega)
      rw [slice_one inside] at first
      rw [← first, List.map_append]
      have rest := ih (l.byte (file[place]'inside)) (place + 1)
      rw [show place + 1 + n = place + (n + 1) by omega] at rest
      exact (grows_byte l _).then rest
    · rename_i beyond
      have : slice file place (place + (n + 1)) = [] := by
        simp only [slice]
        rw [List.drop_eq_nil_of_le (by rw [size_is]; omega), List.take_nil]
      rw [this]
      exact .none l

theorem slice_to (first last : Nat) : slice file first last =
    slice file first (first + (last - first)) := by
  simp only [slice, Nat.add_sub_cancel_left]

theorem Grows.numbered {l l' : Listing} {ps : List Piece} (own : Grows l ps l')
    (sure : Numbered l) :
    Numbered l' := own.2.2 sure

theorem grows_code (stop : Nat) : (met : List Mention) → (l : Listing) → (place : Nat) →
    Numbered l →
    Grows l (pieces file place met stop) (l.code file stop place met)
  | [], l, place, _ => by
    unfold Listing.code
    rw [pieces_none, slice_to]
    exact grows_raw _ l place
  | mention :: more, l, place, sure => by
    unfold Listing.code
    simp only [pieces]
    have before : Grows l ((slice file place mention.first).map .byte)
        (l.raw file place (mention.first - place)) := by
      rw [slice_to]
      exact grows_raw _ l place
    refine before.then ?_
    simp only [noted, List.append_assoc]
    cases mention.align with
    | none =>
      have named := grows_name _ (before.numbered sure) mention.thing
      simp only [List.nil_append]
      exact named.then (grows_code stop more _ _ (named.numbered (before.numbered sure)))
    | some align =>
      have aligned := grows_byte (l.raw file place (mention.first - place)) align
      have sure' := aligned.numbered (before.numbered sure)
      have named := grows_name _ sure' mention.thing
      simp only []
      exact aligned.then (named.then (grows_code stop more _ _ (named.numbered sure')))

/-! ## Descriptions -/

theorem picked {pick : Brings → Option α} {pick' : FvapiSpec.Code.Brings → Option β} (view : α → β)
    (same : ∀ own, pick' (bringsIs own) = (pick own).map view) :
    (fun one : FvapiSpec.Code.Import => (pick' one.brings).map (some (one.source, one.name), ·)) ∘
      importIs =
      fun one : Import => ((pick one.brings).map (some (one.source, one.name), ·)).map
        fun (from_, value) => (originIs from_, view value) := by
  funext one
  simp only [Function.comp, importIs, same]
  cases pick one.brings <;> rfl

theorem every_list (m : Module) {pick : Brings → Option α}
    {pick' : FvapiSpec.Code.Brings → Option β}
    (view : α → β) (same : ∀ own, pick' (bringsIs own) = (pick own).map view) (own : Array α) :
    (moduleIs file m).every pick' (own.toList.map view) =
      (m.every pick own).toList.map fun (from_, value) => (originIs from_, view value) := by
  simp only [FvapiSpec.Code.Module.every, Module.every, moduleIs, Array.toList_append,
    Array.toList_filterMap, Array.toList_map, List.map_append, List.map_map, List.filterMap_map,
    picked view same, List.map_filterMap]
  rfl

theorem every_same (m : Module) {pick : Brings → Option α}
    {pick' : FvapiSpec.Code.Brings → Option β}
    (view : α → β) (same : ∀ own, pick' (bringsIs own) = (pick own).map view) (own : Array α)
    (i : Nat) : ((moduleIs file m).every pick' (own.toList.map view))[i]? =
      ((m.every pick own)[i]?).map fun (from_, value) => (originIs from_, view value) := by
  rw [every_list m view same, List.getElem?_map, Array.getElem?_toList]

theorem every_length (m : Module) {pick : Brings → Option α}
    {pick' : FvapiSpec.Code.Brings → Option β}
    (view : α → β) (same : ∀ own, pick' (bringsIs own) = (pick own).map view) (own : Array α) :
    ((moduleIs file m).every pick' (own.toList.map view)).length = (m.every pick own).size := by
  rw [every_list m view same, List.length_map, Array.length_toList]

/-- The program describes a thing exactly where the reviewed module does, by the same pieces. -/
theorem describe_same (m : Module) (l : Listing) (sure : Numbered l) (t : Thing) :
    match (Source.of file m).describe l t with
    | .ok l' => ∃ ps, (moduleIs file m).describe (thing t) = some ps ∧ Grows l ps l'
    | .error _ => (moduleIs file m).describe (thing t) = none := by
  obtain ⟨kind, i⟩ := t
  cases kind with
  | function =>
    have at_ := every_same (file := file) m (pick' := FvapiSpec.Code.Brings.function?)
      (pick := Brings.function?) id
      (fun own => by cases own <;> rfl) m.functions i
    have long := every_length (file := file) m (pick' := FvapiSpec.Code.Brings.function?)
      (pick := Brings.function?) id
      (fun own => by cases own <;> rfl) m.functions
    simp only [List.map_id] at at_ long
    simp only [Source.describe, Source.of, FvapiSpec.Code.Module.describe, thing, space]
    simp only [show (moduleIs file m).functions = m.functions.toList from rfl, at_, long]
    cases found : (m.every Brings.function? m.functions)[i]? with
    | none => rfl
    | some pair =>
      obtain ⟨from_, type⟩ := pair
      simp only [Option.map_some, id, bind, Option.bind, pure]
      have head := (grows_bytes (0x01 :: origin from_) l).then
        (grows_name _ ((grows_bytes _ l).numbered sure) ⟨.type, type⟩)
      rw [← origin_same]
      cases from_ with
      | some names => exact ⟨_, rfl, head⟩
      | none =>
        have code : (moduleIs file m).code[i - ((m.every Brings.function? m.functions).size -
            m.functions.toList.length)]? =
              (m.code[i - ((m.every Brings.function? m.functions).size -
              m.functions.size)]?).map (bodyIs file) := by
          simp only [moduleIs, List.getElem?_map, Array.getElem?_toList, Array.length_toList]
        simp only [originIs, Option.map_none, Option.isSome_none, Bool.false_eq_true, ite_false,
          code]
        cases m.code[i - ((m.every Brings.function? m.functions).size - m.functions.size)]? with
        | none => rfl
        | some body =>
          simp only [Option.map_some, bodyIs]
          cases body.mentions with
          | error => rfl
          | ok met => exact ⟨_, rfl, head.then (grows_code body.last met.toList _ body.first
              (head.numbered sure))⟩
  | type =>
    simp only [Source.describe, Source.of, FvapiSpec.Code.Module.describe, thing, space, moduleIs,
      List.getElem?_map, Array.getElem?_toList]
    cases m.types[i]? with
    | none => rfl
    | some own =>
      refine ⟨_, rfl, ?_⟩
      simp only [signatureIs, ← blob_same]
      exact grows_bytes _ l
  | table =>
    have at_ := every_same (file := file) m (pick' := FvapiSpec.Code.Brings.table?)
      (pick := Brings.table?) tableIs
      (fun own => by cases own <;> rfl) m.tables i
    simp only [Source.describe, Source.of, FvapiSpec.Code.Module.describe, thing, space]
    simp only [show (moduleIs file m).tables = m.tables.toList.map tableIs from rfl, at_]
    cases (m.every Brings.table? m.tables)[i]? with
    | none => rfl
    | some own =>
      refine ⟨_, rfl, ?_⟩
      simp only [← origin_same, tableIs, ← flag_same]
      exact grows_bytes _ l
  | memory =>
    have at_ := every_same (file := file) m (pick' := FvapiSpec.Code.Brings.memory?)
      (pick := Brings.memory?) memoryIs
      (fun own => by cases own <;> rfl) m.memories i
    simp only [Source.describe, Source.of, FvapiSpec.Code.Module.describe, thing, space]
    simp only [show (moduleIs file m).memories = m.memories.toList.map memoryIs from rfl, at_]
    cases (m.every Brings.memory? m.memories)[i]? with
    | none => rfl
    | some own =>
      refine ⟨_, rfl, ?_⟩
      simp only [← origin_same, memoryIs, ← flag_same]
      exact grows_bytes _ l
  | global =>
    have at_ := every_same (file := file) m (pick' := FvapiSpec.Code.Brings.global?)
      (pick := Brings.global?) globalIs
      (fun own => by cases own <;> rfl) m.globals i
    simp only [Source.describe, Source.of, FvapiSpec.Code.Module.describe, thing, space]
    simp only [show (moduleIs file m).globals = m.globals.toList.map globalIs from rfl, at_]
    cases (m.every Brings.global? m.globals)[i]? with
    | none => rfl
    | some own =>
      refine ⟨_, rfl, ?_⟩
      simp only [← origin_same, globalIs, ← flag_same]
      exact grows_bytes _ l
  | tag =>
    have at_ := every_same (file := file) m (pick' := FvapiSpec.Code.Brings.tag?)
      (pick := Brings.tag?) id
      (fun own => by cases own <;> rfl) m.tags i
    simp only [List.map_id] at at_
    simp only [Source.describe, Source.of, FvapiSpec.Code.Module.describe, thing, space]
    simp only [show (moduleIs file m).tags = m.tags.toList from rfl, at_]
    cases (m.every Brings.tag? m.tags)[i]? with
    | none => rfl
    | some own =>
      refine ⟨_, rfl, ?_⟩
      rw [← origin_same]
      exact (grows_bytes (0x06 :: origin own.1) l).then
        (grows_name _ ((grows_bytes _ l).numbered sure) ⟨.type, own.2⟩)
  | data => exact ⟨_, rfl, grows_byte l 0x07⟩
  | element => exact ⟨_, rfl, grows_byte l 0x08⟩

/-! ## All of it -/

theorem close_says (l : Listing) : thingsOf l.close = thingsOf l ∧
    l.close.text.data.toList = l.text.data.toList ++ [0x02] ∧ (Numbered l → Numbered l.close) :=
  ⟨rfl, data_push _ _, id⟩

theorem reach_same (m : Module) : (steps k : Nat) → (l : Listing) → Numbered l →
    l.text.size ≤ mostBytes →
    match (Source.of file m).reach steps k l with
    | .ok l' => ∃ all, FvapiSpec.Code.reach (moduleIs file m).describe steps k (thingsOf l) =
        some (thingsOf l', all) ∧
        l'.text.data.toList = l.text.data.toList ++ all.flatMap (told (thingsOf l')) ∧
        l'.text.size ≤ mostBytes
    | .error _ => ∀ things all,
        FvapiSpec.Code.reach (moduleIs file m).describe steps k (thingsOf l) =
        some (things, all) → mostBytes < (l.text.data.toList ++ all.flatMap (told things)).length
  | 0, _, _, _, _ => fun _ _ h => by cases h
  | steps + 1, k, l, sure, small => by
    have at_ : (thingsOf l)[k]? = (l.things[k]?).map thing := by
      simp only [thingsOf, List.getElem?_map, Array.getElem?_toList]
    simp only [Source.reach, FvapiSpec.Code.reach, at_]
    cases l.things[k]? with
    | none => exact ⟨[], rfl, by simp, small⟩
    | some t =>
      have one := describe_same (file := file) m l sure t
      simp only [Option.map_some]
      cases described : (Source.of file m).describe l t with
      | error cause =>
        rw [described] at one
        simp only [] at one ⊢
        rw [one]
        intro _ _ h
        cases h
      | ok l₁ =>
        rw [described] at one
        obtain ⟨ps, hd, grows⟩ := one
        simp only [hd]
        have things₁ : thingsOf l₁.close = meet (thingsOf l) ps := grows.1
        have text₁ : l₁.close.text.data.toList =
            l.text.data.toList ++ told (thingsOf l₁.close) ps := by
          rw [(close_says l₁).2.1, grows.2.1, List.append_assoc]
          rfl
        have later : ∀ {out all}, FvapiSpec.Code.reach (moduleIs file m).describe steps (k + 1)
            (meet (thingsOf l) ps) = some (out, all) → told out ps = told (thingsOf l₁.close) ps :=
              by
          intro out all hr
          obtain ⟨more, grown⟩ := reach_extends hr
          rw [things₁, grown]
          simp only [told, spell_extends fun x has => meet_has has (thingsOf l)]
        by_cases large : mostBytes < l₁.close.text.size
        · rw [ite_eq_left large]
          intro things all h
          cases hr : FvapiSpec.Code.reach (moduleIs file m).describe steps (k + 1)
              (meet (thingsOf l) ps) with
          | none => simp only [hr, bind, Option.bind] at h; cases h
          | some pair =>
            simp only [hr, bind, Option.bind, pure] at h
            injection h with h
            injection h with ho ha
            subst ho ha
            rw [List.flatMap_cons, later hr, ← List.append_assoc, ← text₁, List.length_append,
              size_is]
            omega
        · rw [ite_eq_right large]
          have rest := reach_same m steps (k + 1) l₁.close (grows.2.2 sure) (Nat.le_of_not_lt large)
          rw [things₁] at rest
          cases hr' : (Source.of file m).reach steps (k + 1) l₁.close with
          | ok l' =>
            rw [hr'] at rest
            obtain ⟨all, hr, text, small'⟩ := rest
            refine ⟨ps :: all, by simp only [hr, bind, Option.bind, pure], ?_, small'⟩
            rw [text, text₁, List.flatMap_cons, later hr, List.append_assoc]
          | error cause =>
            rw [hr'] at rest
            intro things all h
            cases hr : FvapiSpec.Code.reach (moduleIs file m).describe steps (k + 1)
                (meet (thingsOf l) ps) with
            | none => simp only [hr, bind, Option.bind] at h; cases h
            | some pair =>
              simp only [hr, bind, Option.bind, pure] at h
              injection h with h
              injection h with ho ha
              subst ho ha
              have := rest _ _ hr
              rw [text₁, List.append_assoc, ← later hr] at this
              rw [List.flatMap_cons]
              exact this

/-- The program's listing of a function = the reviewed one, none where that has none. -/
theorem listing_is (m : Module) (function : Nat) :
    ((Source.of file m).listing function).toOption.map
        (fun l => (thingsOf l, l.text.data.toList)) =
      FvapiSpec.Code.listing (moduleIs file m).describe function := by
  have start := reach_same (file := file) m (mostThings + 1) 0 {
    things := #[⟨.function, function⟩]
    numbers := (∅ : Std.HashMap Thing Nat).insert ⟨.function, function⟩ 0
    text := ⟨#[0x63, 0x66, 0x31, 0x00]⟩ } (by
      intro t
      simp only [thingsOf, List.map_cons, List.map_nil, Std.HashMap.getElem?_insert,
        Std.HashMap.getElem?_empty, List.mem_singleton]
      by_cases same : (⟨.function, function⟩ : Thing) = t
      · subst same
        simp
      · have apart : thing t ≠ thing ⟨.function, function⟩ := fun h => same (thing_injective h).symm
        rw [ite_eq_right (by simpa using same), ite_eq_right apart])
    (show 4 ≤ mostBytes from by decide)
  simp only [Source.listing, FvapiSpec.Code.listing]
  cases run : (Source.of file m).reach (mostThings + 1) 0 {
    things := #[⟨.function, function⟩]
    numbers := (∅ : Std.HashMap Thing Nat).insert ⟨.function, function⟩ 0
    text := ⟨#[0x63, 0x66, 0x31, 0x00]⟩ } with
  | ok l =>
    rw [run] at start
    obtain ⟨all, hr, text, small⟩ := start
    have hr : FvapiSpec.Code.reach (moduleIs file m).describe (FvapiSpec.Code.mostThings + 1) 0
        [⟨.function, function⟩] = some (thingsOf l, all) := hr
    simp only [Except.toOption, Option.map_some, hr, bind, Option.bind, pure]
    rw [ite_eq_left]
    · rw [text]; rfl
    · have := congrArg List.length text
      rw [size_is] at this
      exact Nat.le_trans (Nat.le_of_eq this.symm) small
  | error cause =>
    rw [run] at start
    cases hr : FvapiSpec.Code.reach (moduleIs file m).describe (FvapiSpec.Code.mostThings + 1) 0
        [⟨.function, function⟩] with
    | none => rfl
    | some pair =>
      obtain ⟨things, all⟩ := pair
      have large := start things all hr
      simp only [Except.toOption, Option.map_none, bind, Option.bind, pure]
      exact (ite_eq_right (Nat.not_le_of_lt large)).symm

end FvapiProof.Code
