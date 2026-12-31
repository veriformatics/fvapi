import FvapiProof.Kit.Text

/-! The kit's reader on a whole value of the grammar: its value where the rules on depth + keys
hold, none else. -/

namespace FvapiProof.Kit

open FvapiKit FvapiSpec.Json FvapiSpec.Check

/-- Does the reader take the next text for a key? -/
def Keyed (stack : List Frame) : Prop := ∃ done rest, stack = .obj done :: rest

/-! ## Texts -/

theorem whole_value {stack : List Frame} (free : ¬ Keyed stack) (s : List Nat) :
    whole s stack = some (.after (.str s), stack) := by
  cases stack with
  | nil => rfl
  | cons frame rest =>
    cases frame with
    | obj done => exact absurd ⟨done, rest, rfl⟩ free
    | _ => rfl

theorem text_feed {cs rest : Bytes} {text : String} (h : StrLit cs text rest) {stack : List Frame}
    (free : ¬ Keyed stack) :
    feed cs .value stack = feed rest (.after (.str (codes text))) stack := by
  cases h with
  | @mk cs _ chs body =>
    show feed cs (.text []) stack = _
    rw [body_feed body, List.reverse_nil, List.nil_append, whole_value free, codes,
      String.toList_ofList]

theorem same_iff (a b : List Nat) : same a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [same]
  | cons x a ih =>
    cases b with
    | nil => simp [same]
    | cons y b =>
      rw [same, List.cons.injEq, ← ih b]
      by_cases head : x = y
      · subst head; rw [beq_yes]; simp
      · rw [beq_no head]; simp [head]

theorem key_feed {cs rest : Bytes} {text : String} (h : StrLit cs text rest) (closes : Bool)
    (done : List (List Nat × FvapiKit.Value)) (stack : List Frame) :
    feed cs (.key closes) (.obj done :: stack) =
      if codes text ∈ done.map (·.1) then none
      else feed rest .colon (.mem (codes text) done :: stack) := by
  cases h with
  | @mk cs _ chs body =>
    show feed cs (.text []) (.obj done :: stack) = _
    rw [body_feed body, List.reverse_nil, List.nil_append, codes, String.toList_ofList, whole]
    have found : (done.any fun member => same member.1 (chs.map Char.toNat)) = true ↔
        chs.map Char.toNat ∈ done.map (·.1) := by
      simp only [List.any_eq_true, List.mem_map, same_iff]
    by_cases there : chs.map Char.toNat ∈ done.map (·.1)
    · rw [found.mpr there, ite_eq_left there]; rfl
    · rw [Bool.eq_false_iff.mpr fun yes => there (found.mp yes), ite_eq_right there]; rfl

/-! ## Rules that a value alone does not show -/

/-- Are the keys of these members new to each other + to those before them? -/
def fresh (seen : List (List Nat)) : List (String × Tree) → Prop
  | [] => True
  | (key, _) :: rest => codes key ∉ seen ∧ fresh (codes key :: seen) rest

instance decideFresh : (seen : List (List Nat)) → (members : List (String × Tree)) →
    Decidable (fresh seen members)
  | _, [] => .isTrue trivial
  | seen, (key, _) :: rest =>
    have := decideFresh (codes key :: seen) rest
    inferInstanceAs (Decidable (_ ∧ _))

theorem codes_inj {a b : String} (h : codes a = codes b) : a = b :=
  String.toList_inj.mp (List.map_inj_right (fun _ _ same => Char.toNat_inj.mp same) |>.mp h)

theorem fresh_iff (seen : List (List Nat)) (members : List (String × Tree)) :
    fresh seen members ↔
      (members.map (·.1)).Nodup ∧ ∀ key ∈ members.map (·.1), codes key ∉ seen := by
  induction members generalizing seen with
  | nil => simp [fresh]
  | cons member rest ih =>
    obtain ⟨key, value⟩ := member
    rw [fresh, ih, List.map_cons, List.nodup_cons]
    constructor
    · rintro ⟨new, distinct, others⟩
      refine ⟨⟨fun again => others key again List.mem_cons_self, distinct⟩, fun other at_ => ?_⟩
      rcases List.mem_cons.mp at_ with rfl | at_
      · exact new
      · exact fun seen_ => others other at_ (List.mem_cons_of_mem _ seen_)
    · rintro ⟨⟨new, distinct⟩, others⟩
      refine ⟨others key List.mem_cons_self, distinct, fun other at_ again => ?_⟩
      rcases List.mem_cons.mp again with same | again
      · exact new (codes_inj same ▸ at_)
      · exact others other (List.mem_cons_of_mem _ at_) again

/-! ## Values -/

/-- The first byte of a value is none that the reader takes for something else. -/
theorem value_opens {cs rest : Bytes} {v : Tree} (h : ValueP cs v rest) :
    ∃ b tail, cs = b :: tail ∧ blank b.toNat = false ∧ b.toNat.beq 93 = false := by
  cases h with
  | int number =>
    cases number with
    | zero => exact ⟨_, _, rfl, rfl, rfl⟩
    | @pos d _ _ _ low top _ _ =>
      obtain ⟨white, _, nonzero, _, _⟩ := opening d low top
      have := within_iff.mp nonzero
      exact ⟨_, _, rfl, white, beq_no (by omega)⟩
    | neg _ _ _ _ => exact ⟨_, _, rfl, rfl, rfl⟩
  | str text => cases text; exact ⟨_, _, rfl, rfl, rfl⟩
  | _ => exact ⟨_, _, rfl, rfl, rfl⟩

theorem first_value {cs rest : Bytes} {xs : List Tree} (h : Elems cs xs rest)
    (stack : List Frame) : feed cs .first stack = feed cs .value stack := by
  have starts : ∃ v r, ValueP cs v r := by
    cases h with
    | last value _ => exact ⟨_, _, value⟩
    | cons value _ _ _ => exact ⟨_, _, value⟩
  obtain ⟨v, r, value⟩ := starts
  obtain ⟨b, tail, rfl, white, close⟩ := value_opens value
  have one : step b.toNat .first stack = step b.toNat .value stack := by
    show cond (blank b.toNat) _ (cond (b.toNat.beq 93) _ _) = cond (blank b.toNat) _ _
    rw [white, close]; rfl
  rw [feed_cons, feed_cons, one]

theorem deep_yes {stack : List Frame} (h : stack.length < 32) : Nat.blt stack.length 32 = true :=
  Nat.ble_eq_true_of_le h

theorem deep_no {stack : List Frame} (h : ¬ stack.length < 32) : Nat.blt stack.length 32 = false :=
  Bool.eq_false_iff.mpr fun yes => h (Nat.le_of_ble_eq_true yes)

theorem opens_array {stack : List Frame} (room : stack.length < 32) (cs : Bytes) :
    feed (0x5B :: cs) .value stack = feed cs .first (.arr [] :: stack) := by
  refine feed_step ?_ cs
  show cond (Nat.blt stack.length 32) _ _ = _
  rw [deep_yes room]; rfl

theorem shut_array {stack : List Frame} (room : ¬ stack.length < 32) (cs : Bytes) :
    feed (0x5B :: cs) .value stack = none := by
  refine feed_stop ?_ cs
  show cond (Nat.blt stack.length 32) _ _ = _
  rw [deep_no room]; rfl

theorem opens_object {stack : List Frame} (room : stack.length < 32) (cs : Bytes) :
    feed (0x7B :: cs) .value stack = feed cs (.key true) (.obj [] :: stack) := by
  refine feed_step ?_ cs
  show cond (Nat.blt stack.length 32) _ _ = _
  rw [deep_yes room]; rfl

theorem shut_object {stack : List Frame} (room : ¬ stack.length < 32) (cs : Bytes) :
    feed (0x7B :: cs) .value stack = none := by
  refine feed_stop ?_ cs
  show cond (Nat.blt stack.length 32) _ _ = _
  rw [deep_no room]; rfl

theorem free_arr (done : List FvapiKit.Value) (stack : List Frame) :
    ¬ Keyed (.arr done :: stack) := by
  rintro ⟨_, _, same⟩; cases same

theorem free_mem (key : List Nat) (done : List (List Nat × FvapiKit.Value)) (stack : List Frame) :
    ¬ Keyed (.mem key done :: stack) := by
  rintro ⟨_, _, same⟩; cases same

mutual
/-- The reader on a value: what the value is, where it keeps the rules; nothing else. -/
theorem value_feed {cs rest : Bytes} {v : Tree} (h : ValueP cs v rest) (stack : List Frame)
    (free : ¬ Keyed stack) (room : stack.length ≤ 32) :
    feed cs .value stack =
      if stack.length + depth v ≤ 32 ∧ hasDupKey v = false then feed rest (.after (kit v)) stack
      else none := by
  cases h with
  | nullLit => rw [ite_eq_left ⟨room, rfl⟩]; rfl
  | trueLit => rw [ite_eq_left ⟨room, rfl⟩]; rfl
  | falseLit => rw [ite_eq_left ⟨room, rfl⟩]; rfl
  | int number => rw [ite_eq_left ⟨room, rfl⟩, int_feed number]; rfl
  | str text => rw [ite_eq_left ⟨room, rfl⟩, text_feed text free]; rfl
  | arrEmpty white =>
    by_cases deep : stack.length < 32
    · rw [opens_array deep, ws_feed white (skip_first _), ite_eq_left ⟨deep, rfl⟩]; rfl
    · rw [shut_array deep, ite_eq_right fun good => deep good.1]
  | @arr _ _ _ xs white elems =>
    by_cases deep : stack.length < 32
    · rw [opens_array deep, ws_feed white (skip_first _), first_value elems,
        elems_feed elems [] stack deep, depth, hasDupKey, ← Nat.add_assoc]; rfl
    · rw [shut_array deep,
        ite_eq_right fun good => deep (by have := good.1; rw [depth] at this; omega)]
  | objEmpty white =>
    by_cases deep : stack.length < 32
    · rw [opens_object deep, ws_feed white (skip_key _ _), ite_eq_left ⟨deep, rfl⟩]; rfl
    · rw [shut_object deep, ite_eq_right fun good => deep good.1]
  | @obj _ _ _ ms white members =>
    by_cases deep : stack.length < 32
    · rw [opens_object deep, ws_feed white (skip_key _ _), members_feed members true [] stack deep,
        depth, hasDupKey, ← Nat.add_assoc]
      have rules : (stack.length + 1 + depthMembers ms ≤ 32 ∧ hasDupKeyMembers ms = false ∧
          fresh (List.map (·.1) ([] : List (List Nat × FvapiKit.Value))) ms) ↔
          stack.length + 1 + depthMembers ms ≤ 32 ∧
            (!decide (ms.map (·.1)).Nodup || hasDupKeyMembers ms) = false := by
        rw [fresh_iff, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq]
        exact ⟨fun ⟨a, b, c, _⟩ => ⟨a, c, b⟩, fun ⟨a, c, b⟩ => ⟨a, b, c, fun _ _ => by simp⟩⟩
      simp only [rules]; rfl
    · rw [shut_object deep,
        ite_eq_right fun good => deep (by have := good.1; rw [depth] at this; omega)]

theorem elems_feed {cs rest : Bytes} {xs : List Tree} (h : Elems cs xs rest)
    (done : List FvapiKit.Value) (stack : List Frame) (room : stack.length < 32) :
    feed cs .value (.arr done :: stack) =
      if stack.length + 1 + depthList xs ≤ 32 ∧ hasDupKeyList xs = false then
        feed rest (.after (.arr (done.reverse ++ kitList xs))) stack
      else none := by
  cases h with
  | @last _ _ _ v value close =>
    rw [value_feed value (.arr done :: stack) (free_arr _ _) room]
    show (if stack.length + 1 + depth v ≤ 32 ∧ _ then _ else _) = _
    have rules : (stack.length + 1 + depthList [v] ≤ 32 ∧ hasDupKeyList [v] = false) ↔
        stack.length + 1 + depth v ≤ 32 ∧ hasDupKey v = false := by
      simp [depthList, hasDupKeyList]
    simp only [rules]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    rw [ws_feed close (skip_after _ _)]
    show feed _ (.after (.arr (kit v :: done).reverse)) stack = _
    rw [List.reverse_cons]; rfl
  | @cons _ _ _ _ _ v vs value comma white more =>
    rw [value_feed value (.arr done :: stack) (free_arr _ _) room]
    show (if stack.length + 1 + depth v ≤ 32 ∧ _ then _ else _) = _
    have rules : (stack.length + 1 + depthList (v :: vs) ≤ 32 ∧ hasDupKeyList (v :: vs) = false) ↔
        (stack.length + 1 + depth v ≤ 32 ∧ hasDupKey v = false) ∧
          stack.length + 1 + depthList vs ≤ 32 ∧ hasDupKeyList vs = false := by
      rw [depthList, hasDupKeyList, Bool.or_eq_false_iff]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨⟨by omega, b⟩, by omega, c⟩
      · rintro ⟨⟨a, b⟩, a', c⟩; exact ⟨by omega, b, c⟩
    simp only [rules]
    by_cases good : stack.length + 1 + depth v ≤ 32 ∧ hasDupKey v = false
    · rw [ite_eq_left good, ws_feed comma (skip_after _ _)]
      show feed _ .value (.arr (kit v :: done) :: stack) = _
      rw [ws_feed white (skip_value _), elems_feed more (kit v :: done) stack room]
      simp only [good, true_and, List.reverse_cons, List.append_assoc]
      rfl
    · rw [ite_eq_right good, ite_eq_right fun all => good all.1]

theorem members_feed {cs rest : Bytes} {ms : List (String × Tree)} (h : Members cs ms rest)
    (closes : Bool) (done : List (List Nat × FvapiKit.Value)) (stack : List Frame)
    (room : stack.length < 32) :
    feed cs (.key closes) (.obj done :: stack) =
      if stack.length + 1 + depthMembers ms ≤ 32 ∧ hasDupKeyMembers ms = false ∧
          fresh (done.map (·.1)) ms then
        feed rest (.after (.obj (done.reverse ++ kitMembers ms))) stack
      else none := by
  cases h with
  | @last _ _ _ _ _ _ k v key white colon value close =>
    rw [key_feed key]
    have rules : (stack.length + 1 + depthMembers [(k, v)] ≤ 32 ∧
        hasDupKeyMembers [(k, v)] = false ∧ fresh (done.map (·.1)) [(k, v)]) ↔
        codes k ∉ done.map (·.1) ∧ stack.length + 1 + depth v ≤ 32 ∧ hasDupKey v = false := by
      simp only [depthMembers, hasDupKeyMembers, fresh, Bool.or_false, and_true, Nat.max_zero]
      exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨c, a, b⟩ => ⟨a, b, c⟩⟩
    simp only [rules]
    by_cases again : codes k ∈ done.map (·.1)
    · rw [ite_eq_left again, ite_eq_right fun all => all.1 again]
    · rw [ite_eq_right again, ws_feed white (skip_colon _)]
      show feed _ .value (.mem (codes k) done :: stack) = _
      rw [ws_feed colon (skip_value _), value_feed value _ (free_mem _ _ _) room]
      show (if stack.length + 1 + depth v ≤ 32 ∧ _ then _ else _) = _
      simp only [again, not_false_eq_true, true_and]
      refine ite_congr rfl (fun _ => ?_) fun _ => rfl
      rw [ws_feed close (skip_after _ _)]
      show feed _ (.after (.obj ((codes k, kit v) :: done).reverse)) stack = _
      rw [List.reverse_cons]; rfl
  | @cons _ _ _ _ _ _ _ _ k v ms key white colon value comma white' more =>
    rw [key_feed key]
    have rules : (stack.length + 1 + depthMembers ((k, v) :: ms) ≤ 32 ∧
        hasDupKeyMembers ((k, v) :: ms) = false ∧ fresh (done.map (·.1)) ((k, v) :: ms)) ↔
        codes k ∉ done.map (·.1) ∧ (stack.length + 1 + depth v ≤ 32 ∧ hasDupKey v = false) ∧
          stack.length + 1 + depthMembers ms ≤ 32 ∧ hasDupKeyMembers ms = false ∧
            fresh (codes k :: done.map (·.1)) ms := by
      rw [depthMembers, hasDupKeyMembers, Bool.or_eq_false_iff, fresh]
      constructor
      · rintro ⟨a, ⟨b, c⟩, d, e⟩; exact ⟨d, ⟨by omega, b⟩, by omega, c, e⟩
      · rintro ⟨d, ⟨a, b⟩, a', c, e⟩; exact ⟨by omega, ⟨b, c⟩, d, e⟩
    simp only [rules]
    by_cases again : codes k ∈ done.map (·.1)
    · rw [ite_eq_left again, ite_eq_right fun all => all.1 again]
    · rw [ite_eq_right again, ws_feed white (skip_colon _)]
      show feed _ .value (.mem (codes k) done :: stack) = _
      rw [ws_feed colon (skip_value _), value_feed value _ (free_mem _ _ _) room]
      show (if stack.length + 1 + depth v ≤ 32 ∧ _ then _ else _) = _
      by_cases good : stack.length + 1 + depth v ≤ 32 ∧ hasDupKey v = false
      · rw [ite_eq_left good, ws_feed comma (skip_after _ _)]
        show feed _ (.key false) (.obj ((codes k, kit v) :: done) :: stack) = _
        rw [ws_feed white' (skip_key _ _),
          members_feed more false ((codes k, kit v) :: done) stack room]
        simp only [again, good, not_false_eq_true, true_and, List.reverse_cons, List.append_assoc,
          List.map_cons]
        rfl
      · rw [ite_eq_right good, ite_eq_right fun all => good all.2.1]
end

/-- The whole document. -/
theorem read_text {cs : Bytes} {v : Tree} (h : Text cs v) :
    FvapiKit.read (cs.map UInt8.toNat) =
      if depth v ≤ 32 ∧ hasDupKey v = false then some (kit v) else none := by
  obtain ⟨r, r', white, value, white'⟩ := h
  show feed cs .value [] = _
  rw [ws_feed white (skip_value _),
    value_feed value [] (by rintro ⟨_, _, same⟩; cases same) (Nat.zero_le _),
    ws_feed white' (skip_after _ _)]
  show (if 0 + depth v ≤ 32 ∧ _ then _ else _) = _
  simp only [Nat.zero_add]; rfl

end FvapiProof.Kit
