import FvapiRef.Store.CostInput
import Fvapi.Store.DevBudget
import FvapiProof.Store.CostBound
import FvapiProof.Store.SurfacePrivate
import FvapiRef.Store.DevBudget

/-! E-A40 C2: the μ-unit input charge (`FvapiRef/Store/CostInput.lean`). (1) `push_cap`: a string
buffer `push` reaches from the shared `""` is that literal or own with capacity ≤ 2·(size + 5);
(2) `parseStr_held`: every string body `parseStr` returns ends in a buffer within `strHeld`;
(3) `held_le`: under (2)'s capacity premise the decoded tree's μ stays within `valueHeld` — a
relation between two charge definitions, the held-memory evidence being native
(`tests/store/model/input-probe.py` M1); (4) `legacy_le`: the legacy counter
`DevBudget.retainedBytes` ≤ the input charge + its decoded command copies (`legacyDecoded`, C3's);
(5) `retainedBytes_eq` + `inputKeys_nodup` + `mem_inputKeys` + `sourcesHeld_cons`: the legacy
counter charges exactly `inputKeys` = every observed key once, one summand per key. -/

open private Fvapi.Store.DevBudget.observedKeys Fvapi.Store.DevBudget.sourceBytes
  Fvapi.Store.DevBudget.decodedBytes from FvapiRef.Store.DevBudget

namespace FvapiProof.Store.CostInput

open Fvapi.Json Fvapi.Store Fvapi.Store.Cost
open FvapiProof.Store.Cost FvapiProof.Store.CostJson FvapiProof.Store.CostBound

/-! ### (1) String buffers -/

/-- An own buffer holds capacity ≤ 2·(size + 5) (a shared one holds nothing of its own). -/
def BufOk (buf : Buf) : Prop := buf.own = true → buf.cap ≤ 2 * (buf.size + 5)

theorem emptyBuf_ok : BufOk emptyBuf := fun h => by simp [emptyBuf] at h

theorem push_ok {buf : Buf} (h : BufOk buf) (u : Nat) : BufOk (push buf u).2 := by
  intro _
  rcases buf with ⟨size, cap, own⟩
  unfold push
  cases own
  · simp only [Bool.not_false, ↓reduceIte]
    omega
  · have hc : cap ≤ 2 * (size + 5) := h rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> simp <;> omega

theorem push_size (buf : Buf) (u : Nat) : (push buf u).2.size = buf.size + u := by
  unfold push
  split
  · rfl
  · split <;> rfl

theorem push_own (buf : Buf) (u : Nat) : (push buf u).2.own = true := by
  unfold push
  split
  · rfl
  · split <;> rfl

/-- `push` of each scalar size in turn. -/
def pushAll (buf : Buf) (us : List Nat) : Buf := us.foldl (fun b u => (push b u).2) buf

theorem pushAll_ok : ∀ (us : List Nat) (buf : Buf), BufOk buf →
    BufOk (pushAll buf us) ∧ (pushAll buf us).size = buf.size + us.sum
  | [], _, h => ⟨h, by simp [pushAll]⟩
  | u :: us, buf, h => by
    obtain ⟨h₁, h₂⟩ := pushAll_ok us (push buf u).2 (push_ok h u)
    refine ⟨h₁, ?_⟩
    show (pushAll (push buf u).2 us).size = buf.size + (u :: us).sum
    rw [h₂, push_size, List.sum_cons]
    omega

theorem pushAll_own : ∀ (us : List Nat) (buf : Buf), us ≠ [] → (pushAll buf us).own = true
  | [], _, h => absurd rfl h
  | [u], buf, _ => push_own buf u
  | u :: v :: us, buf, _ => pushAll_own (v :: us) (push buf u).2 (List.cons_ne_nil _ _)

/-- (1) A buffer `push` reaches from the shared `""` is that literal or own with capacity
≤ 2·(size + 5); its size = 1 (the NUL) + the pushed UTF-8 bytes. -/
theorem push_cap (us : List Nat) :
    (pushAll emptyBuf us = emptyBuf ∨
      ((pushAll emptyBuf us).own = true ∧
        (pushAll emptyBuf us).cap ≤ 2 * ((pushAll emptyBuf us).size + 5))) ∧
      (pushAll emptyBuf us).size = 1 + us.sum := by
  obtain ⟨h₁, h₂⟩ := pushAll_ok us emptyBuf emptyBuf_ok
  refine ⟨?_, h₂⟩
  cases us with
  | nil => exact .inl rfl
  | cons u us =>
    have ho := pushAll_own (u :: us) emptyBuf (List.cons_ne_nil _ _)
    exact .inr ⟨ho, h₁ ho⟩

/-! ### (2) The buffer a string body ends in -/

/-- The buffer `parseStr b i` ends in from `buf`: `strCharge`'s trajectory, one `push` per
decoded scalar, escaped or raw. -/
def strBuf (b : ByteArray) (i : Nat) (buf : Buf) : Buf :=
  if h : i < b.size then
    let c := b[i]
    if c == 0x22 then buf
    else if c == 0x5C then
      match he : escape b (i + 1) with
      | some (ch, j) =>
        have := escape_lt he
        strBuf b j (push buf ch.utf8Size).2
      | none => buf
    else if c < 0x20 then buf
    else
      match hd : b.utf8DecodeChar? i with
      | some ch =>
        have := ch.utf8Size_pos
        strBuf b (i + ch.utf8Size) (push buf ch.utf8Size).2
      | none => buf
  else buf
termination_by b.size - i

theorem strBuf_quote {b : ByteArray} {i : Nat} {buf : Buf} (hi : i < b.size)
    (hq : (b[i] == 34) = true) : strBuf b i buf = buf := by
  rw [strBuf]
  simp [hi, hq]

theorem strBuf_escape {b : ByteArray} {i j : Nat} {ch : Char} {buf : Buf} (hi : i < b.size)
    (hq : ¬(b[i] == 34) = true) (hb : (b[i] == 92) = true)
    (he : escape b (i + 1) = some (ch, j)) :
    strBuf b i buf = strBuf b j (push buf ch.utf8Size).2 := by
  rw [strBuf]
  simp only [hi, ↓reduceDIte, hq, hb, ↓reduceIte]
  repeat' split
  all_goals simp_all

theorem strBuf_raw {b : ByteArray} {i : Nat} {ch : Char} {buf : Buf} (hi : i < b.size)
    (hq : ¬(b[i] == 34) = true) (hb : ¬(b[i] == 92) = true) (hc : ¬b[i] < 32)
    (hd : b.utf8DecodeChar? i = some ch) :
    strBuf b i buf = strBuf b (i + ch.utf8Size) (push buf ch.utf8Size).2 := by
  rw [strBuf]
  simp only [hi, ↓reduceDIte, hq, hb, hc, ↓reduceIte]
  repeat' split
  all_goals simp_all

theorem strBuf_ok (b : ByteArray) (i : Nat) (acc : String) {s : String} {j : Nat} (buf : Buf)
    (h : parseStr b i acc = some (s, j)) (hok : BufOk buf) (hs : buf.size = acc.utf8ByteSize + 1) :
    BufOk (strBuf b i buf) ∧ (strBuf b i buf).size = s.utf8ByteSize + 1 := by
  fun_induction strBuf b i buf generalizing acc with
  | case1 i buf hi c hq =>
    rw [FvapiProof.Json.parseStr_step] at h
    simp only [hi, ↓reduceDIte, show (b[i] == 0x22) = true from hq, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact ⟨hok, hs⟩
  | case2 i buf hi c hq hb ch k he _ ih =>
    rw [FvapiProof.Json.parseStr_step] at h
    simp only [hi, ↓reduceDIte, show ¬(b[i] == 0x22) = true from hq,
      show (b[i] == 0x5C) = true from hb, he, Bool.false_eq_true, ↓reduceIte] at h
    refine ih (acc.push ch) h (push_ok hok _) ?_
    rw [push_size, hs, String.utf8ByteSize_push]
    omega
  | case3 i buf hi c hq hb he =>
    rw [FvapiProof.Json.parseStr_step] at h
    simp [hi, show ¬(b[i] == 0x22) = true from hq, show (b[i] == 0x5C) = true from hb, he] at h
  | case4 i buf hi c hq hb hc =>
    rw [FvapiProof.Json.parseStr_step] at h
    simp [hi, show ¬(b[i] == 0x22) = true from hq, show ¬(b[i] == 0x5C) = true from hb,
      show b[i] < 0x20 from hc] at h
  | case5 i buf hi c hq hb hc ch hd _ ih =>
    rw [FvapiProof.Json.parseStr_step] at h
    simp only [hi, ↓reduceDIte, show ¬(b[i] == 0x22) = true from hq,
      show ¬(b[i] == 0x5C) = true from hb, show ¬b[i] < 0x20 from hc, hd, Bool.false_eq_true,
      ↓reduceIte] at h
    refine ih (acc.push ch) h (push_ok hok _) ?_
    rw [push_size, hs, String.utf8ByteSize_push]
    omega
  | case6 i buf hi c hq hb hc hd =>
    rw [FvapiProof.Json.parseStr_step] at h
    simp [hi, show ¬(b[i] == 0x22) = true from hq, show ¬(b[i] == 0x5C) = true from hb,
      show ¬b[i] < 0x20 from hc, hd] at h
  | case7 i buf hi =>
    rw [FvapiProof.Json.parseStr_step] at h
    simp [hi] at h

/-- What a finished string buffer holds: its string object, nothing for the shared literal. -/
def bufHeld (buf : Buf) : Charge := if buf.own then stringObj buf.cap else {}

theorem bufHeld_le {buf : Buf} {u : Nat} (h : BufOk buf) (hs : buf.size = u + 1) :
    bufHeld buf ≤ strHeld u := by
  unfold bufHeld
  split
  · rename_i hown
    have := h hown
    simp only [le_def, strHeld, stringObj]
    omega
  · exact empty_le _

/-- (2) Every string body `parseStr` returns from the shared `""` (as `parseValue` +
`parseMembers` call it) ends in a buffer within `strHeld`. -/
theorem parseStr_held {b : ByteArray} {i j : Nat} {s : String}
    (h : parseStr b i "" = some (s, j)) :
    bufHeld (strBuf b i emptyBuf) ≤ strHeld s.utf8ByteSize := by
  have ⟨hok, hs⟩ := strBuf_ok b i "" emptyBuf h emptyBuf_ok (by rw [String.utf8ByteSize_empty]; rfl)
  exact bufHeld_le hok hs

/-! ### (3) Held μ of a decoded tree -/

mutual
/-- μ a decoded value holds when each string `s` sits in `bufOf s` (`CostJson` layout: `null`
boxed; `Value.bool` 16 B; `Value.int` 16 B + `bigHeld` past 2^31 − 1; `Value.str` 16 B + its
buffer; a container 16 B + a cell per element, a member also its `Prod` + its key's buffer). -/
def liveCharge (bufOf : String → Buf) : Value → Charge
  | .null => {}
  | .bool _ => boolCtor
  | .int n => box1 + (if n.natAbs ≤ 2147483647 then ({} : Charge) else bigHeld)
  | .str s => box1 + bufHeld (bufOf s)
  | .arr xs => box1 + liveList bufOf xs
  | .obj ms => box1 + liveMembers bufOf ms

def liveList (bufOf : String → Buf) : List Value → Charge
  | [] => {}
  | v :: vs => cell + liveCharge bufOf v + liveList bufOf vs

def liveMembers (bufOf : String → Buf) : List (String × Value) → Charge
  | [] => {}
  | (k, v) :: ms => cell + pair + bufHeld (bufOf k) + liveCharge bufOf v + liveMembers bufOf ms
end

mutual
theorem live_le (bufOf : String → Buf)
    (hbuf : ∀ s, bufHeld (bufOf s) ≤ strHeld s.utf8ByteSize) :
    (v : Value) → liveCharge bufOf v ≤ valueHeldWith strHeld v
  | .null => by
    simp only [liveCharge, valueHeldWith]
    exact empty_le _
  | .bool _ => by
    simp only [liveCharge, valueHeldWith]
    decide
  | .int n => by
    simp only [liveCharge, valueHeldWith]
    by_cases hn : n.natAbs ≤ 2147483647
    · simp only [hn, ↓reduceIte]
      decide
    · simp only [hn, ↓reduceIte]
      exact le_rfl' _
  | .str s => by
    simp only [liveCharge, valueHeldWith]
    exact add_le_add' (le_rfl' _) (hbuf s)
  | .arr xs => by
    simp only [liveCharge, valueHeldWith]
    exact add_le_add' (by decide) (live_list_le bufOf hbuf xs)
  | .obj ms => by
    simp only [liveCharge, valueHeldWith]
    exact add_le_add' (by decide) (live_members_le bufOf hbuf ms)

theorem live_list_le (bufOf : String → Buf)
    (hbuf : ∀ s, bufHeld (bufOf s) ≤ strHeld s.utf8ByteSize) :
    (xs : List Value) → liveList bufOf xs ≤ valuesHeldWith strHeld xs
  | [] => by
    simp only [liveList, valuesHeldWith]
    exact le_rfl' _
  | v :: vs => by
    simp only [liveList, valuesHeldWith]
    exact add_le_add' (add_le_add' (le_rfl' _) (live_le bufOf hbuf v))
      (live_list_le bufOf hbuf vs)

theorem live_members_le (bufOf : String → Buf)
    (hbuf : ∀ s, bufHeld (bufOf s) ≤ strHeld s.utf8ByteSize) :
    (ms : List (String × Value)) → liveMembers bufOf ms ≤ membersHeldWith strHeld ms
  | [] => by
    simp only [liveMembers, membersHeldWith]
    exact le_rfl' _
  | (k, v) :: ms => by
    simp only [liveMembers, membersHeldWith]
    exact add_le_add' (add_le_add' (add_le_add' (le_rfl' _) (hbuf k)) (live_le bufOf hbuf v))
      (live_members_le bufOf hbuf ms)
end

/-- (3) Under (2)'s capacity premise a decoded tree's μ stays within `valueHeld`. -/
theorem held_le (bufOf : String → Buf)
    (hbuf : ∀ s, bufHeld (bufOf s) ≤ strHeld s.utf8ByteSize) (v : Value) :
    liveCharge bufOf v ≤ valueHeld v :=
  live_le bufOf hbuf v

/-! ### (4) The legacy counter -/

mutual
theorem valueBytes_le : (v : Value) →
    Fvapi.Store.DevBudget.valueBytes v ≤ (valueHeldWith strHeld v).bytes
  | .null => by simp [Fvapi.Store.DevBudget.valueBytes, valueHeldWith, small]
  | .bool _ => by simp [Fvapi.Store.DevBudget.valueBytes, valueHeldWith, small]
  | .int n => by
    simp only [Fvapi.Store.DevBudget.valueBytes, valueHeldWith]
    split <;> simp [small, bigHeld, box1, ctor]
  | .str s => by
    simp only [Fvapi.Store.DevBudget.valueBytes, valueHeldWith, add_bytes, box1_bytes, strHeld,
      stringObj_bytes]
    omega
  | .arr xs => by
    have := valuesBytes_le xs
    simp only [Fvapi.Store.DevBudget.valueBytes, valueHeldWith, add_bytes, small]
    omega
  | .obj ms => by
    have := membersBytes_le ms
    simp only [Fvapi.Store.DevBudget.valueBytes, valueHeldWith, add_bytes, small]
    omega

theorem valuesBytes_le : (xs : List Value) →
    Fvapi.Store.DevBudget.valuesBytes xs ≤ (valuesHeldWith strHeld xs).bytes
  | [] => by simp [Fvapi.Store.DevBudget.valuesBytes, valuesHeldWith]
  | v :: vs => by
    have h₁ := valueBytes_le v
    have h₂ := valuesBytes_le vs
    simp only [Fvapi.Store.DevBudget.valuesBytes, valuesHeldWith, add_bytes, cell, ctor]
    omega

theorem membersBytes_le : (ms : List (String × Value)) →
    Fvapi.Store.DevBudget.membersBytes ms ≤ (membersHeldWith strHeld ms).bytes
  | [] => by simp [Fvapi.Store.DevBudget.membersBytes, membersHeldWith]
  | (k, v) :: ms => by
    have h₁ := valueBytes_le v
    have h₂ := membersBytes_le ms
    simp only [Fvapi.Store.DevBudget.membersBytes, membersHeldWith, add_bytes, pair_bytes,
      strHeld, stringObj_bytes, cell, ctor]
    omega
end

theorem foldl_le_sum {α : Type} (g : α → Nat) (G : α → Charge) (hg : ∀ a, g a ≤ (G a).bytes) :
    ∀ (l : List α) (t : Nat), l.foldl (fun total a => total + g a) t ≤ t + (sum (l.map G)).bytes
  | [], t => by simp [sum]
  | a :: l, t => by
    have h₁ := foldl_le_sum g G hg l (t + g a)
    have h₂ := hg a
    simp only [List.foldl_cons, List.map_cons, sum_cons', add_bytes]
    omega

theorem foldl_le_sum0 {α : Type} (g : α → Nat) (G : α → Charge) (hg : ∀ a, g a ≤ (G a).bytes)
    (l : List α) : l.foldl (fun total a => total + g a) 0 ≤ (sum (l.map G)).bytes := by
  have := foldl_le_sum g G hg l 0
  omega

/-- The legacy owned-source bytes of `keys` ≤ their `sourcesHeld`. -/
theorem owned_le (selected : List ObjectKey) (data : CandidateData) (keys : List ObjectKey) :
    keys.foldl (fun total key => total +
      if (Std.HashSet.ofList selected).contains key then 0
      else Fvapi.Store.DevBudget.sourceBytes data key) 0 ≤
      (sourcesHeld selected data keys).bytes := by
  simp only [sourcesHeld]
  refine foldl_le_sum0 _ _ ?_ keys
  intro key
  split
  · exact Nat.zero_le _
  · rw [Fvapi.Store.DevBudget.sourceBytes]
    split
    next bytes hobs =>
      simp only [hobs, sourceHeld, add_bytes, libc]
      omega
    next => exact Nat.zero_le _

/-- The legacy counter's decoded command copies (per command, per observed key); C3 bounds them
in μ units. -/
def legacyDecoded (data : CandidateData) (commands : List Value) : Nat :=
  ((commands.map (Fvapi.Store.DevBudget.observedKeys sha256 data)).map fun keys =>
    (keys.map (Fvapi.Store.DevBudget.decodedBytes data)).sum).sum

theorem inputKeys_eq (data : CandidateData) (commands : List Value) :
    inputKeys data commands =
      ((commands.map (Fvapi.Store.DevBudget.observedKeys sha256 data)).flatten.foldl
        dedupStep ([], ∅)).1.reverse := rfl

/-- (5) The legacy counter on a batch frame charges exactly the keys `inputKeys` lists. -/
theorem retainedBytes_eq (selected : List ObjectKey) (data : CandidateData) (header : Value)
    (commands : List Value) :
    DevBudget.retainedBytes sha256 selected data ⟨header, []⟩ commands =
      Fvapi.Store.DevBudget.valueBytes header +
        (inputKeys data commands).foldl (fun total key => total +
          if (Std.HashSet.ofList selected).contains key then 0
          else Fvapi.Store.DevBudget.sourceBytes data key) 0 +
        legacyDecoded data commands + 128 * (inputKeys data commands).length := by
  -- simp turns the legacy step's pair `match` into projections: `dedupStep` up to structure eta
  simp only [DevBudget.retainedBytes, inputKeys_eq, legacyDecoded, List.map_nil, List.sum_nil,
    Nat.add_zero]
  rfl

/-- (4) The legacy counter ≤ the input charge + its decoded command copies (`legacyDecoded`). -/
theorem legacy_le (selected : List ObjectKey) (data : CandidateData) (header : Value)
    (commands : List Value) :
    DevBudget.retainedBytes sha256 selected data ⟨header, []⟩ commands ≤
      (inputCharge selected data header commands).bytes + legacyDecoded data commands := by
  rw [retainedBytes_eq]
  have h₁ := valueBytes_le header
  have h₂ := owned_le selected data (inputKeys data commands)
  simp only [inputCharge, add_bytes, times_bytes, refCharge, valueHeld]
  omega

/-! ### (5) Keys: each observed key once -/

theorem dedup_facts : ∀ (L u : List ObjectKey) (s : Std.HashSet ObjectKey),
    u.Nodup → (∀ k, s.contains k = true ↔ k ∈ u) →
      (L.foldl dedupStep (u, s)).1.Nodup ∧
        ∀ k, k ∈ (L.foldl dedupStep (u, s)).1 ↔ k ∈ u ∨ k ∈ L
  | [], u, _, hn, _ => ⟨hn, fun k => by simp⟩
  | a :: L, u, s, hn, hs => by
    simp only [List.foldl_cons]
    by_cases ha : s.contains a = true
    · have e : dedupStep (u, s) a = (u, s) := by simp [dedupStep, ha]
      rw [e]
      obtain ⟨h₁, h₂⟩ := dedup_facts L u s hn hs
      have hau := (hs a).mp ha
      refine ⟨h₁, fun k => ?_⟩
      rw [h₂ k, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl hau
        · exact .inr h
    · have e : dedupStep (u, s) a = (a :: u, s.insert a) := by simp [dedupStep, ha]
      rw [e]
      have hau : a ∉ u := fun h => ha ((hs a).mpr h)
      have hs' : ∀ k, (s.insert a).contains k = true ↔ k ∈ a :: u := fun k => by
        rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hs k, List.mem_cons]
        exact or_congr_left ⟨Eq.symm, Eq.symm⟩
      obtain ⟨h₁, h₂⟩ := dedup_facts L (a :: u) (s.insert a) (List.nodup_cons.mpr ⟨hau, hn⟩) hs'
      refine ⟨h₁, fun k => ?_⟩
      rw [h₂ k, List.mem_cons, List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact .inr (.inl rfl)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inr h)
        · exact .inl (.inl rfl)
        · exact .inr h

theorem nodup_reverse' {l : List ObjectKey} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.mpr (h.imp fun h' e => h' e.symm)

/-- (5) No key twice: a key several commands (or references) observe is charged once. -/
theorem inputKeys_nodup (data : CandidateData) (commands : List Value) :
    (inputKeys data commands).Nodup := by
  rw [inputKeys_eq]
  exact nodup_reverse' (dedup_facts _ [] ∅ List.nodup_nil (fun k => by simp)).1

/-- (5) Exactly the keys some command observes (`DevBudget`'s private `observedKeys`). -/
theorem mem_inputKeys (data : CandidateData) (commands : List Value) (k : ObjectKey) :
    k ∈ inputKeys data commands ↔
      ∃ command ∈ commands, k ∈ Fvapi.Store.DevBudget.observedKeys sha256 data command := by
  rw [inputKeys_eq, List.mem_reverse,
    (dedup_facts _ [] ∅ List.nodup_nil (fun k => by simp)).2 k]
  simp only [List.mem_nil_iff, false_or, List.mem_flatten, List.mem_map]
  constructor
  · rintro ⟨_, ⟨command, hc, rfl⟩, hk⟩
    exact ⟨command, hc, hk⟩
  · rintro ⟨command, hc, hk⟩
    exact ⟨_, ⟨command, hc, rfl⟩, hk⟩

/-- (5) One summand per key, whatever its bytes: distinct keys with equal bytes (a blob and a
record of one content) are charged apart. -/
theorem sourcesHeld_cons (selected : List ObjectKey) (data : CandidateData) (k : ObjectKey)
    (ks : List ObjectKey) :
    sourcesHeld selected data (k :: ks) =
      sourcesHeld selected data [k] + sourcesHeld selected data ks := by
  simp only [sourcesHeld, List.map_cons, List.map_nil, sum_cons']
  rw [show sum ([] : List Charge) = {} from rfl, add_empty']

#print axioms push_cap
#print axioms parseStr_held
#print axioms held_le
#print axioms legacy_le
#print axioms retainedBytes_eq
#print axioms inputKeys_nodup
#print axioms mem_inputKeys
#print axioms sourcesHeld_cons

end FvapiProof.Store.CostInput
