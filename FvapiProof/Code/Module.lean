import Fvapi.Code.Module
import FvapiProof.Code.Body

/-! The module that the reader takes from a file = the one that the file holds by the forms. -/
namespace FvapiProof.Code

open FvapiSpec.Code (Form Piece)
open FvapiSpec.Near (space thing)
open Fvapi.Code

variable {α β γ δ : Type} {file : ByteArray}

/-! ## What the reviewed forms call the same things -/

def signatureIs (own : Array UInt8 × Array UInt8) : List UInt8 × List UInt8 :=
    (own.1.toList, own.2.toList)

def tableIs (own : Table) : FvapiSpec.Code.Table := ⟨own.element, own.wide⟩

def memoryIs (own : Memory) : FvapiSpec.Code.Memory := ⟨own.wide, own.shared⟩

def globalIs (own : Global) : FvapiSpec.Code.Global := ⟨own.type, own.variable_⟩

def bringsIs : Brings → FvapiSpec.Code.Brings
  | .function type => .function type
  | .table own => .table (tableIs own)
  | .memory own => .memory (memoryIs own)
  | .global own => .global (globalIs own)
  | .tag type => .tag type

def importIs (own : Import) : FvapiSpec.Code.Import :=
  ⟨own.source.data.toList, own.name.data.toList, bringsIs own.brings⟩

def exportIs (own : Export) : FvapiSpec.Code.Export := ⟨own.name, own.kind, own.index⟩

/-- The pieces of a function's code; none where it could not be read. -/
def bodyIs (file : ByteArray) (own : Body) : Option (List Piece) :=
  match own.mentions with
  | .ok met => some (pieces file own.first met.toList own.last)
  | .error _ => none

def moduleIs (file : ByteArray) (m : Module) : FvapiSpec.Code.Module where
  types := m.types.toList.map signatureIs
  imports := m.imports.toList.map importIs
  functions := m.functions.toList
  tables := m.tables.toList.map tableIs
  memories := m.memories.toList.map memoryIs
  tags := m.tags.toList
  globals := m.globals.toList.map globalIs
  exports := m.exports.toList.map exportIs
  start := m.start
  code := m.code.toList.map (bodyIs file)
  segments := m.segments.toList

def sectionIs (file : ByteArray) (own : Section) : FvapiSpec.Code.Section :=
  (own.id, slice file own.first own.last)

/-! ## Forms of the parts -/

theorem Exact.view_is {read : Read α} {form : Form β} {view other : α → β}
    (own : Exact file read form view) (same : ∀ a, view a = other a) : Exact file read form other :=
  (funext same : view = other) ▸ own

theorem exact_plain {read : Read α} {form : Form α} (own : Exact file read form id) :
    Exact file (list read) (FvapiSpec.Code.list form) (·.toList) :=
  (exact_list own).view_is fun all => List.map_id all.toList

/-- What a form that is passed over spells does not matter for the rest. -/
theorem any_then (form : Form α) (rest : Form β) :
    (any form >>= fun _ => rest) = (form >>= fun _ => rest) :=
  form_ext fun _ _ =>
    ⟨fun ⟨_, front, back, h, ⟨a, f⟩, g⟩ => ⟨a, front, back, h, f, g⟩,
     fun ⟨a, front, back, h, f, g⟩ => ⟨(), front, back, h, ⟨a, f⟩, g⟩⟩

theorem exact_signature : Exact file signature FvapiSpec.Code.signature signatureIs :=
  exact_bind (exact_one (fun _ => rfl) _) fun _ =>
    exact_bind (exact_plain (exact_one isValue_same _)) fun parameters =>
      exact_bind (exact_plain (exact_one isValue_same _)) fun results =>
        exact_pure signatureIs (parameters, results)

theorem exact_limits (flags : List UInt8) :
    Exact file (limits flags) (FvapiSpec.Code.limits flags) id := by
  refine exact_bind (exact_one (fun _ => rfl) _) fun own => ?_
  have passed := exact_bind (rest := fun _ => pure (decide (4 ≤ own), decide (own % 4 = 3)))
    (more := fun _ => pure (decide (4 ≤ own), decide (own % 4 = 3))) (view' := id)
    (exact_pass (exact_passNumber (file := file) 10) (if own % 2 = 1 then 2 else 1))
    fun _ => exact_pure id (decide (4 ≤ own), decide (own % 4 = 3))
  exact passed.congr (any_then _ _)

theorem exact_table : Exact file table FvapiSpec.Code.table tableIs :=
  exact_bind (exact_one isReference_same _) fun element =>
    exact_bind (exact_limits _) fun (wide, _) => exact_pure tableIs ⟨element, wide⟩

theorem exact_memory : Exact file memory FvapiSpec.Code.memory memoryIs :=
  exact_bind (exact_limits _) fun (wide, shared) => exact_pure memoryIs ⟨wide, shared⟩

theorem exact_global : Exact file global FvapiSpec.Code.global globalIs :=
  exact_bind (exact_one isValue_same _) fun type =>
    exact_bind (exact_one (fun _ => rfl) _) fun variable_ =>
      exact_pure globalIs ⟨type, variable_ == 1⟩

theorem exact_tag : Exact file tag FvapiSpec.Code.tag id :=
  exact_bind (exact_one (fun _ => rfl) _) fun _ => exact_index

theorem exact_brings : (kind : Nat) → Exact file (brings kind) (FvapiSpec.Code.brings kind) bringsIs
  | 0 => exact_bind exact_index fun type => exact_pure bringsIs (.function type)
  | 1 => exact_bind exact_table fun own => exact_pure bringsIs (.table own)
  | 2 => exact_bind exact_memory fun own => exact_pure bringsIs (.memory own)
  | 3 => exact_bind exact_global fun own => exact_pure bringsIs (.global own)
  | 4 => exact_bind exact_tag fun type => exact_pure bringsIs (.tag type)
  | _ + 5 => exact_refuse _

theorem exact_import : Exact file import_ FvapiSpec.Code.import_ importIs :=
  exact_bind full_bytes.counted fun source => exact_bind full_bytes.counted fun name =>
    exact_bind exact_byte fun kind => exact_bind (exact_brings kind.toNat) fun own =>
      exact_pure importIs ⟨source, name, own⟩

theorem exact_ownTable : Exact file ownTable FvapiSpec.Code.ownTable tableIs := by
  have long : Exact file (do
      let _ ← byte
      let _ ← one (· == 0) .unsupported
      let own ← table
      expression
      return own : Read Table) (do
      let _ ← FvapiSpec.Code.byte
      let _ ← FvapiSpec.Code.one (· == 0)
      let own ← FvapiSpec.Code.table
      let _ ← FvapiSpec.Code.expression
      return own) tableIs :=
    exact_bind exact_byte fun _ => exact_bind (exact_one (fun _ => rfl) _) fun _ =>
      exact_bind exact_table fun own => exact_bind exact_expression fun _ => exact_pure tableIs own
  constructor
  · intro stop within place next own ps h
    simp only [ownTable] at h
    split at h
    · rename_i inside
      split at h
      · rename_i mark
        obtain ⟨pn, ns, _, front, back, split_, rfl, f⟩ := long.sound ps h
        refine ⟨pn, ns, .inr ⟨_, _, _, split_, ⟨rfl, ?_⟩, f⟩⟩
        obtain ⟨_, here_⟩ := first_byte (Nat.le_trans ns within) split_
        rw [← here_]
        exact mark
      · obtain ⟨pn, ns, f⟩ := exact_table.sound ps h
        exact ⟨pn, ns, .inl f⟩
    · cases h
  · intro stop within place next own pn ns h
    have start : ∀ {b more}, slice file place next = b :: more →
        ∃ inside : place < stop, file[place]'(Nat.lt_of_lt_of_le inside within) = b := by
      intro b more bytes
      have long := slice_length (file := file) (first := place) (Nat.le_trans ns within)
      rw [bytes] at long
      have inside : place < stop := by simp at long; omega
      obtain ⟨_, here_⟩ := first_byte (Nat.le_trans ns within) bytes
      exact ⟨inside, here_⟩
    rcases h with h | h
    · obtain ⟨a, ha, same⟩ := exact_table.whole (within := within) pn ns h
      refine ⟨a, ?_, same⟩
      obtain ⟨element, front, back, split_, ⟨rfl, good⟩, _⟩ := h
      obtain ⟨inside, here_⟩ := start split_
      have other : (element == 0x40) = false := by
        cases mark : element == 0x40 with
        | false => rfl
        | true =>
          rw [eq_of_beq mark] at good
          exact absurd good (by decide)
      simp only [ownTable]
      rw [dite_eq_left inside]
      simp only [here_, other]
      exact ha
    · obtain ⟨mark, front, back, split_, ⟨rfl, good⟩, f⟩ := h
      obtain ⟨a, ha, same⟩ := long.whole (within := within) pn ns ⟨mark, _, _, split_, rfl, f⟩
      refine ⟨a, ?_, same⟩
      obtain ⟨inside, here_⟩ := start split_
      simp only [ownTable]
      rw [dite_eq_left inside]
      simp only [here_, good, ite_true]
      exact ha

theorem exact_ownGlobal : Exact file ownGlobal FvapiSpec.Code.ownGlobal globalIs :=
  exact_bind exact_global fun own => exact_bind exact_expression fun _ => exact_pure globalIs own

theorem full_text : Full file text (fun name bytes => name.toUTF8.data.toList = bytes) id where
  sound := by
    intro stop within place name ps h
    simp only [text, String.fromUTF8?] at h
    split at h
    · rename_i value own
      injection h with h
      subst h
      split at own
      · injection own with own
        subst own
        exact extracted
      · cases own
    · cases h
  whole := by
    intro stop within place name ps h
    refine ⟨name, ?_, rfl⟩
    have same : file.extract place stop = name.toUTF8 := by
      have := extracted (file := file) (first := place) (last := stop)
      rw [← h] at this
      exact ByteArray.ext (Array.toList_inj.mp this)
    have valid : (file.extract place stop).IsValidUTF8 := same ▸ name.isValidUTF8
    simp only [text, String.fromUTF8?]
    rw [dite_eq_left valid]
    simp only [Except.ok.injEq]
    exact String.toByteArray_inj.mp same

theorem exact_export : Exact file export_ FvapiSpec.Code.export_ exportIs :=
  exact_bind full_text.counted fun name => exact_bind (exact_one (fun _ => rfl) _) fun kind =>
    exact_bind exact_index fun index => exact_pure exportIs ⟨name, kind, index⟩

theorem exact_segment : Exact file segment FvapiSpec.Code.segment id := by
  refine exact_bind exact_index fun form => ?_
  refine exact_bind (view := id) (exact_ite Iff.rfl exact_index
    (exact_ite Iff.rfl (exact_pure id 0) (exact_refuse _))) fun _ => ?_
  refine exact_bind (view := id) (exact_ite Iff.rfl (exact_pure id ()) exact_expression) fun _ => ?_
  have length : Full file (fun part place => .ok (part.stop - place))
      (fun n bytes => n = bytes.length) id :=
    ⟨fun {_ within _ _} _ h => by
      injection h with h
      rw [← h, id, slice_length within],
     fun {_ within _ _} _ h => ⟨_, rfl, by rw [h, id, slice_length within]⟩⟩
  refine length.counted.congr (form_ext fun n bytes => ⟨?_, ?_⟩)
  · rintro ⟨count, front, back, rfl, f, long, rfl⟩
    exact ⟨back, front ++ back, [], by simp, ⟨count, front, back, rfl, f, long, rfl⟩, rfl, rfl⟩
  · rintro ⟨held, _, _, rfl, ⟨count, front, back, rfl, f, long, rfl⟩, rfl, rfl⟩
    exact ⟨count, front, held, by simp, f, long, rfl⟩

theorem full_body : Full file body (FvapiSpec.Code.maybe FvapiSpec.Code.code) (bodyIs file) where
  sound := by
    intro stop within place own ps h
    injection h with h
    subst h
    cases read : mentions ⟨file, stop, within⟩ place with
    | ok met =>
      simp only [bodyIs]
      exact mentions_sound ps read
    | error cause =>
      simp only [bodyIs]
      intro value f
      obtain ⟨met, ok, _⟩ := mentions_whole (within := within) ps f
      rw [read] at ok
      cases ok
  whole := by
    intro stop within place own ps h
    refine ⟨_, rfl, ?_⟩
    cases read : mentions ⟨file, stop, within⟩ place with
    | ok met =>
      simp only [bodyIs]
      have f := mentions_sound ps read
      cases own with
      | none => exact absurd f (h _)
      | some own =>
        obtain ⟨met', ok, same⟩ := mentions_whole (within := within) ps h
        rw [read] at ok
        injection ok with ok
        rw [ok, same]
    | error cause =>
      simp only [bodyIs]
      cases own with
      | none => rfl
      | some own =>
        obtain ⟨met', ok, _⟩ := mentions_whole (within := within) ps h
        rw [read] at ok
        cases ok

/-! ## The file -/

theorem bind_ok {ε : Type} {first : Except ε α} {rest : α → Except ε β} {b : β}
    (own : (first >>= rest) = .ok b) : ∃ a, first = .ok a ∧ rest a = .ok b := by
  cases first with
  | error => cases own
  | ok a => exact ⟨a, rfl, own⟩

theorem full_span : Full file span FvapiSpec.Code.all (fun own => slice file own.1 own.2) where
  sound := by
    intro stop within place own _ h
    injection h with h
    subst h
    rfl
  whole := by
    intro stop within place own _ h
    exact ⟨_, rfl, h.symm⟩

theorem exact_section : Exact file section_ (do
    let id ← FvapiSpec.Code.byte
    let contents ← FvapiSpec.Code.counted FvapiSpec.Code.all
    return (id, contents)) (sectionIs file) :=
  exact_bind exact_byte fun id => exact_bind full_span.counted fun (first, last) =>
    exact_pure (sectionIs file) ⟨id, first, last⟩

/-- Every item of a list that was read is one that the reader gave. -/
theorem many_each {read : Read α} {good : α → Prop} {part : Part}
    (own : ∀ {place next a}, read part place = .ok (a, next) → good a) :
    (fuel : Nat) → (all out : Array α) → (place : Nat) → (∀ a ∈ all, good a) →
      many read fuel all part place = .ok out → ∀ a ∈ out, good a
  | 0, all, out, place, before, h => by
    simp only [many] at h
    split at h
    · injection h with h
      subst h
      exact before
    · cases h
  | fuel + 1, all, out, place, before, h => by
    simp only [many] at h
    split at h
    · injection h with h
      subst h
      exact before
    · split at h
      · cases h
      · rename_i item next hi
        refine many_each own fuel _ out next (fun a has => ?_) h
        rcases Array.mem_push.mp has with has | rfl
        · exact before a has
        · exact own hi

theorem section_placed {part : Part} {place next : Nat} {own : Section}
    (h : section_ part place = .ok (own, next)) :
    own.first ≤ own.last ∧ own.last ≤ part.file.size := by
  simp only [section_, counted, bind_run, pure_run] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i pair mid read
      obtain ⟨first, last⟩ := pair
      injection h with h
      injection h with h _
      subst h
      split at read
      · cases read
      · rename_i n place' _
        simp only [sized, span] at read
        split at read
        · rename_i inside
          injection read with read
          injection read with same _
          injection same with one two
          subst one two
          exact ⟨Nat.le_add_right _ _, Nat.le_trans inside part.within⟩
        · cases read

def Placed (file : ByteArray) (all : Array Section) : Prop :=
  ∀ own ∈ all, own.first ≤ own.last ∧ own.last ≤ file.size

theorem header_split {bytes : List UInt8}
    (long : 8 ≤ file.size) (head : slice file 0 8 = header) :
    (∃ rest, file.data.toList = header ++ rest ∧ rest = bytes) ↔ bytes = slice file 8 file.size :=
      by
  have whole : slice file 0 file.size = file.data.toList := by
    rw [slice, Nat.sub_zero, List.drop_zero, ← size_is file, List.take_length]
  have parts := slice_append (file := file) (Nat.zero_le 8) long
  rw [whole, head] at parts
  constructor
  · rintro ⟨rest, same, rfl⟩
    rw [← parts] at same
    exact (List.append_cancel_left same).symm
  · rintro rfl
    exact ⟨_, parts.symm, rfl⟩

theorem ids_same (all : List Section) : (all.map (sectionIs file)).map (·.1) = all.map (·.id) := by
  rw [List.map_map]
  rfl

theorem sections_sound {all : Array Section} (h : sections file = .ok all) :
    FvapiSpec.Code.sections (all.toList.map (sectionIs file)) file.data.toList ∧ Placed file all :=
      by
  simp only [sections, extracted] at h
  split at h
  · cases h
  · rename_i head
    have head := Decidable.not_not.mp head
    have long : 8 ≤ file.size := by
      have := congrArg List.length head
      simp only [slice, List.length_take, List.length_drop, size_is] at this
      have : header.length = 8 := rfl
      omega
    obtain ⟨own, read, h⟩ := bind_ok h
    split at h
    · rename_i sorted
      injection h with h
      subst h
      refine ⟨⟨slice file 8 file.size, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨rest, same, rfl⟩ := (header_split long head).mpr rfl
        exact same
      · exact (full_many exact_section (fun _ bad => by
          obtain ⟨_, _, _, nil_, bytes, _⟩ := bad
          rw [bytes] at nil_
          cases nil_) (Nat.lt_succ_self _)).sound long read
      · rw [ids_same]
        exact List.isSublist_iff_sublist.mp sorted
      · exact many_each (good := fun own => own.first ≤ own.last ∧ own.last ≤ file.size)
          (part := ⟨file, file.size, Nat.le_refl _⟩) section_placed _ #[] own 8 (by simp) read
    · cases h

theorem sections_whole {spec : List FvapiSpec.Code.Section}
    (h : FvapiSpec.Code.sections spec file.data.toList) :
    ∃ all, sections file = .ok all ∧ all.toList.map (sectionIs file) = spec := by
  obtain ⟨rest, split, many_, sorted⟩ := h
  have long : 8 ≤ file.size := by
    have := congrArg List.length split
    simp only [List.length_append, List.length_cons, List.length_nil, size_is] at this
    omega
  have head : slice file 0 8 = header := by
    simp only [slice, split, Nat.sub_zero, List.drop_zero]
    rfl
  have bytes := (header_split long head).mp ⟨rest, split, rfl⟩
  rw [bytes] at many_
  obtain ⟨all, read, same⟩ := (full_many exact_section (fun _ bad => by
      obtain ⟨_, _, _, nil_, bytes, _⟩ := bad
      rw [bytes] at nil_
      cases nil_) (Nat.lt_succ_self _)).whole (within := Nat.le_refl _) long many_
  refine ⟨all, ?_, same⟩
  simp only [sections, extracted, head, ne_eq, not_true_eq_false, ite_false]
  have ordered : ((all.toList.map (·.id)).filter (· != 0)).isSublist order = true := by
    refine List.isSublist_iff_sublist.mpr ?_
    rw [← same, ids_same] at sorted
    exact sorted
  change (many section_ (file.size + 1) #[] ⟨file, file.size, Nat.le_refl _⟩ 8 >>= _) = _
  rw [read]
  exact ite_eq_left ordered

theorem find_same (all : Array Section) (id : UInt8) :
    (all.toList.map (sectionIs file)).find? (·.1 == id) =
      (all.find? (·.id == id)).map (sectionIs file) := by
  rw [List.find?_map, ← Array.find?_toList]
  rfl

theorem contents_sound {all : Array Section} {id : UInt8} {take : Take α} {form : Form β}
    {view : α → β} {empty value : α} (own : Full file take form view)
    (h : contents file all id take empty = .ok value) :
    FvapiSpec.Code.contents (all.toList.map (sectionIs file)) id form (view empty) (view value) :=
      by
  simp only [FvapiSpec.Code.contents, find_same]
  simp only [contents] at h
  split at h
  · rename_i none_
    injection h with h
    simp only [none_, Option.map_none, h]
  · rename_i one some_
    simp only [some_, Option.map_some, sectionIs]
    split at h
    · rename_i within
      exact own.sound within.1 h
    · cases h

theorem contents_whole {all : Array Section} {id : UInt8} {take : Take α} {form : Form β}
    {view : α → β} {empty : α} {value : β} (own : Full file take form view)
      (placed : Placed file all)
    (h : FvapiSpec.Code.contents (all.toList.map (sectionIs file)) id form (view empty) value) :
    ∃ a, contents file all id take empty = .ok a ∧ view a = value := by
  simp only [FvapiSpec.Code.contents, find_same] at h
  simp only [contents]
  cases found : all.find? (·.id == id) with
  | none =>
    simp only [found, Option.map_none] at h
    exact ⟨empty, rfl, h.symm⟩
  | some one =>
    simp only [found, Option.map_some, sectionIs] at h
    have within := placed one (Array.mem_of_find?_eq_some found)
    obtain ⟨a, ha, same⟩ := own.whole (within := within.2) within.1 h
    exact ⟨a, by simp only [within, and_self, dite_true, ha], same⟩

/-- The reader's start section as the form has it. -/
theorem exact_starts : Exact file starts (do return some (← FvapiSpec.Code.index)) id :=
  exact_bind exact_index fun n => exact_pure id (some n)

theorem module_sound {m : Module} (h : Module.read file = .ok m) :
    FvapiSpec.Code.module (moduleIs file m) file.data.toList := by
  simp only [Module.read] at h
  obtain ⟨all, read, h⟩ := bind_ok h
  obtain ⟨types, h1, h⟩ := bind_ok h
  obtain ⟨imports, h2, h⟩ := bind_ok h
  obtain ⟨functions, h3, h⟩ := bind_ok h
  obtain ⟨tables, h4, h⟩ := bind_ok h
  obtain ⟨memories, h5, h⟩ := bind_ok h
  obtain ⟨tags, h13, h⟩ := bind_ok h
  obtain ⟨globals, h6, h⟩ := bind_ok h
  obtain ⟨exports, h7, h⟩ := bind_ok h
  obtain ⟨start, h8, h⟩ := bind_ok h
  obtain ⟨code, h10, h⟩ := bind_ok h
  obtain ⟨segments, h11, h⟩ := bind_ok h
  split at h
  · rename_i sizes
    injection h with h
    subst h
    refine ⟨_, (sections_sound read).1, contents_sound (exact_list exact_signature).full h1,
      contents_sound (exact_list exact_import).full h2,
        contents_sound (exact_plain exact_index).full h3,
      contents_sound (exact_list exact_ownTable).full h4,
      contents_sound (exact_list exact_memory).full h5,
        contents_sound (exact_plain exact_tag).full h13,
      contents_sound (exact_list exact_ownGlobal).full h6,
      contents_sound (exact_list exact_export).full h7, contents_sound exact_starts.full h8,
      contents_sound (exact_list full_body.counted).full h10,
      contents_sound (exact_plain exact_segment).full h11, ?_⟩
    simpa [moduleIs] using sizes
  · cases h

theorem module_whole {spec : FvapiSpec.Code.Module}
    (h : FvapiSpec.Code.module spec file.data.toList) :
    ∃ m, Module.read file = .ok m ∧ moduleIs file m = spec := by
  obtain ⟨_, read, h1, h2, h3, h4, h5, h13, h6, h7, h8, h10, h11, sizes⟩ := h
  obtain ⟨all, reads, rfl⟩ := sections_whole read
  have placed := (sections_sound reads).2
  obtain ⟨types, h1, s1⟩ :=
    contents_whole (empty := #[]) (exact_list exact_signature).full placed h1
  obtain ⟨imports, h2, s2⟩ := contents_whole (empty := #[]) (exact_list exact_import).full placed h2
  obtain ⟨functions, h3, s3⟩ :=
    contents_whole (empty := #[]) (exact_plain exact_index).full placed h3
  obtain ⟨tables, h4, s4⟩ :=
    contents_whole (empty := #[]) (exact_list exact_ownTable).full placed h4
  obtain ⟨memories, h5, s5⟩ :=
    contents_whole (empty := #[]) (exact_list exact_memory).full placed h5
  obtain ⟨tags, h13, s13⟩ := contents_whole (empty := #[]) (exact_plain exact_tag).full placed h13
  obtain ⟨globals, h6, s6⟩ :=
    contents_whole (empty := #[]) (exact_list exact_ownGlobal).full placed h6
  obtain ⟨exports, h7, s7⟩ := contents_whole (empty := #[]) (exact_list exact_export).full placed h7
  obtain ⟨start, h8, s8⟩ := contents_whole (empty := none) exact_starts.full placed h8
  obtain ⟨code, h10, s10⟩ :=
    contents_whole (empty := #[]) (exact_list full_body.counted).full placed h10
  obtain ⟨segments, h11, s11⟩ :=
    contents_whole (empty := #[]) (exact_plain exact_segment).full placed h11
  have same : functions.size = code.size := by
    rw [← s3, ← s10] at sizes
    simpa using sizes
  refine ⟨⟨types, imports, functions, tables, memories, tags, globals, exports, start, code,
    segments⟩,
    ?_, ?_⟩
  · simp only [Module.read, reads, h1, h2, h3, h4, h5, h13, h6, h7, h8, h10, h11, bind, Except.bind,
      same,
      ite_true]
    rfl
  · cases spec
    simp only [moduleIs]
    simp only [id] at s8
    subst s1 s2 s3 s4 s5 s13 s6 s7 s8 s10 s11
    rfl

end FvapiProof.Code
