import FvapiProof.Bundle.Header
import FvapiSpec.Bundle

/-! The archive as a whole: the strict reader takes what the writer makes + nothing else; the wide
one finds the same files in it. -/
namespace FvapiProof.Bundle

open Fvapi.Bundle
open Fvapi.Bundle.Archive
open FvapiSpec.Ustar (Octets part text ending membersWithin members)
open FvapiSpec.Bundle (blocks member)

/-! ## What is written -/

def flat (content : Content) : Octets := content.flatMap fun file => oct (entry file)

def final : Octets := List.replicate 1024 0

theorem final_length : final.length = 1024 := List.length_replicate

theorem oct_write (content : Content) : oct (write content) = flat content ++ final := by
  have fold : ∀ (list : Content) (start : ByteArray),
      oct (list.foldl (fun done file => done ++ entry file) start) = oct start ++ flat list := by
    intro list
    induction list with
    | nil => intro start; simp [flat]
    | cons file rest more =>
      intro start
      rw [List.foldl_cons, more, oct_append, List.append_assoc]; rfl
  rw [write, oct_append, oct_zeros, fold]; rfl

/-- What the readers need to know of a file. -/
structure Good (file : File) : Prop where
  fits : file.path.toUTF8.size ≤ 100
  clean : ∀ octet ∈ oct file.path.toUTF8, octet ≠ 0
  some_ : oct file.path.toUTF8 ≠ []
  small : file.bytes.size < 8 ^ 11

theorem oct_entry (file : File) : oct (entry file) =
    oct (header file.path.toUTF8 file.bytes.size) ++
      (oct file.bytes ++ List.replicate (padding file.bytes.size) 0) := by
  rw [entry, oct_append, oct_append, oct_zeros, List.append_assoc]

theorem padding_blocks (size : Nat) : size + padding size = blocks size := by
  simp only [padding, blocks]; omega

theorem entry_length {file : File} (good : Good file) :
    (oct (entry file)).length = 512 + blocks file.bytes.size := by
  rw [oct_entry, List.length_append, header_length good.fits, List.length_append, oct_length,
    List.length_replicate, padding_blocks]

theorem flat_cons (file : File) (rest : Content) :
    flat (file :: rest) = oct (entry file) ++ flat rest := rfl

/-! ## The reviewed text's bytes -/

theorem oct_octal (digits number : Nat) :
    oct (Archive.octal digits number) = FvapiSpec.Bundle.octal digits number := by
  induction digits generalizing number with
  | zero => simp [Archive.octal, oct, FvapiSpec.Bundle.octal]
  | succ digits step => rw [Archive.octal, oct_push, step]; rfl

theorem mode_words : modeField =
    FvapiSpec.Bundle.words "0000644" ++ FvapiSpec.Bundle.zeros 1 := by decide +kernel
theorem nobody_words : nobody =
    FvapiSpec.Bundle.words "0000000" ++ FvapiSpec.Bundle.zeros 1 := by decide +kernel
theorem time_words : timeField =
    FvapiSpec.Bundle.words "00000000000" ++ FvapiSpec.Bundle.zeros 1 := by decide +kernel
theorem magic_words : magic =
    FvapiSpec.Bundle.words "ustar" ++ FvapiSpec.Bundle.zeros 1 := by decide +kernel
theorem kind_words : ([48] : Octets) = FvapiSpec.Bundle.words "0" := by decide +kernel

theorem size_words (size : Nat) : oct (Archive.field (Archive.octal 11 size) 12) =
    FvapiSpec.Bundle.octal 11 size ++ FvapiSpec.Bundle.zeros 1 := by
  rw [oct_field, octal_size, oct_octal]; rfl

theorem headerWith_words (path : ByteArray) (size : Nat) (sum : ByteArray) :
    oct (headerWith path size sum) = FvapiSpec.Bundle.headerWith (oct path) size (oct sum) := by
  rw [oct_headerWith, size_words, mode_words, nobody_words, time_words, magic_words, kind_words,
    oct_field, ← oct_length path]
  simp only [FvapiSpec.Bundle.headerWith, List.append_assoc]
  rfl

theorem header_words (path : ByteArray) (size : Nat) :
    oct (header path size) = FvapiSpec.Bundle.header (oct path) size := by
  rw [header_is, headerWith_words, stamp, oct_append, oct_append, oct_octal, total_sum,
    headerWith_words, oct_zeros]
  rfl

theorem entry_words (file : File) : oct (entry file) = FvapiSpec.Bundle.entry file := by
  have same : padding file.bytes.size = blocks file.bytes.size - file.bytes.size := by
    have := padding_blocks file.bytes.size; omega
  rw [oct_entry, header_words, same, ← List.append_assoc]; rfl

theorem write_words (content : Content) :
    oct (write content) = FvapiSpec.Bundle.archive content := by
  have each : (fun file => oct (entry file)) = FvapiSpec.Bundle.entry := funext entry_words
  rw [oct_write, flat, each]; rfl

theorem header_starts (path : ByteArray) (size : Nat) :
    ∃ more, oct (header path size) = oct path ++ more := by
  rw [header_is, oct_headerWith, oct_field, List.append_assoc]
  exact ⟨_, rfl⟩

/-! ## The wide reader -/

theorem ordinary_from {content : Content} (good : ∀ file ∈ content, Good file) {room : Nat}
    (enough : content.length < room) :
    membersWithin room (flat content ++ final) = some (content.map member) := by
  induction content generalizing room with
  | nil =>
    obtain ⟨room, rfl⟩ : ∃ less, room = less + 1 := ⟨room - 1, by simp at enough; omega⟩
    have all : (flat [] ++ final).take 1024 = ending := by
      show final.take 1024 = ending
      rw [List.take_of_length_le (Nat.le_of_eq final_length)]; rfl
    simp only [membersWithin, all, ite_true, List.map_nil]
  | cons file rest more =>
    obtain ⟨room, rfl⟩ : ∃ less, room = less + 1 := ⟨room - 1, by simp at enough; omega⟩
    have own := good file (.head _)
    have after := more (fun each member => good each (.tail _ member))
      (by simp only [List.length_cons] at enough; omega : rest.length < room)
    have long := header_length own.fits file.bytes.size
    have whole : flat (file :: rest) ++ final =
        oct (header file.path.toUTF8 file.bytes.size) ++ (oct file.bytes ++
          (List.replicate (padding file.bytes.size) 0 ++ (flat rest ++ final))) := by
      rw [flat_cons, oct_entry]; simp only [List.append_assoc]
    have starts : (flat (file :: rest) ++ final).take 1024 ≠ ending := by
      intro same
      obtain ⟨tail, is⟩ := header_starts file.path.toUTF8 file.bytes.size
      obtain ⟨first, others, path⟩ := List.exists_cons_of_ne_nil own.some_
      have head := congrArg List.head? same
      rw [whole, is, path, List.cons_append, List.cons_append, List.take_succ_cons,
        List.head?_cons, ending, List.replicate_succ, List.head?_cons] at head
      exact own.clean first (path ▸ .head _) (Option.some.inj head)
    have head : (flat (file :: rest) ++ final).take 512 =
        oct (header file.path.toUTF8 file.bytes.size) := by
      rw [whole, List.take_left' long]
    have data : ((flat (file :: rest) ++ final).drop 512).take file.bytes.size =
        oct file.bytes := by
      rw [whole, List.drop_left' long, List.take_left' (oct_length _)]
    have behind : (flat (file :: rest) ++ final).drop
        (512 + (file.bytes.size + 511) / 512 * 512) = flat rest ++ final := by
      rw [flat_cons, List.append_assoc]; exact List.drop_left' (entry_length own)
    have full : ¬ (oct file.bytes).length < file.bytes.size := by rw [oct_length]; omega
    simp only [membersWithin, starts, ite_false, head, header_member own.fits own.clean own.small,
      data, full, behind, after, List.map_cons, member]

/-! ## The strict reader -/

theorem utf8_back (path : String) : String.fromUTF8? path.toUTF8 = some path := by
  simp [String.fromUTF8?, String.fromUTF8, path.isValidUTF8]

theorem utf8_same {bytes : ByteArray} {path : String} (same : String.fromUTF8? bytes = some path) :
    path.toUTF8 = bytes := by
  simp only [String.fromUTF8?] at same
  split at same
  · cases same; rfl
  · cases same

theorem drop_add (list : Octets) (start more : Nat) :
    list.drop (start + more) = (list.drop start).drop more := by rw [List.drop_drop]

/-- A file of ours at `start` is found whole. -/
theorem fileAt_entry {file : File} (own : Good file) {bytes : ByteArray} {start : Nat}
    {rest : Octets} (stands : (oct bytes).drop start = oct (entry file) ++ rest)
    (more : 1024 ≤ rest.length) :
    fileAt bytes start =
      .ok (file, start + 512 + file.bytes.size + padding file.bytes.size) ∧
    (oct bytes).drop (start + 512 + file.bytes.size + padding file.bytes.size) = rest := by
  have headed := header_length own.fits file.bytes.size
  have pads := padding_blocks file.bytes.size
  have size : bytes.size - start = 512 + blocks file.bytes.size + rest.length := by
    have long := congrArg List.length stands
    simp only [List.length_drop, oct_length bytes, List.length_append, entry_length own] at long
    exact long
  have whole : (oct bytes).drop start =
      oct (header file.path.toUTF8 file.bytes.size) ++ (oct file.bytes ++
        (List.replicate (padding file.bytes.size) 0 ++ rest)) := by
    rw [stands, oct_entry]; simp only [List.append_assoc]
  have block : bytes.extract start (start + 512) =
      header file.path.toUTF8 file.bytes.size := by
    apply oct_inj
    rw [oct_extract, whole, Nat.add_sub_cancel_left, List.take_left' headed]
  have data : bytes.extract (start + 512) (start + 512 + file.bytes.size) = file.bytes := by
    apply oct_inj
    rw [oct_extract, drop_add, whole, List.drop_left' headed, Nat.add_sub_cancel_left,
      List.take_left' (oct_length _)]
  have behindData : (oct bytes).drop (start + 512 + file.bytes.size) =
      List.replicate (padding file.bytes.size) 0 ++ rest := by
    rw [drop_add, drop_add, whole, List.drop_left' headed, List.drop_left' (oct_length _)]
  have filled : bytes.extract (start + 512 + file.bytes.size)
      (start + 512 + file.bytes.size + padding file.bytes.size) =
        zeros (padding file.bytes.size) := by
    apply oct_inj
    rw [oct_extract, behindData, Nat.add_sub_cancel_left, oct_zeros,
      List.take_left' List.length_replicate]
  have inside : ¬ bytes.size <
      start + 512 + file.bytes.size + padding file.bytes.size + 1024 := by omega
  refine ⟨?_, ?_⟩
  · simp only [fileAt, block, nameIn_header own.fits own.clean, utf8_back,
      sizeIn_header own.fits own.small, ne_eq, not_true_eq_false, ite_false, inside, filled, data]
  · rw [drop_add, behindData, List.drop_left' List.length_replicate]

/-- What is found at `start` stands there as the writer would write it. -/
theorem fileAt_only {bytes : ByteArray} {start next : Nat} {file : File}
    (found : fileAt bytes start = .ok (file, next)) :
    (oct bytes).drop start = oct (entry file) ++ (oct bytes).drop next ∧ start < next ∧
      next + 1024 ≤ bytes.size := by
  simp only [fileAt] at found
  split at found
  · cases found
  · rename_i path named
    split at found
    · cases found
    · rename_i block
      rw [ne_eq, Classical.not_not] at block
      split at found
      · cases found
      · rename_i inside
        split at found
        · cases found
        · rename_i filled
          rw [ne_eq, Classical.not_not] at filled
          cases found
          generalize sizeIn (bytes.extract start (start + 512)) = size at *
          have dataSize : (bytes.extract (start + 512) (start + 512 + size)).size = size := by
            rw [ByteArray.size_extract]; omega
          have first := congrArg oct block
          have pads := congrArg oct filled
          rw [oct_extract, Nat.add_sub_cancel_left] at first pads
          have data : oct (bytes.extract (start + 512) (start + 512 + size)) =
              ((oct bytes).drop (start + 512)).take size := by
            rw [oct_extract, Nat.add_sub_cancel_left]
          refine ⟨?_, by omega, by omega⟩
          rw [oct_entry]
          simp only [dataSize]
          rw [← first, data, ← oct_zeros, ← pads, List.append_assoc, List.append_assoc,
            drop_add _ (start + 512 + size), List.take_append_drop, drop_add _ (start + 512),
            List.take_append_drop, drop_add, List.take_append_drop]

theorem files_write {content : Content} (good : ∀ file ∈ content, Good file) {bytes : ByteArray}
    {room start : Nat} (enough : content.length ≤ room)
    (stands : (oct bytes).drop start = flat content ++ final) :
    files bytes room start = .ok content := by
  induction content generalizing room start with
  | nil =>
    have ends : start + 1024 = bytes.size := by
      have long := congrArg List.length stands
      simp only [List.length_drop, oct_length, List.length_append, final_length, flat,
        List.flatMap_nil, List.length_nil] at long
      omega
    have last : bytes.extract start bytes.size = zeros 1024 := by
      apply oct_inj
      rw [oct_extract, stands, oct_zeros, List.take_of_length_le]
      · rfl
      · simp only [flat, List.flatMap_nil, List.nil_append, final_length]; omega
    rw [files.eq_def, ite_eq_left ends, ite_eq_left last]
  | cons file rest more =>
    obtain ⟨room, rfl⟩ : ∃ less, room = less + 1 :=
      ⟨room - 1, by simp only [List.length_cons] at enough; omega⟩
    have own := good file (.head _)
    rw [flat_cons, List.append_assoc] at stands
    obtain ⟨found, next⟩ := fileAt_entry own stands
      (by rw [List.length_append, final_length]; exact Nat.le_add_left _ _)
    have notLast : ¬ start + 1024 = bytes.size := by
      have long := congrArg List.length stands
      simp only [List.length_drop, oct_length bytes, List.length_append, entry_length own,
        final_length] at long
      omega
    have after := more (fun each member => good each (.tail _ member))
      (by simp only [List.length_cons] at enough; omega : rest.length ≤ room) next
    rw [files.eq_def, ite_eq_right notLast]
    simp only [found, after]

theorem files_only {bytes : ByteArray} {room start : Nat} {content : Content}
    (within : start ≤ bytes.size) (read : files bytes room start = .ok content) :
    (oct bytes).drop start = flat content ++ final ∧ content.length ≤ room := by
  have ended : start + 1024 = bytes.size → bytes.extract start bytes.size = zeros 1024 →
      (oct bytes).drop start = flat [] ++ final := by
    intro ends last
    have same := congrArg oct last
    rw [oct_extract, oct_zeros, List.take_of_length_le] at same
    · exact same
    · rw [List.length_drop, oct_length]; exact Nat.le_refl _
  induction room generalizing start content with
  | zero =>
    rw [files.eq_def] at read
    split at read
    · rename_i ends
      split at read
      · rename_i last
        cases read
        exact ⟨ended ends last, Nat.le_refl _⟩
      · cases read
    · cases read
  | succ room more =>
    rw [files.eq_def] at read
    split at read
    · rename_i ends
      split at read
      · rename_i last
        cases read
        exact ⟨ended ends last, Nat.zero_le _⟩
      · cases read
    · simp only at read
      split at read
      · cases read
      · rename_i file next found
        split at read
        · cases read
        · rename_i rest after
          cases read
          obtain ⟨here, -, inside⟩ := fileAt_only found
          have endedNext : next + 1024 = bytes.size →
              bytes.extract next bytes.size = zeros 1024 →
              (oct bytes).drop next = flat [] ++ final := by
            intro ends last
            have same := congrArg oct last
            rw [oct_extract, oct_zeros, List.take_of_length_le] at same
            · exact same
            · rw [List.length_drop, oct_length]; exact Nat.le_refl _
          obtain ⟨tail, fewer⟩ := more (by omega) after endedNext
          exact ⟨by rw [here, tail, flat_cons, List.append_assoc],
            by simp only [List.length_cons]; omega⟩

end FvapiProof.Bundle
