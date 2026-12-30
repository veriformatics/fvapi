import FvapiProof.Bundle.Octets

/-! The 512 bytes before a file, read back by both readers: the strict one's name + size, the wide
one's member. -/
namespace FvapiProof.Bundle

open Fvapi.Bundle
open Fvapi.Bundle.Archive
open FvapiSpec.Ustar (Octets Member part text number checksum fullName member?)

theorem part_skip {ahead rest : Octets} {start length long : Nat} (is : ahead.length = long)
    (over : long ≤ start) :
    part (ahead ++ rest) start length = part rest (start - long) length := by
  subst is
  rw [part, part, List.drop_append, List.drop_eq_nil_of_le over, List.nil_append]

theorem part_here {here rest : Octets} {length : Nat} (is : here.length = length) :
    part (here ++ rest) 0 length = here := by
  subst is; simp [part]

/-! ## The fields -/

def modeField : Octets := oct (Archive.field (ascii "0000644") 8)
def nobody : Octets := oct (Archive.field (ascii "0000000") 8)
def timeField : Octets := oct (Archive.field (ascii "00000000000") 12)
def magic : Octets := oct (Archive.field (ascii "ustar") 6)
def version : Octets := oct (ascii "00")

theorem modeField_is : modeField = [48, 48, 48, 48, 54, 52, 52, 0] := by decide +kernel
theorem nobody_is : nobody = [48, 48, 48, 48, 48, 48, 48, 0] := by decide +kernel
theorem timeField_is : timeField = [48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 0] := by
  decide +kernel
theorem magic_is : magic = [117, 115, 116, 97, 114, 0] := by decide +kernel
theorem version_is : version = [48, 48] := by decide +kernel
theorem kind_is : oct (ascii "0") = [48] := by decide +kernel
theorem spaces_are : oct (ascii "        ") = List.replicate 8 32 := by decide +kernel
theorem space_is : oct (ascii " ") = [32] := by decide +kernel

theorem field_length {words : ByteArray} {length : Nat} (fits : words.size ≤ length) :
    (oct (Archive.field words length)).length = length := by
  rw [oct_field, List.length_append, oct_length, List.length_replicate]; omega

theorem octal_size (digits number_ : Nat) : (Archive.octal digits number_).size = digits := by
  rw [← oct_length, octal_length]

theorem size_fits (size : Nat) : (Archive.octal 11 size).size ≤ 12 := by rw [octal_size]; decide

/-- The header with `sum` in the checksum's place, field after field. -/
theorem oct_headerWith (path : ByteArray) (size : Nat) (sum : ByteArray) :
    oct (headerWith path size sum) =
      oct (Archive.field path 100) ++ (modeField ++ (nobody ++ (nobody ++
        (oct (Archive.field (Archive.octal 11 size) 12) ++ (timeField ++ (oct sum ++ ([48] ++
          (List.replicate 100 0 ++ (magic ++ (version ++ List.replicate 247 0)))))))))) := by
  simp only [headerWith, oct_append, List.append_assoc, kind_is, oct_zeros, nameRoom, modeField,
    nobody, timeField, magic, version]

section
variable {path sum : ByteArray} (size : Nat) (fits : path.size ≤ 100) (eight : sum.size = 8)
include fits eight

theorem headerWith_length : (oct (headerWith path size sum)).length = 512 := by
  rw [oct_headerWith]
  simp only [List.length_append, field_length fits, modeField_is, nobody_is, timeField_is, magic_is,
    version_is, List.length_replicate, field_length (size_fits size), oct_length sum, eight,
    List.length_cons, List.length_nil]

/-- Where each field stands. -/
theorem headerWith_parts :
    part (oct (headerWith path size sum)) 0 100 = oct (Archive.field path 100) ∧
    part (oct (headerWith path size sum)) 100 8 = modeField ∧
    part (oct (headerWith path size sum)) 108 8 = nobody ∧
    part (oct (headerWith path size sum)) 116 8 = nobody ∧
    part (oct (headerWith path size sum)) 124 12 = oct (Archive.field (Archive.octal 11 size) 12) ∧
    part (oct (headerWith path size sum)) 136 12 = timeField ∧
    part (oct (headerWith path size sum)) 148 8 = oct sum ∧
    part (oct (headerWith path size sum)) 156 1 = [48] ∧
    part (oct (headerWith path size sum)) 157 100 = List.replicate 100 0 ∧
    part (oct (headerWith path size sum)) 257 8 = magic ++ version ∧
    part (oct (headerWith path size sum)) 345 155 = List.replicate 155 0 := by
  have name := field_length fits
  have mode : modeField.length = 8 := by rw [modeField_is]; rfl
  have none_ : nobody.length = 8 := by rw [nobody_is]; rfl
  have long := field_length (size_fits size)
  have time : timeField.length = 12 := by rw [timeField_is]; rfl
  have check : (oct sum).length = 8 := by rw [oct_length, eight]
  have kind : ([48] : Octets).length = 1 := rfl
  have link : (List.replicate 100 (0 : UInt8)).length = 100 := List.length_replicate
  have word : magic.length = 6 := by rw [magic_is]; rfl
  have edition : version.length = 2 := by rw [version_is]; rfl
  have both : (magic ++ version).length = 8 := by rw [List.length_append, word, edition]
  rw [oct_headerWith]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact part_here name
  · rw [part_skip name (by decide)]; exact part_here mode
  · rw [part_skip name (by decide), part_skip mode (by decide)]; exact part_here none_
  · rw [part_skip name (by decide), part_skip mode (by decide), part_skip none_ (by decide)]
    exact part_here none_
  · rw [part_skip name (by decide), part_skip mode (by decide), part_skip none_ (by decide),
      part_skip none_ (by decide)]
    exact part_here long
  · rw [part_skip name (by decide), part_skip mode (by decide), part_skip none_ (by decide),
      part_skip none_ (by decide), part_skip long (by decide)]
    exact part_here time
  · rw [part_skip name (by decide), part_skip mode (by decide), part_skip none_ (by decide),
      part_skip none_ (by decide), part_skip long (by decide), part_skip time (by decide)]
    exact part_here check
  · rw [part_skip name (by decide), part_skip mode (by decide), part_skip none_ (by decide),
      part_skip none_ (by decide), part_skip long (by decide), part_skip time (by decide),
      part_skip check (by decide)]
    exact part_here kind
  · rw [part_skip name (by decide), part_skip mode (by decide), part_skip none_ (by decide),
      part_skip none_ (by decide), part_skip long (by decide), part_skip time (by decide),
      part_skip check (by decide), part_skip kind (by decide)]
    exact part_here link
  · rw [part_skip name (by decide), part_skip mode (by decide), part_skip none_ (by decide),
      part_skip none_ (by decide), part_skip long (by decide), part_skip time (by decide),
      part_skip check (by decide), part_skip kind (by decide), part_skip link (by decide),
      ← List.append_assoc magic]
    exact part_here both
  · rw [part_skip name (by decide), part_skip mode (by decide), part_skip none_ (by decide),
      part_skip none_ (by decide), part_skip long (by decide), part_skip time (by decide),
      part_skip check (by decide), part_skip kind (by decide), part_skip link (by decide),
      part_skip word (by decide), part_skip edition (by decide), part, List.drop_replicate,
      List.take_replicate]
    rfl

end

/-! ## The whole header -/

def front (path : ByteArray) (size : Nat) : Octets :=
  oct (Archive.field path 100) ++ (modeField ++ (nobody ++ (nobody ++
    (oct (Archive.field (Archive.octal 11 size) 12) ++ timeField))))

def back : Octets :=
  [48] ++ (List.replicate 100 0 ++ (magic ++ (version ++ List.replicate 247 0)))

theorem headerWith_split (path : ByteArray) (size : Nat) (sum : ByteArray) :
    oct (headerWith path size sum) = front path size ++ (oct sum ++ back) := by
  rw [oct_headerWith]; simp only [front, back, List.append_assoc]

theorem front_length {path : ByteArray} (fits : path.size ≤ 100) (size : Nat) :
    (front path size).length = 148 := by
  simp only [front, List.length_append, field_length fits, field_length (size_fits size),
    modeField_is, nobody_is, timeField_is, List.length_cons, List.length_nil]

theorem back_length : back.length = 356 := by
  simp only [back, List.length_append, magic_is, version_is, List.length_replicate,
    List.length_cons, List.length_nil]

theorem total_sum (bytes : ByteArray) : total bytes = ((oct bytes).map UInt8.toNat).sum := by
  have step : ∀ (list : Octets) (start : Nat),
      list.foldl (fun sum byte => sum + byte.toNat) start = start + (list.map UInt8.toNat).sum := by
    intro list
    induction list with
    | nil => intro start; simp
    | cons first rest more => intro start; rw [List.foldl_cons, more]; simp; omega
  rw [total, ← Array.foldl_toList, step, Nat.zero_add]

theorem sum_most (list : Octets) : (list.map UInt8.toNat).sum ≤ list.length * 255 := by
  induction list with
  | nil => simp
  | cons first rest more =>
    have := first.toNat_lt
    simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

/-- The eight bytes of the checksum. -/
def stamp (path : ByteArray) (size : Nat) : ByteArray :=
  Archive.octal 6 (total (headerWith path size (ascii "        "))) ++ zeros 1 ++ ascii " "

theorem stamp_oct (path : ByteArray) (size : Nat) : oct (stamp path size) =
    oct (Archive.octal 6 (total (headerWith path size (ascii "        ")))) ++ 0 :: [32] := by
  rw [stamp, oct_append, oct_append, oct_zeros, space_is, List.append_assoc]; rfl

theorem stamp_size (path : ByteArray) (size : Nat) : (stamp path size).size = 8 := by
  rw [← oct_length, stamp_oct, List.length_append, octal_length]; rfl

theorem header_is (path : ByteArray) (size : Nat) :
    header path size = headerWith path size (stamp path size) := rfl

theorem spaces_size : (ascii "        ").size = 8 := by decide +kernel

theorem header_length {path : ByteArray} (fits : path.size ≤ 100) (size : Nat) :
    (oct (header path size)).length = 512 := by
  rw [header_is]; exact headerWith_length size fits (stamp_size path size)

theorem header_checksum {path : ByteArray} (fits : path.size ≤ 100) (size : Nat) :
    number (part (oct (header path size)) 148 8) = some (checksum (oct (header path size))) := by
  have sums : checksum (oct (header path size)) =
      total (headerWith path size (ascii "        ")) := by
    rw [total_sum, header_is, headerWith_split, headerWith_split, checksum, spaces_are]
    have long := front_length fits size
    have eight : (oct (stamp path size)).length = 8 := by rw [oct_length, stamp_size]
    rw [List.take_left' long, ← List.append_assoc (front path size) (oct (stamp path size)),
      List.drop_left' (by rw [List.length_append, long, eight]), List.append_assoc]
  have small : total (headerWith path size (ascii "        ")) < 8 ^ 6 := by
    have most := sum_most (oct (headerWith path size (ascii "        ")))
    rw [← total_sum, headerWith_length size fits spaces_size] at most
    omega
  rw [sums, header_is, (headerWith_parts size fits (stamp_size path size)).2.2.2.2.2.2.1, stamp_oct]
  exact number_octal (by decide) small (.inl rfl) _

/-- What the wide reader finds in a header of ours. -/
theorem header_member {path : ByteArray} (fits : path.size ≤ 100)
    (clean : ∀ octet ∈ oct path, octet ≠ 0) {size : Nat} (small : size < 8 ^ 11) :
    member? (oct (header path size)) = some (⟨oct path, 420, 0, 0, 0, 48, [], []⟩, size) := by
  have check := header_checksum fits size
  rw [header_is] at check ⊢
  obtain ⟨name, mode, owner, group, long, time, -, kind, link, word, before⟩ :=
    headerWith_parts size fits (stamp_size path size)
  have magicIs : magic ++ version = [117, 115, 116, 97, 114, 0, 48, 48] := by
    rw [magic_is, version_is]; rfl
  have sizeIs : number (oct (Archive.field (Archive.octal 11 size) 12)) = some size := by
    rw [oct_field, octal_size]; exact number_octal (by decide) small (.inl rfl) []
  have modeIs : number modeField = some 420 := by rw [modeField_is]; decide +kernel
  have nobodyIs : number nobody = some 0 := by rw [nobody_is]; decide +kernel
  have timeIs : number timeField = some 0 := by rw [timeField_is]; decide +kernel
  have nameIs : text (oct (Archive.field path 100)) = oct path := by
    rw [oct_field]; exact text_ended clean _
  simp only [member?, fullName, name, mode, owner, group, long, time, kind, link, word, before,
    magicIs, check, sizeIs, modeIs, nobodyIs, timeIs, nameIs, text_zeros, ne_eq, not_true_eq_false,
    or_self, ite_false, ite_true, List.headD_cons]

/-! ## The strict reader's name + size -/

theorem nameIn_header {path : ByteArray} (fits : path.size ≤ 100)
    (clean : ∀ octet ∈ oct path, octet ≠ 0) (size : Nat) : nameIn (header path size) = path := by
  apply oct_inj
  have name := (headerWith_parts size fits (stamp_size path size)).1
  rw [← header_is] at name
  have same : (fun octet : UInt8 => octet != 0) = fun octet => decide (octet ≠ 0) := by
    funext octet; simp [bne, BEq.beq]
  rw [nameIn, oct, Array.toList_takeWhile, same]
  show text (oct ((header path size).extract 0 nameRoom)) = oct path
  rw [oct_extract]
  show text (part (oct (header path size)) 0 100) = oct path
  rw [name, oct_field]
  exact text_ended clean _

theorem sizeIn_header {path : ByteArray} (fits : path.size ≤ 100) {size : Nat}
    (small : size < 8 ^ 11) : sizeIn (header path size) = size := by
  have long := (headerWith_parts size fits (stamp_size path size)).2.2.2.2.1
  rw [← header_is] at long
  have digits : ((oct (header path size)).drop 124).take 11 = oct (Archive.octal 11 size) := by
    have cut : ((oct (header path size)).drop 124).take 11 =
        (((oct (header path size)).drop 124).take 12).take 11 := by
      rw [List.take_take]; rfl
    rw [cut]
    show (part (oct (header path size)) 124 12).take 11 = _
    rw [long, oct_field, List.take_left' (octal_length 11 size)]
  rw [sizeIn, ← Array.foldl_toList]
  show FvapiSpec.Ustar.value (oct ((header path size).extract 124 135)) = size
  rw [oct_extract, digits, octal_value, Nat.mod_eq_of_lt small]

end FvapiProof.Bundle
