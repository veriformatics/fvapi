/-! The ustar format as its readers take it (POSIX.1-2024, `pax`, "ustar Interchange Format"): a
header of 512 octets before each file, the file's octets filled up to whole blocks, two blocks of
zeros at the end. Wider than what the bundles' writer makes: spaces before a number, one zero byte
or space behind it, whatever stands behind a text's first zero byte. -/
namespace FvapiSpec.Ustar

abbrev Octets := List UInt8

structure Member where
  name : Octets
  mode : Nat
  owner : Nat
  group : Nat
  time : Nat
  /-- 48 = a regular file. -/
  kind : UInt8
  link : Octets
  data : Octets
  deriving DecidableEq

def part (header : Octets) (start length : Nat) : Octets := (header.drop start).take length

/-- A text ends before its first zero byte or with its field. -/
def text (field : Octets) : Octets := field.takeWhile (· ≠ 0)

def octal (octet : UInt8) : Bool := 48 ≤ octet && octet ≤ 55

def value (digits : Octets) : Nat :=
  digits.foldl (fun number digit => number * 8 + (digit.toNat - 48)) 0

/-- Octal digits; spaces may stand before them, behind them the field ends or a zero byte or a space
follows. -/
def number (field : Octets) : Option Nat :=
  let rest := field.dropWhile (· = 32)
  let digits := rest.takeWhile octal
  if digits = [] then none
  else match rest.dropWhile octal with
    | [] => some (value digits)
    | next :: _ => if next = 0 ∨ next = 32 then some (value digits) else none

/-- The sum of a header's octets, those of the checksum itself taken as eight spaces. -/
def checksum (header : Octets) : Nat :=
  ((header.take 148 ++ List.replicate 8 32 ++ header.drop 156).map UInt8.toNat).sum

/-- The prefix, where there is one, stands before the name as its directory. -/
def fullName (header : Octets) : Octets :=
  let before := text (part header 345 155)
  let name := text (part header 0 100)
  if before = [] then name else before ++ 47 :: name

/-- Name, numbers, kind + link of the header; the size of the data beside them. -/
def member? (header : Octets) : Option (Member × Nat) :=
  if part header 257 8 ≠ [117, 115, 116, 97, 114, 0, 48, 48] ∨
      number (part header 148 8) ≠ some (checksum header) then none
  else match number (part header 100 8), number (part header 108 8), number (part header 116 8),
      number (part header 124 12), number (part header 136 12) with
    | some mode, some owner, some group, some size, some time =>
      some (⟨fullName header, mode, owner, group, time, (part header 156 1).headD 0,
        text (part header 157 100), []⟩, size)
    | _, _, _, _, _ => none

/-- Two blocks of zeros. -/
def ending : Octets := List.replicate 1024 0

/-- The members of what is left of an archive; `blocks` = a bound on its blocks, so that the reading
ends. `none` = no archive: a header that is none, a file longer than the rest, no end. -/
def membersWithin : (blocks : Nat) → Octets → Option (List Member)
  | 0, _ => none
  | blocks + 1, archive =>
    if archive.take 1024 = ending then some []
    else match member? (archive.take 512) with
      | none => none
      | some (member, size) =>
        let data := (archive.drop 512).take size
        if data.length < size then none
        else match membersWithin blocks (archive.drop (512 + (size + 511) / 512 * 512)) with
          | none => none
          | some rest => some ({ member with data } :: rest)

/-- What an archive holds, in its order. -/
def members (archive : Octets) : Option (List Member) :=
  membersWithin (archive.length / 512 + 1) archive

end FvapiSpec.Ustar
