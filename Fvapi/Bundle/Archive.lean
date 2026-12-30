import Fvapi.Bundle.Types

/-! A bundle's archive (contract `docs/contracts/U8-bundles.md` part A): a strict ustar, one byte
string for one list of files. The reader makes each header anew from the name + size that it finds
there + compares: nothing of a header is ever interpreted that the writer would not have written. -/
namespace Fvapi.Bundle.Archive

def limit : Nat := 16777216
def most : Nat := 4096
def nameRoom : Nat := 100

def zeros (count : Nat) : Bytes := ⟨Array.replicate count 0⟩

/-- `number` in `digits` octal digits; what does not fit is cut at the front. -/
def octal : (digits number : Nat) → Bytes
  | 0, _ => .empty
  | digits + 1, number => (octal digits (number / 8)).push (48 + number % 8).toUInt8

/-- One field of a header: its text, then zeros. -/
def field (text : Bytes) (length : Nat) : Bytes := text ++ zeros (length - text.size)

def ascii (text : String) : Bytes := text.toUTF8

/-- The 512 bytes before a file; `sum` = the eight of the checksum. -/
def headerWith (path : Bytes) (size : Nat) (sum : Bytes) : Bytes :=
  field path nameRoom ++ field (ascii "0000644") 8 ++ field (ascii "0000000") 8 ++
    field (ascii "0000000") 8 ++ field (octal 11 size) 12 ++ field (ascii "00000000000") 12 ++
    sum ++ ascii "0" ++ zeros 100 ++ field (ascii "ustar") 6 ++ ascii "00" ++ zeros 247

def total (bytes : Bytes) : Nat := bytes.data.foldl (fun sum byte => sum + byte.toNat) 0

/-- The checksum is the sum of the header's bytes, its own eight read as spaces. -/
def header (path : Bytes) (size : Nat) : Bytes :=
  headerWith path size
    (octal 6 (total (headerWith path size (ascii "        "))) ++ zeros 1 ++ ascii " ")

def padding (size : Nat) : Nat := (512 - size % 512) % 512

def entry (file : File) : Bytes :=
  header file.path.toUTF8 file.bytes.size ++ file.bytes ++ zeros (padding file.bytes.size)

def write (content : Content) : Bytes :=
  content.foldl (fun done file => done ++ entry file) .empty ++ zeros 1024

/-- How long `write` makes it: a header + whole blocks for each file, two blocks at the end. -/
def length (content : Content) : Nat :=
  content.foldl (fun sum file => sum + (512 + (file.bytes.size + padding file.bytes.size))) 0 + 1024

/-! The rules of a content. -/

def pathChar (char : Char) : Bool :=
  char.isAlphanum || char == '.' || char == '_' || char == '-'

/-- Names that Windows gives to a device, whatever stands behind their first dot. -/
def devices : List (List Char) :=
  ["con", "prn", "aux", "nul", "com0", "com1", "com2", "com3", "com4", "com5", "com6", "com7",
    "com8", "com9", "lpt0", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8",
    "lpt9"].map String.toList

def lower (text : List Char) : List Char := text.map Char.toLower

def segmentFine (segment : List Char) : Bool :=
  segment.all pathChar && segment != [] && segment.head? != some '.' &&
    segment.head? != some '-' && segment.getLast? != some '.' &&
    !devices.contains (lower (segment.takeWhile (· != '.')))

def pathFine (path : String) : Bool :=
  path.utf8ByteSize ≤ nameRoom && (path.toList.splitOn '/').all segmentFine

/-- A path's names, each beside itself with `A` read as `a`: every two paths are compared. -/
def names (path : String) : List (List Char × List Char) :=
  (path.toList.splitOn '/').map fun name => (name, lower name)

/-- Do two paths go the same way up to names that differ, case aside? -/
def apart : (first second : List (List Char × List Char)) → Bool
  | (one, small) :: first, (other, tiny) :: second =>
    if one = other then apart first second else small != tiny
  | _, _ => false

/-- Does `test` hold for each two of the list, in its order? -/
def pairs {α : Type} (test : α → α → Bool) : List α → Bool
  | [] => true
  | item :: rest => rest.all (test item) && pairs test rest

def ascending : List String → Bool
  | first :: second :: rest => first < second && ascending (second :: rest)
  | _ => true

/-! The reader. -/

def nameIn (block : Bytes) : Bytes := ⟨(block.extract 0 nameRoom).data.takeWhile (· != 0)⟩

def sizeIn (block : Bytes) : Nat :=
  (block.extract 124 135).data.foldl (fun number byte => number * 8 + (byte.toNat - 48)) 0

/-- The file at `start` + where the next one stands. -/
def fileAt (bytes : Bytes) (start : Nat) : Except Cause (File × Nat) :=
  let block := bytes.extract start (start + 512)
  match String.fromUTF8? (nameIn block) with
  | none => .error .path
  | some path =>
    let size := sizeIn block
    let stop := start + 512 + size
    let next := stop + padding size
    if block ≠ header path.toUTF8 size then .error .header
    else if bytes.size < next + 1024 then .error .size
    else if bytes.extract stop next ≠ zeros (padding size) then .error .padding
    else .ok (⟨path, bytes.extract (start + 512) stop⟩, next)

/-- The files from `start` on, `room` of them at most. -/
def files (bytes : Bytes) (room start : Nat) : Except Cause Content :=
  if start + 1024 = bytes.size then
    if bytes.extract start bytes.size = zeros 1024 then .ok [] else .error .end
  else match room with
    | 0 => .error .size
    | room + 1 => match fileAt bytes start with
      | .error cause => .error cause
      | .ok (file, next) => match files bytes room next with
        | .error cause => .error cause
        | .ok rest => .ok (file :: rest)

/-- Do these files make an archive? Their number + size come first: they bound the rest. -/
def ruled (content : Content) : Except Cause Unit :=
  let paths := content.map (·.path)
  if most < content.length || limit < length content then .error .size
  else if !paths.all pathFine then .error .path
  else if paths.head? != some "manifest.json" || !ascending paths.tail ||
    !pairs apart (paths.map names) then .error .order
  else .ok ()

def read (bytes : Bytes) : Except Cause Content :=
  if limit < bytes.size then .error .size
  else match files bytes most 0 with
    | .error cause => .error cause
    | .ok content => match ruled content with
      | .error cause => .error cause
      | .ok () => .ok content

end Fvapi.Bundle.Archive
