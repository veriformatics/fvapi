import Fvapi.Bundle.Types
import FvapiSpec.Ustar
import FvapiSpec.Wire.Denotation
import FvapiSpec.Wire.Tables

/-! What a bundle is (contract `docs/contracts/U8-bundles.md`). -/
namespace FvapiSpec.Bundle

open Fvapi.Bundle (File Content)

/-! ## A1 The rules of a content -/

def PathChar (char : Char) : Prop :=
  'a' ≤ char ∧ char ≤ 'z' ∨ 'A' ≤ char ∧ char ≤ 'Z' ∨ '0' ≤ char ∧ char ≤ '9' ∨
    char = '.' ∨ char = '_' ∨ char = '-'

/-- `A` to `Z` as `a` to `z`, all else as it is. -/
def lower (text : List Char) : List Char := text.map Char.toLower

/-- What Windows opens as a device, whatever stands behind its first dot. -/
def devices : List String :=
  ["con", "prn", "aux", "nul", "com0", "com1", "com2", "com3", "com4", "com5", "com6", "com7",
    "com8", "com9", "lpt0", "lpt1", "lpt2", "lpt3", "lpt4", "lpt5", "lpt6", "lpt7", "lpt8", "lpt9"]

/-- One name of a path. -/
structure Segment (name : List Char) : Prop where
  chars : ∀ char ∈ name, PathChar char
  some_ : name ≠ []
  start : name.head? ≠ some '.' ∧ name.head? ≠ some '-'
  stop : name.getLast? ≠ some '.'
  file : String.ofList (lower (name.takeWhile (· ≠ '.'))) ∉ devices

def names (path : String) : List (List Char) := path.toList.splitOn '/'

def Path (path : String) : Prop :=
  path.utf8ByteSize ≤ 100 ∧ ∀ name ∈ names path, Segment name

/-- Two paths go the same way, letter for letter, up to names that differ even with `A` read as
`a`: none is the directory of the other, nothing on their way is one on a disk that minds no
case + two on another. -/
def Apart (first second : List (List Char)) : Prop :=
  ∃ way one other rest more, first = way ++ one :: rest ∧ second = way ++ other :: more ∧
    lower one ≠ lower other

/-- `size` octets filled up to whole blocks. -/
def blocks (size : Nat) : Nat := (size + 511) / 512 * 512

structure Proper (content : Content) : Prop where
  count : content.length ≤ 4096
  first : content.head?.map File.path = some "manifest.json"
  order : (content.tail.map File.path).Pairwise (· < ·)
  paths : ∀ file ∈ content, Path file.path
  apart : (content.map fun file => names file.path).Pairwise Apart
  size : (content.map fun file => 512 + blocks file.bytes.size).sum + 1024 ≤ 16777216

/-! ## A2 The bytes -/

abbrev Octets := Ustar.Octets

def words (text : String) : Octets := text.toUTF8.data.toList

def zeros (count : Nat) : Octets := List.replicate count 0

/-- `number` in `digits` octal digits, zeros in front. -/
def octal : (digits number : Nat) → Octets
  | 0, _ => []
  | digits + 1, number => octal digits (number / 8) ++ [(48 + number % 8).toUInt8]

/-- The 512 octets before a file, with `checksum` in its place: name, mode, user, group, size, time,
checksum, kind, link, `ustar`, version; user's name, group's name, device, prefix + rest are
empty. -/
def headerWith (name : Octets) (size : Nat) (checksum : Octets) : Octets :=
  name ++ zeros (100 - name.length) ++ words "0000644" ++ zeros 1 ++ words "0000000" ++ zeros 1 ++
    words "0000000" ++ zeros 1 ++ octal 11 size ++ zeros 1 ++ words "00000000000" ++ zeros 1 ++
    checksum ++ words "0" ++ zeros 100 ++ words "ustar" ++ zeros 1 ++ words "00" ++ zeros 247

/-- The checksum = the sum of all 512, its own eight read as spaces. -/
def header (name : Octets) (size : Nat) : Octets :=
  headerWith name size
    (octal 6 ((headerWith name size (words "        ")).map UInt8.toNat).sum ++
      zeros 1 ++ words " ")

def entry (file : File) : Octets :=
  header (words file.path) file.bytes.size ++ file.bytes.data.toList ++
    zeros (blocks file.bytes.size - file.bytes.size)

/-- The one archive of a content. -/
def archive (content : Content) : Octets := content.flatMap entry ++ zeros 1024

/-- A file as an ordinary reader of the archive finds it: regular, `rw-r--r--`, nobody's, of no
time. -/
def member (file : File) : Ustar.Member :=
  { name := file.path.toUTF8.data.toList, mode := 420, owner := 0, group := 0, time := 0
    kind := 48, link := [], data := file.bytes.data.toList }

/-! ## B1 The manifest -/

open Fvapi.Bundle (Bytes Listed Proved Export Foreign Manifest Bundle)
open Fvapi.Json (Value)
open Fvapi.Wire (Schema Field)

private def must (name : String) (kind : Schema) : Field := (name, true, kind)
private def may (name : String) (kind : Schema) : Field := (name, false, kind)
private def many (least most : Nat) (kind : Schema) : Schema := .array least most kind
private def row (members : List Field) : Schema := .record members

/-- The entry's own members on the wire: `EntryRevision` without `has_checker`, `bundle`,
`admitted_ms`; its terms are always there. -/
def entryTable : Schema := row [
  must "id" (.scalar .ident), must "revision" (.scalar .pos),
  must "title" (.scalar (.text 1 256)), must "kind" (.scalar .ident),
  must "claim" (.scalar (.text 1 1024)), must "subject" FvapiSpec.Wire.subject,
  must "targets" (many 1 256 FvapiSpec.Wire.target), must "toolchain" (.scalar .label),
  must "licence_spdx" (.scalar .spdx), must "terms" (.scalar (.text 1 1024)),
  may "code" FvapiSpec.Wire.code, may "checker" FvapiSpec.Wire.checker]

/-- A path is any text that the profile has, 65,536 bytes at most: the archive has the rules for its
files' paths (A1), + they are its own (`Whole.files`). -/
def manifestTable : Schema := row [
  must "format" (.scalar (.oneOf ["fvapi.bundle.v1"])),
  must "entry" entryTable,
  must "files" (many 0 4095 (row [must "path" (.scalar (.text 0 65536)),
    must "bytes" (.scalar .nat), must "sha256" (.scalar .sha256)])),
  must "profile" (.scalar .profileId),
  must "proofs" (many 1 256 (row [must "axioms" (many 0 256 (.scalar .leanName)),
    must "export" (.scalar .nat)])),
  must "exports" (many 1 256 (row [must "axioms" (many 0 256 (.scalar .leanName)),
    must "bytes" (.scalar .pos), must "pieces" (many 1 10000 (.scalar .sha256)),
    must "sha256" (.scalar .sha256)])),
  may "third_party" (many 1 4095 (row [must "path" (.scalar (.text 0 65536)),
    must "licence_spdx" (.scalar .spdx), must "source" (.scalar (.text 1 1024))]))]

private def texts (items : List String) : Value := .arr (items.map .str)

/-- A manifest's members by their names. -/
def value (manifest : Manifest) : Value :=
  .object ([
    ("format", .str "fvapi.bundle.v1"),
    ("entry", manifest.entry),
    ("files", .arr (manifest.files.map fun file => .object [
      ("path", .str file.path), ("bytes", .int file.bytes), ("sha256", .str file.sha256)])),
    ("profile", .str manifest.profile),
    ("proofs", .arr (manifest.proofs.map fun proof => .object [
      ("axioms", texts proof.axioms), ("export", .int proof.place)])),
    ("exports", .arr (manifest.exports.map fun each => .object [
      ("axioms", texts each.axioms), ("bytes", .int each.bytes), ("pieces", texts each.pieces),
      ("sha256", .str each.sha256)]))] ++
    match manifest.foreign with
    | [] => []
    | parts => [("third_party", .arr (parts.map fun part => .object [
        ("path", .str part.path), ("licence_spdx", .str part.licence),
        ("source", .str part.source)]))])

/-- The one text of a manifest. -/
def print (manifest : Manifest) : Octets := FvapiSpec.Json.canonical (value manifest)

/-- An entry's targets as the store compares them: by their question, statement, module, name. -/
def targets (entry : Value) : List (List String) :=
  (((entry.get? "targets").bind Value.asArr?).getD []).map fun target =>
    ["spec_id", "statement_digest", "module", "declaration"].map fun name =>
      ((target.get? name).bind Value.asStr?).getD ""

/-- Behind `seen` exports: each place is one of them or the next new one; how many there are in the
end. -/
def used : (seen : Nat) → (places : List Nat) → Option Nat
  | seen, [] => some seen
  | seen, place :: rest =>
    if place < seen then used seen rest else if place = seen then used (seen + 1) rest else none

structure Fine (manifest : Manifest) : Prop where
  /-- Every member of the table + no other one, at every depth. -/
  shape : FvapiSpec.Wire.Shape manifestTable (value manifest)
  known : FvapiSpec.Wire.Known manifestTable (value manifest)
  /-- What a text of the profile can say at all (J1). -/
  valid : FvapiSpec.Json.Valid (value manifest)
  size : (print manifest).length ≤ 4194304
  targets : (targets manifest.entry).Pairwise (· < ·)
  proofs : manifest.proofs.length = (Bundle.targets manifest.entry).length
  rests : ∀ proof ∈ manifest.proofs, proof.axioms.Pairwise (· < ·)
  /-- The exports in the order of their first use, none left over, no two of one text. -/
  uses : used 0 (manifest.proofs.map Proved.place) = some manifest.exports.length
  apart : (manifest.exports.map Export.sha256).Nodup
  holds : ∀ each ∈ manifest.exports, each.axioms.Pairwise (· < ·) ∧
    each.pieces.length = (each.bytes + 4194303) / 4194304
  /-- Files of the list, in its order, each once. -/
  foreign : (manifest.foreign.map Foreign.path).Sublist (manifest.files.map Listed.path)
  once : (manifest.foreign.map Foreign.path).Nodup

/-! ## B2 The whole -/

/-- A file as the manifest names it; `hash` = SHA-256 in hex digits. -/
def listed (hash : Bytes → String) (file : File) : Listed :=
  { path := file.path, bytes := file.bytes.size, sha256 := hash file.bytes }

/-- The files of a bundle's archive: its manifest's text first. -/
def content (bundle : Bundle) : Content :=
  ⟨"manifest.json", ⟨(print bundle.manifest).toArray⟩⟩ :: bundle.files

structure Whole (hash : Bytes → String) (bundle : Bundle) : Prop where
  manifest : Fine bundle.manifest
  proper : Proper (content bundle)
  files : bundle.manifest.files = bundle.files.map (listed hash)

/-! ## D1, D3 What a client takes -/

/-- An object of the size + the SHA-256 that were said, neither empty nor longer than `most`. -/
structure Counts (hash : Bytes → String) (most bytes : Nat) (sha256 : String) (object : Bytes) :
    Prop where
  size : object.size = bytes
  some_ : 0 < bytes
  bound : bytes ≤ most
  digest : hash object = sha256

/-- The size of the piece at `place`: 4,194,304, the last one's = the rest. -/
def sizeAt (each : Export) (place : Nat) : Nat :=
  if place + 1 < each.pieces.length then 4194304 else each.bytes - 4194304 * place

/-- All pieces of an export in their order; together they have its size + SHA-256. -/
structure Gathered (hash : Bytes → String) (each : Export) (objects : List Bytes) : Prop where
  count : objects.length = each.pieces.length
  pieces : ∀ place object sha256, objects[place]? = some object →
    each.pieces[place]? = some sha256 → Counts hash 4194304 (sizeAt each place) sha256 object
  size : (objects.map ByteArray.size).sum = each.bytes
  digest : hash ⟨(objects.flatMap (·.data.toList)).toArray⟩ = each.sha256

/-- An answer's member `bundle` speaks of `packed`, this bundle's archive: its name, its size, the
sizes of all its files together. (That its path is the name's: the wire's own rule.) -/
def Refers (hash : Bytes → String) (packed : Bytes) (bundle : Bundle) (answer : Value) : Prop :=
  ∃ said, answer.get? "bundle" = some said ∧ said.get? "sha256" = some (.str (hash packed)) ∧
    said.get? "packed_bytes" = some (.int packed.size) ∧
    said.get? "unpacked_bytes" =
      some (.int (((content bundle).map (·.bytes.size)).sum : Nat))

/-- What the service adds to an entry's own members is not among these. -/
def own : List String :=
  ["id", "revision", "title", "kind", "claim", "subject", "targets", "toolchain", "licence_spdx",
    "terms", "code", "checker"]

/-! ## D2 Unpacking -/

open Fvapi.Bundle (Step)

/-- The names of a path, one behind the other. -/
def way (path : String) : List String := (names path).map String.ofList

/-- What stands below a new directory, each thing under its way; `[]` = that directory. -/
structure Disk where
  directories : List (List String) := [[]]
  files : List (List String × Bytes) := []

/-- Nothing there has this way, not even on a disk that minds no case. -/
def Disk.Free (disk : Disk) (way : List String) : Prop :=
  ∀ other ∈ disk.directories ++ disk.files.map Prod.fst,
    other.map (fun name => lower name.toList) ≠ way.map (fun name => lower name.toList)

/-- A step succeeds where the directory above is there + nothing has the name yet. -/
inductive Disk.Does : Disk → Step → Disk → Prop
  | directory {disk : Disk} {parent : List String} {name : String}
      (there : parent ∈ disk.directories) (free : disk.Free (parent ++ [name])) :
      Does disk (.directory (parent ++ [name]))
        { disk with directories := disk.directories ++ [parent ++ [name]] }
  | file {disk : Disk} {parent : List String} {name : String} {bytes : Bytes}
      (there : parent ∈ disk.directories) (free : disk.Free (parent ++ [name])) :
      Does disk (.file (parent ++ [name]) bytes)
        { disk with files := disk.files ++ [(parent ++ [name], bytes)] }

/-- One step behind the other, all of them. -/
inductive Disk.Runs : Disk → List Step → Disk → Prop
  | done {disk : Disk} : Runs disk [] disk
  | step {disk next last : Disk} {step : Step} {steps : List Step}
      (first : Does disk step next) (rest : Runs next steps last) :
      Runs disk (step :: steps) last

/-- The content's files, each with its bytes under its way, + the directories on these ways. -/
def Unpacked (content : Content) (disk : Disk) : Prop :=
  disk.files = content.map (fun file => (way file.path, file.bytes)) ∧
    ∀ place, place ∈ disk.directories ↔
      ∃ file ∈ content, ∃ name rest, way file.path = place ++ name :: rest

end FvapiSpec.Bundle
