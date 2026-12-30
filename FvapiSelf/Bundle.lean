import Fvapi.Bundle.Plan
import Fvapi.Bundle.Take
import FvapiSpec.Bundle

/-! What is claimed of the bundles' format (contract `docs/contracts/U8-bundles.md` part E). -/
namespace FvapiSelf.Bundle

open Fvapi.Bundle FvapiSpec.Bundle

/-- A3: the reader takes exactly the archives of proper contents. -/
def Reads : Prop := ∀ bytes content,
  Archive.read bytes = .ok content ↔ Proper content ∧ bytes.data.toList = archive content

/-- A2: the writer makes these archives. -/
def Writes : Prop := ∀ content, (Archive.write content).data.toList = archive content

/-- A2: any reader of the format finds the files, each once, with their names + bytes. -/
def Ordinary : Prop := ∀ content, Proper content →
  FvapiSpec.Ustar.members (archive content) = some (content.map member)

/-- B1: the manifest's reader takes exactly the prints of manifests that keep the rules. -/
def Manifests : Prop := ∀ text manifest,
  Manifest.read text = some manifest ↔ Fine manifest ∧ text.data.toList = print manifest

/-- B2: the bundle's reader takes exactly the archives of a manifest + the files that it lists,
whatever the hash is. -/
def Bundles : Prop := ∀ (hash : Bytes → String) bytes bundle,
  Fvapi.Bundle.read hash bytes = .ok bundle ↔
    Whole hash bundle ∧ bytes.data.toList = archive (content bundle)

/-- D1: what a client's tests of an archive or a piece, of one piece of an export + of a whole
export say. For an export of a manifest that keeps the rules, the pieces' sizes add up to its
own. -/
def Takes : Prop := ∀ (hash : Bytes → String),
  (∀ bytes sha256 object,
    archiveCounts hash bytes sha256 object = true ↔ Counts hash 16777216 bytes sha256 object) ∧
  (∀ each place object, pieceCounts hash each place object = true ↔
    ∃ sha256, each.pieces[place]? = some sha256 ∧
      Counts hash 4194304 (sizeAt each place) sha256 object) ∧
  (∀ each objects, exportCounts hash each objects = true ↔ Gathered hash each objects) ∧
  ∀ manifest, Fine manifest → ∀ each ∈ manifest.exports,
    ((List.range each.pieces.length).map (sizeAt each)).sum = each.bytes ∧
      ∀ place < each.pieces.length, 0 < sizeAt each place ∧ sizeAt each place ≤ 4194304

/-- D3: when a bundle, `packed` = its archive, is the one that the service's answer speaks of. -/
def Agrees : Prop := ∀ (hash : Bytes → String) packed bundle answer,
  (hitAgrees hash packed bundle answer = true ↔
    answer.get? "entry" = bundle.manifest.entry.get? "id" ∧
      answer.get? "revision" = bundle.manifest.entry.get? "revision" ∧
      Refers hash packed bundle answer) ∧
  (entryAgrees hash packed bundle answer = true ↔
    (∀ name ∈ own, answer.get? name = bundle.manifest.entry.get? name) ∧
      Refers hash packed bundle answer)

/-- D2: below a new directory every step of the plan succeeds, names nothing but plain names, + in
the end the content's files stand there with the directories on their ways, nothing else. -/
def Plans : Prop := ∀ content, Proper content →
  (∃ disk, Disk.Runs {} (plan content) disk ∧ Unpacked content disk) ∧
    ∀ step ∈ plan content, step.way ≠ [] ∧ ∀ name ∈ step.way, Segment name.toList

end FvapiSelf.Bundle
