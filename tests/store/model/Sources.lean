import Fvapi.Store.Candidates

open Fvapi.Store

private def digest (c : Char) : Digest := ⟨String.ofList (List.replicate 64 c)⟩
private def expect (name : String) (passed : Bool) : IO Unit :=
  if passed then IO.println s!"store-sources: {name}: PASS"
  else throw (IO.userError s!"store-sources: {name}: FAIL")

private def must {α : Type} : Except ReadError α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError "store-sources: fixture")

def main : IO Unit := do
  let (selected, same) ← must (({} : CandidateData).putBlob (fun _ => digest 'a') ⟨#[0]⟩)
  let (equal, _) ← must (({} : CandidateData).putBlob (fun _ => digest 'a') ⟨#[0]⟩)
  let (unequal, _) ← must (({} : CandidateData).putBlob (fun _ => digest 'a') ⟨#[1]⟩)
  expect "unequal_physical_collision_refused" (match selected.mergeSources unequal with
    | .error (.corrupt .graph) => true | _ => false)
  let merged ← must (selected.mergeSources equal)
  expect "equal_physical_source_shared" (merged.objectCount == 1 &&
    decide (merged.observe (objectKey (.blob same)) = .bytes ⟨#[0]⟩))
  let (source, loose) ← must (({} : CandidateData).putBlob (fun _ => digest 'b') ⟨#[255, 0]⟩)
  let selectedRef : AnyRecordRef := ⟨.requestRecord, digest 'c', 1⟩
  let staleRef : AnyRecordRef := ⟨.requestRecord, digest 'd', 1⟩
  let selected ← must (selected.bind (.audit 1) selectedRef)
  let source ← must (source.bind (.audit 1) staleRef)
  let merged ← must (selected.mergeSources source)
  expect "private_raw_source_survives" (merged.objectCount == 2 &&
    decide (merged.observe (objectKey (.blob loose)) = .bytes ⟨#[255, 0]⟩))
  expect "selected_logical_bindings_authoritative"
    (decide (merged.address (.audit 1) = selectedRef))
  let pinned := merged.restrict [objectKey (.blob same)]
  expect "pin_excludes_private_source" (pinned.objectCount == 1 &&
    decide (pinned.observe (objectKey (.blob loose)) = .missing) &&
    decide (pinned.address (.audit 1) = selectedRef))
