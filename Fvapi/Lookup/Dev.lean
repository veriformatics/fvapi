import Fvapi.Lookup

/-! `fvapi dev lookup run` (contract `docs/contracts/U5-lookup.md` L13): discovery + order over a
shelf that grows entry by entry through the store's own index edits; no store. One JSON object a
line in, one a line out. -/
namespace Fvapi.Lookup.Dev

open Fvapi.Json Fvapi.Store

private def admitSchema : Schema := .record [required "op" (literal "admit"),
  required "id" (atom .ident), required "revision" (atom .positive),
  optional "artifact" (atom .sha256), required "targets" targetsSchema]

private def lookupSchema : Schema :=
  .record [required "op" (literal "lookup"), required "keys" keysSchema]

private def admit (shelf : Shelf) (entry : Entry) : Shelf where
  spec := shelf.spec.applyEntry .spec entry
  digest := shelf.digest.applyEntry .digest entry
  subject := shelf.subject.applyEntry .subject entry
  entries := shelf.entries.insert (entry.identity.id, entry.identity.revision) entry

private def list (entries : List EntryId) : Value := .arr (entries.map entryValue)

private def found (shelf : Shelf) (keys : Keys) : Value :=
  match shelf.lookup keys with
  | first :: others => .object [("hit", entryValue first), ("others", list others)]
  | [] => .object [("keys", .arr ((single keys).map fun (name, value, key) =>
      .object [("key", .str name), ("value", .str value), ("matched", list (shelf.lookup key))]))]

private def step (shelf : Shelf) (line : ByteArray) : Shelf × Value :=
  let invalid := (shelf, Value.object [("error", .str "invalid")])
  match Fvapi.Json.decode line with
  | .error _ => invalid
  | .ok value =>
    if Denotes admitSchema value ∧ TargetsLocal value then
      let identity : EntryId := ⟨textAt value "id", numberAt value "revision"⟩
      let subject := optionalValue "artifact_sha256" id (member value "artifact")
      if (shelf.entry? identity).isSome then invalid else
      let shelf := admit shelf ⟨identity, .object [("subject", .object subject),
        ("targets", field value "targets")]⟩
      (shelf, .object [("entries", .int shelf.entries.size)])
    else if Denotes lookupSchema value ∧ KeysNonempty (field value "keys") then
      let key (name : String) := (member (field value "keys") name).bind Value.asStr?
      (shelf, found shelf ⟨key "spec_id", key "artifact_sha256", key "statement_digest"⟩)
    else invalid

private partial def lines (text : ByteArray) (start : Nat) (shelf : Shelf) : IO Unit := do
  if text.size ≤ start then return
  let mut stop := start
  while stop < text.size && text[stop]! != 10 do stop := stop + 1
  let (shelf, reply) := step shelf (text.extract start stop)
  IO.println (String.fromUTF8! (Fvapi.Json.print reply))
  lines text (stop + 1) shelf

def run : List String → IO UInt32
  | ["run"] => do
    lines (← (← IO.getStdin).readBinToEnd) 0 {}
    return 0
  | _ => do IO.eprint "usage: fvapi dev lookup run\n"; return 2

end Fvapi.Lookup.Dev
