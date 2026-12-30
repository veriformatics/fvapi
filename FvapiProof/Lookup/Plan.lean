import Fvapi.Lookup
import FvapiProof.Store.Matches

/-! A plan's parts, by what the shelf finds (`Fvapi.Lookup.plan`). -/
namespace FvapiProof.Lookup

open Fvapi.Json Fvapi.Store Fvapi.Lookup
open FvapiProof.Store

/-- A plan's command, by what is particular to a hit | a miss. -/
def commandOf (ask : Ask) (state : State) (more : List (String × Value)) : Value :=
  .object (more ++ [("context", ask.context), ("keys", keysValue ask.keys),
    ("basis", .object [("store_id", .str state.store), ("generation", .int state.generation),
      ("operation", .int state.counters.operation),
      ("catalog_revision", .int state.counters.catalog)]),
    ("expected_catalog_revision", .int state.counters.catalog)])

/-- How a plan asks for a list. -/
def queryOf (ask : Ask) (collection : String) (more : String × Value) (limit : Nat) : PageQuery :=
  { caller := textAt (field ask.context "actor") "caller_id", collection
    filter := .object [("keys", keysValue ask.keys), more], limit, budget }

variable {hash : Hash} {root : SealedRoot} {pin : ReadPin} {ask : Ask} {made : Plan}

theorem plan_miss (none' : root.shelf.lookup ask.keys = [])
    (ran : plan hash root pin ask = .ok made) :
    made.hit = none ∧ made.sources = ask.sources ∧
      made.command = commandOf ask root.state [("type", .str "lookup-miss")] ∧
      ((single ask.keys).mapM fun (name, _, key) =>
        pin.matched hash (queryOf ask "key_matches" ("key_name", .str name) shown)
          (root.shelf.lookup key)) = .ok made.lists := by
  unfold plan at ran
  simp only [none'] at ran
  obtain ⟨lists, is, ran⟩ := TierB.bind_eq_ok ran
  cases ran
  exact ⟨rfl, rfl, rfl, is⟩

/-- What is particular to a hit's command, its receipt apart. -/
def hitOf (first : EntryId) : List (String × Value) :=
  [("type", .str "lookup-hit"), ("entry", entryValue first)]

theorem plan_hit {first : EntryId} {others : List EntryId}
    (some' : root.shelf.lookup ask.keys = first :: others)
    (ran : plan hash root pin ask = .ok made) : ∃ entry bytes list,
    root.shelf.entry? first = some entry ∧
      receipt hash root entry (commandOf ask root.state (hitOf first)) = .ok bytes ∧
      pin.matched hash (queryOf ask "other_matches" ("hit", entryValue first) ask.limit) others =
        .ok list ∧ made.hit = some entry ∧ made.lists = [list] ∧
      made.sources = ask.sources ++ [.record .deliveryReceipt bytes] ∧
      made.command = commandOf ask root.state
        (("issuance", refValue ⟨.deliveryReceipt, hash bytes, bytes.size⟩) :: hitOf first) := by
  unfold plan at ran
  simp only [some'] at ran
  cases found : root.shelf.entry? first with
  | none => rw [found] at ran; cases ran
  | some entry =>
    rw [found] at ran
    dsimp only at ran
    obtain ⟨bytes, wrote, ran⟩ := TierB.bind_eq_ok ran
    obtain ⟨list, read, ran⟩ := TierB.bind_eq_ok ran
    cases ran
    exact ⟨entry, bytes, list, rfl, wrote, read, rfl, rfl, rfl, rfl⟩

end FvapiProof.Lookup
