import FvapiProof.Store.LivePin

/-! Store walks SW-K2, pins + cursors (contract K6: "pins and cursors retain neither" the current
projection nor dirty state; "clear the new fields in both pin/cursor roots"): every pin and bound
collection of a read state holds a root without the fields that the writer alone reads (SW-K2
index sidecars + size cache, SW-N6a generation index, SW-N4 written flags, SW-A3 attempt positions,
section A point sidecars), kept by every read-state transition (`LivePin.Holds`). The row index
stays: a page of rows is read from it. -/
namespace FvapiProof.Store.K2Pins

open Fvapi.Store FvapiProof.Store.LivePin

/-- A read root without writer-only state. -/
def WriterFree (root : SealedRoot) : Prop :=
  root.chunks = {} ∧ root.gens = {} ∧ root.written = {} ∧ root.sizes = {} ∧
    root.positions = {} ∧ root.points = {} ∧ root.basisIdx = {}

/-- Every pin and bound collection holds a writer-free root. -/
def ReadsFree : ReadState → Prop :=
  Holds (fun pin => WriterFree pin.root) fun bound => WriterFree bound.root

/-- A pin `bindPin` installs is writer-free. -/
theorem readsFree_bindPin {limits : Limits} {reads after : ReadState} {instanceId id : String}
    {root : SealedRoot} (free : ReadsFree reads)
    (installed : bindPin limits reads instanceId id root = .ok after) : ReadsFree after :=
  holds_bindPin free ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ installed

theorem readsFree_firstPage {hash : Hash} {limits : Limits} {reads after : ReadState}
    {pin : ReadPin} {data : CandidateData} {caller collection : String} {filter : Fvapi.Json.Value}
    {owner : Option BlobRef} {position limit budget now : Nat} {tape rest : List Entropy}
    {value : Fvapi.Json.Value} (free : ReadsFree reads) (pinFree : WriterFree pin.root)
    (ran : (firstPage hash limits reads pin data caller collection filter owner position limit
      budget now).run tape = (.ok (after, value), rest)) : ReadsFree after :=
  holds_firstPage free (fun _ _ _ _ _ => pinFree) ran

end FvapiProof.Store.K2Pins
