import Fvapi.Store.A3Overlay
import FvapiRef.Store.Commands

/-! SW-A8 thin seam (`docs/contracts/U4A-storewalk.md` `| SW-A8 |`: "`ref ∈ pre.descriptors` exact
incl. miss/other kind/wrong length"): the shipped twins `committedChallengeA8` + `descriptorHasA8`
over startup's index (`GenIndex.ofState base`) + the NEW key set observed over a serial step's NEW
events, beside the frozen `CommittedChallenge` + descriptor membership, on hand-built states. No
native route sends C09 an alias ref (a committed digest under another kind or length): the record
load refuses it before the membership test (`a8-cases.py` T5 drives C06's aliases natively); no
native route repeats a provision whose closure is broken: startup refuses such a store.
(1) grid: committed bases (groups 1…G; provision events for profiles + challenges, audit events
between) with NEW events at G + 1; every receipt triple and every ref over kinds × digests ×
lengths → twin = frozen. (2) named: the alias, NEW and never-seen answers at their expected values
on both sides. (3) invalid states (a stored descriptor without a provision event, a descriptor
root on a non-provision event, a committed event stamped past the generation): the violated
validity conjunct is asserted; twin vs frozen = recorded (the twins' domain = valid serial
prestates). (4) an exact repeat through the prepared decision (C09, no state change): its record's
closure is still visited, so a missing object below it → an object error; the whole closure → ok,
the state unchanged. Exit 0 iff every asserted case passes. -/

open Fvapi.Store Fvapi.Json

private def zeros (k : Nat) : String := String.ofList (List.replicate k '0')

private def ref (kind : Kind) (digest bytes : Nat) : AnyRecordRef :=
  ⟨kind, ⟨zeros 63 ++ toString digest⟩, bytes⟩

/-- Event `op` at generation `g`: a provision of `r`, else an audit root. -/
private def event (g op : Nat) (r : Option AnyRecordRef) : Event :=
  match r with
  | some r => ⟨op, g, "provision", "c", [.descriptor r]⟩
  | none => ⟨op, g, "x", "c", [.audit op]⟩

private def groupEvents (g start : Nat) (group : List (Option AnyRecordRef)) : List Event :=
  (List.range group.length).zip group |>.map fun (i, r) => event g (start + i + 1) r

/-- One list per committed group (generations `g`, `g + 1`, …), operations numbered on. -/
private def eventsOf : List (List (Option AnyRecordRef)) → Nat → Nat → List Event
  | [], _, _ => []
  | group :: rest, g, start =>
    groupEvents g start group ++ eventsOf rest (g + 1) (start + group.length)

private def descriptorsOf (events : List Event) : List AnyRecordRef :=
  events.flatMap fun e => e.roots.filterMap fun
    | .descriptor r => some r
    | _ => none

private def stateOf (generation : Nat) (events : List Event) : State :=
  { store := zeros 32, generation, founder := "c", counters := { operation := events.length },
    authority := Hist.ofList events, descriptors := Hist.ofList (descriptorsOf events) }

/-- A committed base + NEW events at G + 1 (the generation kept): a serial prestate. -/
private def serial (groups : List (List (Option AnyRecordRef)))
    (fresh : List (Option AnyRecordRef)) : State × State :=
  let committed := eventsOf groups 1 0
  let added := groupEvents (groups.length + 1) committed.length fresh
  (stateOf groups.length committed, stateOf groups.length (committed ++ added))

/-- A receipt naming challenge digest `d` with length `bytes` (the two fields C06 reads). -/
private def receipt (d bytes : Nat) : Value :=
  .obj [("challenge", .obj [("kind", .str "challenge"),
    ("sha256", .str (zeros 63 ++ toString d)), ("bytes", .int bytes)])]

private def twinChallenge (base : State) (v : Value) : Bool :=
  committedChallengeA8 (GenIndex.ofState base) v

private def twinHas (base pre : State) (r : AnyRecordRef) : Bool :=
  descriptorHasA8 (GenIndex.ofState base)
    (({} : KeySet).observe (pre.authority.drop base.authority.length)) r

private def frozenChallenge (pre : State) (v : Value) : Bool :=
  Decidable.decide (CommittedChallenge pre v)

private def frozenHas (pre : State) (r : AnyRecordRef) : Bool :=
  Decidable.decide (r ∈ pre.descriptors)

/-- Every receipt triple + every ref over the box: the mismatch count and the case count. -/
private def grid (base pre : State) : Nat × Nat := Id.run do
  let mut bad := 0
  let mut n := 0
  for d in List.range 6 do
    for bytes in [1, 2, 3] do
      n := n + 1
      if twinChallenge base (receipt d bytes) != frozenChallenge pre (receipt d bytes) then
        bad := bad + 1
      for kind in [Kind.challenge, Kind.verificationProfile] do
        n := n + 1
        if twinHas base pre (ref kind d bytes) != frozenHas pre (ref kind d bytes) then
          bad := bad + 1
  return (bad, n)

private def P : Option AnyRecordRef := some (ref .verificationProfile 1 2)
private def C : Option AnyRecordRef := some (ref .challenge 2 2)
private def N : Option AnyRecordRef := some (ref .challenge 3 2)

/-- A digest per length: enough for a closure of three objects of different sizes. -/
private def hash : Hash := fun bytes =>
  let digits := toString bytes.size
  ⟨zeros (64 - digits.length) ++ digits⟩

/-- A challenge record over two blobs (all of it, or without the second blob) + its reference. -/
private def challenge (whole : Bool) : Except ReadError (CandidateData × AnyRecordRef) := do
  let (one, source) ← CandidateData.putBlob {} hash ⟨#[1]⟩
  let artifact : BlobRef := ⟨hash ⟨#[1, 2]⟩, 2⟩
  let two ← if whole then Prod.fst <$> one.putBlob hash ⟨#[1, 2]⟩ else pure one
  two.putRecord hash .challenge (jsonObject [("caller_id", .str "c"),
    ("format", .str "synthetic.challenge.v1"), ("version", .int 1),
    ("challenge", blobValue artifact), ("expected_source", blobValue source),
    ("snapshot_sha256", .str source.digest.hex), ("provenance", .str "founder_provisioned"),
    ("provisioned_ms", .int 0)])

/-- The repeated provision of a descriptor the state already holds: refused | the state kept. -/
private def repeated (whole : Bool) : Except ReadError String := do
  let (data, reference) ← challenge whole
  let s := stateOf 1 (eventsOf [[some reference]] 1 0)
  let ov : A3Overlay := ⟨{}, {}, {}, {}, PointSidecars.ofState s, {}, BasisIndex.ofState s,
    GenIndex.ofState s, {}⟩
  let policy : OwnerPolicy := ⟨fun _ _ => true, fun _ _ => true, fun _ _ _ => true, fun _ _ => true,
    fun _ _ _ => true, fun _ _ => true, fun _ _ => true⟩
  let (decision, _) := decidePreparedFastBy a3Source (fun _ _ _ _ _ => true) policy hash s ov
    (.provision "c" reference) ⟨0, []⟩ data fun data _ _ => .ok data
  return match decision.outcome with
    | .error (.object _) => "object"
    | .error (.semantic _) => "semantic"
    | .ok effect => if effect.state.counters.operation == 1 then "kept" else "changed"

def main : IO UInt32 := do
  let bad ← IO.mkRef 0
  let check (name : String) (ok : Bool) (detail : String) : IO Unit := do
    if ok then IO.println s!"a8-seam {name} PASS {detail}"
    else
      IO.println s!"a8-seam {name} FAIL {detail}"
      bad.modify (· + 1)
  -- (1) the grid: committed provisions + NEW events, aliases of kind and length included
  for (name, groups, fresh) in [
      ("genesis", ([] : List (List (Option AnyRecordRef))), ([] : List (Option AnyRecordRef))),
      ("genesis-new", [], [P, C]), ("committed", [[P, C]], []),
      ("committed-new", [[P, C], [none, none]], [N, none]),
      ("late-groups", [[P], [none], [C], [none, none]], [none, N, none]),
      ("alias-kinds", [[some (ref .verificationProfile 2 2), C]],
        [some (ref .verificationProfile 3 2)]),
      ("alias-lengths", [[C, some (ref .challenge 2 3)], [none]], [some (ref .challenge 2 1)]),
      ("new-only", [[none, none]], [P, C, N])] do
    let (base, pre) := serial groups fresh
    let (miss, n) := grid base pre
    check s!"grid-{name}" (miss == 0) s!"cases={n} mismatches={miss}"
  -- (2) named answers on one scene: P + C committed, N provisioned by this evaluation
  let (base, pre) := serial [[P, C], [none]] [N]
  for (name, d, bytes, want) in [("committed", 2, 2, true), ("other-kind", 1, 2, false),
      ("wrong-length", 2, 3, false), ("new", 3, 2, false), ("never-seen", 4, 2, false)] do
    check s!"c06-{name}" (twinChallenge base (receipt d bytes) == want &&
      frozenChallenge pre (receipt d bytes) == want) s!"twin = frozen = {want}"
  for (name, r, want) in [("committed", ref .challenge 2 2, true),
      ("other-kind", ref .verificationProfile 2 2, false),
      ("wrong-length", ref .challenge 2 3, false),
      ("new", ref .challenge 3 2, true), ("profile", ref .verificationProfile 1 2, true),
      ("profile-as-challenge", ref .challenge 1 2, false),
      ("never-seen", ref .challenge 4 2, false)] do
    check s!"c09-{name}" (twinHas base pre r == want && frozenHas pre r == want)
      s!"twin = frozen = {want}"
  -- (3) invalid states: the violated conjunct asserted; twin vs frozen recorded
  let orphan : State := { stateOf 1 (eventsOf [[P]] 1 0) with
    descriptors := Hist.ofList [ref .verificationProfile 1 2, ref .challenge 2 2] }
  check "invalid-orphan" (descriptorsOf orphan.authority.newest.reverse !=
    orphan.descriptors.newest.reverse) "a stored descriptor without its provision event"
  let rootless := stateOf 1 [⟨1, 1, "x", "c", [.descriptor (ref .challenge 2 2)]⟩]
  check "invalid-command" (rootless.authority.newest.any fun e =>
    e.command != "provision" && e.roots.any fun
      | .descriptor _ => true
      | _ => false) "a descriptor root on a non-provision event"
  let stamped := stateOf 1 (eventsOf [[P], [C]] 1 0)
  check "invalid-stamp" (generationGroups (stamped.authority.map Event.generation) !=
    List.range' 1 stamped.generation) "a committed event past the generation (startup refuses)"
  for (name, s) in [("orphan", orphan), ("command", rootless), ("stamp", stamped)] do
    let (miss, n) := grid s s
    IO.println s!"a8-seam invalid-{name} INFO twin≠frozen {miss} of {n}"
  -- (4) an exact repeat still visits its record's closure
  for (name, whole, want) in [("whole", true, "kept"), ("broken", false, "object")] do
    let got := match repeated whole with
      | .ok word => word
      | .error _ => "setup"
    check s!"repeat-{name}" (got == want) s!"{got}"
  let n ← bad.get
  IO.println s!"a8-seam bad={n}"
  return if n == 0 then 0 else 1
