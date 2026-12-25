import Fvapi.Store.CostTyped
import Fvapi.Store.CostJson
import Fvapi.Store.Candidates
import Fvapi.Store.TraversalFast

/-! E-A40 slice 2a (hard seam): charge of the canonical DFS `visitListFast` → `traverseFast` over
staged sources, site by site from `.lake/build/ir/Fvapi/Store/{TraversalFast,Codec,Objects,
Schema,Candidates}.c` + `Fvapi/Hash/Sha256.c` + `c/fvapi_sha256.c`, with Lean 4.35's runtime rules
(`src/runtime/object.cpp`, `lean.h`) and the statically linked libc++ (`std::__1`).
Exclusivity: the DFS threads its cache, task cells and read cells linearly, so a reuse site costs 0
where the reused object was built fresh by the DFS itself; objects the caller supplies (reference
objects) are charged at their allocation. The per-object read + edge charges are parameters
(`CostRecord.readObjectCharge`, `valueEdgesCharge`). -/

namespace Fvapi.Store.Cost

open Fvapi.Json

/-- `Hex 64` of a digest string (`instDecidableValid`/`__1`, Schema.c): the size guard, then
`lean_string_data` + `List.all lowerHex`. -/
def hexCheckCharge (hex : String) : Charge :=
  if hex.utf8ByteSize = 64 then stringData hex else {}

/-- `ObjectRef.Valid` (`instDecidableValid__2`): `Hex 64`, then (records: `1 ≤ bytes`) the
`2^53 - 1` literal, re-parsed by GMP at every evaluation (`lean_cstr_to_nat`). -/
def refValidCharge : ObjectRef → Charge
  | .blob r =>
    hexCheckCharge r.digest.hex +
      if Hex 64 r.digest.hex then maxIntLiteral else {}
  | .record r =>
    hexCheckCharge r.digest.hex +
      if Hex 64 r.digest.hex ∧ 1 ≤ r.bytes then maxIntLiteral else {}

/-- `objectKey` (Objects.c): one `ObjectKey` (digest + space byte). -/
def objectKeyCharge : Charge := ctorS 1 1

/-- `List.toByteArray` (Init): `push` from the shared empty array, each growth a copy at
capacity 2(cap + 1): 2, 6, 14, … (24 B header each). -/
def toByteArrayCharge (n : Nat) : Charge := go 0 0
where
  /-- `cap` = current capacity, `held` = bytes pushed so far (`held ≤ cap`). -/
  go (cap held : Nat) : Charge :=
    if held < n then
      if held < cap then go cap (held + 1)
      else
        let next := 2 * (cap + 1)
        ⟨0, 1, 24 + next⟩ + go next (held + 1)
    else {}
  termination_by n - held

/-- `n` pushes of `u`-byte scalars onto a string buffer. -/
def pushes (buf : Buf) (u : Nat) : Nat → Charge × Buf
  | 0 => ({}, buf)
  | k + 1 =>
    let (first, mid) := push buf u
    let (rest, last) := pushes mid u k
    (first + rest, last)

/-- `Fvapi.Store.sha256 bytes` = `hex (sha256 bytes.toByteArray)`: the input copy, the shim's
32-byte output (`lean_alloc_sarray(1, 32, 32)`: 56 B), and `hex`'s 64 ASCII pushes from `""`. -/
def sha256Charge (n : Nat) : Charge :=
  toByteArrayCharge n + heap 56 + (pushes emptyBuf 1 64).1

/-- `CandidateData.observe` (Candidates.c): the `objectAddress` pair, then the tree lookup's
`some`, reused in place as `SourceRead.bytes` on a hit. -/
def observeCharge (data : CandidateData) (key : ObjectKey) : Charge :=
  pair + match data.observe key with
    | .bytes _ => box1
    | _ => {}

/-- `n - 1` (`lean_nat_sub`) on a GMP-backed `n` of `L` 64-bit limbs (`lean_nat_big_sub`: the
`mpz` copy, `of_size_t(1)`, `mpz_sub` growing to L + 1 limbs, the result's `mpz_object` + its limb
copy): 1 small object (24 B) + 5 libc `malloc` + 2 `realloc` (L = 9: 72, 8, 8, 72, 72 and 16, 80 B).
A scalar `n` (< 2^63) allocates nothing. -/
def predCharge (n : Nat) : Charge :=
  if n < 2 ^ 63 then {} else
    let limbs := Nat.log2 n / 64 + 1
    ⟨1, 7, 32 * limbs + 64⟩

/-- Ghost allocation state of a `Std.HashMap` (`Raw` = size + bucket array): bucket count and
whether the map object, its bucket array and its nodes are exclusive. -/
structure MapShape where
  size : Nat
  buckets : Nat
  own : Bool

/-- The FastCache's empty maps: one persistent 16-bucket constant (`visitListFast___closed__2`). -/
def MapShape.empty : MapShape := ⟨0, 16, false⟩

/-- `Raw₀.insert` of a fresh key: the map object (reused when exclusive), the bucket array copied
when shared (`lean_array_uset` → same capacity) with every shared node copied by a later move, one
`AssocList.cons` node, and `expand` once 4·size/3 exceeds the buckets: a nil array of twice the
buckets, exclusive nodes moved in place. -/
def MapShape.insertNew (m : MapShape) : Charge × MapShape :=
  let copy : Charge := if m.own then {} else pair + arrayObj m.buckets
  let size := m.size + 1
  if size * 4 / 3 ≤ m.buckets then (copy + ctor 3, ⟨size, m.buckets, true⟩)
  else
    let moved : Charge := if m.own then {} else times m.size (ctor 3)
    (copy + ctor 3 + arrayObj (2 * m.buckets) + moved, ⟨size, 2 * m.buckets, true⟩)

/-- `Raw₀.insert` of a present key (`replace`): free when exclusive; a shared map copies its
object, bucket array and (at most) every node on the key's bucket path. -/
def MapShape.insertPresent (m : MapShape) : Charge × MapShape :=
  if m.own then ({}, m)
  else (pair + arrayObj m.buckets + times m.size (ctor 3), { m with own := true })

/-- Ghost shape of a `FastCache`: its object, the entry array and both maps. -/
structure CacheShape where
  own : Bool
  entries : Acc
  index : MapShape
  shades : MapShape

/-- `{}` (`visitListFast___closed__3`): persistent; `#[]` + the shared empty map twice. -/
def CacheShape.empty : CacheShape := ⟨false, emptyAcc, .empty, .empty⟩

/-- `FastCache.push`: the `(key, bytes)` pair, the entry push, a fresh key in both maps, and the
cache object when shared. -/
def CacheShape.push (c : CacheShape) : Charge × CacheShape :=
  let (grow, entries) := arrayPush c.entries
  let (indexCost, index) := c.index.insertNew
  let (shadeCost, shades) := c.shades.insertNew
  (pair + grow + indexCost + shadeCost + (if c.own then {} else ctor 3),
    ⟨true, entries, index, shades⟩)

/-- `FastCache.blacken`: the key is present in `shades`. -/
def CacheShape.blacken (c : CacheShape) : Charge × CacheShape :=
  let (cost, shades) := c.shades.insertPresent
  (cost + (if c.own then {} else ctor 3), { c with own := true, shades })

/-- `FastCache.find?` hit: `AssocList.get?`'s `some` (reused for the result) + the `CacheEntry`
(2 fields + shade byte). A miss allocates nothing. -/
def findHitCharge : Charge := box1 + ctorS 2 1

/-- One DFS failure exit: the `Except.error` wrapper (`fresh` = reused, else a 16 B cell), the
in-place reversal of the exclusive read list, the result pair. -/
def exitCharge (fresh : Bool) : Charge := (if fresh then {} else box1) + pair

/-- `traverseFast` (TraversalFast.c), the cache's ghost shape threaded beside the real cache.
`read ref source` = the charge of `readObject hash ref source`; `edgesCost value` = the charge of
`valueEdges value` (blobs: none); `fresh ref source` = whether a failed read returns a fresh
(reusable) error cell rather than a closed constant. The edge list is fresh, so `mapTR` rebuilds
its cells in place: one `enter` per edge. Each fresh key decrements the GMP-backed fuel
(`addressKeyBudget`). A closed-constant exit (invalid reference, fuel 0, gray reuse, non-byte
source) is re-wrapped by `visitListFast` (its shared `error` cell cannot be reused): `box1`. -/
def traverseFastCharge (hash : Hash) (observed : ObjectObservations)
    (observeCost : ObjectKey → Charge) (read : ObjectRef → SourceRead → Bool → Charge)
    (edgesCost : ObjectValue → Charge) (fresh : ObjectRef → SourceRead → Bool) (fuel : Nat)
    (cache : FastCache)
    (shape : CacheShape) (tasks : List VisitTask) : Charge :=
  match tasks with
  | [] => box1 + pair
  | .finish key :: rest =>
    let (cost, next) := shape.blacken
    cost + traverseFastCharge hash observed observeCost read edgesCost fresh fuel
      (cache.blacken key) next rest
  | .enter reference :: rest =>
    refValidCharge reference +
    if ¬ reference.Valid then box1 + pair else
    let key := objectKey reference
    objectKeyCharge +
    match cache.find? key with
    | some entry =>
      findHitCharge + read reference (.bytes entry.bytes) false +
      match readObject hash reference (.bytes entry.bytes) with
      | .error _ => exitCharge (fresh reference (.bytes entry.bytes))
      | .ok _ =>
        if entry.shade = .gray then box1 + pair
        else traverseFastCharge hash observed observeCost read edgesCost fresh fuel cache shape
          rest
    | none =>
      let source := observed key
      observeCost key + read reference source true +
      match readObject hash reference source with
      | .error _ => exitCharge (fresh reference source)
      | .ok value =>
        match source with
        | .bytes bytes =>
          match fuel with
          | 0 => box1 + pair
          | remaining + 1 =>
            let (pushCost, next) := shape.push
            let edges := valueEdges value
            predCharge fuel + pushCost + edgesCost value + times edges.length (ctor 1) + cell +
              traverseFastCharge hash observed observeCost read edgesCost fresh remaining
                (cache.push key bytes) next
                (edges.map VisitTask.enter ++ .finish key :: rest)
        | _ => box1 + pair
termination_by (fuel, tasks.length)
decreasing_by all_goals simp_wf; omega

/-- `visitListFast` from an empty cache: the task list (`mapTR` of `enter` over the caller's
list: a cell + an `enter` each), the DFS, and on success `FastCache.toList`
(`lean_array_to_list`: one cell per entry, rebuilt in place by the map with one `CacheEntry`
each); the result cells reuse the DFS's exclusive ones. -/
def visitListCharge (hash : Hash) (observed : ObjectObservations)
    (observeCost : ObjectKey → Charge) (read : ObjectRef → SourceRead → Bool → Charge)
    (edgesCost : ObjectValue → Charge) (fresh : ObjectRef → SourceRead → Bool)
    (references : List ObjectRef) : Charge :=
  mapTR references.length (ctor 1) +
    traverseFastCharge hash observed observeCost read edgesCost fresh addressKeyBudget {} .empty
      (references.map VisitTask.enter) +
    match (traverseFast hash observed addressKeyBudget {} (references.map VisitTask.enter) []).1
    with
    | .ok cache => times cache.entries.size (cell + ctorS 2 1)
    | .error _ => {}

end Fvapi.Store.Cost
