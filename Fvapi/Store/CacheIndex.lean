import Fvapi.Store.Graph

namespace Fvapi.Store

/-! Store walks SW-K4a: the construction check's lookups into the first walk's cache through a
keyed map built once per decision (`cached` searched the list per key: m(m+1)/2 inspections for m
distinct keys). The first occurrence of a key wins, as in `List.find?`, so the keyed views equal
`cacheSource` / `cacheWorld` on every cache, duplicates and misses included. -/

def cacheKeyOf (key : ObjectKey) : Bool × String := (key.space == .record, key.digest.hex)

def cacheCompare (first second : Bool × String) : Ordering :=
  match compare first.1 second.1 with
  | .eq => compare first.2 second.2
  | other => other

abbrev CacheIndex := Std.TreeMap (Bool × String) CacheEntry cacheCompare

def cacheIndexOf (cache : ReadCache) : CacheIndex :=
  cache.foldl (fun index item => index.insertIfNew (cacheKeyOf item.key) item) {}

def cacheSourceIdx (index : CacheIndex) : ObjectObservations := fun key =>
  match index.get? (cacheKeyOf key) with
  | none => .missing
  | some entry => .bytes entry.bytes

def cacheWorldIdx (index : CacheIndex) : World := {
  bytes := fun ref => (index.get? (cacheKeyOf (objectKey ref))).map CacheEntry.bytes
  records := fun ref => do
    let item ← index.get? (cacheKeyOf (objectKey (.record ref)))
    match decodeRecord ref.kind item.bytes with
    | .ok payload => some payload
    | .error _ => none
}

end Fvapi.Store
