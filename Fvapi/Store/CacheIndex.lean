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

private instance : Ord (Bool × String) := lexOrd

private theorem cache_compare_lex (first second : Bool × String) :
    cacheCompare first second = compare first second := by
  obtain ⟨a, b⟩ := first
  obtain ⟨c, d⟩ := second
  show cacheCompare (a, b) (c, d) = (compare a c).then (compare b d)
  unfold cacheCompare
  dsimp only
  cases compare a c <;> rfl

private instance : Std.TransCmp cacheCompare := by
  have same : cacheCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun a => funext fun b => cache_compare_lex a b
  rw [same]
  infer_instance

private instance : Std.LawfulEqCmp cacheCompare := by
  have same : cacheCompare = (compare : Bool × String → Bool × String → Ordering) :=
    funext fun a => funext fun b => cache_compare_lex a b
  rw [same]
  infer_instance

theorem cacheKeyOf_inj {first second : ObjectKey} (same : cacheKeyOf first = cacheKeyOf second) :
    first = second := by
  obtain ⟨space, ⟨hex⟩⟩ := first
  obtain ⟨space', ⟨hex'⟩⟩ := second
  simp only [cacheKeyOf, Prod.mk.injEq] at same
  obtain ⟨spaces, rfl⟩ := same
  cases space <;> cases space' <;> simp_all

/-- The keyed lookup = `cached` (the first matching entry) on every cache. -/
theorem cacheIndexOf_get (cache : ReadCache) (key : ObjectKey) :
    (cacheIndexOf cache).get? (cacheKeyOf key) = cached cache key := by
  have general : ∀ (items : ReadCache) (index : CacheIndex),
      (items.foldl (fun index item => index.insertIfNew (cacheKeyOf item.key) item) index).get?
          (cacheKeyOf key) =
        (index.get? (cacheKeyOf key)).or (items.find? fun item => item.key == key) := by
    intro items
    induction items with
    | nil => intro index; simp
    | cons item rest ih =>
      intro index
      rw [List.foldl_cons, ih]
      simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insertIfNew,
        Std.LawfulEqCmp.compare_eq_iff_eq, Std.TreeMap.mem_iff_contains,
        Std.TreeMap.contains_eq_isSome_getElem?, List.find?_cons]
      by_cases same : item.key = key
      · subst same
        cases index[cacheKeyOf item.key]? <;> simp
      · have different : cacheKeyOf item.key ≠ cacheKeyOf key :=
          fun h => same (cacheKeyOf_inj h)
        have unequal : (item.key == key) = false := by simp [same]
        simp [different, unequal]
  unfold cacheIndexOf cached
  rw [general]
  simp

theorem cacheSourceIdx_eq (cache : ReadCache) :
    cacheSourceIdx (cacheIndexOf cache) = cacheSource cache := by
  funext key
  simp only [cacheSourceIdx, cacheSource, cacheIndexOf_get]
  rfl

theorem cacheWorldIdx_eq (cache : ReadCache) :
    cacheWorldIdx (cacheIndexOf cache) = cacheWorld cache := by
  simp only [cacheWorldIdx, cacheWorld, cacheIndexOf_get]
  rfl

end Fvapi.Store
