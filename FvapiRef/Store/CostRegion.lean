
/-! E-A40 v2.1 C4 (consultant-47 § C4): the retention-aware peak fold of one region. Fresh bytes
only: the entry carry + loans enter separately. A child event = cumulative `c`, retained at exit
`r`, peak `p`, each bounding every exit of that child (normal or error). Own allocations + the
completed children's retained results stay charged until the region exits (an actual early free
only adds slack): the exit is the region's only release. -/
namespace Fvapi.Store.Cost

/-- One step of a region's execution: a parent-own allocation, or a child region. -/
inductive RegionEvent where
  | own (bytes : Nat)
  | child (cumulative retained peak : Nat)

/-- Cumulative fresh allocation; `held` = live fresh after the last event; `peak` = the largest
live fresh at an event point. -/
structure RegionCharge where
  cumulative : Nat
  held : Nat
  peak : Nat

def RegionCharge.step (s : RegionCharge) : RegionEvent → RegionCharge
  | .own bytes => ⟨s.cumulative + bytes, s.held + bytes, max s.peak (s.held + bytes)⟩
  | .child c r p => ⟨s.cumulative + c, s.held + r, max s.peak (s.held + p)⟩

def regionFold (events : List RegionEvent) : RegionCharge :=
  events.foldl RegionCharge.step ⟨0, 0, 0⟩

/-- Peak live fresh bytes: every event point and the exit before its release. -/
def regionPeak (events : List RegionEvent) : Nat :=
  max (regionFold events).peak (regionFold events).held

end Fvapi.Store.Cost
