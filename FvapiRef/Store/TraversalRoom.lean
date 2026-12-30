import Fvapi.Store.TraversalRoom

namespace Fvapi.Store

/-- The cut folded over a read list (the walks' specification). -/
def Room.fold (room : Room) (keys : List ObjectKey) : Option Room :=
  keys.foldlM Room.step room

end Fvapi.Store
