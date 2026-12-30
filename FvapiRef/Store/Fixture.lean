import Fvapi.Store.Fixture

namespace Fvapi.Store

def sourceFromImage (root : Nat) (image : Image) (path : String) : SourceRead :=
  sourceWith image.inode image.binding root path

/-- Namespace/digest is the lookup key. Recovery validates every acquired object afterward. -/
def observationsFromImage (root : Nat) (image : Image) : ObjectObservations :=
  fun key => sourceFromImage root image (objectPath key)

end Fvapi.Store
