import Fvapi.Store.ObserveEmit

namespace Fvapi.Store.ObserveEmit

open Fvapi.Json Fvapi.Store.ObserveRows

/-- The frozen attachment it stands for. -/
def Sourced.attachment (a : Sourced) : DevProtocol.Attachment :=
  ⟨a.id, DevTransfer.partBytes (a.bytes, a.length)⟩

end Fvapi.Store.ObserveEmit
