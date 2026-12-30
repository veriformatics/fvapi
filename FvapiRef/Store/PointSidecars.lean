import Fvapi.Store.PointSidecars

namespace Fvapi.Store

instance : Append StateDelta :=
  ⟨fun a b => ⟨a.revisions ++ b.revisions, a.origins ++ b.origins, a.answers ++ b.answers,
    a.entries ++ b.entries, a.deliveries ++ b.deliveries⟩⟩

end Fvapi.Store
