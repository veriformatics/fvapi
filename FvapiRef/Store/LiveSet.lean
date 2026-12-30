import Fvapi.Store.LiveSet

namespace Fvapi.Store

/-- Startup's live set from its closure visit (both startup routes): every cached object over
the installed candidate's own bytes (`data.observe`), counts = every edge occurrence + the root
mark. -/
def LiveSet.ofCache (cache : ReadCache) (data : CandidateData) (root : AnyRecordRef) : LiveSet :=
  let found := cache.filterMap fun item =>
    match data.observe item.key with
    | .bytes bytes => liveNewOf item.key bytes
    | _ => none
  LiveSet.advance {} found (some (objectKey (.record root))) none

end Fvapi.Store
