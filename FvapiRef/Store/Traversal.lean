import Fvapi.Store.Traversal

namespace Fvapi.Store

def visit (hash : Hash) (observed : ObjectObservations) (cache : ReadCache)
    (reference : ObjectRef) : Except ReadError (ReadCache × ObjectValue) × List ObjectKey :=
  let (result, reads) := visitList hash observed cache [reference]
  match result with
  | .error error => (.error error, reads)
  | .ok final =>
    match cached final (objectKey reference) with
    | none => (.error (.corrupt .graph), reads)
    | some entry =>
      ((readObject hash reference (.bytes entry.bytes)).map (fun value => (final, value)), reads)

end Fvapi.Store
