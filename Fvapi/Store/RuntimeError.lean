import Fvapi.Store.Checked

namespace Fvapi.Store

inductive NamespaceMode where
  | renameNoReplace | linkUnlink
  deriving Repr, DecidableEq

inductive CommitStatus where
  | knownNotCommitted | indeterminate
  deriving Repr, DecidableEq

inductive IoCause where
  | errno (value : Nat)
  | retryExhausted | noProgress | alreadyClosed
  deriving Repr, DecidableEq

inductive RuntimeError where
  | semantic (error : Error)
  | object (error : ReadError)
  | busy (resource : String)
  | storeLocked | exists | closed | unavailable
  | unsupportedFilesystem (profile : NamespaceMode)
  | stopped (status : CommitStatus)
  | io (operation : String) (cause : IoCause) (secondary : Option (String × Nat))
  deriving Repr, DecidableEq

def RuntimeError.ofDecision : DecisionError → RuntimeError
  | .semantic error => .semantic error
  | .object error => .object error

end Fvapi.Store
