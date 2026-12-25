import Lean.Elab.Command

namespace FvapiProof.Store

open Lean Elab Command

/-- Scope-only access to the original private constant; no declaration or runtime export. -/
syntax (name := openStorePrivate) "open" ppSpace "private" (ppSpace ident)+
  " from" ppSpace ident : command

@[command_elab openStorePrivate]
def elabOpenStorePrivate : CommandElab
  | `(open private $ids* from $owner:ident) => do
    let env ← getEnv
    let some moduleIndex := env.allImportedModuleNames.idxOf? owner.getId
      | throwError "unknown imported module {owner}"
    let mut declarations := []
    for id in ids do
      let candidates := env.const2ModIdx.fold (init := []) fun found name index =>
        if index == moduleIndex && privateToUserName? name == some id.getId then name :: found
        else found
      match candidates with
      | [name] => declarations := OpenDecl.explicit id.getId name :: declarations
      | [] => throwError "private declaration {id} absent from {owner}"
      | _ => throwError "private declaration {id} ambiguous in {owner}"
    modifyScope fun scope => { scope with openDecls := declarations ++ scope.openDecls }
  | _ => throwUnsupportedSyntax

end FvapiProof.Store
