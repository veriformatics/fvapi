import FvapiRef.Store.Startup
import FvapiSpec.Store.Startup

namespace StoreCurrentControls

theorem missing : Fvapi.Store.startupCurrent .missing = .error (.corrupt .current) := rfl

theorem wrongNode : Fvapi.Store.startupCurrent .wrongNode = .error (.corrupt .current) := rfl

theorem io (operation : String) (errno : Nat) (secondary : Option (String × Nat)) :
    Fvapi.Store.startupCurrent (.io operation errno secondary) =
      .error (.io operation errno secondary) := rfl

example : FvapiSpec.Store.CurrentRead .missing (.error (.corrupt .current)) := .missing
example : FvapiSpec.Store.CurrentRead .wrongNode (.error (.corrupt .current)) := .wrongNode

#print axioms missing
#print axioms wrongNode
#print axioms io

end StoreCurrentControls
