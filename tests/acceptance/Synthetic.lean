import Std

namespace Synthetic

theorem wanted : (2 : Nat) + 2 = 4 := rfl

theorem decoy : True := by trivial

def allA (input : ByteArray) : Bool := input.data.all (· == 65)

end Synthetic
