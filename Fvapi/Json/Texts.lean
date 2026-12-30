import Fvapi.Json.Value

namespace Fvapi.Json

mutual
/-- Every text of a value through `f`, the names of its members too. -/
def mapTexts (f : String → String) : Value → Value
  | .null => .null
  | .bool b => .bool b
  | .int n => .int n
  | .str s => .str (f s)
  | .arr xs => .arr (mapItems f xs)
  | .obj ms => .obj (mapMembers f ms)

def mapItems (f : String → String) : List Value → List Value
  | [] => []
  | x :: xs => mapTexts f x :: mapItems f xs

def mapMembers (f : String → String) : List (String × Value) → List (String × Value)
  | [] => []
  | (name, x) :: ms => (f name, mapTexts f x) :: mapMembers f ms
end

end Fvapi.Json
