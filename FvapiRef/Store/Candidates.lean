import Fvapi.Store.Candidates

namespace Fvapi.Store

section

instance : Std.LawfulEqCmp addressCompare := by
  rw [addressCompare_lex]
  infer_instance
end

end Fvapi.Store
