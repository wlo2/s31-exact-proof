import S31WalkRange
open S31Engine
def t64 : String := include_str "../../part2/initial-64"
theorem lam64 : tableLamOK t64 = true := by native_decide
#print axioms lam64
