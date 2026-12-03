import S31Tree
open S31Engine S31Classes
/-! Timing: one 49,507-node class (1dfffffdf). -/
def t64 : String := include_str "../part2/initial-64"
def r : String := include_str "trees/1dfffffdf.root"
def tr : String := include_str "trees/1dfffffdf.tree"
def ls : String := include_str "trees/1dfffffdf.leaves"
def rootOf (r : String) : String := (r.splitOn "\n").getD 1 ""
def entryOf (r : String) : ClassEntry := classList.getD (((r.splitOn "\n").getD 0 "").toNat!) (0, 0, none)
def leavesOf (rootLine treeText : String) : String :=
  match parseTable t64, parseQuery rootLine, parseTree treeText with
  | some _, some root, some t => leavesText root t
  | _, _, _ => ""
theorem ok : classTreeOK t64 (entryOf r) (rootOf r) tr = true := by native_decide
theorem lines : leavesOf (rootOf r) tr = ls := by native_decide
