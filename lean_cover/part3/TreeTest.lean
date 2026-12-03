import S31Tree
open S31Engine S31Classes

/-! Part 3 test: three real class trees from `runs/replay/cases.json`, exported by `part3/export.py`.
* `1fff7dfff` (class 93): mirror cut, incremental engine, 2,699 nodes;
* `1fffffff6` (class 269): no cut, incremental engine, 1,383 nodes;
* `1ffffffbe` (class 257): no cut, replayed from scratch, 2,731 nodes.
For each: the root line and tree pass `classTreeOK` on the 64-bin table, the rendering of every leaf equals n31b's
`tree_leaves` + `input_line` (the `.leaves` file), and `classFree_of_text` gives the class from its leaves. -/

def t64 : String := include_str "../part2/initial-64"
def c64 : String := include_str "../part2/cert-64"

def rootOf (r : String) : String := (r.splitOn "\n").getD 1 ""
def indexOf (r : String) : ℕ := ((r.splitOn "\n").getD 0 "").toNat!
def entryOf (r : String) : ClassEntry := classList.getD (indexOf r) (0, 0, none)

def rA : String := include_str "trees/1fff7dfff.root"
def tA : String := include_str "trees/1fff7dfff.tree"
def lA : String := include_str "trees/1fff7dfff.leaves"
def rB : String := include_str "trees/1fffffff6.root"
def tB : String := include_str "trees/1fffffff6.tree"
def lB : String := include_str "trees/1fffffff6.leaves"
def rC : String := include_str "trees/1ffffffbe.root"
def tC : String := include_str "trees/1ffffffbe.tree"
def lC : String := include_str "trees/1ffffffbe.leaves"

/-- The leaf rendering of a class's files, or `""` if a file does not parse. -/
def leavesOf (rootLine treeText : String) : String :=
  match parseTable t64, parseQuery rootLine, parseTree treeText with
  | some _, some root, some t => leavesText root t
  | _, _, _ => ""

theorem cover64 : tableCoverText t64 c64 = true := by native_decide

theorem okA : classTreeOK t64 (entryOf rA) (rootOf rA) tA = true := by native_decide
theorem okB : classTreeOK t64 (entryOf rB) (rootOf rB) tB = true := by native_decide
theorem okC : classTreeOK t64 (entryOf rC) (rootOf rC) tC = true := by native_decide

theorem linesA : leavesOf (rootOf rA) tA = lA := by native_decide
theorem linesB : leavesOf (rootOf rB) tB = lB := by native_decide
theorem linesC : leavesOf (rootOf rC) tC = lC := by native_decide

theorem freeA : FreeFromLeaves t64 (rootOf rA) tA (entryOf rA) := classFree_of_text cover64 okA
theorem freeB : FreeFromLeaves t64 (rootOf rB) tB (entryOf rB) := classFree_of_text cover64 okB
theorem freeC : FreeFromLeaves t64 (rootOf rC) tC (entryOf rC) := classFree_of_text cover64 okC

/-! Mutations of class 269's files: each must be rejected. -/

def mAxis : String := include_str "mut/axis.tree"     -- first cut's axis 4 → 5
def mBins : String := include_str "mut/bins.tree"     -- first leaf's table 64 → 32
def mTrunc : String := include_str "mut/trunc.tree"   -- last integer dropped
def mTrail : String := include_str "mut/trail.tree"   -- one integer added
def mValue : String := include_str "mut/value.tree"   -- first cut's value 4 → 5: shape fine, leaves differ

theorem mutations :
    [classTreeOK t64 (entryOf rB) (rootOf rB) mAxis,
     classTreeOK t64 (entryOf rB) (rootOf rB) mBins,
     classTreeOK t64 (entryOf rB) (rootOf rB) mTrunc,
     classTreeOK t64 (entryOf rB) (rootOf rB) mTrail,
     classTreeOK t64 (entryOf rB) (rootOf rB) mValue && leavesOf (rootOf rB) mValue == lB,
     classTreeOK t64 (classList.getD 268 (0, 0, none)) (rootOf rB) tB,
     classTreeOK t64 (entryOf rB) (rootOf rA) tB] =
    [false, false, false, false, false, false, false] := by native_decide

#check @freeA
#print axioms freeA
#print axioms freeB
#print axioms freeC
#print axioms linesA
#print axioms mutations
