import S31Replay64
open S31Engine S31Classes

/-! Part 6 test: class 1fffffff6 (index 269) with the replay's own part file `runs/replay/parts/1fffffff6.json`
(692 rows: 559 guard, 129 C, 4 F; guard grids 64 and 128), and mutations of it from `part6/mutate.py`.
* `real`: the part file parses to 692 rows and passes `replayOK`, and `free` gives the class from the rows' claims;
* `mutations`: each mutated part file, another class's part file and a wrong mask are rejected;
* `closed`: a guard leaf with a closed row instead (the engine closed it itself) is still accepted. -/

def root : String := "6 1 1 0 31 1 2 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32"
def tree : String := include_str "all/1fffffff6.tree"
def rows : String := include_str "../../runs/replay/parts/1fffffff6.json"
def other : String := include_str "../../runs/replay/parts/1fff7dfff.json"
def e : ClassEntry := classList.getD 269 (0, 0, none)
def ok (mask rowsText : String) : Bool := replayOK S31Replay64.t64 e mask root tree rowsText

theorem real : (parseRows rows).map List.length = some 692 ∧ ok "1fffffff6" rows = true := by
  constructor <;> native_decide

theorem free (claims : ReplayTrueText S31Replay64.t64 root rows) (smax : ℝ) : ClassFree smax e :=
  classFree_of_replayText S31Replay64.cover64 S31Replay64.rows64 real.2 claims smax

def mDrop : String := include_str "mut/drop.json"
def mStage : String := include_str "mut/stage.json"
def mTiles : String := include_str "mut/tiles.json"
def mPath : String := include_str "mut/path.json"
def mEngine : String := include_str "mut/engine.json"
def mGrid : String := include_str "mut/grid.json"
def mDup : String := include_str "mut/dup.json"
def mTrail : String := include_str "mut/trail.json"
def mClosed : String := include_str "mut/closed.json"

theorem mutations :
    [ok "1fffffff6" mDrop, ok "1fffffff6" mStage, ok "1fffffff6" mTiles, ok "1fffffff6" mPath,
     ok "1fffffff6" mEngine, ok "1fffffff6" mGrid, ok "1fffffff6" mDup, ok "1fffffff6" mTrail,
     ok "1fff7dfff" other, ok "1fffffff6" other, ok "1fffffff7" rows,
     replayOK S31Replay64.t64 (classList.getD 268 (0, 0, none)) "1fffffff6" root tree rows] =
    [false, false, false, false, false, false, false, false, false, false, false, false] := by native_decide

theorem closed : ok "1fffffff6" mClosed = true := by native_decide

#print axioms real
#print axioms free
#print axioms mutations
