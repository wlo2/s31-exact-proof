import GuardData
open S31Engine S31Classes

/-! Part 4 test (data from `part4/gen_test.py`, from n31b itself).
* `floors`: `chordFloor` equals n31b's `chord_floor` on every bin of seven grids (the replay prints 64 and 128).
* `band_agrees`: `bandOK` gives `verify_band`'s answer on 400 generated box sets (111 accepted, margins of −2 to 3
  grid units on the strict test, and structural mutations).
* `freeA`–`freeC`: Parts 2–4 for three real classes, from their files.
* `vacant`: a guard leaf naming a vacant tile is rejected. -/

theorem floors : [32, 48, 64, 96, 128, 192, 256].map (fun G => (List.range G).map (chordFloor 1000000 G)) =
    [pyFloor32, pyFloor48, pyFloor64, pyFloor96, pyFloor128, pyFloor192, pyFloor256] := by native_decide

def boxesOf (l : List (ℕ × List BoxRow)) (t : ℕ) : List BoxRow := ((l.find? (·.1 == t)).map (·.2)).getD []

def Reader.rep {α : Type} (r : Reader α) : Reader (List α) := do
  let n ← Reader.nat
  (List.range n).mapM fun _ => r

def Reader.row : Reader BoxRow := do pure ⟨← Reader.nat, ← Reader.int, ← Reader.int, ← Reader.int, ← Reader.int⟩

def Reader.case : Reader (ℕ × ℕ × List ℕ × List (ℕ × List BoxRow) × Bool) := do
  let G ← Reader.nat
  let axis ← Reader.nat
  let tiles ← Reader.rep Reader.nat
  let bx ← Reader.rep (do pure (← Reader.nat, ← Reader.rep Reader.row))
  let py ← Reader.nat
  pure (G, axis, tiles, bx, py == 1)

def cases : List (ℕ × ℕ × List ℕ × List (ℕ × List BoxRow) × Bool) :=
  match ints (include_str "cases.txt") with
  | some xs => match (Reader.rep Reader.case).run xs with
    | some (cs, []) => cs
    | _ => []
  | none => []

theorem band_agrees : cases.length = 400 ∧ cases.all (fun (G, axis, tiles, bx, py) => bandOK 1000000 G (boxesOf bx) axis tiles == py) =
    true := by constructor <;> native_decide

def t64 : String := include_str "../part2/initial-64"
def c64 : String := include_str "../part2/cert-64"
def rootOf (r : String) : String := (r.splitOn "\n").getD 1 ""
def entryOf (r : String) : ClassEntry := classList.getD (((r.splitOn "\n").getD 0 "").toNat!) (0, 0, none)
def rA : String := include_str "../part3/trees/1fff7dfff.root"
def tA : String := include_str "../part3/trees/1fff7dfff.tree"
def rB : String := include_str "../part3/trees/1fffffff6.root"
def tB : String := include_str "../part3/trees/1fffffff6.tree"
def rC : String := include_str "../part3/trees/1ffffffbe.root"
def tC : String := include_str "../part3/trees/1ffffffbe.tree"
def tV : String := include_str "vacant.tree"

theorem cover64 : tableCoverText t64 c64 = true := by native_decide
theorem rows64 : tableRowsOK t64 = true := by native_decide
theorem okA : classOK t64 (entryOf rA) (rootOf rA) tA = true := by native_decide
theorem okB : classOK t64 (entryOf rB) (rootOf rB) tB = true := by native_decide
theorem okC : classOK t64 (entryOf rC) (rootOf rC) tC = true := by native_decide
theorem vacant : [classTreeOK t64 (entryOf rB) (rootOf rB) tV, classOK t64 (entryOf rB) (rootOf rB) tV] =
    [true, false] := by native_decide

theorem freeA : FreeFromClaims t64 (rootOf rA) tA (entryOf rA) := freeFromClaims_of_text cover64 rows64 okA
theorem freeB : FreeFromClaims t64 (rootOf rB) tB (entryOf rB) := freeFromClaims_of_text cover64 rows64 okB
theorem freeC : FreeFromClaims t64 (rootOf rC) tC (entryOf rC) := freeFromClaims_of_text cover64 rows64 okC

#print axioms S31Engine.band_sound
#print axioms S31Engine.classFree_of_leafClaims
#print axioms floors
#print axioms band_agrees
#print axioms freeA
