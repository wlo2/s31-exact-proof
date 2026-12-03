import S31Guard
open S31Engine S31Classes

/-! Part 4 test on real boxes (data from `part4/real_boxes.py`).

For 100 guard leaves of each of `1fffffff6`, `1fff7dfff` and `1ffffffbe` (the first in `tree_leaves`' order that the
engine does not close), n31b's printer (`report`, the pinned engine as the replay builds it) was run from scratch on
the leaf's query on the 64-bin table, and its printed grid and rows recorded with `verify_band`'s verdict. Each leaf
appears twice: with its own axis and tiles, and with its sixth tile swapped for another owned tile.

`real_agrees`: `bandOK` gives `verify_band`'s answer on all 600 (297 accepted: 297 of the 300 leaves, none of the
swaps). The three leaves rejected here are in the two incremental classes, whose replay uses the incremental
driver's state, not this from-scratch one. -/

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

def real : List (ℕ × ℕ × List ℕ × List (ℕ × List BoxRow) × Bool) :=
  match ints (include_str "real.txt") with
  | some xs => match (Reader.rep Reader.case).run xs with
    | some (cs, []) => cs
    | _ => []
  | none => []

/-- (cases, accepted by `verify_band`, cases where `bandOK` agrees). -/
def tally : ℕ × ℕ × ℕ :=
  (real.length, (real.filter (·.2.2.2.2)).length,
   (real.filter fun (G, axis, tiles, bx, py) => bandOK 1000000 G (boxesOf bx) axis tiles == py).length)

theorem real_agrees : tally = (600, 297, 600) := by native_decide

#print axioms real_agrees
