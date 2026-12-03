import S31Assembly

/-!
# s(31) = 6 from the replay, on the replay's 64-bin table

This file connects the trusted-engine variant (`S31_LEAN_PLAN.md` §10, Parts 1–6) to `S31Classes.s31_eq_six_of_classes`.
Every merged class tree runs on the 64-bin table. `part2/initial-64` is that table: `check.py` rebuilds it with n31b's
own builder (`box_certified_init`, as every run does at start) and asserts that the bytes are equal. `part2/cert-64`
is its cover certificate (Part 2).

* `cover64`, `rows64`: the table passes the cover check and the row check (Part 2), by `native_decide`.
* `s31_eq_six_of_rows`: for any list of classes with their files (index, mask, root line, tree, replay part file)
  that pass `replayOK` on this table, the rows' claims (`ReplayTrueText`), together with `ClassFree` for the classes
  not in the list, give `IsMinimumSide 31 6`.
* `s31_eq_six_of_all_rows`: the same when the list covers every class of `classList`, with the rows' claims as
  the only hypothesis.

The per-class data (`part6/all.py`) waits for the replay of the merged classes. The theorems here hold for any list.
-/

namespace S31Replay64

open S31Engine S31Classes SquarePackingArchive

/-- The replay's 64-bin table, as n31b's builder writes it. -/
def t64 : String := include_str "part2/initial-64"

/-- Its cover certificate (Part 2, `part2/gen2.py`). -/
def c64 : String := include_str "part2/cert-64"

theorem cover64 : tableCoverText t64 c64 = true := by native_decide

theorem rows64 : tableRowsOK t64 = true := by native_decide

/-- **s(31) = 6 from the replay's rows** on the 64-bin table, for the classes given; the others free otherwise. -/
theorem s31_eq_six_of_rows (data : List ClassData)
    (hall : data.all (fun c => replayOK t64 c.entry c.mask c.root c.tree c.rows) = true)
    (claims : ∀ c ∈ data, ReplayTrueText t64 c.root c.rows)
    (rest : ∀ i < 273, i ∉ data.map (·.index) → ClassFree (3000 / 2989) (classList.getD i (0, 0, none))) :
    IsMinimumSide 31 6 :=
  s31_eq_six_of_replay t64 c64 data _ (by norm_num) cover64 rows64 hall claims rest

/-- **s(31) = 6 from the replay's rows** on the 64-bin table, for a list covering every class. -/
theorem s31_eq_six_of_all_rows (data : List ClassData)
    (hall : data.all (fun c => replayOK t64 c.entry c.mask c.root c.tree c.rows) = true)
    (hcover : (List.range 273).all (fun i => decide (i ∈ data.map (·.index))) = true)
    (claims : ∀ c ∈ data, ReplayTrueText t64 c.root c.rows) : IsMinimumSide 31 6 :=
  s31_eq_six_of_full_replay t64 c64 data cover64 rows64 hall hcover claims

end S31Replay64

#print axioms S31Engine.band_sound
#print axioms S31Engine.classFree_of_replayText
#print axioms S31Engine.s31_eq_six_of_full_replay
#print axioms S31Replay64.s31_eq_six_of_rows
#print axioms S31Replay64.s31_eq_six_of_all_rows
