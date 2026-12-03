import SquarePackingArchive.StaggeredLattice

/-!
# The strict cover premise for s(31), kernel-checked

Every closed unit square, in any orientation, that lies strictly inside `(0, 6)²` contains one of the 33
marks of `tools/cover6.py` and `tools/n31b.py`: rows `y = 7/8 + (17/20)(i - 1)`, `i = 1..6`, with
`x = 1..5` on odd rows and `x = 1/2..11/2` on even rows.

This is the premise the box form uses: each box of side `> 1` in `[0, 6]²` has a concentric closed unit
square `Q_i`, which lies strictly inside `(0, 6)²` (and inside the open box).

The proof is chelokot's staggered-lattice theorem (`third_party/chelokot_spa`, Apache-2.0), instantiated
like their `Records/Square34.lean` with our row heights:
* row gap `(17/20)² = 0.7225 ≤ 3/4` (their triangle-band lemma);
* bottom margin `7/8` and top margin `6 - 41/8 = 7/8`, both `≤ 451/500 ≤ √2 - 1/2` (their strip lemma).

`strict_cover_premise` states the result in plain real arithmetic, without the archive's definitions.
-/

namespace S31Cover

open SquarePackingArchive

/-- The 33 marks, row by row from the bottom. -/
def markList : List (ℚ × ℚ) :=
  [(1, 7/8), (2, 7/8), (3, 7/8), (4, 7/8), (5, 7/8),
   (1/2, 69/40), (3/2, 69/40), (5/2, 69/40), (7/2, 69/40), (9/2, 69/40), (11/2, 69/40),
   (1, 103/40), (2, 103/40), (3, 103/40), (4, 103/40), (5, 103/40),
   (1/2, 137/40), (3/2, 137/40), (5/2, 137/40), (7/2, 137/40), (9/2, 137/40), (11/2, 137/40),
   (1, 171/40), (2, 171/40), (3, 171/40), (4, 171/40), (5, 171/40),
   (1/2, 41/8), (3/2, 41/8), (5/2, 41/8), (7/2, 41/8), (9/2, 41/8), (11/2, 41/8)]

theorem markList_length : markList.length = 33 := rfl

/-- Our marks as chelokot's staggered lattice: 3 rows of 5 at integers, 3 rows of 6 at half-integers. -/
noncomputable def lattice : StaggeredLattice 5 3 3 where
  evenHeight row := 7 / 8 + 2 * (row : ℝ) * (17 / 20)
  oddHeight row := 7 / 8 + (2 * (row : ℝ) + 1) * (17 / 20)

/-- Same case split as `Records/Square34.lean`, with our heights 7/8, 69/40, 103/40, 137/40, 171/40, 41/8. -/
theorem strict_unavoidable (square : PlacedSquare) (strict : square.StrictFits ((5 : ℝ) + 1)) :
    lattice.HasPoint square := by
  by_cases bottom : square.center.y ≤ 7 / 8
  · apply lattice.bottom_even strict.fits (by norm_num) 0
    · norm_num [lattice]
      exact le_trans (by norm_num) rationalStripHeight_le_sqrt_two_sub_half
    · simpa [lattice] using bottom
  by_cases top : 6 - (7 / 8) ≤ square.center.y
  · apply lattice.top_odd strict.fits 2
    · norm_num [lattice]
      exact le_trans (by norm_num) rationalStripHeight_le_sqrt_two_sub_half
    · norm_num [lattice]
      linarith
  by_cases band0 : square.center.y ≤ 69 / 40
  · apply lattice.band_has_latticePoint strict 0 0 ((square.center.y - (7 / 8)) / (17 / 20))
    all_goals norm_num [lattice] <;> linarith
  by_cases band1 : square.center.y ≤ 103 / 40
  · apply lattice.band_has_latticePoint strict 1 0 (((103 / 40) - square.center.y) / (17 / 20))
    all_goals norm_num [lattice] <;> linarith
  by_cases band2 : square.center.y ≤ 137 / 40
  · apply lattice.band_has_latticePoint strict 1 1 ((square.center.y - (103 / 40)) / (17 / 20))
    all_goals norm_num [lattice] <;> linarith
  by_cases band3 : square.center.y ≤ 171 / 40
  · apply lattice.band_has_latticePoint strict 2 1 (((171 / 40) - square.center.y) / (17 / 20))
    all_goals norm_num [lattice] <;> linarith
  · apply lattice.band_has_latticePoint strict 2 2 ((square.center.y - (171 / 40)) / (17 / 20))
    all_goals norm_num [lattice] <;> linarith

/-- Every lattice point is one of the listed marks. -/
theorem point_mem : ∀ index : StaggeredLattice.Index 5 3 3, ∃ p ∈ markList,
    (p.1 : ℝ) = (lattice.point index).x ∧ (p.2 : ℝ) = (lattice.point index).y
  | .inl (row, column) => by
    refine ⟨((column : ℚ) + 1, 7 / 8 + 2 * (row : ℚ) * (17 / 20)), ?_, ?_, ?_⟩
    · fin_cases row <;> fin_cases column <;> norm_num [markList]
    · simp [lattice, StaggeredLattice.point]
    · simp [lattice, StaggeredLattice.point]
  | .inr (row, column) => by
    refine ⟨((column : ℚ) + 1 / 2, 7 / 8 + (2 * (row : ℚ) + 1) * (17 / 20)), ?_, ?_, ?_⟩
    · fin_cases row <;> fin_cases column <;> norm_num [markList]
    · simp [lattice, StaggeredLattice.point]
    · simp [lattice, StaggeredLattice.point]

/-- **The strict cover premise.** A closed unit square with centre `(cx, cy)` and frame `u = (c, s)`,
`v = (-s, c)` is the set of points `(cx, cy) + a u + b v` with `|a|, |b| ≤ 1/2`.  If all of them lie in the
open square `(0, 6)²`, one of them is a mark. -/
theorem strict_cover_premise (cx cy c s : ℝ) (unit : c ^ 2 + s ^ 2 = 1)
    (inside : ∀ a b : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 →
      0 < cx + (a * c - b * s) ∧ cx + (a * c - b * s) < 6 ∧
      0 < cy + (a * s + b * c) ∧ cy + (a * s + b * c) < 6) :
    ∃ p ∈ markList, ∃ a b : ℝ, |a| ≤ 1 / 2 ∧ |b| ≤ 1 / 2 ∧
      (p.1 : ℝ) = cx + (a * c - b * s) ∧ (p.2 : ℝ) = cy + (a * s + b * c) := by
  let square : PlacedSquare := ⟨⟨cx, cy⟩, ⟨c, s, unit⟩⟩
  have strict : square.StrictFits ((5 : ℝ) + 1) := by
    rintro point ⟨a, b, ha, hb, rfl⟩
    have h := inside a b ha hb
    norm_num [square, PlacedSquare.point, Frame.place]
    exact h
  obtain ⟨index, a, b, ha, hb, hpoint⟩ := strict_unavoidable square strict
  obtain ⟨p, mem, hx, hy⟩ := point_mem index
  refine ⟨p, mem, a, b, ha, hb, ?_, ?_⟩
  · rw [hx, hpoint]; rfl
  · rw [hy, hpoint]; rfl

end S31Cover

#print axioms S31Cover.strict_cover_premise
