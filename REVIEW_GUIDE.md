# Guide for an independent review of the result on 31 unit squares

Written on 3 December 2026. Status lines carry their date.

## Purpose

This guide is for a reviewer who did not take part in the project and should assume that any part of it may be wrong.
It states what is claimed, what each claim rests on, where to attack first, and what each check costs. Every program
and proof here that is not upstream was written by Claude models working as agents. No human and no outside party has
reviewed any of it, so a review by a human, or by a model of another family, would add information that nothing in this
repository can supply.

## What is claimed

Let s(31) be the smallest side of a square that contains 31 unit squares with pairwise disjoint interiors.

| claim | status |
|---|---|
| s(31) ≥ 6 (no packing of 31 unit squares has side below 6) | the replay closed all 273 classes (`data/n31_receipt.json`); the Lean theorem `P6.s31_eq_six_except` is conditional on the engine's claims for 8,975,239 verdict rows of 272 classes and on `ClassFree` for one class, which the replay closed |
| s(31) = 6 | the above, with the 6 × 6 grid (in Lean, chelokot's `Records/SquareNumbers.lean`) |

The record before this work: verified lower bound 2391/400 = 5.9775 (T-232, Hosono), upper bound 6.

## The argument in seven steps

`docs/METHOD.md` gives each step in full, and `docs/PREMISES.md` gives the exact hypotheses.

1. **The problem.** `IsMinimumSide 31 6` (chelokot's library): 31 unit squares with disjoint interiors and any
   rotations fit in side 6 and in no smaller side.
2. **Box form.** A packing at side L < 6 becomes 31 disjoint open boxes of side σ in (1, 3000/2989] in [0, 6]²
   (`S31Classes.lean`; any bound s_max > 1 works).
3. **Marks.** Every closed unit square strictly inside (0, 6)² contains one of Bentz's 33 marks
   (`S31Cover.strict_cover_premise`; `tools/cover6.py` in exact rationals). So each box owns a mark, and two are vacant.
4. **Classes.** 528 vacant pairs, 273 classes under the mirror x ↦ 6 − x; for 18 classes fixed by the mirror, one box
   may be put at x ≤ 3 (`S31Classes.s31_eq_six_of_classes`, standard axioms: s(31) = 6 if every class is free).
5. **Trees.** For each class, a tree of cuts on the boxes' centres and angle bins. Its leaves cover the class
   (`S31Tree.lean`).
6. **Leaves.** At each leaf, the engine proves the query infeasible, or prints boxes of the remaining centres on which
   the band guard (six boxes on one line, six chords longer than 1 in a segment of length 6; `band_sound`) or the
   pigeonhole guard applies. The replay ran all 8,979,920 leaves (`tools/n31b.py`).
7. **Assembly.** Lean checks that the 272 classes' rows match their trees' leaves and that every guard row names a
   guard leaf with the same axis and tiles (`S31Assembly.lean`, `part6/`), and concludes `IsMinimumSide 31 6` from the rows'
   claims and `ClassFree` for class 1fffffcff.

## Two lines of support

The first is the replay: the engine (Mira Cult's kernel, integer polygons with exactly checked sure points) and the
guard checkers `verify_band` and `verify_pigeon` (exact integers, written apart from the search) closed every leaf.
`data/recount.py` recomputes the verdict hash from the shipped rows. The feasible control shows that the programs do not
refute a real packing of 25 boxes.

The second is Lean: everything around the engine is proved, and the engine's verdicts enter as one claim per row. The
engine's rules are proved sound in Lean (Part 8). A Lean leaf checker with its soundness proved closed every first-stage
leaf of a sample (Part 9), and the Lean walk proved one class with no engine claim (`M3.class93_free`). Those runs are
evidence that the claims can be removed. They do not remove them for the other classes.

The two lines share the trees, the table and the engine's verdicts. Lean re-checks the table and the trees, but not the
verdicts.

## Where I would attack first

Ordered by how much damage an error would do relative to how little the point has been examined.

1. **The statement and the hypotheses.** Read `ClassFree` (`S31Classes.lean`), `EngineClaim`, `StateClaim`,
   `Placement.Fits`, `RowsValid` (`S31Engine.lean`), `RowClaim` and `ReplayTrueText` (`S31Assembly.lean`), and `bandOK`
   (`S31Guard.lean`). A wrong definition there could make the hypothesis easy to satisfy. In particular: does
   `Placement.Fits` say what a packing of the class gives, angle bins and arena included, and is `RowsValid` true of the
   table?
2. **The engine's soundness.** `docs/ENGINE_SPEC.md` proves each rule. The rules are also proved in Lean (Part 8) for
   the model, but the C++ that produced the verdicts is trusted. The weakest point named there is the fine stage's own
   128 rows (§5.6), argued with margins and not checked exactly.
3. **The incremental driver.** 269 classes' verdicts come from `inc_plain`, which keeps states between queries.
   `ENGINE_SPEC.md` §6 argues that a cached state equals the recomputed one. Read `INC_MAIN` in `tools/n31b.py`.
4. **The guards.** `verify_band` and `verify_pigeon` in `tools/n31b.py`; `band_sound` in Lean. The pigeonhole guard
   (223 leaves of one class) has no Lean counterpart.
5. **The class split.** The mirror reduction (18 classes, `mirror_cut`), and the nearest-mark ownership that the table
   assumes (`docs/METHOD.md` §2). Both are proved in Lean (`S31Classes.lean`).
6. **The data.** `data/recount.py` recomputes classes, tree sizes, verdict counts and the verdict hash from the shipped
   files. Lean reads the part files byte for byte.
7. **Everything is written by one model family.** A shared misreading of the problem is possible.

## What each check costs

| check | cost |
|---|---|
| `python3 -B data/recount.py` | 3 min (`--quick`: 20 s) |
| `python3 -B tools/cover6.py`; `tools/test_cover6.py` | 1 s; 30 s |
| Lean main build and `check.py` | about 1 min; 70 s |
| Lean assembly of 272 classes (`part6/all.py`, `run_par.sh 4`) | 2 min + 8 min on 4 processes |
| full replay (`tools/n31b.py --cases`) | 230 CPU-hours, about 23 h on 10 workers |
| Lean walk of class 1fff7dfff (M3) | 5 h 9 min on 4 processes |

`docs/REPLAY.md` has one command for each of them.

## Not done

* No human and no outside review.
* The engine's claims are hypotheses of the Lean theorem, established by running compiled C++ once, on one machine.
* The pigeonhole guard and the fine stage's rows are not in Lean. The Lean walk ran on one class of 273
  (`docs/OPEN_WORK.md`).
* A replay on another machine, operating system or compiler.
* `docs/ENGINE_SPEC.md` and the Lean proofs have not been read by a human.
