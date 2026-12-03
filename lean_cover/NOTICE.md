# lean_cover: the cover premise and the class split in Lean

- `S31Cover.lean` (ours) proves `S31Cover.strict_cover_premise`. Every closed unit square, in any orientation, that lies strictly inside (0, 6)² contains one of the 33 marks. This is the premise the box form of `tools/n31b.py` uses.
- `S31Classes.lean` (ours) proves `S31Classes.s31_eq_six_of_classes`: if `ClassFree smax e` holds for each of the 273 classes `e` of `classList`, then `IsMinimumSide 31 6`, that is, s(31) = 6. `ClassFree` is stated in plain real arithmetic, and it is what the engine certifies for each class. Everything else is proved in Lean: the scaling from side L < 6 to boxes of side > 1 in [0, 6]², the cover premise, the assignment of marks to boxes with two marks left over, the quarter-turn normalisation of frames, the mirror x ↦ 6 − x for the 255 classes listed once and for the cut half of the 18 mirror-fixed classes, and the 6 × 6 grid.
- The trusted-engine chain (ours, written from a mathematical statement of the engine's input and claims, with no code taken from Mira Cult's engine): `S31Engine.lean` (the engine's input and its claims), `S31Table.lean` and `S31Init.lean` (the table's rows and cover), `S31Tree.lean` (class trees), `S31Guard.lean` (the band guard), `S31Assembly.lean` (the replay's verdict rows, read from its part files) and `S31Replay64.lean`. Together they prove `S31Replay64.s31_eq_six_of_rows` and `s31_eq_six_of_all_rows`: s(31) = 6 from one trusted claim per verdict row of the replay, on the replay's 64-bin table. That table, `part2/initial-64`, has its cover certificate in `part2/cert-64`. The per-class data is built in `part6/` once the replay's part files exist. See `S31_LEAN_PLAN.md` §10.

## What it builds on

- **chelokot, *Square Packing Archive*** (https://github.com/chelokot/square-packing-archive, commit `e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e`, 2026-10-07; licence Apache-2.0, see `../third_party/chelokot_spa/LICENSE`).
  - The files are copied to `ported/` from `../third_party/chelokot_spa/formal`: `Geometry`, `Area`, `Unavoidable`, `BoundaryUnavoidable`, `Triangle`, `Friedman`, `FriedmanStrip`, `StaggeredLattice` and `Records/SquareNumbers` (the grid packing). All are unchanged except `Area.lean`, which carries the 5-line `ported.patch` for Mathlib v4.36.0.
  - Our instance copies the case split of their `Records/Square34.lean` with our row heights.
- **Mathlib v4.36.0** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and Lean 4.36.0. The prebuilt packages of a local Lake project (`LEAN_PKGS`, `BUILD.md`) are used read-only. Their archive pins v4.33.0; against v4.36.0 only `Area.lean` needs `ported.patch`.

## Build and check

```
zsh lean_cover/build.sh                 # compile; prints the axioms of the theorems
python3 -I lean_cover/check.py          # build, check axioms, marks, classes and the 64-bin table, write lean_cover/receipt.json
```

`check.py` accepts only the axioms `propext`, `Classical.choice` and `Quot.sound`, plus, for the two `S31Replay64` theorems, the two `native_decide` facts that check the 64-bin table. It rebuilds that table with n31b's own builder and requires the same bytes as `part2/initial-64`. It compares `markList` with `marks(SPEC)` of `tools/n31b.py`, and `classList` with `n31b.classes()` and `n31b.mirror_cut()`, translated to `markList` indices by coordinates. It records the SHA-256 of every source file, which `n31b.py` checks before it names the Lean proof in its receipt.
