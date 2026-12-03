# What the Lean theorems assume

Written 3 December 2026. Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, chelokot's Square Packing
Archive at `e1e9ef5de4cf419f62cd7971f7a8faaffaa7771e`.

## The statement

`IsMinimumSide 31 6` (chelokot, `lean_cover/ported/SquarePackingArchive/Geometry.lean`) is `HasPacking 31 6 ∧
IsLowerBound 31 6`: 31 unit squares with disjoint interiors and arbitrary rotations fit in a square of side 6, and in no
square of smaller side. The grid gives the first half (`Records/SquareNumbers.lean`). Everything below is about the
second.

## 1. `S31Classes.s31_eq_six_of_classes`

    theorem s31_eq_six_of_classes (smax : ℝ) (h1 : 1 < smax)
        (h : ∀ e ∈ classList, ClassFree smax e) : IsMinimumSide 31 6

Axioms: `propext`, `Classical.choice`, `Quot.sound`. `ClassFree smax e` (`S31Classes.lean`) is stated in real
arithmetic: for every σ in (1, smax], there are no centres and unit frames of the boxes owning the marks of class `e`
that put each box in [0, 6]², make the boxes pairwise disjoint, put each owned mark in its box's closed unit square,
leave no mark strictly nearer to an owned box's centre than its own, and, if the class has a mirror cut on mark j,
put box j's centre at x ≤ 3. The 273 entries of `classList` and the 33 marks are checked against `n31b.py` by
`lean_cover/check.py`.

## 2. `P6.s31_eq_six_except` (the assembly)

    theorem s31_eq_six_except
        (claims : ∀ c ∈ data, ReplayTrueText S31Replay64.t64 c.root c.rows)
        (rest : ∀ i ∈ skipped, ClassFree (3000 / 2989) (classList.getD i (0, 0, none))) :
        IsMinimumSide 31 6

`data` lists 272 classes, each with its index in `classList`, its mask, root query, tree (`*.tree`, written by
`part6/all.py` from `data/cases.json.xz`) and part file of verdict rows (`data/parts.tar.xz`, read unchanged with
`include_str`). `skipped = [228]`, class 1fffffcff.

**Checked by Lean** (`P6ChunkK.ok`, one `native_decide` fact per batch of about 200,000 nodes, and `P6.missing`): the
table parses and is the one whose cover and rows `cover64` and `rows64` check; each root query owns only marks of the
class and has no cut but the class's mirror cut; each tree is well formed for the table (a cut's two children cover
its parent, which Lean proves once); every guard leaf's tiles are owned; the rows, sorted by path, are in one-to-one
correspondence with the tree's leaves, path for path; a closed row may stand at any leaf, a guard row only at a guard
leaf with the same axis and tiles; every index of `classList` is in `data` or in `skipped`.

**Assumed (`claims`)**, for each row r of each of the 272 part files, with q the root's owners and r's path
(`S31Assembly.RowClaim`):

* a closed row (`C1`, `C2`, `F1`, `F2`): `EngineClaim T q`, that is, if the table's rows are valid then no placement of
  the boxes fits q (`S31Engine.lean`);
* a guard row (axis a, tiles ts, grid G): there are boxes such that `StateClaim T q G boxes` (every placement that
  fits q has each owned box's centre in one of its printed boxes, in a bin of that box's angle) and `bandOK` holds for
  them with axis a and tiles ts.

The replay established these by running the engine: the closed verdicts are the engine's, the boxes are those it
printed, and `verify_band` in `n31b.py` accepted them. `bandOK` is the Lean version of `verify_band`. The two agreed on
400 generated and 600 real box sets (`lean_cover/part4/`), but their equality is not proved, and the replay ran the Python
version. 8,975,239 rows are assumed: 2,298,430 closed rows and 6,676,809 guard rows.

**Assumed (`rest`)**: `ClassFree` for class 1fffffcff. Its 4,681 rows were checked by the replay. 223 of its leaves are
pigeonhole guard leaves, which `part3/export.py` cannot write and for which Lean has no lemma (`docs/OPEN_WORK.md`, item 1).

**Axioms**: `propext`, `Classical.choice`, `Quot.sound`, and 81 `native_decide` facts: `P6Chunk0.ok` … `P6Chunk77.ok`,
`P6.missing`, `S31Replay64.cover64` and `S31Replay64.rows64`. A `native_decide` fact is evaluated by compiled code,
so it trusts the Lean compiler as well as the kernel. Build log: `lean_cover/part6/all/run_par.log`, `P6Final.log`.

## 3. What the engine's claims rest on

* **Mathematics.** `docs/ENGINE_SPEC.md` states every rule a verdict uses (cuts, bans from a sure region and a core,
  sure points, the arc-pair rule, the two conflicts, the fine stage, the incremental driver) and proves each sound for
  the model of `S31Engine.lean`. One step is argued, not checked exactly: that the fine stage's own 128 rows are valid
  (`ENGINE_SPEC.md` §5.6). It is a premise of `closes_of_fine` in Lean (`docs/OPEN_WORK.md`, item 2).
* **Lean.** Part 8 proves the rules sound (`Move.apply_sound`, `conflict_sound`, `closes_of_run`, `stateClaim_of_run`;
  standard axioms). Part 9 proves a leaf checker sound:

      theorem engineClaim_of_check (hL : lamCheck T.D T.B (lamArc T.D T.B) = true)
          (h : checkLeaf T q R = true) : EngineClaim T q

  On a sample of 146 closed leaves (one from each of 135 classes of the trees merged on 29 November, and the 11
  fine-stage leaves of the sample) it closed 131 of 131 `C1` and 4 of 4 `C2` leaves, and none of the 11 `F` leaves,
  since it has no fine stage yet.
* **One whole class.** `M3.class93_free (smax) : ClassFree smax (classList.getD 93 (0, 0, none))`: class 1fff7dfff,
  1,350 leaves, proved by the Lean walk of Part 10 with no engine claim and no replay row. Axioms: the standard three
  and 21 `native_decide` facts. It was built on 1 December 2026 (5 h 9 min on 4 processes). The compiled library it
  loads was deleted afterwards for disk space, so a rebuild starts with `part10/native/` (`docs/REPLAY.md`).
* **Running code.** The engine's C++ is floating point only where it proposes sure points. Each proposal is checked
  in integers before use (`ENGINE_SPEC.md` §5.4). A build with fused multiply-adds, one without them and an x86-64 build
  gave identical verdicts on the four from-scratch classes (8,459 leaves) and two incremental classes
  (`docs/RECORD.md`, 3 December).

## 4. What a reader has to read

The theorem's statement: `IsMinimumSide` (chelokot's `Geometry.lean`), and the hypotheses `ReplayTrueText`,
`RowClaim`, `EngineClaim`, `StateClaim`, `Placement.Fits`, `RowsValid` and `bandOK` (`S31Engine.lean`,
`S31Assembly.lean`, `S31Guard.lean`), and `ClassFree` (`S31Classes.lean`). Intermediate notions need no reading: a wrong
one makes a proof fail, it cannot make the theorem false. The data that `include_str` reads are the published bytes:
`data/classes.csv` gives each part file's SHA-256, and `part6/all/index.json` gives them with each tree's SHA-256.
