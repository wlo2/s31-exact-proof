# The method

Written 3 December 2026. Statements about Lean name the theorem; the files are in `lean_cover/`.

## 1. From side L < 6 to boxes in [0, 6]²

If 31 unit squares with disjoint interiors fit in a square of side L < 6, they also fit in every side L' in [L, 6).
Scaling by 6/L' gives 31 closed squares of side σ = 6/L' > 1 in [0, 6]² with disjoint interiors, so 31 disjoint open
boxes of side σ (Stromquist's box form). Taking L' close to 6 makes σ as close to 1 as wanted, so any bound
σ ≤ s_max with s_max > 1 may be assumed. The runs use s_max = 3000/2989; the reduction in Lean,
`S31Classes.s31_eq_six_of_classes`, accepts any s_max > 1. No earlier lower bound on s(31) is used.

## 2. The marks and the cover premise

The 33 marks lie on six rows y = 7/8 + (17/20)(i − 1), i = 1..6: x = 1, 2, 3, 4, 5 on odd rows and x = 1/2, 3/2, …,
11/2 on even rows. This is the red set of Bentz (arXiv:1606.03746, Fig. 3), used there for s(33) = 6.

**Cover premise.** Every closed unit square, of any orientation, that lies strictly inside (0, 6)² contains a mark.
Proved in Lean (`S31Cover.strict_cover_premise`, on chelokot's library of unavoidable sets), and in exact rationals by
`tools/cover6.py` (a swept cover for angles up to 1/256 in tan(θ/2), then 26 rational strips).

So the open box of side σ > 1 around each closed unit square contains a mark in its interior, and disjoint boxes own
distinct marks. Each box owns a nearest mark in the maximum norm of its own frame; the Lean reduction makes the choice
and adds that no mark is strictly nearer to an owned box's centre than its own. With 31 boxes and 33 marks, two marks are
vacant.

## 3. Classes

The 528 pairs of vacant marks fall into 273 classes under the mirror x ↦ 6 − x, which maps the marks to themselves
(`data/recount.py`; `S31Classes.classList`). A class is written as the 33-bit mask of its owned marks. Eighteen classes
are fixed by the mirror. For them the mirror cut (j, 0, 3000000), centre x of the owned mark j on x = 3 at most 3, may be
added at the root. Seventeen trees use it. The tree of class 1ffefbfff was searched without it, so it covers the whole
class, which is the stronger statement. Lean's root check accepts both.

## 4. The table and the engine

A **table** gives, for each of B angle bins of the frame (bin k: tan(θ/2) in [k/B, (k+1)/B]) and each mark, the
integer polygon (scale D = 10⁶) of possible centres of a box that owns the mark, the facets of the nearest-mark rule, the
box's core and its axes. It is built by `n31b.py` (`box_certified_init`, with the pinned table builder). The 64-bin
table, `lean_cover/part2/initial-64` (SHA-256 `55f320de…`), is the one every verdict uses. Lean checks its cover and
its rows (`S31Replay64.cover64`, `rows64`), and `check.py` checks that the builder writes exactly those bytes.

The **engine** is the geometry kernel of Mira Cult's n = 18 proof (`Mira-Cult/math` at `78bec6aa…`,
`notes/geometry/unit-square-packing-18/replay/`). On a query (owned marks, a path of cuts) it keeps for each box and live
bin a convex integer polygon of possible centres and a sure region that the box surely covers. In rounds it removes the
centres that would make a box meet another box's sure region, adds sure points, and stops with a conflict when a polygon
empties (reason 1) or two sure regions meet (reason 2). A fine stage repeats this on 128 bins when few bins are live. The
arithmetic of the decisions is on integers. Sure points are proposed in double precision and then checked exactly.
`docs/ENGINE_SPEC.md` states every rule as mathematics with a proof of its soundness (written without code). The
verdict programs are:

| program | used for |
|---|---|
| `verify1` | closed leaves of the 4 classes replayed from scratch |
| `report` (`verify1` with de Winter's print patch: it prints the bounding boxes of the remaining centres) | guard leaves of those 4 classes |
| `inc_plain` (`report`'s kernel with an incremental driver written here, built with `-ffp-contract=off`) | every leaf of the other 269 classes |

The incremental driver computes each leaf's state from the root along its path, one cut at a time, with a fixed number
of rounds per cut. A cache keyed by the cut prefix saves time and does not change any state.

## 5. Trees and leaves

For each class the search (`n31b.py`) built a binary tree. A node cuts one box's centre coordinate (x or y at a value)
or its angle bin. A leaf is one of:

* **`end`**: the engine proves the leaf's query infeasible.
* **`guard`**: the band guard. The replay asks `report` (or `inc_plain`) for the boxes of the remaining centres and
  `verify_band` checks them. There are six boxes and an axis such that every possible centre of each box lies strictly
  within its bin's chord depth of one line. Then each box meets that line in a chord longer than σ > 1, and six disjoint
  open chords longer than 1 do not fit on a segment of length 6. If the engine closes the leaf by itself, the row is a
  closed row, which is also accepted.
* **`pigeon`**: the pigeonhole guard (`verify_pigeon`). More than 5k boxes whose possible centres each lie within chord
  depth of one of k lines; some line then meets six of them. A split form covers one box's range by pieces. Only class
  1fffffcff uses it (223 leaves).

The 273 trees have 17,959,567 nodes and 8,979,920 leaves: 1,844,037 `end`, 7,135,660 `guard`, 223 `pigeon`. The tree
of each class was the cheapest to replay among the searches that closed it (`tools/replay_merge.py`; which search is
recorded in `data/cases.json.sources.json`).

## 6. The replay

`n31b.py --cases` walks every tree, asks the programs above for every leaf, and checks:

* every `end` leaf: the verdict is closed (`C` in the first stage, `F` in the fine stage);
* every guard leaf: closed, or the printed boxes pass `verify_band` / `verify_pigeon`. Both are written apart from the
  search, in exact integers;
* the feasible control: 25 squares on a 5 × 5 grid at spacing 11/10 (a real packing) stay open for every table and
  program used, and neither guard fires on its printed boxes (best band 2 of the 6 needed).

It writes one verdict row per leaf: class, path, stage, reason, then the tile, round and bins, or for a guard row the
axis, tiles and grid. Codes: `C1`, `C2` closed in the first stage by reason 1 or 2, `F1`, `F2` in the fine stage,
`G0`, `G1` band guard on axis 0 or 1, `P0`, `P1` pigeonhole guard. The replay was resumable, by class and by blocks of
20,000 nodes, and keyed to the program's hash. It ran on 30 November, 1 December and 3 December 2026, 230.0 CPU-hours in
all, and ended `COMPLETE`.

## 7. The Lean chain

| step | theorem | file |
|---|---|---|
| cover premise | `S31Cover.strict_cover_premise` | `S31Cover.lean` |
| reduction to 273 classes | `S31Classes.s31_eq_six_of_classes` | `S31Classes.lean` |
| the engine's input and claims (`EngineClaim`, `StateClaim`) | definitions | `S31Engine.lean` |
| the table's rows and cover | `cover64`, `rows64` (`native_decide`) | `S31Table.lean`, `S31Init.lean`, `S31Replay64.lean` |
| trees: leaves cover the class | `classFree_of_tree` | `S31Tree.lean` |
| band guard | `band_sound` | `S31Guard.lean` |
| rows match leaves | `classFree_of_replayText` | `S31Assembly.lean` |
| the 272 classes | `P6.s31_eq_six_except` | `part6/all/P6Final.lean` (generated by `part6/all.py`) |
| the engine's rules | `Move.apply_sound`, `conflict_sound`, `stateClaim_of_run` | `S31Geom`, `S31Sep`, `S31Arc`, `S31Rules`, `S31Fine` (Part 8) |
| a leaf checker | `engineClaim_of_check` | `S31Check.lean`, `S31Fast.lean` (Part 9) |
| the incremental walk | `classFree_of_rangesText` | `S31Walk.lean`, `S31WalkRange.lean` (Part 10) |
| one class with no engine claim | `M3.class93_free` | `part10/m3/` |

`docs/PREMISES.md` states what each end theorem assumes.
