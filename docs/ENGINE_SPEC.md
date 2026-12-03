# s(31) = 6: the engine's rules as mathematics (Part 7)

Written 29 November 2026 as Part 7 of the Lean plan (the plan is not published; its Parts are named in
`docs/OPEN_WORK.md`). This file states what the pinned engine computes and why each step is valid for Part 1's model,
the closed-square model of `lean_cover/S31Engine.lean`. It is mathematics only: it contains no code and does not
follow the code's structure. The engine is Mira Cult's (commit `78bec6aa…`, no licence, jlevy/squares#1050). It was
read in the copy whose blob hashes `tools/n31b.py` checks, and in the programs a saved run assembled from it.

*Note of 3 December 2026.* The counts in §1 are those of the 137 classes whose trees were merged on 29 November, not
of the final 273 trees (`data/classes.csv`). The final replay uses the same programs and rules; the sample of §1.1 is
`lean_cover/part9/sample8_seed11.tsv`. Paths are relative to the repository's root.

## 0. In short

- **Every rule that a verdict of the merged trees depends on is sound for Part 1's model.** §§4–7 give the proofs.
  They rest on ten facts about integer polygons and squares (§3) and on the rows being valid (`RowsValid`).
- **Part 1's open point is closed, with one item left.** Part 1 trusted the variant generators without reading them
  rule by rule. They are read now:
  - the arc-pair rule (`arc_pair_variant.py`) is sound, and its proof is new (§5.4);
  - the pair rule (`pair_variant.py`) is used by no verdict (§1, Appendix A);
  - the fine stage (`adaptive_angles.py`, `ragged_half_angles.inc`) is sound if its own rows are valid. §5.6 argues
    that they are, with margins, but it is not an exact check. That check is Part 11: 128 rows, once.
- **Measured (§1).**
  - Every one of the 990,530 leaves uses the same settings, `24 2 64 8`, and the 64-bin table. Every closed leaf uses
    program mode 1 (`verify1` rules). 85% of the leaves are guard leaves.
  - On a sample of 1,096 closed leaves, weighted by class: 96.4% close in the first stage with no possible centre
    left (reason 1), 2.8% close when two sure regions meet (reason 2), and 0.8% close in the fine stage. Reason 2
    occurs in 18 of the 137 classes and the fine stage in 10. So all the rules are needed, the fine stage included.
- **Two corrections to Part 1's prose** (`S31Engine.lean`'s module comment; the definitions are right):
  - the engine does use the arena: the fine stage clips centres to the walls (§5.6). `Fits` has the arena conjunct,
    so the claims are unaffected;
  - the reason-2 conflict is the only rule that needs the closed model, because it counts touching sure regions as a
    conflict. Every other rule is also valid for squares with disjoint interiors.
- **For Part 9.** The engine finds sure points in floating point and then checks each one exactly. Soundness needs
  only the exact check. Closing the same leaves as the engine may need the same points; §8 lists the options.

## 1. Which programs give the verdicts

The replay (`n31b.py`, `replay` and `inc_replay_class`) asks three programs for verdicts. All three are built from the
pinned sources (Appendix B):

| Program | Rules | Used for |
|---|---|---|
| `verify1` | the kernel, path cuts, edge clipping, the arc-pair rule, the fine stage | closed leaves of plain classes (from scratch) |
| `report` | `verify1`'s, plus de Winter's print patch | guard leaves of plain classes |
| `inc_plain` | `report`'s, run by n31b's incremental driver | every leaf of an incremental class |

`verify0` (the pair rule instead of the arc-pair rule) is used by no leaf. Every closed leaf of the merged trees has
mode 1. The feasible control asks `verify{mode}` only for the modes the leaves use, plus `(64, 1)`. So `verify0` is
outside the proof. The search-only builds (`fast_report`, `inc_report`) never give a verdict that the replay keeps.

**The merged trees** (29 November, 137 classes, 990,530 leaves):

| | Closed leaves (`end`) | Guard leaves |
|---|---|---|
| 133 incremental classes (child rounds 4 for 131, 8 for one, 24 for one) | 145,995 | 836,076 |
| 4 plain classes | 1,554 | 6,905 |

All leaves use settings `24 2 64 8` and the 64-bin table. Closed leaves are at most 49 cuts deep, most of them at
10–29 cuts.

**The verdicts.**
- *The three replay parts on disk* (classes `1fff7dfff`, `1ffffdfbf`, `1fffffff6`; 3,437 rows): 2,818 guard rows,
  615 `C1`, 4 `F1`. Of the guard rows, 2,812 were printed on grid 64 and 6 on grid 128, so the fine stage rarely
  runs at a guard leaf. It runs only when at most 32 of the 64 bins are still live (§7).
- *A first sample of closed leaves* (2 per class, 274 leaves, seed 7): `C1` 266, `C2` 7, `F1` 1. Each leaf was run
  through its class's own program on `lean_cover/part2/initial-64` (with a sampling script not shipped here). It
  took 3.5 minutes on two cores, about 1.3 CPU-seconds per leaf, because each leaf is recomputed from the root along
  its path. Weighted by class it gave `C2` 9.5%, but one heavy class carried most of that weight; §1.1 replaces it.

### 1.1 The larger sample

8 closed leaves per class (fewer where a class has fewer), 1,096 leaves, seed 11, 19 minutes on two cores (about
1 CPU-second per leaf). The leaves are `lean_cover/part9/sample8_seed11.tsv`.

| Verdict | Leaves | Weighted by class | Classes where it occurs |
|---|---|---|---|
| `C1` (first stage, no possible centre) | 1,067 | 142,296 (96.4%) | 137 of 137 |
| `C2` (first stage, sure regions meet) | 18 | 4,094 (2.8%) | 18 |
| `F1` (fine stage, no possible centre) | 11 | 1,158 (0.8%) | 10 |
| `F2` | 0 | | |

- *Rounds.* Of the `C1` verdicts, 1,023 come in rounds 0–3 of a child's run (child rounds 4). The rest come from the
  classes with 8 or 24 child rounds, or from the plain classes.
- *Fine stage.* The `F1` verdicts had 40–64 fine rows, so 20–32 of the 64 bins were live.
- *Plain classes* (`verify1`): 30 `C1`, 1 `C2`, 1 `F1`.

So every rule below matters. Reason 1 closes almost every leaf, but in 28 of the 137 classes (a fifth) the engine
closed a sampled leaf by reason 2 or in the fine stage. Part 9's checker needs all of them.

## 2. The model

This is Part 1's (`S31Engine.lean`), restated.

- **Units.** `D = 10⁶` grid units per unit length, `U = 6D`. The arena is `[0, U]²`.
- **Frames.** A frame is `θ ∈ [0, π/2]`, written `u(θ) = (cos θ, sin θ)`, with `t = tan(θ/2) = s/(1 + c)`. Bin `k` of
  grid `g` is `t ∈ [k/g, (k+1)/g]`, written `θ ∈ bin(g, k)`. The bins of one grid cover `[0, π/2]` and overlap only at
  their ends. Part 1's `InBin g k c s` says exactly this.
- **Squares.** `Q(p, θ)` is the closed square of side `D`, centre `p` and frame `θ`. Its outward side normals are
  `ρ^r u(θ)`, `r = 0, 1, 2, 3`, where `ρ` is the quarter turn `(x, y) ↦ (−y, x)`.
- **A placement fits** a table `T` and a query `q` (Part 1's `Placement.Fits`) when, for its owned tiles:
  - each tile `i` has a base bin `β_i < B`, a frame `θ_i ∈ bin(B, β_i)`, a centre `p_i` in the region of the table's
    initial polygon for `(β_i, i)`, and its seed region inside `Q_i = Q(p_i, θ_i)`;
  - the closed squares `Q_i` of distinct owned tiles are disjoint;
  - every cut of the path holds;
  - every `Q_i` lies in the arena.
- **Valid rows** (`RowsValid`): for every frame in bin `k`, row `k`'s core lies in `Q(0, θ)` (V1) and each of its four
  axis half-planes holds on `Q(0, θ)` (V2). Part 2 proved this for the 64-bin table.
- **The claims.** `EngineClaim`: valid rows imply that no placement fits. `StateClaim`: valid rows imply that every
  fitting placement has each tile's frame in a printed bin and its centre in that bin's printed box.

In the box form of the problem, each closed unit square lies inside its open box of side `σ > 1`. So disjoint boxes
give disjoint closed squares (Part 1).

## 3. Integer geometry: notation and the facts used

### 3.1 Notation

- **Half-planes.** A half-plane is an integer triple `η = (a, b, κ)`, with `η(x) = a x₁ + b x₂ − κ`. It *holds* at `x`
  when `η(x) ≤ 0`. For a finite family `F`, `Closed(F)` is the set where every `η ∈ F` holds, and `Open(F)` is the set
  where every `η(x) < 0`.
- **Polygons.** A polygon is a list of integer points in *hull normal form*: strictly convex, counter-clockwise,
  starting at the lexicographically least point. It may have 0, 1 or 2 points. The engine checks this form for every
  polygon it reads and produces it for every polygon it makes. The region `|P|` is the convex hull of the points.
- **Supports.** `h_P(n) = max n·v` and `m_P(n) = min n·v` over the vertices `v`. These are the support of `|P|` and
  its minimum in direction `n`.
- **Facets.** For a polygon with at least 3 vertices, each edge from `v` to the next vertex `w` gives the outward
  normal `ν = (w₂ − v₂, v₁ − w₁)` with offset `ν·v = h_P(ν)`. The family of these is `F(P)`.
- **End and mid frames.** For a grid `g`, `e(k, g) = (g² − k², 2gk)` is the frame with `t = k/g`, scaled by
  `g² + k²`. Bin `k` has end frames `e(k, g)` and `e(k+1, g)`, and mid frame `e(2k+1, 2g)`, the frame at the
  bin's middle in `t`. `prim(v)` is the primitive integer vector in the direction of `v`.
- **Grid directions.** `Dir(g)` is the set of all `ρ^r prim(e(k, g))`. Each grid direction's angle is, modulo `π/2`,
  the angle of an end frame of the grid.

### 3.2 Facts

Each fact is a lemma for Part 8.

- **G1 (hull).** The hull of a finite set of integer points, in normal form, has as its region the convex hull of the
  set.
- **G2 (cut, rounded outward).** To cut `P` by `η`, the engine takes the hull of these points:
  - the vertices where `η` holds;
  - for each edge whose ends are strictly on opposite sides, the four integer points `(⌊x⌋ or ⌈x⌉, ⌊y⌋ or ⌈y⌉)`
    around the exact crossing point `(x, y)`.

  *Fact:* `|P| ∩ Closed(η)` lies in the region of the result. The set `|P| ∩ Closed(η)` is the hull of the kept
  vertices and the exact crossing points, and each crossing point lies in the hull of its four corners.
- **G3 (removing an open convex set, "edge clipping").** To remove `Open(F)` from `P`, the engine does one of three
  things:
  - if no vertex lies in `Open(F)`, it keeps `P`;
  - if every vertex lies in `Open(F)`, it returns the empty polygon;
  - otherwise, it takes the hull of the vertices outside `Open(F)`, and of the four integer corners of each exit
    point. An exit point is on an edge `[a, b]` with `a ∈ Open(F)` and `b ∉ Open(F)`: it is `a + s*(b − a)`, where
    `s*` is the least of `−η(a)/(η(b) − η(a))` over the `η ∈ F` with `η(b) ≥ 0`. That is where the segment leaves
    `Open(F)`.

  *Fact:* `|P| \ Open(F)` lies in the result's region. Proof:
  1. A point `x ∈ |P| \ Open(F)` lies on a line that misses the open convex set `Open(F)`: a supporting line through
     `x`. That line meets the boundary of `|P|` on both sides of `x`, at points outside `Open(F)`. So `x` is a
     convex combination of boundary points outside `Open(F)`.
  2. On one edge, `Open(F)` takes out a relatively open interval. So the part of the edge outside `Open(F)` is the
     hull of the edge's ends outside `Open(F)` and the exit points.
  3. From an end inside `Open(F)`, the segment leaves `Open(F)` at the first `η` that reaches 0. That is `s*`.

  Before clipping a ban, the engine compares bounding boxes. If `|P|`'s box and the ban's box share no interior point,
  it keeps `P`. This is valid because the ban's `Open(F)` lies in the open box (G5b: it lies in a Minkowski sum, whose
  box is the sum of the two boxes).
- **G3′ (pruning).** The arc-pair rule drops a half-plane `η_b` that lies between two others in angle when
  `ν_b = λν_a + μν_c` with `λ, μ > 0` and `κ_b ≥ λκ_a + μκ_c`. The test uses cross products for `λ` and `μ`. Then
  `η_a < 0` and `η_c < 0` imply `η_b < 0`. Dropped half-planes are implied by ones that stay, by induction in reverse
  order of removal. So `Open(F)` is unchanged, `s*` is unchanged, and G3's result is the same polygon. Lean's checker
  may skip the pruning.
- **G4 (a polygon is the intersection of its facets).** For a polygon with at least 3 vertices,
  `|P| = Closed(F(P))`.
- **G5 (separating axis).** If two convex polygons in the plane, with at least 3 vertices each and real vertices
  allowed, are disjoint, then they are strictly separated along the outward normal of an edge of one of them. Two
  consequences:
  - **G5a (meeting).** For integer polygons `A` and `B` with at least 3 vertices each: if no `ν ∈ F(A)` has
    `m_B(ν) > h_A(ν)`, and no `ν ∈ F(B)` has `m_A(ν) > h_B(ν)`, then `|A| ∩ |B| ≠ ∅`.
  - **G5b (Minkowski sum).** For polygons `A` and `B`, every `x` with `ν·x ≤ h_A(ν) + h_B(ν)` for all
    `ν ∈ F(A) ∪ F(B)` lies in `|A| ⊕ |B|`. Proof: if `x ∉ |A| ⊕ |B|`, then `|A|` and `x − |B|` are disjoint. Their
    separating normal is either a facet normal of `A` or the negative of one of `B`. In either case `x` violates the
    corresponding half-plane strictly. No symmetry of `B` is needed.
- **G6 (exact acceptance).** The engine proposes candidate points in floating point. It keeps a candidate only when an
  exact integer check passes. Soundness depends on the check alone.
- **G7 (supports on a grid bin).** Let `n ∈ Dir(g)` and let `k` be a bin of `g`. The support
  `θ ↦ h_{Q(0,θ)}(n) = (D/2)(|n·u(θ)| + |n·ρu(θ)|)` has its minimum over the bin at one of the bin's two ends. Proof:
  - the signs of `n·u(θ)` and `n·ρu(θ)` change only where `u(θ)` is parallel or perpendicular to `n`, that is at end
    angles of the grid, never strictly inside a bin;
  - with the signs fixed, the support is `A cos(θ − θ₀)` with `A > 0`. It is positive (at least `(D/2)|n|`), so it is
    concave there, and its minimum is at an end.
- **G8 (cones).** Let `n₁` and `n₂` be the unit vectors of a bin's two end frames, both turned by the same `ρ^r`, and
  let `u` be a unit vector between them. Then:
  - `u = αn₁ + βn₂` with `α, β ≥ 0` and `α + β > 0`;
  - for every unit vector `μ`, `α(n₁·μ) + β(n₂·μ) = u·μ ≤ 1`;
  - if `X` is a convex polygon none of whose outward normals lies strictly between `n₁` and `n₂`, then
    `h_X(u) = αh_X(n₁) + βh_X(n₂)`, because one vertex of `X` attains the maximum on the whole cone.
- **G9 (a square's support).** For a unit vector `u`, `h_{Q(0,θ)}(u) ≥ D/2`, with equality when `u` is a side normal.
  The extent of `Q(p, θ)` along `x` is `p₁ ± (D/2)(cos θ + sin θ)`, and the same holds along `y`.
- **G10 (concave on a bin).** `cos θ + sin θ` is concave on `[0, π/2]`, so its minimum over a bin is at an end.

## 4. The state and the invariant

**A state.** A state is for the owned tiles `O` and for rows that all lie on one grid `g`, each row being bin `k` of
`g`, with the bin indices strictly increasing. (The engine checks this before the arc-pair rule runs, §5.4.) A state
gives:
- for each owned tile `i`, a *sure region* `H_i`, a polygon;
- for each row `k` and tile `i`, a *possible-centre polygon* `C_{k,i}`, possibly empty.

Row `k` is *live* for tile `i` when `C_{k,i}` is not empty.

**Soundness.** Fix a placement `P` that fits `(T, q)`. Assign to each owned tile `i` a row `r_i` with
`θ_i ∈ bin(g, r_i)`. The state is *sound* for `(P, r)` when every owned tile `i` has:
- (S1) `|H_i| ⊆ Q_i`;
- (S2) `p_i ∈ |C_{r_i, i}|`.

In the first stage `r_i = β_i`, the placement's base bin. In the fine stage `r_i` is a fine bin that contains `θ_i`.

**The two theorems Part 8 and Part 9 prove.**
- *step_sound:* each rule of §5 maps a state that is sound for `(P, r)` to one that is sound for `(P, r)`. The fine
  stage maps it to one sound for `(P, r′)`.
- *conflict_sound:* a sound state never reports a conflict.

Together they give: a `C` or `F` verdict means no placement fits, which is `EngineClaim`. At an open leaf, the printed
boxes contain every fitting placement, which is `StateClaim` (§5.7).

The rules below are applied one at a time, and each one reads either the state at the start of the round or the
state as updated so far. Both are sound. So the order in which tiles are processed never affects soundness.

## 5. One query from scratch (`verify1`, `report`)

### 5.1 Input

- **The table.** The grid `D` and `U`, the bin count `B`, the tile count `Z`, then the seeds, the rows (four axis
  half-planes and a core each) and the initial polygons.
- **The query.** One line: the settings `nr F L fr`, the owned tiles (distinct), then the path of cuts. Each cut is
  a tile in `O`, a code 0–5 and a value.

The engine rejects input outside its ranges and gives no verdict. The ranges are:
- `D = 10⁶`, `2·10⁶ ≤ U ≤ 10⁷`, `4 ≤ B ≤ 256`, `2 ≤ Z ≤ 100`;
- at most 2,000 vertices per polygon, coordinates at most `10⁷` in size, every polygon in hull normal form;
- axis coefficients at most `10⁶`, offsets at most `10¹²`;
- cores with at least 3 vertices and centrally symmetric (needed only by the unused pair rule);
- `1 ≤ nr, fr ≤ 1000`, `2 ≤ F ≤ 64`, `4 ≤ L ≤ 1024` (Mira's limit of 256, raised by `verify_arc_lower.build`);
- cut values at most `10⁷` in size, and bin-cut values with `0 < v < B`.

n31b treats any rejection as a failure.

### 5.2 The start

`H_i` is tile `i`'s seed and `C_{k,i}` is the table's initial polygon. The state is sound for `(P, β)`, because `Fits`
says each seed lies in `Q_i` and each centre lies in its bin's initial polygon.

### 5.3 The path's cuts (rule R1)

The cuts are applied in path order, to the tile `j` that each one names:
- codes 0–3 cut every `C_{k,j}` by `x ≤ v`, `x ≥ v`, `y ≤ v` or `y ≥ v` (G2);
- code 4 empties `C_{k,j}` for `k ≥ v`, and code 5 for `k < v`.

*Sound.* A fitting placement satisfies each cut (`Cut.Holds`). For codes 0–3 the centre stays in the cut polygon by
G2. For codes 4 and 5, `β_j` is not among the emptied bins.

### 5.4 One round

The rounds are numbered `t = 0, 1, …, nr − 1`. Each round does the following.

**(a) Bans (rule R3).** For every owned `j` whose `H_j` has at least 3 vertices, and every row `k`, the ban `Ban_{k,j}`
is `Open` of these half-planes:
- `ν·x ≤ h_{H_j}(ν) + h_{core_k}(ν)` for each `ν ∈ F(H_j) ∪ F(core_k)`.

**(b) Arc-pair bans (rule R4), only when `t` is a multiple of 4.** First, quantities fixed by the rows alone:
- `E_k`: the eight vectors `ρ^r prim(e)` for the two end frames `e` of row `k`. `R` is the union of all `E_k`.
- `λ_k(n) = ⌊min over row k's two end frames θ of h_{Q(0,θ)}(n)⌋`, for `n ∈ R`. By G7 this is at most
  `h_{Q(0,θ)}(n)` for every `θ` in the bin.
- `w_k(n) = ⌊(D/2) n·μ⌋` for `n = ρ^r prim(e) ∈ E_k`, where `μ` is the unit mid frame of row `k` turned by the same
  `ρ^r`. The value is the same for all four turns.

Then, for each owned tile `j`, from the round's starting polygons `C_{·,j}` (the minimum over an empty set is `+∞`):
- `A_j(n) = min over rows l live for j of [m_{C_{l,j}}(n) + λ_l(n)]`;
- `T_j(n) = min over rows l live for j with n ∈ E_l of [m_{C_{l,j}}(n) + w_l(n)]`;
- `S_{k,j}(n) = m_{C_{k,j}}(n) + 2w_k(n)`, for `n ∈ E_k`, when row `k` is live for `j`.

For row `k` and tile `j` the offset `o_{k,j}(n)` is the least of the following that are defined:
- `T_j(n) + λ_k(n)`;
- `A_j(n) + w_k(n)` and `S_{k,j}(n)`, both only for `n ∈ E_k`.

The arc-pair ban is `Arc_{k,j} = {x : n·x < o_{k,j}(n) for every n ∈ R with o_{k,j}(n) < ∞}`. There is none if no
offset is finite. The engine prunes the list (G3′) and skips rows that are live for no owned tile.

**(c) Each owned tile `i` in turn.** For each row `k` that is live for `i`, the possible centres go through three steps:
- *axis cuts (rule R2):* for each axis half-plane `(n, κ)` of row `k`, cut by `n·x ≤ κ + m_{H_i}(n)` (G2). Here `H_i`
  is the sure region at the start of the round;
- *bans:* for each other owned `j`, remove `Ban_{k,j}` (G3);
- *arc-pair bans:* for each other owned `j`, remove `Arc_{k,j}` (G3), in rounds where they were made.

Then two more steps for the tile:
- **New sure points (rule R5).** Let `Σ_i` be the intersection, over the rows `k` live for `i` after these updates,
  of the half-planes `ν·x ≤ h_{core_k}(ν) + m_{C_{k,i}}(ν)` for `ν ∈ F(core_k)`. Integer points of
  `Σ_i ∩ [0, U]²` are proposed in floating point and each is checked exactly (G6). The new sure region `H′_i` is the
  hull of `H_i` and the accepted points.
- **Conflicts (rule R6).** If no row is live for `i`, the round stops with reason 1. If `H′_i` meets `H_j` for some
  other owned `j` (the test of G5a, with `H_j` from the start of the round), it stops with reason 2.

**(d) The end of the round.** The sure regions become the `H′`. If the round changed no polygon and no sure region,
the rounds stop early.

**Soundness, rule by rule.** Fix `P`, the row assignment `r`, and a state that is sound for them. Write `k = r_i`.

- **R2 (axis cuts).** Take `h ∈ |H_i| ⊆ Q_i`. Then `p_i − h ∈ Q(0, θ_i)`, because `h − p_i` lies there and the square
  is centrally symmetric. By V2, `n·(p_i − h) ≤ κ`. Taking the vertex `h` that minimizes `n·h` gives
  `n·p_i ≤ κ + m_{H_i}(n)`. G2 keeps `p_i`.
- **R3 (bans).** Suppose `p_i ∈ Ban_{k,j}`. By G5b, `p_i = h + c` with `h ∈ |H_j|` and `c ∈ |core_k|`. Then
  `h ∈ Q_j` by S1. Also `h = p_i − c`, and `−c ∈ Q(0, θ_i)` by V1 and the square's symmetry, so `h ∈ Q_i`. That
  contradicts the disjointness of `Q_i` and `Q_j`. So `p_i ∉ Ban_{k,j}`, and G3 keeps it. Because the ban is open,
  the rule also holds for squares with disjoint interiors: an interior point of `|H_j| ⊕ |core_k|` is the sum of
  interior points of the two.
- **R4 (arc-pair bans).** Suppose `p_i ∈ Arc_{k,j}`. Write `l = r_j`, `z = p_i − p_j`, and `h_i`, `h_j` for the
  supports of `Q(0, θ_i)` and `Q(0, θ_j)`. The squares `Q_i` and `Q_j` are disjoint. By G5 they are separated along
  a unit vector `u` that is a side normal of one of them, say of tile `X`'s square. Let `Y` be the other tile. Orient
  `u` so that `Q_j` lies on the low side. Since `u` is a side normal of `X`'s square, its support there is `D/2`
  (G9), so
  `(*) u·z > D/2 + h_Y(u)`.

  Let `b = r_X`. Let `n₁` and `n₂` be the unit end frames of bin `b`, turned so that `u` lies between them, and `μ`
  the turned mid frame. Let `N_e = L_e n_e ∈ E_b`, with `L_e = |prim(e)|`, be the integer vectors. Each `N_e` has
  `N_e·p_i < o_{k,j}(N_e)`. There are three cases:
  1. *Same bin, `k = l`.* Row `k` is live for `j`, since it holds `p_j`. So
     `o_{k,j}(N_e) ≤ S_{k,j}(N_e) ≤ N_e·p_j + D L_e (n_e·μ)`. Hence `n_e·z < D (n_e·μ)` for both `e`. By G8,
     `u·z < D (u·μ) ≤ D`. But by G9, `h_Y(u) ≥ D/2`, so `(*)` gives `u·z > D`. Contradiction.
  2. *`k ≠ l`, and `u` is a side normal of `Q_j`* (so `b = l`). Tile `i`'s side normals have angles `θ_i + rπ/2`
     with `θ_i` in bin `k`. Bins of one grid overlap only at their ends, so none of these normals lies strictly
     between `n₁` and `n₂`. So `h_i` is linear on the cone (G8). Row `l` is live for `j` and `N_e ∈ E_l`, so
     `o_{k,j}(N_e) ≤ T_j(N_e) + λ_k(N_e) ≤ N_e·p_j + (D/2) L_e (n_e·μ) + L_e h_i(n_e)`. The last step uses G7 for
     `λ_k`. Hence `n_e·z < (D/2)(n_e·μ) + h_i(n_e)`. Combining the two `e` by G8 gives
     `u·z < (D/2)(u·μ) + h_i(u) ≤ D/2 + h_i(u)`, which contradicts `(*)`.
  3. *`k ≠ l`, and `u` is a side normal of `Q_i`* (so `b = k`). Swap the roles: `h_j` is linear on bin `k`'s cone,
     and `o_{k,j}(N_e) ≤ A_j(N_e) + w_k(N_e) ≤ N_e·p_j + L_e h_j(n_e) + (D/2) L_e (n_e·μ)`. The last step uses G7 for
     `λ_l`, since row `l` is live for `j`. The same contradiction follows.

  So `p_i ∉ Arc_{k,j}`, and G3 keeps it. The floors in `λ` and `w` only lower the offsets, which is the safe
  direction. The proof uses strictness only on the ban's side, so the rule is also valid for squares with disjoint
  interiors. It needs the rows on one grid, for G7 and for case 2's "overlap only at the ends". The engine checks
  that: all rows share `g`, with bin indices strictly increasing. It stops with an error otherwise.
- **R5 (sure points).** Take `x ∈ Σ_i`. Row `k` is live for `i`, since it holds `p_i`. For each `ν ∈ F(core_k)`,
  `ν·(x − p_i) ≤ ν·x − m_{C_{k,i}}(ν) ≤ h_{core_k}(ν)`. So `x − p_i ∈ |core_k|` (G4) and `x ∈ p_i + |core_k| ⊆ Q_i`
  (V1). Accepted points are in `Σ_i` (G6), and `Q_i` is convex, so `|H′_i| ⊆ Q_i` (G1).
- **R6 (conflicts).** Reason 1: row `k` holds `p_i`, so it is live. Reason 2: G5a gives a point of `|H′_i| ∩ |H_j|`,
  which lies in `Q_i ∩ Q_j`. This is the one place where touching counts. It is valid because `Fits` makes the
  *closed* squares disjoint.

### 5.5 The first stage

The first stage applies the path's cuts (5.3), then up to `nr` rounds (5.4). A conflict gives the verdict
`C r i t B`: reason `r`, the tile `i` being processed, the round `t`, and `B` rows. If there is no conflict, the
state at the end of the rounds becomes the input of the fine stage, both the sure regions and the possible centres.

### 5.6 The fine stage (rule R8)

**The rows.**
- Let `Λ` be the set of first-stage rows that are live for some owned tile. The factor is
  `φ = min(F, ⌊L/|Λ|⌋)`. If `φ < 2`, the query ends `OPEN`, and the printer prints the first-stage state.
- Otherwise the new grid is `G = Bφ` (the engine requires `G ≤ 8192`, `U ≤ 6·10⁶` and `D = 10⁶`). For each
  `l ∈ Λ` and `0 ≤ γ < φ`, fine row `k = lφ + γ` of grid `G` is built from `G` and `k` alone. Let `μ` be its unit mid
  frame, `⟦·⟧` rounding to the nearest integer with halves up, and `M = 10⁵`:
  - *axes:* the normal `n = (⟦M μ₁⟧, ⟦M μ₂⟧)` and its three quarter turns, each with offset
    `⌈D(M(G+1) + 2G)/(2G)⌉`;
  - *core:* the hull of the four points `⟦ρ_c (a μ₁ − b μ₂, a μ₂ + b μ₁)⟧`, for `a, b ∈ {−1, 1}`, where
    `ρ_c = (D − 6)G/(2(G + 1))`. This is the mid-frame square of side `(D − 6)G/(G + 1)`, with its vertices rounded.
    The engine requires it to be centrally symmetric.
- *Possible centres:* for each tile `i`, fine row `k` starts from the first-stage polygon `C_{l,i}`, cut by the walls
  `d₀ ≤ x ≤ U − d₀` and `d₀ ≤ y ≤ U − d₀`. Here `d₀ = ⌊min over the fine bin's two end frames of D(cos θ + sin θ)/2⌋`.
- *Sure regions* are carried over. The path's cuts are not applied again; they are already in the polygons.

Then up to `fr` rounds of 5.4 run on the fine rows. A conflict gives `F r i t B′`, where `B′ = |Λ|φ` is the number of
fine rows. Otherwise the result is `OPEN`.

**Soundness.** Let `l = r_i`. The frame `θ_i` lies in bin `l` of grid `B`, so it lies in some fine bin
`k ∈ [lφ, lφ + φ)` of grid `G`. Take that `k` as `r′_i`. Then two things hold:
- `p_i ∈ C_{l,i}`, by S2;
- `p_i` satisfies the walls. `Q_i` lies in the arena, so by G9 `p_{i,1} ≥ (D/2)(cos θ_i + sin θ_i)`, and by G10 that
  is at least `d₀`. The same holds for the other three walls.

So the fine state is sound for `(P, r′)`. The rounds keep it sound, provided the fine rows are valid (V1, V2 on grid
`G`). This is the one place where the engine uses `Fits`'s arena conjunct.

**Why the fine rows are valid** (the argument; Part 11 checks it exactly, with Part 2's method). Take `θ` in fine bin
`k` and write `δ = |θ − θ_μ|`. Since `θ = 2 arctan t` has slope at most 2, and the bin's half-width in `t` is
`1/(2G)`, `δ ≤ 1/G`. Also `cos δ + sin δ ≤ 1 + δ`.
- *V2.* `n = Mμ + ε` with `|ε| ≤ 1/√2`, so
  `h_{Q(0,θ)}(n) ≤ (D/2)(M(cos δ + sin δ) + 1) ≤ D(M(G+1) + G)/(2G)`. That is below the offset by `D/2`. The quarter
  turns are the same.
- *V1.* A core vertex is `q₀ + ε`, with `q₀` a vertex of the mid-frame square of half-side `ρ_c` and `|ε| ≤ 1/√2`. So
  `|q·u(θ)| ≤ ρ_c (1 + 1/G) + 1 = (D − 6)/2 + 1 < D/2`, and the same holds for `ρu(θ)`. So each vertex lies in
  `Q(0, θ)`, and the core does too, by convexity.

With the settings `24 2 64 8` on the 64-bin table, `φ = 2` when at most 32 rows are live, and the fine stage is skipped
otherwise. So `G = 128` always, and Part 11 has 128 rows to check, once.

### 5.7 The verdicts and the print patch

- **The output.** The engine prints one line per query: `C r i t B`, `F r i t B′` or `OPEN 0 0 0 0`.
  `EngineClaim` needs only the stage (`C` or `F`) and the reason (1 or 2). n31b also checks the rest:
  - the tile is owned;
  - `t < nr` for `C`, and `t < fr` for `F`;
  - `B = 64` for `C`, and `2 ≤ B′ ≤ L` for `F`.
- **The print patch** (de Winter's, in `n31b.py`'s `diagnostic_program`). It only prints, and does not change the
  state. At an `OPEN` result, it prints for each owned tile every row live for it: the row's bin index on the current
  grid, and the bounding box of its possible centres. It does so after the fine rounds, or for the first-stage state
  when the fine stage is skipped. It also prints the grid: 128 after a fine stage, 64 otherwise.
- **`StateClaim`.** By S2, tile `i`'s centre lies in `|C_{r_i,i}|`. So it lies in the printed box of row `r_i`, whose
  bin contains `θ_i`. That is `StateClaim` for the printed grid. The verdicts of `report` are those of `verify1` on the
  same line.

## 6. The incremental driver (`inc_plain`)

n31b's driver runs `report`'s rules on states that carry over between the queries of one class. Take a leaf with path
`c₁ … c_m` and child rounds `R`:
- `S₀` is the root's state: no cuts and `nr` rounds (5.4).
- `S_p` is `S_{p−1}` with the single cut `c_p` applied (5.3), then `R` rounds.
- If a conflict occurs at prefix `p`, the verdict is `C` for that prefix. Every query that extends the prefix later
  gets the same verdict line.
- If there is no conflict up to `S_m`, the fine stage runs on a copy of `S_m` with `fr` rounds, and the leaf ends `F`
  or `OPEN` as in 5.6–5.7.
- States are cached by key: the settings, the owned tiles and the cut prefix. A state is a function of its key,
  because it is computed the same way from the root. So a cached state equals the recomputed one.

**Soundness.**
- A placement that fits the leaf's query also fits every prefix's query (Part 1's `fits_append`).
- Each step keeps a state sound: the cut by 5.3, the rounds by 5.4.
- A closed prefix means that no placement fits the prefix, and so none fits the leaf.

Part 10 does the same walk in Lean: a parent's state is passed to both children, cut by each child's cut.

## 7. The settings and the verdict fields

- **`nr = 24`.** The first stage runs up to 24 rounds, at the root and in from-scratch queries. Arc-pair bans are made
  in rounds 0, 4, 8, … of every run, a child's run of `R` rounds included.
- **`F = 2`, `L = 64`.** The fine factor is 2. The fine stage runs only when at most 32 of the 64 rows are live, and
  it then has at most 64 rows on grid 128.
- **`fr = 8`.** Up to 8 fine rounds.
- **`child_rounds` `R`.** The rounds per cut in the incremental driver: 4 for 131 classes, 8 for one, 24 for one.
- **The verdict.** `stage reason tile round rows`, as in 5.7. Part 6's `RowClaim` reads the stage and reason only.

The settings change how much the engine can prove, never what a verdict means. Every rule is sound for any number of
rounds and any factor.

## 8. What Parts 8–11 have to prove, and design notes

**Part 8 (geometry and one round).**
- The facts G1–G10, with G5 (separating axis) the central one;
- the rule theorems: R1–R6 from §5.3–5.4, R8 from §5.6, and the incremental step from §6;
- `step_sound` and `conflict_sound` on states as §4 defines them.

S1 and S2 are statements about real sets, so the facts are stated over `ℝ` and the polygons carry integer vertices,
as in `S31Engine.lean`.

**Part 9 (leaf checker).** A computable round in `Int`, and `engineClaim_of_check`. Points to settle:
- *Sure points.* The engine proposes them in floating point (G6). Lean needs only the exact check. But to close the
  leaves the engine closes, Lean's sure regions should be about as large. There are three options:
  - (i) Lean computes its own points exactly, for example the vertices of `Σ_i` rounded inward with rationals. These
    are our own choice and may be larger or smaller than the engine's. The risk (R3) is measured on the sample.
  - (ii) Reproduce the proposals with IEEE doubles. `inc_plain` is built with `-ffp-contract=off`, so its doubles
    do not depend on the platform. `verify1` and `report` are built with Mira's command, so on arm64 the compiler
    may fuse multiply-adds. Only the 4 plain classes (8,459 leaves) use them, and they can be rerun as incremental
    classes.
  - (iii) Witnesses: the engine prints its sure points. That means instrumenting Mira's code, which depends on the
    licence answer (jlevy/squares#1050).

  Option (i) is the one that fits §4 of the plan best.
- *Integer ranges.* For grids 64 and 128, the products the engine forms stay far inside 64 bits (about `10¹⁵` at
  most), and it uses 128-bit products for crossing points and the pruning test. Lean computes in `Int`, so overflow is never a soundness question. It matters only if Lean uses
  `Int64` for speed (R7).
- *Pruning* (G3′) and the early stop do not change any result, so Lean may skip them.

**Part 11 (fine stage).** The 128 fine rows: V1 and V2 checked exactly (`binQuadOK`, `vertexOK`, `axisOK` of Part 2),
plus the wall lemma (G9, G10).

**Still trusted after Part 7.** Nothing new is trusted, and the reading behind `EngineClaim` and `StateClaim` is now
written out rule by rule. The fine rows are trusted until Part 11. The engine as a whole is trusted until Part 9.

## Appendix A. The pair rule of `verify0` (used by no verdict)

`verify0` uses, in place of R4, the facet normals of all the cores as its directions. For tile `j` and direction `ν`:
- `S_j(ν)` is the minimum over all rows `l` live for `j` of `m_{C_{l,j}}(ν) + h_{core_l}(ν)`;
- `T_j(ν)` is the same minimum, over the rows `l` whose core has `ν` as a facet normal.

The ban for row `k` is `Open` of the half-planes `ν·x ≤ s(ν) + h_{core_k}(ν)`, where `s(ν) = S_j(ν)` when `ν` is a
facet normal of `core_k`, and `T_j(ν)` otherwise. The bans are made every fourth round and pruned as in G3′.

*Sound:*
- the translates `p_i + core_k ⊆ Q_i` and `p_j + core_l ⊆ Q_j` are disjoint;
- by G5 they are separated along a facet normal `ν` of `core_k` or `core_l`. The cores are centrally symmetric, so
  `ν` can be oriented with `p_j`'s core on the low side, and it stays a facet normal;
- then `ν·p_i ≥ ν·p_j + h_{core_l}(ν) + h_{core_k}(ν) ≥ s(ν) + h_{core_k}(ν)`.

This is the only place where central symmetry of the cores is used. The rule is sound, but no leaf needs it.

## Appendix B. Which generator adds which rule

The engine is built in a chain, in `verify_arc_lower.build`. Each generator is applied to the previous one's output:

| Source | Adds |
|---|---|
| `lattice_kernel.cpp` | the state, G1, G2, G4–G6, rules R2, R3, R5, R6, the round loop (its own way of removing a ban is replaced below) |
| `pair_variant.py` | the pair rule (Appendix A) |
| `verify_nearest_lower.extend` = `angle_split_variant` + `short_facets` | the path's cuts R1 (centre cuts from `split_variant`, bin cuts); the direction list made once per query; the pruning G3′ |
| `edgeclip.py` | G3 for both kinds of ban |
| `adaptive_angles.emit` + `ragged_half_angles.inc` | the fine stage R8, the verdict line, and handing the end state of the first stage to the fine stage |
| the build's own patch | `L ≤ 1024` in place of 256 |
| → `verify0` | |
| `arc_pair_variant.py` | R4, in place of the pair rule |
| → `verify1` | |
| n31b `diagnostic_program` | the print patch → `report` |
| n31b `inc_program` | the incremental driver → `inc_plain` |

**Not used by the proof's programs:**
- `nearest_rack.py` and `nearest_init.py` (the nearest-mark filter). In our table it is applied by `box_certified_init`,
  and Part 2 proved it (`InitCovers`);
- `export_native.py`, `export_lattice.py` and `rack_lattice_input.py` (Mira's table builders). n31b builds the box table
  itself;
- `check_stabs.py` and `check_wall.py` (Mira's covers). The box form's cover premise is `S31Cover` in Lean;
- the `verify_*` drivers. n31b runs the programs itself.
