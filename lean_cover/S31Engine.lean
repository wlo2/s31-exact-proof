import Mathlib.Analysis.Convex.Hull
import S31Classes

/-!
# The engine's claim, as a Lean statement (the interface)

Part 1 of the trusted-engine variant (`S31_LEAN_PLAN.md` §10). This file says, in Lean, what one verdict of the
pinned engine promises. That replaces the prose "five-point reading" of route file §15, where the 29 Nov gap was.
It is written from the engine's observable behaviour and the mathematics of its rules, not from its code, which has
no licence (jlevy/squares#1050). Nothing here is used by `build.sh`, `check.py` or the receipt yet.

**Coordinates.** The engine works on an integer grid: `D = 10⁶` grid units per unit length, `U = 6·D`. A *tile* is
one owned mark's square, indexed in `n31b`'s mark order (marks sorted by `(x, y)`, *not* `markList`'s order; Part 6
proves the translation). An angle bin `k` of `B` is `t = tan(θ/2) ∈ [k/B, (k+1)/B]`, with `t = s/(1+c)` for a frame
`(c, s)`, `c² + s² = 1`, `c, s ≥ 0`.

**The input** (`Table`, one file per bin count, written by `box_certified_init`):
* per tile `i`, a *seed* polygon: points that lie in tile `i`'s closed square (closed mode: the mark itself);
* per bin `k`, a *row*: four *axis* half-planes and a centrally symmetric *core* polygon;
* per bin `k` and tile `i`, an *initial* polygon: the possible centres of tile `i` when its frame is in bin `k`
  (wall inset, owner clip and the nearest-mark filter, all applied by the builder).

A *query* (`Query`, one input line) names the owned tiles and a path of cuts: code 0/1 is centre `x ≤ v` / `x ≥ v`,
2/3 is `y ≤ v` / `y ≥ v`, 4/5 is base bin `< v` / `≥ v`. All cuts are closed, so two complementary children cover
their parent (`Feasible.split`).

**The problem the engine refutes** (`Feasible`): a placement of the owned tiles, each with a base bin, a frame in that
bin, and a centre in that bin's initial polygon, such that each tile's seed lies in its closed square of side `D`,
the closed squares are pairwise disjoint and lie in the arena `[0, 6D]²`, and the path's cuts hold. In the box form
the closed unit square lies inside its open box of side `σ > 1`, so disjoint boxes give disjoint closed squares, and
boxes inside `[0, 6]²` give squares inside it. (The arena was added for the band guard, Part 4: the engine never
uses it beyond the table's polygons, so it only weakens the trusted claims.)

**Why each rule of the engine is valid for this problem** (the reading behind the trusted claim). Write `Q_i` for
tile `i`'s closed square and `H_i` for its sure region, which the engine keeps inside `Q_i`:
* the sure region starts at the seed, inside `Q_i` by hypothesis;
* an axis cut keeps the centres `p` with `n·(p − h) ≤ k_n` for every `h ∈ H_i`. It is valid when `n·x ≤ k_n` on the
  square of side `D` at the origin, for every frame in the bin (`RowsValid`), because `p − h` lies in that square;
* a ban removes the centres `p` of tile `i` in the interior of `H_j ⊕ core_k`. If `p = h + c` with `h ∈ H_j`, then
  `h = p − c ∈ Q_i` when `core_k` lies in the origin square for every frame in the bin (`RowsValid`; the square is
  centrally symmetric), so `Q_i` and `Q_j` would share `h`;
* new sure points lie in `p + core_k` for every live bin and possible centre, hence in `Q_i`;
* a conflict is reported when a tile has no possible centre left (reason 1), or when two sure regions meet, touching
  included (reason 2). Touching is a contradiction because the closed squares are disjoint;
* the fine stage refines the bins with rows the engine builds itself, for closed unit squares. Those rows are part of
  what is trusted.

Intersection points are rounded outward and sure points are checked exactly (floating point only proposes them),
so rounding never removes a feasible centre.

**Where this reading could still be wrong.** Mira Cult built the rules for s(18): unit squares with disjoint
interiors, and sure regions inside the open squares. Here the sure regions lie in the closed squares (a seed may sit
on a square's edge), and the closed squares are disjoint. Every rule above stays valid under that change, and so
does any rule of the form "a sure point of one tile in the closed square of another is a conflict". The rules added
by the variant generators (`pair_variant.py`, `arc_pair_variant.py`, `adaptive_angles.py`, the fine stage) were not
read rule by rule for this. They are trusted under this reading, and they are the first thing a review of this
interface should check.

**The trusted claims.** `EngineClaim T q`, for a leaf whose program answered `C` or `F`, and `StateClaim`, for an
open leaf whose boxes the printer gave. Each holds only for tables whose rows are valid, so both carry
`RowsValid T` as a premise. Proving `RowsValid` for our tables, and that every realization of `ClassFree` gives a
feasible placement (`TableCovers`), is Part 2. The programs that attest the claims are the pinned builds of
`n31b.py`: `verify0`/`verify1` (Mira Cult's rules, from scratch), `report` (with de Winter's print-only patch), and
`inc_plain` (`report`'s rules with `n31b`'s incremental driver, which starts each child from its parent's state cut by
the child's cut).

`classFree_of_root` shows how the pieces compose for a class refuted at its root. The tree version is Part 3.
-/

namespace S31Engine

open S31Classes

/-! ## The input, as data -/

/-- The half-plane `a x + b y ≤ k`, with integer coefficients. -/
structure HP where
  a : ℤ
  b : ℤ
  k : ℤ
deriving Repr, DecidableEq, Inhabited

/-- The half-plane holds at a real point. -/
def HP.Holds (h : HP) (x : ℝ × ℝ) : Prop := (h.a : ℝ) * x.1 + h.b * x.2 ≤ h.k

/-- A polygon, as the list of its integer vertices. -/
abbrev Poly := List (ℤ × ℤ)

/-- The region of a polygon: the convex hull of its vertices (empty for the empty list). -/
def Poly.region (P : Poly) : Set (ℝ × ℝ) :=
  convexHull ℝ {x | ∃ v ∈ P, x = ((v.1 : ℝ), (v.2 : ℝ))}

/-- One angle bin's row: the four axis half-planes and the core. -/
structure Row where
  axes : List HP
  core : Poly
deriving Repr, Inhabited

/-- A table file: the grid, the bin count `B`, the tile count `Z`, the seeds, the rows and the initial polygons
(`init` is indexed by bin, then tile). -/
structure Table where
  U : ℤ
  D : ℕ
  B : ℕ
  Z : ℕ
  seed : List Poly
  rows : List Row
  init : List (List Poly)
deriving Repr, Inhabited

def Table.row (T : Table) (k : ℕ) : Row := T.rows.getD k default
def Table.seedOf (T : Table) (i : ℕ) : Poly := T.seed.getD i []
def Table.initOf (T : Table) (k i : ℕ) : Poly := (T.init.getD k []).getD i []

/-- A cut on a tile: code 0/1 centre `x ≤ v` / `x ≥ v`, 2/3 centre `y ≤ v` / `y ≥ v`, 4/5 base bin `< v` / `≥ v`. -/
structure Cut where
  tile : ℕ
  code : ℕ
  v : ℤ
deriving Repr, DecidableEq

/-- One input line: the settings `nr f l fr`, the owned tiles, and the path of cuts. -/
structure Query where
  settings : List ℕ
  owners : List ℕ
  path : List Cut
deriving Repr

/-! ## Geometry -/

/-- The frame `(c, s)` is a first-quadrant unit frame whose angle lies in bin `k` of `B`: `t = s/(1+c) = tan(θ/2)`
lies in `[k/B, (k+1)/B]`. -/
def InBin (B k : ℕ) (c s : ℝ) : Prop :=
  c ^ 2 + s ^ 2 = 1 ∧ 0 ≤ c ∧ 0 ≤ s ∧ (k : ℝ) / B ≤ s / (1 + c) ∧ s / (1 + c) ≤ ((k : ℝ) + 1) / B

/-- The arena `[0, 6]²` in grid units. -/
def Arena (D : ℕ) : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.1 ≤ 6 * (D : ℝ) ∧ 0 ≤ x.2 ∧ x.2 ≤ 6 * (D : ℝ)}

/-- The closed square of side `D` with centre `p` and frame `(c, s)`. -/
def Sq (D : ℝ) (p : ℝ × ℝ) (c s : ℝ) : Set (ℝ × ℝ) :=
  {x | |(x.1 - p.1) * c + (x.2 - p.2) * s| ≤ D / 2 ∧ |-(x.1 - p.1) * s + (x.2 - p.2) * c| ≤ D / 2}

/-- A cut holds for a tile with base bin `k` and centre `p`. Unknown codes never hold (the engine rejects them). -/
def Cut.Holds (cut : Cut) (k : ℕ) (p : ℝ × ℝ) : Prop :=
  match cut.code with
  | 0 => p.1 ≤ cut.v
  | 1 => (cut.v : ℝ) ≤ p.1
  | 2 => p.2 ≤ cut.v
  | 3 => (cut.v : ℝ) ≤ p.2
  | 4 => (k : ℤ) < cut.v
  | 5 => cut.v ≤ (k : ℤ)
  | _ => False

/-! ## The problem the engine refutes -/

/-- A placement of the tiles: a base bin, a centre (in grid units) and a frame for each. -/
structure Placement where
  bin : ℕ → ℕ
  centre : ℕ → ℝ × ℝ
  c : ℕ → ℝ
  s : ℕ → ℝ

/-- The placement fits the table and the query. -/
def Placement.Fits (T : Table) (q : Query) (P : Placement) : Prop :=
  (∀ i ∈ q.owners, P.bin i < T.B ∧ InBin T.B (P.bin i) (P.c i) (P.s i) ∧
      P.centre i ∈ (T.initOf (P.bin i) i).region ∧
      (T.seedOf i).region ⊆ Sq T.D (P.centre i) (P.c i) (P.s i)) ∧
  (∀ i ∈ q.owners, ∀ j ∈ q.owners, i ≠ j →
      Disjoint (Sq T.D (P.centre i) (P.c i) (P.s i)) (Sq T.D (P.centre j) (P.c j) (P.s j))) ∧
  (∀ cut ∈ q.path, cut.Holds (P.bin cut.tile) (P.centre cut.tile)) ∧
  (∀ i ∈ q.owners, Sq T.D (P.centre i) (P.c i) (P.s i) ⊆ Arena T.D)

/-- Some placement fits the table and the query. -/
def Feasible (T : Table) (q : Query) : Prop := ∃ P : Placement, P.Fits T q

/-- **What the engine assumes of a table's rows.** For every frame in bin `k`, the core lies in the closed square of
side `D` at the origin, and every axis half-plane holds on that square. The table builder's obligation (Part 2). -/
def RowsValid (T : Table) : Prop :=
  ∀ k < T.B, ∀ c s : ℝ, InBin T.B k c s →
    (T.row k).core.region ⊆ Sq T.D 0 c s ∧ ∀ n ∈ (T.row k).axes, ∀ h ∈ Sq T.D 0 c s, n.Holds h

/-! ## The trusted claims -/

/-- **The engine's claim on a closed leaf** (trusted). Attested when the pinned program, given the table file of `T`
and the line of `q`, answers `C r i it b` or `F r i it b` with `r ∈ {1, 2}`. -/
def EngineClaim (T : Table) (q : Query) : Prop := RowsValid T → ¬ Feasible T q

/-- One printed box: a bin on the printed grid, and the bounding box `[l, r] × [b, t]` of the tile's centres there. -/
structure BoxRow where
  bin : ℕ
  l : ℤ
  r : ℤ
  b : ℤ
  t : ℤ
deriving Repr

/-- **The engine's claim on an open leaf** (trusted). Attested when the printer, given `T` and `q`, prints grid `G`,
the rows `boxes i` for each owned tile `i`, and `OPEN`: every fitting placement has each tile's frame in one of its
printed bins (on the grid `G`) and its centre in that bin's printed box. -/
def StateClaim (T : Table) (q : Query) (G : ℕ) (boxes : ℕ → List BoxRow) : Prop :=
  RowsValid T → ∀ P : Placement, P.Fits T q → ∀ i ∈ q.owners, ∃ r ∈ boxes i,
    InBin G r.bin (P.c i) (P.s i) ∧
      (r.l : ℝ) ≤ (P.centre i).1 ∧ (P.centre i).1 ≤ r.r ∧ (r.b : ℝ) ≤ (P.centre i).2 ∧ (P.centre i).2 ≤ r.t

/-! ## Cuts cover their parent -/

theorem Placement.fits_append {T : Table} {q : Query} {P : Placement} {cut : Cut} (h : P.Fits T q)
    (hc : cut.Holds (P.bin cut.tile) (P.centre cut.tile)) : P.Fits T { q with path := q.path ++ [cut] } := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, h4⟩
  intro c hc'
  rcases List.mem_append.1 hc' with h' | h'
  · exact h3 c h'
  · rw [List.mem_singleton.1 h']
    exact hc

/-- A coordinate or bin cut and its complement (codes `2a` and `2a + 1`) cover every feasible placement. -/
theorem Feasible.split {T : Table} {q : Query} (h : Feasible T q) (tile : ℕ) (v : ℤ) {a : ℕ} (ha : a < 3) :
    Feasible T { q with path := q.path ++ [⟨tile, 2 * a, v⟩] } ∨
      Feasible T { q with path := q.path ++ [⟨tile, 2 * a + 1, v⟩] } := by
  obtain ⟨P, hP⟩ := h
  interval_cases a
  · rcases le_total (P.centre tile).1 (v : ℝ) with h' | h'
    · exact Or.inl ⟨P, Placement.fits_append hP h'⟩
    · exact Or.inr ⟨P, Placement.fits_append hP h'⟩
  · rcases le_total (P.centre tile).2 (v : ℝ) with h' | h'
    · exact Or.inl ⟨P, Placement.fits_append hP h'⟩
    · exact Or.inr ⟨P, Placement.fits_append hP h'⟩
  · rcases lt_or_ge ((P.bin tile : ℕ) : ℤ) v with h' | h'
    · exact Or.inl ⟨P, Placement.fits_append hP h'⟩
    · exact Or.inr ⟨P, Placement.fits_append hP h'⟩

/-! ## From the claims to `ClassFree` -/

/-- The hypotheses of `ClassFree smax e` for one configuration, as one proposition. -/
def ClassHyp (smax : ℝ) (e : ClassEntry) (σ : ℝ) (cx cy c s : Fin 33 → ℝ) : Prop :=
  1 < σ ∧ σ ≤ smax ∧
  (∀ m, Owned e m → c m ^ 2 + s m ^ 2 = 1 ∧ 0 ≤ c m ∧ 0 ≤ s m) ∧
  (∀ m, Owned e m → ∀ px py : ℝ, InBox σ (cx m) (cy m) (c m) (s m) px py →
    0 ≤ px ∧ px ≤ 6 ∧ 0 ≤ py ∧ py ≤ 6) ∧
  (∀ m m', Owned e m → Owned e m' → m ≠ m' → ∀ px py : ℝ,
    ¬ (InBox σ (cx m) (cy m) (c m) (s m) px py ∧ InBox σ (cx m') (cy m') (c m') (s m') px py)) ∧
  (∀ m, Owned e m → InUnitSquare (cx m) (cy m) (c m) (s m) (markQ m).1 (markQ m).2) ∧
  (∀ m, Owned e m → ∀ z : Fin 33,
    ¬ Depth (cx m) (cy m) (c m) (s m) (markQ z).1 (markQ z).2 <
      Depth (cx m) (cy m) (c m) (s m) (markQ m).1 (markQ m).2) ∧
  (∀ j, e.2.2 = some j → cx j ≤ 3)

theorem classFree_iff (smax : ℝ) (e : ClassEntry) :
    ClassFree smax e ↔ ∀ σ cx cy c s, ¬ ClassHyp smax e σ cx cy c s := by
  constructor
  · rintro h σ cx cy c s ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact h σ h1 h2 cx cy c s h3 h4 h5 h6 h7 h8
  · intro h σ h1 h2 cx cy c s h3 h4 h5 h6 h7 h8
    exact h σ cx cy c s ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The table builder's obligation for a class** (Part 2): every configuration satisfying `ClassFree`'s hypotheses
gives a placement that fits the class's root query (its owned tiles, and the mirror cut for a cut class). -/
def TableCovers (T : Table) (smax : ℝ) (e : ClassEntry) (root : Query) : Prop :=
  ∀ σ cx cy c s, ClassHyp smax e σ cx cy c s → Feasible T root

/-- A class refuted at its root: valid rows, the builder's obligation, and the engine's claim give `ClassFree`. -/
theorem classFree_of_root {T : Table} {smax : ℝ} {e : ClassEntry} {root : Query} (rows : RowsValid T)
    (cover : TableCovers T smax e root) (claim : EngineClaim T root) : ClassFree smax e :=
  (classFree_iff smax e).2 fun σ cx cy c s h => claim rows (cover σ cx cy c s h)

/-! ## Reading the files

The trusted claims are about files and lines; these parsers say which `Table` and `Query` they denote. -/

/-- The integers of a text, split on whitespace; `none` if a token is not an integer. -/
def ints (text : String) : Option (List ℤ) :=
  (((text.map fun ch => if ch.isWhitespace then ' ' else ch).splitOn " ").filter (· ≠ "")).mapM String.toInt?

/-- A reader over a list of integers. -/
abbrev Reader := StateT (List ℤ) Option

def Reader.int : Reader ℤ := do
  match ← get with
  | x :: rest => set rest; pure x
  | [] => failure

def Reader.nat : Reader ℕ := do
  let x ← Reader.int
  if 0 ≤ x then pure x.toNat else failure

def Reader.poly : Reader Poly := do
  let n ← Reader.nat
  (List.range n).mapM fun _ => do pure (← Reader.int, ← Reader.int)

def Reader.hp : Reader HP := do pure ⟨← Reader.int, ← Reader.int, ← Reader.int⟩

/-- A table file: `U D B Z`, then `Z` seeds, then for each bin four axes, the core and `Z` initial polygons, and
nothing after. -/
def parseTable (text : String) : Option Table := do
  let xs ← ints text
  let (T, rest) ← (show Reader Table from do
    let U ← Reader.int
    let D ← Reader.nat
    let B ← Reader.nat
    let Z ← Reader.nat
    let seed ← (List.range Z).mapM fun _ => Reader.poly
    let bins ← (List.range B).mapM fun _ => do
      let axes ← (List.range 4).mapM fun _ => Reader.hp
      let core ← Reader.poly
      let polys ← (List.range Z).mapM fun _ => Reader.poly
      pure (Row.mk axes core, polys)
    pure ⟨U, D, B, Z, seed, bins.map Prod.fst, bins.map Prod.snd⟩).run xs
  if rest.isEmpty then some T else none

/-- A query line: `nr f l fr n`, then `n` owned tiles, then cuts `tile code v`. -/
def parseQuery (line : String) : Option Query := do
  let xs ← ints line
  match xs with
  | nr :: f :: l :: fr :: n :: rest =>
    if n < 0 then none else
    let owners := rest.take n.toNat
    let cuts := rest.drop n.toNat
    if owners.length ≠ n.toNat ∨ cuts.length % 3 ≠ 0 ∨ owners.any (· < 0) ∨ [nr, f, l, fr].any (· < 0) then none
    else
      let path := (List.range (cuts.length / 3)).filterMap fun r =>
        match cuts.drop (3 * r) with
        | j :: t :: v :: _ => if 0 ≤ j ∧ 0 ≤ t then some ⟨j.toNat, t.toNat, v⟩ else none
        | _ => none
      if path.length ≠ cuts.length / 3 then none
      else some ⟨[nr, f, l, fr].map Int.toNat, owners.map Int.toNat, path⟩
  | _ => none

end S31Engine
