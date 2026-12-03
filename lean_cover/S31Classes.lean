import S31Cover
import SquarePackingArchive.Records.SquareNumbers

/-!
# s(31) = 6 from the per-class statements, kernel-checked

`s31_eq_six_of_classes` proves `IsMinimumSide 31 6` (chelokot's definition: 31 unit squares with disjoint
interiors fit in a square of side 6 and in none smaller) from one hypothesis: `ClassFree smax e` for each of
the 273 entries `e` of `classList`.  That hypothesis is the statement the search engine (`tools/n31b.py`,
`CAP=6 BOX_SMAX=smax BOX_OWN=closed`) certifies class by class.  It is written below in plain real arithmetic.

**`ClassFree smax e`**, for the class `e = (a, b, cut)` with vacant marks `a`, `b`: there is no family of open
boxes of one side `σ ∈ (1, smax]`, one for each of the other 31 marks `m`, with centre `(cx m, cy m)` and unit
frame `(c m, s m)` in the first quadrant, such that
* every box lies in `[0, 6]²`,
* the boxes are pairwise disjoint,
* mark `m` lies in the closed unit square with the same centre and frame as box `m`,
* no mark, vacant ones included, is strictly nearer than mark `m` to the centre of box `m`, in the max norm of
  box `m`'s frame (the engine's table applies Mira Cult's nearest-mark filter, `nearest_init.py` with the facets
  of `nearest_rack.py`, to every mark),
* and, if `cut = some j`, the centre of box `j` has `x ≤ 3`.

The 18 classes with a cut are those fixed by the mirror `x ↦ 6 - x`; the engine refutes only the half
`x ≤ 3` for them (`n31b.mirror_cut`), and the mirror covers the other half here.

What this file proves, from the hypothesis:
* scaling: a packing in side `L < 6`, enlarged to side `L' = max L (6/smax) < 6` and scaled by `6/L'`, gives
  pairwise disjoint open boxes of side `σ = 6/L' ∈ (1, smax]` in `[0, 6]²`, with concentric closed unit
  squares strictly inside `(0, 6)²` (chelokot's `scaleCenter_strictFits`);
* the cover premise: each of those unit squares holds a mark (`S31Cover.strict_unavoidable`);
* ownership: each box takes a mark of least depth (max-norm distance from its centre in its frame); some mark
  lies in its unit square, so this one does too; the choice is injective (the boxes are disjoint), so exactly
  two marks are left over, and no mark is strictly nearer to a box than its own;
* frames: each square is rotated by quarter turns into the first quadrant, which changes no point set;
* the mirror: `classList` holds every vacancy pair or its mirror image (`coverage`, by `decide`), and each
  cut is on a mirror-fixed mark of a mirror-fixed class (`cut_valid`);
* the upper bound: the 6 × 6 grid (chelokot's `squareNumber_hasPacking`).

Mark indices are those of `S31Cover.markList` (row by row from the bottom).  `lean_cover/check.py` checks that
`classList` is `n31b.classes()` with `n31b.mirror_cut()`, translated to these indices by coordinates.
-/

namespace S31Classes

open SquarePackingArchive S31Cover

/-! ## Marks and the mirror -/

/-- Mark `i` of `S31Cover.markList`. -/
def markQ (i : Fin 33) : ℚ × ℚ := markList.get (Fin.cast markList_length.symm i)

/-- Mark `i` as a point of the plane. -/
noncomputable def mark (i : Fin 33) : Point := ⟨(markQ i).1, (markQ i).2⟩

/-- The mirror `x ↦ 6 - x` on mark indices: each row reversed. -/
def mirror : Fin 33 → Fin 33 :=
  ![4, 3, 2, 1, 0, 10, 9, 8, 7, 6, 5, 15, 14, 13, 12, 11, 21, 20, 19, 18, 17, 16,
    26, 25, 24, 23, 22, 32, 31, 30, 29, 28, 27]

theorem mirror_mirror : ∀ i, mirror (mirror i) = i := by decide +kernel

theorem markQ_mirror : ∀ i, (markQ (mirror i)).1 = 6 - (markQ i).1 ∧ (markQ (mirror i)).2 = (markQ i).2 := by
  decide +kernel

theorem mark_mirror (i : Fin 33) : mark (mirror i) = (mark i).reflectX 6 := by
  obtain ⟨hx, hy⟩ := markQ_mirror i
  simp [mark, Point.reflectX, hx, hy]

/-! ## The classes -/

/-- A class: the vacant marks `a`, `b`, and for a mirror-fixed class the mark `j` whose box the engine
restricts to centre `x ≤ 3`. -/
abbrev ClassEntry := Fin 33 × Fin 33 × Option (Fin 33)

/-- The 273 classes of `n31b.classes()` in its order, as `(a, b, cut)` in `markList` indices. -/
def classList : List ClassEntry :=
  [(27, 32, some 13), (16, 32, none), (5, 32, none), (16, 21, some 13), (5, 21, none), (5, 10, some 13), (22, 26, some 13), (11, 26, none),
   (0, 26, none), (26, 27, none), (16, 26, none), (5, 26, none), (11, 15, some 13), (0, 15, none), (15, 27, none), (15, 16, none),
   (5, 15, none), (0, 4, some 13), (4, 27, none), (4, 16, none), (4, 5, none), (28, 31, some 13), (17, 31, none), (6, 31, none),
   (22, 31, none), (11, 31, none), (0, 31, none), (27, 31, none), (16, 31, none), (5, 31, none), (17, 20, some 13), (6, 20, none),
   (20, 22, none), (11, 20, none), (0, 20, none), (20, 27, none), (16, 20, none), (5, 20, none), (6, 9, some 13), (9, 22, none),
   (9, 11, none), (0, 9, none), (9, 27, none), (9, 16, none), (5, 9, none), (23, 25, some 13), (12, 25, none), (1, 25, none),
   (25, 28, none), (17, 25, none), (6, 25, none), (22, 25, none), (11, 25, none), (0, 25, none), (25, 27, none), (16, 25, none),
   (5, 25, none), (12, 14, some 13), (1, 14, none), (14, 28, none), (14, 17, none), (6, 14, none), (14, 22, none), (11, 14, none),
   (0, 14, none), (14, 27, none), (14, 16, none), (5, 14, none), (1, 3, some 13), (3, 28, none), (3, 17, none), (3, 6, none),
   (3, 22, none), (3, 11, none), (0, 3, none), (3, 27, none), (3, 16, none), (3, 5, none), (29, 30, some 13), (18, 30, none),
   (7, 30, none), (23, 30, none), (12, 30, none), (1, 30, none), (28, 30, none), (17, 30, none), (6, 30, none), (22, 30, none),
   (11, 30, none), (0, 30, none), (27, 30, none), (16, 30, none), (5, 30, none), (18, 19, some 13), (7, 19, none), (19, 23, none),
   (12, 19, none), (1, 19, none), (19, 28, none), (17, 19, none), (6, 19, none), (19, 22, none), (11, 19, none), (0, 19, none),
   (19, 27, none), (16, 19, none), (5, 19, none), (7, 8, some 13), (8, 23, none), (8, 12, none), (1, 8, none), (8, 28, none),
   (8, 17, none), (6, 8, none), (8, 22, none), (8, 11, none), (0, 8, none), (8, 27, none), (8, 16, none), (5, 8, none),
   (13, 24, some 2), (2, 24, some 13), (24, 29, none), (18, 24, none), (7, 24, none), (23, 24, none), (12, 24, none), (1, 24, none),
   (24, 28, none), (17, 24, none), (6, 24, none), (22, 24, none), (11, 24, none), (0, 24, none), (24, 27, none), (16, 24, none),
   (5, 24, none), (2, 13, some 24), (13, 29, none), (13, 18, none), (7, 13, none), (13, 23, none), (12, 13, none), (1, 13, none),
   (13, 28, none), (13, 17, none), (6, 13, none), (13, 22, none), (11, 13, none), (0, 13, none), (13, 27, none), (13, 16, none),
   (5, 13, none), (2, 29, none), (2, 18, none), (2, 7, none), (2, 23, none), (2, 12, none), (1, 2, none), (2, 28, none),
   (2, 17, none), (2, 6, none), (2, 22, none), (2, 11, none), (0, 2, none), (2, 27, none), (2, 16, none), (2, 5, none),
   (18, 29, none), (7, 29, none), (23, 29, none), (12, 29, none), (1, 29, none), (28, 29, none), (17, 29, none), (6, 29, none),
   (22, 29, none), (11, 29, none), (0, 29, none), (27, 29, none), (16, 29, none), (5, 29, none), (7, 18, none), (18, 23, none),
   (12, 18, none), (1, 18, none), (18, 28, none), (17, 18, none), (6, 18, none), (18, 22, none), (11, 18, none), (0, 18, none),
   (18, 27, none), (16, 18, none), (5, 18, none), (7, 23, none), (7, 12, none), (1, 7, none), (7, 28, none), (7, 17, none),
   (6, 7, none), (7, 22, none), (7, 11, none), (0, 7, none), (7, 27, none), (7, 16, none), (5, 7, none), (12, 23, none),
   (1, 23, none), (23, 28, none), (17, 23, none), (6, 23, none), (22, 23, none), (11, 23, none), (0, 23, none), (23, 27, none),
   (16, 23, none), (5, 23, none), (1, 12, none), (12, 28, none), (12, 17, none), (6, 12, none), (12, 22, none), (11, 12, none),
   (0, 12, none), (12, 27, none), (12, 16, none), (5, 12, none), (1, 28, none), (1, 17, none), (1, 6, none), (1, 22, none),
   (1, 11, none), (0, 1, none), (1, 27, none), (1, 16, none), (1, 5, none), (17, 28, none), (6, 28, none), (22, 28, none),
   (11, 28, none), (0, 28, none), (27, 28, none), (16, 28, none), (5, 28, none), (6, 17, none), (17, 22, none), (11, 17, none),
   (0, 17, none), (17, 27, none), (16, 17, none), (5, 17, none), (6, 22, none), (6, 11, none), (0, 6, none), (6, 27, none),
   (6, 16, none), (5, 6, none), (11, 22, none), (0, 22, none), (22, 27, none), (16, 22, none), (5, 22, none), (0, 11, none),
   (11, 27, none), (11, 16, none), (5, 11, none), (0, 27, none), (0, 16, none), (0, 5, none), (16, 27, none), (5, 27, none),
   (5, 16, none)]

theorem classList_length : classList.length = 273 := by decide +kernel

/-- Mark `m` is owned (not vacant) in class `e`. -/
def Owned (e : ClassEntry) (m : Fin 33) : Prop := m ≠ e.1 ∧ m ≠ e.2.1

/-- Every vacancy pair is a class or the mirror image of one. -/
theorem coverage : ∀ a b : Fin 33, a ≠ b → ∃ e ∈ classList,
    (e.1 = a ∧ e.2.1 = b) ∨ (e.1 = b ∧ e.2.1 = a) ∨
      (e.1 = mirror a ∧ e.2.1 = mirror b) ∨ (e.1 = mirror b ∧ e.2.1 = mirror a) := by
  decide +kernel

/-- A cut is on an owned, mirror-fixed mark of a mirror-fixed class. -/
theorem cut_valid : ∀ e ∈ classList, ∀ j : Fin 33, e.2.2 = some j →
    j ≠ e.1 ∧ j ≠ e.2.1 ∧ mirror j = j ∧
      ((mirror e.1 = e.1 ∧ mirror e.2.1 = e.2.1) ∨ (mirror e.1 = e.2.1 ∧ mirror e.2.1 = e.1)) := by
  decide +kernel

/-! ## The hypothesis, in plain real arithmetic -/

/-- The open box of side `σ`, centre `(cx, cy)` and frame `(c, s)` contains `(px, py)`. -/
def InBox (σ cx cy c s px py : ℝ) : Prop :=
  |(px - cx) * c + (py - cy) * s| < σ / 2 ∧ |-(px - cx) * s + (py - cy) * c| < σ / 2

/-- The closed unit square with centre `(cx, cy)` and frame `(c, s)` contains `(px, py)`. -/
def InUnitSquare (cx cy c s px py : ℝ) : Prop :=
  |(px - cx) * c + (py - cy) * s| ≤ 1 / 2 ∧ |-(px - cx) * s + (py - cy) * c| ≤ 1 / 2

/-- The distance from the centre `(cx, cy)` to `(px, py)` in the max norm of the frame `(c, s)`. -/
noncomputable def Depth (cx cy c s px py : ℝ) : ℝ :=
  max |(px - cx) * c + (py - cy) * s| |-(px - cx) * s + (py - cy) * c|

/-- **The per-class statement** the engine certifies for class `e`. -/
def ClassFree (smax : ℝ) (e : ClassEntry) : Prop :=
  ∀ σ : ℝ, 1 < σ → σ ≤ smax →
  ∀ cx cy c s : Fin 33 → ℝ,
    (∀ m, Owned e m → c m ^ 2 + s m ^ 2 = 1 ∧ 0 ≤ c m ∧ 0 ≤ s m) →
    (∀ m, Owned e m → ∀ px py : ℝ, InBox σ (cx m) (cy m) (c m) (s m) px py →
      0 ≤ px ∧ px ≤ 6 ∧ 0 ≤ py ∧ py ≤ 6) →
    (∀ m m', Owned e m → Owned e m' → m ≠ m' → ∀ px py : ℝ,
      ¬ (InBox σ (cx m) (cy m) (c m) (s m) px py ∧ InBox σ (cx m') (cy m') (c m') (s m') px py)) →
    (∀ m, Owned e m → InUnitSquare (cx m) (cy m) (c m) (s m) (markQ m).1 (markQ m).2) →
    (∀ m, Owned e m → ∀ z : Fin 33,
      ¬ Depth (cx m) (cy m) (c m) (s m) (markQ z).1 (markQ z).2 <
        Depth (cx m) (cy m) (c m) (s m) (markQ m).1 (markQ m).2) →
    (∀ j, e.2.2 = some j → cx j ≤ 3) →
    False

/-! ## Boxes around placed squares -/

/-- The open box of side `σ` concentric with `Q`, in `Q`'s frame, contains `p`. -/
def BoxContains (σ : ℝ) (Q : PlacedSquare) (p : Point) : Prop :=
  |Q.localX p| < σ / 2 ∧ |Q.localY p| < σ / 2

theorem Point.eq_of_xy : ∀ {p q : Point}, p.x = q.x → p.y = q.y → p = q
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

lemma localX_rotateQuarter (S : PlacedSquare) (p : Point) : S.rotateQuarter.localX p = S.localY p := by
  simp only [PlacedSquare.localX, PlacedSquare.localY, PlacedSquare.rotateQuarter, Frame.rotateQuarter]
  ring

lemma localY_rotateQuarter (S : PlacedSquare) (p : Point) : S.rotateQuarter.localY p = -S.localX p := by
  simp only [PlacedSquare.localX, PlacedSquare.localY, PlacedSquare.rotateQuarter, Frame.rotateQuarter]
  ring

lemma boxContains_rotateQuarter (σ : ℝ) (S : PlacedSquare) (p : Point) :
    BoxContains σ S.rotateQuarter p ↔ BoxContains σ S p := by
  simp only [BoxContains, localX_rotateQuarter, localY_rotateQuarter, abs_neg]
  exact and_comm

lemma boxContains_firstQuadrant (σ : ℝ) (S : PlacedSquare) (p : Point) :
    BoxContains σ S.firstQuadrant p ↔ BoxContains σ S p := by
  simp only [PlacedSquare.firstQuadrant]
  split_ifs <;>
    simp only [PlacedSquare.rotateHalf, PlacedSquare.rotateThreeQuarter, boxContains_rotateQuarter]

lemma localX_reflectX (S : PlacedSquare) (k : ℝ) (p : Point) :
    (S.reflectX k).localX p = S.localX (p.reflectX k) := by
  simp only [PlacedSquare.localX, PlacedSquare.reflectX, Frame.reflectX, Point.reflectX]
  ring

lemma localY_reflectX (S : PlacedSquare) (k : ℝ) (p : Point) :
    (S.reflectX k).localY p = -S.localY (p.reflectX k) := by
  simp only [PlacedSquare.localY, PlacedSquare.reflectX, Frame.reflectX, Point.reflectX]
  ring

lemma boxContains_reflectX (σ : ℝ) (S : PlacedSquare) (k : ℝ) (p : Point) :
    BoxContains σ (S.reflectX k) p ↔ BoxContains σ S (p.reflectX k) := by
  simp only [BoxContains, localX_reflectX, localY_reflectX, abs_neg]

/-- The max-norm distance from `Q`'s centre to `p`, in `Q`'s frame. -/
noncomputable def depth (Q : PlacedSquare) (p : Point) : ℝ := max |Q.localX p| |Q.localY p|

lemma depth_rotateQuarter (S : PlacedSquare) (p : Point) : depth S.rotateQuarter p = depth S p := by
  simp only [depth, localX_rotateQuarter, localY_rotateQuarter, abs_neg]
  exact max_comm _ _

lemma depth_firstQuadrant (S : PlacedSquare) (p : Point) : depth S.firstQuadrant p = depth S p := by
  simp only [PlacedSquare.firstQuadrant]
  split_ifs <;>
    simp only [PlacedSquare.rotateHalf, PlacedSquare.rotateThreeQuarter, depth_rotateQuarter]

lemma depth_reflectX (S : PlacedSquare) (k : ℝ) (p : Point) :
    depth (S.reflectX k) p = depth S (p.reflectX k) := by
  simp only [depth, localX_reflectX, localY_reflectX, abs_neg]

lemma boxContains_of_contains {σ : ℝ} (hσ : 1 < σ) {S : PlacedSquare} {p : Point}
    (h : S.Contains p) : BoxContains σ S p := by
  obtain ⟨hx, hy⟩ := (S.contains_iff_localCoordinates p).1 h
  exact ⟨by linarith, by linarith⟩

lemma contains_of_interiorContains {S : PlacedSquare} {q : Point} (h : S.InteriorContains q) :
    S.Contains q := by
  obtain ⟨a, b, ha, hb, rfl⟩ := h
  exact ⟨a, b, ha.le, hb.le, rfl⟩

lemma interiorContains_of_local {S : PlacedSquare} {q : Point}
    (hx : |S.localX q| < 1 / 2) (hy : |S.localY q| < 1 / 2) : S.InteriorContains q := by
  refine ⟨S.localX q, S.localY q, hx, hy, ?_⟩
  rw [Point.mk.injEq]
  constructor
  · dsimp [PlacedSquare.localX, PlacedSquare.localY, PlacedSquare.point, Frame.place]
    linear_combination -(q.x - S.center.x) * S.frame.unit
  · dsimp [PlacedSquare.localX, PlacedSquare.localY, PlacedSquare.point, Frame.place]
    linear_combination -(q.y - S.center.y) * S.frame.unit

lemma localX_scaleCenter (S : PlacedSquare) {f : ℝ} (hf : f ≠ 0) (p : Point) :
    (S.scaleCenter f).localX p = f * S.localX (p.scale (1 / f)) := by
  simp only [PlacedSquare.localX, PlacedSquare.scaleCenter, Point.scale_x, Point.scale_y]
  field_simp

lemma localY_scaleCenter (S : PlacedSquare) {f : ℝ} (hf : f ≠ 0) (p : Point) :
    (S.scaleCenter f).localY p = f * S.localY (p.scale (1 / f)) := by
  simp only [PlacedSquare.localY, PlacedSquare.scaleCenter, Point.scale_x, Point.scale_y]
  field_simp

lemma interiorContains_of_boxContains_scaleCenter {S : PlacedSquare} {f : ℝ} (hf : 0 < f) {p : Point}
    (h : BoxContains f (S.scaleCenter f) p) : S.InteriorContains (p.scale (1 / f)) := by
  obtain ⟨hx, hy⟩ := h
  rw [localX_scaleCenter S hf.ne', abs_mul, abs_of_pos hf] at hx
  rw [localY_scaleCenter S hf.ne', abs_mul, abs_of_pos hf] at hy
  exact interiorContains_of_local
    (lt_of_mul_lt_mul_left (by linarith) hf.le) (lt_of_mul_lt_mul_left (by linarith) hf.le)

/-! ## Realizations of a class and the mirror -/

/-- Squares `Q m` for the owned marks `m` whose boxes of side `σ` realize the class (all but the cut). -/
structure Realizes (own : Fin 33 → Prop) (σ : ℝ) (Q : Fin 33 → PlacedSquare) : Prop where
  quadrant : ∀ m, own m → 0 ≤ (Q m).frame.cosine ∧ 0 ≤ (Q m).frame.sine
  fits : ∀ m, own m → ∀ p, BoxContains σ (Q m) p → Container.Contains 6 p
  disjoint : ∀ m m', own m → own m' → m ≠ m' → ∀ p,
    ¬ (BoxContains σ (Q m) p ∧ BoxContains σ (Q m') p)
  owns : ∀ m, own m → (Q m).Contains (mark m)
  nearest : ∀ m, own m → ∀ z, ¬ depth (Q m) (mark z) < depth (Q m) (mark m)

theorem Realizes.mono {own own' : Fin 33 → Prop} {σ : ℝ} {Q : Fin 33 → PlacedSquare}
    (R : Realizes own σ Q) (h : ∀ m, own' m → own m) : Realizes own' σ Q where
  quadrant m hm := R.quadrant m (h m hm)
  fits m hm := R.fits m (h m hm)
  disjoint m m' hm hm' := R.disjoint m m' (h m hm) (h m' hm')
  owns m hm := R.owns m (h m hm)
  nearest m hm := R.nearest m (h m hm)

/-- The mirror image of a configuration: box `m` is the reflection of box `mirror m`. -/
noncomputable def mirrorConfig (Q : Fin 33 → PlacedSquare) (m : Fin 33) : PlacedSquare :=
  ((Q (mirror m)).reflectX 6).firstQuadrant

theorem mirrorConfig_center_x (Q : Fin 33 → PlacedSquare) (m : Fin 33) :
    (mirrorConfig Q m).center.x = 6 - (Q (mirror m)).center.x := by
  simp [mirrorConfig, PlacedSquare.reflectX, Point.reflectX]

theorem Realizes.reflect {own : Fin 33 → Prop} {σ : ℝ} {Q : Fin 33 → PlacedSquare}
    (R : Realizes own σ Q) : Realizes (fun m => own (mirror m)) σ (mirrorConfig Q) where
  quadrant _ _ :=
    ⟨PlacedSquare.firstQuadrant_cosine_nonnegative _, PlacedSquare.firstQuadrant_sine_nonnegative _⟩
  fits m hm p hp := by
    rw [mirrorConfig, boxContains_firstQuadrant, boxContains_reflectX] at hp
    exact (Container.reflectX_contains_iff 6 p).1 (R.fits _ hm _ hp)
  disjoint m m' hm hm' hne p hp := by
    rw [mirrorConfig, mirrorConfig, boxContains_firstQuadrant, boxContains_firstQuadrant,
      boxContains_reflectX, boxContains_reflectX] at hp
    refine R.disjoint _ _ hm hm' ?_ _ hp
    intro h
    apply hne
    rw [← mirror_mirror m, h, mirror_mirror]
  owns m hm := by
    rw [mirrorConfig, PlacedSquare.firstQuadrant_contains_iff]
    have hm' : mark m = (mark (mirror m)).reflectX 6 := by
      rw [← mark_mirror, mirror_mirror]
    rw [hm', PlacedSquare.reflectX_contains_iff]
    exact R.owns _ hm
  nearest m hm z := by
    rw [mirrorConfig, depth_firstQuadrant, depth_firstQuadrant, depth_reflectX, depth_reflectX,
      ← mark_mirror, ← mark_mirror]
    exact R.nearest _ hm _

/-- From the plain-arithmetic hypothesis: no realization of class `e` satisfies its cut. -/
theorem ClassFree.no_cut_realization {smax σ : ℝ} {e : ClassEntry} (free : ClassFree smax e)
    (h1 : 1 < σ) (h2 : σ ≤ smax) {Q : Fin 33 → PlacedSquare} (R : Realizes (Owned e) σ Q)
    (cut : ∀ j, e.2.2 = some j → (Q j).center.x ≤ 3) : False :=
  free σ h1 h2 (fun m => (Q m).center.x) (fun m => (Q m).center.y)
    (fun m => (Q m).frame.cosine) (fun m => (Q m).frame.sine)
    (fun m hm => ⟨(Q m).frame.unit, R.quadrant m hm⟩)
    (fun m hm px py hbox => R.fits m hm ⟨px, py⟩ hbox)
    (fun m m' hm hm' hne px py hboth => R.disjoint m m' hm hm' hne ⟨px, py⟩ hboth)
    (fun m hm => (PlacedSquare.contains_iff_localCoordinates _ _).1 (R.owns m hm))
    (fun m hm z => R.nearest m hm z)
    cut

/-- No class of `classList` is realized: for a cut class, the mirror image covers the half `x > 3`. -/
theorem no_realization {smax : ℝ} (classes : ∀ e ∈ classList, ClassFree smax e) {e : ClassEntry}
    (he : e ∈ classList) {σ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ smax) {Q : Fin 33 → PlacedSquare}
    (R : Realizes (Owned e) σ Q) : False := by
  have free := classes e he
  cases hcut : e.2.2 with
  | none =>
    exact free.no_cut_realization h1 h2 R (fun j hj => by rw [hcut] at hj; cases hj)
  | some j =>
    obtain ⟨_, _, hjm, hfix⟩ := cut_valid e he j hcut
    have pick : ∀ {Q' : Fin 33 → PlacedSquare}, (Q' j).center.x ≤ 3 →
        ∀ j', e.2.2 = some j' → (Q' j').center.x ≤ 3 := by
      intro Q' hx j' hj'
      rw [hcut] at hj'
      obtain rfl := Option.some.inj hj'
      exact hx
    by_cases hx : (Q j).center.x ≤ 3
    · exact free.no_cut_realization h1 h2 R (pick hx)
    · have fixOwn : ∀ m, Owned e m → Owned e (mirror m) := by
        rintro m ⟨ha, hb⟩
        constructor
        · intro h
          rcases hfix with ⟨f1, _⟩ | ⟨f1, _⟩
          · exact ha (by rw [← mirror_mirror m, h, f1])
          · exact hb (by rw [← mirror_mirror m, h, f1])
        · intro h
          rcases hfix with ⟨_, f2⟩ | ⟨_, f2⟩
          · exact hb (by rw [← mirror_mirror m, h, f2])
          · exact ha (by rw [← mirror_mirror m, h, f2])
      apply free.no_cut_realization h1 h2 (R.reflect.mono fixOwn)
      apply pick
      rw [mirrorConfig_center_x, hjm]
      linarith [not_le.mp hx]

/-! ## The reduction -/

/-- **s(31) ≥ 6** from the per-class statements. -/
theorem s31_lowerBound (smax : ℝ) (smax_gt : 1 < smax)
    (classes : ∀ e ∈ classList, ClassFree smax e) : IsLowerBound 31 6 := by
  classical
  intro L hasPacking
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨P0⟩ := hasPacking
  have L_pos : 0 < L := P0.side_positive (by norm_num)
  have smax_pos : 0 < smax := by linarith
  set L' := max L (6 / smax) with hL'
  have six_div_lt : 6 / smax < 6 := by rw [div_lt_iff₀ smax_pos]; linarith
  have L'_lt : L' < 6 := max_lt hlt six_div_lt
  have L'_pos : 0 < L' := lt_max_of_lt_left L_pos
  obtain P : Packing 31 L' := P0.enlarge (le_max_left L (6 / smax))
  set f := 6 / L' with hf
  have f_pos : 0 < f := by positivity
  have f_gt : 1 < f := by rw [hf, lt_div_iff₀ L'_pos]; linarith
  have f_le : f ≤ smax := by
    rw [hf, div_le_iff₀ L'_pos]
    have h := le_max_right L (6 / smax)
    rw [← hL', div_le_iff₀ smax_pos] at h
    calc (6 : ℝ) ≤ L' * smax := h
      _ = smax * L' := mul_comm _ _
  have fL : f * L' = 6 := by rw [hf]; field_simp
  -- the scaled squares, rotated into the first quadrant
  let Q : Fin 31 → PlacedSquare := fun i => ((P.squares i).scaleCenter f).firstQuadrant
  have Qquad : ∀ i, 0 ≤ (Q i).frame.cosine ∧ 0 ≤ (Q i).frame.sine := fun i =>
    ⟨PlacedSquare.firstQuadrant_cosine_nonnegative _, PlacedSquare.firstQuadrant_sine_nonnegative _⟩
  have Qinterior : ∀ i p, BoxContains f (Q i) p → (P.squares i).InteriorContains (p.scale (1 / f)) :=
    fun i p hp =>
      interiorContains_of_boxContains_scaleCenter f_pos ((boxContains_firstQuadrant _ _ _).1 hp)
  have Qfits : ∀ i p, BoxContains f (Q i) p → Container.Contains 6 p := by
    intro i p hp
    obtain ⟨h1, h2, h3, h4⟩ := P.fits i (contains_of_interiorContains (Qinterior i p hp))
    simp only [Point.scale_x, Point.scale_y] at h1 h2 h3 h4
    have ex : p.x = f * (1 / f * p.x) := by field_simp
    have ey : p.y = f * (1 / f * p.y) := by field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ex]; exact mul_nonneg f_pos.le h1
    · rw [ex, ← fL]; exact mul_le_mul_of_nonneg_left h2 f_pos.le
    · rw [ey]; exact mul_nonneg f_pos.le h3
    · rw [ey, ← fL]; exact mul_le_mul_of_nonneg_left h4 f_pos.le
  have Qdisj : ∀ i i', i ≠ i' → ∀ p, ¬ (BoxContains f (Q i) p ∧ BoxContains f (Q i') p) :=
    fun i i' hne p hp => P.disjoint i i' hne (p.scale (1 / f)) ⟨Qinterior i p hp.1, Qinterior i' p hp.2⟩
  -- the cover premise: each unit square holds a mark
  have Qmark : ∀ i, ∃ k, (Q i).Contains (mark k) := by
    intro i
    have strict6 : ((P.squares i).scaleCenter f).StrictFits (f * L') :=
      PlacedSquare.scaleCenter_strictFits (P.fits i) f_gt
    rw [fL] at strict6
    have strictQ : (Q i).StrictFits ((5 : ℝ) + 1) := by
      intro q hq
      have h := strict6 ((PlacedSquare.firstQuadrant_contains_iff _ _).1 hq)
      norm_num
      exact h
    obtain ⟨index, hc⟩ := strict_unavoidable (Q i) strictQ
    obtain ⟨p, pmem, hx, hy⟩ := point_mem index
    obtain ⟨n, hn⟩ := List.mem_iff_get.1 pmem
    refine ⟨Fin.cast markList_length n, ?_⟩
    have hq : markQ (Fin.cast markList_length n) = p := by
      rw [← hn]
      rfl
    have hpt : mark (Fin.cast markList_length n) = lattice.point index :=
      Point.eq_of_xy (by simp only [mark]; rw [hq]; exact hx) (by simp only [mark]; rw [hq]; exact hy)
    rw [hpt]
    exact hc
  -- ownership: a mark of least depth per square; it lies in the square, the choice is injective, two marks
  -- are left over, and no mark is strictly nearer to a square than its own
  have Qnear : ∀ i, ∃ k, (Q i).Contains (mark k) ∧ ∀ z, ¬ depth (Q i) (mark z) < depth (Q i) (mark k) := by
    intro i
    obtain ⟨k0, hk0⟩ := Qmark i
    obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun z => depth (Q i) (mark z))
      ⟨k0, Finset.mem_univ _⟩
    refine ⟨k, ?_, fun z hz => not_le.mpr hz (hk z (Finset.mem_univ _))⟩
    rw [PlacedSquare.contains_iff_localCoordinates] at hk0 ⊢
    have hd : depth (Q i) (mark k) ≤ 1 / 2 := (hk k0 (Finset.mem_univ _)).trans (max_le hk0.1 hk0.2)
    exact ⟨(le_max_left _ _).trans hd, (le_max_right _ _).trans hd⟩
  choose μ hμ hμn using Qnear
  have μ_inj : Function.Injective μ := by
    intro i i' h
    by_contra hne
    exact Qdisj i i' hne (mark (μ i))
      ⟨boxContains_of_contains f_gt (hμ i), by rw [h]; exact boxContains_of_contains f_gt (hμ i')⟩
  have Tcard : (Finset.univ.image μ).card = 31 := by
    rw [Finset.card_image_of_injective _ μ_inj]
    simp
  have Tc : (Finset.univ.image μ)ᶜ.card = 2 := by
    rw [Finset.card_compl, Tcard]
    simp
  obtain ⟨a, b, hab, hab'⟩ := Finset.card_eq_two.1 Tc
  have hown : ∀ m, m ≠ a → m ≠ b → ∃ i, μ i = m := by
    intro m ha hb
    by_contra hm
    have hmT : m ∈ (Finset.univ.image μ)ᶜ := by
      rw [Finset.mem_compl, Finset.mem_image]
      simpa using hm
    rw [hab'] at hmT
    rcases Finset.mem_insert.1 hmT with h | h
    · exact ha h
    · exact hb (Finset.mem_singleton.1 h)
  let ι : Fin 33 → Fin 31 := Function.invFun μ
  have hι : ∀ m, m ≠ a → m ≠ b → μ (ι m) = m := fun m ha hb => Function.invFun_eq (hown m ha hb)
  let R : Fin 33 → PlacedSquare := fun m => Q (ι m)
  have Rreal : Realizes (fun m => m ≠ a ∧ m ≠ b) f R := {
    quadrant := fun m _ => Qquad _
    fits := fun m _ p hp => Qfits _ p hp
    disjoint := fun m m' hm hm' hne p hp => by
      refine Qdisj _ _ ?_ p hp
      intro heq
      apply hne
      calc m = μ (ι m) := (hι m hm.1 hm.2).symm
        _ = μ (ι m') := by rw [heq]
        _ = m' := hι m' hm'.1 hm'.2
    owns := fun m hm => by
      have hc := hμ (ι m)
      rw [hι m hm.1 hm.2] at hc
      exact hc
    nearest := fun m hm z => by
      have hn := hμn (ι m) z
      rw [hι m hm.1 hm.2] at hn
      exact hn }
  -- the class of (a, b), directly or through the mirror
  have key : ∀ {m x : Fin 33}, m ≠ mirror x → mirror m ≠ x := fun hne h =>
    hne (by rw [← h, mirror_mirror])
  obtain ⟨e, he, hcase⟩ := coverage a b hab
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_realization classes he f_gt f_le (Rreal.mono fun m hm =>
      ⟨by rw [← h1]; exact hm.1, by rw [← h2]; exact hm.2⟩)
  · exact no_realization classes he f_gt f_le (Rreal.mono fun m hm =>
      ⟨by rw [← h2]; exact hm.2, by rw [← h1]; exact hm.1⟩)
  · exact no_realization classes he f_gt f_le (Rreal.reflect.mono fun m hm =>
      ⟨key (by rw [← h1]; exact hm.1), key (by rw [← h2]; exact hm.2)⟩)
  · exact no_realization classes he f_gt f_le (Rreal.reflect.mono fun m hm =>
      ⟨key (by rw [← h2]; exact hm.2), key (by rw [← h1]; exact hm.1)⟩)

/-- **s(31) = 6** from the per-class statements: the 6 × 6 grid gives the upper bound. -/
theorem s31_eq_six_of_classes (smax : ℝ) (smax_gt : 1 < smax)
    (classes : ∀ e ∈ classList, ClassFree smax e) : IsMinimumSide 31 6 := by
  refine ⟨?_, s31_lowerBound smax smax_gt classes⟩
  have h := Records.SquareNumbers.squareNumber_hasPacking 6
  norm_num at h
  exact h.mono (by norm_num)

/-- The same at the engine's setting `BOX_SMAX = 3000/2989`. -/
theorem s31_eq_six_of_engine (classes : ∀ e ∈ classList, ClassFree (3000 / 2989) e) :
    IsMinimumSide 31 6 :=
  s31_eq_six_of_classes _ (by norm_num) classes

end S31Classes

#print axioms S31Classes.s31_eq_six_of_classes
#print axioms S31Classes.s31_eq_six_of_engine
