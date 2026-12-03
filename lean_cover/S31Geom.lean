import S31Init
import Mathlib.Analysis.Convex.Join

/-!
# Part 8: polygon facts (S31_ENGINE_SPEC.md §3.2)

Written from the spec's mathematics, not from the engine's code. A polygon is a list of integer points and its region
is their convex hull (`Poly.region`, Part 1). No order or normal form is assumed by the facts here: where a fact needs
an order (a point on the inner side of every edge lies in the hull), the order is checked (`fanQ`, Part 2).

* `cut_mem`: the part of a hull where an affine function is `≤ 0` lies in every convex set that holds the points
  where it is `≤ 0` and the crossing points of all pairs on strictly opposite sides.
* `cutPts`, `cut_sound` (G2): the cut of a polygon by a half-plane, rounded outward. Its points are the vertices
  where the half-plane holds and the integer corners of the two ends of the chord that the line cuts from the hull.
  For a polygon in the engine's normal form these are the engine's points.
* `removeOpen`, `removeOpen_sound` (G3): removing an open convex set `Open(F)`, by cutting with each reversed
  half-plane of `F` and taking the hull of the union.
* `regionOfEdges`, `memPoly_sound` (G4, the direction used): a point on the inner side of every edge of a
  fan-ordered polygon lies in its region.
* `minDot`, `maxDot`: the least and greatest `n·v` over the vertices, and what they bound on the region.
-/

namespace S31Engine

open Set

/-! ## Crossing points of an affine function -/

/-- The affine function `A x + B y − K`. -/
def aff (A B K : ℝ) (x : ℝ × ℝ) : ℝ := A * x.1 + B * x.2 - K

theorem aff_combo (A B K : ℝ) {x y : ℝ × ℝ} {a b : ℝ} (hab : a + b = 1) :
    aff A B K (a • x + b • y) = a * aff A B K x + b * aff A B K y := by
  simp only [aff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination K * hab

theorem convex_aff_le (A B K : ℝ) : Convex ℝ {x : ℝ × ℝ | aff A B K x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [aff_combo A B K hab]
  nlinarith [mul_nonneg ha (neg_nonneg.mpr hx), mul_nonneg hb (neg_nonneg.mpr hy)]

theorem convex_aff_pos (A B K : ℝ) : Convex ℝ {x : ℝ × ℝ | 0 < aff A B K x} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq] at hx hy ⊢
  rw [aff_combo A B K hab]
  rcases ha.eq_or_lt with h | h
  · subst h
    have : b = 1 := by linarith
    subst this; simpa using hy
  · nlinarith [mul_pos h hx, mul_nonneg hb hy.le]

/-- Where the segment from `v` to `w` meets the line `A x + B y = K` (meant for `aff v ≠ aff w`). -/
noncomputable def crs (A B K : ℝ) (v w : ℝ × ℝ) : ℝ × ℝ :=
  ((aff A B K w * v.1 - aff A B K v * w.1) / (aff A B K w - aff A B K v),
   (aff A B K w * v.2 - aff A B K v * w.2) / (aff A B K w - aff A B K v))

theorem aff_crs (A B K : ℝ) {v w : ℝ × ℝ} (h : aff A B K v ≠ aff A B K w) : aff A B K (crs A B K v w) = 0 := by
  have hd : (A * w.1 + B * w.2 - K) - (A * v.1 + B * v.2 - K) ≠ 0 := by
    intro h0; apply h; simp only [aff]; linarith
  simp only [crs, aff] at hd ⊢
  field_simp
  ring

theorem crs_zero (A B K : ℝ) {v w : ℝ × ℝ} (h0 : aff A B K v = 0) (hw : aff A B K w ≠ 0) :
    crs A B K v w = v := by
  simp only [crs, h0, zero_mul, sub_zero]
  exact Prod.ext (by dsimp only; field_simp) (by dsimp only; field_simp)

/-- The crossing map is convex in its first argument, on points below the second. -/
theorem crs_combo1 (A B K : ℝ) {a1 a2 b : ℝ × ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1)
    (h1 : aff A B K a1 < aff A B K b) (h2 : aff A B K a2 < aff A B K b) {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (m1 : crs A B K a1 b ∈ C) (m2 : crs A B K a2 b ∈ C) : crs A B K (α • a1 + β • a2) b ∈ C := by
  have d1 : 0 < aff A B K b - aff A B K a1 := by linarith
  have d2 : 0 < aff A B K b - aff A B K a2 := by linarith
  have hD : 0 < α * (aff A B K b - aff A B K a1) + β * (aff A B K b - aff A B K a2) := by
    rcases hα.eq_or_lt with h | h
    · subst h
      have : β = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_pos h d1, mul_nonneg hβ d2.le]
  have e : aff A B K (α • a1 + β • a2) = α * aff A B K a1 + β * aff A B K a2 := aff_combo A B K hab
  have hden : aff A B K b - (α * aff A B K a1 + β * aff A B K a2) =
      α * (aff A B K b - aff A B K a1) + β * (aff A B K b - aff A B K a2) := by
    linear_combination (-(aff A B K b)) * hab
  have key : crs A B K (α • a1 + β • a2) b =
      (α * (aff A B K b - aff A B K a1) /
          (α * (aff A B K b - aff A B K a1) + β * (aff A B K b - aff A B K a2))) • crs A B K a1 b +
      (β * (aff A B K b - aff A B K a2) /
          (α * (aff A B K b - aff A B K a1) + β * (aff A B K b - aff A B K a2))) • crs A B K a2 b := by
    simp only [crs, e, hden]
    generalize aff A B K a1 = f1 at d1 hD ⊢
    generalize aff A B K a2 = f2 at d2 hD ⊢
    generalize aff A B K b = fb at d1 d2 hD ⊢
    have n1 := d1.ne'; have n2 := d2.ne'; have nD := hD.ne'
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      field_simp <;> ring
  rw [key]
  exact hC m1 m2 (div_nonneg (mul_nonneg hα d1.le) hD.le) (div_nonneg (mul_nonneg hβ d2.le) hD.le)
    (by field_simp)

/-- The crossing map is convex in its second argument, on points above the first. -/
theorem crs_combo2 (A B K : ℝ) {a b1 b2 : ℝ × ℝ} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hab : α + β = 1)
    (h1 : aff A B K a < aff A B K b1) (h2 : aff A B K a < aff A B K b2) {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (m1 : crs A B K a b1 ∈ C) (m2 : crs A B K a b2 ∈ C) : crs A B K a (α • b1 + β • b2) ∈ C := by
  have d1 : 0 < aff A B K b1 - aff A B K a := by linarith
  have d2 : 0 < aff A B K b2 - aff A B K a := by linarith
  have hD : 0 < α * (aff A B K b1 - aff A B K a) + β * (aff A B K b2 - aff A B K a) := by
    rcases hα.eq_or_lt with h | h
    · subst h
      have : β = 1 := by linarith
      subst this; linarith
    · nlinarith [mul_pos h d1, mul_nonneg hβ d2.le]
  have e : aff A B K (α • b1 + β • b2) = α * aff A B K b1 + β * aff A B K b2 := aff_combo A B K hab
  have hden : α * aff A B K b1 + β * aff A B K b2 - aff A B K a =
      α * (aff A B K b1 - aff A B K a) + β * (aff A B K b2 - aff A B K a) := by
    linear_combination (aff A B K a) * hab
  have key : crs A B K a (α • b1 + β • b2) =
      (α * (aff A B K b1 - aff A B K a) /
          (α * (aff A B K b1 - aff A B K a) + β * (aff A B K b2 - aff A B K a))) • crs A B K a b1 +
      (β * (aff A B K b2 - aff A B K a) /
          (α * (aff A B K b1 - aff A B K a) + β * (aff A B K b2 - aff A B K a))) • crs A B K a b2 := by
    simp only [crs, e, hden]
    generalize aff A B K b1 = f1 at d1 hD ⊢
    generalize aff A B K b2 = f2 at d2 hD ⊢
    generalize aff A B K a = fa at d1 d2 hD ⊢
    have n1 := d1.ne'; have n2 := d2.ne'; have nD := hD.ne'
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
      field_simp <;> ring
  rw [key]
  exact hC m1 m2 (div_nonneg (mul_nonneg hα d1.le) hD.le) (div_nonneg (mul_nonneg hβ d2.le) hD.le)
    (by field_simp)

/-- **The cut lemma.** Let `C` be convex, holding every point of `s` where `aff ≤ 0` and the crossing point of every
pair of points of `s` with `aff < 0` and `aff > 0`. Then `C` holds every point of the hull of `s` where `aff ≤ 0`.

Proof: with `K` the points where `aff ≤ 0` and `P` the others, the crossing map is convex in each argument
(`crs_combo1`, `crs_combo2`), so `C` holds the crossing point of every `k ∈ conv K` and `p ∈ conv P`. A point of
`conv (K ∪ P)` lies on a segment from such a `k` to such a `p`, and where `aff ≤ 0` it lies on the segment from `k`
to their crossing point. -/
theorem cut_mem {A B K : ℝ} {s C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (hK : ∀ v ∈ s, aff A B K v ≤ 0 → v ∈ C)
    (hX : ∀ v ∈ s, ∀ w ∈ s, aff A B K v < 0 → 0 < aff A B K w → crs A B K v w ∈ C)
    {x : ℝ × ℝ} (hx : x ∈ convexHull ℝ s) (hfx : aff A B K x ≤ 0) : x ∈ C := by
  set Ks := {v | v ∈ s ∧ aff A B K v ≤ 0} with hKs
  set Ps := {v | v ∈ s ∧ 0 < aff A B K v} with hPs
  have hs : s = Ks ∪ Ps := by
    ext v
    simp only [hKs, hPs, mem_union, mem_ofPred_eq]
    constructor
    · intro hv
      by_cases h : aff A B K v ≤ 0
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, lt_of_not_ge h⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hKC : convexHull ℝ Ks ⊆ C := convexHull_min (fun v hv => hK v hv.1 hv.2) hC
  have hKle : convexHull ℝ Ks ⊆ {x | aff A B K x ≤ 0} :=
    convexHull_min (fun v hv => hv.2) (convex_aff_le A B K)
  have hPpos : convexHull ℝ Ps ⊆ {x | 0 < aff A B K x} :=
    convexHull_min (fun v hv => hv.2) (convex_aff_pos A B K)
  have step2 : ∀ p ∈ Ps, ∀ k ∈ convexHull ℝ Ks, crs A B K k p ∈ C := by
    intro p hp
    have hG : Convex ℝ {k | aff A B K k < aff A B K p ∧ crs A B K k p ∈ C} := by
      intro a1 h1 a2 h2 α β hα hβ hab
      refine ⟨?_, crs_combo1 A B K hα hβ hab h1.1 h2.1 hC h1.2 h2.2⟩
      rw [aff_combo A B K hab]
      have e : α * aff A B K a1 + β * aff A B K a2 - aff A B K p =
          α * (aff A B K a1 - aff A B K p) + β * (aff A B K a2 - aff A B K p) := by
        linear_combination (aff A B K p) * hab
      have := h1.1; have := h2.1
      rcases hα.eq_or_lt with h | h
      · subst h
        have : β = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_pos h (sub_pos.mpr h1.1), mul_nonneg hβ (sub_pos.mpr h2.1).le]
    have hsub : Ks ⊆ {k | aff A B K k < aff A B K p ∧ crs A B K k p ∈ C} := by
      intro v hv
      refine ⟨lt_of_le_of_lt hv.2 hp.2, ?_⟩
      rcases hv.2.lt_or_eq with hlt | heq
      · exact hX v hv.1 p hp.1 hlt hp.2
      · rw [crs_zero A B K heq hp.2.ne']
        exact hK v hv.1 hv.2
    exact fun k hk => (convexHull_min hsub hG hk).2
  have step3 : ∀ k ∈ convexHull ℝ Ks, ∀ p ∈ convexHull ℝ Ps, crs A B K k p ∈ C := by
    intro k hk
    have hG : Convex ℝ {p | aff A B K k < aff A B K p ∧ crs A B K k p ∈ C} := by
      intro b1 h1 b2 h2 α β hα hβ hab
      refine ⟨?_, crs_combo2 A B K hα hβ hab h1.1 h2.1 hC h1.2 h2.2⟩
      rw [aff_combo A B K hab]
      have e : α * aff A B K b1 + β * aff A B K b2 - aff A B K k =
          α * (aff A B K b1 - aff A B K k) + β * (aff A B K b2 - aff A B K k) := by
        linear_combination (aff A B K k) * hab
      have := h1.1; have := h2.1
      rcases hα.eq_or_lt with h | h
      · subst h
        have : β = 1 := by linarith
        subst this; linarith
      · nlinarith [mul_pos h (sub_pos.mpr h1.1), mul_nonneg hβ (sub_pos.mpr h2.1).le]
    have hsub : Ps ⊆ {p | aff A B K k < aff A B K p ∧ crs A B K k p ∈ C} :=
      fun p hp => ⟨lt_of_le_of_lt (hKle hk) hp.2, step2 p hp k hk⟩
    exact fun p hp => (convexHull_min hsub hG hp).2
  rw [hs] at hx
  rcases Ks.eq_empty_or_nonempty with hKe | hKn
  · rw [hKe, empty_union] at hx
    exact absurd hfx (not_le.mpr (hPpos hx))
  rcases Ps.eq_empty_or_nonempty with hPe | hPn
  · rw [hPe, union_empty] at hx
    exact hKC hx
  rw [convexHull_union hKn hPn, mem_convexJoin] at hx
  obtain ⟨k, hk, p, hp, a, b, ha, hb, hab, rfl⟩ := hx
  have hk0 := hKle hk
  have hp0 := hPpos hp
  simp only [mem_ofPred_eq] at hk0 hp0
  have ha' : a = 1 - b := by linarith
  subst ha'
  rw [aff_combo A B K hab] at hfx
  have hfx' : b * (aff A B K p - aff A B K k) ≤ -aff A B K k := by linarith [hfx]
  rcases hk0.lt_or_eq with hlt | heq
  · have hq := step3 k hk p hp
    have hpk : 0 < aff A B K p - aff A B K k := by linarith
    have hs0 : 0 ≤ b * (aff A B K p - aff A B K k) / (-aff A B K k) :=
      div_nonneg (mul_nonneg hb hpk.le) (by linarith)
    have hs1 : b * (aff A B K p - aff A B K k) / (-aff A B K k) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hfx'
    have key : (1 - b) • k + b • p =
        (1 - b * (aff A B K p - aff A B K k) / (-aff A B K k)) • k +
          (b * (aff A B K p - aff A B K k) / (-aff A B K k)) • crs A B K k p := by
      simp only [crs]
      generalize aff A B K k = fk at hlt hpk ⊢
      generalize aff A B K p = fp at hpk ⊢
      have n1 : fk ≠ 0 := hlt.ne
      have n2 : fp - fk ≠ 0 := hpk.ne'
      have n3 : -fk ≠ 0 := neg_ne_zero.mpr n1
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;>
        field_simp <;> ring
    rw [key]
    exact hC (hKC hk) hq (by linarith) hs0 (by ring)
  · have hb0 : b = 0 := by
      rw [heq] at hfx'
      nlinarith [mul_nonneg hb hp0.le]
    subst hb0
    simpa using hKC hk

/-! ## Points on a line, and the corners of a rational point -/

/-- The position along the line `A x + B y = K`. -/
def tR (A B : ℝ) (x : ℝ × ℝ) : ℝ := -B * x.1 + A * x.2

/-- Three points on one line, the middle one between the others in position, lie on a segment. -/
theorem mem_segment_of_line {A B K : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) {l c u : ℝ × ℝ} (hl : aff A B K l = 0)
    (hc : aff A B K c = 0) (hu : aff A B K u = 0) (h1 : tR A B l ≤ tR A B c) (h2 : tR A B c ≤ tR A B u) :
    c ∈ segment ℝ l u := by
  have hr : A ^ 2 + B ^ 2 ≠ 0 := by
    rcases hAB with h | h
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
  have e1 : ∀ x : ℝ × ℝ, aff A B K x = 0 → (A ^ 2 + B ^ 2) * x.1 = A * K - B * tR A B x := by
    intro x hx; simp only [aff] at hx; simp only [tR]; linear_combination A * hx
  have e2 : ∀ x : ℝ × ℝ, aff A B K x = 0 → (A ^ 2 + B ^ 2) * x.2 = B * K + A * tR A B x := by
    intro x hx; simp only [aff] at hx; simp only [tR]; linear_combination B * hx
  rcases h1.lt_or_eq with hlt | heq
  · rcases h2.lt_or_eq with hlt2 | heq2
    · set lam := (tR A B c - tR A B l) / (tR A B u - tR A B l) with hlam
      have hd : tR A B u - tR A B l ≠ 0 := by linarith
      have hl1 : lam * (tR A B u - tR A B l) = tR A B c - tR A B l := by
        rw [hlam]; field_simp
      refine ⟨1 - lam, lam, ?_, ?_, by ring, ?_⟩
      · rw [sub_nonneg, hlam, div_le_one (by linarith)]; linarith
      · rw [hlam]; exact div_nonneg (by linarith) (by linarith)
      · ext
        · apply mul_left_cancel₀ hr
          simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          linear_combination (1 - lam) * e1 l hl + lam * e1 u hu - e1 c hc - B * hl1
        · apply mul_left_cancel₀ hr
          simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          linear_combination (1 - lam) * e2 l hl + lam * e2 u hu - e2 c hc + A * hl1
    · have : c = u := by
        ext
        · exact mul_left_cancel₀ hr (by rw [e1 c hc, e1 u hu, heq2])
        · exact mul_left_cancel₀ hr (by rw [e2 c hc, e2 u hu, heq2])
      rw [this]; exact right_mem_segment ℝ l u
  · have : c = l := by
      ext
      · exact mul_left_cancel₀ hr (by rw [e1 c hc, e1 l hl, heq])
      · exact mul_left_cancel₀ hr (by rw [e2 c hc, e2 l hl, heq])
    rw [this]; exact left_mem_segment ℝ l u

theorem interval_combo {x lo hi : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ x = a * lo + b * hi := by
  rcases h1.lt_or_eq with h | h
  · have hd : 0 < hi - lo := by linarith
    refine ⟨(hi - x) / (hi - lo), (x - lo) / (hi - lo), div_nonneg (by linarith) hd.le,
      div_nonneg (by linarith) hd.le, by field_simp; ring, ?_⟩
    field_simp; ring
  · exact ⟨1, 0, by norm_num, le_refl _, by norm_num, by rw [h]; ring⟩

/-! ## Integer points, polygons and half-planes -/

/-- An integer point as a real one. -/
def iR (v : ℤ × ℤ) : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))

/-- The vertices of a polygon, as real points. -/
def Poly.pts (P : Poly) : Set (ℝ × ℝ) := {x | ∃ v ∈ P, x = iR v}

theorem Poly.region_eq (P : Poly) : P.region = convexHull ℝ P.pts := rfl

theorem Poly.iR_mem_region {P : Poly} {v : ℤ × ℤ} (hv : v ∈ P) : iR v ∈ P.region :=
  subset_convexHull ℝ _ ⟨v, hv, rfl⟩

theorem Poly.region_mono {P Q : Poly} (h : ∀ v ∈ P, v ∈ Q) : P.region ⊆ Q.region :=
  convexHull_mono (fun _ ⟨v, hv, hx⟩ => ⟨v, h v hv, hx⟩)

theorem Poly.region_sub {P Q : Poly} (h : ∀ v ∈ P, iR v ∈ Q.region) : P.region ⊆ Q.region :=
  convexHull_min (fun _ ⟨v, hv, hx⟩ => hx ▸ h v hv) (convex_convexHull ℝ _)

theorem Poly.region_nil : Poly.region [] = ∅ := by
  simp [Poly.region]

theorem Poly.ne_nil_of_mem {L : Poly} {x : ℝ × ℝ} (hx : x ∈ L.region) : L ≠ [] := by
  rintro rfl; rw [Poly.region_nil] at hx; exact hx

/-- The value of a half-plane's function at an integer point; the half-plane holds there when it is `≤ 0`. -/
def HP.ev (h : HP) (v : ℤ × ℤ) : ℤ := h.a * v.1 + h.b * v.2 - h.k

theorem aff_iR (h : HP) (v : ℤ × ℤ) : aff h.a h.b h.k (iR v) = (h.ev v : ℝ) := by
  simp only [aff, iR, HP.ev]; push_cast; ring

theorem HP.holds_iff (h : HP) (x : ℝ × ℝ) : h.Holds x ↔ aff h.a h.b h.k x ≤ 0 := by
  simp only [HP.Holds, aff]; constructor <;> intro <;> linarith

/-- The four integer corners around a rational point. -/
def corners (q : ℚ × ℚ) : Poly := [(⌊q.1⌋, ⌊q.2⌋), (⌈q.1⌉, ⌊q.2⌋), (⌊q.1⌋, ⌈q.2⌉), (⌈q.1⌉, ⌈q.2⌉)]

/-- A rational point lies in the hull of its four integer corners. -/
theorem toR_mem_corners (q : ℚ × ℚ) : toR q ∈ (corners q).region := by
  have fx : ((⌊q.1⌋ : ℤ) : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast Int.floor_le q.1
  have cx : (q.1 : ℝ) ≤ ((⌈q.1⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil q.1
  have fy : ((⌊q.2⌋ : ℤ) : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast Int.floor_le q.2
  have cy : (q.2 : ℝ) ≤ ((⌈q.2⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil q.2
  obtain ⟨a, b, ha, hb, hab, hx⟩ := interval_combo fx cx
  obtain ⟨c, d, hc, hd, hcd, hy⟩ := interval_combo fy cy
  have H := convex_convexHull ℝ (corners q).pts
  have m : ∀ v ∈ corners q, iR v ∈ (corners q).region := fun v hv => Poly.iR_mem_region hv
  have P1 := H (m (⌊q.1⌋, ⌊q.2⌋) (by simp [corners])) (m (⌈q.1⌉, ⌊q.2⌋) (by simp [corners])) ha hb hab
  have P2 := H (m (⌊q.1⌋, ⌈q.2⌉) (by simp [corners])) (m (⌈q.1⌉, ⌈q.2⌉) (by simp [corners])) ha hb hab
  have P3 := H P1 P2 hc hd hcd
  have e : toR q = c • (a • iR (⌊q.1⌋, ⌊q.2⌋) + b • iR (⌈q.1⌉, ⌊q.2⌋)) +
      d • (a • iR (⌊q.1⌋, ⌈q.2⌉) + b • iR (⌈q.1⌉, ⌈q.2⌉)) := by
    refine Prod.ext ?_ ?_
    · show (q.1 : ℝ) = c * (a * (⌊q.1⌋ : ℝ) + b * (⌈q.1⌉ : ℝ)) + d * (a * (⌊q.1⌋ : ℝ) + b * (⌈q.1⌉ : ℝ))
      linear_combination hx - (a * (⌊q.1⌋ : ℝ) + b * (⌈q.1⌉ : ℝ)) * hcd
    · show (q.2 : ℝ) = c * (a * (⌊q.2⌋ : ℝ) + b * (⌊q.2⌋ : ℝ)) + d * (a * (⌈q.2⌉ : ℝ) + b * (⌈q.2⌉ : ℝ))
      linear_combination hy - (c * (⌊q.2⌋ : ℝ) + d * (⌈q.2⌉ : ℝ)) * hab
  rw [e]; exact P3

/-! ## G2: the cut by a half-plane, rounded outward -/

/-- The exact crossing point of the segment from `v` to `w` with the line of `h`. -/
def crossPt (h : HP) (v w : ℤ × ℤ) : ℚ × ℚ :=
  (((h.ev w * v.1 - h.ev v * w.1 : ℤ) : ℚ) / ((h.ev w - h.ev v : ℤ) : ℚ),
   ((h.ev w * v.2 - h.ev v * w.2 : ℤ) : ℚ) / ((h.ev w - h.ev v : ℤ) : ℚ))

theorem toR_crossPt (h : HP) (v w : ℤ × ℤ) : toR (crossPt h v w) = crs h.a h.b h.k (iR v) (iR w) := by
  simp only [toR, crossPt, crs, aff_iR]
  push_cast
  simp only [iR]

/-- The crossing points of all pairs of vertices on strictly opposite sides of `h`. -/
def crossings (P : Poly) (h : HP) : List (ℚ × ℚ) :=
  (P.filter fun v => h.ev v < 0).flatMap fun v => (P.filter fun w => 0 < h.ev w).map fun w => crossPt h v w

/-- The position along the line of `h`. -/
def tpar (h : HP) (q : ℚ × ℚ) : ℚ := -h.b * q.1 + h.a * q.2

/-- The points of the chord that the line of `h` cuts from the hull, among which are its two ends: the vertices on
the line and the crossing points. -/
def chordPts (P : Poly) (h : HP) : List (ℚ × ℚ) :=
  (P.filter fun v => h.ev v = 0).map (fun v => ((v.1 : ℚ), (v.2 : ℚ))) ++ crossings P h

def optCorners : Option (ℚ × ℚ) → Poly
  | some q => corners q
  | none => []

/-- **G2.** The cut of `P` by `h`, rounded outward: the vertices where `h` holds and, when some pair of vertices is
on strictly opposite sides, the integer corners of the two ends of the chord. -/
def cutPts (P : Poly) (h : HP) : Poly :=
  P.filter (fun v => h.ev v ≤ 0) ++
    if (crossings P h).isEmpty then [] else
      optCorners ((chordPts P h).argmax fun q => -tpar h q) ++ optCorners ((chordPts P h).argmax (tpar h))

theorem toR_intQ (v : ℤ × ℤ) : toR ((v.1 : ℚ), (v.2 : ℚ)) = iR v := by
  simp [toR, iR]

/-- **G2, sound.** The cut keeps every point of the region where the half-plane holds. -/
theorem cut_sound {P : Poly} {h : HP} {x : ℝ × ℝ} (hx : x ∈ P.region) (hh : h.Holds x) :
    x ∈ (cutPts P h).region := by
  rw [HP.holds_iff] at hh
  refine cut_mem (s := P.pts) (convex_convexHull ℝ _) ?_ ?_ hx hh
  · rintro _ ⟨v, hv, rfl⟩ hle
    rw [aff_iR] at hle
    have hle' : h.ev v ≤ 0 := by exact_mod_cast hle
    exact Poly.iR_mem_region (List.mem_append_left _ (List.mem_filter.mpr ⟨hv, by simpa using hle'⟩))
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hv0 hw0
    rw [aff_iR] at hv0 hw0
    have hv0' : h.ev v < 0 := by exact_mod_cast hv0
    have hw0' : 0 < h.ev w := by exact_mod_cast hw0
    have hc : crossPt h v w ∈ crossings P h :=
      List.mem_flatMap.mpr ⟨v, List.mem_filter.mpr ⟨hv, by simpa using hv0'⟩,
        List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hw0'⟩, rfl⟩⟩
    have hne : (crossings P h).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem hc
    have hcc : crossPt h v w ∈ chordPts P h := List.mem_append_right _ hc
    have hnil : chordPts P h ≠ [] := List.ne_nil_of_mem hcc
    obtain ⟨lo, hlo⟩ : ∃ lo, (chordPts P h).argmax (fun q => -tpar h q) = some lo :=
      Option.ne_none_iff_exists'.mp (by rw [Ne, List.argmax_eq_none]; exact hnil)
    obtain ⟨hi, hhi⟩ : ∃ hi, (chordPts P h).argmax (tpar h) = some hi :=
      Option.ne_none_iff_exists'.mp (by rw [Ne, List.argmax_eq_none]; exact hnil)
    have t1 : tpar h lo ≤ tpar h (crossPt h v w) := by
      have := List.le_of_mem_argmax hcc hlo; linarith
    have t2 : tpar h (crossPt h v w) ≤ tpar h hi := List.le_of_mem_argmax hcc hhi
    have hAB : (h.a : ℝ) ≠ 0 ∨ (h.b : ℝ) ≠ 0 := by
      by_contra hab
      push Not at hab
      have ha : h.a = 0 := by exact_mod_cast hab.1
      have hb : h.b = 0 := by exact_mod_cast hab.2
      simp only [HP.ev, ha, hb, zero_mul, zero_add] at hv0' hw0'
      linarith
    have online : ∀ q ∈ chordPts P h, aff h.a h.b h.k (toR q) = 0 := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
        have hu0 : h.ev u = 0 := by simpa using (List.mem_filter.mp hu).2
        rw [toR_intQ, aff_iR, hu0]; simp
      · obtain ⟨v', hv', hq'⟩ := List.mem_flatMap.mp hq
        obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hq'
        have a1 : h.ev v' < 0 := by simpa using (List.mem_filter.mp hv').2
        have a2 : 0 < h.ev w' := by simpa using (List.mem_filter.mp hw').2
        rw [toR_crossPt]
        apply aff_crs
        rw [aff_iR, aff_iR]
        intro e
        have : h.ev v' = h.ev w' := by exact_mod_cast e
        omega
    have tcast : ∀ q : ℚ × ℚ, tR h.a h.b (toR q) = (tpar h q : ℝ) := by
      intro q; simp only [tR, toR, tpar]; push_cast; ring
    have seg := mem_segment_of_line hAB (online lo (List.argmax_mem hlo)) (online _ hcc)
      (online hi (List.argmax_mem hhi)) (by rw [tcast, tcast]; exact_mod_cast t1)
      (by rw [tcast, tcast]; exact_mod_cast t2)
    have sub : ∀ q, (∀ u ∈ corners q, u ∈ cutPts P h) → toR q ∈ (cutPts P h).region :=
      fun q hq => Poly.region_mono hq (toR_mem_corners q)
    have hlo' : toR lo ∈ (cutPts P h).region := sub lo (fun u hu => by
      simp only [cutPts, hne, hlo, hhi, optCorners, Bool.false_eq_true, ite_false, List.mem_append]
      exact Or.inr (Or.inl hu))
    have hhi' : toR hi ∈ (cutPts P h).region := sub hi (fun u hu => by
      simp only [cutPts, hne, hlo, hhi, optCorners, Bool.false_eq_true, ite_false, List.mem_append]
      exact Or.inr (Or.inr hu))
    rw [← toR_crossPt]
    exact (convex_convexHull ℝ _).segment_subset hlo' hhi' seg

/-! ## G3: removing an open convex set -/

/-- Every half-plane of `F` holds strictly at `x`: `x ∈ Open(F)`. -/
def OpenR (F : List HP) (x : ℝ × ℝ) : Prop := ∀ η ∈ F, (η.a : ℝ) * x.1 + η.b * x.2 < η.k

/-- An integer point of `Open(F)`. -/
def inOpen (F : List HP) (v : ℤ × ℤ) : Bool := F.all fun η => decide (η.ev v < 0)

theorem convex_openR (F : List HP) : Convex ℝ {x | OpenR F x} := by
  intro x hx y hy a b ha hb hab η hη
  have h1 := hx η hη
  have h2 := hy η hη
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e : (η.a : ℝ) * (a * x.1 + b * y.1) + η.b * (a * x.2 + b * y.2) - η.k =
      a * ((η.a : ℝ) * x.1 + η.b * x.2 - η.k) + b * ((η.a : ℝ) * y.1 + η.b * y.2 - η.k) := by
    linear_combination (η.k : ℝ) * hab
  rcases ha.eq_or_lt with h | h
  · subst h
    have : b = 1 := by linarith
    subst this; linarith
  · nlinarith [mul_pos h (sub_pos.mpr h1), mul_nonneg hb (sub_pos.mpr h2).le]

theorem openR_iR {F : List HP} {v : ℤ × ℤ} (h : inOpen F v = true) : OpenR F (iR v) := by
  intro η hη
  have := of_decide_eq_true (List.all_eq_true.mp h η hη)
  simp only [HP.ev] at this
  simp only [iR]
  exact_mod_cast (by linarith : η.a * v.1 + η.b * v.2 < η.k)

/-- **G3.** Remove `Open(F)` from `P`, rounding outward: keep `P` when no vertex is in `Open(F)`, return the empty
polygon when every vertex is, and otherwise take the cuts of `P` by the reverses of the half-planes of `F`. -/
def removeOpen (P : Poly) (F : List HP) : Poly :=
  if P.all (fun v => !inOpen F v) then P
  else if P.all (inOpen F) then []
  else F.flatMap fun η => cutPts P η.neg

/-- **G3, sound.** Removing `Open(F)` keeps every point of the region outside `Open(F)`. -/
theorem removeOpen_sound {P : Poly} {F : List HP} {x : ℝ × ℝ} (hx : x ∈ P.region) (ho : ¬ OpenR F x) :
    x ∈ (removeOpen P F).region := by
  unfold removeOpen
  split_ifs with h1 h2
  · exact hx
  · exfalso
    apply ho
    have hsub : P.pts ⊆ {x | OpenR F x} := by
      rintro _ ⟨v, hv, rfl⟩
      exact openR_iR (List.all_eq_true.mp h2 v hv)
    exact convexHull_min hsub (convex_openR F) hx
  · simp only [OpenR, not_forall, not_lt] at ho
    obtain ⟨η, hη, hle⟩ := ho
    have hh : η.neg.Holds x := by
      simp only [HP.Holds, HP.neg]; push_cast; linarith
    have := cut_sound hx hh
    exact Poly.region_mono (fun u hu => List.mem_flatMap.mpr ⟨η, hη, hu⟩) this

/-! ## G4, the direction used: inner side of every edge of a fan-ordered polygon -/

/-- A real point on the inner side of every edge of a fan-ordered polygon lies in its region. -/
theorem regionOfEdges {Q : Poly} (hf : fanQ Q.toQ = true) {p : ℝ × ℝ}
    (he : ∀ ab ∈ closedPairs Q.toQ, 0 ≤ crossR (toR ab.1) (toR ab.2) p) : p ∈ Q.region :=
  mem_hull_of_fanQ (S := Q.pts) (fun _ hv => Poly.toR_mem hv) hf he

/-- A rational point is in the region of `Q`: `Q` is fan-ordered and the point is on the inner side of every edge. -/
def memPoly (Q : Poly) (p : ℚ × ℚ) : Bool :=
  fanQ Q.toQ && (closedPairs Q.toQ).all fun ab => decide (0 ≤ crossQ ab.1 ab.2 p)

theorem memPoly_sound {Q : Poly} {p : ℚ × ℚ} (h : memPoly Q p = true) : toR p ∈ Q.region := by
  simp only [memPoly, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine regionOfEdges h.1 (fun ab hab => ?_)
  rw [crossR_toR]; exact_mod_cast h.2 ab hab

/-! ## The least and greatest `n·v` over the vertices -/

/-- The dot product of two integer vectors. -/
def dotI (n v : ℤ × ℤ) : ℤ := n.1 * v.1 + n.2 * v.2

/-- The dot product of an integer vector with a real point. -/
def dotIR (n : ℤ × ℤ) (x : ℝ × ℝ) : ℝ := n.1 * x.1 + n.2 * x.2

theorem dotIR_iR (n v : ℤ × ℤ) : dotIR n (iR v) = (dotI n v : ℝ) := by
  simp only [dotIR, iR, dotI]; push_cast; ring

theorem foldl_min_spec (g : ℤ × ℤ → ℤ) :
    ∀ (l : List (ℤ × ℤ)) (a : ℤ), l.foldl (fun m w => min m (g w)) a ≤ a ∧
      (∀ w ∈ l, l.foldl (fun m w => min m (g w)) a ≤ g w) ∧
      (l.foldl (fun m w => min m (g w)) a = a ∨ ∃ w ∈ l, l.foldl (fun m w => min m (g w)) a = g w)
  | [], a => by simp
  | w :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec g l (min a (g w))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    refine ⟨h1.trans (min_le_left _ _), ⟨h1.trans (min_le_right _ _), h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · rcases min_choice a (g w) with e | e
      · exact Or.inl (h3.trans e)
      · exact Or.inr (Or.inl (h3.trans e))
    · exact Or.inr (Or.inr h3)

theorem foldl_max_spec (g : ℤ × ℤ → ℤ) :
    ∀ (l : List (ℤ × ℤ)) (a : ℤ), a ≤ l.foldl (fun m w => max m (g w)) a ∧
      (∀ w ∈ l, g w ≤ l.foldl (fun m w => max m (g w)) a) ∧
      (l.foldl (fun m w => max m (g w)) a = a ∨ ∃ w ∈ l, l.foldl (fun m w => max m (g w)) a = g w)
  | [], a => by simp
  | w :: l, a => by
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec g l (max a (g w))
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp]
    refine ⟨(le_max_left _ _).trans h1, ⟨(le_max_right _ _).trans h1, h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · rcases max_choice a (g w) with e | e
      · exact Or.inl (h3.trans e)
      · exact Or.inr (Or.inl (h3.trans e))
    · exact Or.inr (Or.inr h3)

/-- The least `n·v` over the vertices (`none` for the empty polygon). -/
def minDot (P : Poly) (n : ℤ × ℤ) : Option ℤ :=
  match P with
  | [] => none
  | v :: rest => some (rest.foldl (fun m w => min m (dotI n w)) (dotI n v))

/-- The greatest `n·v` over the vertices (`none` for the empty polygon). -/
def maxDot (P : Poly) (n : ℤ × ℤ) : Option ℤ :=
  match P with
  | [] => none
  | v :: rest => some (rest.foldl (fun m w => max m (dotI n w)) (dotI n v))

theorem minDot_spec {P : Poly} {n : ℤ × ℤ} {m : ℤ} (h : minDot P n = some m) :
    (∀ v ∈ P, m ≤ dotI n v) ∧ ∃ v ∈ P, dotI n v = m := by
  match P, h with
  | v :: rest, h =>
    simp only [minDot, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2, h3⟩ := foldl_min_spec (dotI n) rest (dotI n v)
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact h1
      · exact h2 u hu
    · rcases h3 with h3 | ⟨w, hw, e⟩
      · exact ⟨v, List.mem_cons_self .., h3.symm⟩
      · exact ⟨w, List.mem_cons_of_mem _ hw, e.symm⟩

theorem maxDot_spec {P : Poly} {n : ℤ × ℤ} {m : ℤ} (h : maxDot P n = some m) :
    (∀ v ∈ P, dotI n v ≤ m) ∧ ∃ v ∈ P, dotI n v = m := by
  match P, h with
  | v :: rest, h =>
    simp only [maxDot, Option.some.injEq] at h
    subst h
    obtain ⟨h1, h2, h3⟩ := foldl_max_spec (dotI n) rest (dotI n v)
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact h1
      · exact h2 u hu
    · rcases h3 with h3 | ⟨w, hw, e⟩
      · exact ⟨v, List.mem_cons_self .., h3.symm⟩
      · exact ⟨w, List.mem_cons_of_mem _ hw, e.symm⟩

/-- The least vertex value bounds the region from below. -/
theorem minDot_le {P : Poly} {n : ℤ × ℤ} {m : ℤ} (h : minDot P n = some m) {x : ℝ × ℝ} (hx : x ∈ P.region) :
    (m : ℝ) ≤ dotIR n x := by
  have hc : Convex ℝ {y : ℝ × ℝ | (m : ℝ) ≤ dotIR n y} := by
    intro y hy z hz a b ha hb hab
    simp only [mem_ofPred_eq, dotIR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hy hz ⊢
    have e : (n.1 : ℝ) * (a * y.1 + b * z.1) + n.2 * (a * y.2 + b * z.2) =
        a * (n.1 * y.1 + n.2 * y.2) + b * (n.1 * z.1 + n.2 * z.2) := by ring
    rw [e]
    have h3 : a * (m : ℝ) + b * m = m := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hy), mul_nonneg hb (sub_nonneg.mpr hz)]
  have hsub : P.pts ⊆ {y : ℝ × ℝ | (m : ℝ) ≤ dotIR n y} := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_ofPred_eq, dotIR_iR]; exact_mod_cast (minDot_spec h).1 v hv
  exact convexHull_min hsub hc hx

/-- The greatest vertex value bounds the region from above. -/
theorem le_maxDot {P : Poly} {n : ℤ × ℤ} {m : ℤ} (h : maxDot P n = some m) {x : ℝ × ℝ} (hx : x ∈ P.region) :
    dotIR n x ≤ (m : ℝ) := by
  have hc : Convex ℝ {y : ℝ × ℝ | dotIR n y ≤ (m : ℝ)} := by
    intro y hy z hz a b ha hb hab
    simp only [mem_ofPred_eq, dotIR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hy hz ⊢
    have e : (n.1 : ℝ) * (a * y.1 + b * z.1) + n.2 * (a * y.2 + b * z.2) =
        a * (n.1 * y.1 + n.2 * y.2) + b * (n.1 * z.1 + n.2 * z.2) := by ring
    rw [e]
    have h3 : a * (m : ℝ) + b * m = m := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hy), mul_nonneg hb (sub_nonneg.mpr hz)]
  have hsub : P.pts ⊆ {y : ℝ × ℝ | dotIR n y ≤ (m : ℝ)} := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_ofPred_eq, dotIR_iR]; exact_mod_cast (maxDot_spec h).1 v hv
  exact convexHull_min hsub hc hx

end S31Engine
