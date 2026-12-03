import S31Engine

/-!
# The table's rows are valid (Part 2, first half)

Part 2 of the trusted-engine variant (`S31_LEAN_PLAN.md` §10) proves the table builder's obligations stated in
`S31Engine`. This file proves `RowsValid` for any table that passes the computable check `rowsOK`.

**Method.** A first-quadrant unit frame `(c, s)` is `((1 − t²)/(1 + t²), 2t/(1 + t²))` with `t = s/(1 + c)`, and bin
`k` of `N` is `t ∈ [k/N, (k+1)/N]`. Multiplied by `1 + t²`, each condition a row must meet becomes a quadratic in `t`
that must be nonnegative on the bin. `quad_nonneg` decides that from the two endpoints and the vertex, and
`quadOK` is its exact integer form. The conditions are:
* a core vertex `v` lies in the origin square of side `D`: `|v·f| ≤ D/2` and `|v·f⊥| ≤ D/2`, four quadratics;
* an axis half-plane `n·x ≤ k` holds on the square: `D (|n·f| + |n·f⊥|) ≤ 2k`, one quadratic per sign pair.

Nothing here is used by `build.sh`, `check.py` or the receipt yet.
-/

namespace S31Engine

/-! ## Frames as rational functions of `t = tan(θ/2)` -/

theorem frame_param {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) :
    c * (1 + (s / (1 + c)) ^ 2) = 1 - (s / (1 + c)) ^ 2 ∧
      s * (1 + (s / (1 + c)) ^ 2) = 2 * (s / (1 + c)) := by
  have h1 : (1 + c) ≠ 0 := by linarith
  have ht2 : (s / (1 + c)) ^ 2 = (1 - c) / (1 + c) := by
    rw [div_pow, div_eq_div_iff (pow_ne_zero 2 h1) h1]
    linear_combination (1 + c) * hcs
  rw [ht2]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- `0 ≤ x` from `0 ≤ x * y` with `y > 0`. -/
theorem nonneg_of_mul_pos {x y : ℝ} (hy : 0 < y) (h : 0 ≤ x * y) : 0 ≤ x :=
  (mul_nonneg_iff_of_pos_right hy).1 h

theorem InBin.param {N k : ℕ} {c s : ℝ} (h : InBin N k c s) :
    c * (1 + (s / (1 + c)) ^ 2) = 1 - (s / (1 + c)) ^ 2 ∧
      s * (1 + (s / (1 + c)) ^ 2) = 2 * (s / (1 + c)) :=
  frame_param h.1 h.2.1

/-! ## A quadratic that is nonnegative at both ends of an interval -/

theorem quad_nonneg_concave {A B C t0 t1 t : ℝ} (hA : A ≤ 0) (h0 : 0 ≤ A * t0 ^ 2 + B * t0 + C)
    (h1 : 0 ≤ A * t1 ^ 2 + B * t1 + C) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) : 0 ≤ A * t ^ 2 + B * t + C := by
  rcases eq_or_lt_of_le (ht0.trans ht1) with he | hlt
  · have : t = t0 := le_antisymm (he ▸ ht1) ht0
    rw [this]; exact h0
  · have e : (t1 - t0) * (A * t ^ 2 + B * t + C) =
        (t1 - t) * (A * t0 ^ 2 + B * t0 + C) + (t - t0) * (A * t1 ^ 2 + B * t1 + C) +
          (-A) * (t - t0) * (t1 - t) * (t1 - t0) := by ring
    have key : 0 ≤ (t1 - t0) * (A * t ^ 2 + B * t + C) := by
      rw [e]
      have a1 : 0 ≤ t1 - t := by linarith
      have a2 : 0 ≤ t - t0 := by linarith
      have a3 : 0 ≤ t1 - t0 := by linarith
      have a4 : 0 ≤ -A := by linarith
      have := mul_nonneg (mul_nonneg (mul_nonneg a4 a2) a1) a3
      have := mul_nonneg a1 h0
      have := mul_nonneg a2 h1
      linarith
    exact (mul_nonneg_iff_of_pos_left (by linarith)).1 key

/-- A quadratic is nonnegative on `[t0, t1]` if it is at both ends and it is concave, or its discriminant is
nonpositive, or its vertex lies outside the interval. -/
theorem quad_nonneg {A B C t0 t1 t : ℝ} (h0 : 0 ≤ A * t0 ^ 2 + B * t0 + C) (h1 : 0 ≤ A * t1 ^ 2 + B * t1 + C)
    (ht0 : t0 ≤ t) (ht1 : t ≤ t1)
    (hv : A ≤ 0 ∨ B ^ 2 ≤ 4 * A * C ∨ -B ≤ 2 * A * t0 ∨ 2 * A * t1 ≤ -B) : 0 ≤ A * t ^ 2 + B * t + C := by
  by_cases hA : A ≤ 0
  · exact quad_nonneg_concave hA h0 h1 ht0 ht1
  push Not at hA
  rcases hv with hv | hv | hv | hv
  · exact absurd hv (not_le.2 hA)
  · have : 0 ≤ 4 * A * (A * t ^ 2 + B * t + C) := by nlinarith [sq_nonneg (2 * A * t + B)]
    nlinarith
  · have : 0 ≤ (t - t0) * (A * (t + t0) + B) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith
  · have : 0 ≤ (t1 - t) * (-(A * (t + t1)) - B) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

/-- The exact integer test: `A u² + B u + C ≥ 0` for all `u ∈ [a0, a1]`. -/
def quadOK (A B C a0 a1 : ℤ) : Bool :=
  decide (0 ≤ A * a0 ^ 2 + B * a0 + C) && decide (0 ≤ A * a1 ^ 2 + B * a1 + C) &&
    (decide (A ≤ 0) || decide (B ^ 2 ≤ 4 * A * C) || decide (-B ≤ 2 * A * a0) || decide (2 * A * a1 ≤ -B))

theorem quadOK_sound {A B C a0 a1 : ℤ} (h : quadOK A B C a0 a1 = true) {u : ℝ} (hu0 : (a0 : ℝ) ≤ u)
    (hu1 : u ≤ a1) : 0 ≤ (A : ℝ) * u ^ 2 + B * u + C := by
  simp only [quadOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, hv⟩ := h
  refine quad_nonneg (t0 := a0) (t1 := a1) (by exact_mod_cast h0) (by exact_mod_cast h1) hu0 hu1 ?_
  rcases hv with ((hv | hv) | hv) | hv
  · exact Or.inl (by exact_mod_cast hv)
  · exact Or.inr (Or.inl (by exact_mod_cast hv))
  · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast hv)))
  · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast hv)))

/-- `quadOK` on the bin `[k, k+1]` of the scaled parameter `u = N t`, for the quadratic `A t² + B t + C`. -/
def binQuadOK (N k : ℕ) (A B C : ℤ) : Bool := quadOK A (B * N) (C * N ^ 2) k (k + 1)

theorem binQuadOK_sound {N k : ℕ} {A B C : ℤ} (hN : 0 < N) (h : binQuadOK N k A B C = true) {t : ℝ}
    (ht0 : (k : ℝ) / N ≤ t) (ht1 : t ≤ ((k : ℝ) + 1) / N) : 0 ≤ (A : ℝ) * t ^ 2 + B * t + C := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hu0 : ((k : ℤ) : ℝ) ≤ N * t := by
    rw [div_le_iff₀ hN'] at ht0; push_cast; linarith
  have hu1 : N * t ≤ (((k + 1 : ℕ) : ℤ) : ℝ) := by
    rw [le_div_iff₀ hN'] at ht1; push_cast; linarith
  have := quadOK_sound h hu0 hu1
  push_cast at this
  have e : (A : ℝ) * (N * t) ^ 2 + B * N * (N * t) + C * N ^ 2 = (N : ℝ) ^ 2 * (A * t ^ 2 + B * t + C) := by
    ring
  rw [e] at this
  exact (mul_nonneg_iff_of_pos_left (by positivity)).1 this

/-! ## Core vertices -/

/-- A core vertex `v` lies in the origin square of side `D` for every frame in bin `k` of `N`. -/
def vertexOK (D N k : ℕ) (v : ℤ × ℤ) : Bool :=
  binQuadOK N k (D + 2 * v.1) (-4 * v.2) (D - 2 * v.1) &&
  binQuadOK N k (D - 2 * v.1) (4 * v.2) (D + 2 * v.1) &&
  binQuadOK N k (D + 2 * v.2) (4 * v.1) (D - 2 * v.2) &&
  binQuadOK N k (D - 2 * v.2) (-4 * v.1) (D + 2 * v.2)

theorem InBin.t_bounds {N k : ℕ} {c s : ℝ} (h : InBin N k c s) :
    (k : ℝ) / N ≤ s / (1 + c) ∧ s / (1 + c) ≤ ((k : ℝ) + 1) / N :=
  ⟨h.2.2.2.1, h.2.2.2.2⟩

theorem vertexOK_sound {D N k : ℕ} {v : ℤ × ℤ} (hN : 0 < N) (h : vertexOK D N k v = true) {c s : ℝ}
    (hb : InBin N k c s) : ((v.1 : ℝ), (v.2 : ℝ)) ∈ Sq D 0 c s := by
  simp only [vertexOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := h
  obtain ⟨t0, t1⟩ := hb.t_bounds
  obtain ⟨pc, ps⟩ := hb.param
  set t := s / (1 + c)
  have r1 := binQuadOK_sound hN q1 t0 t1
  have r2 := binQuadOK_sound hN q2 t0 t1
  have r3 := binQuadOK_sound hN q3 t0 t1
  have r4 := binQuadOK_sound hN q4 t0 t1
  push_cast at r1 r2 r3 r4
  have hpos : 0 < 1 + t ^ 2 := by positivity
  simp only [Sq, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
  have a1 : 0 ≤ (D / 2 - ((v.1 : ℝ) * c + v.2 * s)) := nonneg_of_mul_pos hpos (by
    have e : (D / 2 - ((v.1 : ℝ) * c + v.2 * s)) * (1 + t ^ 2) =
        ((D + 2 * v.1) * t ^ 2 + -4 * v.2 * t + (D - 2 * v.1)) / 2 := by
      linear_combination (-(v.1 : ℝ)) * pc - (v.2 : ℝ) * ps
    rw [e]; linarith)
  have a2 : 0 ≤ ((v.1 : ℝ) * c + v.2 * s) + D / 2 := nonneg_of_mul_pos hpos (by
    have e : (((v.1 : ℝ) * c + v.2 * s) + D / 2) * (1 + t ^ 2) =
        ((D - 2 * v.1) * t ^ 2 + 4 * v.2 * t + (D + 2 * v.1)) / 2 := by
      linear_combination (v.1 : ℝ) * pc + (v.2 : ℝ) * ps
    rw [e]; linarith)
  have a3 : 0 ≤ (D / 2 - (-(v.1 : ℝ) * s + v.2 * c)) := nonneg_of_mul_pos hpos (by
    have e : (D / 2 - (-(v.1 : ℝ) * s + v.2 * c)) * (1 + t ^ 2) =
        ((D + 2 * v.2) * t ^ 2 + 4 * v.1 * t + (D - 2 * v.2)) / 2 := by
      linear_combination (v.1 : ℝ) * ps - (v.2 : ℝ) * pc
    rw [e]; linarith)
  have a4 : 0 ≤ (-(v.1 : ℝ) * s + v.2 * c) + D / 2 := nonneg_of_mul_pos hpos (by
    have e : ((-(v.1 : ℝ) * s + v.2 * c) + D / 2) * (1 + t ^ 2) =
        ((D - 2 * v.2) * t ^ 2 + -4 * v.1 * t + (D + 2 * v.2)) / 2 := by
      linear_combination (-(v.1 : ℝ)) * ps + (v.2 : ℝ) * pc
    rw [e]; linarith)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ## Axis half-planes -/

/-- The axis half-plane `n·x ≤ n.k` holds on the origin square of side `D` for every frame in bin `k` of `N`:
`D (σ₁ n·f + σ₂ n·f⊥) ≤ 2 n.k` for the four sign pairs. -/
def axisOK (D N k : ℕ) (n : HP) : Bool :=
  binQuadOK N k (2 * n.k + D * 1 * n.a + D * 1 * n.b) (-2 * D * 1 * n.b + 2 * D * 1 * n.a)
      (2 * n.k - D * 1 * n.a - D * 1 * n.b) &&
  binQuadOK N k (2 * n.k + D * 1 * n.a + D * (-1) * n.b) (-2 * D * 1 * n.b + 2 * D * (-1) * n.a)
      (2 * n.k - D * 1 * n.a - D * (-1) * n.b) &&
  binQuadOK N k (2 * n.k + D * (-1) * n.a + D * 1 * n.b) (-2 * D * (-1) * n.b + 2 * D * 1 * n.a)
      (2 * n.k - D * (-1) * n.a - D * 1 * n.b) &&
  binQuadOK N k (2 * n.k + D * (-1) * n.a + D * (-1) * n.b) (-2 * D * (-1) * n.b + 2 * D * (-1) * n.a)
      (2 * n.k - D * (-1) * n.a - D * (-1) * n.b)

theorem axisOK_sound {D N k : ℕ} {n : HP} (hN : 0 < N) (h : axisOK D N k n = true) {c s : ℝ}
    (hb : InBin N k c s) : ∀ x ∈ Sq D 0 c s, n.Holds x := by
  intro x hx
  simp only [axisOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := h
  obtain ⟨t0, t1⟩ := hb.t_bounds
  obtain ⟨pc, ps⟩ := hb.param
  have hcs := hb.1
  set t := s / (1 + c)
  have r1 := binQuadOK_sound hN q1 t0 t1
  have r2 := binQuadOK_sound hN q2 t0 t1
  have r3 := binQuadOK_sound hN q3 t0 t1
  have r4 := binQuadOK_sound hN q4 t0 t1
  push_cast at r1 r2 r3 r4
  have hpos : 0 < 1 + t ^ 2 := by positivity
  simp only [Sq, Set.mem_ofPred_eq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hx
  obtain ⟨hu, hw⟩ := hx
  have hnx : (n.a : ℝ) * x.1 + n.b * x.2 =
      (x.1 * c + x.2 * s) * ((n.a : ℝ) * c + n.b * s) + (-x.1 * s + x.2 * c) * ((n.b : ℝ) * c - n.a * s) := by
    linear_combination (-((n.a : ℝ) * x.1 + n.b * x.2)) * hcs
  have hα : (x.1 * c + x.2 * s) * ((n.a : ℝ) * c + n.b * s) ≤ D / 2 * |(n.a : ℝ) * c + n.b * s| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu (abs_nonneg _))
  have hβ : (-x.1 * s + x.2 * c) * ((n.b : ℝ) * c - n.a * s) ≤ D / 2 * |(n.b : ℝ) * c - n.a * s| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hw (abs_nonneg _))
  have k1 : 0 ≤ 2 * (n.k : ℝ) - D * (((n.a : ℝ) * c + n.b * s) + ((n.b : ℝ) * c - n.a * s)) :=
    nonneg_of_mul_pos hpos (by
      have e : (2 * (n.k : ℝ) - D * (((n.a : ℝ) * c + n.b * s) + ((n.b : ℝ) * c - n.a * s))) * (1 + t ^ 2) =
          (2 * n.k + D * 1 * n.a + D * 1 * n.b) * t ^ 2 + (-2 * D * 1 * n.b + 2 * D * 1 * n.a) * t +
            (2 * n.k - D * 1 * n.a - D * 1 * n.b) := by
        linear_combination (-(D : ℝ) * (n.a + n.b)) * pc + (-(D : ℝ) * (n.b - n.a)) * ps
      rw [e]; linarith)
  have k2 : 0 ≤ 2 * (n.k : ℝ) - D * (((n.a : ℝ) * c + n.b * s) - ((n.b : ℝ) * c - n.a * s)) :=
    nonneg_of_mul_pos hpos (by
      have e : (2 * (n.k : ℝ) - D * (((n.a : ℝ) * c + n.b * s) - ((n.b : ℝ) * c - n.a * s))) * (1 + t ^ 2) =
          (2 * n.k + D * 1 * n.a + D * (-1) * n.b) * t ^ 2 + (-2 * D * 1 * n.b + 2 * D * (-1) * n.a) * t +
            (2 * n.k - D * 1 * n.a - D * (-1) * n.b) := by
        linear_combination (-(D : ℝ) * (n.a - n.b)) * pc + (-(D : ℝ) * (n.b + n.a)) * ps
      rw [e]; linarith)
  have k3 : 0 ≤ 2 * (n.k : ℝ) - D * (-((n.a : ℝ) * c + n.b * s) + ((n.b : ℝ) * c - n.a * s)) :=
    nonneg_of_mul_pos hpos (by
      have e : (2 * (n.k : ℝ) - D * (-((n.a : ℝ) * c + n.b * s) + ((n.b : ℝ) * c - n.a * s))) * (1 + t ^ 2) =
          (2 * n.k + D * (-1) * n.a + D * 1 * n.b) * t ^ 2 + (-2 * D * (-1) * n.b + 2 * D * 1 * n.a) * t +
            (2 * n.k - D * (-1) * n.a - D * 1 * n.b) := by
        linear_combination (-(D : ℝ) * (-n.a + n.b)) * pc + (-(D : ℝ) * (-n.b - n.a)) * ps
      rw [e]; linarith)
  have k4 : 0 ≤ 2 * (n.k : ℝ) - D * (-((n.a : ℝ) * c + n.b * s) - ((n.b : ℝ) * c - n.a * s)) :=
    nonneg_of_mul_pos hpos (by
      have e : (2 * (n.k : ℝ) - D * (-((n.a : ℝ) * c + n.b * s) - ((n.b : ℝ) * c - n.a * s))) * (1 + t ^ 2) =
          (2 * n.k + D * (-1) * n.a + D * (-1) * n.b) * t ^ 2 + (-2 * D * (-1) * n.b + 2 * D * (-1) * n.a) * t +
            (2 * n.k - D * (-1) * n.a - D * (-1) * n.b) := by
        linear_combination (-(D : ℝ) * (-n.a - n.b)) * pc + (-(D : ℝ) * (-n.b + n.a)) * ps
      rw [e]; linarith)
  have key : (D : ℝ) * (|(n.a : ℝ) * c + n.b * s| + |(n.b : ℝ) * c - n.a * s|) ≤ 2 * n.k := by
    rcases abs_cases ((n.a : ℝ) * c + n.b * s) with ⟨ea, _⟩ | ⟨ea, _⟩ <;>
      rcases abs_cases ((n.b : ℝ) * c - n.a * s) with ⟨eb, _⟩ | ⟨eb, _⟩ <;>
      rw [ea, eb] <;> linarith
  show (n.a : ℝ) * x.1 + n.b * x.2 ≤ n.k
  rw [hnx]
  linarith

/-! ## The rows -/

/-- Every row of the table passes: its core vertices and its axes, for every bin `k < B`. -/
def rowsOK (T : Table) : Bool :=
  decide (0 < T.B) && (List.range T.B).all fun k =>
    (T.row k).core.all (vertexOK T.D T.B k) && (T.row k).axes.all (axisOK T.D T.B k)

/-- The closed square is convex. -/
theorem convex_Sq (D : ℝ) (p : ℝ × ℝ) (c s : ℝ) : Convex ℝ (Sq D p c s) := by
  intro x hx y hy a b ha hb hab
  simp only [Sq, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  have e1 : (a * x.1 + b * y.1 - p.1) * c + (a * x.2 + b * y.2 - p.2) * s =
      a * ((x.1 - p.1) * c + (x.2 - p.2) * s) + b * ((y.1 - p.1) * c + (y.2 - p.2) * s) := by
    linear_combination (p.1 * c + p.2 * s) * hab
  have e2 : -(a * x.1 + b * y.1 - p.1) * s + (a * x.2 + b * y.2 - p.2) * c =
      a * (-(x.1 - p.1) * s + (x.2 - p.2) * c) + b * (-(y.1 - p.1) * s + (y.2 - p.2) * c) := by
    linear_combination (p.2 * c - p.1 * s) * hab
  rw [e1, e2]
  constructor
  · calc _ ≤ |a * ((x.1 - p.1) * c + (x.2 - p.2) * s)| + |b * ((y.1 - p.1) * c + (y.2 - p.2) * s)| :=
          abs_add_le _ _
      _ ≤ a * (D / 2) + b * (D / 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          exact add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
      _ = D / 2 := by rw [← add_mul, hab, one_mul]
  · calc _ ≤ |a * (-(x.1 - p.1) * s + (x.2 - p.2) * c)| + |b * (-(y.1 - p.1) * s + (y.2 - p.2) * c)| :=
          abs_add_le _ _
      _ ≤ a * (D / 2) + b * (D / 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          exact add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
      _ = D / 2 := by rw [← add_mul, hab, one_mul]

/-- **The rows are valid** for every table that passes `rowsOK`. -/
theorem rowsValid_of_rowsOK {T : Table} (h : rowsOK T = true) : RowsValid T := by
  simp only [rowsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hB, h⟩ := h
  intro k hk c s hb
  obtain ⟨hcore, haxes⟩ := h k hk
  refine ⟨?_, fun n hn => axisOK_sound hB (haxes n hn) hb⟩
  apply convexHull_min _ (convex_Sq _ _ _ _)
  rintro x ⟨v, hv, rfl⟩
  exact vertexOK_sound hB (hcore v hv) hb

end S31Engine
