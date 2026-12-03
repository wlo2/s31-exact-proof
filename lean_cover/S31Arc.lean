import S31Sep

/-!
# Part 8: the arc-pair rule (S31_ENGINE_SPEC.md §5.4 (b), rule R4)

Written from the spec's mathematics, not from the engine's code. The rows lie on one grid of `N` bins (the table's
bins, in the first stage). For bin `b`, turn `r` and end `e ∈ {0, 1}`, the **end vector** is
`N(b, r, e) = rot r (endFrame N (b + e))`, an integer vector along the bin's end frame turned by `r` quarter turns.

For the ban of tile `j` on row `k` (the base bin of the tile `i` being processed), each end vector `n` gets the
half-planes `n·x < o` for these offsets `o` (§5.4 (b): `T_j + λ_k`, `A_j + w_k`, `S_{k,j}`, one per live row instead
of their least value, which gives the same open set):
* for each triple with bin `b` live for `j`: `m_b(n) + w(b, r, e) + λ_k(n)`;
* when `b = k`, for each row `l` live for `j`: `m_l(n) + λ_l(n) + w(b, r, e)`;
* when `b = k` and `k` is live for `j`: `m_k(n) + 2 w(b, r, e)`.

Here `m_l(n)` is the least `n·v` over `j`'s possible centres in row `l`, `w(b, r, e) = ⌊D (n·μ) / (2|μ|)⌋` with `μ` the
bin's mid frame turned alike, and `λ` is any function that passes `lamCheck` (`LamValid`): on every bin `l`, for the two
end vectors of every other bin and turn, one vertex of the square bounds both from above.

**Soundness** (`arcBan_sound`). The squares of `i` and `j` are disjoint, so a side normal `u` of one of them, of tile
`X`, separates them (`sep_dir`, from `sq_sep`). It is a nonnegative combination of the two end vectors of `X`'s bin,
turned alike (`rot_cone`). Each of the spec's three cases (same bin; `u` a side of `j`; `u` a side of `i`) gives the
two end vectors' half-planes, and their combination contradicts the separation (`arc_contra`). The floors only lower
the offsets, the safe direction.
-/

namespace S31Engine

open Set

/-! ## The grid's vectors and the rule's numbers -/

/-- End vector `e` of bin `b` of grid `N`, turned by `r`. -/
def endVec (N b r e : ℕ) : ℤ × ℤ := rot r (endFrame N (b + e))

/-- The mid frame of bin `b`, `e(2b + 1, 2N)`, turned by `r`. -/
def midVec (N b r : ℕ) : ℤ × ℤ := rot r (endFrame (2 * N) (2 * b + 1))

/-- The mid frame's length, `(2N)² + (2b + 1)²`. -/
def midNorm (N b : ℕ) : ℤ := (2 * (N : ℤ)) ^ 2 + (2 * (b : ℤ) + 1) ^ 2

theorem midNorm_pos (N b : ℕ) : 0 < midNorm N b := by unfold midNorm; positivity

theorem midVec_norm (N b r : ℕ) (hr : r < 4) :
    (midVec N b r).1 ^ 2 + (midVec N b r).2 ^ 2 = midNorm N b ^ 2 := by
  interval_cases r <;> simp [midVec, rot, endFrame, midNorm] <;> ring

/-- The weight `w(b, r, e) = ⌊D (n·μ) / (2|μ|)⌋`. -/
def wArc (D N b r e : ℕ) : ℤ := ((D : ℤ) * dotZ (endVec N b r e) (midVec N b r)) / (2 * midNorm N b)

/-- The square's support along `n` at end frame `e` of bin `l`, rounded down: `⌊D (|n·E| + |n·E⊥|) / (2|E|)⌋`. -/
def hEnd (D N l e : ℕ) (n : ℤ × ℤ) : ℤ :=
  ((D : ℤ) * (|dotZ n (endFrame N (l + e))| + |dotZ n (rot 1 (endFrame N (l + e)))|)) /
    (2 * ((N : ℤ) ^ 2 + ((l + e : ℕ) : ℤ) ^ 2))

/-- The engine's `λ_l(n)`: the lesser of the two end supports. Its use rests on `lamCheck` alone. -/
def lamArc (D N l : ℕ) (n : ℤ × ℤ) : ℤ := min (hEnd D N l 0 n) (hEnd D N l 1 n)

/-- The least `n·v` over a polygon's vertices (`0` for the empty polygon, which is never used). -/
def mdot (P : Poly) (n : ℤ × ℤ) : ℤ := (minDot P n).getD 0

theorem mdot_le {P : Poly} {x : ℝ × ℝ} (hx : x ∈ P.region) (n : ℤ × ℤ) :
    ((mdot P n : ℤ) : ℝ) ≤ (n.1 : ℝ) * x.1 + n.2 * x.2 := by
  match P, hx with
  | [], hx => rw [Poly.region_nil] at hx; exact hx.elim
  | v :: rest, hx =>
    have hm : minDot (v :: rest) n = some (rest.foldl (fun m w => min m (dotI n w)) (dotI n v)) := rfl
    have := minDot_le hm hx
    simp only [mdot, hm, Option.getD_some]
    simpa [dotIR] using this

/-! ## Signed vertices of the square -/

def sgn (b : Bool) : ℝ := if b then 1 else -1

def sgnZ (b : Bool) : ℤ := if b then 1 else -1

theorem sgnZ_cast (b : Bool) : ((sgnZ b : ℤ) : ℝ) = sgn b := by cases b <;> simp [sgnZ, sgn]

/-- The vertex of the square at the origin with frame `(c, s)` and sign pattern `σ`. -/
noncomputable def vtx (D c s : ℝ) (σ : Bool × Bool) : ℝ × ℝ :=
  (D / 2 * (sgn σ.1 * c - sgn σ.2 * s), D / 2 * (sgn σ.1 * s + sgn σ.2 * c))

theorem vtx_mem {D c s : ℝ} (hD : 0 ≤ D) (hcs : c ^ 2 + s ^ 2 = 1) (σ : Bool × Bool) : vtx D c s σ ∈ Sq D 0 c s := by
  obtain ⟨a, b⟩ := σ
  have habs : ∀ x : Bool, |D / 2 * sgn x| ≤ D / 2 := by
    intro x; rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ D / 2)]; cases x <;> simp [sgn]
  simp only [Sq, mem_ofPred_eq, vtx, Prod.fst_zero, Prod.snd_zero, sub_zero]
  have e1 : D / 2 * (sgn a * c - sgn b * s) * c + D / 2 * (sgn a * s + sgn b * c) * s = D / 2 * sgn a := by
    linear_combination (D / 2 * sgn a) * hcs
  have e2 : -(D / 2 * (sgn a * c - sgn b * s)) * s + D / 2 * (sgn a * s + sgn b * c) * c = D / 2 * sgn b := by
    linear_combination (D / 2 * sgn b) * hcs
  rw [e1, e2]
  exact ⟨habs a, habs b⟩

/-! ## The λ check -/

/-- `λ` passes on bin `l` for vector `n`, value `a` and sign pattern `σ`: `a ≤ n·vtx` on the whole bin, as the
quadratic `2 (1 + t²)(n·vtx − a) ≥ 0` in `t = s/(1 + c)` (Part 2's `binQuadOK`). -/
def lamQuadOK (D N l : ℕ) (σ : Bool × Bool) (n : ℤ × ℤ) (a : ℤ) : Bool :=
  binQuadOK N l (-(D : ℤ) * (sgnZ σ.1 * n.1 + sgnZ σ.2 * n.2) - 2 * a)
    (2 * D * (sgnZ σ.1 * n.2 - sgnZ σ.2 * n.1)) ((D : ℤ) * (sgnZ σ.1 * n.1 + sgnZ σ.2 * n.2) - 2 * a)

def signs : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

/-- **What the arc rule needs of `λ`.** On every bin `l`, for the two end vectors of every other bin `b` and turn
`r`, one signed vertex of the square bounds both values from above, for every frame in bin `l`. -/
def LamValid (D N : ℕ) (lam : ℕ → ℤ × ℤ → ℤ) : Prop :=
  ∀ l b r, l < N → b < N → l ≠ b → r < 4 → ∃ σ : Bool × Bool, ∀ c s, InBin N l c s → ∀ e, e < 2 →
    ((lam l (endVec N b r e) : ℤ) : ℝ) ≤ dotR (((endVec N b r e).1 : ℝ), ((endVec N b r e).2 : ℝ)) (vtx D c s σ)

/-- The check of `LamValid`, by quadratics on the bins. -/
def lamCheck (D N : ℕ) (lam : ℕ → ℤ × ℤ → ℤ) : Bool :=
  (List.range N).all fun l => (List.range N).all fun b => decide (l = b) || (List.range 4).all fun r =>
    signs.any fun σ => (List.range 2).all fun e => lamQuadOK D N l σ (endVec N b r e) (lam l (endVec N b r e))

theorem lamQuadOK_sound {D N l : ℕ} (hN : 0 < N) {σ : Bool × Bool} {n : ℤ × ℤ} {a : ℤ}
    (h : lamQuadOK D N l σ n a = true) {c s : ℝ} (hb : InBin N l c s) :
    (a : ℝ) ≤ dotR ((n.1 : ℝ), (n.2 : ℝ)) (vtx D c s σ) := by
  obtain ⟨t0, t1⟩ := hb.t_bounds
  obtain ⟨pc, ps⟩ := hb.param
  set t := s / (1 + c)
  have q := binQuadOK_sound hN h t0 t1
  push_cast at q
  rw [sgnZ_cast, sgnZ_cast] at q
  have hpos : 0 < 2 * (1 + t ^ 2) := by positivity
  have key : 2 * (1 + t ^ 2) * (dotR ((n.1 : ℝ), (n.2 : ℝ)) (vtx D c s σ) - a) =
      (-(D : ℝ) * (sgn σ.1 * n.1 + sgn σ.2 * n.2) - 2 * a) * t ^ 2 +
        2 * D * (sgn σ.1 * n.2 - sgn σ.2 * n.1) * t + ((D : ℝ) * (sgn σ.1 * n.1 + sgn σ.2 * n.2) - 2 * a) := by
    simp only [dotR, vtx]
    linear_combination (D * sgn σ.1 * n.1 + D * sgn σ.2 * n.2) * pc + (D * sgn σ.1 * n.2 - D * sgn σ.2 * n.1) * ps
  have h0 : 0 ≤ 2 * (1 + t ^ 2) * (dotR ((n.1 : ℝ), (n.2 : ℝ)) (vtx D c s σ) - a) := by
    rw [key]; linarith
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos hpos (sub_pos.mpr hlt)]

theorem lamCheck_sound {D N : ℕ} (hN : 0 < N) {lam : ℕ → ℤ × ℤ → ℤ} (h : lamCheck D N lam = true) :
    LamValid D N lam := by
  intro l b r hl hb hlb hr
  simp only [lamCheck, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h
  rcases h l hl b hb with h | h
  · exact absurd h hlb
  obtain ⟨σ, _, hσ⟩ := h r hr
  exact ⟨σ, fun c s hcs e he => lamQuadOK_sound hN (hσ e he) hcs⟩

/-! ## The ban -/

/-- The bins, turns and ends of the grid. -/
def triples (N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range N).flatMap fun b => (List.range 4).flatMap fun r => (List.range 2).map fun e => (b, r, e)

theorem mem_triples {N b r e : ℕ} (hb : b < N) (hr : r < 4) (he : e < 2) : (b, r, e) ∈ triples N := by
  simp only [triples, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨b, hb, r, hr, e, he, rfl⟩

/-- The half-planes of one end vector (see the module doc). -/
def arcHPs (D N : ℕ) (lam : ℕ → ℤ × ℤ → ℤ) (possj : ℕ → Poly) (k : ℕ) (τ : ℕ × ℕ × ℕ) : List HP :=
  let n := endVec N τ.1 τ.2.1 τ.2.2
  let w := wArc D N τ.1 τ.2.1 τ.2.2
  (if possj τ.1 = [] then [] else [⟨n.1, n.2, mdot (possj τ.1) n + w + lam k n⟩]) ++
  (if τ.1 = k then (List.range N).flatMap fun l =>
      if possj l = [] then [] else [⟨n.1, n.2, mdot (possj l) n + lam l n + w⟩] else []) ++
  (if τ.1 = k ∧ possj k ≠ [] then [⟨n.1, n.2, mdot (possj k) n + 2 * w⟩] else [])

/-- **The arc-pair ban** of tile `j` (possible centres `possj`) on row `k`. -/
def arcBan (D N : ℕ) (lam : ℕ → ℤ × ℤ → ℤ) (possj : ℕ → Poly) (k : ℕ) : List HP :=
  (triples N).flatMap (arcHPs D N lam possj k)

theorem memT {D N : ℕ} {lam : ℕ → ℤ × ℤ → ℤ} {possj : ℕ → Poly} {k b r e : ℕ} (hb : b < N) (hr : r < 4)
    (he : e < 2) (hl : possj b ≠ []) :
    (⟨(endVec N b r e).1, (endVec N b r e).2, mdot (possj b) (endVec N b r e) + wArc D N b r e +
      lam k (endVec N b r e)⟩ : HP) ∈ arcBan D N lam possj k := by
  refine List.mem_flatMap.mpr ⟨(b, r, e), mem_triples hb hr he, ?_⟩
  simp only [arcHPs]
  rw [List.mem_append, List.mem_append, if_neg hl]
  exact Or.inl (Or.inl (List.mem_singleton_self _))

theorem memA {D N : ℕ} {lam : ℕ → ℤ × ℤ → ℤ} {possj : ℕ → Poly} {k l r e : ℕ} (hk : k < N) (hr : r < 4)
    (he : e < 2) (hlN : l < N) (hl : possj l ≠ []) :
    (⟨(endVec N k r e).1, (endVec N k r e).2, mdot (possj l) (endVec N k r e) + lam l (endVec N k r e) +
      wArc D N k r e⟩ : HP) ∈ arcBan D N lam possj k := by
  refine List.mem_flatMap.mpr ⟨(k, r, e), mem_triples hk hr he, ?_⟩
  simp only [arcHPs]
  rw [List.mem_append, List.mem_append]
  refine Or.inl (Or.inr ?_)
  rw [if_pos trivial]
  refine List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hlN, ?_⟩
  rw [if_neg hl]
  exact List.mem_singleton_self _

theorem memS {D N : ℕ} {lam : ℕ → ℤ × ℤ → ℤ} {possj : ℕ → Poly} {k r e : ℕ} (hk : k < N) (hr : r < 4)
    (he : e < 2) (hl : possj k ≠ []) :
    (⟨(endVec N k r e).1, (endVec N k r e).2, mdot (possj k) (endVec N k r e) + 2 * wArc D N k r e⟩ : HP) ∈
      arcBan D N lam possj k := by
  refine List.mem_flatMap.mpr ⟨(k, r, e), mem_triples hk hr he, ?_⟩
  simp only [arcHPs]
  rw [List.mem_append]
  right
  rw [if_pos (⟨trivial, hl⟩ : True ∧ possj k ≠ [])]
  exact List.mem_singleton_self _

/-! ## Geometry of the proof -/

/-- `rotR` is linear. -/
theorem rotR_combo {r : ℕ} (hr : r < 4) (α β : ℝ) (x y : ℝ × ℝ) :
    rotR r (α * x.1 + β * y.1, α * x.2 + β * y.2) =
      (α * (rotR r x).1 + β * (rotR r y).1, α * (rotR r x).2 + β * (rotR r y).2) := by
  interval_cases r <;> refine Prod.ext ?_ ?_ <;> simp [rotR] <;> ring

/-- **The cone.** A side normal of a square whose frame is in bin `b` is a nonnegative combination of the bin's two
end vectors, turned alike. -/
theorem rot_cone {N b r : ℕ} (hN : 0 < N) (hr : r < 4) {c s : ℝ} (hb : InBin N b c s) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 < α + β ∧
      rotR r (c, s) = (α * (endVec N b r 0).1 + β * (endVec N b r 1).1,
        α * (endVec N b r 0).2 + β * (endVec N b r 1).2) := by
  obtain ⟨l, m, hl, hm, hlm, hc, hs⟩ := cone_of_inBin hN hb
  refine ⟨l, m, hl, hm, hlm, ?_⟩
  interval_cases r <;> refine Prod.ext ?_ ?_ <;> simp [rotR, endVec, rot, hc, hs] <;> ring

theorem rotR_unit {r : ℕ} (hr : r < 4) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (rotR r (c, s)).1 ^ 2 + (rotR r (c, s)).2 ^ 2 = 1 := by
  interval_cases r <;> simp [rotR] <;> linear_combination hcs

/-- Cauchy–Schwarz, for a unit vector and a vector of length `M`. -/
theorem dot_le_norm {u1 u2 m1 m2 M : ℝ} (hu : u1 ^ 2 + u2 ^ 2 = 1) (hm : m1 ^ 2 + m2 ^ 2 = M ^ 2) (hM : 0 ≤ M) :
    u1 * m1 + u2 * m2 ≤ M := by
  by_contra h
  push Not at h
  have h1 : M ^ 2 < (u1 * m1 + u2 * m2) ^ 2 := by nlinarith
  have h2 : (u1 * m1 + u2 * m2) ^ 2 + (u1 * m2 - u2 * m1) ^ 2 = M ^ 2 := by
    linear_combination (m1 ^ 2 + m2 ^ 2) * hu + hm
  nlinarith [sq_nonneg (u1 * m2 - u2 * m1)]

/-- **The weight bound.** For a unit vector `u = α N₀ + β N₁` in bin `b`'s cone, `α w₀ + β w₁ ≤ D/2`. -/
theorem w_bound {D N b r : ℕ} (hr : r < 4) {u : ℝ × ℝ} (hu1 : u.1 ^ 2 + u.2 ^ 2 = 1) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (hu : u = (α * (endVec N b r 0).1 + β * (endVec N b r 1).1,
      α * (endVec N b r 0).2 + β * (endVec N b r 1).2)) :
    α * wArc D N b r 0 + β * wArc D N b r 1 ≤ (D : ℝ) / 2 := by
  have hM := midNorm_pos N b
  have hwe : ∀ e, ((wArc D N b r e : ℤ) : ℝ) * (2 * midNorm N b) ≤
      (D : ℝ) * dotZ (endVec N b r e) (midVec N b r) := by
    intro e
    have := Int.ediv_mul_le ((D : ℤ) * dotZ (endVec N b r e) (midVec N b r)) (by positivity : 2 * midNorm N b ≠ 0)
    simp only [wArc]
    exact_mod_cast this
  have hcs := dot_le_norm hu1 (by exact_mod_cast midVec_norm N b r hr : ((midVec N b r).1 : ℝ) ^ 2 +
    ((midVec N b r).2 : ℝ) ^ 2 = (midNorm N b : ℝ) ^ 2) (by exact_mod_cast hM.le)
  have h0 := hwe 0
  have h1 := hwe 1
  simp only [dotZ] at h0 h1
  push_cast at h0 h1
  rw [hu] at hcs
  dsimp only at hcs
  have hMr : (0 : ℝ) < midNorm N b := by exact_mod_cast hM
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have key : (α * wArc D N b r 0 + β * wArc D N b r 1) * (2 * midNorm N b) ≤ (D : ℝ) * midNorm N b := by
    nlinarith [mul_le_mul_of_nonneg_left h0 hα, mul_le_mul_of_nonneg_left h1 hβ, mul_le_mul_of_nonneg_left hcs hD]
  nlinarith

/-- **The separation, oriented.** For disjoint squares of `i` and `j`, with `z = p_i − p_j`: a side normal `u` of
one square has `u·z > D/2 − u·w` for every `w` in the other square moved to the origin. -/
theorem sep_dir {D : ℝ} (hD : 0 ≤ D) {pi pj : ℝ × ℝ} {ci si cj sj : ℝ}
    (h : Disjoint (Sq D pi ci si) (Sq D pj cj sj)) :
    (∃ r < 4, ∀ w ∈ Sq D 0 cj sj, D / 2 - dotR (rotR r (ci, si)) w < dotR (rotR r (ci, si)) (pi - pj)) ∨
    (∃ r < 4, ∀ w ∈ Sq D 0 ci si, D / 2 - dotR (rotR r (cj, sj)) w < dotR (rotR r (cj, sj)) (pi - pj)) := by
  rcases sq_sep hD h with ⟨u, hu, hy⟩ | ⟨u, hu, hy⟩
  · left
    have hyw : ∀ w ∈ Sq D 0 cj sj, D / 2 < u.1 * (pj.1 - w.1 - pi.1) + u.2 * (pj.2 - w.2 - pi.2) := by
      intro w hw
      have hm : pj - w ∈ Sq D pj cj sj := by
        rw [mem_Sq_shift, sub_sub_cancel_left]; exact Sq_neg hw
      simpa [Prod.fst_sub, Prod.snd_sub] using hy _ hm
    simp only [sqSides, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · refine ⟨2, by norm_num, fun w hw => ?_⟩
      have := hyw w hw; simp only [rotR, dotR, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
    · refine ⟨3, by norm_num, fun w hw => ?_⟩
      have := hyw w hw; simp only [rotR, dotR, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
    · refine ⟨0, by norm_num, fun w hw => ?_⟩
      have := hyw w hw; simp only [rotR, dotR, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
    · refine ⟨1, by norm_num, fun w hw => ?_⟩
      have := hyw w hw; simp only [rotR, dotR, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
  · right
    have hyw : ∀ w ∈ Sq D 0 ci si, D / 2 < u.1 * (pi.1 + w.1 - pj.1) + u.2 * (pi.2 + w.2 - pj.2) := by
      intro w hw
      have hm : pi + w ∈ Sq D pi ci si := by
        rw [mem_Sq_shift, add_sub_cancel_left]; exact hw
      simpa [Prod.fst_add, Prod.snd_add] using hy _ hm
    simp only [sqSides, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · refine ⟨0, by norm_num, fun w hw => ?_⟩
      have := hyw w hw; simp only [rotR, dotR, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
    · refine ⟨1, by norm_num, fun w hw => ?_⟩
      have := hyw w hw; simp only [rotR, dotR, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
    · refine ⟨2, by norm_num, fun w hw => ?_⟩
      have := hyw w hw; simp only [rotR, dotR, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith
    · refine ⟨3, by norm_num, fun w hw => ?_⟩
      have := hyw w hw; simp only [rotR, dotR, Prod.fst_sub, Prod.snd_sub] at this ⊢; linarith

/-- **The contradiction.** If `u = α N₀ + β N₁` (nonnegative, not both zero), both end vectors have `N_e·z < a_e`,
the bound `α a₀ + β a₁ ≤ D/2 + u·v` holds, and the separation gives `D/2 + u·v < u·z`, there is a contradiction. -/
theorem arc_contra {D : ℝ} {u N0 N1 z v : ℝ × ℝ} {α β a0 a1 : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (hu : u = (α * N0.1 + β * N1.1, α * N0.2 + β * N1.2)) (h0 : dotR N0 z < a0) (h1 : dotR N1 z < a1)
    (hbound : α * a0 + β * a1 ≤ D / 2 + dotR u v) (hsep : D / 2 + dotR u v < dotR u z) : False := by
  have e : dotR u z = α * dotR N0 z + β * dotR N1 z := by rw [hu]; simp only [dotR]; ring
  have : α * dotR N0 z + β * dotR N1 z < α * a0 + β * a1 := by
    rcases hα.eq_or_lt with h | h
    · subst h
      have hβ' : 0 < β := by linarith
      nlinarith [mul_lt_mul_of_pos_left h1 hβ']
    · nlinarith [mul_lt_mul_of_pos_left h0 h, mul_le_mul_of_nonneg_left h1.le hβ]
  linarith

/-- `|u·g| ≤ 1` for unit vectors, so `−(D/2) u` lies in every square at the origin. -/
theorem half_mem {D : ℝ} (hD : 0 ≤ D) {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) : -((D / 2) • u) ∈ Sq D 0 c s := by
  apply Sq_neg
  have b1 := dot_le_norm hu (by linear_combination hcs : c ^ 2 + s ^ 2 = (1 : ℝ) ^ 2) zero_le_one
  have b2 := dot_le_norm hu (by linear_combination hcs : (-c) ^ 2 + (-s) ^ 2 = (1 : ℝ) ^ 2) zero_le_one
  have b3 := dot_le_norm hu (by linear_combination hcs : (-s) ^ 2 + c ^ 2 = (1 : ℝ) ^ 2) zero_le_one
  have b4 := dot_le_norm hu (by linear_combination hcs : s ^ 2 + (-c) ^ 2 = (1 : ℝ) ^ 2) zero_le_one
  simp only [Sq, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, sub_zero]
  have hD2 : 0 ≤ D / 2 := by linarith
  constructor
  · rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left b1 hD2, mul_le_mul_of_nonneg_left b2 hD2]
  · rw [abs_le]; constructor <;> nlinarith [mul_le_mul_of_nonneg_left b3 hD2, mul_le_mul_of_nonneg_left b4 hD2]

/-- `u·((D/2) u) = D/2` for a unit vector. -/
theorem dot_half {D : ℝ} {u : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 = 1) : dotR u ((D / 2) • u) = D / 2 := by
  simp only [dotR, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; linear_combination (D / 2) * hu

theorem dot_neg' (u v : ℝ × ℝ) : dotR u (-v) = -dotR u v := by
  simp only [dotR, Prod.fst_neg, Prod.snd_neg]; ring

/-! ## R4, sound -/

/-- **R4, sound.** Let `i`'s frame be in bin `k` and `j`'s in bin `l`, with `j`'s centre among `possj l` and the two
closed squares disjoint. Then `i`'s centre is not in the arc-pair ban. -/
theorem arcBan_sound {D N : ℕ} (hN : 0 < N) {lam : ℕ → ℤ × ℤ → ℤ} (hlam : LamValid D N lam)
    {possj : ℕ → Poly} {k l : ℕ} (hk : k < N) (hl : l < N) {pi pj : ℝ × ℝ} {ci si cj sj : ℝ}
    (hbi : InBin N k ci si) (hbj : InBin N l cj sj) (hpj : pj ∈ (possj l).region)
    (hdisj : Disjoint (Sq D pi ci si) (Sq D pj cj sj)) : ¬ OpenR (arcBan D N lam possj k) pi := by
  intro hopen
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hne : possj l ≠ [] := Poly.ne_nil_of_mem hpj
  -- one ban half-plane, read at `p_i` and against `p_j`
  have read : ∀ (n : ℤ × ℤ) (extra : ℤ),
      (⟨n.1, n.2, mdot (possj l) n + extra⟩ : HP) ∈ arcBan D N lam possj k →
      dotR ((n.1 : ℝ), (n.2 : ℝ)) (pi - pj) < extra := by
    intro n extra hmem
    have h1 := hopen _ hmem
    have h2 := mdot_le hpj n
    simp only at h1
    push_cast at h1
    simp only [dotR, Prod.fst_sub, Prod.snd_sub]
    linarith
  rcases sep_dir hD hdisj with ⟨r, hr, hsep⟩ | ⟨r, hr, hsep⟩
  · -- `u` is a side normal of `i`'s square: its bin is `k`
    obtain ⟨α, β, hα, hβ, hαβ, hu⟩ := rot_cone hN hr hbi
    have hu1 := rotR_unit hr hbi.1
    have hw := w_bound (D := D) hr hu1 hα hβ hu
    by_cases hkl : k = l
    · -- case 1: the same bin
      subst hkl
      have h0 := read _ _ (memS (D := D) (lam := lam) hk hr (by norm_num : 0 < 2) hne)
      have h1 := read _ _ (memS (D := D) (lam := lam) hk hr (by norm_num : 1 < 2) hne)
      refine arc_contra (D := (D : ℝ)) hα hβ hαβ hu h0 h1 (v := ((D : ℝ) / 2) • rotR r (ci, si)) ?_ ?_
      · rw [dot_half hu1]; push_cast; nlinarith [hw]
      · have := hsep _ (half_mem hD hu1 hbj.1)
        rw [dot_neg', dot_half hu1] at this; rw [dot_half hu1]; linarith
    · -- case 3: `λ` of `j`'s row `l` bounds `i`'s bin's end vectors
      obtain ⟨σ, hσ⟩ := hlam l k r hl hk (Ne.symm hkl) hr
      have h0 := read _ (lam l (endVec N k r 0) + wArc D N k r 0) (by
        have := memA (D := D) (lam := lam) hk hr (by norm_num : 0 < 2) hl hne
        simpa only [add_assoc] using this)
      have h1 := read _ (lam l (endVec N k r 1) + wArc D N k r 1) (by
        have := memA (D := D) (lam := lam) hk hr (by norm_num : 1 < 2) hl hne
        simpa only [add_assoc] using this)
      have l0 := hσ cj sj hbj 0 (by norm_num)
      have l1 := hσ cj sj hbj 1 (by norm_num)
      refine arc_contra (D := (D : ℝ)) hα hβ hαβ hu h0 h1 (v := vtx D cj sj σ) ?_ ?_
      · have e : dotR (rotR r (ci, si)) (vtx D cj sj σ) =
            α * dotR (((endVec N k r 0).1 : ℝ), ((endVec N k r 0).2 : ℝ)) (vtx D cj sj σ) +
              β * dotR (((endVec N k r 1).1 : ℝ), ((endVec N k r 1).2 : ℝ)) (vtx D cj sj σ) := by
          rw [hu]; simp only [dotR]; ring
        rw [e]; push_cast
        nlinarith [mul_le_mul_of_nonneg_left l0 hα, mul_le_mul_of_nonneg_left l1 hβ]
      · have := hsep _ (Sq_neg (vtx_mem hD hbj.1 σ))
        simp only [dotR, Prod.fst_neg, Prod.snd_neg] at this ⊢
        linarith
  · -- `u` is a side normal of `j`'s square: its bin is `l`
    obtain ⟨α, β, hα, hβ, hαβ, hu⟩ := rot_cone hN hr hbj
    have hu1 := rotR_unit hr hbj.1
    have hw := w_bound (D := D) hr hu1 hα hβ hu
    by_cases hkl : k = l
    · -- case 1: the same bin
      subst hkl
      have h0 := read _ _ (memS (D := D) (lam := lam) hk hr (by norm_num : 0 < 2) hne)
      have h1 := read _ _ (memS (D := D) (lam := lam) hk hr (by norm_num : 1 < 2) hne)
      refine arc_contra (D := (D : ℝ)) hα hβ hαβ hu h0 h1 (v := ((D : ℝ) / 2) • rotR r (cj, sj)) ?_ ?_
      · rw [dot_half hu1]; push_cast; nlinarith [hw]
      · have := hsep _ (half_mem hD hu1 hbi.1)
        rw [dot_neg', dot_half hu1] at this; rw [dot_half hu1]; linarith
    · -- case 2: `λ` of `i`'s row `k` bounds `j`'s bin's end vectors
      obtain ⟨σ, hσ⟩ := hlam k l r hk hl hkl hr
      have h0 := read _ (wArc D N l r 0 + lam k (endVec N l r 0)) (by
        have := memT (D := D) (lam := lam) (k := k) hl hr (by norm_num : 0 < 2) hne
        simpa only [add_assoc] using this)
      have h1 := read _ (wArc D N l r 1 + lam k (endVec N l r 1)) (by
        have := memT (D := D) (lam := lam) (k := k) hl hr (by norm_num : 1 < 2) hne
        simpa only [add_assoc] using this)
      have l0 := hσ ci si hbi 0 (by norm_num)
      have l1 := hσ ci si hbi 1 (by norm_num)
      refine arc_contra (D := (D : ℝ)) hα hβ hαβ hu h0 h1 (v := vtx D ci si σ) ?_ ?_
      · have e : dotR (rotR r (cj, sj)) (vtx D ci si σ) =
            α * dotR (((endVec N l r 0).1 : ℝ), ((endVec N l r 0).2 : ℝ)) (vtx D ci si σ) +
              β * dotR (((endVec N l r 1).1 : ℝ), ((endVec N l r 1).2 : ℝ)) (vtx D ci si σ) := by
          rw [hu]; simp only [dotR]; ring
        rw [e]; push_cast
        nlinarith [mul_le_mul_of_nonneg_left l0 hα, mul_le_mul_of_nonneg_left l1 hβ]
      · have := hsep _ (Sq_neg (vtx_mem hD hbi.1 σ))
        simp only [dotR, Prod.fst_neg, Prod.snd_neg] at this ⊢
        linarith

end S31Engine
