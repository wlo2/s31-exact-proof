import S31Table

/-!
# The starting polygons hold every allowed centre (Part 2, second half: the cover)

Part 2 of the trusted-engine variant (`S31_LEAN_PLAN.md` §10). `S31Table` proved the rows valid; this file proves
the starting polygons right: for a box allowed by `ClassFree`'s hypotheses, with frame in bin `k`, the centre (in
grid units) lies in the table's initial polygon for its tile and bin.

**What a centre `P` is known to satisfy** (grid units, `D` per unit length, `U = 6D`):
* *base* half-planes, each checked for every frame of the bin by a quadratic in `t`: the wall insets (the box lies
  in `[0, U]²`, so `D (c + s)/2 ≤ P.x ≤ U − D (c + s)/2`, and the same for `y`), and owner clips (the mark `M` lies
  in the closed unit square at `P`, so `n·(P − M) ≤ κ` for every `n·x ≤ κ` that holds on the origin square);
* no *ban* holds at `P`. A ban for another mark `Z` and side `a` is six strict half-planes, three per end frame of
  the bin. If all six hold, `Z` is strictly nearer to `P` than `M` in the max norm of every frame in the bin
  (`ban_sound`: the conditions are linear in the frame, and every frame of the bin is a nonnegative combination of
  the two end frames). `ClassFree`'s nearest-mark hypothesis says no mark is.

**The certificate.** For each bin and tile: the base half-planes, an exact polygon `P''` (the builder's filter run
without rounding), and for each edge of `P''` a case tree. A tree node splits on a ban: since the ban fails, one of
its six half-planes fails, which gives six children, each with one more (reversed) constraint. A leaf is a Farkas
certificate in two or three of the current constraints; the checker computes the multipliers itself, so the data
holds only constraint indices. Then `P''` lies in the table's polygon, vertex by vertex (exact rational test).
Polygons are read by `fan` order: a point on the inner side of every edge of a fan-ordered vertex list lies in its
convex hull (`mem_hull_of_edges`).

**From `ClassFree` to a placement** (`tableCovers_of_init`). Each owned mark's box gives a tile: its bin is `⌊B t⌋`
(`binOf`), its centre `D` times the box centre, its frame the box frame. The walls hold because the unit square's
corners lie in the open box; the seed (the mark alone) lies in the closed square; two closed unit squares are
disjoint because they lie in disjoint open boxes of side `σ > 1`; the mirror cut is `cx ≤ 3`. The tile order is
n31b's (marks sorted by coordinates): `tilesOK` checks it against the table's own seeds, and `rootOK` checks that a
root query owns only tiles of owned marks and carries only the class's mirror cut.

Nothing here is used by `build.sh`, `check.py` or the receipt yet.
-/

namespace S31Engine

/-! ## Points on the inner side of every edge of a fan lie in its hull -/

/-- Twice the signed area of the triangle `o a b`. -/
def crossR (o a b : ℝ × ℝ) : ℝ := (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1)

/-- Consecutive pairs of a list. -/
def pairsOf {α : Type*} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairsOf (b :: rest)
  | _ => []

theorem mem_hull_triangle {S : Set (ℝ × ℝ)} {a b c p : ℝ × ℝ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hΔ : 0 < crossR a b c) (h1 : 0 ≤ crossR b c p) (h2 : 0 ≤ crossR c a p) (h3 : 0 ≤ crossR a b p) :
    p ∈ convexHull ℝ S := by
  set Δ := crossR a b c
  have hsum : crossR b c p + crossR c a p + crossR a b p = Δ := by
    simp only [Δ, crossR]; ring
  have hx : crossR b c p * a.1 + crossR c a p * b.1 + crossR a b p * c.1 = Δ * p.1 := by
    simp only [Δ, crossR]; ring
  have hy : crossR b c p * a.2 + crossR c a p * b.2 + crossR a b p * c.2 = Δ * p.2 := by
    simp only [Δ, crossR]; ring
  have hmem := (convex_convexHull ℝ S).sum_mem (t := Finset.univ)
    (w := ![crossR b c p / Δ, crossR c a p / Δ, crossR a b p / Δ]) (z := ![a, b, c])
    (by intro i _; fin_cases i <;> simp <;> positivity)
    (by rw [Fin.sum_univ_three]; simp; field_simp; linarith)
    (by intro i _; fin_cases i <;> simp <;> apply subset_convexHull <;> assumption)
  convert hmem using 1
  rw [Fin.sum_univ_three]
  ext <;> simp <;> field_simp <;> linarith

/-- The fan lemma, by induction along the fan. -/
theorem mem_hull_fan_aux {S : Set (ℝ × ℝ)} {v0 p : ℝ × ℝ} (h0 : v0 ∈ S) :
    ∀ (rest : List (ℝ × ℝ)) (v1 v2 : ℝ × ℝ), (∀ x ∈ v1 :: v2 :: rest, x ∈ S) →
      (∀ ab ∈ pairsOf (v1 :: v2 :: rest), 0 < crossR v0 ab.1 ab.2) → 0 ≤ crossR v0 v1 p →
      (∀ ab ∈ pairsOf ((v1 :: v2 :: rest) ++ [v0]), 0 ≤ crossR ab.1 ab.2 p) → p ∈ convexHull ℝ S
  | [], v1, v2, hS, hfan, hfirst, hedge => by
    have f12 := hfan (v1, v2) (by simp [pairsOf])
    have e12 := hedge (v1, v2) (by simp [pairsOf])
    have e20 := hedge (v2, v0) (by simp [pairsOf])
    exact mem_hull_triangle h0 (hS v1 (by simp)) (hS v2 (by simp)) f12 e12 e20 hfirst
  | v3 :: rest, v1, v2, hS, hfan, hfirst, hedge => by
    have f12 := hfan (v1, v2) (by simp [pairsOf])
    have e12 := hedge (v1, v2) (by simp [pairsOf])
    rcases le_or_gt (crossR v0 v2 p) 0 with hneg | hpos
    · have e20 : 0 ≤ crossR v2 v0 p := by simp only [crossR] at hneg ⊢; linarith
      exact mem_hull_triangle h0 (hS v1 (by simp)) (hS v2 (by simp)) f12 e12 e20 hfirst
    · refine mem_hull_fan_aux h0 rest v2 v3 (fun x hx => hS x (List.mem_cons_of_mem _ hx))
        (fun ab hab => hfan ab (by simp only [pairsOf]; exact List.mem_cons_of_mem _ hab)) hpos.le
        (fun ab hab => hedge ab ?_)
      simp only [List.cons_append, pairsOf] at hab ⊢
      exact List.mem_cons_of_mem _ hab

/-- **A point on the inner side of every edge of a fan-ordered polygon lies in its hull.** The polygon is
`v0 :: vs` with `vs` of length at least two, fan-ordered from `v0` (each `v0 a b` turns left), and the edges are the
consecutive pairs of `v0 :: vs ++ [v0]`. -/
theorem mem_hull_of_edges {S : Set (ℝ × ℝ)} {v0 p : ℝ × ℝ} {vs : List (ℝ × ℝ)} (hS : ∀ x ∈ v0 :: vs, x ∈ S)
    (hlen : 2 ≤ vs.length) (hfan : ∀ ab ∈ pairsOf vs, 0 < crossR v0 ab.1 ab.2)
    (hedge : ∀ ab ∈ pairsOf ((v0 :: vs) ++ [v0]), 0 ≤ crossR ab.1 ab.2 p) : p ∈ convexHull ℝ S := by
  match vs, hlen with
  | v1 :: v2 :: rest, _ =>
    refine mem_hull_fan_aux (hS v0 (by simp)) rest v1 v2 (fun x hx => hS x (List.mem_cons_of_mem _ hx)) hfan
      (hedge (v0, v1) (by simp [pairsOf])) (fun ab hab => hedge ab ?_)
    simp only [List.cons_append, pairsOf] at hab ⊢
    exact List.mem_cons_of_mem _ hab

/-! ## Rational points and polygons -/

def crossQ (o a b : ℚ × ℚ) : ℚ := (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1)

def toR (v : ℚ × ℚ) : ℝ × ℝ := ((v.1 : ℝ), (v.2 : ℝ))

theorem crossR_toR (o a b : ℚ × ℚ) : crossR (toR o) (toR a) (toR b) = (crossQ o a b : ℝ) := by
  simp only [crossR, crossQ, toR]; push_cast; ring

/-- Fan order from the first vertex, with at least three vertices. -/
def fanQ : List (ℚ × ℚ) → Bool
  | v0 :: vs => decide (2 ≤ vs.length) && (pairsOf vs).all fun ab => decide (0 < crossQ v0 ab.1 ab.2)
  | [] => false

/-- The edges of a polygon: consecutive pairs, closing back to the first vertex. -/
def closedPairs {α : Type*} (L : List α) : List (α × α) := pairsOf (L ++ L.take 1)

/-- The edge from `A` to `B` as the half-plane `a x + b y ≤ κ` of its left side. -/
def edgeQ (A B : ℚ × ℚ) : ℚ × ℚ × ℚ := (B.2 - A.2, A.1 - B.1, (B.2 - A.2) * A.1 + (A.1 - B.1) * A.2)

theorem edgeQ_iff (A B : ℚ × ℚ) (p : ℝ × ℝ) :
    ((edgeQ A B).1 : ℝ) * p.1 + ((edgeQ A B).2.1 : ℝ) * p.2 ≤ (edgeQ A B).2.2 ↔ 0 ≤ crossR (toR A) (toR B) p := by
  simp only [edgeQ, crossR, toR]; push_cast
  constructor <;> intro h <;> linarith

/-- A fan-ordered rational polygon contains every point on the inner side of all its edges. -/
theorem mem_hull_of_fanQ {S : Set (ℝ × ℝ)} {L : List (ℚ × ℚ)} (hS : ∀ v ∈ L, toR v ∈ S) (hf : fanQ L = true)
    {p : ℝ × ℝ} (he : ∀ ab ∈ closedPairs L, 0 ≤ crossR (toR ab.1) (toR ab.2) p) : p ∈ convexHull ℝ S := by
  match L, hf with
  | v0 :: vs, hf =>
    simp only [fanQ, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hf
    obtain ⟨hlen, hfan⟩ := hf
    have hmap : ∀ M : List (ℚ × ℚ), pairsOf (M.map toR) = (pairsOf M).map fun ab => (toR ab.1, toR ab.2) := by
      intro M
      induction M with
      | nil => rfl
      | cons a M ih =>
        cases M with
        | nil => rfl
        | cons b M => simp only [List.map_cons, pairsOf] at ih ⊢; rw [ih]
    refine mem_hull_of_edges (v0 := toR v0) (vs := vs.map toR) (fun x hx => ?_) (by simpa using hlen)
      (fun ab hab => ?_) (fun ab hab => ?_)
    · simp only [← List.map_cons, List.mem_map] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      exact hS v hv
    · rw [hmap, List.mem_map] at hab
      obtain ⟨ab', hab', rfl⟩ := hab
      rw [crossR_toR]; exact_mod_cast hfan ab' hab'
    · have : (v0 :: vs).map toR ++ [toR v0] = ((v0 :: vs) ++ (v0 :: vs).take 1).map toR := by simp
      rw [← List.map_cons, this, hmap, List.mem_map] at hab
      obtain ⟨ab', hab', rfl⟩ := hab
      exact he ab' hab'

/-- An integer polygon as a rational one. -/
def Poly.toQ (P : Poly) : List (ℚ × ℚ) := P.map fun v => ((v.1 : ℚ), (v.2 : ℚ))

theorem Poly.toR_mem {P : Poly} {v : ℚ × ℚ} (hv : v ∈ P.toQ) :
    toR v ∈ {x : ℝ × ℝ | ∃ w ∈ P, x = ((w.1 : ℝ), (w.2 : ℝ))} := by
  simp only [Poly.toQ, List.mem_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  exact ⟨w, hw, by simp [toR]⟩

/-! ## Bans: the nearest-mark exclusions at the two end frames of a bin -/

/-- The end frame `j` of `N` bins, scaled to integers: `(N² − j², 2jN)`, a positive multiple of `uv(j/N)`. -/
def endFrame (N j : ℕ) : ℤ × ℤ := ((N : ℤ) ^ 2 - (j : ℤ) ^ 2, 2 * (j : ℤ) * N)

/-- The four axes of a frame `f`: `f`, `f⊥`, `−f`, `−f⊥`. -/
def rot (a : ℕ) (f : ℤ × ℤ) : ℤ × ℤ :=
  match a with
  | 0 => f
  | 1 => (-f.2, f.1)
  | 2 => (-f.1, -f.2)
  | _ => (f.2, -f.1)

def rotR (a : ℕ) (f : ℝ × ℝ) : ℝ × ℝ :=
  match a with
  | 0 => f
  | 1 => (-f.2, f.1)
  | 2 => (-f.1, -f.2)
  | _ => (f.2, -f.1)

def dotZ (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2

/-- The ban is usable: axis `a` of each end frame sees `Z` beyond `M`. -/
def banValid (N k : ℕ) (M Z : ℤ × ℤ) (a : ℕ) : Bool :=
  decide (0 < dotZ (rot a (endFrame N k)) (Z.1 - M.1, Z.2 - M.2)) &&
    decide (0 < dotZ (rot a (endFrame N (k + 1))) (Z.1 - M.1, Z.2 - M.2))

/-- The three strict half-planes of one end frame `e`: `X·(P − Z) < x·(P − M)` for the axes `X ≠ x = rot a e`. -/
def banAt (e : ℤ × ℤ) (M Z : ℤ × ℤ) (a : ℕ) : List HP :=
  ([0, 1, 2, 3].filter (· ≠ a)).map fun b =>
    ⟨(rot b e).1 - (rot a e).1, (rot b e).2 - (rot a e).2, dotZ (rot b e) Z - dotZ (rot a e) M⟩

def ban (N k : ℕ) (M Z : ℤ × ℤ) (a : ℕ) : List HP :=
  banAt (endFrame N k) M Z a ++ banAt (endFrame N (k + 1)) M Z a

/-- All of a ban's half-planes hold strictly at `P`. -/
def InBan (hs : List HP) (P : ℝ × ℝ) : Prop := ∀ h ∈ hs, (h.a : ℝ) * P.1 + h.b * P.2 < h.k

/-- Every frame of a bin is a nonnegative combination of its two end frames. -/
theorem cone_of_inBin {N k : ℕ} {c s : ℝ} (hN : 0 < N) (h : InBin N k c s) :
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ 0 < l + m ∧
      c = l * (endFrame N k).1 + m * (endFrame N (k + 1)).1 ∧
      s = l * (endFrame N k).2 + m * (endFrame N (k + 1)).2 := by
  obtain ⟨t0, t1⟩ := h.t_bounds
  obtain ⟨pc, ps⟩ := h.param
  have hcs := h.1
  have hc := h.2.1
  have hs := h.2.2.1
  set t := s / (1 + c) with ht
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have htN0 : (k : ℝ) ≤ t * N := by rw [div_le_iff₀ hN'] at t0; linarith
  have htN1 : t * N ≤ (k : ℝ) + 1 := by rw [le_div_iff₀ hN'] at t1; linarith
  have htpos : 0 ≤ t := div_nonneg hs (by linarith)
  simp only [endFrame]; push_cast
  set det : ℝ := 2 * N * (N ^ 2 + k * (k + 1)) with hdet
  have hdpos : 0 < det := by positivity
  have hpos : 0 < 1 + t ^ 2 := by positivity
  refine ⟨(c * (2 * (k + 1) * N) - s * (N ^ 2 - (k + 1) ^ 2)) / det,
    ((N ^ 2 - k ^ 2) * s - 2 * k * N * c) / det, ?_, ?_, ?_, ?_, ?_⟩
  · apply div_nonneg _ hdpos.le
    apply nonneg_of_mul_pos hpos
    have e : (c * (2 * (k + 1) * N) - s * (N ^ 2 - (k + 1) ^ 2)) * (1 + t ^ 2) =
        2 * ((k + 1) - t * N) * (N + t * (k + 1)) := by
      linear_combination (2 * (k + 1) * N) * pc - (N ^ 2 - (k + 1) ^ 2) * ps
    rw [e]
    have : 0 ≤ (k : ℝ) + 1 - t * N := by linarith
    positivity
  · apply div_nonneg _ hdpos.le
    apply nonneg_of_mul_pos hpos
    have e : ((N ^ 2 - k ^ 2) * s - 2 * k * N * c) * (1 + t ^ 2) = 2 * (t * N - k) * (N + k * t) := by
      linear_combination (N ^ 2 - k ^ 2) * ps - (2 * k * N) * pc
    rw [e]
    have : 0 ≤ t * N - k := by linarith
    positivity
  · rw [← add_div]
    apply div_pos _ hdpos
    by_contra hle
    push Not at hle
    have e1 : ((c * (2 * (k + 1) * N) - s * (N ^ 2 - (k + 1) ^ 2)) + ((N ^ 2 - k ^ 2) * s - 2 * k * N * c)) =
        2 * N * c + s * (2 * k + 1) := by ring
    rw [e1] at hle
    have hc0 : c = 0 := by nlinarith
    have hs0 : s = 0 := by nlinarith
    rw [hc0, hs0] at hcs; norm_num at hcs
  · field_simp; ring
  · field_simp; ring

def dotR (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- `x·(P − M) − X·(P − Z)` for the axes `x = rot a f`, `X = rot b f`: linear in the frame `f`. -/
def gfun (a b : ℕ) (P M Z f : ℝ × ℝ) : ℝ := dotR (rotR a f) (P - M) - dotR (rotR b f) (P - Z)

theorem gfun_comb {a b : ℕ} (ha : a < 4) (hb : b < 4) (P M Z : ℝ × ℝ) (l m : ℝ) (x y : ℝ × ℝ) :
    gfun a b P M Z (l * x.1 + m * y.1, l * x.2 + m * y.2) = l * gfun a b P M Z x + m * gfun a b P M Z y := by
  interval_cases a <;> interval_cases b <;> simp [gfun, rotR, dotR] <;> ring

theorem rotR_cast {b : ℕ} (hb : b < 4) (e : ℤ × ℤ) :
    rotR b ((e.1 : ℝ), (e.2 : ℝ)) = (((rot b e).1 : ℝ), ((rot b e).2 : ℝ)) := by
  interval_cases b <;> simp [rot, rotR]

theorem pos_comb {l m X Y : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m) (hlm : 0 < l + m) (hX : 0 < X) (hY : 0 < Y) :
    0 < l * X + m * Y := by
  rcases eq_or_lt_of_le hl with h | h
  · rw [← h] at hlm ⊢; simp at hlm ⊢; exact mul_pos (by linarith) hY
  · exact add_pos_of_pos_of_nonneg (mul_pos h hX) (mul_nonneg hm hY.le)

/-- **A ban holds only where another mark is strictly nearer**, in the max norm of every frame of the bin. -/
theorem ban_sound {N k : ℕ} {c s : ℝ} (hN : 0 < N) (hb : InBin N k c s) {M Z : ℤ × ℤ} {a : ℕ} (ha : a < 4)
    (hv : banValid N k M Z a = true) {P : ℝ × ℝ} (hin : InBan (ban N k M Z a) P) :
    S31Classes.Depth P.1 P.2 c s Z.1 Z.2 < S31Classes.Depth P.1 P.2 c s M.1 M.2 := by
  obtain ⟨l, m, hl, hm, hlm, hc, hs⟩ := cone_of_inBin hN hb
  set M' : ℝ × ℝ := ((M.1 : ℝ), (M.2 : ℝ))
  set Z' : ℝ × ℝ := ((Z.1 : ℝ), (Z.2 : ℝ))
  simp only [banValid, Bool.and_eq_true, decide_eq_true_eq] at hv
  -- positivity at an end frame
  have hend : ∀ j, (j = k ∨ j = k + 1) → ∀ b < 4,
      0 < gfun a b P M' Z' (((endFrame N j).1 : ℝ), ((endFrame N j).2 : ℝ)) := by
    intro j hj b hb'
    set e := endFrame N j
    simp only [gfun, rotR_cast ha, rotR_cast hb', dotR, M', Z', Prod.fst_sub, Prod.snd_sub]
    by_cases hab : b = a
    · subst hab
      have h0 : 0 < dotZ (rot b e) (Z.1 - M.1, Z.2 - M.2) := by
        rcases hj with rfl | rfl
        · exact hv.1
        · exact hv.2
      simp only [dotZ] at h0
      have h0' : (0 : ℝ) < (rot b e).1 * (Z.1 - M.1) + (rot b e).2 * (Z.2 - M.2) := by exact_mod_cast h0
      linarith
    · have hmem : (⟨(rot b e).1 - (rot a e).1, (rot b e).2 - (rot a e).2, dotZ (rot b e) Z - dotZ (rot a e) M⟩ : HP)
          ∈ ban N k M Z a := by
        have hb2 : b ∈ ([0, 1, 2, 3].filter (· ≠ a)) := by
          rw [List.mem_filter]; refine ⟨?_, by simpa using hab⟩
          interval_cases b <;> simp
        rcases hj with rfl | rfl
        · exact List.mem_append_left _ (List.mem_map.2 ⟨b, hb2, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.2 ⟨b, hb2, rfl⟩)
      have h1 := hin _ hmem
      simp only [dotZ] at h1
      push_cast at h1
      linarith
  have hpos : ∀ b < 4, 0 < gfun a b P M' Z' (c, s) := by
    intro b hb'
    have e := gfun_comb ha hb' P M' Z' l m (((endFrame N k).1 : ℝ), ((endFrame N k).2 : ℝ))
      (((endFrame N (k + 1)).1 : ℝ), ((endFrame N (k + 1)).2 : ℝ))
    rw [← hc, ← hs] at e
    rw [e]
    exact pos_comb hl hm hlm (hend k (Or.inl rfl) b hb') (hend (k + 1) (Or.inr rfl) b hb')
  have g0 := hpos 0 (by norm_num)
  have g1 := hpos 1 (by norm_num)
  have g2 := hpos 2 (by norm_num)
  have g3 := hpos 3 (by norm_num)
  simp only [gfun] at g0 g1 g2 g3
  set A := dotR (rotR a (c, s)) (P - M') with hAdef
  have hA : A ≤ S31Classes.Depth P.1 P.2 c s M.1 M.2 := by
    rw [hAdef]
    simp only [S31Classes.Depth, dotR, M', Prod.fst_sub, Prod.snd_sub]
    have u1 := le_abs_self (((M.1 : ℝ) - P.1) * c + ((M.2 : ℝ) - P.2) * s)
    have u2 := neg_le_abs (((M.1 : ℝ) - P.1) * c + ((M.2 : ℝ) - P.2) * s)
    have u3 := le_abs_self (-((M.1 : ℝ) - P.1) * s + ((M.2 : ℝ) - P.2) * c)
    have u4 := neg_le_abs (-((M.1 : ℝ) - P.1) * s + ((M.2 : ℝ) - P.2) * c)
    have u5 := le_max_left |((M.1 : ℝ) - P.1) * c + ((M.2 : ℝ) - P.2) * s|
      |-((M.1 : ℝ) - P.1) * s + ((M.2 : ℝ) - P.2) * c|
    have u6 := le_max_right |((M.1 : ℝ) - P.1) * c + ((M.2 : ℝ) - P.2) * s|
      |-((M.1 : ℝ) - P.1) * s + ((M.2 : ℝ) - P.2) * c|
    interval_cases a <;> simp only [rotR] <;> linarith
  simp only [rotR, dotR, Z', Prod.fst_sub, Prod.snd_sub] at g0 g1 g2 g3
  refine lt_of_lt_of_le ?_ hA
  simp only [S31Classes.Depth]
  exact max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-! ## Base half-planes: the walls and the owner clip -/

/-- `2 X (1 + t²)` as a quadratic in `t`, for the corner coordinate `X = r` (`hi = false`) or `X = U − r`
(`hi = true`), where `r = D (c + s)/2`. -/
def cornerQ (D U : ℤ) (hi : Bool) : ℤ × ℤ × ℤ := if hi then (2 * U + D, -2 * D, 2 * U - D) else (-D, 2 * D, D)

noncomputable def corner (hi : Bool) (r U : ℝ) : ℝ := if hi then U - r else r

theorem cornerQ_eval (D U : ℤ) (hi : Bool) {c s t : ℝ} (pc : c * (1 + t ^ 2) = 1 - t ^ 2)
    (ps : s * (1 + t ^ 2) = 2 * t) :
    ((cornerQ D U hi).1 : ℝ) * t ^ 2 + (cornerQ D U hi).2.1 * t + (cornerQ D U hi).2.2 =
      2 * (1 + t ^ 2) * corner hi (D * (c + s) / 2) U := by
  cases hi
  · simp only [cornerQ, corner]; push_cast
    linear_combination (-(D : ℝ)) * pc + (-(D : ℝ)) * ps
  · simp only [cornerQ, corner]; push_cast
    linear_combination (D : ℝ) * pc + (D : ℝ) * ps

theorem corner_bound (a : ℤ) {r U x : ℝ} (hlo : r ≤ x) (hhi : x ≤ U - r) :
    (a : ℝ) * x ≤ a * corner (decide (0 ≤ a)) r U := by
  by_cases ha : 0 ≤ a
  · simp only [corner, ha, decide_true, ite_true]
    exact mul_le_mul_of_nonneg_left hhi (by exact_mod_cast ha)
  · simp only [corner, ha, decide_false, ite_false, Bool.false_eq_true]
    have : (a : ℝ) < 0 := by exact_mod_cast not_le.mp ha
    nlinarith

/-- A wall half-plane `a x + b y ≤ κ`: it holds at the worst corner of `[r, U − r]²` for every frame in the bin. -/
def wallOK (D : ℕ) (U : ℤ) (N k : ℕ) (h : HP) : Bool :=
  binQuadOK N k (2 * h.k - h.a * (cornerQ D U (decide (0 ≤ h.a))).1 - h.b * (cornerQ D U (decide (0 ≤ h.b))).1)
    (-h.a * (cornerQ D U (decide (0 ≤ h.a))).2.1 - h.b * (cornerQ D U (decide (0 ≤ h.b))).2.1)
    (2 * h.k - h.a * (cornerQ D U (decide (0 ≤ h.a))).2.2 - h.b * (cornerQ D U (decide (0 ≤ h.b))).2.2)

theorem wallOK_sound {D : ℕ} {U : ℤ} {N k : ℕ} {h : HP} (hN : 0 < N) (hw : wallOK D U N k h = true) {c s : ℝ}
    (hb : InBin N k c s) {X : ℝ × ℝ} (hx0 : (D : ℝ) * (c + s) / 2 ≤ X.1) (hx1 : X.1 ≤ U - D * (c + s) / 2)
    (hy0 : (D : ℝ) * (c + s) / 2 ≤ X.2) (hy1 : X.2 ≤ U - D * (c + s) / 2) : h.Holds X := by
  obtain ⟨t0, t1⟩ := hb.t_bounds
  obtain ⟨pc, ps⟩ := hb.param
  set t := s / (1 + c)
  have q := binQuadOK_sound hN hw t0 t1
  have ex := cornerQ_eval D U (decide (0 ≤ h.a)) pc ps
  have ey := cornerQ_eval D U (decide (0 ≤ h.b)) pc ps
  push_cast at q ex ey
  set r : ℝ := D * (c + s) / 2
  set cx := corner (decide (0 ≤ h.a)) r U
  set cy := corner (decide (0 ≤ h.b)) r U
  have hpos : 0 < 2 * (1 + t ^ 2) := by positivity
  have hq : 0 ≤ ((h.k : ℝ) - h.a * cx - h.b * cy) * (2 * (1 + t ^ 2)) := by
    have e : ((h.k : ℝ) - h.a * cx - h.b * cy) * (2 * (1 + t ^ 2)) =
        (2 * (h.k : ℝ) - h.a * (cornerQ D U (decide (0 ≤ h.a))).1 - h.b * (cornerQ D U (decide (0 ≤ h.b))).1) * t ^ 2
        + (-(h.a : ℝ) * (cornerQ D U (decide (0 ≤ h.a))).2.1 - h.b * (cornerQ D U (decide (0 ≤ h.b))).2.1) * t
        + (2 * (h.k : ℝ) - h.a * (cornerQ D U (decide (0 ≤ h.a))).2.2 - h.b * (cornerQ D U (decide (0 ≤ h.b))).2.2) := by
      linear_combination (h.a : ℝ) * ex + (h.b : ℝ) * ey
    rw [e]; exact q
  have hk := nonneg_of_mul_pos hpos hq
  have bx := corner_bound h.a hx0 hx1
  have byy := corner_bound h.b hy0 hy1
  simp only [HP.Holds]
  linarith

/-- An owner-clip half-plane `a x + b y ≤ κ`: `n·(P − M) ≤ κ − n·M` holds on the origin square. -/
def ownOK (D N k : ℕ) (M : ℤ × ℤ) (h : HP) : Bool := axisOK D N k ⟨h.a, h.b, h.k - (h.a * M.1 + h.b * M.2)⟩

theorem ownOK_sound {D N k : ℕ} {M : ℤ × ℤ} {h : HP} (hN : 0 < N) (ho : ownOK D N k M h = true) {c s : ℝ}
    (hb : InBin N k c s) {X : ℝ × ℝ} (hM : ((M.1 : ℝ), (M.2 : ℝ)) ∈ Sq D X c s) : h.Holds X := by
  have hsq : X - ((M.1 : ℝ), (M.2 : ℝ)) ∈ Sq D 0 c s := by
    simp only [Sq, Set.mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero] at hM ⊢
    obtain ⟨h1, h2⟩ := hM
    constructor
    · rw [← abs_neg]; convert h1 using 2; ring
    · rw [← abs_neg]; convert h2 using 2; ring
  have := axisOK_sound hN ho hb _ hsq
  simp only [HP.Holds, Prod.fst_sub, Prod.snd_sub] at this ⊢
  push_cast at this
  linarith

/-! ## Farkas leaves and case trees -/

/-- `g` is a nonnegative combination of two constraints, with the right bound (multipliers by Cramer's rule). -/
def pairOK (ci cj : HP) (g : ℚ × ℚ × ℚ) : Bool :=
  (decide (0 < (ci.a * cj.b - ci.b * cj.a : ℚ)) && decide (0 ≤ g.1 * cj.b - g.2.1 * cj.a) &&
      decide (0 ≤ ci.a * g.2.1 - ci.b * g.1) &&
      decide ((g.1 * cj.b - g.2.1 * cj.a) * ci.k + (ci.a * g.2.1 - ci.b * g.1) * cj.k ≤
        (ci.a * cj.b - ci.b * cj.a : ℚ) * g.2.2)) ||
  (decide ((ci.a * cj.b - ci.b * cj.a : ℚ) < 0) && decide (g.1 * cj.b - g.2.1 * cj.a ≤ 0) &&
      decide (ci.a * g.2.1 - ci.b * g.1 ≤ 0) &&
      decide ((ci.a * cj.b - ci.b * cj.a : ℚ) * g.2.2 ≤
        (g.1 * cj.b - g.2.1 * cj.a) * ci.k + (ci.a * g.2.1 - ci.b * g.1) * cj.k))

/-- The goal half-plane `g` holds at `P`. -/
def QHolds (g : ℚ × ℚ × ℚ) (P : ℝ × ℝ) : Prop := (g.1 : ℝ) * P.1 + (g.2.1 : ℝ) * P.2 ≤ g.2.2

theorem pairOK_sound {ci cj : HP} {g : ℚ × ℚ × ℚ} (h : pairOK ci cj g = true) {P : ℝ × ℝ} (hi : ci.Holds P)
    (hj : cj.Holds P) : QHolds g P := by
  simp only [HP.Holds] at hi hj
  simp only [QHolds]
  have e : ((ci.a * cj.b - ci.b * cj.a : ℚ) : ℝ) * ((g.1 : ℝ) * P.1 + (g.2.1 : ℝ) * P.2) =
      ((g.1 * cj.b - g.2.1 * cj.a : ℚ) : ℝ) * ((ci.a : ℝ) * P.1 + ci.b * P.2) +
        ((ci.a * g.2.1 - ci.b * g.1 : ℚ) : ℝ) * ((cj.a : ℝ) * P.1 + cj.b * P.2) := by
    push_cast; ring
  simp only [pairOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hd, hp⟩, hq⟩, hb⟩ | ⟨⟨⟨hd, hp⟩, hq⟩, hb⟩
  · have hd' : (0 : ℝ) < ((ci.a * cj.b - ci.b * cj.a : ℚ) : ℝ) := by exact_mod_cast hd
    have hp' : (0 : ℝ) ≤ ((g.1 * cj.b - g.2.1 * cj.a : ℚ) : ℝ) := by exact_mod_cast hp
    have hq' : (0 : ℝ) ≤ ((ci.a * g.2.1 - ci.b * g.1 : ℚ) : ℝ) := by exact_mod_cast hq
    have hb' : ((g.1 * cj.b - g.2.1 * cj.a : ℚ) : ℝ) * ci.k + ((ci.a * g.2.1 - ci.b * g.1 : ℚ) : ℝ) * cj.k ≤
        ((ci.a * cj.b - ci.b * cj.a : ℚ) : ℝ) * g.2.2 := by exact_mod_cast hb
    have m1 := mul_le_mul_of_nonneg_left hi hp'
    have m2 := mul_le_mul_of_nonneg_left hj hq'
    exact le_of_mul_le_mul_left (by rw [e]; linarith) hd'
  · have hd' : ((ci.a * cj.b - ci.b * cj.a : ℚ) : ℝ) < 0 := by exact_mod_cast hd
    have hp' : ((g.1 * cj.b - g.2.1 * cj.a : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hp
    have hq' : ((ci.a * g.2.1 - ci.b * g.1 : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hq
    have hb' : ((ci.a * cj.b - ci.b * cj.a : ℚ) : ℝ) * g.2.2 ≤
        ((g.1 * cj.b - g.2.1 * cj.a : ℚ) : ℝ) * ci.k + ((ci.a * g.2.1 - ci.b * g.1 : ℚ) : ℝ) * cj.k := by
      exact_mod_cast hb
    have m1 := mul_le_mul_of_nonpos_left hi hp'
    have m2 := mul_le_mul_of_nonpos_left hj hq'
    have : ((ci.a * cj.b - ci.b * cj.a : ℚ) : ℝ) * g.2.2 ≤
        ((ci.a * cj.b - ci.b * cj.a : ℚ) : ℝ) * ((g.1 : ℝ) * P.1 + (g.2.1 : ℝ) * P.2) := by rw [e]; linarith
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_neg_left hcon hd'
    linarith

/-- Three constraints with no common point: their normals' null vector, all of one sign, gives a negative bound. -/
def emptyOK (ci cj cl : HP) : Bool :=
  (decide (0 ≤ cj.a * cl.b - cj.b * cl.a) && decide (0 ≤ cl.a * ci.b - cl.b * ci.a) &&
      decide (0 ≤ ci.a * cj.b - ci.b * cj.a) &&
      decide ((cj.a * cl.b - cj.b * cl.a) * ci.k + (cl.a * ci.b - cl.b * ci.a) * cj.k +
        (ci.a * cj.b - ci.b * cj.a) * cl.k < 0)) ||
  (decide (cj.a * cl.b - cj.b * cl.a ≤ 0) && decide (cl.a * ci.b - cl.b * ci.a ≤ 0) &&
      decide (ci.a * cj.b - ci.b * cj.a ≤ 0) &&
      decide (0 < (cj.a * cl.b - cj.b * cl.a) * ci.k + (cl.a * ci.b - cl.b * ci.a) * cj.k +
        (ci.a * cj.b - ci.b * cj.a) * cl.k))

theorem emptyOK_sound {ci cj cl : HP} (h : emptyOK ci cj cl = true) {P : ℝ × ℝ} (hi : ci.Holds P)
    (hj : cj.Holds P) (hl : cl.Holds P) : False := by
  simp only [HP.Holds] at hi hj hl
  have e : (((cj.a * cl.b - cj.b * cl.a : ℤ) : ℝ)) * ((ci.a : ℝ) * P.1 + ci.b * P.2) +
      ((cl.a * ci.b - cl.b * ci.a : ℤ) : ℝ) * ((cj.a : ℝ) * P.1 + cj.b * P.2) +
      ((ci.a * cj.b - ci.b * cj.a : ℤ) : ℝ) * ((cl.a : ℝ) * P.1 + cl.b * P.2) = 0 := by
    push_cast; ring
  simp only [emptyOK, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, hb⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, hb⟩
  · have h1' : (0 : ℝ) ≤ ((cj.a * cl.b - cj.b * cl.a : ℤ) : ℝ) := by exact_mod_cast h1
    have h2' : (0 : ℝ) ≤ ((cl.a * ci.b - cl.b * ci.a : ℤ) : ℝ) := by exact_mod_cast h2
    have h3' : (0 : ℝ) ≤ ((ci.a * cj.b - ci.b * cj.a : ℤ) : ℝ) := by exact_mod_cast h3
    have hb' : ((cj.a * cl.b - cj.b * cl.a : ℤ) : ℝ) * ci.k + ((cl.a * ci.b - cl.b * ci.a : ℤ) : ℝ) * cj.k +
        ((ci.a * cj.b - ci.b * cj.a : ℤ) : ℝ) * cl.k < 0 := by exact_mod_cast hb
    have m1 := mul_le_mul_of_nonneg_left hi h1'
    have m2 := mul_le_mul_of_nonneg_left hj h2'
    have m3 := mul_le_mul_of_nonneg_left hl h3'
    linarith
  · have h1' : ((cj.a * cl.b - cj.b * cl.a : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2' : ((cl.a * ci.b - cl.b * ci.a : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h2
    have h3' : ((ci.a * cj.b - ci.b * cj.a : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h3
    have hb' : 0 < ((cj.a * cl.b - cj.b * cl.a : ℤ) : ℝ) * ci.k + ((cl.a * ci.b - cl.b * ci.a : ℤ) : ℝ) * cj.k +
        ((ci.a * cj.b - ci.b * cj.a : ℤ) : ℝ) * cl.k := by exact_mod_cast hb
    have m1 := mul_le_mul_of_nonpos_left hi h1'
    have m2 := mul_le_mul_of_nonpos_left hj h2'
    have m3 := mul_le_mul_of_nonpos_left hl h3'
    linarith

/-- A case tree: a two-constraint leaf, a three-constraint empty leaf, or a split on the ban `(z, a)` into one child
per half-plane of the ban (in the order of `ban`). -/
inductive Cert where
  | pair (i j : ℕ)
  | empty (i j l : ℕ)
  | split (z a : ℕ) (c0 c1 c2 c3 c4 c5 : Cert)
deriving Inhabited

/-- The reversed half-plane `a x + b y ≥ k`. -/
def HP.neg (h : HP) : HP := ⟨-h.a, -h.b, -h.k⟩

def Cert.check (N k : ℕ) (M : ℤ × ℤ) (marks : List (ℤ × ℤ)) (g : ℚ × ℚ × ℚ) : Cert → List HP → Bool
  | .pair i j, cons => pairOK (cons.getD i default) (cons.getD j default) g
  | .empty i j l, cons => emptyOK (cons.getD i default) (cons.getD j default) (cons.getD l default)
  | .split z a c0 c1 c2 c3 c4 c5, cons =>
    decide (z < marks.length) && decide (a < 4) && banValid N k M (marks.getD z (0, 0)) a &&
      decide ((ban N k M (marks.getD z (0, 0)) a).length = 6) &&
      c0.check N k M marks g (cons ++ [((ban N k M (marks.getD z (0, 0)) a).getD 0 default).neg]) &&
      c1.check N k M marks g (cons ++ [((ban N k M (marks.getD z (0, 0)) a).getD 1 default).neg]) &&
      c2.check N k M marks g (cons ++ [((ban N k M (marks.getD z (0, 0)) a).getD 2 default).neg]) &&
      c3.check N k M marks g (cons ++ [((ban N k M (marks.getD z (0, 0)) a).getD 3 default).neg]) &&
      c4.check N k M marks g (cons ++ [((ban N k M (marks.getD z (0, 0)) a).getD 4 default).neg]) &&
      c5.check N k M marks g (cons ++ [((ban N k M (marks.getD z (0, 0)) a).getD 5 default).neg])

theorem holds_getD {cons : List HP} {P : ℝ × ℝ} (h : ∀ c ∈ cons, c.Holds P) (i : ℕ) :
    (cons.getD i default).Holds P := by
  rw [List.getD_eq_getElem?_getD]
  cases hc : cons[i]? with
  | none =>
    change (((0 : ℤ) : ℝ)) * P.1 + ((0 : ℤ) : ℝ) * P.2 ≤ ((0 : ℤ) : ℝ)
    simp
  | some c => exact h c (List.mem_of_getElem? hc)

/-- No usable ban holds at `P`. -/
def NoBan (N k : ℕ) (M : ℤ × ℤ) (marks : List (ℤ × ℤ)) (P : ℝ × ℝ) : Prop :=
  ∀ z < marks.length, ∀ a < 4, banValid N k M (marks.getD z (0, 0)) a = true →
    ¬ InBan (ban N k M (marks.getD z (0, 0)) a) P

theorem Cert.check_sound {N k : ℕ} {M : ℤ × ℤ} {marks : List (ℤ × ℤ)} {g : ℚ × ℚ × ℚ} {P : ℝ × ℝ}
    (hnb : NoBan N k M marks P) :
    ∀ (C : Cert) (cons : List HP), C.check N k M marks g cons = true → (∀ h ∈ cons, h.Holds P) → QHolds g P
  | .pair i j, cons, hc, hcons => pairOK_sound hc (holds_getD hcons i) (holds_getD hcons j)
  | .empty i j l, cons, hc, hcons =>
    (emptyOK_sound hc (holds_getD hcons i) (holds_getD hcons j) (holds_getD hcons l)).elim
  | .split z a c0 c1 c2 c3 c4 c5, cons, hc, hcons => by
    simp only [Cert.check, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hz, ha⟩, hv⟩, h6⟩, m0⟩, m1⟩, m2⟩, m3⟩, m4⟩, m5⟩ := hc
    have hnot := hnb z hz a ha hv
    set B := ban N k M (marks.getD z (0, 0)) a
    simp only [InBan, not_forall, not_lt] at hnot
    obtain ⟨h, hB, hle⟩ := hnot
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hB
    have hneg : (B.getD j default).neg.Holds P := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      simp only [HP.neg, HP.Holds]; push_cast; linarith
    have ext : ∀ x, ∀ c ∈ cons ++ [x], x.Holds P → c.Holds P := by
      intro x c hc hx
      rcases List.mem_append.1 hc with hc | hc
      · exact hcons c hc
      · rw [List.mem_singleton.1 hc]; exact hx
    rw [h6] at hj
    interval_cases j
    · exact Cert.check_sound hnb c0 _ m0 (fun c hc => ext _ c hc hneg)
    · exact Cert.check_sound hnb c1 _ m1 (fun c hc => ext _ c hc hneg)
    · exact Cert.check_sound hnb c2 _ m2 (fun c hc => ext _ c hc hneg)
    · exact Cert.check_sound hnb c3 _ m3 (fun c hc => ext _ c hc hneg)
    · exact Cert.check_sound hnb c4 _ m4 (fun c hc => ext _ c hc hneg)
    · exact Cert.check_sound hnb c5 _ m5 (fun c hc => ext _ c hc hneg)

/-! ## One starting polygon, and a whole table -/

/-- The certificate for one bin and tile: base half-planes, the exact polygon `P''`, one tree per edge of `P''`. -/
structure PolyCert where
  base : List HP
  verts : List (ℚ × ℚ)
  certs : List Cert
deriving Inhabited

def allZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allZip f as bs
  | _, _ => false

theorem allZip_sound {α β : Type} {f : α → β → Bool} :
    ∀ {as : List α} {bs : List β}, allZip f as bs = true → ∀ a ∈ as, ∃ b, f a b = true
  | [], [], _, a, ha => by simp at ha
  | x :: as, y :: bs, h, a, ha => by
    simp only [allZip, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨y, h.1⟩
    · exact allZip_sound h.2 a ha
  | [], _ :: _, h, _, _ => by simp [allZip] at h
  | _ :: _, [], h, _, _ => by simp [allZip] at h

/-- The check for the table polygon `P` of one bin and tile (mark `M`). -/
def polyOK (D : ℕ) (U : ℤ) (N k : ℕ) (M : ℤ × ℤ) (marks : List (ℤ × ℤ)) (P : Poly) (pc : PolyCert) : Bool :=
  fanQ P.toQ && fanQ pc.verts &&
    pc.verts.all (fun v => (closedPairs P.toQ).all fun ab => decide (0 ≤ crossQ ab.1 ab.2 v)) &&
    pc.base.all (fun h => wallOK D U N k h || ownOK D N k M h) &&
    allZip (fun ab C => C.check N k M marks (edgeQ ab.1 ab.2) pc.base) (closedPairs pc.verts) pc.certs

theorem polyOK_sound {D : ℕ} {U : ℤ} {N k : ℕ} {M : ℤ × ℤ} {marks : List (ℤ × ℤ)} {P : Poly} {pc : PolyCert}
    (hN : 0 < N) (hok : polyOK D U N k M marks P pc = true) {c s : ℝ} (hb : InBin N k c s) {X : ℝ × ℝ}
    (hx0 : (D : ℝ) * (c + s) / 2 ≤ X.1) (hx1 : X.1 ≤ U - D * (c + s) / 2)
    (hy0 : (D : ℝ) * (c + s) / 2 ≤ X.2) (hy1 : X.2 ≤ U - D * (c + s) / 2)
    (hM : ((M.1 : ℝ), (M.2 : ℝ)) ∈ Sq D X c s) (hnb : NoBan N k M marks X) : X ∈ P.region := by
  simp only [polyOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨hfP, hfV⟩, hVin⟩, hbase⟩, hcerts⟩ := hok
  have hbaseX : ∀ h ∈ pc.base, h.Holds X := fun h hh =>
    (hbase h hh).elim (fun hw => wallOK_sound hN hw hb hx0 hx1 hy0 hy1) (fun ho => ownOK_sound hN ho hb hM)
  have hvert : ∀ v ∈ pc.verts, toR v ∈ P.region := by
    intro v hv
    exact mem_hull_of_fanQ (S := {x | ∃ w ∈ P, x = ((w.1 : ℝ), (w.2 : ℝ))}) (fun u hu => Poly.toR_mem hu) hfP
      (fun ab hab => by rw [crossR_toR]; exact_mod_cast hVin v hv ab hab)
  have hX := mem_hull_of_fanQ (S := P.region) hvert hfV (fun ab hab => by
    obtain ⟨C, hC⟩ := allZip_sound hcerts ab hab
    exact (edgeQ_iff ab.1 ab.2 X).1 (Cert.check_sound hnb C pc.base hC hbaseX))
  have hc : Convex ℝ P.region := convex_convexHull ℝ _
  rwa [hc.convexHull_eq] at hX

/-- The marks of a table: the first vertex of each seed. -/
def tableMarks (T : Table) : List (ℤ × ℤ) := T.seed.map fun P => P.headD (0, 0)

/-- The check for all starting polygons of a table. -/
def coverOK (T : Table) (cs : List (List PolyCert)) : Bool :=
  decide (T.U = 6 * T.D) && decide (0 < T.B) &&
    (List.range T.B).all fun k => (List.range T.Z).all fun i =>
      polyOK T.D T.U T.B k ((tableMarks T).getD i (0, 0)) (tableMarks T) (T.initOf k i) ((cs.getD k []).getD i default)

/-- **What the starting polygons promise**, in grid units: a centre `X` with its frame in bin `k`, inside the walls,
holding its mark in its closed square, and with no mark strictly nearer than its own, lies in its polygon. -/
def InitCovers (T : Table) : Prop :=
  ∀ k < T.B, ∀ i < T.Z, ∀ c s : ℝ, InBin T.B k c s → ∀ X : ℝ × ℝ,
    (T.D : ℝ) * (c + s) / 2 ≤ X.1 → X.1 ≤ 6 * T.D - T.D * (c + s) / 2 →
    (T.D : ℝ) * (c + s) / 2 ≤ X.2 → X.2 ≤ 6 * T.D - T.D * (c + s) / 2 →
    ((((tableMarks T).getD i (0, 0)).1 : ℝ), (((tableMarks T).getD i (0, 0)).2 : ℝ)) ∈ Sq T.D X c s →
    (∀ z < (tableMarks T).length,
      ¬ S31Classes.Depth X.1 X.2 c s ((tableMarks T).getD z (0, 0)).1 ((tableMarks T).getD z (0, 0)).2 <
        S31Classes.Depth X.1 X.2 c s ((tableMarks T).getD i (0, 0)).1 ((tableMarks T).getD i (0, 0)).2) →
    X ∈ (T.initOf k i).region

theorem initCovers_of_coverOK {T : Table} {cs : List (List PolyCert)} (h : coverOK T cs = true) : InitCovers T := by
  intro k hk i hi c s hb X hx0 hx1 hy0 hy1 hM hnear
  simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hU, hB⟩, hall⟩ := h
  have hU' : (T.U : ℝ) = 6 * T.D := by rw [hU]; push_cast; ring
  refine polyOK_sound hB (hall k hk i hi) hb hx0 (by rw [hU']; exact hx1) hy0 (by rw [hU']; exact hy1) hM ?_
  intro z hz a ha hv hin
  exact hnear z hz (ban_sound hB hb ha hv hin)

/-! ## Reading a certificate file

Integers separated by whitespace: `B Z`, then for each bin and tile: `nb`, `nb` half-planes `a b k`, `nv`, `nv`
vertices `xn xd yn yd`, then `nv` trees (`0 i j`, `1 i j l`, or `2 z a` and six trees). The parser is not part of
what is trusted: `coverOK` checks whatever it returns. -/

instance : Inhabited (Reader Cert) := ⟨failure⟩

partial def Reader.cert : Reader Cert := do
  let tag ← Reader.nat
  match tag with
  | 0 => do
    let i ← Reader.nat
    let j ← Reader.nat
    pure (.pair i j)
  | 1 => do
    let i ← Reader.nat
    let j ← Reader.nat
    let l ← Reader.nat
    pure (.empty i j l)
  | 2 => do
    let z ← Reader.nat
    let a ← Reader.nat
    let c0 ← Reader.cert
    let c1 ← Reader.cert
    let c2 ← Reader.cert
    let c3 ← Reader.cert
    let c4 ← Reader.cert
    let c5 ← Reader.cert
    pure (.split z a c0 c1 c2 c3 c4 c5)
  | _ => failure

def Reader.rat : Reader ℚ := do
  let n ← Reader.int
  let d ← Reader.nat
  if d = 0 then failure else pure ((n : ℚ) / (d : ℚ))

def Reader.polyCert : Reader PolyCert := do
  let nb ← Reader.nat
  let base ← (List.range nb).mapM fun _ => Reader.hp
  let nv ← Reader.nat
  let verts ← (List.range nv).mapM fun _ => do pure (← Reader.rat, ← Reader.rat)
  let certs ← (List.range nv).mapM fun _ => Reader.cert
  pure ⟨base, verts, certs⟩

def parseCerts (text : String) : Option (List (List PolyCert)) := do
  let xs ← ints text
  let (r, rest) ← (show Reader (List (List PolyCert)) from do
    let B ← Reader.nat
    let Z ← Reader.nat
    (List.range B).mapM fun _ => (List.range Z).mapM fun _ => Reader.polyCert).run xs
  if rest.isEmpty then some r else none

/-- Both files parse and the cover check passes. -/
def coverText (tableText certText : String) : Bool :=
  match parseTable tableText, parseCerts certText with
  | some T, some cs => coverOK T cs
  | _, _ => false

theorem initCovers_of_coverText {tableText certText : String} (h : coverText tableText certText = true) :
    ∃ T, parseTable tableText = some T ∧ InitCovers T := by
  unfold coverText at h
  cases hT : parseTable tableText with
  | none => rw [hT] at h; simp at h
  | some T =>
    cases hc : parseCerts certText with
    | none => rw [hT, hc] at h; simp at h
    | some cs =>
      rw [hT, hc] at h
      exact ⟨T, rfl, initCovers_of_coverOK h⟩

/-! ## From `ClassFree`'s hypotheses to a fitting placement (`TableCovers`) -/

section Cover

open S31Classes

/-- The bin of a first-quadrant unit frame: `⌊B t⌋`, capped at `B − 1` (for `t = 1`). -/
noncomputable def binOf (B : ℕ) (c s : ℝ) : ℕ := min ⌊(B : ℝ) * (s / (1 + c))⌋₊ (B - 1)

theorem binOf_spec {B : ℕ} (hB : 0 < B) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    binOf B c s < B ∧ InBin B (binOf B c s) c s := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have h1c : 0 < 1 + c := by linarith
  have hs1 : s ≤ 1 := by nlinarith
  set t := s / (1 + c) with ht
  have ht0 : 0 ≤ t := div_nonneg hs h1c.le
  have ht1 : t ≤ 1 := (div_le_one h1c).2 (by linarith)
  have hBt : 0 ≤ (B : ℝ) * t := by positivity
  refine ⟨lt_of_le_of_lt (min_le_right _ _) (by omega), hcs, hc, hs, ?_, ?_⟩
  · rw [div_le_iff₀ hB']
    have : ((binOf B c s : ℕ) : ℝ) ≤ ⌊(B : ℝ) * t⌋₊ := by exact_mod_cast min_le_left _ _
    have := Nat.floor_le hBt
    linarith
  · rw [le_div_iff₀ hB']
    rcases le_total ⌊(B : ℝ) * t⌋₊ (B - 1) with hle | hle
    · have hk : binOf B c s = ⌊(B : ℝ) * t⌋₊ := min_eq_left hle
      rw [hk]
      have := Nat.lt_floor_add_one ((B : ℝ) * t)
      linarith
    · have hk : binOf B c s = B - 1 := min_eq_right hle
      rw [hk]
      have : ((B - 1 : ℕ) : ℝ) + 1 = B := by
        have : 1 ≤ B := hB
        push_cast [Nat.cast_sub this]; ring
      rw [this]
      nlinarith

/-- A box inside `[0, 6]²` keeps its centre `(c + s)/2` away from each wall: its unit square's corners are in it. -/
theorem box_walls {σ cx cy c s : ℝ} (hσ : 1 < σ) (hcs : c ^ 2 + s ^ 2 = 1)
    (hin : ∀ px py : ℝ, InBox σ cx cy c s px py → 0 ≤ px ∧ px ≤ 6 ∧ 0 ≤ py ∧ py ≤ 6) :
    (c + s) / 2 ≤ cx ∧ cx ≤ 6 - (c + s) / 2 ∧ (c + s) / 2 ≤ cy ∧ cy ≤ 6 - (c + s) / 2 := by
  have corner : ∀ a b : ℝ, |a| = 1 / 2 → |b| = 1 / 2 → InBox σ cx cy c s (cx + a * c - b * s) (cy + a * s + b * c) := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · have : (cx + a * c - b * s - cx) * c + (cy + a * s + b * c - cy) * s = a := by linear_combination a * hcs
      rw [this, ha]; linarith
    · have : -(cx + a * c - b * s - cx) * s + (cy + a * s + b * c - cy) * c = b := by linear_combination b * hcs
      rw [this, hb]; linarith
  have h1 := (hin _ _ (corner (-1 / 2) (1 / 2) (by norm_num [abs_of_neg]) (by norm_num))).1
  have h2 := (hin _ _ (corner (1 / 2) (-1 / 2) (by norm_num) (by norm_num [abs_of_neg]))).2.1
  have h3 := (hin _ _ (corner (-1 / 2) (-1 / 2) (by norm_num [abs_of_neg]) (by norm_num [abs_of_neg]))).2.2.1
  have h4 := (hin _ _ (corner (1 / 2) (1 / 2) (by norm_num) (by norm_num))).2.2.2
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The closed square of side `D` at `D p` is the unit square at `p`, scaled by `D`. -/
theorem sq_scale {D : ℝ} (hD : 0 < D) {p : ℝ × ℝ} {c s : ℝ} {x y : ℝ} :
    (D * x, D * y) ∈ Sq D (D * p.1, D * p.2) c s ↔ InUnitSquare p.1 p.2 c s x y := by
  simp only [Sq, Set.mem_ofPred_eq, InUnitSquare]
  have e1 : (D * x - D * p.1) * c + (D * y - D * p.2) * s = D * ((x - p.1) * c + (y - p.2) * s) := by ring
  have e2 : -(D * x - D * p.1) * s + (D * y - D * p.2) * c = D * (-(x - p.1) * s + (y - p.2) * c) := by ring
  rw [e1, e2, abs_mul, abs_mul, abs_of_pos hD]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith [abs_nonneg ((x - p.1) * c + (y - p.2) * s)],
      by nlinarith [abs_nonneg (-(x - p.1) * s + (y - p.2) * c)]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by nlinarith, by nlinarith⟩

theorem depth_scale {D : ℝ} (hD : 0 ≤ D) (a b c s x y : ℝ) :
    Depth (D * a) (D * b) c s (D * x) (D * y) = D * Depth a b c s x y := by
  simp only [Depth]
  have e1 : (D * x - D * a) * c + (D * y - D * b) * s = D * ((x - a) * c + (y - b) * s) := by ring
  have e2 : -(D * x - D * a) * s + (D * y - D * b) * c = D * (-(x - a) * s + (y - b) * c) := by ring
  rw [e1, e2, abs_mul, abs_mul, abs_of_nonneg hD, mul_max_of_nonneg _ _ hD]

/-- **`TableCovers` from the starting polygons.** The tile of mark `m` is `tileOf m` (n31b's order), with inverse
`markOf`; the table's mark for that tile is `D` times `m`'s mark, and its seed is that point alone. The root query
owns the tiles of the owned marks and has at most the mirror cut `x ≤ 3D` of the class. -/
theorem tableCovers_of_init {T : Table} (hcov : InitCovers T) (hB : 0 < T.B) (hD : 0 < T.D)
    (tileOf : Fin 33 → ℕ) (markOf : ℕ → Fin 33) (hinv : ∀ m, markOf (tileOf m) = m)
    (hsurj : ∀ z < (tableMarks T).length, tileOf (markOf z) = z) (hlt : ∀ m, tileOf m < T.Z)
    (hmark : ∀ m, ((((tableMarks T).getD (tileOf m) (0, 0)).1 : ℝ) = T.D * ((markQ m).1 : ℝ)) ∧
      ((((tableMarks T).getD (tileOf m) (0, 0)).2 : ℝ) = T.D * ((markQ m).2 : ℝ)))
    (hseed : ∀ m, T.seedOf (tileOf m) = [(tableMarks T).getD (tileOf m) (0, 0)])
    {smax : ℝ} {e : ClassEntry} {root : Query}
    (hown : ∀ i ∈ root.owners, ∃ m, Owned e m ∧ tileOf m = i)
    (hpath : ∀ cut ∈ root.path, ∃ j, e.2.2 = some j ∧ cut = ⟨tileOf j, 0, 3 * (T.D : ℤ)⟩) :
    TableCovers T smax e root := by
  intro σ cx cy c s h
  obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := h
  have hD' : (0 : ℝ) < T.D := by exact_mod_cast hD
  let P : Placement := ⟨fun i => binOf T.B (c (markOf i)) (s (markOf i)),
    fun i => ((T.D : ℝ) * cx (markOf i), (T.D : ℝ) * cy (markOf i)), fun i => c (markOf i), fun i => s (markOf i)⟩
  -- the scaled mark of `m` lies in the closed square of `m`'s tile
  have hmsq : ∀ m, Owned e m → ((((tableMarks T).getD (tileOf m) (0, 0)).1 : ℝ),
      (((tableMarks T).getD (tileOf m) (0, 0)).2 : ℝ)) ∈ Sq T.D (P.centre (tileOf m)) (P.c (tileOf m)) (P.s (tileOf m)) := by
    intro m hm
    simp only [P, hinv]
    rw [(hmark m).1, (hmark m).2]
    exact (sq_scale (p := (cx m, cy m)) hD').2 (h6 m hm)
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨m, hm, rfl⟩ := hown i hi
    obtain ⟨hcs, hc, hs⟩ := h3 m hm
    obtain ⟨hk, hbin⟩ := binOf_spec hB hcs hc hs
    obtain ⟨w1, w2, w3, w4⟩ := box_walls h1 hcs (h4 m hm)
    have hbin' : InBin T.B (P.bin (tileOf m)) (P.c (tileOf m)) (P.s (tileOf m)) := by simpa [P, hinv] using hbin
    refine ⟨by simpa [P, hinv] using hk, hbin', ?_, ?_⟩
    · refine hcov _ (by simpa [P, hinv] using hk) _ (hlt m) _ _ hbin' _ ?_ ?_ ?_ ?_ (hmsq m hm) ?_
      · simp only [P, hinv]; nlinarith
      · simp only [P, hinv]; nlinarith
      · simp only [P, hinv]; nlinarith
      · simp only [P, hinv]; nlinarith
      · intro z hz
        have hz' := hsurj z hz
        set m' := markOf z
        rw [← hz', (hmark m').1, (hmark m').2, (hmark m).1, (hmark m).2]
        simp only [P, hinv]
        rw [depth_scale hD'.le, depth_scale hD'.le]
        intro hlt'
        exact h7 m hm m' (lt_of_mul_lt_mul_left hlt' hD'.le)
    · rw [hseed m]
      intro x hx
      simp only [Poly.region, List.mem_singleton, exists_eq_left, Set.ofPred_eq_eq_singleton,
        convexHull_singleton, Set.mem_singleton_iff] at hx
      rw [hx]
      exact hmsq m hm
  · intro i hi j hj hij
    obtain ⟨m, hm, rfl⟩ := hown i hi
    obtain ⟨m', hm', rfl⟩ := hown j hj
    have hne : m ≠ m' := fun h => hij (by rw [h])
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [P, hinv, Sq, Set.mem_ofPred_eq] at hx hx'
    refine h5 m m' hm hm' hne (x.1 / T.D) (x.2 / T.D) ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · have e : (x.1 / T.D - cx m) * c m + (x.2 / T.D - cy m) * s m =
          ((x.1 - T.D * cx m) * c m + (x.2 - T.D * cy m) * s m) / T.D := by field_simp
      rw [e, abs_div, abs_of_pos hD', div_lt_iff₀ hD']; nlinarith [hx.1]
    · have e : -(x.1 / T.D - cx m) * s m + (x.2 / T.D - cy m) * c m =
          (-(x.1 - T.D * cx m) * s m + (x.2 - T.D * cy m) * c m) / T.D := by field_simp
      rw [e, abs_div, abs_of_pos hD', div_lt_iff₀ hD']; nlinarith [hx.2]
    · have e : (x.1 / T.D - cx m') * c m' + (x.2 / T.D - cy m') * s m' =
          ((x.1 - T.D * cx m') * c m' + (x.2 - T.D * cy m') * s m') / T.D := by field_simp
      rw [e, abs_div, abs_of_pos hD', div_lt_iff₀ hD']; nlinarith [hx'.1]
    · have e : -(x.1 / T.D - cx m') * s m' + (x.2 / T.D - cy m') * c m' =
          (-(x.1 - T.D * cx m') * s m' + (x.2 - T.D * cy m') * c m') / T.D := by field_simp
      rw [e, abs_div, abs_of_pos hD', div_lt_iff₀ hD']; nlinarith [hx'.2]
  · intro cut hc
    obtain ⟨j, hj, rfl⟩ := hpath cut hc
    simp only [Cut.Holds, P, hinv]
    push_cast
    nlinarith [h8 j hj]
  · -- the arena: the closed unit square lies in its open box, which lies in `[0, 6]²`
    intro i hi x hx
    obtain ⟨m, hm, rfl⟩ := hown i hi
    simp only [P, hinv, Sq, Set.mem_ofPred_eq] at hx
    have hbox : InBox σ (cx m) (cy m) (c m) (s m) (x.1 / T.D) (x.2 / T.D) := by
      refine ⟨?_, ?_⟩
      · have e : (x.1 / T.D - cx m) * c m + (x.2 / T.D - cy m) * s m =
            ((x.1 - T.D * cx m) * c m + (x.2 - T.D * cy m) * s m) / T.D := by field_simp
        rw [e, abs_div, abs_of_pos hD', div_lt_iff₀ hD']; nlinarith [hx.1]
      · have e : -(x.1 / T.D - cx m) * s m + (x.2 / T.D - cy m) * c m =
            (-(x.1 - T.D * cx m) * s m + (x.2 - T.D * cy m) * c m) / T.D := by field_simp
        rw [e, abs_div, abs_of_pos hD', div_lt_iff₀ hD']; nlinarith [hx.2]
    obtain ⟨a1, a2, a3, a4⟩ := h4 m hm _ _ hbox
    have hx1 : x.1 = T.D * (x.1 / T.D) := by field_simp
    have hx2 : x.2 = T.D * (x.2 / T.D) := by field_simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hx1]; positivity
    · rw [hx1]; nlinarith
    · rw [hx2]; positivity
    · rw [hx2]; nlinarith

/-! ### The tile order, checked against the table's seeds -/

/-- Mark `m` in grid units (exact when `D` clears the denominators, which `tilesOK` checks). -/
def scaledMark (D : ℕ) (m : Fin 33) : ℤ × ℤ := (⌊(D : ℚ) * (markQ m).1⌋, ⌊(D : ℚ) * (markQ m).2⌋)

/-- The tile of mark `m`: the position of its scaled mark among the table's seeds. -/
def tileOfT (T : Table) (m : Fin 33) : ℕ := (tableMarks T).idxOf (scaledMark T.D m)

def markOfT (T : Table) (z : ℕ) : Fin 33 := ((List.finRange 33).find? fun m => tileOfT T m == z).getD 0

/-- The table's seeds are the 33 marks, each alone, and `tileOfT`, `markOfT` are inverse bijections. -/
def tilesOK (T : Table) : Bool :=
  decide (0 < T.D) && decide ((tableMarks T).length = T.Z) &&
    (List.finRange 33).all (fun m =>
      decide (tileOfT T m < T.Z) && decide (markOfT T (tileOfT T m) = m) &&
      decide (((scaledMark T.D m).1 : ℚ) = T.D * (markQ m).1) &&
      decide (((scaledMark T.D m).2 : ℚ) = T.D * (markQ m).2) &&
      decide ((tableMarks T).getD (tileOfT T m) (0, 0) = scaledMark T.D m) &&
      decide (T.seedOf (tileOfT T m) = [scaledMark T.D m])) &&
    (List.range T.Z).all (fun z => decide (tileOfT T (markOfT T z) = z))

/-- A root query for class `e`: it owns only tiles of owned marks, and its only cut is the class's mirror cut. -/
def rootOK (T : Table) (e : ClassEntry) (q : Query) : Bool :=
  q.owners.all (fun i => (List.finRange 33).any fun m => decide (m ≠ e.1) && decide (m ≠ e.2.1) && tileOfT T m == i) &&
    q.path.all (fun cut => match e.2.2 with
      | some j => decide (cut = ⟨tileOfT T j, 0, 3 * (T.D : ℤ)⟩)
      | none => false)

theorem tableCovers_of_checks {T : Table} (hcov : InitCovers T) (hB : 0 < T.B) (ht : tilesOK T = true)
    {smax : ℝ} {e : ClassEntry} {root : Query} (hr : rootOK T e root = true) : TableCovers T smax e root := by
  simp only [tilesOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
    List.mem_range] at ht
  obtain ⟨⟨⟨hD, hlen⟩, hm⟩, hz⟩ := ht
  simp only [rootOK, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    decide_eq_true_eq, beq_iff_eq] at hr
  obtain ⟨hown, hpath⟩ := hr
  refine tableCovers_of_init hcov hB hD (tileOfT T) (markOfT T) (fun m => (hm m).1.1.1.1.2)
    (fun z hz' => hz z (hlen ▸ hz')) (fun m => (hm m).1.1.1.1.1) (fun m => ?_) (fun m => ?_)
    (fun i hi => by obtain ⟨m, ⟨h1, h2⟩, h3⟩ := hown i hi; exact ⟨m, ⟨h1, h2⟩, h3⟩) (fun cut hc => ?_)
  · obtain ⟨⟨⟨⟨⟨_, _⟩, hx⟩, hy⟩, hg⟩, _⟩ := hm m
    rw [hg]
    constructor
    · have := congrArg (fun q : ℚ => (q : ℝ)) hx; push_cast at this; exact this
    · have := congrArg (fun q : ℚ => (q : ℝ)) hy; push_cast at this; exact this
  · obtain ⟨⟨_, hg⟩, hs⟩ := hm m
    rw [hg]; exact hs
  · have := hpath cut hc
    cases hj : e.2.2 with
    | none => rw [hj] at this; simp at this
    | some j => rw [hj] at this; exact ⟨j, rfl, by simpa using this⟩

/-- Table, certificate and tile order all check. -/
def tableCoverText (tableText certText : String) : Bool :=
  match parseTable tableText, parseCerts certText with
  | some T, some cs => coverOK T cs && tilesOK T
  | _, _ => false

/-- **Part 2's cover, for a table file**: every root query that `rootOK` accepts is covered. -/
theorem tableCovers_of_text {tableText certText : String} (h : tableCoverText tableText certText = true) :
    ∃ T, parseTable tableText = some T ∧
      ∀ (smax : ℝ) (e : ClassEntry) (root : Query), rootOK T e root = true → TableCovers T smax e root := by
  unfold tableCoverText at h
  cases hT : parseTable tableText with
  | none => rw [hT] at h; simp at h
  | some T =>
    cases hc : parseCerts certText with
    | none => rw [hT, hc] at h; simp at h
    | some cs =>
      rw [hT, hc] at h
      simp only [Bool.and_eq_true] at h
      have hB : 0 < T.B := by
        have := h.1; simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
      exact ⟨T, rfl, fun smax e root hr => tableCovers_of_checks (initCovers_of_coverOK h.1) hB h.2 hr⟩

end Cover

end S31Engine
