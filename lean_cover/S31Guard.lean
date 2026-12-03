import S31Tree
import S31Table

/-!
# The band guard is sound (Part 4)

Part 4 of the trusted-engine variant (`S31_LEAN_PLAN.md` §10). A guard leaf of a class tree is closed by n31b's band
guard (`verify_band`), not by the engine: at the leaf the printer gives each tile's possible (bin, box) rows
(`StateClaim`), and for six tiles one line `x = x₀` (axis 0) or `y = y₀` (axis 1) lies within the *chord floor* of
every row's box. This file proves that such a leaf query is infeasible.

**The argument.**
* *Chord floor.* For a frame `(c, s)` with `w = c + s`, a line within `D (1 + w − w²)/2` of the square's centre meets
  the closed square of side `D` in a segment of length at least `D` (`chord_axis`). Over bin `k` of `G`, `w` is at
  most `wMax G k`: `w(t) = (1 − t² + 2t)/(1 + t²)` rises up to `t = √2 − 1` and falls after, and `w ≤ √2` everywhere
  (`w_le_wMax`). `chordFloor` is `⌊D (1 + W − W²)/2⌋` at `W = wMax`, and it never exceeds the true value
  (`chordFloor_le`). It equals n31b's `chord_floor` on every bin of the replay's grids (test in `part4/`).
* *Six chords.* The six squares are disjoint and lie in the arena `[0, 6D]²`, so their chords on the line are six
  disjoint closed segments of length `D` in a segment of length `6D`, which is impossible (`six_chords`).
* *The check.* `bandOK` is `verify_band`'s test: six distinct tiles, each with rows, every row's bin below `G`, and
  `max (hi − h) < min (lo + h)` over all rows, as a pairwise test. The line is the largest `hi − h`.

**The guard leaf's claim.** `GuardClaim T q axis tiles`: the printer, given `T` and `q`, printed grid `G` and rows
`boxes` (so `StateClaim` holds, trusted as in Part 1), and `bandOK` holds for them. The replay attests it at every
guard leaf the engine leaves open; one the engine closes is an engine leaf (`EngineClaim`) instead. Under plan
§10's option 5(a), `verify_band` stays trusted Python that computes `bandOK`.

Nothing here is used by `build.sh`, `check.py` or the receipt yet.
-/

namespace S31Engine

open S31Classes

/-! ## The chord floor -/

/-- `c + s` for the frame of `t = tan(θ/2)`. -/
def wOfT (t : ℚ) : ℚ := (1 - t ^ 2 + 2 * t) / (1 + t ^ 2)

/-- A rational upper bound for `√2`: `peakW² ≥ 2`. -/
def peakW : ℚ := 14142136 / 10000000

/-- An upper bound for `c + s` on bin `k` of `B`: its value at the bin end nearer `t = √2 − 1`, or `√2` (rounded up)
for the bin that contains it. -/
def wMax (B k : ℕ) : ℚ :=
  if (((k : ℚ) + 1) / B + 1) ^ 2 ≤ 2 then wOfT (((k : ℚ) + 1) / B)
  else if 2 ≤ ((k : ℚ) / B + 1) ^ 2 then wOfT ((k : ℚ) / B)
  else peakW

/-- The chord floor of bin `k` of `B`, in grid units of `D` per unit length. -/
def chordFloor (D B k : ℕ) : ℤ := ⌊(D : ℚ) * (1 + wMax B k - wMax B k ^ 2) / 2⌋

theorem w_le_wMax {B k : ℕ} (hB : 0 < B) {c s : ℝ} (h : InBin B k c s) : c + s ≤ (wMax B k : ℝ) := by
  obtain ⟨hcs, hc, hs, hlo, hhi⟩ := h
  obtain ⟨pc, ps⟩ := frame_param hcs hc
  set t := s / (1 + c) with ht
  have ht0 : 0 ≤ t := div_nonneg hs (by linarith)
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hw : (c + s) * (1 + t ^ 2) = 1 - t ^ 2 + 2 * t := by linear_combination pc + ps
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / B := by positivity
  unfold wMax
  split_ifs with h1 h2
  · -- the bin lies below the peak: `w` rises, its largest value is at the upper end `t₁`
    set t1 : ℝ := ((k : ℝ) + 1) / B
    have h1' : (t1 + 1) ^ 2 ≤ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 h1; push_cast at this; exact this
    have htt1 : t ≤ t1 := hhi
    have hk : 0 ≤ 1 - t - t1 - t * t1 := by nlinarith
    have key : (1 - t ^ 2 + 2 * t) * (1 + t1 ^ 2) ≤ (1 - t1 ^ 2 + 2 * t1) * (1 + t ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 htt1) hk]
    have e : ((wOfT (((k : ℚ) + 1) / B) : ℚ) : ℝ) = (1 - t1 ^ 2 + 2 * t1) / (1 + t1 ^ 2) := by
      simp only [wOfT, t1]; push_cast; ring
    rw [e, le_div_iff₀ (by positivity)]
    have : (c + s) * (1 + t1 ^ 2) * (1 + t ^ 2) ≤ (1 - t1 ^ 2 + 2 * t1) * (1 + t ^ 2) := by
      rw [mul_right_comm, hw]; exact key
    exact le_of_mul_le_mul_right this hpos
  · -- the bin lies above the peak: `w` falls, its largest value is at the lower end `t₀`
    set t0 : ℝ := (k : ℝ) / B
    have h2' : 2 ≤ (t0 + 1) ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
    have htt0 : t0 ≤ t := hlo
    have hk : 0 ≤ t + t0 - 1 + t * t0 := by nlinarith
    have key : (1 - t ^ 2 + 2 * t) * (1 + t0 ^ 2) ≤ (1 - t0 ^ 2 + 2 * t0) * (1 + t ^ 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 htt0) hk]
    have e : ((wOfT ((k : ℚ) / B) : ℚ) : ℝ) = (1 - t0 ^ 2 + 2 * t0) / (1 + t0 ^ 2) := by
      simp only [wOfT, t0]; push_cast; ring
    rw [e, le_div_iff₀ (by positivity)]
    have : (c + s) * (1 + t0 ^ 2) * (1 + t ^ 2) ≤ (1 - t0 ^ 2 + 2 * t0) * (1 + t ^ 2) := by
      rw [mul_right_comm, hw]; exact key
    exact le_of_mul_le_mul_right this hpos
  · -- the bin holding the peak: `(c + s)² ≤ 2 ≤ peakW²`
    have hp : ((peakW : ℚ) : ℝ) = 14142136 / 10000000 := by simp [peakW]
    rw [hp]
    nlinarith [sq_nonneg (c - s)]

/-- The chord floor never exceeds `D (1 + w − w²)/2` on its bin. -/
theorem chordFloor_le {D B k : ℕ} (hB : 0 < B) {c s : ℝ} (h : InBin B k c s) :
    (chordFloor D B k : ℝ) ≤ D * (1 + (c + s) - (c + s) ^ 2) / 2 := by
  have hW := w_le_wMax hB h
  obtain ⟨hcs, hc, hs, -, -⟩ := h
  have hc1 : c ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  have hw1 : 1 ≤ c + s := by nlinarith
  set W : ℝ := (wMax B k : ℝ)
  have hmono : 1 + W - W ^ 2 ≤ 1 + (c + s) - (c + s) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hW) (by linarith : (0 : ℝ) ≤ W + (c + s) - 1)]
  have hfl : (chordFloor D B k : ℝ) ≤ D * (1 + W - W ^ 2) / 2 := by
    have := Int.floor_le ((D : ℚ) * (1 + wMax B k - wMax B k ^ 2) / 2)
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this
    exact this
  have hD : (0 : ℝ) ≤ D := by positivity
  calc (chordFloor D B k : ℝ) ≤ D * (1 + W - W ^ 2) / 2 := hfl
    _ ≤ D * (1 + (c + s) - (c + s) ^ 2) / 2 := by nlinarith

/-! ## A line near the centre meets the square in a segment of length at least `D` -/

/-- The unit case, for a vertical line at offset `d ≥ 0`: a segment `[y₀, y₀ + 1]` of it lies in both strips. -/
theorem chord_unit_nonneg {c s d : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) (hs : 0 ≤ s) (hd0 : 0 ≤ d)
    (hd : d ≤ (1 + (c + s) - (c + s) ^ 2) / 2) :
    ∃ y0 : ℝ, ∀ y, y0 ≤ y → y ≤ y0 + 1 → |c * d + s * y| ≤ 1 / 2 ∧ |-s * d + c * y| ≤ 1 / 2 := by
  have hc1 : c ≤ 1 := by nlinarith
  have hs1 : s ≤ 1 := by nlinarith
  -- `h = w/2 − cs`
  have hh : (1 + (c + s) - (c + s) ^ 2) / 2 = (c + s) / 2 - c * s := by nlinarith
  rw [hh] at hd
  rcases eq_or_lt_of_le hs with hs0 | hs0
  · -- `s = 0`, `c = 1`: the axis-aligned square
    subst hs0
    have : c = 1 := by nlinarith
    subst this
    refine ⟨-1 / 2, fun y hy1 hy2 => ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  rcases eq_or_lt_of_le hc with hc0 | hc0
  · subst hc0
    have : s = 1 := by nlinarith
    subst this
    refine ⟨-1 / 2, fun y hy1 hy2 => ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
  -- both strips are intervals in `y`: `[lA, lA + 1/s]` and `[lB, lB + 1/c]`
  set lA := (-1 / 2 - c * d) / s with hlA
  set lB := (-1 / 2 + s * d) / c with hlB
  have eA : s * lA = -1 / 2 - c * d := by rw [hlA]; field_simp
  have eB : c * lB = -1 / 2 + s * d := by rw [hlB]; field_simp
  -- the two cross conditions, multiplied out
  have cross1 : s * (lB + 1) ≤ 1 / 2 - c * d := by
    have : c * (s * (lB + 1)) ≤ c * (1 / 2 - c * d) := by
      have : c * (s * (lB + 1)) = s * (c * lB) + c * s := by ring
      rw [this, eB]; nlinarith
    exact le_of_mul_le_mul_left this hc0
  have cross2 : c * (lA + 1) ≤ 1 / 2 + s * d := by
    have : s * (c * (lA + 1)) ≤ s * (1 / 2 + s * d) := by
      have : s * (c * (lA + 1)) = c * (s * lA) + c * s := by ring
      rw [this, eA]; nlinarith
    exact le_of_mul_le_mul_left this hs0
  rcases le_total lA lB with hab | hab
  · refine ⟨lB, fun y hy1 hy2 => ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor
      · nlinarith [mul_le_mul_of_nonneg_left (hab.trans hy1) hs]
      · nlinarith [mul_le_mul_of_nonneg_left hy2 hs]
    · rw [abs_le]; constructor
      · nlinarith [mul_le_mul_of_nonneg_left hy1 hc]
      · nlinarith [mul_le_mul_of_nonneg_left hy2 hc]
  · refine ⟨lA, fun y hy1 hy2 => ⟨?_, ?_⟩⟩
    · rw [abs_le]; constructor
      · nlinarith [mul_le_mul_of_nonneg_left hy1 hs]
      · nlinarith [mul_le_mul_of_nonneg_left hy2 hs]
    · rw [abs_le]; constructor
      · nlinarith [mul_le_mul_of_nonneg_left (hab.trans hy1) hc]
      · nlinarith [mul_le_mul_of_nonneg_left hy2 hc]

/-- The unit case, any offset: the strips are symmetric under `(d, y) ↦ (−d, −y)`. -/
theorem chord_unit {c s d : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hd : |d| ≤ (1 + (c + s) - (c + s) ^ 2) / 2) :
    ∃ y0 : ℝ, ∀ y, y0 ≤ y → y ≤ y0 + 1 → |c * d + s * y| ≤ 1 / 2 ∧ |-s * d + c * y| ≤ 1 / 2 := by
  rcases le_total 0 d with hd0 | hd0
  · exact chord_unit_nonneg hcs hc hs hd0 (by rwa [abs_of_nonneg hd0] at hd)
  · obtain ⟨y0, hy⟩ := chord_unit_nonneg hcs hc hs (neg_nonneg.2 hd0) (by rwa [abs_of_nonpos hd0] at hd)
    refine ⟨-y0 - 1, fun y hy1 hy2 => ?_⟩
    obtain ⟨h1, h2⟩ := hy (-y) (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · have : c * d + s * y = -(c * -d + s * -y) := by ring
      rw [this, abs_neg]; exact h1
    · have : -s * d + c * y = -(-s * -d + c * -y) := by ring
      rw [this, abs_neg]; exact h2

/-- A point on the line of axis `axis` at coordinate `u`, at position `v` along it: `(u, v)` for axis 0, `(v, u)`
for axis 1. -/
def ptOn (axis : ℕ) (u v : ℝ) : ℝ × ℝ := if axis = 0 then (u, v) else (v, u)

/-- The coordinate a line of axis `axis` fixes. -/
def coordOf (axis : ℕ) (p : ℝ × ℝ) : ℝ := if axis = 0 then p.1 else p.2

/-- **The chord.** A line of either axis within `D (1 + w − w²)/2` of the centre meets the closed square of side
`D` in a segment `[a, a + D]`. -/
theorem chord_axis {D : ℝ} (hD : 0 < D) {p : ℝ × ℝ} {c s u : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c)
    (hs : 0 ≤ s) (axis : ℕ) (hd : |u - coordOf axis p| ≤ D * (1 + (c + s) - (c + s) ^ 2) / 2) :
    ∃ a : ℝ, ∀ v, a ≤ v → v ≤ a + D → ptOn axis u v ∈ Sq D p c s := by
  have hd' : |(u - coordOf axis p) / D| ≤ (1 + (c + s) - (c + s) ^ 2) / 2 := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]; linarith
  by_cases hax : axis = 0
  · simp only [coordOf, hax, ite_true] at hd'
    obtain ⟨y0, hy⟩ := chord_unit hcs hc hs hd'
    refine ⟨p.2 + D * y0, fun v hv1 hv2 => ?_⟩
    obtain ⟨h1, h2⟩ := hy ((v - p.2) / D) (by rw [le_div_iff₀ hD]; linarith)
      (by rw [div_le_iff₀ hD]; linarith)
    simp only [ptOn, hax, ite_true, Sq, Set.mem_ofPred_eq]
    have e1 : (u - p.1) * c + (v - p.2) * s = D * (c * ((u - p.1) / D) + s * ((v - p.2) / D)) := by
      field_simp
    have e2 : -(u - p.1) * s + (v - p.2) * c = D * (-s * ((u - p.1) / D) + c * ((v - p.2) / D)) := by
      field_simp
    rw [e1, e2, abs_mul, abs_mul, abs_of_pos hD]
    constructor <;> nlinarith
  · -- axis 1 is axis 0 for the frame `(s, c)`
    simp only [coordOf, hax, ite_false] at hd'
    rw [add_comm c s] at hd'
    obtain ⟨y0, hy⟩ := chord_unit (by linarith) hs hc hd'
    refine ⟨p.1 + D * y0, fun v hv1 hv2 => ?_⟩
    obtain ⟨h1, h2⟩ := hy ((v - p.1) / D) (by rw [le_div_iff₀ hD]; linarith)
      (by rw [div_le_iff₀ hD]; linarith)
    simp only [ptOn, hax, ite_false, Sq, Set.mem_ofPred_eq]
    have e1 : (v - p.1) * c + (u - p.2) * s = D * (s * ((u - p.2) / D) + c * ((v - p.1) / D)) := by
      field_simp; ring
    have e2 : -(v - p.1) * s + (u - p.2) * c = -(D * (-c * ((u - p.2) / D) + s * ((v - p.1) / D))) := by
      field_simp; ring
    rw [e1, e2, abs_neg, abs_mul, abs_mul, abs_of_pos hD]
    constructor <;> nlinarith

theorem ptOn_arena {D : ℕ} {axis : ℕ} {u v : ℝ} (h : ptOn axis u v ∈ Arena D) : 0 ≤ v ∧ v ≤ 6 * (D : ℝ) := by
  by_cases hax : axis = 0
  · simp only [ptOn, hax, ite_true, Arena, Set.mem_ofPred_eq] at h; exact ⟨h.2.2.1, h.2.2.2⟩
  · simp only [ptOn, hax, ite_false, Arena, Set.mem_ofPred_eq] at h; exact ⟨h.1, h.2.1⟩

/-! ## Six chords do not fit -/

/-- Six points of `[0, 5D]` cannot be pairwise more than `D` apart. -/
theorem six_chords {D : ℝ} (hD : 0 < D) (a : Fin 6 → ℝ) (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i + D ≤ 6 * D)
    (hsep : ∀ i j, i ≠ j → D < |a i - a j|) : False := by
  let g : Fin 6 → Fin 5 := fun i => ⟨min ⌊a i / D⌋₊ 4, by omega⟩
  obtain ⟨i, j, hij, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hgv : min ⌊a i / D⌋₊ 4 = min ⌊a j / D⌋₊ 4 := congrArg Fin.val hg
  have key : ∀ x : ℝ, 0 ≤ x → x + D ≤ 6 * D →
      ((min ⌊x / D⌋₊ 4 : ℕ) : ℝ) * D ≤ x ∧ x ≤ ((min ⌊x / D⌋₊ 4 : ℕ) : ℝ) * D + D := by
    intro x hx hx6
    have hxD : 0 ≤ x / D := div_nonneg hx hD.le
    have fl := Nat.floor_le hxD
    have fl2 := Nat.lt_floor_add_one (x / D)
    have hx5 : x / D ≤ 5 := by rw [div_le_iff₀ hD]; linarith
    rcases le_total ⌊x / D⌋₊ 4 with hm | hm
    · rw [min_eq_left hm]
      constructor
      · have := mul_le_mul_of_nonneg_right fl hD.le
        rwa [div_mul_cancel₀ x hD.ne'] at this
      · have : x < (⌊x / D⌋₊ + 1) * D := by rw [← div_lt_iff₀ hD]; exact fl2
        nlinarith
    · rw [min_eq_right hm]
      have h4 : (4 : ℝ) ≤ ⌊x / D⌋₊ := by exact_mod_cast hm
      constructor
      · have : (4 : ℝ) ≤ x / D := h4.trans fl
        rw [le_div_iff₀ hD] at this; push_cast; linarith
      · push_cast; rw [div_le_iff₀ hD] at hx5; linarith
  obtain ⟨ai1, ai2⟩ := key (a i) (h0 i) (h1 i)
  obtain ⟨aj1, aj2⟩ := key (a j) (h0 j) (h1 j)
  rw [hgv] at ai1 ai2
  have := hsep i j hij
  rcases lt_abs.1 this with h | h <;> linarith

/-! ## The band check -/

/-- The low and high end of a row's box on the line's coordinate. -/
def BoxRow.lo (axis : ℕ) (r : BoxRow) : ℤ := if axis = 0 then r.l else r.b
def BoxRow.hi (axis : ℕ) (r : BoxRow) : ℤ := if axis = 0 then r.r else r.t

/-- `verify_band`'s test: six distinct tiles, each with rows, every row's bin below `G`, and every row's
`hi − h` below every row's `lo + h`, with `h` the row's chord floor. -/
def bandOK (D G : ℕ) (boxes : ℕ → List BoxRow) (axis : ℕ) (tiles : List ℕ) : Bool :=
  let rows := tiles.flatMap boxes
  decide (axis < 2) && tiles.length == 6 && decide tiles.Nodup && tiles.all (fun t => !(boxes t).isEmpty) &&
    rows.all (fun r => decide (r.bin < G)) &&
    rows.all fun r1 => rows.all fun r2 =>
      decide (r1.hi axis - chordFloor D G r1.bin < r2.lo axis + chordFloor D G r2.bin)

/-- **A guard leaf's claim** (attested by the replay): the printer, given `T` and `q`, printed grid `G` and rows
`boxes`, and they pass `bandOK`. -/
def GuardClaim (T : Table) (q : Query) (axis : ℕ) (tiles : List ℕ) : Prop :=
  ∃ G boxes, StateClaim T q G boxes ∧ 0 < G ∧ bandOK T.D G boxes axis tiles = true

theorem exists_max_int : ∀ l : List ℤ, l ≠ [] → ∃ m ∈ l, ∀ x ∈ l, x ≤ m
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton.2 rfl, fun y hy => by rw [List.mem_singleton.1 hy]⟩
  | x :: y :: l, _ => by
    obtain ⟨m, hm, hle⟩ := exists_max_int (y :: l) (List.cons_ne_nil _ _)
    rcases le_total x m with h | h
    · exact ⟨m, List.mem_cons_of_mem _ hm, fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact h
        · exact hle z hz⟩
    · exact ⟨x, List.mem_cons_self .., fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact le_rfl
        · exact (hle z hz).trans h⟩

/-- **Part 4.** On valid rows, a guard claim with owned tiles makes the query infeasible. -/
theorem band_sound {T : Table} {q : Query} {axis : ℕ} {tiles : List ℕ} (rows : RowsValid T) (hD : 0 < T.D)
    (claim : GuardClaim T q axis tiles) (hown : ∀ t ∈ tiles, t ∈ q.owners) : ¬ Feasible T q := by
  rintro ⟨P, hP⟩
  obtain ⟨G, boxes, hst, hG, hok⟩ := claim
  have hS := hst rows P hP
  obtain ⟨-, hdisj, -, harena⟩ := hP
  simp only [bandOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at hok
  obtain ⟨⟨⟨⟨⟨hax, hlen⟩, hnd⟩, hne⟩, hbins⟩, hpair⟩ := hok
  have hD' : (0 : ℝ) < T.D := by exact_mod_cast hD
  set rws := tiles.flatMap boxes
  let top : BoxRow → ℤ := fun r => r.hi axis - chordFloor T.D G r.bin
  -- the line: the largest `hi − h`
  have hrne : rws ≠ [] := by
    obtain ⟨t, ht⟩ : ∃ t, t ∈ tiles := ⟨tiles.get ⟨0, by omega⟩, List.get_mem _ _⟩
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ (hne t ht)
    exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨t, ht, hr⟩)
  obtain ⟨m, hm, hmax⟩ := exists_max_int (rws.map top) (by simpa using hrne)
  obtain ⟨rs, hrs, rfl⟩ := List.mem_map.1 hm
  -- each tile's square meets the line in a chord `[a, a + D]`
  have hchord : ∀ t ∈ tiles, ∃ a : ℝ, ∀ v, a ≤ v → v ≤ a + T.D →
      ptOn axis (top rs) v ∈ Sq T.D (P.centre t) (P.c t) (P.s t) := by
    intro t ht
    obtain ⟨r, hr, hbin, hl, hrr, hb, htt⟩ := hS t (hown t ht)
    have hrw : r ∈ rws := List.mem_flatMap.2 ⟨t, ht, hr⟩
    have hfl := chordFloor_le (D := T.D) hG hbin
    have htop : top r ≤ top rs := hmax _ (List.mem_map.2 ⟨r, hrw, rfl⟩)
    have hlt := hpair rs hrs r hrw
    obtain ⟨hcs, hc, hs, -, -⟩ := hbin
    refine chord_axis hD' hcs hc hs axis ?_
    have hlo : ((r.lo axis : ℤ) : ℝ) ≤ coordOf axis (P.centre t) := by
      by_cases h0 : axis = 0 <;> simp [BoxRow.lo, coordOf, h0] <;> assumption
    have hhi : coordOf axis (P.centre t) ≤ ((r.hi axis : ℤ) : ℝ) := by
      by_cases h0 : axis = 0 <;> simp [BoxRow.hi, coordOf, h0] <;> assumption
    have htop' : ((r.hi axis - chordFloor T.D G r.bin : ℤ) : ℝ) ≤ ((top rs : ℤ) : ℝ) := by exact_mod_cast htop
    have hlt' : ((top rs : ℤ) : ℝ) < ((r.lo axis + chordFloor T.D G r.bin : ℤ) : ℝ) := by exact_mod_cast hlt
    push_cast at htop' hlt'
    rw [abs_le]; constructor <;> linarith
  -- six of them
  let tl : Fin 6 → ℕ := fun i => tiles.get (Fin.cast hlen.symm i)
  have htl : ∀ i, tl i ∈ tiles := fun i => List.get_mem _ _
  have hinj : ∀ i j, tl i = tl j → i = j := by
    intro i j h
    have := (List.Nodup.get_inj_iff hnd).1 h
    exact Fin.ext (by simpa using congrArg Fin.val this)
  choose a ha using fun i => hchord (tl i) (htl i)
  refine six_chords hD' a (fun i => ?_) (fun i => ?_) (fun i j hij => ?_)
  · exact (ptOn_arena (harena _ (hown _ (htl i)) (ha i (a i) le_rfl (by linarith)))).1
  · exact (ptOn_arena (harena _ (hown _ (htl i)) (ha i (a i + T.D) (by linarith) le_rfl))).2
  · by_contra hle
    have hle := not_lt.1 hle
    rw [abs_le] at hle
    set v := max (a i) (a j)
    have hi := ha i v (le_max_left _ _) (by rcases le_total (a i) (a j) with h | h <;> simp [v, h] <;> linarith)
    have hj := ha j v (le_max_right _ _) (by rcases le_total (a i) (a j) with h | h <;> simp [v, h] <;> linarith)
    have hne : tl i ≠ tl j := fun h => hij (hinj i j h)
    exact Set.disjoint_left.1 (hdisj _ (hown _ (htl i)) _ (hown _ (htl j)) hne) hi hj

/-! ## Guard leaves in the tree -/

/-- **A leaf's claim**, as the replay attests it: an engine leaf by the engine; a guard leaf by the engine when it
closes the leaf itself (`GUARD_PRE=2`), otherwise by the band guard. -/
def LeafClaim (T : Table) (q : Query) : Leaf → Prop
  | .engine .. => EngineClaim T q
  | .guard _ _ axis tiles => EngineClaim T q ∨ GuardClaim T q axis tiles

/-- Every guard leaf's tiles are owned by the root. -/
def CTree.guardsOwned (owners : List ℕ) : CTree → Bool
  | .leaf (.guard _ _ _ tiles) => tiles.all fun z => decide (z ∈ owners)
  | .leaf (.engine ..) => true
  | .node _ _ _ lo hi => lo.guardsOwned owners && hi.guardsOwned owners

theorem CTree.guardsOwned_mem {owners : List ℕ} :
    ∀ (t : CTree) (p : List Cut), t.guardsOwned owners = true → ∀ x ∈ t.leaves p,
      ∀ b s a tiles, x.1 = .guard b s a tiles → ∀ z ∈ tiles, z ∈ owners
  | .leaf (.guard b' s' a' tiles'), p, h, x, hx, b, s, a, tiles, hl, z, hz => by
    simp only [CTree.leaves, List.mem_singleton] at hx
    subst hx
    simp only [Leaf.guard.injEq] at hl
    obtain ⟨-, -, -, rfl⟩ := hl
    simp only [CTree.guardsOwned, List.all_eq_true, decide_eq_true_eq] at h
    exact h z hz
  | .leaf (.engine ..), p, _, x, hx, b, s, a, tiles, hl, z, _ => by
    simp only [CTree.leaves, List.mem_singleton] at hx
    subst hx
    cases hl
  | .node _ _ _ lo hi, p, h, x, hx, b, s, a, tiles, hl, z, hz => by
    simp only [CTree.guardsOwned, Bool.and_eq_true] at h
    simp only [CTree.leaves, List.mem_append] at hx
    rcases hx with hx | hx
    · exact CTree.guardsOwned_mem lo _ h.1 x hx b s a tiles hl z hz
    · exact CTree.guardsOwned_mem hi _ h.2 x hx b s a tiles hl z hz

/-- **Parts 3 and 4.** Valid rows, the cover at the root, a tree of the right shape whose guard tiles are owned, and
every leaf's claim give `ClassFree`. -/
theorem classFree_of_leafClaims {T : Table} {smax : ℝ} {e : ClassEntry} {root : Query} {t : CTree}
    (rows : RowsValid T) (hD : 0 < T.D) (cover : TableCovers T smax e root) (ht : t.ok T.B = true)
    (hg : t.guardsOwned root.owners = true)
    (claims : ∀ x ∈ t.leaves root.path, LeafClaim T (leafQuery root x.1 x.2) x.1) : ClassFree smax e := by
  refine classFree_of_tree cover ht fun x hx => ?_
  have hc := claims x hx
  rcases hl : x.1 with ⟨b, s, m⟩ | ⟨b, s, a, tiles⟩
  · rw [hl] at hc; exact hc rows
  · rw [hl] at hc
    rcases hc with hc | hc
    · exact hc rows
    · exact band_sound rows hD hc (fun z hz => CTree.guardsOwned_mem t _ hg x hx b s a tiles hl z hz)

/-- The table-level checks: the rows (Part 2, first half) and the grid. -/
def tableRowsOK (tableText : String) : Bool :=
  match parseTable tableText with
  | some T => rowsOK T && decide (0 < T.D)
  | none => false

/-- The class-level checks: the root line, the tree's shape and its guard tiles. -/
def classOK (tableText : String) (e : ClassEntry) (rootLine treeText : String) : Bool :=
  match parseTable tableText, parseQuery rootLine, parseTree treeText with
  | some T, some root, some t => rootOK T e root && t.ok T.B && t.guardsOwned root.owners
  | _, _, _ => false

/-- What a class's files give: the table, root query and tree they denote, and `ClassFree` once every leaf's claim
holds. -/
def FreeFromClaims (tableText rootLine treeText : String) (e : ClassEntry) : Prop :=
  ∃ T root t, parseTable tableText = some T ∧ parseQuery rootLine = some root ∧ parseTree treeText = some t ∧
    ∀ smax : ℝ, (∀ x ∈ t.leaves root.path, LeafClaim T (leafQuery root x.1 x.2) x.1) → ClassFree smax e

/-- **Parts 2–4, for files.** -/
theorem freeFromClaims_of_text {tableText certText rootLine treeText : String} {e : ClassEntry}
    (hcov : tableCoverText tableText certText = true) (hrows : tableRowsOK tableText = true)
    (h : classOK tableText e rootLine treeText = true) : FreeFromClaims tableText rootLine treeText e := by
  unfold FreeFromClaims
  obtain ⟨T, hT, hcovT⟩ := tableCovers_of_text hcov
  unfold tableRowsOK at hrows
  rw [hT] at hrows
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrows
  unfold classOK at h
  rw [hT] at h
  cases hr : parseQuery rootLine with
  | none => rw [hr] at h; simp at h
  | some root =>
    cases htr : parseTree treeText with
    | none => rw [hr, htr] at h; simp at h
    | some t =>
      rw [hr, htr] at h
      simp only [Bool.and_eq_true] at h
      exact ⟨T, root, t, hT, rfl, rfl, fun smax hl => classFree_of_leafClaims (rowsValid_of_rowsOK hrows.1) hrows.2
        (hcovT smax e root h.1.1) h.1.2 h.2 hl⟩

end S31Engine
