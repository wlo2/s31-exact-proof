import S31Arc

/-!
# Part 9: fast exact arithmetic

Lean's `Int` keeps a value unboxed only while it fits in 32 bits, so the products in `n·v` (about `10¹⁰`) allocate.
`mdotF` computes the least `n·v` over a polygon in 64-bit arithmetic when every coordinate is below `2³¹` in size,
and falls back to `mdot` otherwise. `mdotF_eq`: it equals `mdot` always.
-/

namespace S31Engine

/-- A value below `2³¹` in size. -/
def small (x : ℤ) : Bool := decide (-2 ^ 31 < x) && decide (x < 2 ^ 31)

theorem small_bounds {x : ℤ} (h : small x = true) : -2 ^ 31 < x ∧ x < 2 ^ 31 := by
  simpa [small] using h

theorem toInt_ofInt_small {x : ℤ} (h : small x = true) : (Int64.ofInt x).toInt = x := by
  obtain ⟨h1, h2⟩ := small_bounds h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

/-- `n·w` in 64-bit arithmetic. -/
def dot64 (n : Int64 × Int64) (w : ℤ × ℤ) : Int64 := n.1 * Int64.ofInt w.1 + n.2 * Int64.ofInt w.2

theorem mul_small {a b : ℤ} (ha : small a = true) (hb : small b = true) : -2 ^ 62 < a * b ∧ a * b < 2 ^ 62 := by
  obtain ⟨a1, a2⟩ := small_bounds ha
  obtain ⟨b1, b2⟩ := small_bounds hb
  constructor
  · nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 b1), mul_pos (sub_pos.2 a1) (sub_pos.2 b2)]
  · nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 b2), mul_pos (sub_pos.2 a1) (sub_pos.2 b1)]

theorem dot64_eq {n w : ℤ × ℤ} (hn1 : small n.1 = true) (hn2 : small n.2 = true) (hw1 : small w.1 = true)
    (hw2 : small w.2 = true) : (dot64 (Int64.ofInt n.1, Int64.ofInt n.2) w).toInt = dotI n w := by
  obtain ⟨p1, p2⟩ := mul_small hn1 hw1
  obtain ⟨q1, q2⟩ := mul_small hn2 hw2
  unfold dot64 dotI
  rw [Int64.toInt_add, Int64.toInt_mul, Int64.toInt_mul, toInt_ofInt_small hn1, toInt_ofInt_small hn2,
    toInt_ofInt_small hw1, toInt_ofInt_small hw2]
  rw [Int.bmod_eq_of_le (n := n.1 * w.1) (by norm_num; linarith) (by norm_num; linarith),
    Int.bmod_eq_of_le (n := n.2 * w.2) (by norm_num; linarith) (by norm_num; linarith),
    Int.bmod_eq_of_le (by norm_num; linarith) (by norm_num; linarith)]

theorem min64_toInt (a b : Int64) : (min a b).toInt = min a.toInt b.toInt := by
  show (if a ≤ b then a else b).toInt = _
  split_ifs with h
  · rw [Int64.le_iff_toInt_le] at h; exact (min_eq_left h).symm
  · rw [Int64.le_iff_toInt_le] at h; exact (min_eq_right (le_of_lt (not_le.mp h))).symm

/-- The fold of `minDot` in 64-bit arithmetic; `none` at the first coordinate that is not small. -/
def foldMin64 (n : Int64 × Int64) : List (ℤ × ℤ) → Int64 → Option Int64
  | [], m => some m
  | w :: rest, m => if small w.1 && small w.2 then foldMin64 n rest (min m (dot64 n w)) else none

theorem foldMin64_eq {n : ℤ × ℤ} (hn1 : small n.1 = true) (hn2 : small n.2 = true) :
    ∀ (L : List (ℤ × ℤ)) (m r : Int64), foldMin64 (Int64.ofInt n.1, Int64.ofInt n.2) L m = some r →
      r.toInt = L.foldl (fun m w => min m (dotI n w)) m.toInt
  | [], m, r, h => by simp only [foldMin64, Option.some.injEq] at h; subst h; rfl
  | w :: rest, m, r, h => by
    simp only [foldMin64] at h
    split_ifs at h with hw
    rw [Bool.and_eq_true] at hw
    rw [foldMin64_eq hn1 hn2 rest _ r h, List.foldl_cons, min64_toInt, dot64_eq hn1 hn2 hw.1 hw.2]

/-- **The least `n·v`, fast.** Equal to `mdot` (`mdotF_eq`). -/
def mdotF (P : Poly) (n : ℤ × ℤ) : ℤ :=
  match P with
  | [] => 0
  | v :: rest =>
    if small n.1 && small n.2 && small v.1 && small v.2 then
      match foldMin64 (Int64.ofInt n.1, Int64.ofInt n.2) rest (dot64 (Int64.ofInt n.1, Int64.ofInt n.2) v) with
      | some m => m.toInt
      | none => mdot (v :: rest) n
    else mdot (v :: rest) n

theorem mdotF_eq (P : Poly) (n : ℤ × ℤ) : mdotF P n = mdot P n := by
  match P with
  | [] => rfl
  | v :: rest =>
    simp only [mdotF]
    split_ifs with h
    · split
      · rename_i m hm
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        rw [foldMin64_eq h1 h2 rest _ m hm, dot64_eq h1 h2 h3 h4]
        rfl
      · rfl
    · rfl

/-! ## The sign of `η.ev v`, fast -/

def small30 (x : ℤ) : Bool := decide (-2 ^ 30 < x) && decide (x < 2 ^ 30)
def small61 (x : ℤ) : Bool := decide (-2 ^ 61 < x) && decide (x < 2 ^ 61)

theorem mul_bound {B a b : ℤ} (ha : -B < a ∧ a < B) (hb : -B < b ∧ b < B) : -(B * B) < a * b ∧ a * b < B * B := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  constructor
  · nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 b1), mul_pos (sub_pos.2 a1) (sub_pos.2 b2)]
  · nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 b2), mul_pos (sub_pos.2 a1) (sub_pos.2 b1)]

/-- `η.ev v` in 64-bit arithmetic. -/
def ev64 (η : HP) (v : ℤ × ℤ) : Int64 :=
  Int64.ofInt η.a * Int64.ofInt v.1 + Int64.ofInt η.b * Int64.ofInt v.2 - Int64.ofInt η.k

/-- The values are small enough for `ev64`. -/
def evOK (η : HP) (v : ℤ × ℤ) : Bool := small30 η.a && small30 η.b && small61 η.k && small30 v.1 && small30 v.2

theorem ev64_eq {η : HP} {v : ℤ × ℤ} (h : evOK η v = true) : (ev64 η v).toInt = η.ev v := by
  simp only [evOK, small30, small61, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a1, a2⟩, b1, b2⟩, k1, k2⟩, x1, x2⟩, y1, y2⟩ := h
  obtain ⟨p1, p2⟩ := mul_bound ⟨a1, a2⟩ ⟨x1, x2⟩
  obtain ⟨q1, q2⟩ := mul_bound ⟨b1, b2⟩ ⟨y1, y2⟩
  unfold ev64 HP.ev
  rw [Int64.toInt_sub, Int64.toInt_add, Int64.toInt_mul, Int64.toInt_mul,
    Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.toInt_ofInt_of_le (by omega) (by omega),
    Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.toInt_ofInt_of_le (by omega) (by omega),
    Int64.toInt_ofInt_of_le (by omega) (by omega)]
  rw [Int.bmod_eq_of_le (n := η.a * v.1) (by norm_num at p1 ⊢; linarith) (by norm_num at p2 ⊢; linarith),
    Int.bmod_eq_of_le (n := η.b * v.2) (by norm_num at q1 ⊢; linarith) (by norm_num at q2 ⊢; linarith),
    Int.bmod_eq_of_le (n := η.a * v.1 + η.b * v.2) (by norm_num at p1 q1 ⊢; linarith)
      (by norm_num at p2 q2 ⊢; linarith),
    Int.bmod_eq_of_le (by norm_num at p1 q1 ⊢; linarith) (by norm_num at p2 q2 ⊢; linarith)]

/-- **`0 ≤ η.ev v`, fast.** Equal to the exact test (`evNonneg_eq`). -/
def evNonneg (η : HP) (v : ℤ × ℤ) : Bool := if evOK η v then decide (0 ≤ ev64 η v) else decide (0 ≤ η.ev v)

theorem evNonneg_eq (η : HP) (v : ℤ × ℤ) : evNonneg η v = decide (0 ≤ η.ev v) := by
  unfold evNonneg
  split_ifs with h
  · rw [← ev64_eq h]
    simp [Int64.le_iff_toInt_le]
  · rfl

/-- **`η.ev v`, fast.** Equal to it (`evF_eq`). -/
def evF (η : HP) (v : ℤ × ℤ) : ℤ := if evOK η v then (ev64 η v).toInt else η.ev v

theorem evF_eq (η : HP) (v : ℤ × ℤ) : evF η v = η.ev v := by
  unfold evF
  split_ifs with h
  · exact ev64_eq h
  · rfl

/-! ## Half-planes with their 64-bit coefficients, computed once -/

/-- A half-plane with its coefficients converted once (`wf` ties them to `h`; it is erased at run time). -/
structure HPF where
  h : HP
  a : Int64
  b : Int64
  k : Int64
  ok : Bool
  wf : a = Int64.ofInt h.a ∧ b = Int64.ofInt h.b ∧ k = Int64.ofInt h.k ∧
    ok = (small30 h.a && small30 h.b && small61 h.k)

def HPF.of (h : HP) : HPF :=
  ⟨h, Int64.ofInt h.a, Int64.ofInt h.b, Int64.ofInt h.k, small30 h.a && small30 h.b && small61 h.k, rfl, rfl, rfl, rfl⟩

@[simp] theorem HPF.of_h (h : HP) : (HPF.of h).h = h := rfl

theorem HPF.map_h_of (L : List HP) : (L.map HPF.of).map HPF.h = L := by
  induction L with
  | nil => rfl
  | cons η L ih => simp only [List.map_cons, HPF.of_h, ih]

def HPF.ev64 (f : HPF) (v : ℤ × ℤ) : Int64 := f.a * Int64.ofInt v.1 + f.b * Int64.ofInt v.2 - f.k

def HPF.okAt (f : HPF) (v : ℤ × ℤ) : Bool := f.ok && small30 v.1 && small30 v.2

theorem HPF.ev64_eq {f : HPF} {v : ℤ × ℤ} (hv : f.okAt v = true) : (f.ev64 v).toInt = f.h.ev v := by
  obtain ⟨h, a, b, k, ok, rfl, rfl, rfl, rfl⟩ := f
  exact S31Engine.ev64_eq hv

/-- **`0 ≤ f.h.ev v`, fast.** Equal to the exact test (`evNonnegF_eq`). -/
def evNonnegF (f : HPF) (v : ℤ × ℤ) : Bool := if f.okAt v then decide (0 ≤ f.ev64 v) else decide (0 ≤ f.h.ev v)

theorem evNonnegF_eq (f : HPF) (v : ℤ × ℤ) : evNonnegF f v = decide (0 ≤ f.h.ev v) := by
  unfold evNonnegF
  split_ifs with hv
  · rw [← HPF.ev64_eq hv]
    simp [Int64.le_iff_toInt_le]
  · rfl

/-- `f.h.ev v` in floating point, for proposals only. -/
def HPF.evFl (f : HPF) (v : ℤ × ℤ) : Float := if f.okAt v then (f.ev64 v).toFloat else Float.ofInt (f.h.ev v)

end S31Engine
