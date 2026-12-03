import S31Fine
import S31Fast

/-!
# Part 9: the leaf checker (S31_ENGINE_SPEC.md §5.4, §6)

A computable round on states, from the spec's mathematics (not from the engine's code), and its soundness.

* **Proposals are not trusted.** Hulls come from a monotone chain and are used only after an exact check that every old
  vertex lies in the hull (`hullC`). Sure points are proposed in floating point (`propose`) and kept only when they pass
  the exact integer test of R5 (`holdsZ`, `sigmaOf`).
* **Round tables.** The bans (R3) and arc-pair bans (R4) of a round are built once from the state at the start of the
  round (`banTab`, `arcTab`), as the engine does. `TabOK` says a table's half-planes never hold a fitting centre in
  their open set; it holds for both tables when the starting state is sound.
* **The arc ban, min form.** For each end vector the ban keeps only the least offset (`arcBanMin`). Its open set lies
  inside the list form's, so its soundness follows from `arcBan_sound`.
* **Rounds and leaves.** `round` runs §5.4 (c) tile by tile and stops with `none` at a conflict. `leafRun` is the
  incremental schedule of §6 (root rounds, then each cut followed by `R` rounds) and `plainRun` the from-scratch one.
  `engineClaim_of_check`: a leaf whose run ends in `none` has `EngineClaim`.
-/

namespace S31Engine

open Set

/-! ## Hulls, checked -/

/-- The cross product of `a − o` and `b − o`. -/
def cross3 (o a b : ℤ × ℤ) : ℤ := (a.1 - o.1) * (b.2 - o.2) - (a.2 - o.2) * (b.1 - o.1)

/-- `cross3` in 64-bit arithmetic. -/
def cross64 (o a b : ℤ × ℤ) : Int64 :=
  (Int64.ofInt a.1 - Int64.ofInt o.1) * (Int64.ofInt b.2 - Int64.ofInt o.2) -
    (Int64.ofInt a.2 - Int64.ofInt o.2) * (Int64.ofInt b.1 - Int64.ofInt o.1)

def crossOK (o a b : ℤ × ℤ) : Bool :=
  small30 o.1 && small30 o.2 && small30 a.1 && small30 a.2 && small30 b.1 && small30 b.2

theorem sub64_eq {x y : ℤ} (hx : -2 ^ 30 < x ∧ x < 2 ^ 30) (hy : -2 ^ 30 < y ∧ y < 2 ^ 30) :
    (Int64.ofInt x - Int64.ofInt y).toInt = x - y := by
  rw [Int64.toInt_sub, Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.toInt_ofInt_of_le (by omega) (by omega)]
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

theorem cross64_eq {o a b : ℤ × ℤ} (h : crossOK o a b = true) : (cross64 o a b).toInt = cross3 o a b := by
  simp only [crossOK, small30, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨o1a, o1b⟩, o2a, o2b⟩, a1a, a1b⟩, a2a, a2b⟩, b1a, b1b⟩, b2a, b2b⟩ := h
  have d1 : -2 ^ 31 < a.1 - o.1 ∧ a.1 - o.1 < 2 ^ 31 := by constructor <;> omega
  have d2 : -2 ^ 31 < b.2 - o.2 ∧ b.2 - o.2 < 2 ^ 31 := by constructor <;> omega
  have d3 : -2 ^ 31 < a.2 - o.2 ∧ a.2 - o.2 < 2 ^ 31 := by constructor <;> omega
  have d4 : -2 ^ 31 < b.1 - o.1 ∧ b.1 - o.1 < 2 ^ 31 := by constructor <;> omega
  obtain ⟨p1, p2⟩ := mul_bound d1 d2
  obtain ⟨q1, q2⟩ := mul_bound d3 d4
  unfold cross64 cross3
  rw [Int64.toInt_sub, Int64.toInt_mul, Int64.toInt_mul, sub64_eq ⟨a1a, a1b⟩ ⟨o1a, o1b⟩,
    sub64_eq ⟨b2a, b2b⟩ ⟨o2a, o2b⟩, sub64_eq ⟨a2a, a2b⟩ ⟨o2a, o2b⟩, sub64_eq ⟨b1a, b1b⟩ ⟨o1a, o1b⟩]
  rw [Int.bmod_eq_of_le (n := (a.1 - o.1) * (b.2 - o.2)) (by norm_num at p1 ⊢; linarith)
      (by norm_num at p2 ⊢; linarith),
    Int.bmod_eq_of_le (n := (a.2 - o.2) * (b.1 - o.1)) (by norm_num at q1 ⊢; linarith)
      (by norm_num at q2 ⊢; linarith),
    Int.bmod_eq_of_le (by norm_num at p1 q1 ⊢; linarith) (by norm_num at p2 q2 ⊢; linarith)]

/-- **`0 ≤ cross3 o a b`, fast.** Equal to the exact test (`crossNonneg_eq`). -/
def crossNonneg (o a b : ℤ × ℤ) : Bool :=
  if crossOK o a b then decide (0 ≤ cross64 o a b) else decide (0 ≤ cross3 o a b)

theorem crossNonneg_eq (o a b : ℤ × ℤ) : crossNonneg o a b = decide (0 ≤ cross3 o a b) := by
  unfold crossNonneg
  split_ifs with h
  · rw [← cross64_eq h]
    simp [Int64.le_iff_toInt_le]
  · rfl

/-- `cross3 o a b ≤ 0`, fast (for the hull proposal only). -/
def crossLe0 (o a b : ℤ × ℤ) : Bool :=
  if crossOK o a b then decide (cross64 o a b ≤ 0) else decide (cross3 o a b ≤ 0)

/-- Pop the stack while its top two points and `p` do not turn left. -/
def popR (p : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | b :: a :: rest => if crossLe0 a b p then popR p (a :: rest) else b :: a :: rest
  | s => s

/-- One chain of the monotone-chain hull. -/
def chain (pts : List (ℤ × ℤ)) : List (ℤ × ℤ) := (pts.foldl (fun st p => p :: popR p st) []).reverse

def lexLe (a b : ℤ × ℤ) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

def dedupSorted : List (ℤ × ℤ) → List (ℤ × ℤ)
  | a :: b :: rest => if a == b then dedupSorted (b :: rest) else a :: dedupSorted (b :: rest)
  | s => s

/-- The convex hull in normal form (a proposal; see `hullC`). -/
def hull (P : Poly) : Poly :=
  let s := dedupSorted (P.mergeSort lexLe)
  match s with
  | [] => []
  | [a] => [a]
  | _ => (chain s).dropLast ++ (chain s.reverse).dropLast

/-- On the inner side of every edge in `E`. -/
def inEdges (E : List ((ℤ × ℤ) × (ℤ × ℤ))) (v : ℤ × ℤ) : Bool := E.all fun ab => crossNonneg ab.1 ab.2 v

/-- An integer point on the inner side of every edge. -/
def inHullZ (Q : Poly) (v : ℤ × ℤ) : Bool := inEdges (closedPairs Q) v

theorem mem_of_inHullZ {Q : Poly} (hf : fanQ Q.toQ = true) {v : ℤ × ℤ} (h : inHullZ Q v = true) :
    iR v ∈ Q.region := by
  refine regionOfEdges hf fun ab hab => ?_
  unfold Poly.toQ at hab
  rw [closedPairs_map, List.mem_map] at hab
  obtain ⟨ab0, h0, rfl⟩ := hab
  have := List.all_eq_true.mp (show inEdges _ v = true from h) ab0 h0
  rw [crossNonneg_eq, decide_eq_true_eq] at this
  rw [toR_intQ, toR_intQ]
  simp only [crossR, iR, cross3] at this ⊢
  exact_mod_cast this

/-- The hull, used only when every point of `P` passes the exact check. -/
def hullC (P : Poly) : Poly :=
  let Q := hull P
  let E := closedPairs Q
  if fanQ Q.toQ && P.all (inEdges E) then Q else P

theorem hullC_sup (P : Poly) : P.region ⊆ (hullC P).region := by
  unfold hullC
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, List.all_eq_true] at h
    exact Poly.region_sub fun v hv => mem_of_inHullZ h.1 (h.2 v hv)
  · exact subset_rfl

/-! ## Sure points (R5), with an exact test -/

/-- The half-planes of `Σ` from one live bin: `ν·z ≤ h_core(ν) + m_C(ν)` for the core's edges; a false half-plane
when the core is not in fan order; nothing for an empty polygon. -/
def sigmaRow (core Pg : Poly) : List HP :=
  if Pg.isEmpty then [] else
    if fanQ core.toQ then (closedPairs core).map fun e =>
        ⟨(edgeHP e).a, (edgeHP e).b, (edgeHP e).k + mdotF Pg ((edgeHP e).a, (edgeHP e).b)⟩
    else [⟨0, 0, -1⟩]

/-- All of `Σ_i`'s half-planes. -/
def sigmaOf (C : Ctx) (st : State) (i : ℕ) : List HP :=
  (List.range C.N).flatMap fun k => sigmaRow (C.row k).core (st.poss k i)

/-- Every half-plane holds at an integer point. -/
def holdsZ (F : List HP) (z : ℤ × ℤ) : Bool := F.all fun h => decide (h.ev z ≤ 0)

theorem mdot_of_ne {P : Poly} (hP : P ≠ []) (n : ℤ × ℤ) : minDot P n = some (mdot P n) := by
  obtain ⟨m, hm⟩ := minDot_some hP n
  simp [mdot, hm]

theorem surePtBin_of_row {core Pg : Poly} (hne : Pg ≠ []) {z : ℤ × ℤ} (h : holdsZ (sigmaRow core Pg) z = true) :
    surePtBin core Pg z = true := by
  have hE : Pg.isEmpty = false := by simpa using hne
  unfold sigmaRow at h
  rw [hE] at h
  simp only [Bool.false_eq_true, ite_false] at h
  by_cases hf : fanQ core.toQ = true
  · simp only [hf, ↓reduceIte] at h
    simp only [surePtBin, hf, Bool.true_and, List.all_eq_true]
    intro e he
    rw [mdot_of_ne hne]
    simp only [holdsZ, List.all_eq_true, List.mem_map, decide_eq_true_eq] at h
    have := h _ ⟨e, he, rfl⟩
    rw [mdotF_eq] at this
    show decide _ = true
    rw [decide_eq_true_eq]
    simp only [HP.ev, dotI] at this ⊢
    linarith
  · simp only [hf] at h
    simp [holdsZ, HP.ev] at h

/-- The hull of a vertex list, kept only when its vertices are among the list's. -/
def hullSub (H : Poly) : Poly := if (hull H).all (· ∈ H) then hull H else H

theorem hullSub_region (H : Poly) : (hullSub H).region ⊆ H.region := by
  unfold hullSub
  split_ifs with h
  · exact Poly.region_mono fun v hv => by simpa using List.all_eq_true.mp h v hv
  · exact subset_rfl

/-- Add the proposed points that pass the exact test, then take the checked hull. -/
def addSure (C : Ctx) (st : State) (i : ℕ) (cands : List (ℤ × ℤ)) : State :=
  let F := sigmaOf C st i
  let acc := cands.filter fun z => holdsZ F z && !(st.sure i).contains z
  if acc.isEmpty then st else st.setSure i (hullSub (st.sure i ++ acc))

theorem addSure_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK) {st : State}
    (hs : st.Sound C P bin) (i : ℕ) (cands : List (ℤ × ℤ)) : (addSure C st i cands).Sound C P bin := by
  unfold addSure
  dsimp only
  split_ifs with hacc
  · exact hs
  · refine sound_setSure hs fun hi => ?_
    have hH : (st.sure i ++ cands.filter fun z => holdsZ (sigmaOf C st i) z && !(st.sure i).contains z).region ⊆
        Sq C.D (P.centre i) (P.c i) (P.s i) := by
      refine Poly.region_sub_of (convex_Sq _ _ _ _) fun v hv => ?_
      rcases List.mem_append.mp hv with hv | hv
      · exact (hs i hi).1 (Poly.iR_mem_region hv)
      · rw [List.mem_filter, Bool.and_eq_true] at hv
        have hk := (hG.1 i hi).1
        have hrow : holdsZ (sigmaRow (C.row (bin i)).core (st.poss (bin i) i)) v = true := by
          have h1 := hv.2.1
          simp only [holdsZ, sigmaOf, List.all_eq_true, List.mem_flatMap, List.mem_range] at h1 ⊢
          exact fun h hh => h1 h ⟨bin i, hk, hh⟩
        exact surePt_sound (core_sub hG hR hi) (hs i hi).2
          (surePtBin_of_row (Poly.ne_nil_of_mem (hs i hi).2) hrow)
    exact (hullSub_region _).trans hH

/-! ## Proposals in floating point (untrusted) -/

/-- Clip a convex polygon by `a x + b y ≤ c` (Sutherland–Hodgman). -/
def clipF (poly : List (Float × Float)) (a b c : Float) : List (Float × Float) :=
  match poly with
  | [] => []
  | p0 :: _ =>
    (poly.zip (poly.drop 1 ++ [p0])).foldr (fun pq acc =>
      let p := pq.1
      let q := pq.2
      let fp := a * p.1 + b * p.2 - c
      let fq := a * q.1 + b * q.2 - c
      let acc := if (fp < 0 && fq > 0) || (fp > 0 && fq < 0) then
          let s := fp / (fp - fq)
          (p.1 + s * (q.1 - p.1), p.2 + s * (q.2 - p.2)) :: acc
        else acc
      if fp ≤ 0 then p :: acc else acc) []

def toIntF (x : Float) : ℤ := if x ≤ 0 then 0 else Int.ofNat x.round.toUInt64.toNat

/-- Candidate sure points: the vertices of `Σ ∩ [0, 6D]²`, each moved two units towards the centroid, and the centroid. -/
def propose (D : ℕ) (F : List HP) : List (ℤ × ℤ) :=
  let U : Float := 6 * D.toFloat
  let box : List (Float × Float) := [(0, 0), (U, 0), (U, U), (0, U)]
  let poly := F.foldl (fun Pg h => clipF Pg (Float.ofInt h.a) (Float.ofInt h.b) (Float.ofInt h.k)) box
  match poly with
  | [] => []
  | _ =>
    let n := poly.length.toFloat
    let cx := (poly.foldl (fun s v => s + v.1) 0) / n
    let cy := (poly.foldl (fun s v => s + v.2) 0) / n
    let pts := poly.map fun v =>
      let dx := cx - v.1
      let dy := cy - v.2
      let d := Float.sqrt (dx * dx + dy * dy)
      if d > 4 then (v.1 + 2 * dx / d, v.2 + 2 * dy / d) else (cx, cy)
    ((cx, cy) :: pts).map fun p => (toIntF p.1, toIntF p.2)

/-! ## Round tables -/

/-- A table of half-plane families by (row, tile). -/
abbrev Tab := Std.HashMap (ℕ × ℕ) (Option (List HPF))

def mkTab (keys : List (ℕ × ℕ)) (f : ℕ × ℕ → Option (List HPF)) : Tab := keys.foldl (fun m p => m.insert p (f p)) ∅

theorem mkTab_get {keys : List (ℕ × ℕ)} {f : ℕ × ℕ → Option (List HPF)} {k j : ℕ} {F : List HPF}
    (h : (mkTab keys f).getD (k, j) none = some F) : f (k, j) = some F := by
  unfold mkTab at h
  rw [getD_foldl_insert f] at h
  split_ifs at h
  · exact h
  · simp at h

theorem mkTab_mem {keys : List (ℕ × ℕ)} {f : ℕ × ℕ → Option (List HPF)} {k j : ℕ} {F : List HPF}
    (h : (mkTab keys f).getD (k, j) none = some F) : (k, j) ∈ keys := by
  unfold mkTab at h
  rw [getD_foldl_insert f] at h
  split_ifs at h with hk
  · exact hk
  · simp at h

/-- The rows live for some owned tile. -/
def liveRows (C : Ctx) (st : State) : List ℕ :=
  (List.range C.N).filter fun k => C.owners.any fun i => !(st.poss k i).isEmpty

def tabKeys (C : Ctx) (st : State) : List (ℕ × ℕ) := (liveRows C st).flatMap fun k => C.owners.map fun j => (k, j)

/-- A table is sound: no family holds a fitting centre of another owned tile of that row in its open set. -/
def TabOK (C : Ctx) (P : Placement) (bin : ℕ → ℕ) (tab : Tab) : Prop :=
  ∀ k j F, tab.getD (k, j) none = some F → j ∈ C.owners → ∀ i ∈ C.owners, i ≠ j → bin i = k →
    ¬ OpenR (F.map HPF.h) (P.centre i)

theorem tabOK_empty {C : Ctx} {P : Placement} {bin : ℕ → ℕ} : TabOK C P bin ∅ := by
  intro k j F h; simp at h

/-- R3's ban of tile `j` on row `k`. -/
def banOf (C : Ctx) (st0 : State) (k j : ℕ) : Option (List HP) :=
  if convexQ (st0.sure j) && convexQ (C.row k).core then some (sumBan (st0.sure j) (C.row k).core) else none

theorem ban_not_open {D : ℝ} {Hj core : Poly} {p pj : ℝ × ℝ} {c s cj sj : ℝ}
    (hHj : Hj.region ⊆ Sq D pj cj sj) (hcore : core.region ⊆ Sq D 0 c s)
    (hdisj : Disjoint (Sq D p c s) (Sq D pj cj sj)) (hA : convexQ Hj = true) (hB : convexQ core = true) :
    ¬ OpenR (sumBan Hj core) p := by
  intro hopen
  have hall : ∀ η ∈ sumBan Hj core, η.Holds p := fun η hη => (hopen η hη).le
  obtain ⟨y, hy, hpy⟩ := sumBan_sound hA hB hall
  have h1 : y ∈ Sq D pj cj sj := hHj hy
  have h2 : y ∈ Sq D p c s := by
    rw [mem_Sq_shift]
    have := Sq_neg (hcore hpy)
    rwa [neg_sub] at this
  exact Set.disjoint_left.mp hdisj h2 h1

def banTab (C : Ctx) (st0 : State) : Tab := mkTab (tabKeys C st0) fun p => (banOf C st0 p.1 p.2).map (List.map HPF.of)

theorem banTab_ok {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK) {st0 : State}
    (hs0 : st0.Sound C P bin) : TabOK C P bin (banTab C st0) := by
  intro k j F hF hj i hi hij hk
  have h := mkTab_get hF
  unfold banOf at h
  by_cases hc : (convexQ (st0.sure j) && convexQ (C.row k).core) = true
  · simp only [hc, ↓reduceIte, Option.map_some, Option.some.injEq] at h
    subst h
    rw [HPF.map_h_of]
    simp only [Bool.and_eq_true] at hc
    subst hk
    exact ban_not_open (hs0 j hj).1 (core_sub hG hR hi) (hG.2.1 i hi j hj hij) hc.1 hc.2
  · simp [hc] at h

theorem arcHPs_normal {D N : ℕ} {lam : ℕ → ℤ × ℤ → ℤ} {possj : ℕ → Poly} {k : ℕ} {τ : ℕ × ℕ × ℕ} {η : HP}
    (h : η ∈ arcHPs D N lam possj k τ) :
    η.a = (endVec N τ.1 τ.2.1 τ.2.2).1 ∧ η.b = (endVec N τ.1 τ.2.1 τ.2.2).2 := by
  simp only [arcHPs, List.mem_append] at h
  rcases h with (h | h) | h
  · split_ifs at h <;> simp_all
  · split_ifs at h
    · obtain ⟨l, -, hl⟩ := List.mem_flatMap.mp h
      split_ifs at hl <;> simp_all
    · simp at h
  · split_ifs at h <;> simp_all

/-! ### The arc-pair ban, fast

For each end vector the ban needs one half-plane, with the least of the offsets `arcHPs` lists (`o_{k,j}(n)` in the
spec). `λ` and the weights depend on the context alone and are tabled once (`Pre`). Each tile's minimum dot products
are tabled once per round (`tileArc`), shared by all rows. Any offset at most the listed ones is sound
(`openR_of_dom`). -/

/-- A memo table: `f` at each key. -/
def memo {α β : Type} [BEq α] [Hashable α] (keys : List α) (f : α → β) : Std.HashMap α β :=
  keys.foldl (fun m x => m.insert x (f x)) ∅

theorem memo_get {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] {keys : List α} {f : α → β} (fb : β) {a : α}
    (h : a ∈ keys) : (memo keys f).getD a fb = f a := by
  unfold memo
  rw [getD_foldl_insert f fb keys ∅ a, if_pos h]

def lamKeys (N : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := (List.range N).flatMap fun l => (triples N).map fun τ => (l, τ)

theorem mem_lamKeys {N l : ℕ} {τ : ℕ × ℕ × ℕ} (hl : l < N) (hτ : τ ∈ triples N) : (l, τ) ∈ lamKeys N :=
  List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl, List.mem_map.mpr ⟨τ, hτ, rfl⟩⟩

/-- The tables of a context: `λ_l` at each end vector, and each end vector's weight. -/
structure Pre where
  lam : Std.HashMap (ℕ × ℕ × ℕ × ℕ) ℤ
  w : Std.HashMap (ℕ × ℕ × ℕ) ℤ

def Pre.of (C : Ctx) : Pre :=
  ⟨memo (lamKeys C.N) fun p => lamArc C.D C.N p.1 (endVec C.N p.2.1 p.2.2.1 p.2.2.2),
    memo (triples C.N) fun τ => wArc C.D C.N τ.1 τ.2.1 τ.2.2⟩

/-- The lesser of two values, `none` standing for `+∞`. -/
def omin : Option ℤ → Option ℤ → Option ℤ
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- A value at most `a`. -/
def OLe (r : Option ℤ) (a : ℤ) : Prop := ∃ b, r = some b ∧ b ≤ a

theorem OLe.omin_left {r s : Option ℤ} {a : ℤ} (h : OLe r a) : OLe (omin r s) a := by
  obtain ⟨b, rfl, hb⟩ := h
  cases s with
  | none => exact ⟨b, rfl, hb⟩
  | some c => exact ⟨min b c, rfl, (min_le_left _ _).trans hb⟩

theorem OLe.omin_right {r s : Option ℤ} {a : ℤ} (h : OLe s a) : OLe (omin r s) a := by
  obtain ⟨c, rfl, hc⟩ := h
  cases r with
  | none => exact ⟨c, rfl, hc⟩
  | some b => exact ⟨min b c, rfl, (min_le_right _ _).trans hc⟩

theorem OLe.add {r : Option ℤ} {a : ℤ} (h : OLe r a) (c : ℤ) : OLe (r.map (· + c)) (a + c) := by
  obtain ⟨b, rfl, hb⟩ := h
  exact ⟨b + c, rfl, by linarith⟩

theorem OLe.mono {r : Option ℤ} {a a' : ℤ} (h : OLe r a) (ha : a = a') : OLe r a' := ha ▸ h

theorem fold_omin {p : ℕ → Bool} {g : ℕ → ℤ} : ∀ (L : List ℕ) (acc : Option ℤ),
    (∀ a, OLe acc a → OLe (L.foldl (fun acc l => if p l then acc else omin acc (some (g l))) acc) a) ∧
    ∀ l ∈ L, p l = false → OLe (L.foldl (fun acc l => if p l then acc else omin acc (some (g l))) acc) (g l)
  | [], acc => ⟨fun _ h => h, fun l hl => by simp at hl⟩
  | l :: L, acc => by
    have ih := fold_omin (p := p) (g := g) L (if p l then acc else omin acc (some (g l)))
    simp only [List.foldl_cons]
    refine ⟨fun a ha => ih.1 a ?_, fun l' hl' hp => ?_⟩
    · split_ifs
      · exact ha
      · exact ha.omin_left
    · rcases List.mem_cons.mp hl' with rfl | hl'
      · apply ih.1
        rw [if_neg (by simp [hp])]
        exact OLe.omin_right ⟨_, rfl, le_rfl⟩
      · exact ih.2 l' hl' hp

/-- Tile `j`'s values at end vector `τ`, from the round's start: `m_{C_{b,j}}(n)` for the vector's own bin `b`, and the
least `m_{C_{l,j}}(n) + λ_l(n)` over the rows `l` live for `j`. -/
def tileArc (C : Ctx) (pre : Pre) (st0 : State) (j : ℕ) (τ : ℕ × ℕ × ℕ) : Option ℤ × Option ℤ :=
  let n := endVec C.N τ.1 τ.2.1 τ.2.2
  (if (st0.poss τ.1 j).isEmpty then none else some (mdotF (st0.poss τ.1 j) n),
    (List.range C.N).foldl (fun acc l => if (st0.poss l j).isEmpty then acc else
      omin acc (some (mdotF (st0.poss l j) n + pre.lam.getD (l, τ) 0))) none)

/-- The offset for row `k` at end vector `τ`, from tile `j`'s values `v`. -/
def arcOff (pre : Pre) (k : ℕ) (τ : ℕ × ℕ × ℕ) (v : Option ℤ × Option ℤ) : Option ℤ :=
  let w := pre.w.getD τ 0
  let o1 := v.1.map (· + (w + pre.lam.getD (k, τ) 0))
  if τ.1 = k then omin (omin o1 (v.2.map (· + w))) (v.1.map (· + 2 * w)) else o1

/-- R4's ban of tile `j` on row `k`, one half-plane per end vector; `jm` holds `j`'s values. -/
def arcFast (C : Ctx) (pre : Pre) (jm : Std.HashMap (ℕ × ℕ × ℕ) (Option ℤ × Option ℤ)) (k : ℕ) : List HP :=
  (triples C.N).filterMap fun τ => (arcOff pre k τ (jm.getD τ (none, none))).map fun o =>
    ⟨(endVec C.N τ.1 τ.2.1 τ.2.2).1, (endVec C.N τ.1 τ.2.1 τ.2.2).2, o⟩

theorem openR_of_dom {F F' : List HP} (h : ∀ η ∈ F, ∃ η' ∈ F', η'.a = η.a ∧ η'.b = η.b ∧ η'.k ≤ η.k)
    {x : ℝ × ℝ} (hx : OpenR F' x) : OpenR F x := by
  intro η hη
  obtain ⟨η', hη', ha, hb, hk⟩ := h η hη
  have := hx η' hη'
  rw [ha, hb] at this
  have hk' : (η'.k : ℝ) ≤ η.k := by exact_mod_cast hk
  linarith

theorem arcFast_dom {C : Ctx} {st0 : State} {j k : ℕ} (hk : k < C.N) :
    ∀ η ∈ arcBan C.D C.N (lamArc C.D C.N) (fun l => st0.poss l j) k, ∃ η' ∈ arcFast C (Pre.of C)
      (memo (triples C.N) (tileArc C (Pre.of C) st0 j)) k, η'.a = η.a ∧ η'.b = η.b ∧ η'.k ≤ η.k := by
  intro η hη
  obtain ⟨τ, hτ, hη⟩ := List.mem_flatMap.mp hη
  have hw : (Pre.of C).w.getD τ 0 = wArc C.D C.N τ.1 τ.2.1 τ.2.2 := memo_get _ hτ
  have hlam : ∀ l < C.N, (Pre.of C).lam.getD (l, τ) 0 = lamArc C.D C.N l (endVec C.N τ.1 τ.2.1 τ.2.2) :=
    fun l hl => memo_get _ (mem_lamKeys hl hτ)
  have hT : st0.poss τ.1 j ≠ [] →
      OLe (tileArc C (Pre.of C) st0 j τ).1 (mdot (st0.poss τ.1 j) (endVec C.N τ.1 τ.2.1 τ.2.2)) := fun hne =>
    ⟨_, by simp [tileArc, hne], (mdotF_eq _ _).le⟩
  have hA : ∀ l < C.N, st0.poss l j ≠ [] → OLe (tileArc C (Pre.of C) st0 j τ).2
      (mdot (st0.poss l j) (endVec C.N τ.1 τ.2.1 τ.2.2) + lamArc C.D C.N l (endVec C.N τ.1 τ.2.1 τ.2.2)) := by
    intro l hl hne
    have := (fold_omin (p := fun l => (st0.poss l j).isEmpty)
      (g := fun l => mdotF (st0.poss l j) (endVec C.N τ.1 τ.2.1 τ.2.2) + (Pre.of C).lam.getD (l, τ) 0)
      (List.range C.N) none).2 l (List.mem_range.mpr hl) (by simpa using hne)
    rw [mdotF_eq, hlam l hl] at this
    exact this
  have hoff : arcOff (Pre.of C) k τ (tileArc C (Pre.of C) st0 j τ) =
      if τ.1 = k then omin (omin ((tileArc C (Pre.of C) st0 j τ).1.map
          (· + (wArc C.D C.N τ.1 τ.2.1 τ.2.2 + lamArc C.D C.N k (endVec C.N τ.1 τ.2.1 τ.2.2))))
          ((tileArc C (Pre.of C) st0 j τ).2.map (· + wArc C.D C.N τ.1 τ.2.1 τ.2.2)))
        ((tileArc C (Pre.of C) st0 j τ).1.map (· + 2 * wArc C.D C.N τ.1 τ.2.1 τ.2.2))
      else (tileArc C (Pre.of C) st0 j τ).1.map
          (· + (wArc C.D C.N τ.1 τ.2.1 τ.2.2 + lamArc C.D C.N k (endVec C.N τ.1 τ.2.1 τ.2.2))) := by
    unfold arcOff
    rw [hw, hlam k hk]
  have hO : OLe (arcOff (Pre.of C) k τ (tileArc C (Pre.of C) st0 j τ)) η.k := by
    rw [hoff]
    simp only [arcHPs, List.mem_append] at hη
    rcases hη with (h | h) | h
    · split_ifs at h with hne
      · simp at h
      · rw [List.mem_singleton] at h
        subst h
        have h1 := (hT hne).add (wArc C.D C.N τ.1 τ.2.1 τ.2.2 + lamArc C.D C.N k (endVec C.N τ.1 τ.2.1 τ.2.2))
        split_ifs
        · exact (h1.omin_left.omin_left).mono (by ring)
        · exact h1.mono (by ring)
    · split_ifs at h with hτk
      · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
        rw [List.mem_range] at hl
        split_ifs at h with hne
        · simp at h
        · rw [List.mem_singleton] at h
          subst h
          rw [if_pos hτk]
          exact ((hA l hl hne).add (wArc C.D C.N τ.1 τ.2.1 τ.2.2)).omin_right.omin_left
      · simp at h
    · split_ifs at h with hS
      · rw [List.mem_singleton] at h
        subst h
        obtain ⟨hτk, hne⟩ := hS
        have hpk : st0.poss τ.1 j = st0.poss k j := by rw [hτk]
        have h1 := (hT (by rw [hpk]; exact hne)).add (2 * wArc C.D C.N τ.1 τ.2.1 τ.2.2)
        rw [hpk] at h1
        rw [if_pos hτk]
        exact h1.omin_right
      · simp at h
  obtain ⟨o, ho, hle⟩ := hO
  obtain ⟨ha, hb'⟩ := arcHPs_normal hη
  refine ⟨⟨(endVec C.N τ.1 τ.2.1 τ.2.2).1, (endVec C.N τ.1 τ.2.1 τ.2.2).2, o⟩,
    List.mem_filterMap.mpr ⟨τ, hτ, ?_⟩, ha.symm, hb'.symm, hle⟩
  rw [memo_get _ hτ, ho]
  rfl

/-- R4's bans from the round's start: each tile's values once, then one family per (row, tile). -/
def arcTab (C : Ctx) (pre : Pre) (st0 : State) : Tab :=
  let jms := memo C.owners fun j => memo (triples C.N) (tileArc C pre st0 j)
  mkTab (tabKeys C st0) fun p => some ((arcFast C pre (jms.getD p.2 ∅) p.1).map HPF.of)

theorem arcTab_ok {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin)
    (hL : LamValid C.D C.N (lamArc C.D C.N)) {st0 : State} (hs0 : st0.Sound C P bin) :
    TabOK C P bin (arcTab C (Pre.of C) st0) := by
  intro k j F hF hj i hi hij hk
  have hkey := mkTab_mem hF
  have h := mkTab_get hF
  cases h
  rw [HPF.map_h_of, memo_get _ hj]
  have hkN : k < C.N := by
    simp only [tabKeys, liveRows, List.mem_flatMap, List.mem_filter, List.mem_range, List.mem_map] at hkey
    obtain ⟨k', ⟨hk', -⟩, j', -, he⟩ := hkey
    cases he
    exact hk'
  subst hk
  intro hopen
  have hi' := hG.1 i hi
  have hj' := hG.1 j hj
  exact arcBan_sound (Nat.zero_lt_of_lt hi'.1) hL hi'.1 hj'.1 hi'.2 hj'.2 (hs0 j hj).2 (hG.2.1 i hi j hj hij)
    (openR_of_dom (arcFast_dom hkN) hopen)

/-! ## One round -/

/-! ## G3 by exit points

For a vertex `w` in `Open(G)` and a vertex `v` outside it, the segment from `w` to `v` leaves `Open(G)` at
`w + t(v − w)`, with `t` the least `−η(w)/(η(v) − η(w))` over the `η` of `G` with `0 ≤ η(v)`. The vertices outside
and the integer corners of these exit points span every point of `P` outside `Open(G)` (`exitPts_sound`): where the
line of one `η` crosses from `v` to `w`, the crossing lies between the exit point and `v`. -/

/-- One step of the least exit parameter over the values `(η(w), η(v))`, kept as a pair `(p, q)` for `p / q`. -/
def exitStep (acc : Option (ℤ × ℤ)) (ab : ℤ × ℤ) : Option (ℤ × ℤ) :=
  if 0 ≤ ab.2 ∧ ab.1 < 0 then
    match acc with
    | none => some (-ab.1, ab.2 - ab.1)
    | some (p0, q0) => if -ab.1 * q0 < p0 * (ab.2 - ab.1) then some (-ab.1, ab.2 - ab.1) else acc
  else acc

def exitT (L : List (ℤ × ℤ)) : Option (ℤ × ℤ) := L.foldl exitStep none

/-- The pair found has a positive denominator and is at most every exit parameter seen. -/
def ExitInv (L : List (ℤ × ℤ)) (r : Option (ℤ × ℤ)) : Prop :=
  (∀ p q, r = some (p, q) → 0 < q) ∧
    ∀ ab ∈ L, 0 ≤ ab.2 → ab.1 < 0 → ∃ p q, r = some (p, q) ∧ p * (ab.2 - ab.1) ≤ -ab.1 * q

theorem exitInv_step {M : List (ℤ × ℤ)} {acc : Option (ℤ × ℤ)} (h : ExitInv M acc) (ab : ℤ × ℤ) :
    ExitInv (M ++ [ab]) (exitStep acc ab) := by
  obtain ⟨hq, hm⟩ := h
  unfold exitStep
  split_ifs with hc
  · obtain ⟨hb, ha⟩ := hc
    rcases acc with _ | ⟨p0, q0⟩
    · refine ⟨fun p q h => ?_, fun ab' hab' hb' ha' => ?_⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
      · rcases List.mem_append.mp hab' with h1 | h1
        · obtain ⟨p, q, h2, _⟩ := hm ab' h1 hb' ha'
          exact absurd h2 (by simp)
        · rw [List.mem_singleton] at h1; subst h1; exact ⟨_, _, rfl, by rw [mul_comm]⟩
    · have hq0 := hq p0 q0 rfl
      dsimp only
      split_ifs with hlt
      · refine ⟨fun p q h => ?_, fun ab' hab' hb' ha' => ?_⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
        · rcases List.mem_append.mp hab' with h1 | h1
          · obtain ⟨p, q, h2, h3⟩ := hm ab' h1 hb' ha'
            simp only [Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            refine ⟨_, _, rfl, ?_⟩
            have hQ : 0 < ab'.2 - ab'.1 := by omega
            have hd : 0 < ab.2 - ab.1 := by omega
            have e1 := mul_lt_mul_of_pos_right hlt hQ
            have e2 := mul_le_mul_of_nonneg_right h3 hd.le
            have : q0 * (-ab.1 * (ab'.2 - ab'.1)) < q0 * (-ab'.1 * (ab.2 - ab.1)) := by nlinarith
            exact (lt_of_mul_lt_mul_left this hq0.le).le
          · rw [List.mem_singleton] at h1; subst h1; exact ⟨_, _, rfl, by rw [mul_comm]⟩
      · refine ⟨hq, fun ab' hab' hb' ha' => ?_⟩
        rcases List.mem_append.mp hab' with h1 | h1
        · exact hm ab' h1 hb' ha'
        · rw [List.mem_singleton] at h1; subst h1; exact ⟨_, _, rfl, by linarith⟩
  · refine ⟨hq, fun ab' hab' hb' ha' => ?_⟩
    rcases List.mem_append.mp hab' with h1 | h1
    · exact hm ab' h1 hb' ha'
    · rw [List.mem_singleton] at h1; subst h1; exact absurd ⟨hb', ha'⟩ hc

theorem exitInv_foldl : ∀ (L M : List (ℤ × ℤ)) (acc : Option (ℤ × ℤ)), ExitInv M acc →
    ExitInv (M ++ L) (L.foldl exitStep acc)
  | [], M, acc, h => by simpa using h
  | ab :: L, M, acc, h => by
    rw [List.foldl_cons]
    have := exitInv_foldl L (M ++ [ab]) _ (exitInv_step h ab)
    simpa using this

theorem exitT_spec (L : List (ℤ × ℤ)) : ExitInv L (exitT L) := by
  have := exitInv_foldl L [] none ⟨fun p q h => by simp at h, fun ab h => by simp at h⟩
  simpa [exitT] using this

/-- The exit point `w + (p / q)(v − w)`. -/
def exitQ (w v : ℤ × ℤ) (p q : ℤ) : ℚ × ℚ :=
  (((w.1 * q + p * (v.1 - w.1) : ℤ) : ℚ) / q, ((w.2 * q + p * (v.2 - w.2) : ℤ) : ℚ) / q)

theorem toR_exitQ (w v : ℤ × ℤ) {p q : ℤ} (hq : q ≠ 0) :
    toR (exitQ w v p q) = iR w + ((p : ℝ) / q) • (iR v - iR w) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  ext <;> simp only [toR, exitQ, iR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] <;> push_cast <;> field_simp

/-- The corners of the exit point from `w` towards `v`, from the two vertices' values. -/
def exitCorners (Lw Lv : List ℤ) (w v : ℤ × ℤ) : Poly :=
  match exitT (Lw.zip Lv) with
  | some (p, q) => corners (exitQ w v p q)
  | none => []

/-- The least exit parameter in floating point (a proposal, checked by `exitChk`). -/
def exitTF (Gv : List HPF) (w v : ℤ × ℤ) : Float :=
  Gv.foldl (fun t f =>
    let a := f.evFl w
    let b := f.evFl v
    if a < 0 && 0 ≤ b then min t (-a / (b - a)) else t) 1

def bnd38 (x : Int64) : Bool := decide (-274877906944 < x) && decide (x < 274877906944)

theorem bnd38_toInt {x : Int64} (h : bnd38 x = true) : -274877906944 < x.toInt ∧ x.toInt < 274877906944 := by
  simp only [bnd38, Bool.and_eq_true, decide_eq_true_eq, Int64.lt_iff_toInt_lt] at h
  have e1 : (-274877906944 : Int64).toInt = -274877906944 := rfl
  have e2 : (274877906944 : Int64).toInt = 274877906944 := rfl
  rw [e1, e2] at h
  exact h

/-- `f(w)·2²² + m(f(v) − f(w)) ≤ 0` in 64-bit arithmetic: the point `w + (m/2²²)(v − w)` is on the closed side of
`f`. False when a value is too large for the test. -/
def exitChk (m : Int64) (w v : ℤ × ℤ) (f : HPF) : Bool :=
  f.okAt w && f.okAt v && bnd38 (f.ev64 w) && bnd38 (f.ev64 v) &&
    decide (f.ev64 w * 4194304 + m * (f.ev64 v - f.ev64 w) ≤ 0)

theorem exitChk_sound {m : Int64} (hm : 0 ≤ m.toInt ∧ m.toInt ≤ 4194304) {w v : ℤ × ℤ} {f : HPF}
    (h : exitChk m w v f = true) : f.h.ev w * 4194304 + m.toInt * (f.h.ev v - f.h.ev w) ≤ 0 := by
  simp only [exitChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw, hv⟩, ba⟩, bb⟩, hle⟩ := h
  have ea := HPF.ev64_eq hw
  have eb := HPF.ev64_eq hv
  obtain ⟨a1, a2⟩ := bnd38_toInt ba
  obtain ⟨b1, b2⟩ := bnd38_toInt bb
  rw [ea] at a1 a2
  rw [eb] at b1 b2
  rw [Int64.le_iff_toInt_le] at hle
  have hK : (4194304 : Int64).toInt = 4194304 := rfl
  have hz : (0 : Int64).toInt = 0 := rfl
  have hd : (f.ev64 v - f.ev64 w).toInt = f.h.ev v - f.h.ev w := by
    rw [Int64.toInt_sub, eb, ea]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  have hmb : -2305843009213693952 ≤ m.toInt * (f.h.ev v - f.h.ev w) ∧
      m.toInt * (f.h.ev v - f.h.ev w) ≤ 2305843009213693952 := by
    obtain ⟨m0, m1⟩ := hm
    constructor
    · nlinarith [mul_nonneg m0 (by omega : (0 : ℤ) ≤ f.h.ev v - f.h.ev w + 549755813888)]
    · nlinarith [mul_nonneg m0 (by omega : (0 : ℤ) ≤ 549755813888 - (f.h.ev v - f.h.ev w))]
  have hmd : (m * (f.ev64 v - f.ev64 w)).toInt = m.toInt * (f.h.ev v - f.h.ev w) := by
    rw [Int64.toInt_mul, hd]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  have haK : (f.ev64 w * 4194304).toInt = f.h.ev w * 4194304 := by
    rw [Int64.toInt_mul, ea, hK]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  have hs : (f.ev64 w * 4194304 + m * (f.ev64 v - f.ev64 w)).toInt =
      f.h.ev w * 4194304 + m.toInt * (f.h.ev v - f.h.ev w) := by
    rw [Int64.toInt_add, haK, hmd]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  rw [hs, hz] at hle
  exact hle

/-- The exit corners of the segment from `w` to `v`: at the proposed grid point `w + (m/2²²)(v − w)` when every
half-plane of `Gv` passes `exitChk` there, else at the exact least parameter. -/
def exitPair (Gv : List HPF) (w v : ℤ × ℤ) : Poly :=
  let m := toIntF (exitTF Gv w v * 4194304) - 1
  if decide (0 ≤ m) && decide (m ≤ 4194304) && Gv.all (exitChk (Int64.ofInt m) w v) then
    corners (exitQ w v m 4194304)
  else exitCorners (Gv.map fun f => f.h.ev w) (Gv.map fun f => f.h.ev v) w v

theorem exitPair_spec {Gv : List HPF} {w v : ℤ × ℤ} {f : HPF} (hf : f ∈ Gv) (hv : 0 < f.h.ev v)
    (hw : f.h.ev w < 0) :
    ∃ t : ℝ, t ≤ -(f.h.ev w : ℝ) / (f.h.ev v - f.h.ev w) ∧ iR w + t • (iR v - iR w) ∈ (exitPair Gv w v).region := by
  have hd : (0 : ℝ) < f.h.ev v - f.h.ev w := by
    have : (0 : ℤ) < f.h.ev v - f.h.ev w := by omega
    exact_mod_cast this
  unfold exitPair
  dsimp only
  split_ifs with hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨⟨h0, h1⟩, hall⟩ := hc
    have hm : (Int64.ofInt (toIntF (exitTF Gv w v * 4194304) - 1)).toInt =
        toIntF (exitTF Gv w v * 4194304) - 1 := Int64.toInt_ofInt_of_le (by omega) (by omega)
    have key := exitChk_sound (by rw [hm]; exact ⟨h0, h1⟩) (hall f hf)
    rw [hm] at key
    refine ⟨((toIntF (exitTF Gv w v * 4194304) - 1 : ℤ) : ℝ) / 4194304, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by norm_num) hd]
      have : ((f.h.ev w * 4194304 + (toIntF (exitTF Gv w v * 4194304) - 1) * (f.h.ev v - f.h.ev w) : ℤ) : ℝ)
          ≤ 0 := by
        exact_mod_cast key
      push_cast at this ⊢
      linarith
    · have := toR_exitQ w v (p := toIntF (exitTF Gv w v * 4194304) - 1) (q := 4194304) (by norm_num)
      have e4 : ((4194304 : ℤ) : ℝ) = 4194304 := by norm_num
      rw [e4] at this
      rw [← this]
      exact toR_mem_corners _
  · have hmem : (f.h.ev w, f.h.ev v) ∈ (Gv.map fun f => f.h.ev w).zip (Gv.map fun f => f.h.ev v) := by
      rw [List.zip_map']
      exact List.mem_map.mpr ⟨f, hf, rfl⟩
    obtain ⟨hq, hm⟩ := exitT_spec ((Gv.map fun f => f.h.ev w).zip (Gv.map fun f => f.h.ev v))
    obtain ⟨p, q, hpq, hle2⟩ := hm _ hmem hv.le hw
    have hq0 := hq p q hpq
    refine ⟨(p : ℝ) / q, ?_, ?_⟩
    · rw [div_le_div_iff₀ (by exact_mod_cast hq0) hd]
      have : (p : ℝ) * (f.h.ev v - f.h.ev w) ≤ -(f.h.ev w) * q := by exact_mod_cast hle2
      linarith
    · rw [← toR_exitQ w v hq0.ne']
      unfold exitCorners
      rw [hpq]
      exact toR_mem_corners _

theorem crs_eq_param (A B K : ℝ) {v w : ℝ × ℝ} (h : aff A B K v ≠ aff A B K w) :
    crs A B K v w = w + (aff A B K w / (aff A B K w - aff A B K v)) • (v - w) := by
  have hd : aff A B K w - aff A B K v ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  ext <;> simp only [crs, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] <;> field_simp <;> ring

/-- Along a segment from `w` to `v`, a point past one in a convex set, and before `v`, is in it too. -/
theorem seg_mem {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {w v : ℝ × ℝ} {t s : ℝ} (hts : t ≤ s) (hs : s ≤ 1)
    (he : w + t • (v - w) ∈ C) (hv : v ∈ C) : w + s • (v - w) ∈ C := by
  rcases (hts.trans hs).lt_or_eq with h | h
  · have hd : 0 < 1 - t := by linarith
    have hd' : 1 - t ≠ 0 := hd.ne'
    have := hC.add_smul_sub_mem he hv (t := (s - t) / (1 - t))
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
    convert this using 1
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul] <;> field_simp <;> ring
  · have : s = 1 := le_antisymm hs (by linarith)
    subst this
    simpa using hv

/-! ## Anchors: checked exit points shared by all pairs

An anchor is a grid point `w + (m/2²²)(v − w)` on a segment from a vertex in `Open(G)`, checked to lie on the closed
side of every half-plane of `G` (`mkAnchor_sound`). When the line through a pair `(w, v)` crosses the segment between
two anchors, the crossing is on the closed side of every half-plane too, so it can stand for the pair's exit point
(`chord_spec`); only the pairs for which no two anchors do this need their own exit point. -/

/-- A grid point `w + (m/2²²)(v − w)`, with the point scaled by `2²²` kept as `pt`. -/
structure Anchor where
  w : ℤ × ℤ
  v : ℤ × ℤ
  m : ℤ
  pt : ℤ × ℤ
  hpt : pt = (w.1 * 4194304 + m * (v.1 - w.1), w.2 * 4194304 + m * (v.2 - w.2))

def Anchor.ofM (w v : ℤ × ℤ) (m : ℤ) : Anchor :=
  ⟨w, v, m, (w.1 * 4194304 + m * (v.1 - w.1), w.2 * 4194304 + m * (v.2 - w.2)), rfl⟩

@[simp] theorem Anchor.ofM_w (w v : ℤ × ℤ) (m : ℤ) : (Anchor.ofM w v m).w = w := rfl
@[simp] theorem Anchor.ofM_v (w v : ℤ × ℤ) (m : ℤ) : (Anchor.ofM w v m).v = v := rfl
@[simp] theorem Anchor.ofM_m (w v : ℤ × ℤ) (m : ℤ) : (Anchor.ofM w v m).m = m := rfl

/-- The anchor point. -/
noncomputable def Anchor.r (a : Anchor) : ℝ × ℝ := iR a.w + ((a.m : ℝ) / 4194304) • (iR a.v - iR a.w)

/-- The proposed grid step of the exit from `w` towards `v`. -/
def anchorM (G : List HPF) (w v : ℤ × ℤ) : ℤ := toIntF (exitTF (G.filter fun f => evNonnegF f v) w v * 4194304) - 1

/-- An anchor on the segment from `w` to `v`, checked: `w` is in `Open(G)` and the point is on the closed side of every
half-plane that `v` fails. -/
def mkAnchor (G : List HPF) (w v : ℤ × ℤ) : Option Anchor :=
  let m := anchorM G w v
  if decide (0 ≤ m) && decide (m ≤ 4194304) && G.all (fun f => !evNonnegF f w) &&
      (G.filter fun f => evNonnegF f v).all (exitChk (Int64.ofInt m) w v) then some (Anchor.ofM w v m)
  else none

/-- The real value of a half-plane's function. -/
def evR (h : HP) (x : ℝ × ℝ) : ℝ := h.a * x.1 + h.b * x.2 - h.k

theorem evR_iR (h : HP) (v : ℤ × ℤ) : evR h (iR v) = h.ev v := by
  simp only [evR, iR, HP.ev]
  push_cast
  ring

theorem evR_line (h : HP) (w v : ℝ × ℝ) (t : ℝ) :
    evR h (w + t • (v - w)) = evR h w + t * (evR h v - evR h w) := by
  simp only [evR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  ring

theorem mkAnchor_sound {G : List HPF} {w v : ℤ × ℤ} {a : Anchor} (h : mkAnchor G w v = some a) :
    (∀ f ∈ G, evR f.h a.r ≤ 0) ∧ toR (exitQ a.w a.v a.m 4194304) = a.r := by
  unfold mkAnchor at h
  generalize anchorM G w v = m at h
  dsimp only at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨h0, h1⟩, hin⟩, hall⟩ := hc
  have hm : (Int64.ofInt m).toInt = m := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / 4194304 := div_nonneg (by exact_mod_cast h0) (by norm_num)
  have hm1 : (m : ℝ) / 4194304 ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact_mod_cast h1
  refine ⟨fun f hf => ?_, ?_⟩
  · simp only [Anchor.r, Anchor.ofM_w, Anchor.ofM_v, Anchor.ofM_m]
    rw [evR_line, evR_iR, evR_iR]
    have hw : f.h.ev w < 0 := by
      have := hin f hf
      rw [evNonnegF_eq] at this
      simpa using this
    have hw' : (f.h.ev w : ℝ) < 0 := by exact_mod_cast hw
    by_cases hv : 0 ≤ f.h.ev v
    · have key := exitChk_sound (by rw [hm]; exact ⟨h0, h1⟩)
        (hall f (List.mem_filter.mpr ⟨hf, by rw [evNonnegF_eq]; exact decide_eq_true hv⟩))
      rw [hm] at key
      have k2 : ((f.h.ev w * 4194304 + m * (f.h.ev v - f.h.ev w) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast key
      push_cast at k2
      have e : (f.h.ev w : ℝ) + (m : ℝ) / 4194304 * ((f.h.ev v : ℝ) - f.h.ev w) =
          ((f.h.ev w : ℝ) * 4194304 + m * ((f.h.ev v : ℝ) - f.h.ev w)) / 4194304 := by
        field_simp
      rw [e]
      exact div_nonpos_of_nonpos_of_nonneg k2 (by norm_num)
    · push_neg at hv
      have hv' : (f.h.ev v : ℝ) < 0 := by exact_mod_cast hv
      nlinarith [mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ -(f.h.ev v : ℝ)),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - (m : ℝ) / 4194304) (by linarith : (0 : ℝ) ≤ -(f.h.ev w : ℝ))]
  · simp only [Anchor.r, Anchor.ofM_w, Anchor.ofM_v, Anchor.ofM_m]
    rw [toR_exitQ w v (by norm_num)]
    norm_num

/-- The real side of `x` against the line from `w` to `v`. -/
def crossR3 (w v x : ℝ × ℝ) : ℝ := (v.1 - w.1) * (x.2 - w.2) - (v.2 - w.2) * (x.1 - w.1)

/-- The side of a scaled point against the line from `w` to `v`, scaled by `2²²`. -/
def sideZ (w v : ℤ × ℤ) (x : ℤ × ℤ) : ℤ := (v.1 - w.1) * (x.2 - w.2 * 4194304) - (v.2 - w.2) * (x.1 - w.1 * 4194304)

theorem sideZ_eq (w v : ℤ × ℤ) (a : Anchor) : (sideZ w v a.pt : ℝ) = 4194304 * crossR3 (iR w) (iR v) a.r := by
  rw [a.hpt]
  simp only [sideZ, Anchor.r, crossR3, iR, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
  push_cast
  field_simp

/-- The line through `w` and `v` meets the segment between two anchors, which are on strictly different sides or one
on it. -/
def chordOK (w v : ℤ × ℤ) (a1 a2 : Anchor) : Bool :=
  let s1 := sideZ w v a1.pt
  let s2 := sideZ w v a2.pt
  (decide (s1 ≤ 0) && decide (0 ≤ s2) || decide (s2 ≤ 0) && decide (0 ≤ s1)) && decide (s1 ≠ s2)

theorem crossR3_line (w v x y : ℝ × ℝ) (l : ℝ) :
    crossR3 w v (x + l • (y - x)) = crossR3 w v x + l * (crossR3 w v y - crossR3 w v x) := by
  simp only [crossR3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul]
  ring

theorem on_line {w v c : ℝ × ℝ} (h : crossR3 w v c = 0) (hne : v ≠ w) : ∃ t : ℝ, c = w + t • (v - w) := by
  have hn : 0 < (v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2 := by
    by_contra hc
    push_neg at hc
    have h1 : v.1 - w.1 = 0 := by nlinarith [sq_nonneg (v.1 - w.1), sq_nonneg (v.2 - w.2)]
    have h2 : v.2 - w.2 = 0 := by nlinarith [sq_nonneg (v.1 - w.1), sq_nonneg (v.2 - w.2)]
    exact hne (Prod.ext (by linarith) (by linarith))
  simp only [crossR3] at h
  have k1 : ((c.1 - w.1) * (v.1 - w.1) + (c.2 - w.2) * (v.2 - w.2)) * (v.1 - w.1) =
      (c.1 - w.1) * ((v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2) := by
    linear_combination (v.2 - w.2) * h
  have k2 : ((c.1 - w.1) * (v.1 - w.1) + (c.2 - w.2) * (v.2 - w.2)) * (v.2 - w.2) =
      (c.2 - w.2) * ((v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2) := by
    linear_combination (-(v.1 - w.1)) * h
  refine ⟨((c.1 - w.1) * (v.1 - w.1) + (c.2 - w.2) * (v.2 - w.2)) / ((v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2), ?_⟩
  have q1 : ((c.1 - w.1) * (v.1 - w.1) + (c.2 - w.2) * (v.2 - w.2)) / ((v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2) *
      (v.1 - w.1) = c.1 - w.1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hn.ne']
    exact k1
  have q2 : ((c.1 - w.1) * (v.1 - w.1) + (c.2 - w.2) * (v.2 - w.2)) / ((v.1 - w.1) ^ 2 + (v.2 - w.2) ^ 2) *
      (v.2 - w.2) = c.2 - w.2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hn.ne']
    exact k2
  ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    smul_eq_mul] <;> linarith

theorem chord_spec {G : List HPF} {w v : ℤ × ℤ} {a1 a2 : Anchor} {C : Set (ℝ × ℝ)} (hC : Convex ℝ C)
    (h1 : ∀ f ∈ G, evR f.h a1.r ≤ 0) (h2 : ∀ f ∈ G, evR f.h a2.r ≤ 0) (hC1 : a1.r ∈ C) (hC2 : a2.r ∈ C)
    (hch : chordOK w v a1 a2 = true) {f : HPF} (hf : f ∈ G) (hv : 0 < f.h.ev v) (hw : f.h.ev w < 0) :
    ∃ t : ℝ, t ≤ -(f.h.ev w : ℝ) / (f.h.ev v - f.h.ev w) ∧ iR w + t • (iR v - iR w) ∈ C := by
  simp only [chordOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ne_eq] at hch
  obtain ⟨hs, hne⟩ := hch
  have e1 := sideZ_eq w v a1
  have e2 := sideZ_eq w v a2
  set c1 := crossR3 (iR w) (iR v) a1.r
  set c2 := crossR3 (iR w) (iR v) a2.r
  have hD : (0 : ℝ) < 4194304 := by norm_num
  have hne' : c1 ≠ c2 := by
    intro h
    apply hne
    have : ((sideZ w v a1.pt : ℤ) : ℝ) = (sideZ w v a2.pt : ℝ) := by rw [e1, e2, h]
    exact_mod_cast this
  have hsg : (c1 ≤ 0 ∧ 0 ≤ c2) ∨ (c2 ≤ 0 ∧ 0 ≤ c1) := by
    rcases hs with ⟨p, q⟩ | ⟨p, q⟩
    · left
      have p' : ((sideZ w v a1.pt : ℤ) : ℝ) ≤ 0 := by exact_mod_cast p
      have q' : (0 : ℝ) ≤ ((sideZ w v a2.pt : ℤ) : ℝ) := by exact_mod_cast q
      rw [e1] at p'; rw [e2] at q'
      constructor <;> nlinarith
    · right
      have p' : ((sideZ w v a2.pt : ℤ) : ℝ) ≤ 0 := by exact_mod_cast p
      have q' : (0 : ℝ) ≤ ((sideZ w v a1.pt : ℤ) : ℝ) := by exact_mod_cast q
      rw [e2] at p'; rw [e1] at q'
      constructor <;> nlinarith
  have hd : c1 - c2 ≠ 0 := sub_ne_zero.mpr hne'
  set l := c1 / (c1 - c2) with hl
  have hl01 : 0 ≤ l ∧ l ≤ 1 := by
    rcases hsg with ⟨p, q⟩ | ⟨p, q⟩
    · have hlt : c1 - c2 < 0 := lt_of_le_of_ne (by linarith) hd
      exact ⟨div_nonneg_of_nonpos p hlt.le, by rw [hl, div_le_one_of_neg hlt]; linarith⟩
    · have hgt : 0 < c1 - c2 := lt_of_le_of_ne (by linarith) (Ne.symm hd)
      exact ⟨div_nonneg q hgt.le, by rw [hl, div_le_one hgt]; linarith⟩
  have hcC : a1.r + l • (a2.r - a1.r) ∈ C := hC.add_smul_sub_mem hC1 hC2 hl01
  have hcross : crossR3 (iR w) (iR v) (a1.r + l • (a2.r - a1.r)) = 0 := by
    rw [crossR3_line, hl]
    field_simp
    ring
  have hvw : iR v ≠ iR w := by
    intro h
    apply hne'
    simp only [c1, c2, crossR3, h, sub_self, zero_mul]
  obtain ⟨t, ht⟩ := on_line hcross hvw
  have hev : evR f.h (a1.r + l • (a2.r - a1.r)) ≤ 0 := by
    rw [evR_line]
    have := h1 f hf
    have := h2 f hf
    nlinarith [mul_nonneg hl01.1 (by linarith : (0 : ℝ) ≤ -evR f.h a2.r),
      mul_nonneg (by linarith [hl01.2] : (0 : ℝ) ≤ 1 - l) (by linarith : (0 : ℝ) ≤ -evR f.h a1.r)]
  rw [ht, evR_line, evR_iR, evR_iR] at hev
  have hd2 : (0 : ℝ) < f.h.ev v - f.h.ev w := by
    have : (0 : ℤ) < f.h.ev v - f.h.ev w := by omega
    exact_mod_cast this
  refine ⟨t, ?_, ht ▸ hcC⟩
  rw [le_div_iff₀ hd2]
  linarith

/-- Candidate anchor segments: the edges of `P` from a vertex in `Open(G)` to one outside (a proposal; `mkAnchor`
checks each). -/
def anchorCands (P : Poly) (G : List HPF) : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  let isIn := fun v => G.all fun f => !evNonnegF f v
  (closedPairs P).filterMap fun pq =>
    if isIn pq.1 && !isIn pq.2 then some (pq.1, pq.2)
    else if isIn pq.2 && !isIn pq.1 then some (pq.2, pq.1) else none

theorem mem_of_pairsOf {α : Type*} : ∀ {L : List α} {p : α × α}, p ∈ pairsOf L → p.1 ∈ L ∧ p.2 ∈ L
  | a :: b :: rest, p, h => by
    simp only [pairsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨h1, h2⟩ := mem_of_pairsOf h
      exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2⟩
  | [], p, h => by simp [pairsOf] at h
  | [_], p, h => by simp [pairsOf] at h

/-- The exit points that a pair needs: none when the line through it crosses between two consecutive anchors. -/
def pairPts (anc : List Anchor) (Gv : List HPF) (w v : ℤ × ℤ) : Poly :=
  if (pairsOf anc).any (fun ch => chordOK w v ch.1 ch.2) then [] else exitPair Gv w v

/-- **G3, the exit form.** The vertices outside `Open(G)`, the corners of the anchors, and the exit corners of the
pairs from a vertex inside to one outside that no two anchors cover. -/
def exitPts (P : Poly) (G : List HPF) : Poly :=
  let ins := P.filter fun w => G.all fun f => !evNonnegF f w
  let outs := (P.filter fun v => G.any fun f => evNonnegF f v).map fun v => (v, G.filter fun f => evNonnegF f v)
  let anc := (anchorCands P G).filterMap fun wv => mkAnchor G wv.1 wv.2
  outs.map Prod.fst ++ anc.flatMap (fun a => corners (exitQ a.w a.v a.m 4194304)) ++
    ins.flatMap fun w => outs.flatMap fun vg => pairPts anc vg.2 w vg.1
theorem exitPts_sound {P : Poly} {G : List HPF} {f : HPF} (hf : f ∈ G) {x : ℝ × ℝ} (hx : x ∈ P.region)
    (hle : (f.h.k : ℝ) ≤ f.h.a * x.1 + f.h.b * x.2) : x ∈ (exitPts P G).region := by
  have hconv : Convex ℝ (exitPts P G).region := convex_convexHull ℝ _
  have hout : ∀ v ∈ P, ¬ (∀ g ∈ G, g.h.ev v < 0) → iR v ∈ (exitPts P G).region := by
    intro v hv hn
    apply Poly.iR_mem_region
    unfold exitPts
    push_neg at hn
    obtain ⟨g, hg, h'⟩ := hn
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(v, G.filter fun f => evNonnegF f v),
      List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, List.any_eq_true.mpr ⟨g, hg, by
        rw [evNonnegF_eq]; exact decide_eq_true h'⟩⟩, rfl⟩, rfl⟩))
  have hanc : ∀ a ∈ (anchorCands P G).filterMap (fun wv => mkAnchor G wv.1 wv.2),
      (∀ g ∈ G, evR g.h a.r ≤ 0) ∧ a.r ∈ (exitPts P G).region := by
    intro a ha
    obtain ⟨wv, -, hm⟩ := List.mem_filterMap.mp ha
    obtain ⟨h1, h2⟩ := mkAnchor_sound hm
    refine ⟨h1, ?_⟩
    rw [← h2]
    refine Poly.region_mono (fun u hu => ?_) (toR_mem_corners _)
    unfold exitPts
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hu⟩))
  have hcor : ∀ w ∈ P, ∀ v ∈ P, (∀ g ∈ G, g.h.ev w < 0) → ¬ (∀ g ∈ G, g.h.ev v < 0) →
      (pairPts ((anchorCands P G).filterMap fun wv => mkAnchor G wv.1 wv.2) (G.filter fun f => evNonnegF f v) w
        v).region ⊆ (exitPts P G).region := by
    intro w hw v hv hwi hvo
    apply Poly.region_mono
    intro u hu
    unfold exitPts
    push_neg at hvo
    obtain ⟨g, hg, h'⟩ := hvo
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨w, List.mem_filter.mpr ⟨hw, ?_⟩,
      List.mem_flatMap.mpr ⟨(v, G.filter fun f => evNonnegF f v), List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv,
      List.any_eq_true.mpr ⟨g, hg, by rw [evNonnegF_eq]; exact decide_eq_true h'⟩⟩, rfl⟩, hu⟩⟩)
    exact List.all_eq_true.mpr fun g hg => by rw [evNonnegF_eq]; simpa using hwi g hg
  have hneg : ∀ y : ℤ × ℤ, aff f.h.neg.a f.h.neg.b f.h.neg.k (iR y) = -(f.h.ev y : ℝ) := by
    intro y
    rw [aff_iR]
    simp only [HP.ev, HP.neg]
    push_cast
    ring
  refine cut_mem (A := (f.h.neg.a : ℝ)) (B := f.h.neg.b) (K := f.h.neg.k) (s := P.pts) hconv ?_ ?_ hx ?_
  · rintro _ ⟨v, hv, rfl⟩ hle'
    rw [hneg] at hle'
    refine hout v hv fun h => ?_
    have : (f.h.ev v : ℝ) < 0 := by exact_mod_cast h f hf
    linarith
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hav haw
    rw [crs_eq_param _ _ _ (hav.trans haw).ne]
    simp only [hneg] at hav haw ⊢
    have hv0 : 0 < f.h.ev v := by exact_mod_cast (by linarith : (0 : ℝ) < f.h.ev v)
    have hw0 : f.h.ev w < 0 := by exact_mod_cast (by linarith : (f.h.ev w : ℝ) < 0)
    have hvo : ¬ (∀ g ∈ G, g.h.ev v < 0) := fun h => by have := h f hf; omega
    have hvR := hout v hv hvo
    rw [show -(f.h.ev w : ℝ) - -(f.h.ev v : ℝ) = f.h.ev v - f.h.ev w by ring]
    have hs1 : -(f.h.ev w : ℝ) / (f.h.ev v - f.h.ev w) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    by_cases hwi : ∀ g ∈ G, g.h.ev w < 0
    · have hfv : f ∈ G.filter fun f => evNonnegF f v :=
        List.mem_filter.mpr ⟨hf, by rw [evNonnegF_eq]; exact decide_eq_true hv0.le⟩
      by_cases hch : ((pairsOf ((anchorCands P G).filterMap fun wv => mkAnchor G wv.1 wv.2)).any fun ch =>
          chordOK w v ch.1 ch.2) = true
      · obtain ⟨ch, hch', hc⟩ := List.any_eq_true.mp hch
        obtain ⟨ha1, ha2⟩ := mem_of_pairsOf hch'
        obtain ⟨t, ht, hE⟩ := chord_spec hconv (hanc _ ha1).1 (hanc _ ha2).1 (hanc _ ha1).2 (hanc _ ha2).2 hc hf
          hv0 hw0
        exact seg_mem hconv ht hs1 hE hvR
      · obtain ⟨t, ht, hE⟩ := exitPair_spec hfv hv0 hw0
        have hP : pairPts ((anchorCands P G).filterMap fun wv => mkAnchor G wv.1 wv.2)
            (G.filter fun f => evNonnegF f v) w v = exitPair (G.filter fun f => evNonnegF f v) w v := by
          unfold pairPts
          rw [if_neg hch]
        have hE' := hcor w hw v hv hwi hvo (by rw [hP]; exact hE)
        exact seg_mem hconv ht hs1 hE' hvR
    · exact hconv.add_smul_sub_mem (hout w hw hwi) hvR ⟨div_nonneg (by linarith) (by linarith), hs1⟩
  · simp only [aff, HP.neg]
    push_cast
    linarith

/-- **G3, fast.** Keep `P` when one half-plane of `F` has every vertex on its far side, or when no vertex is in
`Open` of the touching half-planes; otherwise the exit form with the touching half-planes. -/
def removeOpenX (P : Poly) (F : List HPF) : Poly :=
  if F.any (fun f => P.all (evNonnegF f)) then P else
  let G := F.filter fun f => P.any (evNonnegF f)
  if P.all (fun v => G.any fun f => evNonnegF f v) then P else exitPts P G

theorem removeOpenX_sound {P : Poly} {F : List HPF} {x : ℝ × ℝ} (hx : x ∈ P.region)
    (ho : ¬ OpenR (F.map HPF.h) x) : x ∈ (removeOpenX P F).region := by
  unfold removeOpenX
  dsimp only
  split_ifs
  · exact hx
  · exact hx
  · simp only [OpenR, not_forall, not_lt] at ho
    obtain ⟨η, hη, hle⟩ := ho
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hη
    by_cases ht : P.any (evNonnegF f) = true
    · exact exitPts_sound (List.mem_filter.mpr ⟨hf, ht⟩) hx hle
    · exfalso
      have hsub : P.pts ⊆ {y | OpenR [f.h] y} := by
        rintro _ ⟨v, hv, rfl⟩
        have hv' : ¬ (0 ≤ f.h.ev v) := by
          intro h0
          apply ht
          exact List.any_eq_true.mpr ⟨v, hv, by rw [evNonnegF_eq]; exact decide_eq_true h0⟩
        exact openR_iR (by simp [inOpen]; omega)
      have := convexHull_min hsub (convex_openR [f.h]) hx f.h (List.mem_singleton_self f.h)
      linarith

/-- Remove a table's family from a polygon, and take the checked hull if anything changed. -/
def removeTab (tab : Tab) (k j : ℕ) (Pg : Poly) : Poly :=
  match tab.getD (k, j) none with
  | some F => let R := removeOpenX Pg F; if R == Pg then Pg else hullC R
  | none => Pg

theorem removeTab_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} {tab : Tab} (htab : TabOK C P bin tab) {i j k : ℕ}
    (hj : j ∈ C.owners) (hi : i ∈ C.owners) (hij : i ≠ j) (hk : bin i = k) {Pg : Poly}
    (hp : P.centre i ∈ Pg.region) : P.centre i ∈ (removeTab tab k j Pg).region := by
  unfold removeTab
  split
  · rename_i F hF
    have hR := removeOpenX_sound hp (htab k j F hF hj i hi hij hk)
    dsimp only
    split_ifs
    · exact hp
    · exact hullC_sup _ hR
  · exact hp

/-- Remove the families of every other owned tile. -/
def removeAll (C : Ctx) (tab : Tab) (i k : ℕ) (Pg : Poly) : Poly :=
  C.owners.foldl (fun Q j => if j = i then Q else removeTab tab k j Q) Pg

theorem removeAll_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} {tab : Tab} (htab : TabOK C P bin tab) {i k : ℕ}
    (hi : i ∈ C.owners) (hk : bin i = k) {Pg : Poly} (hp : P.centre i ∈ Pg.region) :
    P.centre i ∈ (removeAll C tab i k Pg).region := by
  unfold removeAll
  suffices ∀ L : List ℕ, (∀ j ∈ L, j ∈ C.owners) → ∀ Q : Poly, P.centre i ∈ Q.region →
      P.centre i ∈ (L.foldl (fun Q j => if j = i then Q else removeTab tab k j Q) Q).region from
    this _ (fun j hj => hj) _ hp
  intro L
  induction L with
  | nil => intro _ Q hQ; exact hQ
  | cons j L ih =>
    intro hL Q hQ
    rw [List.foldl_cons]
    refine ih (fun j' hj' => hL j' (List.mem_cons_of_mem _ hj')) _ ?_
    split_ifs with hji
    · exact hQ
    · exact removeTab_sound htab (hL j List.mem_cons_self) hi (Ne.symm hji) hk hQ

/-- The checked hull of a changed polygon; the old one when nothing changed. -/
def hullIf (A Pg : Poly) : Poly := if A == Pg then Pg else hullC A

theorem hullIf_sound {A Pg : Poly} {x : ℝ × ℝ} (hA : x ∈ A.region) (hp : x ∈ Pg.region) :
    x ∈ (hullIf A Pg).region := by
  unfold hullIf
  split_ifs
  · exact hp
  · exact hullC_sup _ hA

/-- The axis cut keeps the polygon: every vertex already satisfies the shifted half-plane (a fast test; keeping is
always sound). -/
def axisKeep (H : Poly) (n : HP) (Pg : Poly) : Bool :=
  match minDot H (n.a, n.b) with
  | some m => let f := HPF.of (HP.neg ⟨n.a, n.b, n.k + m⟩); Pg.all (evNonnegF f)
  | none => true

def axisCutF (H : Poly) (n : HP) (Pg : Poly) : Poly := if axisKeep H n Pg then Pg else axisCut H n Pg

def axisCutsF (H : Poly) (axes : List HP) (Pg : Poly) : Poly := axes.foldl (fun Q n => axisCutF H n Q) Pg

theorem axisCutsF_sound {D : ℝ} {H : Poly} {p : ℝ × ℝ} {c s : ℝ} (hH : H.region ⊆ Sq D p c s) :
    ∀ (axes : List HP) (Pg : Poly), (∀ n ∈ axes, ∀ h ∈ Sq D 0 c s, n.Holds h) → p ∈ Pg.region →
      p ∈ (axisCutsF H axes Pg).region
  | [], _, _, hp => hp
  | n :: rest, Pg, hn, hp => by
    simp only [axisCutsF, List.foldl_cons]
    refine axisCutsF_sound hH rest _ (fun n' hn' => hn n' (List.mem_cons_of_mem _ hn')) ?_
    unfold axisCutF
    split_ifs
    · exact hp
    · exact axisCut_sound hH (hn n (List.mem_cons_self ..)) hp

/-- §5.4 (c) for one live row: axis cuts (with the round's starting sure region), bans, and arc-pair bans. -/
def rowPoly (C : Ctx) (st0 : State) (bt at' : Tab) (arcs : Bool) (i k : ℕ) (Pg : Poly) : Poly :=
  let Pg := removeAll C bt i k (hullIf (axisCutsF (st0.sure i) (C.row k).axes Pg) Pg)
  if arcs then removeAll C at' i k Pg else Pg

theorem rowPoly_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK) {st0 : State}
    (hs0 : st0.Sound C P bin) {bt at' : Tab} (hbt : TabOK C P bin bt) (hat : TabOK C P bin at') (arcs : Bool)
    {i k : ℕ} (hi : i ∈ C.owners) (hk : bin i = k) {Pg : Poly} (hp : P.centre i ∈ Pg.region) :
    P.centre i ∈ (rowPoly C st0 bt at' arcs i k Pg).region := by
  unfold rowPoly
  have hA : P.centre i ∈ (axisCutsF (st0.sure i) (C.row k).axes Pg).region := by
    subst hk; exact axisCutsF_sound (hs0 i hi).1 _ _ (axes_hold hG hR hi) hp
  have h2 := removeAll_sound hbt hi hk (hullIf_sound hA hp)
  dsimp only
  split_ifs
  · exact removeAll_sound hat hi hk h2
  · exact h2

/-- One live row of tile `i`; the flag records a change. -/
def rowStep (C : Ctx) (st0 : State) (bt at' : Tab) (arcs : Bool) (i : ℕ) (acc : State × Bool) (k : ℕ) :
    State × Bool :=
  let Pg := acc.1.poss k i
  if Pg.isEmpty then acc else
    let Q := rowPoly C st0 bt at' arcs i k Pg
    if Q == Pg then acc else (acc.1.setPoss k i Q, true)

theorem rowStep_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK) {st0 : State}
    (hs0 : st0.Sound C P bin) {bt at' : Tab} (hbt : TabOK C P bin bt) (hat : TabOK C P bin at') (arcs : Bool)
    (i : ℕ) (acc : State × Bool) (hs : acc.1.Sound C P bin) (k : ℕ) :
    (rowStep C st0 bt at' arcs i acc k).1.Sound C P bin := by
  unfold rowStep
  dsimp only
  split_ifs
  · exact hs
  · exact hs
  · exact sound_setPoss hs fun hi hk => rowPoly_sound hG hR hs0 hbt hat arcs hi hk (hk ▸ (hs i hi).2)

/-- Reason 1 or reason 2 for tile `i`. -/
def tileConflict (C : Ctx) (st : State) (i : ℕ) : Bool :=
  (List.range C.N).all (fun k => (st.poss k i).isEmpty) ||
    C.owners.any fun j => decide (j ≠ i) && meetQ (st.sure i) (st.sure j)

theorem tileConflict_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) {st : State}
    (hs : st.Sound C P bin) {i : ℕ} (hi : i ∈ C.owners) : tileConflict C st i = false := by
  unfold tileConflict
  rw [Bool.or_eq_false_iff]
  constructor
  · rw [Bool.eq_false_iff]
    intro hall
    rw [List.all_eq_true] at hall
    have := hall (bin i) (List.mem_range.mpr (hG.1 i hi).1)
    exact Poly.ne_nil_of_mem (hs i hi).2 (List.isEmpty_iff.mp this)
  · rw [List.any_eq_false]
    intro j hj hij
    rw [Bool.and_eq_true, decide_eq_true_eq] at hij
    obtain ⟨x, hxi, hxj⟩ := meetQ_sound hij.2
    exact Set.disjoint_left.mp (hG.2.1 i hi j hj (Ne.symm hij.1)) ((hs i hi).1 hxi) ((hs j hj).1 hxj)

/-- Tile `i`'s turn: its live rows, then new sure points, then the conflict test. -/
def tileStep (C : Ctx) (st0 : State) (bt at' : Tab) (arcs : Bool) (acc : State × Bool) (i : ℕ) :
    Option (State × Bool) :=
  let acc := (List.range C.N).foldl (rowStep C st0 bt at' arcs i) acc
  let st := acc.1
  let st' := addSure C st i (propose C.D (sigmaOf C st i))
  let ch := acc.2 || (st'.sure i != st.sure i)
  if tileConflict C st' i then none else some (st', ch)

theorem foldl_rowStep_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK)
    {st0 : State} (hs0 : st0.Sound C P bin) {bt at' : Tab} (hbt : TabOK C P bin bt) (hat : TabOK C P bin at')
    (arcs : Bool) (i : ℕ) : ∀ (L : List ℕ) (acc : State × Bool), acc.1.Sound C P bin →
      (L.foldl (rowStep C st0 bt at' arcs i) acc).1.Sound C P bin
  | [], _, hs => hs
  | k :: L, acc, hs => foldl_rowStep_sound hG hR hs0 hbt hat arcs i L _ (rowStep_sound hG hR hs0 hbt hat arcs i acc hs k)

theorem tileStep_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK) {st0 : State}
    (hs0 : st0.Sound C P bin) {bt at' : Tab} (hbt : TabOK C P bin bt) (hat : TabOK C P bin at') (arcs : Bool)
    (acc : State × Bool) (hs : acc.1.Sound C P bin) {i : ℕ} (hi : i ∈ C.owners) :
    ∃ acc', tileStep C st0 bt at' arcs acc i = some acc' ∧ acc'.1.Sound C P bin := by
  have h1 := foldl_rowStep_sound hG hR hs0 hbt hat arcs i (List.range C.N) acc hs
  have h2 := addSure_sound hG hR h1 i
    (propose C.D (sigmaOf C ((List.range C.N).foldl (rowStep C st0 bt at' arcs i) acc).1 i))
  unfold tileStep
  dsimp only
  rw [tileConflict_sound hG h2 hi]
  exact ⟨_, rfl, h2⟩

/-- **One round** (§5.4): the tables from the round's start, then every owned tile in turn. `none` is a conflict;
the flag records a change. -/
def round (C : Ctx) (pre : Pre) (t : ℕ) (st0 : State) : Option (State × Bool) :=
  let arcs := t % 4 == 0
  let bt := banTab C st0
  let at' := if arcs then arcTab C pre st0 else ∅
  C.owners.foldlM (tileStep C st0 bt at' arcs) (st0, false)

theorem foldlM_inv {α β : Type} (f : β → α → Option β) (I : β → Prop) :
    ∀ (L : List α), (∀ x ∈ L, ∀ b, I b → ∃ b', f b x = some b' ∧ I b') →
      ∀ b, I b → ∃ b', L.foldlM f b = some b' ∧ I b'
  | [], _, b, hb => ⟨b, rfl, hb⟩
  | x :: L, hf, b, hb => by
    obtain ⟨b1, h1, hb1⟩ := hf x List.mem_cons_self b hb
    rw [List.foldlM_cons, h1]
    exact foldlM_inv f I L (fun y hy => hf y (List.mem_cons_of_mem _ hy)) b1 hb1

theorem round_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK)
    (hL : LamValid C.D C.N (lamArc C.D C.N)) (t : ℕ) {st0 : State} (hs0 : st0.Sound C P bin) :
    ∃ r, round C (Pre.of C) t st0 = some r ∧ r.1.Sound C P bin := by
  have hbt := banTab_ok hG hR hs0
  have hat : TabOK C P bin (if t % 4 == 0 then arcTab C (Pre.of C) st0 else ∅) := by
    split_ifs
    · exact arcTab_ok hG hL hs0
    · exact tabOK_empty
  exact foldlM_inv _ (fun acc : State × Bool => acc.1.Sound C P bin) C.owners
    (fun i hi acc hacc => tileStep_sound hG hR hs0 hbt hat _ acc hacc hi) (st0, false) hs0

/-! ## Runs and leaves -/

/-- Up to `n` rounds from round number `t`, stopping early when a round changes nothing. -/
def runRounds (C : Ctx) (pre : Pre) : ℕ → ℕ → State → Option State
  | 0, _, st => some st
  | n + 1, t, st =>
    match round C pre t st with
    | none => none
    | some (st', ch) => if ch then runRounds C pre n (t + 1) st' else some st'

theorem runRounds_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK)
    (hL : LamValid C.D C.N (lamArc C.D C.N)) :
    ∀ (n t : ℕ) (st : State), st.Sound C P bin → ∃ st', runRounds C (Pre.of C) n t st = some st' ∧ st'.Sound C P bin
  | 0, _, st, hs => ⟨st, rfl, hs⟩
  | n + 1, t, st, hs => by
    obtain ⟨⟨st', ch⟩, hr, hs'⟩ := round_sound hG hR hL t hs
    simp only [runRounds, hr]
    split_ifs
    · exact runRounds_sound hG hR hL n (t + 1) st' hs'
    · exact ⟨st', rfl, hs'⟩

/-- The incremental schedule (§6): `nr` rounds at the root, then each cut followed by `R` rounds. -/
def leafRun (C : Ctx) (pre : Pre) (nr R : ℕ) (path : List Cut) (st : State) : Option State := do
  let st ← runRounds C pre nr 0 st
  path.foldlM (fun st c => runRounds C pre R 0 (Move.apply C (.cut c) st)) st

/-- The from-scratch schedule (§5.5): the cuts, then `nr` rounds. -/
def plainRun (C : Ctx) (pre : Pre) (nr : ℕ) (path : List Cut) (st : State) : Option State :=
  runRounds C pre nr 0 (path.foldl (fun st c => Move.apply C (.cut c) st) st)

theorem leafRun_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK)
    (hL : LamValid C.D C.N (lamArc C.D C.N)) (nr R : ℕ) (path : List Cut) {st : State} (hs : st.Sound C P bin) :
    ∃ st', leafRun C (Pre.of C) nr R path st = some st' := by
  obtain ⟨st1, h1, hs1⟩ := runRounds_sound hG hR hL nr 0 st hs
  obtain ⟨st2, h2, -⟩ := foldlM_inv (fun st c => runRounds C (Pre.of C) R 0 (Move.apply C (.cut c) st))
    (fun st => st.Sound C P bin) path
    (fun c _ st hst => runRounds_sound hG hR hL R 0 _ (Move.apply_sound hG hR hL hst (.cut c))) st1 hs1
  exact ⟨st2, by unfold leafRun; rw [h1]; exact h2⟩

theorem plainRun_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK)
    (hL : LamValid C.D C.N (lamArc C.D C.N)) (nr : ℕ) (path : List Cut) {st : State} (hs : st.Sound C P bin) :
    ∃ st', plainRun C (Pre.of C) nr path st = some st' := by
  have : (path.foldl (fun st c => Move.apply C (.cut c) st) st).Sound C P bin := by
    have := run_sound hG hR hL (path.map Move.cut) st hs
    simpa [run, List.foldl_map] using this
  obtain ⟨st', h, -⟩ := runRounds_sound hG hR hL nr 0 _ this
  exact ⟨st', h⟩

/-- **The leaf check.** `R = some r`: the incremental schedule with `r` rounds per cut; `none`: from scratch. The
first setting is `nr`. True when the run ends in a conflict. -/
def checkLeaf (T : Table) (q : Query) (R : Option ℕ) : Bool :=
  let C := Ctx.ofTable T q
  let nr := q.settings.headD 24
  let pre := Pre.of C
  match R with
  | some r => (leafRun C pre nr r q.path (State.init T)).isNone
  | none => (plainRun C pre nr q.path (State.init T)).isNone

/-- **engineClaim_of_check.** A leaf whose check succeeds has `EngineClaim`, given the check of `λ` for the table. -/
theorem engineClaim_of_check {T : Table} {q : Query} {R : Option ℕ}
    (hL : lamCheck T.D T.B (lamArc T.D T.B) = true) (h : checkLeaf T q R = true) : EngineClaim T q := by
  intro hR ⟨P, hP⟩
  have hG := Ctx.fits_ofTable hP
  have hR' := Ctx.rowsOK_ofTable (q := q) hR
  have hL' : LamValid (Ctx.ofTable T q).D (Ctx.ofTable T q).N (lamArc (Ctx.ofTable T q).D (Ctx.ofTable T q).N) :=
    lamValid_of_check hL
  unfold checkLeaf at h
  cases R with
  | some r =>
    obtain ⟨st', h'⟩ := leafRun_sound hG hR' hL' (q.settings.headD 24) r q.path (State.init_sound hP)
    simp only [h', Option.isNone_some, Bool.false_eq_true] at h
  | none =>
    obtain ⟨st', h'⟩ := plainRun_sound hG hR' hL' (q.settings.headD 24) q.path (State.init_sound hP)
    simp only [h', Option.isNone_some, Bool.false_eq_true] at h

end S31Engine
