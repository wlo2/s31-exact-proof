import S31Rules

/-!
# Part 8: the fine stage (rule R8), the verdicts, and the printed boxes (S31_ENGINE_SPEC.md §5.6–5.7, §6)

Written from the spec's mathematics, not from the engine's code.

**The fine stage.** With factor `φ`, the grid becomes `G = Bφ`. A frame in bin `l` of grid `B` lies in some fine bin
`lφ + γ` with `γ < φ` (`exists_sub_bin`). Fine bin `k` starts from the first-stage polygon of bin `k / φ`, cut by the
four walls `d ≤ x ≤ 6D − d`, `d ≤ y ≤ 6D − d`. A wall offset `d` is used only when it passes `fineWallOK`, the exact
check that `d ≤ (D/2)(cos θ + sin θ)` on the fine bin (G10, by a quadratic on the bin). The centre meets the walls
because its square lies in the arena (G9, `centre_walls`). So the fine start is sound (`fine_start`), with the fine
bins as the placement's bins. The fine rows are a parameter here: their validity (`RowsOK` on grid `G`) is Part 11's
obligation, and enters as a premise.

**The verdicts.**
* `closes_of_run` (in `S31Rules`): a first-stage run that ends in a conflict gives `EngineClaim` (verdict `C`).
* `closes_of_fine`: a fine run after a first-stage run that ends in a conflict gives `EngineClaim` (verdict `F`).
* `stateClaim_of_run`, `stateClaim_of_fine`: at an open end, any printed rows that cover the computed bounding boxes
  give `StateClaim` on the printed grid (`B`, or `G` after a fine stage).

**The incremental driver (§6).** A run is any list of moves, cuts included, and a cut move only acts when its cut is
on the query's path. So the driver's walk (the root's rounds, then each cut of the path followed by `R` rounds) is one
run for the leaf's query, and `closes_of_run` covers a conflict at any prefix. No separate theorem is needed.
-/

namespace S31Engine

open Set

/-! ## Fine bins -/

/-- **Sub-bins.** A frame in bin `l` of grid `B` lies in a fine bin `lφ + γ`, `γ < φ`, of grid `Bφ`. -/
theorem exists_sub_bin {B φ l : ℕ} (hφ : 0 < φ) (hB : 0 < B) {c s : ℝ} (h : InBin B l c s) :
    ∃ γ < φ, InBin (B * φ) (l * φ + γ) c s := by
  obtain ⟨t0, t1⟩ := h.t_bounds
  set t := s / (1 + c)
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hφ' : (0 : ℝ) < φ := by exact_mod_cast hφ
  have hBφ : (0 : ℝ) < ((B * φ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hB hφ
  rw [div_le_iff₀ hB'] at t0
  rw [le_div_iff₀ hB'] at t1
  set u := t * B * φ - l * φ with hu
  have u0 : 0 ≤ u := by nlinarith [mul_nonneg (sub_nonneg.mpr t0) hφ'.le]
  have u1 : u ≤ φ := by nlinarith [mul_le_mul_of_nonneg_right (by linarith : t * B - l ≤ 1) hφ'.le]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = min ⌊u⌋₊ (φ - 1) := ⟨_, rfl⟩
  have g0 : (γ : ℝ) ≤ u := by
    rw [hγ]; exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le u0)
  have g1 : u ≤ (γ : ℝ) + 1 := by
    rcases le_total ⌊u⌋₊ (φ - 1) with h' | h'
    · rw [hγ, min_eq_left h']; exact (Nat.lt_floor_add_one u).le
    · rw [hγ, min_eq_right h', Nat.cast_sub (by omega : 1 ≤ φ)]; push_cast; linarith
  refine ⟨γ, by omega, h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · rw [div_le_iff₀ hBφ]; push_cast; nlinarith
  · rw [le_div_iff₀ hBφ]; push_cast; nlinarith

/-! ## Walls (G9, G10) -/

/-- The check that `d ≤ (D/2)(c + s)` on fine bin `k` of grid `G`, as a quadratic in `t`. -/
def fineWallOK (D G k : ℕ) (d : ℤ) : Bool := binQuadOK G k (-(D : ℤ) - 2 * d) (2 * D) (D - 2 * d)

/-- **G10, checked.** -/
theorem wall_sound {D G k : ℕ} (hG : 0 < G) {d : ℤ} (h : fineWallOK D G k d = true) {c s : ℝ} (hb : InBin G k c s) :
    (d : ℝ) ≤ (D : ℝ) / 2 * (c + s) := by
  obtain ⟨t0, t1⟩ := hb.t_bounds
  obtain ⟨pc, ps⟩ := hb.param
  set t := s / (1 + c)
  have q := binQuadOK_sound hG h t0 t1
  push_cast at q
  have hpos : 0 < 2 * (1 + t ^ 2) := by positivity
  have key : 2 * (1 + t ^ 2) * ((D : ℝ) / 2 * (c + s) - d) =
      (-(D : ℝ) - 2 * d) * t ^ 2 + 2 * D * t + (D - 2 * d) := by
    linear_combination (D : ℝ) * pc + (D : ℝ) * ps
  by_contra hlt
  push Not at hlt
  nlinarith [mul_pos hpos (sub_pos.mpr hlt)]

/-- The four walls `d ≤ x`, `x ≤ 6D − d`, `d ≤ y`, `y ≤ 6D − d`. -/
def wallHPs (D : ℕ) (d : ℤ) : List HP :=
  [⟨-1, 0, -d⟩, ⟨1, 0, 6 * D - d⟩, ⟨0, -1, -d⟩, ⟨0, 1, 6 * D - d⟩]

/-- A polygon cut by the walls. -/
def wallCut (D : ℕ) (d : ℤ) (Pg : Poly) : Poly := (wallHPs D d).foldl cutPts Pg

theorem foldl_cut_sound {x : ℝ × ℝ} : ∀ {L : List HP} {Pg : Poly}, x ∈ Pg.region → (∀ h ∈ L, h.Holds x) →
    x ∈ (L.foldl cutPts Pg).region
  | [], _, hx, _ => hx
  | h :: L, _, hx, hh =>
    foldl_cut_sound (L := L) (cut_sound hx (hh h List.mem_cons_self)) fun h' hh' => hh h' (List.mem_cons_of_mem _ hh')

/-- **G9.** A centre whose square lies in the arena meets the walls, for an offset below `(D/2)(c + s)`. -/
theorem centre_walls {D : ℕ} {d : ℤ} {p : ℝ × ℝ} {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (hA : Sq D p c s ⊆ Arena D) (hd : (d : ℝ) ≤ (D : ℝ) / 2 * (c + s)) : ∀ h ∈ wallHPs D d, h.Holds p := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hv : ∀ σ, 0 ≤ (p + vtx D c s σ).1 ∧ (p + vtx D c s σ).1 ≤ 6 * (D : ℝ) ∧ 0 ≤ (p + vtx D c s σ).2 ∧
      (p + vtx D c s σ).2 ≤ 6 * (D : ℝ) := fun σ =>
    hA (by rw [mem_Sq_shift, add_sub_cancel_left]; exact vtx_mem hD hcs σ)
  have v1 := (hv (false, true)).1
  have v2 := (hv (true, false)).2.1
  have v3 := (hv (false, false)).2.2.1
  have v4 := (hv (true, true)).2.2.2
  simp only [vtx, sgn, Prod.fst_add, Prod.snd_add, Bool.false_eq_true, ite_true, ite_false] at v1 v2 v3 v4
  intro h hh
  simp only [wallHPs, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl <;> simp only [HP.Holds] <;> push_cast <;> nlinarith

/-! ## The fine stage -/

/-- The fine stage's context: grid `G`, the fine rows, and no cuts (they are already in the polygons). -/
def Ctx.fine (T : Table) (q : Query) (G : ℕ) (frow : ℕ → Row) : Ctx := ⟨T.D, G, frow, [], q.owners⟩

/-- Fine bin `k`'s start for tile `i`: bin `k / φ`'s polygon, cut by the walls of offset `d k` when that offset passes
its check. -/
def fineCell (D G φ : ℕ) (d : ℕ → ℤ) (st : State) (k i : ℕ) : Poly :=
  if fineWallOK D G k (d k) then wallCut D (d k) (st.poss (k / φ) i) else st.poss (k / φ) i

/-- The fine keys: every fine bin with every owned tile. -/
def fineKeys (G : ℕ) (owners : List ℕ) : List (ℕ × ℕ) := (List.range G).flatMap fun k => owners.map fun i => (k, i)

/-- The fine start: the sure regions carry over, and each fine bin of each owned tile gets its `fineCell`. -/
def State.fine (D G φ : ℕ) (owners : List ℕ) (d : ℕ → ℤ) (st : State) : State :=
  ⟨st.sureM, (fineKeys G owners).foldl (fun m p => m.insert p (fineCell D G φ d st p.1 p.2)) ∅⟩

theorem State.poss_fine {D G φ : ℕ} {owners : List ℕ} {d : ℕ → ℤ} {st : State} {k i : ℕ} (hk : k < G)
    (hi : i ∈ owners) : (st.fine D G φ owners d).poss k i = fineCell D G φ d st k i := by
  simp only [State.poss, State.fine]
  rw [getD_foldl_insert (fun p : ℕ × ℕ => fineCell D G φ d st p.1 p.2), if_pos]
  simp only [fineKeys, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨k, hk, i, hi, rfl, rfl⟩

/-- **R8, the fine start is sound.** For a placement that fits, and a sound first-stage state, the fine bins fit the
fine context and the fine start is sound for them. -/
theorem fine_start {T : Table} {q : Query} {P : Placement} (hP : P.Fits T q) {φ : ℕ} (hφ : 0 < φ) {st : State}
    (hs : st.Sound (Ctx.ofTable T q) P P.bin) (frow : ℕ → Row) (d : ℕ → ℤ) :
    ∃ bin' : ℕ → ℕ, (Ctx.fine T q (T.B * φ) frow).Fits P bin' ∧
      (st.fine T.D (T.B * φ) φ q.owners d).Sound (Ctx.fine T q (T.B * φ) frow) P bin' := by
  have hsub : ∀ i, i ∈ q.owners → ∃ γ, γ < φ ∧ InBin (T.B * φ) (P.bin i * φ + γ) (P.c i) (P.s i) := by
    intro i hi
    obtain ⟨γ, hγ, h⟩ := exists_sub_bin hφ (Nat.zero_lt_of_lt (hP.1 i hi).1) (hP.1 i hi).2.1
    exact ⟨γ, hγ, h⟩
  choose! γ hγ using hsub
  have hlt : ∀ i ∈ q.owners, P.bin i * φ + γ i < T.B * φ := fun i hi =>
    calc P.bin i * φ + γ i < P.bin i * φ + φ := by have := (hγ i hi).1; omega
      _ = (P.bin i + 1) * φ := by ring
      _ ≤ T.B * φ := Nat.mul_le_mul_right φ (hP.1 i hi).1
  refine ⟨fun i => P.bin i * φ + γ i, ⟨fun i hi => ⟨hlt i hi, (hγ i hi).2⟩, hP.2.1,
    fun c hc => by simp [Ctx.fine] at hc⟩, fun i hi => ⟨(hs i hi).1, ?_⟩⟩
  · have hdiv : (P.bin i * φ + γ i) / φ = P.bin i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hφ, Nat.div_eq_of_lt (hγ i hi).1, zero_add]
    have hi' : i ∈ q.owners := hi
    show P.centre i ∈ ((st.fine T.D (T.B * φ) φ q.owners d).poss (P.bin i * φ + γ i) i).region
    rw [State.poss_fine (hlt i hi') hi']
    simp only [fineCell, hdiv]
    split_ifs with hw
    · exact wallCut_sound' (hs i hi).2 (centre_walls (hγ i hi).2.1 (hP.2.2.2 i hi)
        (wall_sound (Nat.mul_pos (Nat.zero_lt_of_lt (hP.1 i hi).1) hφ) hw (hγ i hi).2))
    · exact (hs i hi).2
where
  wallCut_sound' {D : ℕ} {d : ℤ} {Pg : Poly} {x : ℝ × ℝ} (hx : x ∈ Pg.region) (hh : ∀ h ∈ wallHPs D d, h.Holds x) :
      x ∈ (wallCut D d Pg).region := foldl_cut_sound hx hh

/-- **A fine run that ends in a conflict closes the leaf** (`EngineClaim`, verdict `F`), given the checks of `λ` on
both grids and the validity of the fine rows (Part 11). -/
theorem closes_of_fine {T : Table} {q : Query} {φ : ℕ} (hφ : 0 < φ) {frow : ℕ → Row} {d : ℕ → ℤ}
    {moves fineMoves : List Move} (hL : lamCheck T.D T.B (lamArc T.D T.B) = true)
    (hL' : lamCheck T.D (T.B * φ) (lamArc T.D (T.B * φ)) = true) (hF : (Ctx.fine T q (T.B * φ) frow).RowsOK)
    (h : conflict (Ctx.fine T q (T.B * φ) frow) (run (Ctx.fine T q (T.B * φ) frow) fineMoves
      ((run (Ctx.ofTable T q) moves (State.init T)).fine T.D (T.B * φ) φ q.owners d)) = true) : EngineClaim T q := by
  intro hR ⟨P, hP⟩
  obtain ⟨bin', hG, hs⟩ := fine_start hP hφ (first_sound hP hR hL moves) frow d
  have := conflict_sound hG (run_sound hG hF (lamValid_of_check hL') fineMoves _ hs)
  rw [h] at this; exact Bool.noConfusion this

/-! ## The printed boxes -/

/-- The bounding box of a polygon, as the printed row of bin `k`; none for the empty polygon. -/
def bbox (k : ℕ) (Pg : Poly) : Option BoxRow :=
  match minDot Pg (1, 0), maxDot Pg (1, 0), minDot Pg (0, 1), maxDot Pg (0, 1) with
  | some l, some r, some b, some t => some ⟨k, l, r, b, t⟩
  | _, _, _, _ => none

/-- The rows a state gives for tile `i`: every live bin with its box. -/
def boxesOf (N : ℕ) (st : State) (i : ℕ) : List BoxRow :=
  (List.range N).filterMap fun k => bbox k (st.poss k i)

theorem minDot_some {P : Poly} (hP : P ≠ []) (n : ℤ × ℤ) : ∃ m, minDot P n = some m := by
  match P, hP with
  | v :: rest, _ => exact ⟨_, rfl⟩

theorem mem_bbox {k : ℕ} {Pg : Poly} {x : ℝ × ℝ} (hx : x ∈ Pg.region) :
    ∃ r, bbox k Pg = some r ∧ r.bin = k ∧ (r.l : ℝ) ≤ x.1 ∧ x.1 ≤ r.r ∧ (r.b : ℝ) ≤ x.2 ∧ x.2 ≤ r.t := by
  have hne := Poly.ne_nil_of_mem hx
  obtain ⟨l, hl⟩ := minDot_some hne (1, 0)
  obtain ⟨r, hr⟩ := maxDot_some hne (1, 0)
  obtain ⟨b, hb⟩ := minDot_some hne (0, 1)
  obtain ⟨t, ht⟩ := maxDot_some hne (0, 1)
  refine ⟨⟨k, l, r, b, t⟩, by simp only [bbox, hl, hr, hb, ht], rfl, ?_, ?_, ?_, ?_⟩
  · simpa [dotIR] using minDot_le hl hx
  · simpa [dotIR] using le_maxDot hr hx
  · simpa [dotIR] using minDot_le hb hx
  · simpa [dotIR] using le_maxDot ht hx

/-- A sound state's rows hold each owned tile: a row of its bin whose box holds its centre. -/
theorem boxes_of_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) {st : State}
    (hs : st.Sound C P bin) {i : ℕ} (hi : i ∈ C.owners) :
    ∃ r ∈ boxesOf C.N st i, InBin C.N r.bin (P.c i) (P.s i) ∧ (r.l : ℝ) ≤ (P.centre i).1 ∧
      (P.centre i).1 ≤ r.r ∧ (r.b : ℝ) ≤ (P.centre i).2 ∧ (P.centre i).2 ≤ r.t := by
  obtain ⟨r, hr, hk, h1, h2, h3, h4⟩ := mem_bbox (k := bin i) (hs i hi).2
  refine ⟨r, List.mem_filterMap.mpr ⟨bin i, List.mem_range.mpr (hG.1 i hi).1, hr⟩, ?_, h1, h2, h3, h4⟩
  rw [hk]; exact (hG.1 i hi).2

/-- The printed rows cover the computed ones: each computed row has a printed row of the same bin whose box contains
its box. -/
def BoxesCover (printed computed : ℕ → List BoxRow) (owners : List ℕ) : Prop :=
  ∀ i ∈ owners, ∀ r ∈ computed i, ∃ r' ∈ printed i,
    r'.bin = r.bin ∧ r'.l ≤ r.l ∧ r.r ≤ r'.r ∧ r'.b ≤ r.b ∧ r.t ≤ r'.t

theorem claim_of_cover {G : ℕ} {owners : List ℕ} {printed computed : ℕ → List BoxRow}
    (hcov : BoxesCover printed computed owners) {P : Placement} {i : ℕ} (hi : i ∈ owners)
    (h : ∃ r ∈ computed i, InBin G r.bin (P.c i) (P.s i) ∧ (r.l : ℝ) ≤ (P.centre i).1 ∧
      (P.centre i).1 ≤ r.r ∧ (r.b : ℝ) ≤ (P.centre i).2 ∧ (P.centre i).2 ≤ r.t) :
    ∃ r ∈ printed i, InBin G r.bin (P.c i) (P.s i) ∧ (r.l : ℝ) ≤ (P.centre i).1 ∧
      (P.centre i).1 ≤ r.r ∧ (r.b : ℝ) ≤ (P.centre i).2 ∧ (P.centre i).2 ≤ r.t := by
  obtain ⟨r, hr, hb, h1, h2, h3, h4⟩ := h
  obtain ⟨r', hr', e, l1, l2, l3, l4⟩ := hcov i hi r hr
  refine ⟨r', hr', by rw [e]; exact hb, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast l1) h1
  · exact le_trans h2 (by exact_mod_cast l2)
  · exact le_trans (by exact_mod_cast l3) h3
  · exact le_trans h4 (by exact_mod_cast l4)

/-- **StateClaim, first stage.** Printed rows on grid `B` that cover the first-stage state's boxes. -/
theorem stateClaim_of_run {T : Table} {q : Query} {moves : List Move}
    (hL : lamCheck T.D T.B (lamArc T.D T.B) = true) {boxes : ℕ → List BoxRow}
    (hcov : BoxesCover boxes (boxesOf T.B (run (Ctx.ofTable T q) moves (State.init T))) q.owners) :
    StateClaim T q T.B boxes := by
  intro hR P hP i hi
  exact claim_of_cover hcov hi (boxes_of_sound (Ctx.fits_ofTable hP) (first_sound hP hR hL moves) hi)

/-- **StateClaim, fine stage.** Printed rows on grid `G = Bφ` that cover the fine state's boxes. -/
theorem stateClaim_of_fine {T : Table} {q : Query} {φ : ℕ} (hφ : 0 < φ) {frow : ℕ → Row} {d : ℕ → ℤ}
    {moves fineMoves : List Move} (hL : lamCheck T.D T.B (lamArc T.D T.B) = true)
    (hL' : lamCheck T.D (T.B * φ) (lamArc T.D (T.B * φ)) = true) (hF : (Ctx.fine T q (T.B * φ) frow).RowsOK)
    {boxes : ℕ → List BoxRow}
    (hcov : BoxesCover boxes (boxesOf (T.B * φ) (run (Ctx.fine T q (T.B * φ) frow) fineMoves
      ((run (Ctx.ofTable T q) moves (State.init T)).fine T.D (T.B * φ) φ q.owners d))) q.owners) :
    StateClaim T q (T.B * φ) boxes := by
  intro hR P hP i hi
  obtain ⟨bin', hG, hs⟩ := fine_start hP hφ (first_sound hP hR hL moves) frow d
  exact claim_of_cover hcov hi (boxes_of_sound hG (run_sound hG hF (lamValid_of_check hL') fineMoves _ hs) hi)

end S31Engine
