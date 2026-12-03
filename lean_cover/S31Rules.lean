import S31Arc

/-!
# Part 8: the first stage's rules as sound moves (S31_ENGINE_SPEC.md §4, §5.2–5.4)

Written from the spec's mathematics, not from the engine's code. Fix a table `T`, a query `q`, and a placement `P`
that fits them, for a table whose rows are valid. Write `Q_i` for tile `i`'s closed square.

A **state** gives, for each tile, a sure region `sure i`, and for each bin `k` and tile `i` a possible-centre polygon
`poss k i`. It is **sound** for `P` (§4) when every owned tile `i` has
* (S1) `|sure i| ⊆ Q_i`, and
* (S2) `p_i ∈ |poss (bin i) i|`, for its base bin.

Since (S2) only reads the base bin, a change to `poss k i` needs a proof only for `k = bin i`.

Each rule is first a lemma about polygons, then a `Move` on states:
* R1 `cutPoly_sound`: a path cut keeps the centre (G2, or the bin test);
* R2 `axisCuts_sound`: the axis cuts, shifted by the sure region's least value, keep the centre;
* R3 `banPoly_sound`: removing the open Minkowski ban of another tile's sure region and the core keeps the centre;
* R5 `surePt_sound`: a point that passes the check lies in the square;
* R6 `conflict_sound`: a sound state shows no conflict (no live bin, or two sure regions that meet).

* R4 `arcBan_sound` (in `S31Arc`): removing the arc-pair ban of another tile keeps the centre, given `LamValid`.

`Move.apply_sound` maps a sound state to a sound one, `run_sound` does so for a list of moves, and `closes_of_run`
turns a run that ends in a conflict into the engine's claim for the leaf. `λ` is checked once per grid and bin count
(`lamCheck`). The fine stage (R8) comes later.
-/

namespace S31Engine

open Set

/-- A polygon whose vertices lie in a convex set has its region there. -/
theorem Poly.region_sub_of {L : Poly} {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) (h : ∀ v ∈ L, iR v ∈ S) :
    L.region ⊆ S :=
  convexHull_min (fun _ ⟨v, hv, hx⟩ => hx ▸ h v hv) hS

/-! ## R1: the path's cuts -/

/-- The half-plane of a centre cut (codes 0–3). -/
def cutHP (cut : Cut) : HP :=
  match cut.code with
  | 0 => ⟨1, 0, cut.v⟩
  | 1 => ⟨-1, 0, -cut.v⟩
  | 2 => ⟨0, 1, cut.v⟩
  | 3 => ⟨0, -1, -cut.v⟩
  | _ => ⟨0, 0, 0⟩

/-- A path cut applied to the possible centres of the cut tile in bin `k`. -/
def cutPoly (cut : Cut) (k : ℕ) (Pg : Poly) : Poly :=
  match cut.code with
  | 0 | 1 | 2 | 3 => cutPts Pg (cutHP cut)
  | 4 => if (k : ℤ) < cut.v then Pg else []
  | 5 => if cut.v ≤ (k : ℤ) then Pg else []
  | _ => Pg

/-- **R1, sound.** A cut that holds for the tile's base bin `k` and centre `p` keeps `p` in bin `k`'s polygon. -/
theorem cutPoly_sound {cut : Cut} {k : ℕ} {Pg : Poly} {p : ℝ × ℝ} (hc : cut.Holds k p) (hp : p ∈ Pg.region) :
    p ∈ (cutPoly cut k Pg).region := by
  obtain ⟨t, code, v⟩ := cut
  match code, hc with
  | 0, hc =>
    simp only [cutPoly]; refine cut_sound hp ?_
    simp only [Cut.Holds] at hc; simp only [cutHP, HP.Holds]; push_cast; linarith
  | 1, hc =>
    simp only [cutPoly]; refine cut_sound hp ?_
    simp only [Cut.Holds] at hc; simp only [cutHP, HP.Holds]; push_cast; linarith
  | 2, hc =>
    simp only [cutPoly]; refine cut_sound hp ?_
    simp only [Cut.Holds] at hc; simp only [cutHP, HP.Holds]; push_cast; linarith
  | 3, hc =>
    simp only [cutPoly]; refine cut_sound hp ?_
    simp only [Cut.Holds] at hc; simp only [cutHP, HP.Holds]; push_cast; linarith
  | 4, hc =>
    simp only [Cut.Holds] at hc; simp only [cutPoly, hc, ite_true]; exact hp
  | 5, hc =>
    simp only [Cut.Holds] at hc; simp only [cutPoly, hc, ite_true]; exact hp
  | n + 6, hc => simp only [Cut.Holds] at hc

/-! ## R2: the axis cuts -/

/-- One axis half-plane `n` of the bin's row, shifted by the sure region's least value `m` along its normal. -/
def axisCut (H : Poly) (n : HP) (Pg : Poly) : Poly :=
  match minDot H (n.a, n.b) with
  | some m => cutPts Pg ⟨n.a, n.b, n.k + m⟩
  | none => Pg

/-- All the axis cuts of a row. -/
def axisCuts (H : Poly) (axes : List HP) (Pg : Poly) : Poly := axes.foldl (fun Q n => axisCut H n Q) Pg

/-- **R2, one axis.** If the sure region lies in the tile's square and the axis holds on the square at the origin,
the shifted cut keeps the centre: for the vertex `v` of least `n·v`, `p − v` lies in the square at the origin. -/
theorem axisCut_sound {D : ℝ} {H : Poly} {n : HP} {Pg : Poly} {p : ℝ × ℝ} {c s : ℝ}
    (hH : H.region ⊆ Sq D p c s) (hn : ∀ h ∈ Sq D 0 c s, n.Holds h) (hp : p ∈ Pg.region) :
    p ∈ (axisCut H n Pg).region := by
  unfold axisCut
  split
  · rename_i m hm
    obtain ⟨v, hv, hvm⟩ := (minDot_spec hm).2
    have h1 : iR v - p ∈ Sq D 0 c s := mem_Sq_shift.mp (hH (Poly.iR_mem_region hv))
    have h2 := hn _ (Sq_neg h1)
    refine cut_sound hp ?_
    have e : ((dotI (n.a, n.b) v : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hvm
    simp only [dotI] at e
    simp only [HP.Holds, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, iR] at h2 ⊢
    push_cast at e ⊢
    linarith
  · exact hp

theorem axisCuts_sound {D : ℝ} {H : Poly} {p : ℝ × ℝ} {c s : ℝ} (hH : H.region ⊆ Sq D p c s) :
    ∀ (axes : List HP) (Pg : Poly), (∀ n ∈ axes, ∀ h ∈ Sq D 0 c s, n.Holds h) → p ∈ Pg.region →
      p ∈ (axisCuts H axes Pg).region
  | [], _, _, hp => hp
  | n :: rest, Pg, hn, hp => by
    simp only [axisCuts, List.foldl_cons]
    exact axisCuts_sound hH rest _ (fun n' hn' => hn n' (List.mem_cons_of_mem _ hn'))
      (axisCut_sound hH (hn n (List.mem_cons_self ..)) hp)

/-! ## R3: the bans -/

/-- The ban of another tile's sure region `Hj` and the bin's core, removed from the possible centres. Both
polygons must be in convex position; otherwise nothing is removed. -/
def banPoly (Hj core : Poly) (Pg : Poly) : Poly :=
  if convexQ Hj && convexQ core then removeOpen Pg (sumBan Hj core) else Pg

/-- **R3, sound.** If the centre were in the ban, it would be `h + c` with `h` in the other tile's sure region and
`c` in the core. Then `h` lies in both squares, which are disjoint. -/
theorem banPoly_sound {D : ℝ} {Hj core Pg : Poly} {p pj : ℝ × ℝ} {c s cj sj : ℝ}
    (hHj : Hj.region ⊆ Sq D pj cj sj) (hcore : core.region ⊆ Sq D 0 c s)
    (hdisj : Disjoint (Sq D p c s) (Sq D pj cj sj)) (hp : p ∈ Pg.region) : p ∈ (banPoly Hj core Pg).region := by
  unfold banPoly
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    refine removeOpen_sound hp fun hopen => ?_
    have hall : ∀ η ∈ sumBan Hj core, η.Holds p := fun η hη => (hopen η hη).le
    obtain ⟨y, hy, hpy⟩ := sumBan_sound h.1 h.2 hall
    have h1 : y ∈ Sq D pj cj sj := hHj hy
    have h2 : y ∈ Sq D p c s := by
      rw [mem_Sq_shift]
      have := Sq_neg (hcore hpy)
      rwa [neg_sub] at this
    exact Set.disjoint_left.mp hdisj h2 h1
  · exact hp

/-! ## R5: new sure points -/

/-- The check of a new sure point `z` for one bin: the core is fan-ordered, and for every edge `e` of the core,
`ν·z ≤ κ_e + m`, where `m` is the least `ν·v` over the bin's possible centres. -/
def surePtBin (core Pg : Poly) (z : ℤ × ℤ) : Bool :=
  fanQ core.toQ && (closedPairs core).all fun e =>
    match minDot Pg ((edgeHP e).a, (edgeHP e).b) with
    | some m => decide (dotI ((edgeHP e).a, (edgeHP e).b) z ≤ (edgeHP e).k + m)
    | none => true

/-- **R5, one bin.** If the centre lies in the bin's possible centres and the core lies in the square at the origin,
a point that passes the bin's check lies in the tile's square: `z − p` is on the inner side of every core edge. -/
theorem surePt_sound {D : ℝ} {core Pg : Poly} {p : ℝ × ℝ} {c s : ℝ} {z : ℤ × ℤ}
    (hcore : core.region ⊆ Sq D 0 c s) (hp : p ∈ Pg.region) (hz : surePtBin core Pg z = true) :
    iR z ∈ Sq D p c s := by
  simp only [surePtBin, Bool.and_eq_true, List.all_eq_true] at hz
  obtain ⟨hf, he⟩ := hz
  rw [mem_Sq_shift]
  apply hcore
  refine regionOfEdges hf fun ab hab => ?_
  rw [Poly.toQ, closedPairs_map, List.mem_map] at hab
  obtain ⟨e, heP, rfl⟩ := hab
  rw [toR_intQ, toR_intQ, ← edgeHP_holds]
  have hez := he e heP
  obtain ⟨m, hm⟩ : ∃ m, minDot Pg ((edgeHP e).a, (edgeHP e).b) = some m := by
    match h : minDot Pg ((edgeHP e).a, (edgeHP e).b) with
    | some m => exact ⟨m, rfl⟩
    | none =>
      exfalso
      obtain _ | ⟨v, rest⟩ := Pg
      · exact Poly.ne_nil_of_mem hp rfl
      · simp [minDot] at h
  rw [hm] at hez
  have hle : dotI ((edgeHP e).a, (edgeHP e).b) z ≤ (edgeHP e).k + m := by simpa using hez
  have hmin := minDot_le hm hp
  have hle' : ((dotI ((edgeHP e).a, (edgeHP e).b) z : ℤ) : ℝ) ≤ ((edgeHP e).k : ℝ) + m := by exact_mod_cast hle
  simp only [dotI, dotIR] at hle' hmin
  simp only [HP.Holds, Prod.fst_sub, Prod.snd_sub, iR]
  push_cast at hle' hmin
  linarith

/-! ## Contexts: what a stage reads -/

/-- What a stage of the engine reads: the grid `D`, the bin count `N`, the rows, the path's cuts and the owned tiles.
The first stage reads the table's (`Ctx.ofTable`); the fine stage reads grid `G`, its fine rows, and no cuts. -/
structure Ctx where
  D : ℕ
  N : ℕ
  row : ℕ → Row
  path : List Cut
  owners : List ℕ

/-- The first stage's context. -/
def Ctx.ofTable (T : Table) (q : Query) : Ctx := ⟨T.D, T.B, T.row, q.path, q.owners⟩

/-- The rows are valid on the context's grid (V1, V2): `RowsValid` for any grid. -/
def Ctx.RowsOK (C : Ctx) : Prop :=
  ∀ k < C.N, ∀ c s : ℝ, InBin C.N k c s →
    (C.row k).core.region ⊆ Sq C.D 0 c s ∧ ∀ n ∈ (C.row k).axes, ∀ h ∈ Sq C.D 0 c s, n.Holds h

/-- A placement, with the bins `bin` on the context's grid, fits the context: the frames are in their bins, the closed
squares are disjoint, and the cuts hold. -/
def Ctx.Fits (C : Ctx) (P : Placement) (bin : ℕ → ℕ) : Prop :=
  (∀ i ∈ C.owners, bin i < C.N ∧ InBin C.N (bin i) (P.c i) (P.s i)) ∧
  (∀ i ∈ C.owners, ∀ j ∈ C.owners, i ≠ j →
    Disjoint (Sq C.D (P.centre i) (P.c i) (P.s i)) (Sq C.D (P.centre j) (P.c j) (P.s j))) ∧
  (∀ cut ∈ C.path, cut.Holds (bin cut.tile) (P.centre cut.tile))

theorem Ctx.rowsOK_ofTable {T : Table} {q : Query} (hR : RowsValid T) : (Ctx.ofTable T q).RowsOK := hR

theorem Ctx.fits_ofTable {T : Table} {q : Query} {P : Placement} (hP : P.Fits T q) :
    (Ctx.ofTable T q).Fits P P.bin :=
  ⟨fun i hi => ⟨(hP.1 i hi).1, (hP.1 i hi).2.1⟩, hP.2.1, hP.2.2.1⟩

/-! ## The state, and soundness -/

/-- A state of a stage: the sure regions by tile and the possible-centre polygons by bin and tile, kept in hash maps.
An absent entry is the empty polygon. -/
structure State where
  sureM : Std.HashMap ℕ Poly
  possM : Std.HashMap (ℕ × ℕ) Poly

/-- Tile `i`'s sure region. -/
def State.sure (st : State) (i : ℕ) : Poly := st.sureM.getD i []

/-- The possible centres of tile `i` in bin `k`. -/
def State.poss (st : State) (k i : ℕ) : Poly := st.possM.getD (k, i) []

/-- Inserting the values of `f` on a list of keys. -/
theorem getD_foldl_insert {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] (f : α → β) (fb : β) :
    ∀ (L : List α) (m : Std.HashMap α β) (a : α),
      (L.foldl (fun m x => m.insert x (f x)) m).getD a fb = if a ∈ L then f a else m.getD a fb
  | [], m, a => by simp
  | x :: L, m, a => by
    rw [List.foldl_cons, getD_foldl_insert f fb L, Std.HashMap.getD_insert]
    by_cases ha : a ∈ L
    · simp [ha]
    · by_cases hx : x = a
      · subst hx; simp [ha]
      · have : (x == a) = false := by simpa using hx
        simp [ha, hx, Ne.symm hx, this]

/-- **Soundness (§4).** Every owned tile's sure region lies in its square (S1), and its centre lies in its bin's
possible centres (S2). -/
def State.Sound (C : Ctx) (P : Placement) (bin : ℕ → ℕ) (st : State) : Prop :=
  ∀ i ∈ C.owners, (st.sure i).region ⊆ Sq C.D (P.centre i) (P.c i) (P.s i) ∧
    P.centre i ∈ (st.poss (bin i) i).region

/-- The keys of the table's initial polygons. -/
def initKeys (T : Table) : List (ℕ × ℕ) :=
  (List.range T.init.length).flatMap fun k => (List.range (T.init.getD k []).length).map (k, ·)

/-- The start (§5.2): the seeds and the table's initial polygons. -/
def State.init (T : Table) : State :=
  ⟨(List.range T.seed.length).foldl (fun m i => m.insert i (T.seedOf i)) ∅,
    (initKeys T).foldl (fun m p => m.insert p (T.initOf p.1 p.2)) ∅⟩

theorem State.init_sure (T : Table) (i : ℕ) : (State.init T).sure i = T.seedOf i := by
  simp only [State.sure, State.init]
  rw [getD_foldl_insert (fun i => T.seedOf i)]
  split_ifs with h
  · rfl
  · rw [List.mem_range, not_lt] at h
    simp [Table.seedOf, List.getElem?_eq_none h]

theorem State.init_poss (T : Table) (k i : ℕ) : (State.init T).poss k i = T.initOf k i := by
  simp only [State.poss, State.init]
  rw [getD_foldl_insert (fun p : ℕ × ℕ => T.initOf p.1 p.2)]
  split_ifs with h
  · rfl
  · simp only [initKeys, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h
    simp only [Std.HashMap.getD_empty, Table.initOf]
    by_cases hk : k < T.init.length
    · have hi : (T.init.getD k []).length ≤ i := by
        by_contra hi; exact h ⟨k, hk, i, by omega, rfl, rfl⟩
      rw [List.getD_eq_getElem?_getD (l := T.init.getD k []), List.getElem?_eq_none hi]; rfl
    · simp [List.getElem?_eq_none (by omega : T.init.length ≤ k)]

theorem State.init_sound {T : Table} {q : Query} {P : Placement} (hP : P.Fits T q) :
    (State.init T).Sound (Ctx.ofTable T q) P P.bin := fun i hi =>
  ⟨by rw [State.init_sure]; exact (hP.1 i hi).2.2.2, by rw [State.init_poss]; exact (hP.1 i hi).2.2.1⟩

theorem core_sub {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK) {i : ℕ}
    (hi : i ∈ C.owners) : (C.row (bin i)).core.region ⊆ Sq C.D 0 (P.c i) (P.s i) :=
  (hR _ (hG.1 i hi).1 _ _ (hG.1 i hi).2).1

theorem axes_hold {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK) {i : ℕ}
    (hi : i ∈ C.owners) : ∀ n ∈ (C.row (bin i)).axes, ∀ h ∈ Sq C.D 0 (P.c i) (P.s i), n.Holds h :=
  (hR _ (hG.1 i hi).1 _ _ (hG.1 i hi).2).2

/-- The checks of a new sure point for tile `i` in every live bin. -/
def surePtOK (C : Ctx) (st : State) (i : ℕ) (z : ℤ × ℤ) : Bool :=
  (List.range C.N).all fun k => (st.poss k i).isEmpty || surePtBin (C.row k).core (st.poss k i) z

/-! ## Moves -/

/-- The moves of a stage. `setPoss` and `setSure` replace a polygon by a checked one (a hull, say): a cover of the
possible centres, or a sub-list of the sure region. -/
inductive Move
  | cut (c : Cut)
  | axis (i k : ℕ)
  | ban (i k j : ℕ)
  | arc (i k j : ℕ)
  | sure (i : ℕ) (z : ℤ × ℤ)
  | setPoss (k i : ℕ) (Q : Poly)
  | setSure (i : ℕ) (H : Poly)

/-- Change one possible-centre polygon. -/
def State.setPoss (st : State) (k i : ℕ) (Q : Poly) : State := { st with possM := st.possM.insert (k, i) Q }

/-- Change one sure region. -/
def State.setSure (st : State) (i : ℕ) (H : Poly) : State := { st with sureM := st.sureM.insert i H }

theorem State.poss_setPoss (st : State) (k i : ℕ) (Q : Poly) (k' i' : ℕ) :
    (st.setPoss k i Q).poss k' i' = if k' = k ∧ i' = i then Q else st.poss k' i' := by
  simp only [State.poss, State.setPoss, Std.HashMap.getD_insert]
  by_cases h : k' = k ∧ i' = i
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h, if_neg]; simp only [beq_iff_eq, Prod.mk.injEq]; tauto

theorem State.sure_setPoss (st : State) (k i : ℕ) (Q : Poly) : (st.setPoss k i Q).sure = st.sure := rfl

theorem State.sure_setSure (st : State) (i : ℕ) (H : Poly) (i' : ℕ) :
    (st.setSure i H).sure i' = if i' = i then H else st.sure i' := by
  simp only [State.sure, State.setSure, Std.HashMap.getD_insert]
  by_cases h : i' = i
  · subst h; simp
  · rw [if_neg h, if_neg]; simpa [beq_iff_eq] using Ne.symm h

theorem State.poss_setSure (st : State) (i : ℕ) (H : Poly) : (st.setSure i H).poss = st.poss := rfl

/-- The keys of tile `c.tile` in the bins below `N`. -/
def cutKeys (N : ℕ) (c : Cut) : List (ℕ × ℕ) := (List.range N).map fun k => (k, c.tile)

/-- The path cut on tile `c.tile`, in every bin below `N`. -/
def State.cutAll (st : State) (N : ℕ) (c : Cut) : State :=
  ⟨st.sureM, (cutKeys N c).foldl (fun m p => m.insert p (cutPoly c p.1 (st.poss p.1 p.2))) st.possM⟩

theorem State.poss_cutAll (st : State) (N : ℕ) (c : Cut) (k i : ℕ) :
    (st.cutAll N c).poss k i = if k < N ∧ i = c.tile then cutPoly c k (st.poss k i) else st.poss k i := by
  simp only [State.poss, State.cutAll]
  rw [getD_foldl_insert (fun p : ℕ × ℕ => cutPoly c p.1 (st.possM.getD (p.1, p.2) []))]
  simp only [cutKeys, List.mem_map, List.mem_range, Prod.mk.injEq]
  by_cases h : k < N ∧ i = c.tile
  · rw [if_pos ⟨k, h.1, rfl, h.2.symm⟩, if_pos h]
  · rw [if_neg, if_neg h]; rintro ⟨k', hk', rfl, rfl⟩; exact h ⟨hk', rfl⟩

/-- One move. A move whose check fails leaves the state as it is. -/
def Move.apply (C : Ctx) : Move → State → State
  | .cut c, st => if c ∈ C.path then st.cutAll C.N c else st
  | .axis i k, st => st.setPoss k i (axisCuts (st.sure i) (C.row k).axes (st.poss k i))
  | .ban i k j, st =>
    if i ≠ j ∧ j ∈ C.owners then st.setPoss k i (banPoly (st.sure j) (C.row k).core (st.poss k i)) else st
  | .arc i k j, st =>
    if i ≠ j ∧ j ∈ C.owners then
      st.setPoss k i (removeOpen (st.poss k i) (arcBan C.D C.N (lamArc C.D C.N) (fun l => st.poss l j) k))
    else st
  | .sure i z, st => if surePtOK C st i z then st.setSure i (st.sure i ++ [z]) else st
  | .setPoss k i Q, st => if (st.poss k i).all (fun v => memPoly Q ((v.1 : ℚ), (v.2 : ℚ))) then st.setPoss k i Q
    else st
  | .setSure i H, st => if H.all (· ∈ st.sure i) then st.setSure i H else st

/-- A change to `poss k i` is sound when it keeps the centre for `k = bin i`. -/
theorem sound_setPoss {C : Ctx} {P : Placement} {bin : ℕ → ℕ} {st : State} (hs : st.Sound C P bin) {k i : ℕ}
    {Q : Poly} (hQ : i ∈ C.owners → bin i = k → P.centre i ∈ Q.region) : (st.setPoss k i Q).Sound C P bin := by
  intro i' hi'
  refine ⟨(hs i' hi').1, ?_⟩
  rw [State.poss_setPoss]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact hQ hi' rfl
  · exact (hs i' hi').2

/-- A change to `sure i` is sound when the new region lies in the square. -/
theorem sound_setSure {C : Ctx} {P : Placement} {bin : ℕ → ℕ} {st : State} (hs : st.Sound C P bin) {i : ℕ}
    {H : Poly} (hH : i ∈ C.owners → H.region ⊆ Sq C.D (P.centre i) (P.c i) (P.s i)) :
    (st.setSure i H).Sound C P bin := by
  intro i' hi'
  refine ⟨?_, (hs i' hi').2⟩
  rw [State.sure_setSure]
  split_ifs with h
  · subst h; exact hH hi'
  · exact (hs i' hi').1

/-- **step_sound.** Every move maps a sound state to a sound one, for a placement that fits the context, valid rows,
and a valid `λ` on the context's grid. -/
theorem Move.apply_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK)
    (hL : LamValid C.D C.N (lamArc C.D C.N)) {st : State} (hs : st.Sound C P bin) :
    ∀ m : Move, (m.apply C st).Sound C P bin
  | .cut c => by
    simp only [Move.apply]
    split_ifs with hc
    · intro i hi
      refine ⟨(hs i hi).1, ?_⟩
      rw [State.poss_cutAll]
      split_ifs with hti
      · obtain ⟨-, rfl⟩ := hti; exact cutPoly_sound (hG.2.2 c hc) (hs c.tile hi).2
      · exact (hs i hi).2
    · exact hs
  | .axis i k => by
    refine sound_setPoss hs fun hi hk => ?_
    subst hk
    exact axisCuts_sound (hs i hi).1 _ _ (axes_hold hG hR hi) (hs i hi).2
  | .ban i k j => by
    simp only [Move.apply]
    split_ifs with hij
    · refine sound_setPoss hs fun hi hk => ?_
      subst hk
      exact banPoly_sound (hs j hij.2).1 (core_sub hG hR hi) (hG.2.1 i hi j hij.2 hij.1) (hs i hi).2
    · exact hs
  | .arc i k j => by
    simp only [Move.apply]
    split_ifs with hij
    · refine sound_setPoss hs fun hi hk => ?_
      subst hk
      have hi' := hG.1 i hi
      have hj' := hG.1 j hij.2
      exact removeOpen_sound (hs i hi).2
        (arcBan_sound (Nat.zero_lt_of_lt hi'.1) hL hi'.1 hj'.1 hi'.2 hj'.2 (hs j hij.2).2
          (hG.2.1 i hi j hij.2 hij.1))
    · exact hs
  | .sure i z => by
    simp only [Move.apply]
    split_ifs with hz
    · refine sound_setSure hs fun hi => ?_
      refine Poly.region_sub_of (convex_Sq _ _ _ _) fun v hv => ?_
      rcases List.mem_append.mp hv with hv | hv
      · exact (hs i hi).1 (Poly.iR_mem_region hv)
      · rw [List.mem_singleton] at hv
        subst hv
        have hk := List.all_eq_true.mp hz (bin i) (List.mem_range.mpr (hG.1 i hi).1)
        simp only [Bool.or_eq_true, List.isEmpty_iff] at hk
        rcases hk with hk | hk
        · exact absurd hk (Poly.ne_nil_of_mem (hs i hi).2)
        · exact surePt_sound (core_sub hG hR hi) (hs i hi).2 hk
    · exact hs
  | .setPoss k i Q => by
    simp only [Move.apply]
    split_ifs with hQ
    · refine sound_setPoss hs fun hi hk => ?_
      subst hk
      refine Poly.region_sub (fun v hv => ?_) (hs i hi).2
      rw [← toR_intQ]; exact memPoly_sound (List.all_eq_true.mp hQ v hv)
    · exact hs
  | .setSure i H => by
    simp only [Move.apply]
    split_ifs with hH
    · refine sound_setSure hs fun hi => ?_
      exact (Poly.region_mono fun v hv => by simpa using List.all_eq_true.mp hH v hv).trans (hs i hi).1
    · exact hs

/-- A run of moves from a sound state ends in a sound state. -/
def run (C : Ctx) (moves : List Move) (st : State) : State :=
  moves.foldl (fun st m => m.apply C st) st

theorem run_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK)
    (hL : LamValid C.D C.N (lamArc C.D C.N)) :
    ∀ (moves : List Move) (st : State), st.Sound C P bin → (run C moves st).Sound C P bin
  | [], _, hs => hs
  | m :: rest, st, hs => run_sound hG hR hL rest _ (Move.apply_sound hG hR hL hs m)

/-! ## R6: conflicts -/

/-- A conflict: some owned tile has no live bin (reason 1), or the sure regions of two owned tiles meet (reason 2,
by the test of G5a). -/
def conflict (C : Ctx) (st : State) : Bool :=
  C.owners.any (fun i => (List.range C.N).all fun k => (st.poss k i).isEmpty) ||
    C.owners.any fun i => C.owners.any fun j => decide (i ≠ j) && meetQ (st.sure i) (st.sure j)

/-- **conflict_sound.** A sound state shows no conflict. -/
theorem conflict_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) {st : State}
    (hs : st.Sound C P bin) : conflict C st = false := by
  unfold conflict
  rw [Bool.or_eq_false_iff]
  constructor
  · rw [List.any_eq_false]
    intro i hi hall
    rw [List.all_eq_true] at hall
    have := hall (bin i) (List.mem_range.mpr (hG.1 i hi).1)
    exact Poly.ne_nil_of_mem (hs i hi).2 (List.isEmpty_iff.mp this)
  · rw [List.any_eq_false]
    intro i hi hany
    rw [List.any_eq_true] at hany
    obtain ⟨j, hj, hij⟩ := hany
    rw [Bool.and_eq_true, decide_eq_true_eq] at hij
    obtain ⟨x, hxi, hxj⟩ := meetQ_sound hij.2
    exact Set.disjoint_left.mp (hG.2.1 i hi j hj hij.1) ((hs i hi).1 hxi) ((hs j hj).1 hxj)

/-- `λ`, checked once for a grid and bin count. -/
theorem lamValid_of_check {D N : ℕ} (h : lamCheck D N (lamArc D N) = true) : LamValid D N (lamArc D N) := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · intro l _ _ hl; omega
  · exact lamCheck_sound hN h

/-- The first stage's run from the start, for a fitting placement, ends in a sound state. -/
theorem first_sound {T : Table} {q : Query} {P : Placement} (hP : P.Fits T q) (hR : RowsValid T)
    (hL : lamCheck T.D T.B (lamArc T.D T.B) = true) (moves : List Move) :
    (run (Ctx.ofTable T q) moves (State.init T)).Sound (Ctx.ofTable T q) P P.bin :=
  run_sound (Ctx.fits_ofTable hP) (Ctx.rowsOK_ofTable hR) (lamValid_of_check hL) moves _ (State.init_sound hP)

/-- **A run that ends in a conflict closes the leaf** (`EngineClaim`, verdict `C`), given the check of `λ` for the
table's grid and bin count. -/
theorem closes_of_run {T : Table} {q : Query} {moves : List Move} (hL : lamCheck T.D T.B (lamArc T.D T.B) = true)
    (h : conflict (Ctx.ofTable T q) (run (Ctx.ofTable T q) moves (State.init T)) = true) : EngineClaim T q := by
  intro hR ⟨P, hP⟩
  have := conflict_sound (Ctx.fits_ofTable hP) (first_sound hP hR hL moves)
  rw [h] at this; exact Bool.noConfusion this

end S31Engine
