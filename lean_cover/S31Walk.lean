import S31Check
import S31Guard
import S31Init

/-!
# Part 10: the incremental walk of a class tree (S31_ENGINE_SPEC.md §6)

Written from the spec's mathematics, not from the engine's code.

**The walk.** A node of the tree holds one state: its parent's state, cut by the node's own cut, then `R` rounds
(`cutStep`). Both children of a node start from the node's state, so a class costs one `cutStep` per tree node instead
of one per cut of every leaf's path. A conflict in a child state closes that whole subtree.

**Leaves.**
* An engine leaf is closed only by a conflict, in its own state or in a retry's. (`S31Check` has no fine stage; Part 11
  adds it.)
* A guard leaf is closed by the band check on boxes read from Lean's own state (`boxesOf`). `band_sound` needs a
  `StateClaim` for the leaf's query; `boxes_of_sound` gives it, because the walk's state is sound for every placement
  that fits the leaf's query. So no printed box and no `verify_band` is trusted on this path.
* Either leaf may be retried (`leafTry`): more rounds in chunks of 4, and `leafOK` again after each, or a conflict. The
  rounds keep the state sound, so a retry that closes refutes the leaf's query. (`R = 4` rounds per cut leave some
  states short of a fixed point. Without retries nine of the 1,350 leaves of 1fff7dfff stayed open, and one chunk
  closed each of them.)

**The invariant.** A context without cuts (`Ctx.free`) is enough: `round` never reads the context's path, and a cut is
applied to a state through `cutStep` with the cut's truth for the placement (`cutAll_sound`). So the walk's soundness
is a statement about every placement that fits the node's query: the node's state is sound for it.

`classFree_of_walk` gives `ClassFree` from a class's walk, the valid rows, and the cover (Parts 2 and 3);
`classFree_of_walkText` is the same for the class's files.

Nothing here is used by `build.sh`, `check.py` or the receipt.
-/

namespace S31Engine

open Set S31Classes

/-! ## The context without cuts -/

/-- The first stage's context of a class, without its path. -/
def Ctx.free (T : Table) (owners : List ℕ) : Ctx := Ctx.ofTable T ⟨[], owners, []⟩

theorem Ctx.fits_free {T : Table} {q : Query} {P : Placement} (hP : P.Fits T q) :
    (Ctx.free T q.owners).Fits P P.bin :=
  ⟨fun i hi => ⟨(hP.1 i hi).1, (hP.1 i hi).2.1⟩, hP.2.1, fun c hc => by simp [Ctx.free, Ctx.ofTable] at hc⟩

theorem Ctx.rowsOK_free {T : Table} {owners : List ℕ} (hR : RowsValid T) : (Ctx.free T owners).RowsOK :=
  Ctx.rowsOK_ofTable (q := ⟨[], owners, []⟩) hR

theorem State.init_sound_free {T : Table} {q : Query} {P : Placement} (hP : P.Fits T q) :
    (State.init T).Sound (Ctx.free T q.owners) P P.bin := fun i hi =>
  ⟨by rw [State.init_sure]; exact (hP.1 i hi).2.2.2, by rw [State.init_poss]; exact (hP.1 i hi).2.2.1⟩

/-- A cut that holds for the placement keeps a sound state sound, in any bin. -/
theorem cutAll_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} {st : State} (hs : st.Sound C P bin) {c : Cut}
    (hc : c.Holds (bin c.tile) (P.centre c.tile)) : (st.cutAll C.N c).Sound C P bin := by
  intro i hi
  refine ⟨(hs i hi).1, ?_⟩
  rw [State.poss_cutAll]
  split_ifs with hti
  · obtain ⟨-, rfl⟩ := hti; exact cutPoly_sound hc (hs c.tile hi).2
  · exact (hs i hi).2

/-! ## One node -/

/-- The state of a child: the parent's state cut by the child's cut, then `R` rounds. `none` is a conflict. -/
def cutStep (C : Ctx) (pre : Pre) (R : ℕ) (c : Cut) (st : State) : Option State := runRounds C pre R 0 (st.cutAll C.N c)

theorem cutStep_sound {C : Ctx} {P : Placement} {bin : ℕ → ℕ} (hG : C.Fits P bin) (hR : C.RowsOK)
    (hL : LamValid C.D C.N (lamArc C.D C.N)) {R : ℕ} {c : Cut} {st : State} (hs : st.Sound C P bin)
    (hc : c.Holds (bin c.tile) (P.centre c.tile)) :
    ∃ st', cutStep C (Pre.of C) R c st = some st' ∧ st'.Sound C P bin :=
  runRounds_sound hG hR hL R 0 _ (cutAll_sound hs hc)

/-- A leaf's check from its own state: an engine leaf stays open (Part 11), a guard leaf passes when its tiles are owned
and the band check passes on the state's own boxes. -/
def leafOK (C : Ctx) (st : State) : Leaf → Bool
  | .engine .. => false
  | .guard _ _ axis tiles =>
    tiles.all (fun t => decide (t ∈ C.owners)) && decide (0 < C.N) && bandOK C.D C.N (boxesOf C.N st) axis tiles

/-- A leaf's check with retries: `leafOK` on the leaf's state, then up to `n` chunks of 4 more rounds (numbered on
from `t`), each followed by `leafOK` again, or a conflict (which closes the leaf). An engine leaf with no conflict in
its own state can still close here. -/
def leafTry (C : Ctx) (pre : Pre) (l : Leaf) : ℕ → ℕ → State → Bool
  | 0, _, st => leafOK C st l
  | n + 1, t, st =>
    leafOK C st l ||
      match runRounds C pre 4 t st with
      | none => true
      | some st' => leafTry C pre l n (t + 4) st'

/-- **The walk.** Each child starts from its parent's state; a conflict closes the child's whole subtree. A leaf with
an open state is retried with `E` chunks of extra rounds. -/
def walk (C : Ctx) (pre : Pre) (R E : ℕ) : CTree → State → Bool
  | .leaf l, st => leafTry C pre l E R st
  | .node tile axis v lo hi, st =>
    (match cutStep C pre R ⟨tile, axis, v⟩ st with
      | none => true
      | some s => walk C pre R E lo s) &&
    (match cutStep C pre R ⟨tile, axis + 1, v⟩ st with
      | none => true
      | some s => walk C pre R E hi s)

/-! ## Soundness -/

/-- Dropping cuts from the end of a path keeps a placement fitting. -/
theorem Placement.fits_prefix {T : Table} {q : Query} {P : Placement} {p : List Cut} {c : Cut}
    (hP : P.Fits T { q with path := p ++ [c] }) : P.Fits T { q with path := p } ∧ c.Holds (P.bin c.tile) (P.centre c.tile) :=
  ⟨⟨hP.1, hP.2.1, fun c' hc' => hP.2.2.1 c' (List.mem_append_left _ hc'), hP.2.2.2⟩,
    hP.2.2.1 c (List.mem_append_right _ (List.mem_singleton_self c))⟩

/-- One child of a node. Its state is sound for every placement that fits its query, or the child is a conflict and no
placement fits its query; then `ih` (the check on the child's subtree) refutes the query. -/
theorem walk_child {T : Table} {q : Query} (rows : RowsValid T)
    (hL : lamCheck T.D T.B (lamArc T.D T.B) = true) {R E : ℕ} {t : CTree} {c : Cut} {p : List Cut} {st : State}
    (hst : ∀ P : Placement, P.Fits T { q with path := p } → st.Sound (Ctx.free T q.owners) P P.bin)
    (ih : ∀ st' : State, (∀ P : Placement, P.Fits T { q with path := p ++ [c] } →
        st'.Sound (Ctx.free T q.owners) P P.bin) → walk (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R E t st' = true →
      ¬ Feasible T { q with path := p ++ [c] })
    (hw : (match cutStep (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R c st with
      | none => true
      | some s => walk (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R E t s) = true)
    (hf : Feasible T { q with path := p ++ [c] }) : False := by
  have hL' : LamValid (Ctx.free T q.owners).D (Ctx.free T q.owners).N (lamArc (Ctx.free T q.owners).D (Ctx.free T q.owners).N) :=
    lamValid_of_check hL
  -- every fitting placement: the child's state, sound for it
  have key : ∀ P : Placement, P.Fits T { q with path := p ++ [c] } →
      ∃ st', cutStep (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R c st = some st' ∧
        st'.Sound (Ctx.free T q.owners) P P.bin := fun P hP => by
    obtain ⟨hP1, hc⟩ := Placement.fits_prefix hP
    exact cutStep_sound (Ctx.fits_free (q := { q with path := p ++ [c] }) hP) (Ctx.rowsOK_free rows) hL' (hst P hP1) hc
  cases hcs : cutStep (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R c st with
  | none =>
    obtain ⟨P, hP⟩ := hf
    obtain ⟨st', h1, -⟩ := key P hP
    rw [hcs] at h1; cases h1
  | some s =>
    rw [hcs] at hw
    refine ih s (fun P hP => ?_) hw hf
    obtain ⟨st', h1, h2⟩ := key P hP
    rw [hcs] at h1; cases h1; exact h2

/-- A leaf whose `leafOK` holds at a state that is sound for every fitting placement has an infeasible query. -/
theorem leafOK_refutes {T : Table} {q : Query} (rows : RowsValid T) (hD : 0 < T.D) {p : List Cut} {st : State} {l : Leaf}
    (hst : ∀ P : Placement, P.Fits T { q with path := p } → st.Sound (Ctx.free T q.owners) P P.bin)
    (h : leafOK (Ctx.free T q.owners) st l = true) : ¬ Feasible T { q with path := p } := by
  rcases l with ⟨b, s, m⟩ | ⟨b, s, axis, tiles⟩
  · simp [leafOK] at h
  · simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hown, hN⟩, hband⟩ := h
    have hclaim : GuardClaim T { q with path := p } axis tiles := by
      refine ⟨T.B, boxesOf T.B st, ?_, ?_, ?_⟩
      · intro _ P hP i hi
        exact boxes_of_sound (C := Ctx.free T q.owners) (Ctx.fits_free (q := { q with path := p }) hP) (hst P hP)
          (by simpa [Ctx.free, Ctx.ofTable] using hi)
      · simpa [Ctx.free, Ctx.ofTable] using hN
      · simpa [Ctx.free, Ctx.ofTable] using hband
    exact band_sound rows hD hclaim fun t ht => of_decide_eq_true (List.all_eq_true.mp hown t ht)

/-- The retries: every chunk of rounds keeps the state sound for every fitting placement, and a conflict refutes the
query. -/
theorem leafTry_sound {T : Table} {q : Query} (rows : RowsValid T) (hD : 0 < T.D)
    (hL : lamCheck T.D T.B (lamArc T.D T.B) = true) {p : List Cut} {l : Leaf} :
    ∀ (n t : ℕ) (st : State),
      (∀ P : Placement, P.Fits T { q with path := p } → st.Sound (Ctx.free T q.owners) P P.bin) →
      leafTry (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) l n t st = true → ¬ Feasible T { q with path := p }
  | 0, t, st, hst, h => leafOK_refutes rows hD hst h
  | n + 1, t, st, hst, h => by
    simp only [leafTry, Bool.or_eq_true] at h
    rcases h with h | h
    · exact leafOK_refutes rows hD hst h
    · have hL' : LamValid (Ctx.free T q.owners).D (Ctx.free T q.owners).N
          (lamArc (Ctx.free T q.owners).D (Ctx.free T q.owners).N) := lamValid_of_check hL
      intro hf
      cases hr : runRounds (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) 4 t st with
      | none =>
        obtain ⟨P, hP⟩ := hf
        obtain ⟨st', h1, -⟩ := runRounds_sound (Ctx.fits_free (q := { q with path := p }) hP) (Ctx.rowsOK_free rows) hL' 4 t
          st (hst P hP)
        rw [hr] at h1; cases h1
      | some st' =>
        rw [hr] at h
        refine leafTry_sound rows hD hL n (t + 4) st' (fun P hP => ?_) h hf
        obtain ⟨st'', h1, h2⟩ := runRounds_sound (Ctx.fits_free (q := { q with path := p }) hP) (Ctx.rowsOK_free rows) hL' 4 t
          st (hst P hP)
        rw [hr] at h1; cases h1; exact h2

/-- **The walk refutes the node's query.** Its states are sound for every placement that fits the node's query. -/
theorem walk_sound {T : Table} {q : Query} (rows : RowsValid T)
    (hD : 0 < T.D) (hL : lamCheck T.D T.B (lamArc T.D T.B) = true) (R E : ℕ) :
    ∀ (t : CTree) (p : List Cut) (st : State), t.ok T.B = true → t.guardsOwned q.owners = true →
      (∀ P : Placement, P.Fits T { q with path := p } → st.Sound (Ctx.free T q.owners) P P.bin) →
      walk (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R E t st = true → ¬ Feasible T { q with path := p }
  | .leaf l, p, st, _, _, hst, hw => leafTry_sound rows hD hL E R st hst hw
  | .node tile axis v lo hi, p, st, hok, hg, hst, hw => by
    simp only [CTree.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hax, hlo⟩, hhi⟩ := hok
    simp only [CTree.guardsOwned, Bool.and_eq_true] at hg
    simp only [walk, Bool.and_eq_true] at hw
    obtain ⟨hwl, hwh⟩ := hw
    obtain ⟨a, ha, rfl⟩ : ∃ a, a < 3 ∧ axis = 2 * a := by
      rcases hax with (h0 | h2) | h4
      · exact ⟨0, by norm_num, h0⟩
      · exact ⟨1, by norm_num, h2⟩
      · exact ⟨2, by norm_num, h4⟩
    intro hf
    rcases Feasible.split hf tile v ha with h' | h'
    · exact walk_child rows hL hst (fun st' hs => walk_sound rows hD hL R E lo _ st' hlo hg.1 hs) hwl h'
    · exact walk_child rows hL hst (fun st' hs => walk_sound rows hD hL R E hi _ st' hhi hg.2 hs) hwh h'

/-! ## A class -/

/-- **The check of a class.** The root's rounds and the root's cuts (each with its rounds), then the walk of the tree. -/
def walkClass (T : Table) (owners : List ℕ) (rootPath : List Cut) (nr R E : ℕ) (t : CTree) : Bool :=
  let C := Ctx.free T owners
  let pre := Pre.of C
  decide (0 < T.B) && t.ok T.B && t.guardsOwned owners &&
  match runRounds C pre nr 0 (State.init T) with
  | none => true
  | some st =>
    match rootPath.foldlM (fun st c => cutStep C pre R c st) st with
    | none => true
    | some st => walk C pre R E t st

/-- A class whose check passes has no configuration satisfying its hypotheses: for a placement fitting the root query,
the checks' states are sound, and the walk refutes the root query. -/
theorem classFree_of_walk {T : Table} {smax : ℝ} {e : ClassEntry} {root : Query} {nr R E : ℕ} {t : CTree}
    (rows : RowsValid T) (hD : 0 < T.D) (hL : lamCheck T.D T.B (lamArc T.D T.B) = true)
    (cover : TableCovers T smax e root) (h : walkClass T root.owners root.path nr R E t = true) : ClassFree smax e := by
  unfold walkClass at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hB, hok⟩, hg⟩, hrun⟩ := h
  have hL' : LamValid (Ctx.free T root.owners).D (Ctx.free T root.owners).N
      (lamArc (Ctx.free T root.owners).D (Ctx.free T root.owners).N) := lamValid_of_check hL
  refine (classFree_iff smax e).2 fun σ cx cy c s hcl => ?_
  obtain ⟨P0, hP0⟩ := cover σ cx cy c s hcl
  -- the root's rounds, for every fitting placement
  have hroot : ∀ P : Placement, P.Fits T root →
      ∃ st, runRounds (Ctx.free T root.owners) (Pre.of (Ctx.free T root.owners)) nr 0 (State.init T) = some st ∧
        st.Sound (Ctx.free T root.owners) P P.bin := fun P hP =>
    runRounds_sound (Ctx.fits_free hP) (Ctx.rowsOK_free rows) hL' nr 0 _ (State.init_sound_free hP)
  -- the root's own cuts
  have hpath : ∀ P : Placement, P.Fits T root → ∀ st : State, st.Sound (Ctx.free T root.owners) P P.bin →
      ∃ st', root.path.foldlM (fun st c => cutStep (Ctx.free T root.owners) (Pre.of (Ctx.free T root.owners)) R c st) st
        = some st' ∧ st'.Sound (Ctx.free T root.owners) P P.bin := fun P hP st hs =>
    foldlM_inv _ (fun st => st.Sound (Ctx.free T root.owners) P P.bin) root.path
      (fun c hc st' hst' => cutStep_sound (Ctx.fits_free hP) (Ctx.rowsOK_free rows) hL' hst' (hP.2.2.1 c hc)) st hs
  obtain ⟨st0, hr0, hs0⟩ := hroot P0 hP0
  simp only [hr0] at hrun
  obtain ⟨st1, hp1, hs1⟩ := hpath P0 hP0 st0 hs0
  simp only [hp1] at hrun
  refine absurd ⟨P0, hP0⟩ (walk_sound (q := root) rows hD hL R E t root.path st1 hok hg ?_ hrun)
  intro P hP
  obtain ⟨st0', hr0', hs0'⟩ := hroot P hP
  rw [hr0] at hr0'; cases hr0'
  obtain ⟨st1', hp1', hs1'⟩ := hpath P hP st0 hs0'
  rw [hp1] at hp1'; cases hp1'
  exact hs1'

/-! ## A class, from its files -/

/-- The `λ` check of the table's grid and bin count, for a table text. -/
def tableLamOK (tableText : String) : Bool :=
  match parseTable tableText with
  | some T => lamCheck T.D T.B (lamArc T.D T.B)
  | none => false

/-- The checks of one class, for its files: the root line passes `rootOK`, and the class's walk passes. `nr` and `R`
are the root rounds and the rounds per cut; they change only how much the walk proves. -/
def walkTextOK (tableText : String) (e : ClassEntry) (rootLine treeText : String) (nr R E : ℕ) : Bool :=
  match parseTable tableText, parseQuery rootLine, parseTree treeText with
  | some T, some root, some t => rootOK T e root && walkClass T root.owners root.path nr R E t
  | _, _, _ => false

/-- **Part 10, for files.** A table whose cover and rows check (Parts 2 and 3), whose `λ` checks, and a class whose
files pass `walkTextOK`: the class is free. -/
theorem classFree_of_walkText {tableText certText rootLine treeText : String} {e : ClassEntry} {nr R E : ℕ}
    (hcov : tableCoverText tableText certText = true) (hrows : tableRowsOK tableText = true)
    (hlam : tableLamOK tableText = true) (h : walkTextOK tableText e rootLine treeText nr R E = true) (smax : ℝ) :
    ClassFree smax e := by
  obtain ⟨T, hT, hcovT⟩ := tableCovers_of_text hcov
  unfold tableRowsOK at hrows
  rw [hT] at hrows
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrows
  unfold tableLamOK at hlam
  rw [hT] at hlam
  unfold walkTextOK at h
  rw [hT] at h
  cases hr : parseQuery rootLine with
  | none => rw [hr] at h; simp at h
  | some root =>
    cases ht : parseTree treeText with
    | none => rw [hr, ht] at h; simp at h
    | some t =>
      rw [hr, ht] at h
      simp only [Bool.and_eq_true] at h
      exact classFree_of_walk (rowsValid_of_rowsOK hrows.1) hrows.2 hlam (hcovT smax e root h.1) h.2

end S31Engine
