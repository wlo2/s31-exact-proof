import S31Walk

/-!
# Part 10: a class's walk in leaf ranges

A class's walk as one fact is hours of computation. Here the walk is cut into leaf ranges: `walkRange … a b` is the
walk that skips every subtree whose leaves all lie outside `[a, b)`. The leaves are numbered depth first, `lo` before
`hi`. `walkRange_sound`: if the walks of a list of ranges pass and the ranges cover every leaf of the tree, the node's
query has no placement. The ranges share the states (the walk is a function of the table, the root and the tree), so
each range's fact may be proved in its own file.

`classFree_of_rangesText` is the result for a class's files. Nothing here is used by `build.sh`, `check.py` or the receipt.
-/

namespace S31Engine

open S31Classes

/-- The number of leaves of a tree. -/
def CTree.leafCount : CTree → ℕ
  | .leaf _ => 1
  | .node _ _ _ lo hi => lo.leafCount + hi.leafCount

/-- All leaves of `t`, whose first one has number `f`, lie outside `[a, b)`. -/
def skips (a b : ℕ) (t : CTree) (f : ℕ) : Bool := decide (f + t.leafCount ≤ a ∨ b ≤ f)

/-- The walk of `walk`, restricted to the leaves in `[a, b)`. `f` is the number of the first leaf of the tree. -/
def walkRange (C : Ctx) (pre : Pre) (R E a b : ℕ) : CTree → ℕ → State → Bool
  | .leaf l, f, st => skips a b (.leaf l) f || leafTry C pre l E R st
  | .node tile axis v lo hi, f, st =>
    (skips a b lo f ||
      match cutStep C pre R ⟨tile, axis, v⟩ st with
      | none => true
      | some s => walkRange C pre R E a b lo f s) &&
    (skips a b hi (f + lo.leafCount) ||
      match cutStep C pre R ⟨tile, axis + 1, v⟩ st with
      | none => true
      | some s => walkRange C pre R E a b hi (f + lo.leafCount) s)

theorem CTree.leafCount_pos : ∀ t : CTree, 0 < t.leafCount
  | .leaf _ => Nat.one_pos
  | .node _ _ _ lo _ => Nat.add_pos_left (CTree.leafCount_pos lo) _

/-- A walk whose range misses the tree's leaves passes. -/
theorem walkRange_of_skips {C : Ctx} {pre : Pre} {R E a b : ℕ} :
    ∀ (t : CTree) (f : ℕ) (st : State), skips a b t f = true → walkRange C pre R E a b t f st = true
  | .leaf l, f, st, h => by simp [walkRange, h]
  | .node tile axis v lo hi, f, st, h => by
    have h' : f + (lo.leafCount + hi.leafCount) ≤ a ∨ b ≤ f := of_decide_eq_true h
    have h1 : skips a b lo f = true := by
      simp only [skips, decide_eq_true_eq]; omega
    have h2 : skips a b hi (f + lo.leafCount) = true := by
      simp only [skips, decide_eq_true_eq]; omega
    simp [walkRange, h1, h2]

/-- A child's query: refuted if its conflict is, or if its state's check refutes it. -/
theorem child_refuted {T : Table} {q : Query} (rows : RowsValid T)
    (hL : lamCheck T.D T.B (lamArc T.D T.B) = true) {R : ℕ} {c : Cut} {p : List Cut} {st : State}
    (hst : ∀ P : Placement, P.Fits T { q with path := p } → st.Sound (Ctx.free T q.owners) P P.bin)
    (ih : ∀ s : State, cutStep (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R c st = some s →
      (∀ P : Placement, P.Fits T { q with path := p ++ [c] } → s.Sound (Ctx.free T q.owners) P P.bin) →
      ¬ Feasible T { q with path := p ++ [c] }) : ¬ Feasible T { q with path := p ++ [c] } := by
  have hL' : LamValid (Ctx.free T q.owners).D (Ctx.free T q.owners).N (lamArc (Ctx.free T q.owners).D (Ctx.free T q.owners).N) :=
    lamValid_of_check hL
  have key : ∀ P : Placement, P.Fits T { q with path := p ++ [c] } →
      ∃ st', cutStep (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R c st = some st' ∧
        st'.Sound (Ctx.free T q.owners) P P.bin := fun P hP => by
    obtain ⟨hP1, hc⟩ := Placement.fits_prefix hP
    exact cutStep_sound (Ctx.fits_free (q := { q with path := p ++ [c] }) hP) (Ctx.rowsOK_free rows) hL' (hst P hP1) hc
  intro hf
  obtain ⟨P0, hP0⟩ := id hf
  obtain ⟨s, hs, -⟩ := key P0 hP0
  refine ih s hs (fun P hP => ?_) hf
  obtain ⟨s', h1, h2⟩ := key P hP
  rw [hs] at h1; cases h1; exact h2

/-- **Ranges refute the node's query**: the walks of the ranges `rs` all pass, and every leaf lies in some range. -/
theorem walkRange_sound {T : Table} {q : Query} (rows : RowsValid T) (hD : 0 < T.D)
    (hL : lamCheck T.D T.B (lamArc T.D T.B) = true) (R E : ℕ) (rs : List (ℕ × ℕ)) :
    ∀ (t : CTree) (p : List Cut) (f : ℕ) (st : State), t.ok T.B = true → t.guardsOwned q.owners = true →
      (∀ P : Placement, P.Fits T { q with path := p } → st.Sound (Ctx.free T q.owners) P P.bin) →
      (∀ i, f ≤ i → i < f + t.leafCount → ∃ r ∈ rs, r.1 ≤ i ∧ i < r.2) →
      (∀ r ∈ rs, walkRange (Ctx.free T q.owners) (Pre.of (Ctx.free T q.owners)) R E r.1 r.2 t f st = true) →
      ¬ Feasible T { q with path := p }
  | .leaf l, p, f, st, _, _, hst, hcov, hw => by
    obtain ⟨r, hr, h1, h2⟩ := hcov f le_rfl (by simp [CTree.leafCount])
    have h := hw r hr
    simp only [walkRange, Bool.or_eq_true] at h
    rcases h with h | h
    · have h' : f + 1 ≤ r.1 ∨ r.2 ≤ f := of_decide_eq_true h
      omega
    · exact leafTry_sound rows hD hL E R st hst h
  | .node tile axis v lo hi, p, f, st, hok, hg, hst, hcov, hw => by
    simp only [CTree.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hax, hlo⟩, hhi⟩ := hok
    simp only [CTree.guardsOwned, Bool.and_eq_true] at hg
    simp only [CTree.leafCount] at hcov
    obtain ⟨a, ha, rfl⟩ : ∃ a, a < 3 ∧ axis = 2 * a := by
      rcases hax with (h0 | h2) | h4
      · exact ⟨0, by norm_num, h0⟩
      · exact ⟨1, by norm_num, h2⟩
      · exact ⟨2, by norm_num, h4⟩
    have hlo' : ¬ Feasible T { q with path := p ++ [⟨tile, 2 * a, v⟩] } :=
      child_refuted rows hL hst fun s hs hss => by
        refine walkRange_sound rows hD hL R E rs lo _ f s hlo hg.1 hss (fun i h1 h2 => hcov i h1 (by omega)) fun r hr => ?_
        have h := hw r hr
        simp only [walkRange, Bool.and_eq_true, Bool.or_eq_true] at h
        refine h.1.elim (walkRange_of_skips lo f s) fun h1 => ?_
        rw [hs] at h1; exact h1
    have hhi' : ¬ Feasible T { q with path := p ++ [⟨tile, 2 * a + 1, v⟩] } :=
      child_refuted rows hL hst fun s hs hss => by
        refine walkRange_sound rows hD hL R E rs hi _ (f + lo.leafCount) s hhi hg.2 hss
          (fun i h1 h2 => hcov i (by omega) (by omega)) fun r hr => ?_
        have h := hw r hr
        simp only [walkRange, Bool.and_eq_true, Bool.or_eq_true] at h
        refine h.2.elim (walkRange_of_skips hi (f + lo.leafCount) s) fun h2 => ?_
        rw [hs] at h2; exact h2
    intro hf
    rcases Feasible.split hf tile v ha with h' | h'
    · exact hlo' h'
    · exact hhi' h'

/-! ## A class, from its files -/

/-- The walk of a class from its root (the root's rounds and cuts, then `walkRange`), for the leaves in `[a, b)`. -/
def rangeRun (T : Table) (root : Query) (nr R E a b : ℕ) (t : CTree) : Bool :=
  let C := Ctx.free T root.owners
  let pre := Pre.of C
  match runRounds C pre nr 0 (State.init T) with
  | none => true
  | some st =>
    match root.path.foldlM (fun st c => cutStep C pre R c st) st with
    | none => true
    | some st => walkRange C pre R E a b t 0 st

/-- `rangeRun` on the class's files. -/
def rangeTextOK (tableText rootLine treeText : String) (nr R E a b : ℕ) : Bool :=
  match parseTable tableText, parseQuery rootLine, parseTree treeText with
  | some T, some root, some t => rangeRun T root nr R E a b t
  | _, _, _ => false

/-- The ranges cover the tree's leaves: every leaf number below the tree's leaf count lies in one of them. -/
def rangesCover (treeText : String) (rs : List (ℕ × ℕ)) : Bool :=
  match parseTree treeText with
  | some t => (List.range t.leafCount).all fun i => rs.any fun r => decide (r.1 ≤ i) && decide (i < r.2)
  | none => false

/-- A class whose ranges pass has no configuration. -/
theorem classFree_of_ranges {T : Table} {smax : ℝ} {e : ClassEntry} {root : Query} {nr R E : ℕ} {t : CTree}
    {rs : List (ℕ × ℕ)} (rows : RowsValid T) (hD : 0 < T.D) (hL : lamCheck T.D T.B (lamArc T.D T.B) = true)
    (cover : TableCovers T smax e root) (hok : t.ok T.B = true) (hg : t.guardsOwned root.owners = true)
    (hcov : ∀ i < t.leafCount, ∃ r ∈ rs, r.1 ≤ i ∧ i < r.2)
    (h : ∀ r ∈ rs, rangeRun T root nr R E r.1 r.2 t = true) : ClassFree smax e := by
  have hL' : LamValid (Ctx.free T root.owners).D (Ctx.free T root.owners).N
      (lamArc (Ctx.free T root.owners).D (Ctx.free T root.owners).N) := lamValid_of_check hL
  refine (classFree_iff smax e).2 fun σ cx cy c s hcl => ?_
  obtain ⟨P0, hP0⟩ := cover σ cx cy c s hcl
  have hroot : ∀ P : Placement, P.Fits T root →
      ∃ st, runRounds (Ctx.free T root.owners) (Pre.of (Ctx.free T root.owners)) nr 0 (State.init T) = some st ∧
        st.Sound (Ctx.free T root.owners) P P.bin := fun P hP =>
    runRounds_sound (Ctx.fits_free hP) (Ctx.rowsOK_free rows) hL' nr 0 _ (State.init_sound_free hP)
  have hpath : ∀ P : Placement, P.Fits T root → ∀ st : State, st.Sound (Ctx.free T root.owners) P P.bin →
      ∃ st', root.path.foldlM (fun st c => cutStep (Ctx.free T root.owners) (Pre.of (Ctx.free T root.owners)) R c st) st
        = some st' ∧ st'.Sound (Ctx.free T root.owners) P P.bin := fun P hP st hs =>
    foldlM_inv _ (fun st => st.Sound (Ctx.free T root.owners) P P.bin) root.path
      (fun c hc st' hst' => cutStep_sound (Ctx.fits_free hP) (Ctx.rowsOK_free rows) hL' hst' (hP.2.2.1 c hc)) st hs
  obtain ⟨st0, hr0, hs0⟩ := hroot P0 hP0
  obtain ⟨st1, hp1, -⟩ := hpath P0 hP0 st0 hs0
  refine absurd ⟨P0, hP0⟩ (walkRange_sound (q := root) rows hD hL R E rs t root.path 0 st1 hok hg ?_
    (fun i _ hi => hcov i (by omega)) fun r hr => ?_)
  · intro P hP
    obtain ⟨st0', hr0', hs0'⟩ := hroot P hP
    rw [hr0] at hr0'; cases hr0'
    obtain ⟨st1', hp1', hs1'⟩ := hpath P hP st0 hs0'
    rw [hp1] at hp1'; cases hp1'
    exact hs1'
  · have h' := h r hr
    simp only [rangeRun, hr0, hp1] at h'
    exact h'

/-- **Part 10 in ranges, for files.** A table whose cover and rows check (Parts 2 and 3) and whose `λ` checks, a class
whose files pass `classOK`, and ranges that cover the tree's leaves and whose walks all pass: the class is free. -/
theorem classFree_of_rangesText {tableText certText rootLine treeText : String} {e : ClassEntry} {nr R E : ℕ}
    {rs : List (ℕ × ℕ)} (hcov : tableCoverText tableText certText = true) (hrows : tableRowsOK tableText = true)
    (hlam : tableLamOK tableText = true) (hclass : classOK tableText e rootLine treeText = true)
    (hrs : rangesCover treeText rs = true)
    (h : ∀ r ∈ rs, rangeTextOK tableText rootLine treeText nr R E r.1 r.2 = true) (smax : ℝ) : ClassFree smax e := by
  obtain ⟨T, hT, hcovT⟩ := tableCovers_of_text hcov
  unfold tableRowsOK at hrows
  rw [hT] at hrows
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrows
  unfold tableLamOK at hlam
  rw [hT] at hlam
  unfold classOK at hclass
  rw [hT] at hclass
  unfold rangesCover at hrs
  unfold rangeTextOK at h
  rw [hT] at h
  cases hr : parseQuery rootLine with
  | none => rw [hr] at hclass; simp at hclass
  | some root =>
    cases ht : parseTree treeText with
    | none => rw [hr, ht] at hclass; simp at hclass
    | some t =>
      rw [hr, ht] at hclass
      rw [ht] at hrs
      simp only [Bool.and_eq_true] at hclass
      simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hrs
      exact classFree_of_ranges (rowsValid_of_rowsOK hrows.1) hrows.2 hlam (hcovT smax e root hclass.1.1) hclass.1.2
        hclass.2 hrs fun r hr' => by simpa [hr, ht] using h r hr'

end S31Engine
