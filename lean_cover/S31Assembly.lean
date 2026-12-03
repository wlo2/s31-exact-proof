import S31Guard
import Lean.Data.Json

/-!
# From the replay's verdict rows to s(31) = 6 (Part 6)

Part 6 of the trusted-engine variant (`S31_LEAN_PLAN.md` §10). Parts 2–4 give `ClassFree` for a class once every leaf
of its tree has its claim (`LeafClaim`). This file takes those claims from the replay's own output, and assembles the
classes into `S31Classes.s31_eq_six_of_classes`.

**The replay's rows.** For each class, the resumable replay (`n31b.replay_by_class`) writes `parts/<mask>.json`: a
header line, then one JSON line with a row per leaf, sorted:
* `[mask, path, stage, reason, tile, step, bins]` with stage `C` or `F`: the engine closed the leaf's query;
* `[mask, path, "G", axis, tiles, grid]`: the engine left it open, its printer printed rows on grid `grid`, and
  `verify_band` accepted them for `axis` and `tiles`.

Lean reads that file itself (`parseRows`, with Lean's JSON parser), so nothing converts it in between.

**What is trusted** is one statement per row, `RowClaim`: a closed row's query is refuted (`EngineClaim`), and a guard
row's printer output is a valid state (`StateClaim`) that passes `bandOK` (which `verify_band` computes, Part 4). The
query of a row is the class's owned tiles and the row's path (`rowQuery`). The engine's settings only steer its
search: `Feasible` depends on the owned tiles and the path alone (`feasible_congr`), so the claims do not mention them.

**What is checked** (`rowsMatch`): the rows are the class's (mask, and the mask's tiles are the root's owned tiles),
and the rows and the tree's leaves, both sorted by path, pair up one to one: equal paths, a closed row (`C`/`F`) at an
engine leaf, and at a guard leaf either a closed row (the engine closed it, `GUARD_PRE=2`) or a guard row with the
leaf's own axis and tiles and a positive grid. So the replay's tree walk is not trusted: a leaf without its row, or
with the wrong kind of row, fails the check.

**Class order.** No translation between n31b's class order and `classList` is trusted: each class's root line passes
`rootOK` against its `classList` entry (Part 2), and the final theorem asks that the classes given cover every index
of `classList`.

Nothing here is used by `build.sh`, `check.py` or the receipt yet.
-/

namespace S31Engine

open S31Classes SquarePackingArchive

/-! ## Rows and their claims -/

/-- A replay verdict: closed (the stage letter and the rest of the row), or a band guard (axis, tiles, grid). -/
inductive Verdict where
  | closed (stage : String) (info : List ℤ)
  | guard (axis : ℕ) (tiles : List ℕ) (grid : ℕ)
deriving Repr, Inhabited

/-- One verdict row of the replay. -/
structure VRow where
  mask : String
  path : List Cut
  verdict : Verdict
deriving Repr, Inhabited

/-- **A row's claim** (trusted, attested by the replay). -/
def RowClaim (T : Table) (q : Query) : Verdict → Prop
  | .closed .. => EngineClaim T q
  | .guard axis tiles G => ∃ boxes, StateClaim T q G boxes ∧ bandOK T.D G boxes axis tiles = true

/-- The query a row is about: the class's owned tiles and the row's path (the root's settings, which no claim
reads). -/
def rowQuery (root : Query) (r : VRow) : Query := ⟨root.settings, root.owners, r.path⟩

/-- Every row's claim holds: the one hypothesis per class. -/
def ReplayTrue (T : Table) (root : Query) (rows : List VRow) : Prop := ∀ r ∈ rows, RowClaim T (rowQuery root r) r.verdict

theorem stateClaim_congr {T : Table} {q q' : Query} {G : ℕ} {boxes : ℕ → List BoxRow} (ho : q.owners = q'.owners)
    (hp : q.path = q'.path) : StateClaim T q G boxes ↔ StateClaim T q' G boxes := by
  unfold StateClaim Placement.Fits
  rw [ho, hp]

theorem rowClaim_congr {T : Table} {q q' : Query} {v : Verdict} (ho : q.owners = q'.owners)
    (hp : q.path = q'.path) (h : RowClaim T q v) : RowClaim T q' v := by
  cases v with
  | closed s i => exact fun hr hf => h hr ((feasible_congr ho hp).2 hf)
  | guard a ts G =>
    obtain ⟨boxes, hs, hb⟩ := h
    exact ⟨boxes, (stateClaim_congr ho hp).1 hs, hb⟩

/-- A row fits a leaf: a closed row anywhere, a guard row at a guard leaf with the same axis and tiles. -/
def Verdict.fits : Leaf → Verdict → Bool
  | _, .closed s _ => s == "C" || s == "F"
  | .guard _ _ a ts, .guard a' ts' G => a == a' && ts == ts' && decide (0 < G)
  | .engine .., .guard .. => false

theorem leafClaim_of_row {T : Table} {q : Query} {l : Leaf} {v : Verdict} (hf : Verdict.fits l v = true)
    (h : RowClaim T q v) : LeafClaim T q l := by
  cases v with
  | closed s i => cases l <;> simp only [LeafClaim] <;> first | exact h | exact Or.inl h
  | guard a ts G =>
    cases l with
    | engine => simp [Verdict.fits] at hf
    | guard b s a' ts' =>
      simp only [Verdict.fits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
      obtain ⟨⟨rfl, rfl⟩, hG⟩ := hf
      obtain ⟨boxes, hs, hb⟩ := h
      exact Or.inr ⟨G, boxes, hs, hG, hb⟩

/-! ## Pairing rows with leaves -/

/-- A path as its integers, `tile code v` per cut: the replay's sort order (Python's list order) is the
lexicographic order of these. -/
def pathKey (p : List Cut) : List ℤ := p.flatMap fun c => [(c.tile : ℤ), (c.code : ℤ), c.v]

def lexLE : List ℤ → List ℤ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && lexLE as bs)

/-- The tiles of a hex mask, as `n31b.owners`: bit `i` set means tile `i` is owned. -/
def ownersOfHex (m : String) : Option (List ℕ) := do
  let n ← m.foldl (fun acc ch => do
    let a ← acc
    let d ← if '0' ≤ ch ∧ ch ≤ '9' then some (ch.toNat - '0'.toNat)
      else if 'a' ≤ ch ∧ ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10) else none
    pure (16 * a + d)) (some 0)
  if m.isEmpty ∨ 2 ^ 33 ≤ n then none else pure ((List.range 33).filter fun i => n.testBit i)

/-- **The check.** The rows are the class's, and rows and leaves, sorted by path, pair up with equal paths and
fitting verdicts. -/
def rowsMatch (mask : String) (root : Query) (t : CTree) (rows : List VRow) : Bool :=
  let ls := ((t.leaves root.path).map fun x => (pathKey x.2, x)).mergeSort fun a b => lexLE a.1 b.1
  let rs := (rows.map fun r => (pathKey r.path, r)).mergeSort fun a b => lexLE a.1 b.1
  ownersOfHex mask == some root.owners && rows.all (·.mask == mask) && ls.length == rs.length &&
    (ls.zip rs).all fun (a, b) => b.2.path == a.2.2 && Verdict.fits a.2.1 b.2.verdict

theorem exists_of_zip {α β : Type} (f : α → β → Bool) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → (l₁.zip l₂).all (fun p => f p.1 p.2) = true →
      ∀ x ∈ l₁, ∃ y ∈ l₂, f x y = true
  | [], _, _, _, x, hx => absurd hx List.not_mem_nil
  | _ :: _, [], h, _, _, _ => absurd h (by simp)
  | a :: l₁, b :: l₂, h, hz, x, hx => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hz
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons_self .., hz.1⟩
    · obtain ⟨y, hy, hf⟩ := exists_of_zip f l₁ l₂ (by simpa using h) hz.2 x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hf⟩

/-- A match gives every leaf a row with its path and a fitting verdict. -/
theorem row_of_match {mask : String} {root : Query} {t : CTree} {rows : List VRow}
    (h : rowsMatch mask root t rows = true) :
    ∀ x ∈ t.leaves root.path, ∃ r ∈ rows, r.path = x.2 ∧ Verdict.fits x.1 r.verdict = true := by
  intro x hx
  unfold rowsMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨-, -⟩, hlen⟩, hz⟩ := h
  have hx' : (pathKey x.2, x) ∈ ((t.leaves root.path).map fun x => (pathKey x.2, x)).mergeSort
      (fun a b => lexLE a.1 b.1) := List.mem_mergeSort.2 (List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, hf⟩ := exists_of_zip (fun (a : List ℤ × Leaf × List Cut) (b : List ℤ × VRow) =>
    b.2.path == a.2.2 && Verdict.fits a.2.1 b.2.verdict) _ _ hlen hz _ hx'
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_mergeSort.1 hy)
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  exact ⟨r, hr, hf.1, hf.2⟩

/-- **Parts 3, 4 and 6.** Valid rows, the cover at the root, a tree passing the class checks, rows matching it, and
the rows' claims give `ClassFree`. -/
theorem classFree_of_rows {T : Table} {smax : ℝ} {e : ClassEntry} {root : Query} {t : CTree} {mask : String}
    {rows : List VRow} (hrows : RowsValid T) (hD : 0 < T.D) (cover : TableCovers T smax e root)
    (ht : t.ok T.B = true) (hg : t.guardsOwned root.owners = true) (hm : rowsMatch mask root t rows = true)
    (claims : ReplayTrue T root rows) : ClassFree smax e := by
  refine classFree_of_leafClaims hrows hD cover ht hg fun x hx => ?_
  obtain ⟨r, hr, hp, hf⟩ := row_of_match hm x hx
  exact leafClaim_of_row hf (rowClaim_congr (q := rowQuery root r) (q' := leafQuery root x.1 x.2) rfl hp (claims r hr))

/-! ## Reading the replay's part file -/

open Lean (Json)

def jNat (j : Json) : Option ℕ := j.getNat?.toOption
def jInt (j : Json) : Option ℤ := j.getInt?.toOption
def jArr (j : Json) : Option (List Json) := (j.getArr?.toOption).map (·.toList)

def cutOfJson (j : Json) : Option Cut := do
  match ← jArr j with
  | [a, b, c] => pure ⟨← jNat a, ← jNat b, ← jInt c⟩
  | _ => none

def rowOfJson (j : Json) : Option VRow := do
  match ← jArr j with
  | m :: p :: st :: rest =>
    let mask ← m.getStr?.toOption
    let path ← (← jArr p).mapM cutOfJson
    let stage ← st.getStr?.toOption
    if stage = "G" then
      match rest with
      | [a, ts, g] => pure ⟨mask, path, .guard (← jNat a) (← (← jArr ts).mapM jNat) (← jNat g)⟩
      | _ => none
    else pure ⟨mask, path, .closed stage (← rest.mapM jInt)⟩
  | _ => none

/-- A part file as the replay writes it: a header line, then the rows as one JSON array, then nothing. -/
def parseRows (text : String) : Option (List VRow) := do
  match text.splitOn "\n" with
  | [_, line, ""] => (← jArr (← (Json.parse line).toOption)).mapM rowOfJson
  | _ => none

/-! ## A class, from its files -/

/-- The checks for one class with its part file: `classOK` (Parts 2–4) and `rowsMatch`. -/
def replayOK (tableText : String) (e : ClassEntry) (mask rootLine treeText rowsText : String) : Bool :=
  classOK tableText e rootLine treeText &&
    match parseQuery rootLine, parseTree treeText, parseRows rowsText with
    | some root, some t, some rows => rowsMatch mask root t rows
    | _, _, _ => false

/-- **The hypothesis, for files:** every row of the part file is right about its query on the table. -/
def ReplayTrueText (tableText rootLine rowsText : String) : Prop :=
  ∀ T root rows, parseTable tableText = some T → parseQuery rootLine = some root → parseRows rowsText = some rows →
    ReplayTrue T root rows

/-- **Parts 2–4 and 6, for files.** -/
theorem classFree_of_replayText {tableText certText mask rootLine treeText rowsText : String} {e : ClassEntry}
    (hcov : tableCoverText tableText certText = true) (hrows : tableRowsOK tableText = true)
    (h : replayOK tableText e mask rootLine treeText rowsText = true)
    (claims : ReplayTrueText tableText rootLine rowsText) (smax : ℝ) : ClassFree smax e := by
  obtain ⟨T, hT, hcovT⟩ := tableCovers_of_text hcov
  unfold tableRowsOK at hrows
  rw [hT] at hrows
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrows
  unfold replayOK classOK at h
  rw [hT] at h
  cases hr : parseQuery rootLine with
  | none => rw [hr] at h; simp at h
  | some root =>
    cases htr : parseTree treeText with
    | none => rw [hr, htr] at h; simp at h
    | some t =>
      cases hw : parseRows rowsText with
      | none => rw [hr, htr, hw] at h; simp at h
      | some rows =>
        rw [hr, htr, hw] at h
        simp only [Bool.and_eq_true] at h
        exact classFree_of_rows (rowsValid_of_rowsOK hrows.1) hrows.2 (hcovT smax e root h.1.1.1) h.1.1.2 h.1.2 h.2
          (claims T root rows hT hr hw)

/-! ## All the classes -/

/-- One class's files: its index in `classList`, its mask, root line, tree text and part file. -/
structure ClassData where
  index : ℕ
  mask : String
  root : String
  tree : String
  rows : String

def ClassData.entry (c : ClassData) : ClassEntry := classList.getD c.index (0, 0, none)

/-- Every class checked, and every class of `classList` among them or free otherwise. -/
theorem free_of_data (tableText certText : String) (data : List ClassData) (smax : ℝ)
    (hcov : tableCoverText tableText certText = true) (hrows : tableRowsOK tableText = true)
    (hall : data.all (fun c => replayOK tableText c.entry c.mask c.root c.tree c.rows) = true)
    (claims : ∀ c ∈ data, ReplayTrueText tableText c.root c.rows)
    (rest : ∀ i < 273, i ∉ data.map (·.index) → ClassFree smax (classList.getD i (0, 0, none))) :
    ∀ e ∈ classList, ClassFree smax e := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < 273 := classList_length ▸ hi
  have hget : classList.getD i (0, 0, none) = classList[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  by_cases hd : i ∈ data.map (·.index)
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
    rw [← hget]
    exact classFree_of_replayText hcov hrows (List.all_eq_true.1 hall c hc) (claims c hc) smax
  · rw [← hget]; exact rest i hi' hd

/-- **s(31) = 6 from the replay**, for classes with part files; the others free by any other means. -/
theorem s31_eq_six_of_replay (tableText certText : String) (data : List ClassData) (smax : ℝ) (smax_gt : 1 < smax)
    (hcov : tableCoverText tableText certText = true) (hrows : tableRowsOK tableText = true)
    (hall : data.all (fun c => replayOK tableText c.entry c.mask c.root c.tree c.rows) = true)
    (claims : ∀ c ∈ data, ReplayTrueText tableText c.root c.rows)
    (rest : ∀ i < 273, i ∉ data.map (·.index) → ClassFree smax (classList.getD i (0, 0, none))) :
    IsMinimumSide 31 6 :=
  s31_eq_six_of_classes smax smax_gt (free_of_data tableText certText data smax hcov hrows hall claims rest)

/-- The same once the classes given cover all of `classList`: the replay's rows are the one hypothesis. -/
theorem s31_eq_six_of_full_replay (tableText certText : String) (data : List ClassData)
    (hcov : tableCoverText tableText certText = true) (hrows : tableRowsOK tableText = true)
    (hall : data.all (fun c => replayOK tableText c.entry c.mask c.root c.tree c.rows) = true)
    (hcover : (List.range 273).all (fun i => decide (i ∈ data.map (·.index))) = true)
    (claims : ∀ c ∈ data, ReplayTrueText tableText c.root c.rows) : IsMinimumSide 31 6 :=
  s31_eq_six_of_replay tableText certText data (3000 / 2989) (by norm_num) hcov hrows hall claims fun i hi hd =>
    absurd (of_decide_eq_true (List.all_eq_true.1 hcover i (List.mem_range.2 hi))) hd

end S31Engine
