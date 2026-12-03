import S31Init

/-!
# A class tree refutes its class (Part 3)

Part 3 of the trusted-engine variant (`S31_LEAN_PLAN.md` §10). Part 2 places every configuration that satisfies
`ClassFree`'s hypotheses at the class's root query (`TableCovers`). This file walks it down the class's tree to a
leaf. So if every leaf's query is infeasible, the class is free.

**The tree**, as `n31b.py` stores it (`tree_leaves`, which the replay walks):
* a node `{"cut": [tile, axis, v], "children": [lo, hi]}` with `axis ∈ {0, 2, 4}`: the child `lo` gets the cut
  `(tile, axis, v)` (centre `x ≤ v`, centre `y ≤ v`, base bin `< v`), the child `hi` gets `(tile, axis + 1, v)`
  (`x ≥ v`, `y ≥ v`, bin `≥ v`). All three are closed, so the two children cover their parent (`Feasible.split`);
* a leaf `{"end": [b, settings, mode]}`, refuted by the engine (`EngineClaim`), or `{"guard": [b, settings, axis,
  tiles]}`, refuted by the band guard from the engine's printed boxes (Parts 4 and 5);
* the class's mirror cut, when it has one, starts every path. That is the root query's path, which `rootOK` checks.

The leaves' paths here are those of `tree_leaves`, in its order: the text test in `part3/` compares this file's
rendering of every leaf's query with `n31b.input_line` for every leaf of the classes it covers.

**Tables.** Every leaf must run on the table the root is covered by (`CTree.ok` checks the bin count). On the trees
merged so far (137 classes, `runs/replay/cases.json`), every leaf uses the 64-bin table and settings `24 2 64 8`; a
tree that mixes tables is rejected rather than read.

Nothing here is used by `build.sh`, `check.py` or the receipt yet.
-/

namespace S31Engine

open S31Classes

/-! ## Trees -/

/-- A leaf of a class tree: an engine leaf (`end`) or a band-guard leaf (`guard`), each with the bin count of the
table it runs on and the engine settings `nr f l fr`. -/
inductive Leaf where
  | engine (b : ℕ) (settings : List ℕ) (mode : ℕ)
  | guard (b : ℕ) (settings : List ℕ) (axis : ℕ) (tiles : List ℕ)
deriving Repr, DecidableEq, Inhabited

def Leaf.bins : Leaf → ℕ
  | engine b _ _ => b
  | guard b _ _ _ => b

def Leaf.settings : Leaf → List ℕ
  | engine _ s _ => s
  | guard _ s _ _ => s

def Leaf.isEngine : Leaf → Bool
  | engine .. => true
  | guard .. => false

/-- A class tree: leaves, and cut nodes `(tile, axis, v)` with the `≤`/`<` child first. -/
inductive CTree where
  | leaf (l : Leaf)
  | node (tile axis : ℕ) (v : ℤ) (lo hi : CTree)
deriving Repr, Inhabited

/-- The leaves of a tree with their full paths, starting from path `p` at the root (`tree_leaves`' order). -/
def CTree.leaves : CTree → List Cut → List (Leaf × List Cut)
  | leaf l, p => [(l, p)]
  | node tile axis v lo hi, p => lo.leaves (p ++ [⟨tile, axis, v⟩]) ++ hi.leaves (p ++ [⟨tile, axis + 1, v⟩])

/-- The tree's shape: every cut is a coordinate or bin cut (axis 0, 2 or 4), every leaf runs on `B` bins. -/
def CTree.ok (B : ℕ) : CTree → Bool
  | leaf l => l.bins == B
  | node _ axis _ lo hi => (axis == 0 || axis == 2 || axis == 4) && lo.ok B && hi.ok B

def CTree.size : CTree → ℕ
  | leaf _ => 1
  | node _ _ _ lo hi => lo.size + hi.size + 1

/-- The query of a leaf: the leaf's settings, the root's owned tiles, and the leaf's full path. -/
def leafQuery (root : Query) (l : Leaf) (p : List Cut) : Query := ⟨l.settings, root.owners, p⟩

/-! ## The walk -/

/-- `Feasible` depends on the owned tiles and the path only. -/
theorem feasible_congr {T : Table} {q q' : Query} (ho : q.owners = q'.owners) (hp : q.path = q'.path) :
    Feasible T q ↔ Feasible T q' := by
  unfold Feasible Placement.Fits
  rw [ho, hp]

/-- A feasible placement at a node reaches a leaf below it, still feasible there. -/
theorem CTree.reach {T : Table} {q : Query} :
    ∀ (t : CTree) (p : List Cut), t.ok T.B = true → Feasible T { q with path := p } →
      ∃ x ∈ t.leaves p, Feasible T { q with path := x.2 }
  | leaf l, p, _, h => ⟨(l, p), List.mem_singleton.2 rfl, h⟩
  | node tile axis v lo hi, p, hok, h => by
    simp only [CTree.ok, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hax, hlo⟩, hhi⟩ := hok
    obtain ⟨a, ha, rfl⟩ : ∃ a, a < 3 ∧ axis = 2 * a := by
      rcases hax with (h0 | h2) | h4
      · exact ⟨0, by norm_num, h0⟩
      · exact ⟨1, by norm_num, h2⟩
      · exact ⟨2, by norm_num, h4⟩
    rcases Feasible.split h tile v ha with h' | h'
    · obtain ⟨x, hx, hf⟩ := CTree.reach lo _ hlo h'
      exact ⟨x, List.mem_append_left _ hx, hf⟩
    · obtain ⟨x, hx, hf⟩ := CTree.reach hi _ hhi h'
      exact ⟨x, List.mem_append_right _ hx, hf⟩

/-! ## From a tree to `ClassFree` -/

/-- **Part 3.** A tree of the right shape whose every leaf query is infeasible refutes the class whose root it
starts from. -/
theorem classFree_of_tree {T : Table} {smax : ℝ} {e : ClassEntry} {root : Query} {t : CTree}
    (cover : TableCovers T smax e root) (ht : t.ok T.B = true)
    (leaves : ∀ x ∈ t.leaves root.path, ¬ Feasible T (leafQuery root x.1 x.2)) : ClassFree smax e := by
  refine (classFree_iff smax e).2 fun σ cx cy c s h => ?_
  have h0 : Feasible T { root with path := root.path } := cover σ cx cy c s h
  obtain ⟨x, hx, hf⟩ := CTree.reach t root.path ht h0
  exact leaves x hx ((feasible_congr rfl rfl).1 hf)

/-- The same, with the two kinds of leaf apart: engine leaves by the trusted claim (on valid rows), guard leaves by
their own refutation (Parts 4 and 5). -/
theorem classFree_of_claims {T : Table} {smax : ℝ} {e : ClassEntry} {root : Query} {t : CTree}
    (rows : RowsValid T) (cover : TableCovers T smax e root) (ht : t.ok T.B = true)
    (eng : ∀ x ∈ t.leaves root.path, x.1.isEngine = true → EngineClaim T (leafQuery root x.1 x.2))
    (grd : ∀ x ∈ t.leaves root.path, x.1.isEngine = false → ¬ Feasible T (leafQuery root x.1 x.2)) :
    ClassFree smax e := by
  refine classFree_of_tree cover ht fun x hx => ?_
  cases hk : x.1.isEngine
  · exact grd x hx hk
  · exact eng x hx hk rows

/-! ## Reading a tree

A tree text is a preorder list of integers: `0 tile axis v lo hi` for a node, `1 b n s₁ … sₙ mode` for an engine
leaf, `2 b n s₁ … sₙ axis m t₁ … tₘ` for a guard leaf (`part3/export.py` writes it from n31b's JSON). -/

def Reader.nats : Reader (List ℕ) := do
  let n ← Reader.nat
  (List.range n).mapM fun _ => Reader.nat

def Reader.leaf (tag : ℤ) : Reader Leaf := do
  if tag = 1 then
    let b ← Reader.nat
    let s ← Reader.nats
    let m ← Reader.nat
    pure (Leaf.engine b s m)
  else if tag = 2 then
    let b ← Reader.nat
    let s ← Reader.nats
    let a ← Reader.nat
    let ts ← Reader.nats
    pure (Leaf.guard b s a ts)
  else failure

instance : Inhabited (Reader CTree) := ⟨failure⟩

partial def Reader.tree : Reader CTree := do
  let tag ← Reader.int
  if tag = 0 then
    let tile ← Reader.nat
    let axis ← Reader.nat
    let v ← Reader.int
    let lo ← Reader.tree
    let hi ← Reader.tree
    pure (CTree.node tile axis v lo hi)
  else
    pure (CTree.leaf (← Reader.leaf tag))

/-- A tree text, with nothing after the tree. -/
def parseTree (text : String) : Option CTree := do
  let xs ← ints text
  let (t, rest) ← Reader.tree.run xs
  if rest.isEmpty then some t else none

/-! ## A class, from its files -/

/-- The checks for one class: its root line passes `rootOK` on the table, and its tree has the right shape. -/
def classTreeOK (tableText : String) (e : ClassEntry) (rootLine treeText : String) : Bool :=
  match parseTable tableText, parseQuery rootLine, parseTree treeText with
  | some T, some root, some t => rootOK T e root && t.ok T.B
  | _, _, _ => false

/-- What a class's files give: the table, root query and tree they denote, and `ClassFree` once every leaf query of
the tree is infeasible on the table. -/
def FreeFromLeaves (tableText rootLine treeText : String) (e : ClassEntry) : Prop :=
  ∃ T root t, parseTable tableText = some T ∧ parseQuery rootLine = some root ∧ parseTree treeText = some t ∧
    ∀ smax : ℝ, (∀ x ∈ t.leaves root.path, ¬ Feasible T (leafQuery root x.1 x.2)) → ClassFree smax e

/-- **Part 3, for files.** A table whose cover checks (Part 2), a class whose root line and tree pass `classTreeOK`:
then the class is free as soon as every leaf query of the tree is infeasible on the table. -/
theorem classFree_of_text {tableText certText rootLine treeText : String} {e : ClassEntry}
    (hcov : tableCoverText tableText certText = true) (h : classTreeOK tableText e rootLine treeText = true) :
    FreeFromLeaves tableText rootLine treeText e := by
  unfold FreeFromLeaves
  obtain ⟨T, hT, hcovT⟩ := tableCovers_of_text hcov
  unfold classTreeOK at h
  rw [hT] at h
  cases hr : parseQuery rootLine with
  | none => rw [hr] at h; simp at h
  | some root =>
    cases htr : parseTree treeText with
    | none => rw [hr, htr] at h; simp at h
    | some t =>
      rw [hr, htr] at h
      simp only [Bool.and_eq_true] at h
      exact ⟨T, root, t, hT, rfl, rfl, fun smax hl => classFree_of_tree (hcovT smax e root h.1) h.2 hl⟩

/-! ## Rendering leaves (for the text test)

`Query.line` writes a query as `n31b.input_line` does: the settings, the number of owned tiles, the tiles, then each
cut's three numbers, separated by single spaces. `leafText` puts the leaf's kind in front. -/

def Query.line (q : Query) : String :=
  " ".intercalate ((q.settings.map toString) ++ [toString q.owners.length] ++ (q.owners.map toString) ++
    (q.path.flatMap fun c => [toString c.tile, toString c.code, toString c.v]))

def leafText (root : Query) (x : Leaf × List Cut) : String :=
  let q := leafQuery root x.1 x.2
  match x.1 with
  | .engine b _ m => s!"E {b} {m} {q.line}"
  | .guard b _ a ts => s!"G {b} {a} {" ".intercalate (ts.map toString)} {q.line}"

/-- Every leaf of the tree, one line each, in `tree_leaves`' order. -/
def leavesText (root : Query) (t : CTree) : String :=
  String.join ((t.leaves root.path).map fun x => leafText root x ++ "\n")

end S31Engine
