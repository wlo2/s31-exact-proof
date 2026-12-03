import S31Geom
import Mathlib.Analysis.Convex.Radon

/-!
# Part 8: separation (S31_ENGINE_SPEC.md §3.2, G4, G5, G5a, G5b; the two-square case of R4)

Written from the spec's mathematics, not from the engine's code. One lemma does the work of the separating-axis
theorem in every place the engine uses it:

* `meet_two` (from Helly's theorem in the plane): two finite families of convex sets, each with a common point. If
  every member of each family meets the common part of the other family, the two common parts meet.

Its uses:
* `convexQ_region` (G4): a polygon in convex position is the intersection of its edge half-planes;
* `meetQ_sound` (G5a): two polygons in convex position meet when no edge of either has the other polygon strictly
  outside it (the conflict test of R6, reason 2);
* `sumBan_sound` (G5b): a point inside every ban half-plane of `A` and `B` lies in `|A| ⊕ |B|` (the bans of R3);
* `sq_sep` (G5 for squares): two disjoint closed squares are strictly separated along a side normal of one of them
  (the arc-pair rule R4).
-/

namespace S31Engine

open Set

theorem finrank_plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

/-- **Meeting from Helly's theorem.** A finite family of convex sets in the plane, split by `p` into two sides. If
each side has a common point, and each member meets the common part of the other side, then all members meet: any
three members contain one or two of one side and the rest of the other. -/
theorem meet_of_helly {ι : Type*} (F : ι → Set (ℝ × ℝ)) (s : Finset ι) (p : ι → Prop) [DecidablePred p]
    (hF : ∀ i ∈ s, Convex ℝ (F i))
    (hA : ∃ x, ∀ i ∈ s, p i → x ∈ F i) (hB : ∃ x, ∀ i ∈ s, ¬ p i → x ∈ F i)
    (hAB : ∀ i ∈ s, p i → ∃ x ∈ F i, ∀ j ∈ s, ¬ p j → x ∈ F j)
    (hBA : ∀ i ∈ s, ¬ p i → ∃ x ∈ F i, ∀ j ∈ s, p j → x ∈ F j) :
    ∃ x, ∀ i ∈ s, x ∈ F i := by
  classical
  have key : (⋂ i ∈ s, F i).Nonempty := by
    refine Convex.helly_theorem' hF fun I hI hcard => ?_
    rw [finrank_plane] at hcard
    have hsplit := Finset.card_filter_add_card_filter_not (s := I) p
    by_cases hIB : ∀ i ∈ I, p i
    · obtain ⟨x, hx⟩ := hA
      exact ⟨x, mem_iInter₂.mpr fun i hi => hx i (hI hi) (hIB i hi)⟩
    by_cases hIA : ∀ i ∈ I, ¬ p i
    · obtain ⟨x, hx⟩ := hB
      exact ⟨x, mem_iInter₂.mpr fun i hi => hx i (hI hi) (hIA i hi)⟩
    push Not at hIB hIA
    obtain ⟨b, hbI, hb⟩ := hIB
    obtain ⟨a, haI, ha⟩ := hIA
    have c1 : 1 ≤ (I.filter p).card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haI, ha⟩⟩
    have c2 : 1 ≤ (I.filter fun i => ¬ p i).card := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbI, hb⟩⟩
    rcases (show (I.filter p).card = 1 ∨ (I.filter fun i => ¬ p i).card = 1 by omega) with h1 | h1
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1
      obtain ⟨x, hx0, hx⟩ := hAB a (hI haI) ha
      refine ⟨x, mem_iInter₂.mpr fun i hi => ?_⟩
      by_cases hpi : p i
      · have e1 : i ∈ I.filter p := Finset.mem_filter.mpr ⟨hi, hpi⟩
        have e2 : a ∈ I.filter p := Finset.mem_filter.mpr ⟨haI, ha⟩
        rw [hi0, Finset.mem_singleton] at e1 e2
        rw [e1, ← e2]; exact hx0
      · exact hx i (hI hi) hpi
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1
      obtain ⟨x, hx0, hx⟩ := hBA b (hI hbI) hb
      refine ⟨x, mem_iInter₂.mpr fun i hi => ?_⟩
      by_cases hpi : p i
      · exact hx i (hI hi) hpi
      · have e1 : i ∈ I.filter fun i => ¬ p i := Finset.mem_filter.mpr ⟨hi, hpi⟩
        have e2 : b ∈ I.filter fun i => ¬ p i := Finset.mem_filter.mpr ⟨hbI, hb⟩
        rw [hi0, Finset.mem_singleton] at e1 e2
        rw [e1, ← e2]; exact hx0
  obtain ⟨x, hx⟩ := key
  exact ⟨x, fun i hi => mem_iInter₂.mp hx i hi⟩

/-- **Two families.** The form of `meet_of_helly` used below: two lists of convex sets, `F` over `LA` and `G` over
`LB`. -/
theorem meet_two {α β : Type*} (F : α → Set (ℝ × ℝ)) (G : β → Set (ℝ × ℝ)) (LA : List α) (LB : List β)
    (hF : ∀ a ∈ LA, Convex ℝ (F a)) (hG : ∀ b ∈ LB, Convex ℝ (G b))
    (hA : ∃ x, ∀ a ∈ LA, x ∈ F a) (hB : ∃ x, ∀ b ∈ LB, x ∈ G b)
    (hAB : ∀ a ∈ LA, ∃ x ∈ F a, ∀ b ∈ LB, x ∈ G b) (hBA : ∀ b ∈ LB, ∃ x ∈ G b, ∀ a ∈ LA, x ∈ F a) :
    ∃ x, (∀ a ∈ LA, x ∈ F a) ∧ (∀ b ∈ LB, x ∈ G b) := by
  classical
  let H : α ⊕ β → Set (ℝ × ℝ) := Sum.elim F G
  let s : Finset (α ⊕ β) := (LA.map Sum.inl ++ LB.map Sum.inr).toFinset
  have ml : ∀ a, Sum.inl a ∈ s ↔ a ∈ LA := by intro a; simp [s]
  have mr : ∀ b, Sum.inr b ∈ s ↔ b ∈ LB := by intro b; simp [s]
  obtain ⟨x, hx⟩ := meet_of_helly H s (fun i => i.isLeft = true) (by
      rintro (a | b) hi
      · exact hF a ((ml a).mp hi)
      · exact hG b ((mr b).mp hi))
    (by
      obtain ⟨x, hx⟩ := hA
      refine ⟨x, ?_⟩
      rintro (a | b) hi hp
      · exact hx a ((ml a).mp hi)
      · simp at hp)
    (by
      obtain ⟨x, hx⟩ := hB
      refine ⟨x, ?_⟩
      rintro (a | b) hi hp
      · simp at hp
      · exact hx b ((mr b).mp hi))
    (by
      rintro (a | b) hi hp
      · obtain ⟨x, hxa, hxb⟩ := hAB a ((ml a).mp hi)
        refine ⟨x, hxa, ?_⟩
        rintro (a' | b') hj hpj
        · simp at hpj
        · exact hxb b' ((mr b').mp hj)
      · simp at hp)
    (by
      rintro (a | b) hi hp
      · simp at hp
      · obtain ⟨x, hxb, hxa⟩ := hBA b ((mr b).mp hi)
        refine ⟨x, hxb, ?_⟩
        rintro (a' | b') hj hpj
        · exact hxa a' ((ml a').mp hj)
        · simp at hpj)
  exact ⟨x, fun a ha => hx (Sum.inl a) ((ml a).mpr ha), fun b hb => hx (Sum.inr b) ((mr b).mpr hb)⟩

/-! ## Edges, and polygons in convex position -/

theorem pairsOf_map {α β : Type*} (f : α → β) :
    ∀ L : List α, pairsOf (L.map f) = (pairsOf L).map fun ab => (f ab.1, f ab.2)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
    have ih := pairsOf_map f (b :: rest)
    simp only [List.map_cons] at ih ⊢
    simp only [pairsOf, ih, List.map_cons]

theorem closedPairs_map {α β : Type*} (f : α → β) (L : List α) :
    closedPairs (L.map f) = (closedPairs L).map fun ab => (f ab.1, f ab.2) := by
  unfold closedPairs
  rw [← pairsOf_map, List.map_append, List.map_take]

/-- The half-plane on the left of the edge from `e.1` to `e.2`; its normal `(e.2.2 − e.1.2, e.1.1 − e.2.1)` points
out of a counter-clockwise polygon. -/
def edgeHP (e : (ℤ × ℤ) × (ℤ × ℤ)) : HP :=
  ⟨e.2.2 - e.1.2, e.1.1 - e.2.1, (e.2.2 - e.1.2) * e.1.1 + (e.1.1 - e.2.1) * e.1.2⟩

theorem edgeHP_holds (e : (ℤ × ℤ) × (ℤ × ℤ)) (y : ℝ × ℝ) :
    (edgeHP e).Holds y ↔ 0 ≤ crossR (iR e.1) (iR e.2) y := by
  simp only [HP.Holds, edgeHP, crossR, iR]; push_cast
  constructor <;> intro h <;> linarith

theorem convex_holds (h : HP) : Convex ℝ {y : ℝ × ℝ | h.Holds y} := by
  have : {y : ℝ × ℝ | h.Holds y} = {y | aff h.a h.b h.k y ≤ 0} := by
    ext y; exact h.holds_iff y
  rw [this]; exact convex_aff_le _ _ _

/-- A polygon in convex position: fan-ordered (Part 2's check), with every vertex on the inner side of every edge. -/
def convexQ (P : Poly) : Bool :=
  fanQ P.toQ && P.all fun v => (closedPairs P).all fun e => decide ((edgeHP e).ev v ≤ 0)

theorem convexQ_vertex {P : Poly} (h : convexQ P = true) {v : ℤ × ℤ} (hv : v ∈ P)
    {e : (ℤ × ℤ) × (ℤ × ℤ)} (he : e ∈ closedPairs P) : (edgeHP e).Holds (iR v) := by
  simp only [convexQ, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  rw [HP.holds_iff, aff_iR]
  exact_mod_cast h.2 v hv e he

theorem convexQ_ne_nil {P : Poly} (h : convexQ P = true) : P ≠ [] := by
  rintro rfl; simp [convexQ, Poly.toQ, fanQ] at h

/-- **G4.** A polygon in convex position is the intersection of its edge half-planes. -/
theorem convexQ_region {P : Poly} (h : convexQ P = true) {x : ℝ × ℝ} :
    x ∈ P.region ↔ ∀ e ∈ closedPairs P, (edgeHP e).Holds x := by
  constructor
  · intro hx e he
    have hsub : P.pts ⊆ {y | (edgeHP e).Holds y} := by
      rintro _ ⟨v, hv, rfl⟩; exact convexQ_vertex h hv he
    exact convexHull_min hsub (convex_holds _) hx
  · intro he
    have hf : fanQ P.toQ = true := by
      simp only [convexQ, Bool.and_eq_true] at h; exact h.1
    refine regionOfEdges hf fun ab hab => ?_
    rw [Poly.toQ, closedPairs_map, List.mem_map] at hab
    obtain ⟨e, heP, rfl⟩ := hab
    rw [toR_intQ, toR_intQ, ← edgeHP_holds]
    exact he e heP

/-! ## G5a: when two polygons meet -/

/-- The conflict test of R6, reason 2: both polygons in convex position, and no edge of either has every vertex of
the other strictly outside it. -/
def meetQ (A B : Poly) : Bool :=
  convexQ A && convexQ B &&
    (closedPairs A).all (fun e => B.any fun v => decide ((edgeHP e).ev v ≤ 0)) &&
    (closedPairs B).all (fun e => A.any fun v => decide ((edgeHP e).ev v ≤ 0))

/-- **G5a, sound.** -/
theorem meetQ_sound {A B : Poly} (h : meetQ A B = true) : ∃ x, x ∈ A.region ∧ x ∈ B.region := by
  simp only [meetQ, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hA, hB⟩, hAB⟩, hBA⟩ := h
  have hv : ∀ {P : Poly} {v e}, v ∈ P → (edgeHP e).ev v ≤ 0 → (edgeHP e).Holds (iR v) := by
    intro P v e _ hle; rw [HP.holds_iff, aff_iR]; exact_mod_cast hle
  obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ (convexQ_ne_nil hA)
  obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ (convexQ_ne_nil hB)
  obtain ⟨x, hxA, hxB⟩ := meet_two (fun e => {y | (edgeHP e).Holds y}) (fun e => {y | (edgeHP e).Holds y})
    (closedPairs A) (closedPairs B) (fun e _ => convex_holds _) (fun e _ => convex_holds _)
    ⟨iR a0, fun e he => convexQ_vertex hA ha0 he⟩ ⟨iR b0, fun e he => convexQ_vertex hB hb0 he⟩
    (fun e he => by
      obtain ⟨v, hvB, hle⟩ := hAB e he
      exact ⟨iR v, hv (P := B) hvB hle, fun f hf => convexQ_vertex hB hvB hf⟩)
    (fun e he => by
      obtain ⟨v, hvA, hle⟩ := hBA e he
      exact ⟨iR v, hv (P := A) hvA hle, fun f hf => convexQ_vertex hA hvA hf⟩)
  exact ⟨x, (convexQ_region hA).mpr hxA, (convexQ_region hB).mpr hxB⟩

/-! ## G5b: the ban half-planes of a Minkowski sum -/

theorem maxDot_some {P : Poly} (hP : P ≠ []) (n : ℤ × ℤ) : ∃ m, maxDot P n = some m := by
  match P, hP with
  | v :: rest, _ => exact ⟨_, rfl⟩

/-- An edge half-plane of one polygon, moved out by the other polygon's greatest value along its normal. -/
def banEdge (B : Poly) (e : (ℤ × ℤ) × (ℤ × ℤ)) : HP :=
  ⟨(edgeHP e).a, (edgeHP e).b, (edgeHP e).k + (maxDot B ((edgeHP e).a, (edgeHP e).b)).getD 0⟩

/-- The ban half-planes of `|A| ⊕ |B|` (R3): every edge normal `ν` of either polygon, with the offset of its own edge
plus the other polygon's greatest `ν·v`. -/
def sumBan (A B : Poly) : List HP := (closedPairs A).map (banEdge B) ++ (closedPairs B).map (banEdge A)

theorem banEdge_holds {B : Poly} (hB : B ≠ []) {e : (ℤ × ℤ) × (ℤ × ℤ)} {x : ℝ × ℝ} (hx : (banEdge B e).Holds x) :
    ∃ v ∈ B, (edgeHP e).Holds (x - iR v) := by
  obtain ⟨m, hm⟩ := maxDot_some hB ((edgeHP e).a, (edgeHP e).b)
  obtain ⟨v, hv, hvm⟩ := (maxDot_spec hm).2
  refine ⟨v, hv, ?_⟩
  simp only [banEdge, hm, Option.getD_some, HP.Holds] at hx
  simp only [HP.Holds, Prod.fst_sub, Prod.snd_sub, iR]
  have e1 : ((dotI ((edgeHP e).a, (edgeHP e).b) v : ℤ) : ℝ) = (m : ℝ) := by exact_mod_cast hvm
  simp only [dotI] at e1
  push_cast at hx e1
  linarith

/-- **G5b, sound.** For polygons in convex position, a point inside every ban half-plane of `A` and `B` is the sum of
a point of `|A|` and a point of `|B|`. -/
theorem sumBan_sound {A B : Poly} (hA : convexQ A = true) (hB : convexQ B = true) {x : ℝ × ℝ}
    (hx : ∀ η ∈ sumBan A B, η.Holds x) : ∃ y ∈ A.region, x - y ∈ B.region := by
  have hconv : ∀ f : (ℤ × ℤ) × (ℤ × ℤ), Convex ℝ {y : ℝ × ℝ | (edgeHP f).Holds (x - y)} := by
    intro f
    have : {y : ℝ × ℝ | (edgeHP f).Holds (x - y)} =
        {y | aff (-((edgeHP f).a : ℝ)) (-((edgeHP f).b : ℝ))
          ((edgeHP f).k - ((edgeHP f).a * x.1 + (edgeHP f).b * x.2)) y ≤ 0} := by
      ext y
      simp only [mem_ofPred_eq, HP.Holds, aff, Prod.fst_sub, Prod.snd_sub]
      constructor <;> intro h <;> linarith
    rw [this]; exact convex_aff_le _ _ _
  obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ (convexQ_ne_nil hA)
  obtain ⟨b0, hb0⟩ := List.exists_mem_of_ne_nil _ (convexQ_ne_nil hB)
  obtain ⟨y, hyA, hyB⟩ := meet_two (fun e => {y | (edgeHP e).Holds y}) (fun f => {y | (edgeHP f).Holds (x - y)})
    (closedPairs A) (closedPairs B) (fun e _ => convex_holds _) (fun f _ => hconv f)
    ⟨iR a0, fun e he => convexQ_vertex hA ha0 he⟩
    ⟨x - iR b0, fun f hf => by
      simp only [mem_ofPred_eq, sub_sub_cancel]; exact convexQ_vertex hB hb0 hf⟩
    (fun e he => by
      obtain ⟨v, hvB, hv⟩ := banEdge_holds (convexQ_ne_nil hB)
        (hx _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
      refine ⟨x - iR v, hv, fun f hf => ?_⟩
      simp only [mem_ofPred_eq, sub_sub_cancel]; exact convexQ_vertex hB hvB hf)
    (fun f hf => by
      obtain ⟨v, hvA, hv⟩ := banEdge_holds (convexQ_ne_nil hA)
        (hx _ (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, rfl⟩)))
      exact ⟨iR v, hv, fun e he => convexQ_vertex hA hvA he⟩)
  exact ⟨y, (convexQ_region hA).mpr hyA, (convexQ_region hB).mpr hyB⟩

/-! ## Squares: translation and symmetry -/

theorem mem_Sq_shift {D : ℝ} {p x : ℝ × ℝ} {c s : ℝ} : x ∈ Sq D p c s ↔ x - p ∈ Sq D 0 c s := by
  simp only [Sq, mem_ofPred_eq, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, sub_zero]

theorem Sq_neg {D : ℝ} {c s : ℝ} {y : ℝ × ℝ} (h : y ∈ Sq D 0 c s) : -y ∈ Sq D 0 c s := by
  simp only [Sq, mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero, sub_zero] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [← abs_neg]; convert h1 using 2; ring
  · rw [← abs_neg]; convert h2 using 2; ring

/-! ## G5 for two closed squares -/

/-- The four side normals of the frame `(c, s)`. -/
def sqSides (c s : ℝ) : List (ℝ × ℝ) := [(c, s), (-s, c), (-c, -s), (s, -c)]

/-- The side half-plane of the square with centre `p` and side normal `u`. -/
def halfSq (D : ℝ) (p u : ℝ × ℝ) : Set (ℝ × ℝ) := {x | u.1 * (x.1 - p.1) + u.2 * (x.2 - p.2) ≤ D / 2}

theorem convex_halfSq (D : ℝ) (p u : ℝ × ℝ) : Convex ℝ (halfSq D p u) := by
  have : halfSq D p u = {x | aff u.1 u.2 (D / 2 + (u.1 * p.1 + u.2 * p.2)) x ≤ 0} := by
    ext x; simp only [halfSq, aff, mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [this]; exact convex_aff_le _ _ _

/-- A closed square is the intersection of its four side half-planes. -/
theorem mem_Sq_iff {D : ℝ} {p : ℝ × ℝ} {c s : ℝ} {x : ℝ × ℝ} :
    x ∈ Sq D p c s ↔ ∀ u ∈ sqSides c s, x ∈ halfSq D p u := by
  simp only [Sq, sqSides, halfSq, mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem centre_mem_Sq {D : ℝ} (hD : 0 ≤ D) (p : ℝ × ℝ) (c s : ℝ) : p ∈ Sq D p c s := by
  simp only [Sq, mem_ofPred_eq, sub_self, zero_mul, add_zero, neg_zero, abs_zero]
  constructor <;> linarith

/-- **G5 for squares.** Two disjoint closed squares are strictly separated along a side normal of one of them: the
other square lies strictly beyond that side. -/
theorem sq_sep {D : ℝ} (hD : 0 ≤ D) {p p' : ℝ × ℝ} {c s c' s' : ℝ} (h : Disjoint (Sq D p c s) (Sq D p' c' s')) :
    (∃ u ∈ sqSides c s, ∀ y ∈ Sq D p' c' s', D / 2 < u.1 * (y.1 - p.1) + u.2 * (y.2 - p.2)) ∨
    (∃ u ∈ sqSides c' s', ∀ y ∈ Sq D p c s, D / 2 < u.1 * (y.1 - p'.1) + u.2 * (y.2 - p'.2)) := by
  by_contra hn
  push Not at hn
  obtain ⟨n1, n2⟩ := hn
  obtain ⟨x, hx1, hx2⟩ := meet_two (halfSq D p) (halfSq D p') (sqSides c s) (sqSides c' s')
    (fun u _ => convex_halfSq D p u) (fun u _ => convex_halfSq D p' u)
    ⟨p, mem_Sq_iff.mp (centre_mem_Sq hD p c s)⟩ ⟨p', mem_Sq_iff.mp (centre_mem_Sq hD p' c' s')⟩
    (fun u hu => by
      obtain ⟨y, hy, hle⟩ := n1 u hu
      exact ⟨y, hle, mem_Sq_iff.mp hy⟩)
    (fun u hu => by
      obtain ⟨y, hy, hle⟩ := n2 u hu
      exact ⟨y, hle, mem_Sq_iff.mp hy⟩)
  exact Set.disjoint_left.mp h (mem_Sq_iff.mpr hx1) (mem_Sq_iff.mpr hx2)

end S31Engine
