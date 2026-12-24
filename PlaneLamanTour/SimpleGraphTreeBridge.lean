/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour.LaminarTree

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Bridge from `SimpleGraph.IsTree` to Laminar Split Systems -/

section TreeBridge

variable {n : ℕ} [NeZero n]
variable {W : Type} [Fintype W] [DecidableEq W]
variable {G : SimpleGraph W} [DecidableRel G.Adj]

/-- The unique simple path between `u` and `v` in a tree `G`. -/
noncomputable def treePath (hTree : G.IsTree) (u v : W) : G.Walk u v :=
  (hTree.existsUnique_path u v).choose

lemma treePath_isPath (hTree : G.IsTree) (u v : W) : (treePath hTree u v).IsPath :=
  (hTree.existsUnique_path u v).choose_spec.1

lemma treePath_unique (hTree : G.IsTree) {u v : W} {p : G.Walk u v} (hp : p.IsPath) :
    p = treePath hTree u v :=
  (hTree.existsUnique_path u v).choose_spec.2 p hp

lemma treePath_self (hTree : G.IsTree) (u : W) : treePath hTree u u = .nil :=
  (treePath_unique hTree SimpleGraph.Walk.IsPath.nil).symm

/-- Helper: `q.support.head?` is always the starting vertex of `q`. -/
lemma walk_head?_support {a b : W} (q : G.Walk a b) : q.support.head? = some a := by
  cases q <;> rfl

/-- Helper: any walk between distinct vertices starts with a `cons` step. -/
lemma walk_eq_cons_of_ne {a b : W} (q : G.Walk a b) (hne : a ≠ b) :
    ∃ w : W, ∃ h : G.Adj a w, ∃ q' : G.Walk w b, q = .cons h q' := by
  cases q with
  | nil => exact absurd rfl hne
  | cons h q' => exact ⟨_, h, q', rfl⟩

/-- Helper: length of `takeUntil` plus `dropUntil` equals walk length. -/
lemma length_takeUntil_add_dropUntil {a b : W} (q : G.Walk a b) {x : W} (hx : x ∈ q.support) :
    (q.takeUntil x hx).length + (q.dropUntil x hx).length = q.length := by
  rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec q hx]

lemma mem_support_takeUntil_of_length_le {a b : W} (q : G.Walk a b) (x y : W)
    (hx : x ∈ q.support) (hy : y ∈ q.support)
    (hle : (q.takeUntil x hx).length ≤ (q.takeUntil y hy).length) :
    x ∈ (q.takeUntil y hy).support := by
  induction q with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx hy
    subst hx; subst hy; simp
  | @cons a w b haw q' ih =>
    by_cases hxa : a = x
    · subst hxa; exact SimpleGraph.Walk.start_mem_support _
    · by_cases hya : a = y
      · subst hya
        have h1 : ((SimpleGraph.Walk.cons haw q').takeUntil a hy).length = 0 := by
          simp [SimpleGraph.Walk.takeUntil]
        have h2 : 0 < ((SimpleGraph.Walk.cons haw q').takeUntil x hx).length := by
          simp [SimpleGraph.Walk.takeUntil, hxa]
        omega
      · have hx' : x ∈ q'.support := (List.mem_cons.mp hx).resolve_left (Ne.symm hxa)
        have hy' : y ∈ q'.support := (List.mem_cons.mp hy).resolve_left (Ne.symm hya)
        have hle' : (q'.takeUntil x hx').length ≤ (q'.takeUntil y hy').length := by
          simp only [SimpleGraph.Walk.takeUntil, hxa, hya, ↓reduceDIte,
            SimpleGraph.Walk.length_cons] at hle
          omega
        simp only [SimpleGraph.Walk.takeUntil, hya, ↓reduceDIte, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem a (ih hx' hy' hle')

/-- Predicate: `x` lies on the far side of edge `te` relative to root `r`. -/
abbrev edgeSide (hTree : G.IsTree) (r : W) (te : Sym2 W) (x : W) : Prop :=
  te ∈ (treePath hTree r x).edges

/-- Key tree-cut step lemma: if `G.Adj u v`, then `edgeSide r te` flips across `(u, v)`
precisely when `s(u, v) = te`. -/
lemma edgeSide_adj_iff (hTree : G.IsTree) (r : W) (te : Sym2 W) {u v : W} (h : G.Adj u v) :
    (edgeSide hTree r te u ≠ edgeSide hTree r te v) ↔ s(u, v) = te := by
  -- Helper when v ∉ (treePath r u).support
  have hstep : ∀ {a b : W} (hab : G.Adj a b),
      b ∉ (treePath hTree r a).support →
      ((edgeSide hTree r te a ≠ edgeSide hTree r te b) ↔ s(a, b) = te) := by
    intro a b hab hb
    let p := treePath hTree r a
    have hp : p.IsPath := treePath_isPath hTree r a
    have hpq : (p.append (.cons hab .nil)).IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have hsup : (p.append (.cons hab .nil)).support = p.support ++ [b] := by
        simp [SimpleGraph.Walk.support_append]
      rw [hsup, List.nodup_append]
      refine ⟨hp.support_nodup, List.nodup_singleton b, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton.mp hy] at hxy
      exact hb (hxy ▸ hx)
    have hpath_b : treePath hTree r b = p.append (.cons hab .nil) :=
      (treePath_unique hTree hpq).symm
    have hedges_b : (treePath hTree r b).edges = p.edges ++ [s(a, b)] := by
      rw [hpath_b, SimpleGraph.Walk.edges_append]; rfl
    have hnot_in_p : s(a, b) ∉ p.edges := by
      intro hmem
      have hsub := SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem
      have hb_in : b ∈ p.support := by
        have hmem' : s(b, a) ∈ p.edges := by rwa [Sym2.eq_swap]
        exact SimpleGraph.Walk.fst_mem_support_of_mem_edges p hmem'
      exact hb hb_in
    simp only [edgeSide, hedges_b, List.mem_append, List.mem_singleton, p]
    by_cases hte : s(a, b) = te
    · subst hte
      simp [p, hnot_in_p]
    · have hte' : te ≠ s(a, b) := Ne.symm hte
      simp [hte, hte']
  by_cases hv : v ∈ (treePath hTree r u).support
  · -- Then treePath r v = (treePath r u).takeUntil v hv has strictly shorter length,
    -- so u ∉ (treePath r v).support!
    have hu_not : u ∉ (treePath hTree r v).support := by
      intro hu
      have h1 : (treePath hTree r v) = (treePath hTree r u).takeUntil v hv :=
        (treePath_unique hTree ((treePath_isPath hTree r u).takeUntil hv)).symm
      have h2 : (treePath hTree r u) = (treePath hTree r v).takeUntil u hu :=
        (treePath_unique hTree ((treePath_isPath hTree r v).takeUntil hu)).symm
      have hl1 : (treePath hTree r v).length < (treePath hTree r u).length := by
        rw [h1]
        have hlen := length_takeUntil_add_dropUntil (treePath hTree r u) hv
        have hdrop_pos : 0 < ((treePath hTree r u).dropUntil v hv).length := by
          obtain ⟨_, _, _, hdeq⟩ := walk_eq_cons_of_ne ((treePath hTree r u).dropUntil v hv) (G.ne_of_adj h).symm
          rw [hdeq]; simp
        omega
      have hl2 : (treePath hTree r u).length ≤ (treePath hTree r v).length := by
        rw [h2]
        exact SimpleGraph.Walk.length_takeUntil_le_length (treePath hTree r v) hu
      omega
    have hrev := hstep h.symm hu_not
    rw [Sym2.eq_swap] at hrev
    rw [ne_comm]; exact hrev
  · exact hstep h hv

/-- In a tree `G`, an edge `te` lies on the unique path from `x` to `y` iff `x` and `y` lie on
opposite sides of `te` relative to root `r`. -/
lemma mem_treePath_edges_iff_edgeSide_ne (hTree : G.IsTree) (r : W) (te : Sym2 W) (x y : W) :
    te ∈ (treePath hTree x y).edges ↔ (edgeSide hTree r te x ≠ edgeSide hTree r te y) := by
  have hwalk : ∀ {a b : W} (p : G.Walk a b), p.IsPath →
      (te ∈ p.edges ↔ (edgeSide hTree r te a ≠ edgeSide hTree r te b)) := by
    intro a b p
    induction p with
    | nil =>
      intro _
      simp
    | @cons a u b hau q ih =>
      intro hp
      have hq : q.IsPath := hp.of_cons
      have ha_not : a ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
      have hnot_in_q : s(a, u) ∉ q.edges := fun hmem =>
        ha_not (SimpleGraph.Walk.fst_mem_support_of_mem_edges q hmem)
      have hih := ih hq
      have hstep := edgeSide_adj_iff hTree r te hau
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons]
      by_cases hte : te = s(a, u)
      · subst hte
        have hneq : edgeSide hTree r s(a, u) a ≠ edgeSide hTree r s(a, u) u := hstep.mpr rfl
        have heq_ub : edgeSide hTree r s(a, u) u = edgeSide hTree r s(a, u) b := by
          by_contra hne
          exact hnot_in_q (hih.mpr hne)
        rw [← heq_ub]
        exact ⟨fun _ => hneq, fun _ => Or.inl rfl⟩
      · have heq_au : edgeSide hTree r te a = edgeSide hTree r te u := by
          by_contra hne
          exact hte (hstep.mp hne).symm
        simp [hte, heq_au, hih]
  exact hwalk (treePath hTree x y) (treePath_isPath hTree x y)

/-- Helper: in a tree `G` whose vertices all have degree `1` or at least `2`, given `G.Adj u v`,
there exists a vertex `z` of degree `1` whose simple path from `v` does not contain `u`. -/
lemma exists_deg_one_away_from (hTree : G.IsTree) {u v : W} (huv : G.Adj u v)
    (hdeg_ge : ∀ x : W, G.degree x = 1 ∨ 2 ≤ G.degree x) :
    ∃ z : W, G.degree z = 1 ∧ u ∉ (treePath hTree v z).support := by
  -- Maximize (treePath u z).length over vertices z with u ∉ (treePath v z).support
  let S : Finset W := Finset.univ.filter fun z => u ∉ (treePath hTree v z).support
  have hvS : v ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, treePath_self,
      SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact G.ne_of_adj huv
  obtain ⟨z, hzS, hzmax⟩ :=
    Finset.exists_max_image S (fun z => (treePath hTree v z).length) ⟨v, hvS⟩
  have hu_not_z : u ∉ (treePath hTree v z).support := (Finset.mem_filter.mp hzS).2
  refine ⟨z, ?_, hu_not_z⟩
  rcases hdeg_ge z with h1 | h2
  · exact h1
  · exfalso
    -- Since deg z ≥ 2, z has a neighbor y not equal to its predecessor on the path from u to z!
    let p := SimpleGraph.Walk.cons huv (treePath hTree v z)
    have hp : p.IsPath := SimpleGraph.Walk.IsPath.cons (treePath_isPath hTree v z) hu_not_z
    -- The penultimate vertex of p (just before z) is adjacent to z; since deg z ≥ 2,
    -- there exists y ∈ G.neighborFinset z with y ≠ penultimate(p).
    have hcard_nb : 2 ≤ (G.neighborFinset z).card := by
      rwa [← SimpleGraph.card_neighborFinset_eq_degree] at h2
    -- Every neighbor y of z must lie in p.support; wait: if y ∉ p.support,
    -- appending z → y extends (treePath v z) strictly while avoiding u!
    -- How many neighbors of z can lie in p.support? At most ONE! (In a tree, if z has 2
    -- neighbors in p.support, taking paths inside p forms a cycle!)
    have hnb_in_p : ∀ y ∈ G.neighborFinset z, y ∈ p.support := by
      intro y hy
      by_contra hyp
      have hzy : G.Adj z y := (SimpleGraph.mem_neighborFinset G z y).mp hy
      have hy_not_vz : y ∉ (treePath hTree v z).support := fun h =>
        hyp (List.mem_cons_of_mem u h)
      have hpy : ((treePath hTree v z).append (.cons hzy .nil)).IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hsup : ((treePath hTree v z).append (.cons hzy .nil)).support =
            (treePath hTree v z).support ++ [y] := by
          simp [SimpleGraph.Walk.support_append]
        rw [hsup, List.nodup_append]
        refine ⟨(treePath_isPath hTree v z).support_nodup, List.nodup_singleton y, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton.mp hb] at hab
        exact hy_not_vz (hab ▸ ha)
      have hpath_y : treePath hTree v y = (treePath hTree v z).append (.cons hzy .nil) :=
        (treePath_unique hTree hpy).symm
      have hu_not_y : u ∉ (treePath hTree v y).support := by
        rw [hpath_y]
        have hsup : ((treePath hTree v z).append (.cons hzy .nil)).support =
            (treePath hTree v z).support ++ [y] := by
          simp [SimpleGraph.Walk.support_append]
        rw [hsup, List.mem_append, List.mem_singleton]
        rintro (hu' | rfl)
        · exact hu_not_z hu'
        · exact hyp (List.mem_cons_self ..)
      have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hu_not_y⟩
      have hle := hzmax y hyS
      rw [hpath_y, SimpleGraph.Walk.length_append] at hle
      simp at hle
    -- Pick two distinct neighbors y₁, y₂ of z; both lie in p.support, hence their paths from u
    -- are prefixes of p, contradicting uniqueness of treePath u z!
    obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset z).card)
    have hp_eq : p = treePath hTree u z := treePath_unique hTree hp
    have hstep_nb : ∀ (y : W) (hy : y ∈ G.neighborFinset z),
        p = (p.takeUntil y (hnb_in_p y hy)).append (.cons ((SimpleGraph.mem_neighborFinset G z y).mp hy).symm .nil) := by
      intro y hy
      have hyz : G.Adj y z := ((SimpleGraph.mem_neighborFinset G z y).mp hy).symm
      have hy_sup := hnb_in_p y hy
      let q := p.takeUntil y hy_sup
      have hq : q.IsPath := hp.takeUntil hy_sup
      have hz_not_q : z ∉ q.support := by
        intro hz
        -- z is the last vertex of p and p.support is Nodup, while y ≠ z
        have hne : y ≠ z := G.ne_of_adj hyz
        have hqlen : q.length < p.length := by
          have hlen : q.length + (p.dropUntil y hy_sup).length = p.length :=
            length_takeUntil_add_dropUntil p hy_sup
          have hdrop_pos : 0 < (p.dropUntil y hy_sup).length := by
            obtain ⟨_, _, _, hdeq⟩ := walk_eq_cons_of_ne (p.dropUntil y hy_sup) hne
            rw [hdeq]; simp
          omega
        have hp' : q.takeUntil z hz = p :=
          (treePath_unique hTree (hq.takeUntil hz)).trans hp_eq.symm
        have hle := SimpleGraph.Walk.length_takeUntil_le_length q hz
        rw [hp'] at hle
        omega
      have hqz : (q.append (.cons hyz .nil)).IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        have hsup : (q.append (.cons hyz .nil)).support = q.support ++ [z] := by
          simp [SimpleGraph.Walk.support_append]
        rw [hsup, List.nodup_append]
        refine ⟨hq.support_nodup, List.nodup_singleton z, ?_⟩
        intro a ha b hb hab
        rw [List.mem_singleton.mp hb] at hab
        exact hz_not_q (hab ▸ ha)
      exact hp_eq.trans (treePath_unique hTree hqz).symm
    -- Now the penultimate vertex of p equals both y₁ and y₂!
    have h1 := hstep_nb y₁ hy₁
    have h2 := hstep_nb y₂ hy₂
    have hpen : ∀ {y : W} (hy : y ∈ p.support) (hyz : G.Adj y z),
        p = (p.takeUntil y hy).append (.cons hyz .nil) →
        p.support.reverse.tail.head? = some y := by
      intro y hy hyz heq
      have hsup : p.support = (p.takeUntil y hy).support ++ [z] := by
        conv_lhs => rw [heq]
        simp [SimpleGraph.Walk.support_append]
      rw [hsup, List.reverse_append, List.reverse_singleton, List.singleton_append, List.tail_cons,
        List.head?_reverse, List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _),
        SimpleGraph.Walk.getLast_support]
    have hp1 := hpen (hnb_in_p y₁ hy₁) ((SimpleGraph.mem_neighborFinset G z y₁).mp hy₁).symm h1
    have hp2 := hpen (hnb_in_p y₂ hy₂) ((SimpleGraph.mem_neighborFinset G z y₂).mp hy₂).symm h2
    rw [hp1] at hp2
    exact hy12 (Option.some.inj hp2)

/-- Split of leaves induced by a tree edge `te`: all leaves on the far side of `te` from `leaf 0`. -/
noncomputable def splitOfEdge (hTree : G.IsTree) (leaf : Fin n ↪ W) (te : G.edgeFinset) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => edgeSide hTree (leaf 0) te.1 (leaf i)

/-- Every leaf-to-leaf path incidence vector equals the cut vector of `splitOfEdge`. -/
lemma treePathVec_eq_cutVec_splitOfEdge (hTree : G.IsTree) (leaf : Fin n ↪ W)
    (e : Edge n) (te : G.edgeFinset) :
    treePathVec hTree leaf e te = cutVec (splitOfEdge hTree leaf te) e := by
  unfold treePathVec cutVec splitOfEdge
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hiff := mem_treePath_edges_iff_edgeSide_ne hTree (leaf 0) te.1 (leaf e.1.1) (leaf e.1.2)
  change (if te.1 ∈ (treePath hTree (leaf e.1.1) (leaf e.1.2)).edges then (1 : ℝ) else 0) = _
  by_cases h : te.1 ∈ (treePath hTree (leaf e.1.1) (leaf e.1.2)).edges
  · simp [h, hiff.mp h]
  · simp [h, mt hiff.mpr h]

/-- Helper: every edge `te ∈ G.edgeFinset` has a canonical parent endpoint `u` and child endpoint `v`
relative to root `r`, with `G.Adj u v`, `s(u, v) = te.1`, `¬ edgeSide r te u`, `edgeSide r te v`,
and `treePath r v = (treePath r u).append (cons huv nil)`. -/
lemma edge_parent_child (hTree : G.IsTree) (r : W) (te : G.edgeFinset) :
    ∃ u v : W, G.Adj u v ∧ s(u, v) = te.1 ∧
      ¬ edgeSide hTree r te.1 u ∧ edgeSide hTree r te.1 v ∧
      ∀ x : W, edgeSide hTree r te.1 x ↔ u ∉ (treePath hTree v x).support := by
  have hmem : te.1 ∈ G.edgeSet := SimpleGraph.mem_edgeFinset.mp te.2
  rcases te with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : G.Adj a b := hmem
    have hflip : edgeSide hTree r s(a, b) a ≠ edgeSide hTree r s(a, b) b :=
      (edgeSide_adj_iff hTree r s(a, b) hab).mpr rfl
    have hchar : ∀ {u v : W} (huv : G.Adj u v), s(u, v) = s(a, b) →
        ¬ edgeSide hTree r s(a, b) u → edgeSide hTree r s(a, b) v →
        ∀ x : W, edgeSide hTree r s(a, b) x ↔ u ∉ (treePath hTree v x).support := by
      intro u v huv hseq hnu hv x
      have hvx := mem_treePath_edges_iff_edgeSide_ne hTree r s(a, b) v x
      constructor
      · intro hx hu_in
        -- If u ∈ (treePath v x).support, then treePath v x = cons huv.symm ...?
        -- Since u ∉ (treePath v x).support fails, s(u, v) ∈ (treePath v x).edges!
        have hp_vu : (treePath hTree v x).takeUntil u hu_in = SimpleGraph.Walk.cons huv.symm .nil := by
          refine (treePath_unique hTree ((treePath_isPath hTree v x).takeUntil hu_in)).trans ?_
          exact (treePath_unique hTree (SimpleGraph.Walk.IsPath.cons .nil (by
            simp [G.ne_of_adj huv.symm]))).symm
        have hspec := SimpleGraph.Walk.take_spec (treePath hTree v x) hu_in
        have hedge : s(a, b) ∈ (treePath hTree v x).edges := by
          rw [← hspec, hp_vu, SimpleGraph.Walk.edges_append]
          simp [← hseq, Sym2.eq_swap]
        have hne := hvx.mp hedge
        exact hne (propext ⟨fun _ => hx, fun _ => hv⟩)
      · intro hu_not
        by_contra hnx
        have hne : edgeSide hTree r s(a, b) v ≠ edgeSide hTree r s(a, b) x := by
          intro heq; exact hnx (heq ▸ hv)
        have hedge : s(a, b) ∈ (treePath hTree v x).edges := hvx.mpr hne
        rw [← hseq] at hedge
        exact hu_not (SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hedge)
    by_cases ha : edgeSide hTree r s(a, b) a
    · have hnb : ¬ edgeSide hTree r s(a, b) b := fun hb =>
        hflip (propext ⟨fun _ => hb, fun _ => ha⟩)
      exact ⟨b, a, hab.symm, Sym2.eq_swap, hnb, ha, hchar hab.symm Sym2.eq_swap hnb ha⟩
    · have hb : edgeSide hTree r s(a, b) b := by
        by_contra hnb; exact hflip (propext ⟨fun h => False.elim (ha h), fun h => False.elim (hnb h)⟩)
      exact ⟨a, b, hab, rfl, ha, hb, hchar hab rfl ha hb⟩

/-- Main Bridge Theorem: for `n ≥ 3`, every trivalent tree on `W` with leaf embedding
`leaf : Fin n ↪ W` (leaves of degree `1`, all other vertices of degree `3`),
real pendant lengths, and nonnegative internal lengths is faithfully represented by a laminar
split system `𝒯` on `Fin n \ {0}` with an explicit edge bijection `eMap : G.edgeFinset ≃ allSplits 𝒯`
preserving path incidence vectors, distances, and nonnegativity on internal edges. -/
theorem simpleGraph_tree_to_laminar (hn : 3 ≤ n)
    (hTree : G.IsTree) (leaf : Fin n ↪ W)
    (hLeafDeg : ∀ i : Fin n, G.degree (leaf i) = 1)
    (hNonLeafDeg : ∀ v : W, v ∉ Set.range leaf → G.degree v = 3)
    (len : G.edgeFinset → ℝ)
    (hIntNonneg : ∀ te : G.edgeFinset, (∀ i : Fin n, leaf i ∉ te.1) → 0 ≤ len te) :
    ∃ (𝒯 : Finset (Finset (Fin n))) (_h𝒯 : IsLaminar 𝒯)
      (len' : Finset (Fin n) → ℝ) (_hlen' : ∀ S ∈ 𝒯, 0 ≤ len' S)
      (eMap : G.edgeFinset ≃ allSplits 𝒯),
      (∀ (e : Edge n) (te : G.edgeFinset),
        treePathVec hTree leaf e te = cutVec (eMap te).1 e) ∧
      (∀ e : Edge n, treePathDist hTree leaf len e = laminarDist 𝒯 len' e) := by
  have hdeg_ge : ∀ x : W, G.degree x = 1 ∨ 2 ≤ G.degree x := by
    intro x
    by_cases hx : x ∈ Set.range leaf
    · rcases hx with ⟨i, rfl⟩; left; exact hLeafDeg i
    · right; have := hNonLeafDeg x hx; omega
  have hdeg1_leaf : ∀ x : W, G.degree x = 1 → ∃ i : Fin n, leaf i = x := by
    intro x hx
    by_contra h
    have := hNonLeafDeg x h
    omega
  -- Helper: splitOfEdge te = nonroot iff leaf 0 ∈ te.1, and = {i} iff leaf i ∈ te.1 (i ≠ 0)
  have hsplit_pendant0 : ∀ te : G.edgeFinset, leaf 0 ∈ te.1 →
      splitOfEdge hTree leaf te = nonroot := by
    intro te h0
    obtain ⟨u, v, huv, hseq, hnu, hv, hchar⟩ := edge_parent_child hTree (leaf 0) te
    -- Since leaf 0 ∈ s(u, v) and ¬ edgeSide (leaf 0) te (leaf 0), u = leaf 0!
    have hu0 : u = leaf 0 := by
      rw [← hseq, Sym2.mem_iff] at h0
      rcases h0 with rfl | rfl
      · rfl
      · exfalso; simp [edgeSide, treePath_self] at hv
    subst hu0
    ext i
    simp only [splitOfEdge, Finset.mem_filter, Finset.mem_univ, true_and, mem_nonroot_iff, hchar]
    constructor
    · intro hi h0i; subst h0i; exact hi (SimpleGraph.Walk.end_mem_support _)
    · intro hi0 h0_in
      -- Since deg (leaf 0) = 1, the ONLY neighbor of leaf 0 is v!
      -- If leaf 0 ∈ (treePath v (leaf i)).support, then treePath v (leaf i) visits leaf 0,
      -- which is distinct from leaf i (since i ≠ 0), so leaf 0 has degree ≥ 2 along the path!
      have hne0i : leaf 0 ≠ leaf i := fun h => hi0 (leaf.injective h).symm
      have hp := treePath_isPath hTree v (leaf i)
      -- Every vertex in support of a path from v to leaf i with v ≠ leaf 0 and leaf i ≠ leaf 0
      -- has two distinct neighbors in G!
      have hsplit := SimpleGraph.Walk.take_spec (treePath hTree v (leaf i)) h0_in
      obtain ⟨w, h0w, q, hdeq⟩ := walk_eq_cons_of_ne ((treePath hTree v (leaf i)).dropUntil (leaf 0) h0_in) hne0i
      have hw_nb : w ∈ G.neighborFinset (leaf 0) := (SimpleGraph.mem_neighborFinset G _ _).mpr h0w
      have hv_nb : v ∈ G.neighborFinset (leaf 0) := (SimpleGraph.mem_neighborFinset G _ _).mpr huv
      have hw_eq_v : w = v := by
        have hcard1 : (G.neighborFinset (leaf 0)).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hLeafDeg 0
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have h1 := Finset.mem_singleton.mp (hz ▸ hw_nb)
        have h2 := Finset.mem_singleton.mp (hz ▸ hv_nb)
        exact h1.trans h2.symm
      have hsup := congrArg SimpleGraph.Walk.support hsplit
      rw [SimpleGraph.Walk.support_append, hdeq] at hsup
      have hnodup := hp.support_nodup
      rw [← hsup] at hnodup
      have hv_left : v ∈ ((treePath hTree v (leaf i)).takeUntil (leaf 0) h0_in).support :=
        SimpleGraph.Walk.start_mem_support _
      have hv_right : v ∈ (SimpleGraph.Walk.cons h0w q).support.tail := by
        rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← hw_eq_v]
        exact SimpleGraph.Walk.start_mem_support q
      have hdisj := (List.nodup_append.mp hnodup).2.2
      exact hdisj v hv_left v hv_right rfl
  have hsplit_pendantI : ∀ (te : G.edgeFinset) (i : Fin n), i ≠ 0 → leaf i ∈ te.1 →
      splitOfEdge hTree leaf te = {i} := by
    intro te i hi0 hi
    obtain ⟨u, v, huv, hseq, hnu, hv, hchar⟩ := edge_parent_child hTree (leaf 0) te
    have hvi : v = leaf i := by
      rw [← hseq, Sym2.mem_iff] at hi
      rcases hi with rfl | rfl
      · exfalso
        have h0i : leaf 0 ≠ leaf i := fun h => hi0 (leaf.injective h).symm
        let p := (treePath hTree (leaf 0) (leaf i)).reverse
        obtain ⟨w, hiw, q, hp⟩ := walk_eq_cons_of_ne p h0i.symm
        have hw_nb : w ∈ G.neighborFinset (leaf i) := (SimpleGraph.mem_neighborFinset G _ _).mpr hiw
        have hv_nb : v ∈ G.neighborFinset (leaf i) := (SimpleGraph.mem_neighborFinset G _ _).mpr huv
        have hcard1 : (G.neighborFinset (leaf i)).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hLeafDeg i
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hwv : w = v := (Finset.mem_singleton.mp (hz ▸ hw_nb)).trans
          (Finset.mem_singleton.mp (hz ▸ hv_nb)).symm
        have hmem_e : s(leaf i, v) ∈ (treePath hTree (leaf 0) (leaf i)).edges := by
          have : s(leaf i, w) ∈ p.edges := by rw [hp]; exact List.mem_cons_self ..
          rw [hwv] at this
          simpa [p, SimpleGraph.Walk.edges_reverse] using this
        exact hnu (by rwa [← hseq])
      · rfl
    subst hvi
    ext j
    simp only [splitOfEdge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hchar]
    constructor
    · intro hj
      by_contra hji
      have hij : leaf i ≠ leaf j := fun h => hji (leaf.injective h).symm
      obtain ⟨w, hiw, q, hp⟩ := walk_eq_cons_of_ne (treePath hTree (leaf i) (leaf j)) hij
      have hw_nb : w ∈ G.neighborFinset (leaf i) := (SimpleGraph.mem_neighborFinset G _ _).mpr hiw
      have hu_nb : u ∈ G.neighborFinset (leaf i) := (SimpleGraph.mem_neighborFinset G _ _).mpr huv.symm
      have hcard1 : (G.neighborFinset (leaf i)).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hLeafDeg i
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      have hwu : w = u := (Finset.mem_singleton.mp (hz ▸ hw_nb)).trans
        (Finset.mem_singleton.mp (hz ▸ hu_nb)).symm
      apply hj
      rw [hp, SimpleGraph.Walk.support_cons, ← hwu]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q)
    · rintro rfl
      rw [treePath_self, SimpleGraph.Walk.support_nil, List.mem_singleton]
      exact G.ne_of_adj huv
  -- Internal edges yield internal splits (2 ≤ card ≤ n - 2)
  have hsplit_internal : ∀ te : G.edgeFinset, (∀ i : Fin n, leaf i ∉ te.1) →
      IsInternalSplit (splitOfEdge hTree leaf te) := by
    intro te hint
    obtain ⟨u, v, huv, hseq, hnu, hv, hchar⟩ := edge_parent_child hTree (leaf 0) te
    have hu_not_leaf : u ∉ Set.range leaf := by
      rintro ⟨i, rfl⟩; exact hint i (hseq ▸ Sym2.mem_mk_left _ _)
    have hv_not_leaf : v ∉ Set.range leaf := by
      rintro ⟨i, rfl⟩; exact hint i (hseq ▸ Sym2.mem_mk_right _ _)
    refine ⟨?_, ?_, ?_⟩
    · -- Subset of nonroot
      intro i hi
      rw [mem_nonroot_iff]
      rintro rfl
      simp [splitOfEdge, edgeSide, treePath_self] at hi
    · -- card ≥ 2: v has deg 3, so 2 distinct neighbors w₁, w₂ ≠ u, each leading to a leaf in splitOfEdge te!
      have hv3 : (G.neighborFinset v).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hNonLeafDeg v hv_not_leaf
      have hu_nb : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm
      have hcard2 : ((G.neighborFinset v).erase u).card = 2 := by
        rw [Finset.card_erase_of_mem hu_nb, hv3]
      obtain ⟨w₁, hw₁, w₂, hw₂, hw12⟩ := Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset v).erase u).card)
      have hvw₁ : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G v w₁).mp (Finset.mem_of_mem_erase hw₁)
      have hvw₂ : G.Adj v w₂ := (SimpleGraph.mem_neighborFinset G v w₂).mp (Finset.mem_of_mem_erase hw₂)
      have hw₁u : w₁ ≠ u := Finset.ne_of_mem_erase hw₁
      have hw₂u : w₂ ≠ u := Finset.ne_of_mem_erase hw₂
      obtain ⟨z₁, hz₁1, hv_not_1⟩ := exists_deg_one_away_from hTree hvw₁ hdeg_ge
      obtain ⟨z₂, hz₂1, hv_not_2⟩ := exists_deg_one_away_from hTree hvw₂ hdeg_ge
      obtain ⟨i₁, rfl⟩ := hdeg1_leaf z₁ hz₁1
      obtain ⟨i₂, rfl⟩ := hdeg1_leaf z₂ hz₂1
      have hp1 : treePath hTree v (leaf i₁) = SimpleGraph.Walk.cons hvw₁ (treePath hTree w₁ (leaf i₁)) :=
        (treePath_unique hTree (SimpleGraph.Walk.IsPath.cons (treePath_isPath hTree w₁ (leaf i₁)) hv_not_1)).symm
      have hp2 : treePath hTree v (leaf i₂) = SimpleGraph.Walk.cons hvw₂ (treePath hTree w₂ (leaf i₂)) :=
        (treePath_unique hTree (SimpleGraph.Walk.IsPath.cons (treePath_isPath hTree w₂ (leaf i₂)) hv_not_2)).symm
      have hi12 : i₁ ≠ i₂ := by
        rintro rfl
        have heq := hp1.symm.trans hp2
        have hsup := congrArg SimpleGraph.Walk.support heq
        simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
        have hhd := congrArg List.head? hsup.2
        simp [walk_head?_support] at hhd
        exact hw12 hhd
      have hu_not_i1 : u ∉ (treePath hTree v (leaf i₁)).support := by
        rw [hp1, SimpleGraph.Walk.support_cons, List.mem_cons]
        rintro (rfl | hu_in)
        · exact G.ne_of_adj huv rfl
        · -- Then path from v through w₁ to u avoids v except at start, forming cycle u-v-w₁-...-u!
          have hp_vu : (SimpleGraph.Walk.cons hvw₁ ((treePath hTree w₁ (leaf i₁)).takeUntil u hu_in)).IsPath :=
            SimpleGraph.Walk.IsPath.cons ((treePath_isPath hTree w₁ (leaf i₁)).takeUntil hu_in)
              (fun hv' => hv_not_1 (SimpleGraph.Walk.support_takeUntil_subset_support _ hu_in hv'))
          have heq := (treePath_unique hTree hp_vu).trans
            (treePath_unique hTree (p := .cons huv.symm .nil)
              (SimpleGraph.Walk.IsPath.cons .nil (by simp [G.ne_of_adj huv.symm]))).symm
          have hlen := congrArg SimpleGraph.Walk.length heq
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
          have h0 : ((treePath hTree w₁ (leaf i₁)).takeUntil u hu_in).length = 0 := by omega
          cases htk : (treePath hTree w₁ (leaf i₁)).takeUntil u hu_in with
          | nil => exact hw₁u rfl
          | cons _ _ => rw [htk] at h0; simp at h0
      have hu_not_i2 : u ∉ (treePath hTree v (leaf i₂)).support := by
        rw [hp2, SimpleGraph.Walk.support_cons, List.mem_cons]
        rintro (rfl | hu_in)
        · exact G.ne_of_adj huv rfl
        · have hp_vu : (SimpleGraph.Walk.cons hvw₂ ((treePath hTree w₂ (leaf i₂)).takeUntil u hu_in)).IsPath :=
            SimpleGraph.Walk.IsPath.cons ((treePath_isPath hTree w₂ (leaf i₂)).takeUntil hu_in)
              (fun hv' => hv_not_2 (SimpleGraph.Walk.support_takeUntil_subset_support _ hu_in hv'))
          have heq := (treePath_unique hTree hp_vu).trans
            (treePath_unique hTree (p := .cons huv.symm .nil)
              (SimpleGraph.Walk.IsPath.cons .nil (by simp [G.ne_of_adj huv.symm]))).symm
          have hlen := congrArg SimpleGraph.Walk.length heq
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
          have h0 : ((treePath hTree w₂ (leaf i₂)).takeUntil u hu_in).length = 0 := by omega
          cases htk : (treePath hTree w₂ (leaf i₂)).takeUntil u hu_in with
          | nil => exact hw₂u rfl
          | cons _ _ => rw [htk] at h0; simp at h0
      refine Finset.one_lt_card.mpr ⟨i₁, ?_, i₂, ?_, hi12⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchar (leaf i₁)).mpr hu_not_i1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchar (leaf i₂)).mpr hu_not_i2⟩
    · -- card ≤ n - 2: u has deg 3, so u has a neighbor w distinct from v and from u's parent toward leaf 0,
      -- yielding a leaf j ≠ 0 outside splitOfEdge te!
      have hu3 : (G.neighborFinset u).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hNonLeafDeg u hu_not_leaf
      have hu_ne_0 : u ≠ leaf 0 := fun h => hu_not_leaf ⟨0, h.symm⟩
      -- u's first step toward leaf 0 is some neighbor p₀ of u
      obtain ⟨p₀, hup₀, q₀, hp0_eq⟩ := walk_eq_cons_of_ne (treePath hTree u (leaf 0)) hu_ne_0
      have hcard_rem : (((G.neighborFinset u).erase v).erase p₀).card ≥ 1 := by
        have hv_nb : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
        have h1 : ((G.neighborFinset u).erase v).card = 2 := by
          rw [Finset.card_erase_of_mem hv_nb, hu3]
        have h2 : (((G.neighborFinset u).erase v).erase p₀).card ≥ ((G.neighborFinset u).erase v).card - 1 :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset u).erase v).erase p₀).card)
      have hwp₀ : w ≠ p₀ := Finset.ne_of_mem_erase hw
      have hwv : w ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      have huw : G.Adj u w :=
        (SimpleGraph.mem_neighborFinset G u w).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
      obtain ⟨z, hz1, hu_not_z⟩ := exists_deg_one_away_from hTree huw hdeg_ge
      obtain ⟨j, rfl⟩ := hdeg1_leaf z hz1
      -- Show j ≠ 0 and j ∉ splitOfEdge te!
      have hp_uj : treePath hTree u (leaf j) = SimpleGraph.Walk.cons huw (treePath hTree w (leaf j)) :=
        (treePath_unique hTree (SimpleGraph.Walk.IsPath.cons (treePath_isPath hTree w (leaf j)) hu_not_z)).symm
      have hj0 : j ≠ 0 := by
        rintro rfl
        have heq := hp_uj.symm.trans hp0_eq
        have hsup := congrArg SimpleGraph.Walk.support heq
        simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
        have hhd := congrArg List.head? hsup.2
        simp [walk_head?_support] at hhd
        exact hwp₀ hhd
      have hj_not_split : j ∉ splitOfEdge hTree leaf te := by
        simp only [splitOfEdge, Finset.mem_filter, Finset.mem_univ, true_and, hchar, not_not]
        -- Show u ∈ (treePath v (leaf j)).support by showing (cons huv.symm (treePath u (leaf j))).IsPath!
        have hv_not_uj : v ∉ (treePath hTree u (leaf j)).support := by
          rw [hp_uj, SimpleGraph.Walk.support_cons, List.mem_cons]
          rintro (rfl | hv_in)
          · exact G.ne_of_adj huv.symm rfl
          · have hp_uv : (SimpleGraph.Walk.cons huw ((treePath hTree w (leaf j)).takeUntil v hv_in)).IsPath :=
              SimpleGraph.Walk.IsPath.cons ((treePath_isPath hTree w (leaf j)).takeUntil hv_in)
                (fun hu' => hu_not_z (SimpleGraph.Walk.support_takeUntil_subset_support _ hv_in hu'))
            have heq := (treePath_unique hTree hp_uv).trans
              (treePath_unique hTree (p := .cons huv .nil)
                (SimpleGraph.Walk.IsPath.cons .nil (by simp [G.ne_of_adj huv]))).symm
            have hlen := congrArg SimpleGraph.Walk.length heq
            simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
            have h0 : ((treePath hTree w (leaf j)).takeUntil v hv_in).length = 0 := by omega
            cases htk : (treePath hTree w (leaf j)).takeUntil v hv_in with
            | nil => exact hwv rfl
            | cons _ _ => rw [htk] at h0; simp at h0
        have hp_vj := (treePath_unique hTree (p := .cons huv.symm (treePath hTree u (leaf j)))
          (SimpleGraph.Walk.IsPath.cons (treePath_isPath hTree u (leaf j)) hv_not_uj)).symm
        rw [hp_vj, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      have h0_not_split : (0 : Fin n) ∉ splitOfEdge hTree leaf te := by
        simp [splitOfEdge, edgeSide, treePath_self]
      have hsub : splitOfEdge hTree leaf te ⊆ (Finset.univ.erase (0 : Fin n)).erase j := by
        intro x hx
        refine Finset.mem_erase.mpr ⟨fun hxj => hj_not_split (hxj ▸ hx),
          Finset.mem_erase.mpr ⟨fun hx0 => h0_not_split (hx0 ▸ hx), Finset.mem_univ x⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin] at hle
      omega
  -- Laminarity of ALL splitOfEdge te₁, te₂!
  have hsplit_lam : ∀ te₁ te₂ : G.edgeFinset,
      Disjoint (splitOfEdge hTree leaf te₁) (splitOfEdge hTree leaf te₂) ∨
      splitOfEdge hTree leaf te₁ ⊆ splitOfEdge hTree leaf te₂ ∨
      splitOfEdge hTree leaf te₂ ⊆ splitOfEdge hTree leaf te₁ := by
    intro te₁ te₂
    obtain ⟨u₁, v₁, huv₁, hseq₁, hnu₁, hv₁, hchar₁⟩ := edge_parent_child hTree (leaf 0) te₁
    obtain ⟨u₂, v₂, huv₂, hseq₂, hnu₂, hv₂, hchar₂⟩ := edge_parent_child hTree (leaf 0) te₂
    -- Helper: if edgeSide te₁ v₂, then for every x, edgeSide te₂ x → edgeSide te₁ x!
    have hanc : ∀ {u₁ v₁ u₂ v₂ : W} {e₁ e₂ : Sym2 W},
        G.Adj u₁ v₁ → s(u₁, v₁) = e₁ → ¬ edgeSide hTree (leaf 0) e₁ u₁ → edgeSide hTree (leaf 0) e₁ v₁ →
        G.Adj u₂ v₂ → s(u₂, v₂) = e₂ → ¬ edgeSide hTree (leaf 0) e₂ u₂ → edgeSide hTree (leaf 0) e₂ v₂ →
        (∀ x, edgeSide hTree (leaf 0) e₂ x ↔ u₂ ∉ (treePath hTree v₂ x).support) →
        edgeSide hTree (leaf 0) e₁ v₂ →
        ∀ x, edgeSide hTree (leaf 0) e₂ x → edgeSide hTree (leaf 0) e₁ x := by
      intro u₁ v₁ u₂ v₂ e₁ e₂ huv₁ hseq₁ hnu₁ hv₁ huv₂ hseq₂ hnu₂ hv₂ hch₂ h12 x hx2
      -- Look at treePath (leaf 0) x: it contains e₂, hence passes through v₂, so its prefix
      -- to v₂ is treePath (leaf 0) v₂, which contains e₁!
      have hv₂_in : v₂ ∈ (treePath hTree (leaf 0) x).support := by
        have he2 : s(u₂, v₂) ∈ (treePath hTree (leaf 0) x).edges := hseq₂.symm ▸ hx2
        have hsw : s(v₂, u₂) ∈ (treePath hTree (leaf 0) x).edges := by rwa [Sym2.eq_swap]
        exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hsw
      have hpref : (treePath hTree (leaf 0) x).takeUntil v₂ hv₂_in = treePath hTree (leaf 0) v₂ :=
        treePath_unique hTree ((treePath_isPath hTree (leaf 0) x).takeUntil hv₂_in)
      have hspec := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) x) hv₂_in
      rw [hpref] at hspec
      change e₁ ∈ (treePath hTree (leaf 0) x).edges
      rw [← hspec, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ h12
    by_cases h12 : edgeSide hTree (leaf 0) te₁.1 v₂
    · right; right
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hanc huv₁ hseq₁ hnu₁ hv₁ huv₂ hseq₂ hnu₂ hv₂ hchar₂ h12 (leaf i) (Finset.mem_filter.mp hi).2⟩
    · by_cases h21 : edgeSide hTree (leaf 0) te₂.1 v₁
      · right; left
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hanc huv₂ hseq₂ hnu₂ hv₂ huv₁ hseq₁ hnu₁ hv₁ hchar₁ h21 (leaf i) (Finset.mem_filter.mp hi).2⟩
      · left
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        have hx1 : te₁.1 ∈ (treePath hTree (leaf 0) (leaf i)).edges := (Finset.mem_filter.mp hi₁).2
        have hx2 : te₂.1 ∈ (treePath hTree (leaf 0) (leaf i)).edges := (Finset.mem_filter.mp hi₂).2
        have hv1_in : v₁ ∈ (treePath hTree (leaf 0) (leaf i)).support := by
          have : s(v₁, u₁) ∈ (treePath hTree (leaf 0) (leaf i)).edges := by
            rw [Sym2.eq_swap, hseq₁]; exact hx1
          exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
        have hv2_in : v₂ ∈ (treePath hTree (leaf 0) (leaf i)).support := by
          have : s(v₂, u₂) ∈ (treePath hTree (leaf 0) (leaf i)).edges := by
            rw [Sym2.eq_swap, hseq₂]; exact hx2
          exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
        -- Compare lengths of prefixes to v₁ and v₂!
        have hp1 := treePath_unique hTree ((treePath_isPath hTree (leaf 0) (leaf i)).takeUntil hv1_in)
        have hp2 := treePath_unique hTree ((treePath_isPath hTree (leaf 0) (leaf i)).takeUntil hv2_in)
        -- Either v₁ is in prefix to v₂ or v₂ is in prefix to v₁!
        have hlen_or : v₁ ∈ (treePath hTree (leaf 0) v₂).support ∨ v₂ ∈ (treePath hTree (leaf 0) v₁).support := by
          let P := treePath hTree (leaf 0) (leaf i)
          by_cases hv12 : v₁ ∈ (P.takeUntil v₂ hv2_in).support
          · left; rwa [← hp2]
          · right
            -- Since v₁ ∉ (P.takeUntil v₂).support and P = takeUntil v₂ ++ dropUntil v₂,
            -- v₁ ∈ (P.dropUntil v₂).support; hence takeUntil v₁ passes through v₂!
            have hspec2 := SimpleGraph.Walk.take_spec P hv2_in
            have hspec1 := SimpleGraph.Walk.take_spec P hv1_in
            by_contra hv21
            rw [← hp1] at hv21
            -- v₁ is strictly after v₂ on P, so v₂ must lie in (P.takeUntil v₁).support!
            have hlen_lt : (P.takeUntil v₂ hv2_in).length < (P.takeUntil v₁ hv1_in).length := by
              by_contra hge
              push Not at hge
              exact hv12 (mem_support_takeUntil_of_length_le P v₁ v₂ hv1_in hv2_in hge)
            exact hv21 (mem_support_takeUntil_of_length_le P v₂ v₁ hv2_in hv1_in (Nat.le_of_lt hlen_lt))
        rcases hlen_or with hv1_in_2 | hv2_in_1
        · apply h12
          have hsub := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) v₂) hv1_in_2
          have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) v₂).takeUntil hv1_in_2)
          rw [hpr] at hsub
          change te₁.1 ∈ (treePath hTree (leaf 0) v₂).edges
          rw [← hsub, SimpleGraph.Walk.edges_append]
          exact List.mem_append_left _ hv₁
        · apply h21
          have hsub := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) v₁) hv2_in_1
          have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) v₁).takeUntil hv2_in_1)
          rw [hpr] at hsub
          change te₂.1 ∈ (treePath hTree (leaf 0) v₁).edges
          rw [← hsub, SimpleGraph.Walk.edges_append]
          exact List.mem_append_left _ hv₂
  -- Injectivity of splitOfEdge on G.edgeFinset!
  have hsplit_inj : Function.Injective (splitOfEdge hTree leaf) := by
    intro te₁ te₂ heq
    by_contra hne
    obtain ⟨u₁, v₁, huv₁, hseq₁, hnu₁, hv₁, hchar₁⟩ := edge_parent_child hTree (leaf 0) te₁
    obtain ⟨u₂, v₂, huv₂, hseq₂, hnu₂, hv₂, hchar₂⟩ := edge_parent_child hTree (leaf 0) te₂
    -- First show splitOfEdge te₁ is nonempty!
    have hne1 : (splitOfEdge hTree leaf te₁).Nonempty := by
      obtain ⟨z, hz1, hu_not⟩ := exists_deg_one_away_from hTree huv₁ hdeg_ge
      obtain ⟨i, rfl⟩ := hdeg1_leaf z hz1
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hchar₁ (leaf i)).mpr hu_not⟩⟩
    obtain ⟨i₀, hi₀⟩ := hne1
    have hi₀2 : i₀ ∈ splitOfEdge hTree leaf te₂ := heq ▸ hi₀
    -- Both te₁ and te₂ lie on treePath (leaf 0) (leaf i₀), so one is a strict ancestor of the other!
    have hv_strict : ∀ {u₁ v₁ u₂ v₂ : W} {te₁ te₂ : G.edgeFinset},
        te₁ ≠ te₂ →
        G.Adj u₁ v₁ → s(u₁, v₁) = te₁.1 → ¬ edgeSide hTree (leaf 0) te₁.1 u₁ → edgeSide hTree (leaf 0) te₁.1 v₁ →
        (∀ x, edgeSide hTree (leaf 0) te₁.1 x ↔ u₁ ∉ (treePath hTree v₁ x).support) →
        G.Adj u₂ v₂ → s(u₂, v₂) = te₂.1 → ¬ edgeSide hTree (leaf 0) te₂.1 u₂ → edgeSide hTree (leaf 0) te₂.1 v₂ →
        (∀ x, edgeSide hTree (leaf 0) te₂.1 x ↔ u₂ ∉ (treePath hTree v₂ x).support) →
        edgeSide hTree (leaf 0) te₁.1 v₂ →
        splitOfEdge hTree leaf te₁ ≠ splitOfEdge hTree leaf te₂ := by
      intro u₁ v₁ u₂ v₂ te₁ te₂ hne huv₁ hseq₁ hnu₁ hv₁ hch₁ huv₂ hseq₂ hnu₂ hv₂ hch₂ h12 heq'
      -- Since te₁ ≠ te₂ and te₁ lies on treePath (leaf 0) v₂, v₁ ≠ v₂? Wait: could v₁ = v₂?
      -- If v₁ = v₂, then since edgeSide te₁ v₂ and ¬ edgeSide te₁ u₁ and edgeSide te₂ v₂ and ¬ edgeSide te₂ u₂,
      -- BOTH u₁ and u₂ are predecessors of v₁ = v₂ on treePath (leaf 0) v₁, so u₁ = u₂, hence te₁ = te₂!
      have hv12 : v₁ ≠ v₂ := by
        rintro rfl
        have hp1 : treePath hTree (leaf 0) v₁ = (treePath hTree (leaf 0) u₁).append (.cons huv₁ .nil) := by
          have hu1_in : u₁ ∈ (treePath hTree (leaf 0) v₁).support :=
            SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (hseq₁.symm ▸ hv₁)
          have hnot : v₁ ∉ (treePath hTree (leaf 0) u₁).support := fun h => by
            have hspec := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) u₁) h
            have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) u₁).takeUntil h)
            rw [hpr] at hspec
            exact hnu₁ (by change te₁.1 ∈ (treePath hTree (leaf 0) u₁).edges; rw [← hspec, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ hv₁)
          have hp_is : ((treePath hTree (leaf 0) u₁).append (.cons huv₁ .nil)).IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            have hsup : ((treePath hTree (leaf 0) u₁).append (.cons huv₁ .nil)).support =
                (treePath hTree (leaf 0) u₁).support ++ [v₁] := by simp [SimpleGraph.Walk.support_append]
            rw [hsup, List.nodup_append]
            exact ⟨(treePath_isPath hTree _ _).support_nodup, List.nodup_singleton _, fun a ha b hb hab => hnot (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
          exact (treePath_unique hTree hp_is).symm
        have hp2 : treePath hTree (leaf 0) v₁ = (treePath hTree (leaf 0) u₂).append (.cons huv₂ .nil) := by
          have hnot : v₁ ∉ (treePath hTree (leaf 0) u₂).support := fun h => by
            have hspec := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) u₂) h
            have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) u₂).takeUntil h)
            rw [hpr] at hspec
            exact hnu₂ (by change te₂.1 ∈ (treePath hTree (leaf 0) u₂).edges; rw [← hspec, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ hv₂)
          have hp_is : ((treePath hTree (leaf 0) u₂).append (.cons huv₂ .nil)).IsPath := by
            rw [SimpleGraph.Walk.isPath_def]
            have hsup : ((treePath hTree (leaf 0) u₂).append (.cons huv₂ .nil)).support =
                (treePath hTree (leaf 0) u₂).support ++ [v₁] := by simp [SimpleGraph.Walk.support_append]
            rw [hsup, List.nodup_append]
            exact ⟨(treePath_isPath hTree _ _).support_nodup, List.nodup_singleton _, fun a ha b hb hab => hnot (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
          exact (treePath_unique hTree hp_is).symm
        have hsup1 : (treePath hTree (leaf 0) v₁).support.reverse.tail.head? = some u₁ := by
          rw [hp1, SimpleGraph.Walk.support_append]
          simp [List.reverse_append, List.head?_reverse,
            List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _), SimpleGraph.Walk.getLast_support]
        have hsup2 : (treePath hTree (leaf 0) v₁).support.reverse.tail.head? = some u₂ := by
          rw [hp2, SimpleGraph.Walk.support_append]
          simp [List.reverse_append, List.head?_reverse,
            List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil _), SimpleGraph.Walk.getLast_support]
        have hu12 : u₁ = u₂ := Option.some.inj (hsup1.symm.trans hsup2)
        exact hne (Subtype.ext (hseq₁.symm.trans (by rw [hu12]; exact hseq₂)))
      -- Since v₁ ≠ v₂ and te₁ is on treePath (leaf 0) v₂, v₁ is an internal vertex (has deg 3)!
      have hv1_not_leaf : v₁ ∉ Set.range leaf := by
        rintro ⟨j, hj⟩
        have hv1_in : v₁ ∈ (treePath hTree (leaf 0) v₂).support := by
          have : s(v₁, u₁) ∈ (treePath hTree (leaf 0) v₂).edges := by rw [Sym2.eq_swap, hseq₁]; exact h12
          exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
        obtain ⟨w, hv1w, q, hdeq⟩ := walk_eq_cons_of_ne ((treePath hTree (leaf 0) v₂).dropUntil v₁ hv1_in) hv12
        have hcard1 : (G.neighborFinset v₁).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, ← hj]; exact hLeafDeg j
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hwu1 : w = u₁ :=
          (Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset G v₁ w).mpr hv1w)).trans
            (Finset.mem_singleton.mp (hz ▸ (SimpleGraph.mem_neighborFinset G v₁ u₁).mpr huv₁.symm)).symm
        have hspec := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) v₂) hv1_in
        have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) v₂).takeUntil hv1_in)
        have hu1_left : u₁ ∈ ((treePath hTree (leaf 0) v₂).takeUntil v₁ hv1_in).support := by
          rw [hpr]; exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ (hseq₁.symm ▸ hv₁)
        have hu1_right : u₁ ∈ (SimpleGraph.Walk.cons hv1w q).support.tail := by
          rw [SimpleGraph.Walk.support_cons, List.tail_cons, ← hwu1]
          exact SimpleGraph.Walk.start_mem_support q
        have hnodup := (treePath_isPath hTree (leaf 0) v₂).support_nodup
        have hsup := congrArg SimpleGraph.Walk.support hspec
        rw [SimpleGraph.Walk.support_append, hdeq] at hsup
        rw [← hsup] at hnodup
        exact (List.nodup_append.mp hnodup).2.2 u₁ hu1_left u₁ hu1_right rfl
      -- v₁ has deg 3: besides u₁ and the first step w₀ on treePath v₁ v₂, v₁ has a third neighbor w!
      have hv13 : (G.neighborFinset v₁).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hNonLeafDeg v₁ hv1_not_leaf
      obtain ⟨w₀, hv1w₀, q0, hpw0⟩ := walk_eq_cons_of_ne (treePath hTree v₁ v₂) hv12
      have hcard_rem : (((G.neighborFinset v₁).erase u₁).erase w₀).card ≥ 1 := by
        have hu1_nb : u₁ ∈ G.neighborFinset v₁ := (SimpleGraph.mem_neighborFinset G v₁ u₁).mpr huv₁.symm
        have h1 : ((G.neighborFinset v₁).erase u₁).card = 2 := by
          rw [Finset.card_erase_of_mem hu1_nb, hv13]
        have h2 : (((G.neighborFinset v₁).erase u₁).erase w₀).card ≥ ((G.neighborFinset v₁).erase u₁).card - 1 :=
          Finset.pred_card_le_card_erase
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (((G.neighborFinset v₁).erase u₁).erase w₀).card)
      have hww₀ : w ≠ w₀ := Finset.ne_of_mem_erase hw
      have hwu₁ : w ≠ u₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hv1w : G.Adj v₁ w :=
        (SimpleGraph.mem_neighborFinset G v₁ w).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
      obtain ⟨z, hz1, hv1_not_z⟩ := exists_deg_one_away_from hTree hv1w hdeg_ge
      obtain ⟨k, rfl⟩ := hdeg1_leaf z hz1
      have hp_v1k : treePath hTree v₁ (leaf k) = SimpleGraph.Walk.cons hv1w (treePath hTree w (leaf k)) :=
        (treePath_unique hTree (SimpleGraph.Walk.IsPath.cons (treePath_isPath hTree w (leaf k)) hv1_not_z)).symm
      -- k ∈ splitOfEdge te₁ (u₁ ∉ treePath v₁ (leaf k))!
      have hk1 : k ∈ splitOfEdge hTree leaf te₁ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hch₁ (leaf k)).mpr ?_⟩
        rw [hp_v1k, SimpleGraph.Walk.support_cons, List.mem_cons]
        rintro (rfl | hu1_in)
        · exact G.ne_of_adj huv₁ rfl
        · have hp_v1u1 : (SimpleGraph.Walk.cons hv1w ((treePath hTree w (leaf k)).takeUntil u₁ hu1_in)).IsPath :=
            SimpleGraph.Walk.IsPath.cons ((treePath_isPath hTree w (leaf k)).takeUntil hu1_in)
              (fun h => hv1_not_z (SimpleGraph.Walk.support_takeUntil_subset_support _ hu1_in h))
          have heq := (treePath_unique hTree hp_v1u1).trans
            (treePath_unique hTree (p := .cons huv₁.symm .nil)
              (SimpleGraph.Walk.IsPath.cons .nil (by simp [G.ne_of_adj huv₁.symm]))).symm
          have hlen := congrArg SimpleGraph.Walk.length heq
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
          have h0 : ((treePath hTree w (leaf k)).takeUntil u₁ hu1_in).length = 0 := by omega
          cases htk : (treePath hTree w (leaf k)).takeUntil u₁ hu1_in with
          | nil => exact hwu₁ rfl
          | cons _ _ => rw [htk] at h0; simp at h0
      -- k ∉ splitOfEdge te₂ (because te₂ lies on treePath v₁ v₂ through w₀, while leaf k goes through w ≠ w₀)!
      have hk2 : k ∉ splitOfEdge hTree leaf te₂ := by
        intro hk2_in
        have hx2 : te₂.1 ∈ (treePath hTree (leaf 0) (leaf k)).edges := (Finset.mem_filter.mp hk2_in).2
        -- First note: treePath (leaf 0) (leaf k) = treePath (leaf 0) v₁ ++ treePath v₁ (leaf k)!
        have hdisj_k : ∀ x ∈ (treePath hTree (leaf 0) v₁).support,
            x ∈ (treePath hTree v₁ (leaf k)).support → x = v₁ := by
          intro x hx1 hx2'
          by_contra hxv1
          -- Taking prefix of (leaf 0 -> v₁) to x and reversing gives two paths from v₁ to x?
          -- Simpler: u₁ ∈ treePath (leaf 0) v₁ is the neighbor before v₁, and treePath v₁ (leaf k) doesn't contain u₁!
          -- Wait: if x ∈ treePath (leaf 0) v₁ and x ≠ v₁, then x is on treePath (leaf 0) u₁!
          -- So treePath v₁ x goes through u₁!
          have hnu1_k : u₁ ∉ (treePath hTree v₁ (leaf k)).support := (hch₁ (leaf k)).mp (Finset.mem_filter.mp hk1).2
          have hpath_x := (treePath_unique hTree ((treePath_isPath hTree v₁ (leaf k)).takeUntil hx2')).symm
          -- Also x is on treePath (leaf 0) u₁ (since treePath (leaf 0) v₁ = treePath (leaf 0) u₁ ++ [v₁])!
          have hp0v1 : treePath hTree (leaf 0) v₁ = (treePath hTree (leaf 0) u₁).append (.cons huv₁ .nil) := by
            have hnot : v₁ ∉ (treePath hTree (leaf 0) u₁).support := fun h => by
              have hspec := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) u₁) h
              have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) u₁).takeUntil h)
              rw [hpr] at hspec
              exact hnu₁ (by change te₁.1 ∈ (treePath hTree (leaf 0) u₁).edges; rw [← hspec, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ hv₁)
            have hp_is : ((treePath hTree (leaf 0) u₁).append (.cons huv₁ .nil)).IsPath := by
              rw [SimpleGraph.Walk.isPath_def]
              have hsup : ((treePath hTree (leaf 0) u₁).append (.cons huv₁ .nil)).support =
                  (treePath hTree (leaf 0) u₁).support ++ [v₁] := by simp [SimpleGraph.Walk.support_append]
              rw [hsup, List.nodup_append]
              exact ⟨(treePath_isPath hTree _ _).support_nodup, List.nodup_singleton _, fun a ha b hb hab => hnot (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
            exact (treePath_unique hTree hp_is).symm
          have hx_u1 : x ∈ (treePath hTree (leaf 0) u₁).support := by
            rw [hp0v1, SimpleGraph.Walk.support_append] at hx1
            simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
              List.mem_append, List.mem_singleton] at hx1
            exact hx1.resolve_right hxv1
          let hdrop_u1 := ((treePath hTree (leaf 0) u₁).dropUntil x hx_u1).reverse
          have hv1_not_drop : v₁ ∉ hdrop_u1.support := by
            intro hv_in
            dsimp only [hdrop_u1] at hv_in
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv_in
            have hv_u1 := SimpleGraph.Walk.support_dropUntil_subset_support _ hx_u1 hv_in
            have hspec := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) u₁) hv_u1
            have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) u₁).takeUntil hv_u1)
            rw [hpr] at hspec
            exact hnu₁ (by change te₁.1 ∈ (treePath hTree (leaf 0) u₁).edges; rw [← hspec, SimpleGraph.Walk.edges_append]; exact List.mem_append_left _ hv₁)
          have hp_v1x : (SimpleGraph.Walk.cons huv₁.symm hdrop_u1).IsPath :=
            SimpleGraph.Walk.IsPath.cons ((treePath_isPath hTree (leaf 0) u₁).dropUntil hx_u1).reverse hv1_not_drop
          have heq_v1x := (treePath_unique hTree hp_v1x).trans hpath_x
          have hu1_in_x : u₁ ∈ (treePath hTree v₁ (leaf k)).support := by
            apply SimpleGraph.Walk.support_takeUntil_subset_support _ hx2'
            rw [← heq_v1x, SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
          exact hnu1_k hu1_in_x
        have hconcat : ((treePath hTree (leaf 0) v₁).append (treePath hTree v₁ (leaf k))).IsPath := by
          rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
          refine ⟨(treePath_isPath hTree _ _).support_nodup,
            (treePath_isPath hTree _ _).support_nodup.tail, ?_⟩
          intro a ha b hb hab
          subst hab
          have hb' := List.mem_of_mem_tail hb
          have hav1 := hdisj_k a ha hb'
          subst hav1
          have hnd := (treePath_isPath hTree a (leaf k)).support_nodup
          cases hsup : (treePath hTree a (leaf k)).support with
          | nil => exact SimpleGraph.Walk.support_ne_nil _ hsup
          | cons hd tl =>
            have hhd : hd = a := by
              have := walk_head?_support (treePath hTree a (leaf k))
              rw [hsup] at this
              exact Option.some.inj this
            rw [hsup, hhd] at hnd hb
            exact (List.nodup_cons.mp hnd).1 hb
        have hpath0k := (treePath_unique hTree hconcat).symm
        rw [hpath0k, SimpleGraph.Walk.edges_append, List.mem_append] at hx2
        rcases hx2 with h2_left | h2_right
        · -- te₂ ∈ (treePath (leaf 0) v₁).edges, so v₂ ∈ (treePath (leaf 0) v₁).support!
          have hv2_in1 : v₂ ∈ (treePath hTree (leaf 0) v₁).support := by
            have : s(v₂, u₂) ∈ (treePath hTree (leaf 0) v₁).edges := by rw [Sym2.eq_swap, hseq₂]; exact h2_left
            exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
          have hv1_in2 : v₁ ∈ (treePath hTree (leaf 0) v₂).support := by
            have : s(v₁, u₁) ∈ (treePath hTree (leaf 0) v₂).edges := by rw [Sym2.eq_swap, hseq₁]; exact h12
            exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
          have h1 := treePath_unique hTree ((treePath_isPath hTree (leaf 0) v₁).takeUntil hv2_in1)
          have h2 := treePath_unique hTree ((treePath_isPath hTree (leaf 0) v₂).takeUntil hv1_in2)
          have hl1 : (treePath hTree (leaf 0) v₂).length < (treePath hTree (leaf 0) v₁).length := by
            rw [← h1]
            have hlen := length_takeUntil_add_dropUntil (treePath hTree (leaf 0) v₁) hv2_in1
            have hdp : 0 < ((treePath hTree (leaf 0) v₁).dropUntil v₂ hv2_in1).length := by
              obtain ⟨_, _, _, hdeq⟩ := walk_eq_cons_of_ne ((treePath hTree (leaf 0) v₁).dropUntil v₂ hv2_in1) hv12.symm
              rw [hdeq]; simp
            omega
          have hl2 : (treePath hTree (leaf 0) v₁).length ≤ (treePath hTree (leaf 0) v₂).length := by
            rw [← h2]; exact SimpleGraph.Walk.length_takeUntil_le_length _ hv1_in2
          omega
        · -- te₂ ∈ (treePath v₁ (leaf k)).edges, so v₂ ∈ (treePath v₁ (leaf k)).support!
          have hv2_in_k : v₂ ∈ (treePath hTree v₁ (leaf k)).support := by
            have : s(v₂, u₂) ∈ (treePath hTree v₁ (leaf k)).edges := by rw [Sym2.eq_swap, hseq₂]; exact h2_right
            exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
          have hv2_cons : v₂ ∈ (SimpleGraph.Walk.cons hv1w (treePath hTree w (leaf k))).support :=
            hp_v1k ▸ hv2_in_k
          have hpr_v2 := treePath_unique hTree ((hp_v1k ▸ treePath_isPath hTree v₁ (leaf k)).takeUntil hv2_cons)
          simp only [SimpleGraph.Walk.takeUntil, hv12, ↓reduceDIte, hpw0] at hpr_v2
          have hsup := congrArg SimpleGraph.Walk.support hpr_v2
          simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
          have hhd := congrArg List.head? hsup.2
          simp [walk_head?_support] at hhd
          exact hww₀ hhd
      exact hk2 (heq' ▸ hk1)
    -- Since i₀ ∈ splitOfEdge te₁ ∩ splitOfEdge te₂, either edgeSide te₁ v₂ or edgeSide te₂ v₁!
    have hx1 : te₁.1 ∈ (treePath hTree (leaf 0) (leaf i₀)).edges := (Finset.mem_filter.mp hi₀).2
    have hx2 : te₂.1 ∈ (treePath hTree (leaf 0) (leaf i₀)).edges := (Finset.mem_filter.mp hi₀2).2
    have hv1_in : v₁ ∈ (treePath hTree (leaf 0) (leaf i₀)).support := by
      have : s(v₁, u₁) ∈ (treePath hTree (leaf 0) (leaf i₀)).edges := by rw [Sym2.eq_swap, hseq₁]; exact hx1
      exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
    have hv2_in : v₂ ∈ (treePath hTree (leaf 0) (leaf i₀)).support := by
      have : s(v₂, u₂) ∈ (treePath hTree (leaf 0) (leaf i₀)).edges := by rw [Sym2.eq_swap, hseq₂]; exact hx2
      exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ this
    have hp1 := treePath_unique hTree ((treePath_isPath hTree (leaf 0) (leaf i₀)).takeUntil hv1_in)
    have hp2 := treePath_unique hTree ((treePath_isPath hTree (leaf 0) (leaf i₀)).takeUntil hv2_in)
    rcases le_total ((treePath hTree (leaf 0) (leaf i₀)).takeUntil v₁ hv1_in).length
        ((treePath hTree (leaf 0) (leaf i₀)).takeUntil v₂ hv2_in).length with hle | hle
    · have hv1_in2 : v₁ ∈ (treePath hTree (leaf 0) v₂).support := by
        rw [← hp2]; exact mem_support_takeUntil_of_length_le _ v₁ v₂ hv1_in hv2_in hle
      have h12 : edgeSide hTree (leaf 0) te₁.1 v₂ := by
        have hspec := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) v₂) hv1_in2
        have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) v₂).takeUntil hv1_in2)
        rw [hpr] at hspec
        change te₁.1 ∈ (treePath hTree (leaf 0) v₂).edges
        rw [← hspec, SimpleGraph.Walk.edges_append]
        exact List.mem_append_left _ hv₁
      exact hv_strict hne huv₁ hseq₁ hnu₁ hv₁ hchar₁ huv₂ hseq₂ hnu₂ hv₂ hchar₂ h12 heq
    · have hv2_in1 : v₂ ∈ (treePath hTree (leaf 0) v₁).support := by
        rw [← hp1]; exact mem_support_takeUntil_of_length_le _ v₂ v₁ hv2_in hv1_in hle
      have h21 : edgeSide hTree (leaf 0) te₂.1 v₁ := by
        have hspec := SimpleGraph.Walk.take_spec (treePath hTree (leaf 0) v₁) hv2_in1
        have hpr := treePath_unique hTree ((treePath_isPath hTree (leaf 0) v₁).takeUntil hv2_in1)
        rw [hpr] at hspec
        change te₂.1 ∈ (treePath hTree (leaf 0) v₁).edges
        rw [← hspec, SimpleGraph.Walk.edges_append]
        exact List.mem_append_left _ hv₂
      exact hv_strict (Ne.symm hne) huv₂ hseq₂ hnu₂ hv₂ hchar₂ huv₁ hseq₁ hnu₁ hv₁ hchar₁ h21 heq.symm
  -- Build 𝒯 = splits of internal edges, show image of all edges = allSplits 𝒯!
  let intEdges : Finset G.edgeFinset := Finset.univ.filter fun te => ∀ i : Fin n, leaf i ∉ te.1
  let 𝒯 : Finset (Finset (Fin n)) := intEdges.image (splitOfEdge hTree leaf)
  have h𝒯 : IsLaminar 𝒯 := by
    refine ⟨?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨te, hte, rfl⟩
      exact hsplit_internal te (Finset.mem_filter.mp hte).2
    · intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨te₁, _, rfl⟩
      rcases Finset.mem_image.mp hB with ⟨te₂, _, rfl⟩
      exact hsplit_lam te₁ te₂
  -- Every edge maps into allSplits 𝒯, and every split in allSplits 𝒯 is hit!
  have hmem_all : ∀ te : G.edgeFinset, splitOfEdge hTree leaf te ∈ allSplits 𝒯 := by
    intro te
    by_cases hint : ∀ i : Fin n, leaf i ∉ te.1
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨te, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint⟩, rfl⟩)
    · push Not at hint
      rcases hint with ⟨i, hi⟩
      by_cases hi0 : i = 0
      · subst hi0; rw [hsplit_pendant0 te hi]; exact nonroot_mem_allSplits 𝒯
      · rw [hsplit_pendantI te i hi0 hi]; exact singleton_mem_allSplits 𝒯 hi0
  have hsurj_all : ∀ s ∈ allSplits 𝒯, ∃ te : G.edgeFinset, splitOfEdge hTree leaf te = s := by
    intro s hs
    rcases Finset.mem_union.mp hs with hp | hi
    · rcases Finset.mem_insert.mp hp with rfl | himg
      · -- Pendant edge at leaf 0
        have hcard1 : (G.neighborFinset (leaf 0)).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hLeafDeg 0
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset (leaf 0)).card)
        have h0v : G.Adj (leaf 0) v := (SimpleGraph.mem_neighborFinset G _ _).mp hv
        let te : G.edgeFinset := ⟨s(leaf 0, v), SimpleGraph.mem_edgeFinset.mpr h0v⟩
        exact ⟨te, hsplit_pendant0 te (Sym2.mem_mk_left _ _)⟩
      · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩
        have hi0 : i ≠ 0 := mem_nonroot_iff.mp hi
        have hcard1 : (G.neighborFinset (leaf i)).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hLeafDeg i
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset (leaf i)).card)
        have hiv : G.Adj (leaf i) v := (SimpleGraph.mem_neighborFinset G _ _).mp hv
        let te : G.edgeFinset := ⟨s(leaf i, v), SimpleGraph.mem_edgeFinset.mpr hiv⟩
        exact ⟨te, hsplit_pendantI te i hi0 (Sym2.mem_mk_left _ _)⟩
    · rcases Finset.mem_image.mp hi with ⟨te, _, rfl⟩
      exact ⟨te, rfl⟩
  let eMap : G.edgeFinset ≃ allSplits 𝒯 :=
    Equiv.ofBijective (fun te => ⟨splitOfEdge hTree leaf te, hmem_all te⟩)
      ⟨fun a b h => hsplit_inj (congrArg Subtype.val h),
       fun ⟨s, hs⟩ => let ⟨te, hte⟩ := hsurj_all s hs; ⟨te, Subtype.ext hte⟩⟩
  let len' : Finset (Fin n) → ℝ := fun s =>
    if hs : s ∈ allSplits 𝒯 then len (eMap.symm ⟨s, hs⟩) else 0
  have hlen'_nonneg : ∀ S ∈ 𝒯, 0 ≤ len' S := by
    intro S hS
    have hSall : S ∈ allSplits 𝒯 := Finset.mem_union_right _ hS
    simp only [len', hSall, ↓reduceDIte]
    let te := eMap.symm ⟨S, hSall⟩
    apply hIntNonneg te
    intro i hi
    have hte_eq : splitOfEdge hTree leaf te = S := congrArg Subtype.val (eMap.apply_symm_apply ⟨S, hSall⟩)
    by_cases hi0 : i = 0
    · subst hi0
      rw [hsplit_pendant0 te hi] at hte_eq
      exact Finset.disjoint_left.mp (disjoint_pendantSplits_internal h𝒯)
        nonroot_mem_pendantSplits (hte_eq ▸ hS)
    · rw [hsplit_pendantI te i hi0 hi] at hte_eq
      exact Finset.disjoint_left.mp (disjoint_pendantSplits_internal h𝒯)
        (singleton_mem_pendantSplits hi0) (hte_eq ▸ hS)
  refine ⟨𝒯, h𝒯, len', hlen'_nonneg, eMap, ?_, ?_⟩
  · intro e te
    exact treePathVec_eq_cutVec_splitOfEdge hTree leaf e te
  · intro e
    unfold treePathDist laminarDist
    rw [← Finset.sum_coe_sort (allSplits 𝒯)]
    refine Fintype.sum_equiv eMap _ _ fun te => ?_
    rw [treePathVec_eq_cutVec_splitOfEdge hTree leaf e te]
    have hlen_te : len' (eMap te).1 = len te := by
      simp only [len', (eMap te).2, ↓reduceDIte]
      have heta : (⟨(eMap te).1, (eMap te).2⟩ : allSplits 𝒯) = eMap te := rfl
      rw [heta, Equiv.symm_apply_apply]
    change cutVec (eMap te).1 e * len te = len' (eMap te).1 * cutVec (eMap te).1 e
    rw [hlen_te, mul_comm]

end TreeBridge

end PlaneLamanTour
