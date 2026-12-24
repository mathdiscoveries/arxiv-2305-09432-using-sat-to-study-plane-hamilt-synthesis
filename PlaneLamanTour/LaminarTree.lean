/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Basic Edge and Cut Vector Lemmas -/

lemma mkEdge_symm {n : ℕ} (a b : Fin n) (h : a ≠ b) :
    mkEdge a b h = mkEdge b a h.symm := by
  unfold mkEdge
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt.mpr (le_of_lt h1)
    simp [h1, h2]
  · have h2 : b < a := lt_of_le_of_ne (not_lt.mp h1) h.symm
    simp [h1, h2]

lemma edgeCost_symm {n : ℕ} (w : Edge n → ℝ) (a b : Fin n) :
    edgeCost w a b = edgeCost w b a := by
  unfold edgeCost
  by_cases h1 : a ≠ b
  · have h2 : b ≠ a := h1.symm
    simp [h1, h2, mkEdge_symm a b h1]
  · have h2 : ¬ b ≠ a := fun h => h1 h.symm
    simp [h1, h2]

lemma edgeCost_self {n : ℕ} (w : Edge n → ℝ) (a : Fin n) :
    edgeCost w a a = 0 := by
  simp [edgeCost]

lemma edgeCost_edge {n : ℕ} (w : Edge n → ℝ) (e : Edge n) :
    edgeCost w e.1.1 e.1.2 = w e := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  simp [edgeCost, hne, mkEdge, e.2]

lemma cutVec_eq_ite {n : ℕ} (S : Finset (Fin n)) (e : Edge n) :
    cutVec S e = if (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then 1 else 0 := rfl

lemma cutVec_mkEdge {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) (h : a ≠ b) :
    cutVec S (mkEdge a b h) = if (a ∈ S) ≠ (b ∈ S) then 1 else 0 := by
  unfold mkEdge cutVec
  by_cases hab : a < b
  · simp [hab]
  · simp only [hab, ↓reduceDIte]
    by_cases h1 : a ∈ S <;> by_cases h2 : b ∈ S <;> simp [h1, h2]

lemma edgeCost_cutVec {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    edgeCost (cutVec S) a b = if (a ∈ S) ≠ (b ∈ S) then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp [edgeCost]
  · simp [edgeCost, h, cutVec_mkEdge]

lemma cutVec_compl {n : ℕ} (S : Finset (Fin n)) :
    cutVec (Finset.univ \ S) = cutVec S := by
  ext e
  simp only [cutVec, Finset.mem_sdiff, Finset.mem_univ, true_and]
  by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]

lemma cutVec_empty {n : ℕ} : cutVec (∅ : Finset (Fin n)) = 0 := by
  ext e; simp [cutVec]

lemma cutVec_univ {n : ℕ} : cutVec (Finset.univ : Finset (Fin n)) = 0 := by
  ext e; simp [cutVec]

/-! ### Laminar Split Systems on `Fin n \ {0}` -/

/-- The non-root leaves `Fin n \ {0}`. -/
def nonroot {n : ℕ} [NeZero n] : Finset (Fin n) :=
  Finset.univ.erase 0

/-- An internal split is a subset `S ⊆ Fin n \ {0}` with `2 ≤ |S| ≤ n - 2`. -/
def IsInternalSplit {n : ℕ} [NeZero n] (S : Finset (Fin n)) : Prop :=
  S ⊆ nonroot ∧ 2 ≤ S.card ∧ S.card ≤ n - 2

/-- A laminar family of internal splits: every member is an internal split and any two
members are either disjoint or nested. -/
def IsLaminar {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n))) : Prop :=
  (∀ S ∈ 𝒯, IsInternalSplit S) ∧
  (∀ A ∈ 𝒯, ∀ B ∈ 𝒯, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A)

/-- The `n` pendant splits rooted at `0`: `Fin n \ {0}` and `{i}` for each `i ≠ 0`. -/
def pendantSplits {n : ℕ} [NeZero n] : Finset (Finset (Fin n)) :=
  insert nonroot (nonroot.image fun i => {i})

/-- All splits of a laminar tree topology `𝒯`: the `n` pendant splits plus `𝒯`. -/
def allSplits {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  pendantSplits ∪ 𝒯

/-- The tree distance vector induced by edge lengths `len` on `allSplits 𝒯`. -/
def laminarDist {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n)))
    (len : Finset (Fin n) → ℝ) : Edge n → ℝ :=
  fun e => ∑ s ∈ allSplits 𝒯, len s * cutVec s e

/-- Linear span `L_𝒯 ⊆ ℝ^E` of the cut vectors of `allSplits 𝒯`. -/
def laminarSpace {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n))) :
    Submodule ℝ (Edge n → ℝ) :=
  Submodule.span ℝ (cutVec '' (allSplits 𝒯 : Set (Finset (Fin n))))

lemma card_nonroot {n : ℕ} [NeZero n] : (nonroot (n := n)).card = n - 1 := by
  simp [nonroot]

lemma zero_notMem_nonroot {n : ℕ} [NeZero n] : (0 : Fin n) ∉ nonroot := by
  simp [nonroot]

lemma mem_nonroot_iff {n : ℕ} [NeZero n] {i : Fin n} : i ∈ nonroot ↔ i ≠ 0 := by
  simp [nonroot]

lemma nonroot_mem_pendantSplits {n : ℕ} [NeZero n] :
    (nonroot (n := n)) ∈ pendantSplits :=
  Finset.mem_insert_self _ _

lemma singleton_mem_pendantSplits {n : ℕ} [NeZero n] {i : Fin n} (hi : i ≠ 0) :
    ({i} : Finset (Fin n)) ∈ pendantSplits :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, mem_nonroot_iff.mpr hi, rfl⟩)

lemma nonroot_mem_allSplits {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n))) :
    nonroot ∈ allSplits 𝒯 :=
  Finset.mem_union_left _ nonroot_mem_pendantSplits

lemma singleton_mem_allSplits {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n)))
    {i : Fin n} (hi : i ≠ 0) : ({i} : Finset (Fin n)) ∈ allSplits 𝒯 :=
  Finset.mem_union_left _ (singleton_mem_pendantSplits hi)

lemma mem_allSplits_subset_nonroot {n : ℕ} [NeZero n] {𝒯 : Finset (Finset (Fin n))}
    (h𝒯 : IsLaminar 𝒯) {s : Finset (Fin n)} (hs : s ∈ allSplits 𝒯) :
    s ⊆ nonroot := by
  rcases Finset.mem_union.mp hs with hp | hi
  · rcases Finset.mem_insert.mp hp with rfl | himg
    · exact Finset.Subset.refl _
    · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩
      exact Finset.singleton_subset_iff.mpr hi
  · exact (h𝒯.1 s hi).1

lemma zero_notMem_of_mem_allSplits {n : ℕ} [NeZero n] {𝒯 : Finset (Finset (Fin n))}
    (h𝒯 : IsLaminar 𝒯) {s : Finset (Fin n)} (hs : s ∈ allSplits 𝒯) :
    (0 : Fin n) ∉ s :=
  fun h0 => zero_notMem_nonroot (mem_allSplits_subset_nonroot h𝒯 hs h0)

lemma mem_allSplits_nonempty {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {s : Finset (Fin n)} (hs : s ∈ allSplits 𝒯) : s.Nonempty := by
  rcases Finset.mem_union.mp hs with hp | hi
  · rcases Finset.mem_insert.mp hp with rfl | himg
    · rw [← Finset.card_pos, card_nonroot]; omega
    · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
      exact Finset.singleton_nonempty i
  · rw [← Finset.card_pos]; have := (h𝒯.1 s hi).2.1; omega

lemma allSplits_laminar {n : ℕ} [NeZero n] {𝒯 : Finset (Finset (Fin n))}
    (h𝒯 : IsLaminar 𝒯) {A B : Finset (Fin n)}
    (hA : A ∈ allSplits 𝒯) (hB : B ∈ allSplits 𝒯) :
    Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
  have hSubA := mem_allSplits_subset_nonroot h𝒯 hA
  have hSubB := mem_allSplits_subset_nonroot h𝒯 hB
  rcases Finset.mem_union.mp hA with hpA | hiA <;>
  rcases Finset.mem_union.mp hB with hpB | hiB
  · rcases Finset.mem_insert.mp hpA with rfl | h1
    · exact Or.inr (Or.inr hSubB)
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      by_cases hi : i ∈ B
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hi))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr hi)
  · rcases Finset.mem_insert.mp hpA with rfl | h1
    · exact Or.inr (Or.inr hSubB)
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      by_cases hi : i ∈ B
      · exact Or.inr (Or.inl (Finset.singleton_subset_iff.mpr hi))
      · exact Or.inl (Finset.disjoint_singleton_left.mpr hi)
  · rcases Finset.mem_insert.mp hpB with rfl | h2
    · exact Or.inr (Or.inl hSubA)
    · rcases Finset.mem_image.mp h2 with ⟨j, _, rfl⟩
      by_cases hj : j ∈ A
      · exact Or.inr (Or.inr (Finset.singleton_subset_iff.mpr hj))
      · exact Or.inl (Finset.disjoint_singleton_right.mpr hj)
  · exact h𝒯.2 A hiA B hiB

lemma card_pendantSplits {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (pendantSplits (n := n)).card = n := by
  unfold pendantSplits
  have hnotmem : nonroot (n := n) ∉ nonroot.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    have hc := congrArg Finset.card hi
    simp only [Finset.card_singleton, card_nonroot] at hc
    omega
  rw [Finset.card_insert_of_notMem hnotmem]
  have hinj : Set.InjOn (fun i : Fin n => ({i} : Finset (Fin n))) (nonroot (n := n) : Set (Fin n)) := by
    intro a _ b _ hab
    exact Finset.singleton_injective hab
  rw [Finset.card_image_of_injOn hinj, card_nonroot]
  omega

lemma disjoint_pendantSplits_internal {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    Disjoint pendantSplits 𝒯 := by
  rw [Finset.disjoint_left]
  intro s hs hT
  have ⟨_, h2, hn2⟩ := h𝒯.1 s hT
  rcases Finset.mem_insert.mp hs with rfl | himg
  · rw [card_nonroot] at h2 hn2; omega
  · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
    simp at h2

lemma card_allSplits {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    (allSplits 𝒯).card = n + 𝒯.card := by
  rw [allSplits, Finset.card_union_of_disjoint (disjoint_pendantSplits_internal h𝒯),
    card_pendantSplits hn]

/-! ### Minimal Strict Superset and Maximal Strict Subsets (Children) -/

/-- Strict supersets of `s` inside `allSplits 𝒯`. -/
def strictSupersets {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n)))
    (s : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (allSplits 𝒯).filter fun t => s ⊂ t

/-- Maximal strict subsets (children) of `U` inside `allSplits 𝒯`. -/
def children {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n)))
    (U : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (allSplits 𝒯).filter fun c => c ⊂ U ∧ ∀ t ∈ allSplits 𝒯, c ⊂ t → t ⊂ U → False

lemma exists_minimal_strictSuperset {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {s : Finset (Fin n)} (hs : s ∈ allSplits 𝒯) (hne : s ≠ nonroot) :
    ∃ P ∈ allSplits 𝒯, s ⊂ P ∧ ∀ t ∈ allSplits 𝒯, s ⊂ t → P ⊆ t := by
  have hne_sup : (strictSupersets 𝒯 s).Nonempty := by
    refine ⟨nonroot, Finset.mem_filter.mpr ⟨nonroot_mem_allSplits 𝒯, ?_⟩⟩
    exact ssubset_iff_subset_ne.mpr ⟨mem_allSplits_subset_nonroot h𝒯 hs, hne⟩
  obtain ⟨P, hPmem, hPmin⟩ :=
    Finset.exists_min_image (strictSupersets 𝒯 s) Finset.card hne_sup
  rcases Finset.mem_filter.mp hPmem with ⟨hPall, hsP⟩
  refine ⟨P, hPall, hsP, fun t ht hst => ?_⟩
  have htmem : t ∈ strictSupersets 𝒯 s := Finset.mem_filter.mpr ⟨ht, hst⟩
  have hcard : P.card ≤ t.card := hPmin t htmem
  rcases allSplits_laminar h𝒯 hPall ht with hdisj | hPt | htP
  · exfalso
    have hsub : s ⊆ P ∩ t := Finset.subset_inter hsP.1 hst.1
    rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj] at hsub
    have hsempty : s = ∅ := Finset.subset_empty.mp hsub
    rcases Finset.mem_union.mp hs with hp | hi
    · rcases Finset.mem_insert.mp hp with rfl | himg
      · exact hne rfl
      · rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
        exact Finset.singleton_ne_empty i (hi.trans hsempty)
    · have := (h𝒯.1 s hi).2.1; rw [hsempty] at this; simp at this
  · exact hPt
  · exact (Finset.eq_of_subset_of_card_le htP hcard).symm ▸ Finset.Subset.refl P

lemma exists_child_containing {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {U : Finset (Fin n)} (hU : U ∈ allSplits 𝒯) (hU2 : 2 ≤ U.card)
    {x : Fin n} (hx : x ∈ U) :
    ∃ c ∈ children 𝒯 U, x ∈ c := by
  let S := (allSplits 𝒯).filter fun c => c ⊂ U ∧ x ∈ c
  have hSne : S.Nonempty := by
    have hx0 : x ≠ 0 := fun h0 => zero_notMem_of_mem_allSplits h𝒯 hU (h0 ▸ hx)
    refine ⟨{x}, Finset.mem_filter.mpr ⟨singleton_mem_allSplits 𝒯 hx0, ?_, Finset.mem_singleton_self x⟩⟩
    refine ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, ?_⟩
    intro heq; rw [← heq] at hU2; simp at hU2
  obtain ⟨c, hcS, hcmax⟩ := Finset.exists_max_image S Finset.card hSne
  rcases Finset.mem_filter.mp hcS with ⟨hcall, hcU, hxc⟩
  refine ⟨c, Finset.mem_filter.mpr ⟨hcall, hcU, fun t ht hct htU => ?_⟩, hxc⟩
  have htS : t ∈ S := Finset.mem_filter.mpr ⟨ht, htU, hct.1 hxc⟩
  have hle := hcmax t htS
  have hlt := Finset.card_lt_card hct
  omega

lemma children_pairwise_disjoint {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) {U : Finset (Fin n)} :
    (children 𝒯 U : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro A hA B hB hAB
  rcases Finset.mem_filter.mp hA with ⟨hAall, hAU, hAmax⟩
  rcases Finset.mem_filter.mp hB with ⟨hBall, hBU, hBmax⟩
  rcases allSplits_laminar h𝒯 hAall hBall with hdisj | hsub | hsup
  · exact hdisj
  · exact False.elim (hAmax B hBall (ssubset_iff_subset_ne.mpr ⟨hsub, hAB⟩) hBU)
  · exact False.elim (hBmax A hAall (ssubset_iff_subset_ne.mpr ⟨hsup, hAB.symm⟩) hAU)

lemma biUnion_children {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {U : Finset (Fin n)} (hU : U ∈ allSplits 𝒯) (hU2 : 2 ≤ U.card) :
    (children 𝒯 U).biUnion id = U := by
  ext x
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨c, hc, hxc⟩
    exact (Finset.mem_filter.mp hc).2.1.1 hxc
  · intro hx
    exact exists_child_containing h𝒯 hU hU2 hx

lemma card_children_ge_two {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {U : Finset (Fin n)} (hU : U ∈ allSplits 𝒯) (hU2 : 2 ≤ U.card) :
    2 ≤ (children 𝒯 U).card := by
  have hne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c₁, hc₁, hxc₁⟩ := exists_child_containing h𝒯 hU hU2 hx
  have hc₁U : c₁ ⊂ U := (Finset.mem_filter.mp hc₁).2.1
  obtain ⟨y, hyU, hyc₁⟩ := Finset.exists_of_ssubset hc₁U
  obtain ⟨c₂, hc₂, hyc₂⟩ := exists_child_containing h𝒯 hU hU2 hyU
  have hne_c : c₁ ≠ c₂ := fun h => hyc₁ (h ▸ hyc₂)
  exact Finset.one_lt_card.mpr ⟨c₁, hc₁, c₂, hc₂, hne_c⟩

lemma mem_children_iff_minimal_superset {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {c U : Finset (Fin n)} (hc : c ∈ allSplits 𝒯) (hU : U ∈ allSplits 𝒯) :
    c ∈ children 𝒯 U ↔ (c ⊂ U ∧ ∀ t ∈ allSplits 𝒯, c ⊂ t → U ⊆ t) := by
  constructor
  · intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, hcU, hmax⟩
    refine ⟨hcU, fun t ht hct => ?_⟩
    rcases allSplits_laminar h𝒯 hU ht with hdisj | hUt | htU
    · exfalso
      have hne_c : c.Nonempty := by
        rcases Finset.mem_union.mp hc with hp | hi
        · rcases Finset.mem_insert.mp hp with rfl | himg
          · exfalso
            exact (not_lt.mpr (Finset.card_le_card (mem_allSplits_subset_nonroot h𝒯 hU)))
              (Finset.card_lt_card hcU)
          · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
            exact Finset.singleton_nonempty i
        · exact Finset.card_pos.mp (by have := (h𝒯.1 c hi).2.1; omega)
      obtain ⟨x, hxc⟩ := hne_c
      exact Finset.disjoint_left.mp hdisj (hcU.1 hxc) (hct.1 hxc)
    · exact hUt
    · by_cases heq : t = U
      · exact heq ▸ Finset.Subset.refl U
      · exact False.elim (hmax t ht hct (ssubset_iff_subset_ne.mpr ⟨htU, heq⟩))
  · rintro ⟨hcU, hmin⟩
    refine Finset.mem_filter.mpr ⟨hc, hcU, fun t ht hct htU => ?_⟩
    have hUt := hmin t ht hct
    exact (lt_irrefl U.card) (lt_of_le_of_lt (Finset.card_le_card hUt) (Finset.card_lt_card htU))

/-! ### Explicit 4-Term Left Inverse and Linear Independence of Cut Vectors -/

/-- For `n ≥ 3` and a laminar family `𝒯`, every split `s ∈ allSplits 𝒯` admits a linear functional extracting its coordinate
from any linear combination of `{cutVec t | t ∈ allSplits 𝒯}`. -/
theorem exists_dual_coord {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {s : Finset (Fin n)} (hs : s ∈ allSplits 𝒯) :
    ∃ φ : (Edge n → ℝ) →ₗ[ℝ] ℝ,
      φ (cutVec s) = 1 ∧ ∀ t ∈ allSplits 𝒯, t ≠ s → φ (cutVec t) = 0 := by
  -- Helper linear map: evaluate edgeCost at `(a, b)`
  let ev (a b : Fin n) : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun d => edgeCost d a b
      map_add' := fun d₁ d₂ => by
        unfold edgeCost; split_ifs <;> simp
      map_smul' := fun r d => by
        unfold edgeCost; split_ifs <;> simp }
  by_cases hnr : s = nonroot
  · -- Case 1: s = nonroot
    subst hnr
    have hU2 : 2 ≤ (nonroot (n := n)).card := by rw [card_nonroot]; omega
    obtain ⟨M₁, hM₁c, _⟩ := exists_child_containing h𝒯 (nonroot_mem_allSplits 𝒯) hU2
      (Finset.card_pos.mp (by omega : 0 < (nonroot (n := n)).card)).choose_spec
    rcases Finset.mem_filter.mp hM₁c with ⟨hM₁all, hM₁sub, hM₁max⟩
    obtain ⟨j, hjM₁⟩ := mem_allSplits_nonempty hn h𝒯 hM₁all
    obtain ⟨k, hknr, hkM₁⟩ := Finset.exists_of_ssubset hM₁sub
    let φ : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
      ((1 : ℝ) / 2) • (ev 0 j + ev 0 k - ev j k)
    have hφ : ∀ t ∈ allSplits 𝒯,
        φ (cutVec t) = if j ∈ t ∧ k ∈ t then 1 else 0 := by
      intro t ht
      have h0t : (0 : Fin n) ∉ t := zero_notMem_of_mem_allSplits h𝒯 ht
      simp only [φ, ev, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.coe_mk, AddHom.coe_mk, edgeCost_cutVec, h0t, smul_eq_mul]
      by_cases hjt : j ∈ t <;> by_cases hkt : k ∈ t <;> simp [hjt, hkt] <;> norm_num
    refine ⟨φ, ?_, fun t ht hts => ?_⟩
    · rw [hφ nonroot (nonroot_mem_allSplits 𝒯), if_pos ⟨hM₁sub.1 hjM₁, hknr⟩]
    · rw [hφ t ht, if_neg]
      rintro ⟨hjt, hkt⟩
      rcases allSplits_laminar h𝒯 hM₁all ht with hdisj | hM₁t | htM₁
      · exact Finset.disjoint_left.mp hdisj hjM₁ hjt
      · have hM₁lt : M₁ ⊂ t := ssubset_iff_subset_ne.mpr ⟨hM₁t, fun h => hkM₁ (h ▸ hkt)⟩
        have htnr : t ⊂ nonroot := ssubset_iff_subset_ne.mpr ⟨mem_allSplits_subset_nonroot h𝒯 ht, hts⟩
        exact hM₁max t ht hM₁lt htnr
      · exact hkM₁ (htM₁ hkt)
  · -- s ≠ nonroot, so s has a minimal strict superset P
    obtain ⟨P, hPall, hsP, hPmin⟩ := exists_minimal_strictSuperset h𝒯 hs hnr
    obtain ⟨k, hkP, hks⟩ := Finset.exists_of_ssubset hsP
    by_cases hs1 : s.card = 1
    · -- Case 2: s = {i}
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs1
      let φ : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
        ((1 : ℝ) / 2) • (ev 0 i + ev i k - ev 0 k)
      have hφ : ∀ t ∈ allSplits 𝒯,
          φ (cutVec t) = if i ∈ t ∧ k ∉ t then 1 else 0 := by
        intro t ht
        have h0t : (0 : Fin n) ∉ t := zero_notMem_of_mem_allSplits h𝒯 ht
        simp only [φ, ev, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk, edgeCost_cutVec, h0t, smul_eq_mul]
        by_cases hit : i ∈ t <;> by_cases hkt : k ∈ t <;> simp [hit, hkt] <;> norm_num
      refine ⟨φ, ?_, fun t ht hts => ?_⟩
      · rw [hφ {i} hs, if_pos ⟨Finset.mem_singleton_self i, hks⟩]
      · rw [hφ t ht, if_neg]
        rintro ⟨hit, hkt⟩
        have hsub : {i} ⊂ t :=
          ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hit, Ne.symm hts⟩
        exact hkt (hPmin t ht hsub hkP)
    · -- Case 3: internal split 2 ≤ s.card
      have hsne := mem_allSplits_nonempty hn h𝒯 hs
      have hs2 : 2 ≤ s.card := by
        have hpos := Finset.card_pos.mpr hsne
        omega
      obtain ⟨x₀, hx₀⟩ := hsne
      obtain ⟨M₁, hM₁c, _⟩ := exists_child_containing h𝒯 hs hs2 hx₀
      rcases Finset.mem_filter.mp hM₁c with ⟨hM₁all, hM₁sub, hM₁max⟩
      obtain ⟨i, hiM₁⟩ := mem_allSplits_nonempty hn h𝒯 hM₁all
      obtain ⟨j, hjs, hjM₁⟩ := Finset.exists_of_ssubset hM₁sub
      let φ : (Edge n → ℝ) →ₗ[ℝ] ℝ :=
        ((1 : ℝ) / 2) • (ev 0 i + ev j k - ev i j - ev 0 k)
      have hφ : ∀ t ∈ allSplits 𝒯,
          φ (cutVec t) = if i ∈ t ∧ j ∈ t ∧ k ∉ t then 1 else 0 := by
        intro t ht
        have h0t : (0 : Fin n) ∉ t := zero_notMem_of_mem_allSplits h𝒯 ht
        have hno011 : ¬ (i ∉ t ∧ j ∈ t ∧ k ∈ t) := by
          rintro ⟨hit, hjt, hkt⟩
          rcases allSplits_laminar h𝒯 hs ht with hdisj | hst | hts
          · exact Finset.disjoint_left.mp hdisj hjs hjt
          · exact hit (hst (hM₁sub.1 hiM₁))
          · exact hks (hts hkt)
        simp only [φ, ev, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.coe_mk, AddHom.coe_mk, edgeCost_cutVec, h0t, smul_eq_mul]
        by_cases hit : i ∈ t <;> by_cases hjt : j ∈ t <;> by_cases hkt : k ∈ t
        · simp [hit, hjt, hkt]
        · simp [hit, hjt, hkt]; norm_num
        · simp [hit, hjt, hkt]
        · simp [hit, hjt, hkt]
        · exact False.elim (hno011 ⟨hit, hjt, hkt⟩)
        · simp [hit, hjt, hkt]
        · simp [hit, hjt, hkt]
        · simp [hit, hjt, hkt]
      refine ⟨φ, ?_, fun t ht hts => ?_⟩
      · rw [hφ s hs]; simp [hM₁sub.1 hiM₁, hjs, hks]
      · rw [hφ t ht]; simp only [ite_eq_right_iff]
        rintro ⟨hit, hjt, hkt⟩
        exfalso
        rcases allSplits_laminar h𝒯 hs ht with hdisj | hst | hts_sub
        · exact Finset.disjoint_left.mp hdisj hjs hjt
        · have hslt : s ⊂ t := ssubset_iff_subset_ne.mpr ⟨hst, Ne.symm hts⟩
          exact hkt (hPmin t ht hslt hkP)
        · have htlts : t ⊂ s := ssubset_iff_subset_ne.mpr ⟨hts_sub, hts⟩
          rcases allSplits_laminar h𝒯 hM₁all ht with hdisj2 | hM₁t | htM₁
          · exact Finset.disjoint_left.mp hdisj2 hiM₁ hit
          · have hM₁lt : M₁ ⊂ t :=
              ssubset_iff_subset_ne.mpr ⟨hM₁t, fun h => hjM₁ (h ▸ hjt)⟩
            exact hM₁max t ht hM₁lt htlts
          · exact hjM₁ (htM₁ hjt)

/-- For `n ≥ 3` and a laminar family `𝒯`, the cut vectors of `allSplits 𝒯` are linearly independent over `ℝ`. -/
theorem cutVec_linearIndependent {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    LinearIndependent ℝ (fun s : allSplits 𝒯 => cutVec s.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg s
  obtain ⟨φ, hφs, hφother⟩ := exists_dual_coord hn h𝒯 s.2
  have h0 : φ (∑ t : allSplits 𝒯, g t • cutVec t.1) = 0 := by rw [hg, map_zero]
  rw [map_sum] at h0
  have hsum : ∑ t : allSplits 𝒯, φ (g t • cutVec t.1) = g s := by
    rw [Finset.sum_eq_single s]
    · rw [map_smul, hφs, smul_eq_mul, mul_one]
    · intro t _ hts
      rw [map_smul, hφother t.1 t.2 (Subtype.coe_ne_coe.mpr hts), smul_eq_mul, mul_zero]
    · intro hs'; exact False.elim (hs' (Finset.mem_univ s))
  linarith

/-! ### Cardinality Bound, Trivalence, and Degree-r Balanced Split Identity -/

/-- Internal nodes of the laminar tree `allSplits 𝒯` (splits of size `≥ 2`). -/
def internalNodes {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  insert nonroot 𝒯

lemma card_internalNodes {n : ℕ} [NeZero n] {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    (internalNodes 𝒯).card = 1 + 𝒯.card := by
  have hnotmem : nonroot ∉ 𝒯 :=
    Finset.disjoint_left.mp (disjoint_pendantSplits_internal h𝒯) nonroot_mem_pendantSplits
  rw [internalNodes, Finset.card_insert_of_notMem hnotmem]
  omega

lemma biUnion_children_internalNodes {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    (internalNodes 𝒯).biUnion (children 𝒯) = (allSplits 𝒯).erase nonroot := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · rintro ⟨U, hU, hcU⟩
    rcases Finset.mem_filter.mp hcU with ⟨hcall, hlt, _⟩
    refine ⟨?_, hcall⟩
    intro heq
    subst heq
    have hUsub : U ⊆ nonroot := by
      rcases Finset.mem_insert.mp hU with rfl | hT
      · exact Finset.Subset.refl _
      · exact (h𝒯.1 U hT).1
    exact (not_lt.mpr (Finset.card_le_card hUsub)) (Finset.card_lt_card hlt)
  · rintro ⟨hcne, hcall⟩
    obtain ⟨P, hPall, hcP, hPmin⟩ := exists_minimal_strictSuperset h𝒯 hcall hcne
    have hPin : P ∈ internalNodes 𝒯 := by
      rcases Finset.mem_union.mp hPall with hp | hT
      · rcases Finset.mem_insert.mp hp with rfl | himg
        · exact Finset.mem_insert_self _ _
        · exfalso
          rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
          have hcpos := Finset.card_pos.mpr (mem_allSplits_nonempty hn h𝒯 hcall)
          have hlt := Finset.card_lt_card hcP
          rw [Finset.card_singleton] at hlt; omega
      · exact Finset.mem_insert_of_mem hT
    exact ⟨P, hPin, (mem_children_iff_minimal_superset h𝒯 hcall hPall).mpr ⟨hcP, hPmin⟩⟩

lemma children_disjoint_of_ne {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    (internalNodes 𝒯 : Set (Finset (Fin n))).PairwiseDisjoint (children 𝒯) := by
  intro U₁ hU₁ U₂ hU₂ hne
  change Disjoint (children 𝒯 U₁) (children 𝒯 U₂)
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  have hcall : c ∈ allSplits 𝒯 := (Finset.mem_filter.mp hc₁).1
  have hU₁all : U₁ ∈ allSplits 𝒯 := by
    rcases Finset.mem_insert.mp hU₁ with rfl | hT
    · exact nonroot_mem_allSplits 𝒯
    · exact Finset.mem_union_right _ hT
  have hU₂all : U₂ ∈ allSplits 𝒯 := by
    rcases Finset.mem_insert.mp hU₂ with rfl | hT
    · exact nonroot_mem_allSplits 𝒯
    · exact Finset.mem_union_right _ hT
  have h1 := (mem_children_iff_minimal_superset h𝒯 hcall hU₁all).mp hc₁
  have h2 := (mem_children_iff_minimal_superset h𝒯 hcall hU₂all).mp hc₂
  exact hne (Finset.Subset.antisymm (h1.2 U₂ hU₂all h2.1) (h2.2 U₁ hU₁all h1.1))

/-- Degree-sum identity for `n ≥ 3` and a laminar family `𝒯`:
`∑_{U ∈ internalNodes 𝒯} |children 𝒯 U| = n - 1 + |𝒯|`. -/
theorem sum_card_children {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    ∑ U ∈ internalNodes 𝒯, (children 𝒯 U).card = n - 1 + 𝒯.card := by
  rw [← Finset.card_biUnion (children_disjoint_of_ne h𝒯),
    biUnion_children_internalNodes hn h𝒯,
    Finset.card_erase_of_mem (nonroot_mem_allSplits 𝒯),
    card_allSplits hn h𝒯]
  omega

/-- For `n ≥ 3`, every laminar family of internal splits on `Fin n` has at most `n - 3` splits. -/
theorem laminar_card_le {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    𝒯.card ≤ n - 3 := by
  have hge : ∀ U ∈ internalNodes 𝒯, 2 ≤ (children 𝒯 U).card := by
    intro U hU
    rcases Finset.mem_insert.mp hU with rfl | hT
    · exact card_children_ge_two h𝒯 (nonroot_mem_allSplits 𝒯) (by rw [card_nonroot]; omega)
    · exact card_children_ge_two h𝒯 (Finset.mem_union_right _ hT) (h𝒯.1 U hT).2.1
  have hsum := Finset.sum_le_sum hge
  rw [Finset.sum_const, smul_eq_mul, card_internalNodes h𝒯, sum_card_children hn h𝒯] at hsum
  omega

/-- For `n ≥ 3` and a laminar family `𝒯` with `|𝒯| < n - 3`, some internal node `U` has at least 3 children. -/
theorem exists_node_three_children {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) (hlt : 𝒯.card < n - 3) :
    ∃ U ∈ internalNodes 𝒯, 3 ≤ (children 𝒯 U).card := by
  by_contra h
  push_neg at h
  have hle : ∑ U ∈ internalNodes 𝒯, (children 𝒯 U).card ≤ ∑ _U ∈ internalNodes 𝒯, 2 :=
    Finset.sum_le_sum fun U hU => Nat.le_of_lt_succ (h U hU)
  rw [Finset.sum_const, smul_eq_mul, card_internalNodes h𝒯, sum_card_children hn h𝒯] at hle
  omega

/-- Balanced degree-`r` split theorem: for `n ≥ 3` and a laminar family `𝒯` with
`|𝒯| < n - 3`, there exist `r ≥ 4` and, for every pair `i < j` in `Fin r`, an internal split
`S_{ij} ∉ allSplits 𝒯` whose insertion into `𝒯` stays laminar, such that
`∑_{i < j} cutVec S_{ij} ∈ laminarSpace 𝒯`. -/
theorem exists_balanced_splits_of_nonmaximal {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) (hlt : 𝒯.card < n - 3) :
    ∃ (r : ℕ) (_hr : 4 ≤ r) (pairSplit : Fin r → Fin r → Finset (Fin n)),
      (∀ i j : Fin r, i < j →
        IsInternalSplit (pairSplit i j) ∧
        pairSplit i j ∉ allSplits 𝒯 ∧
        IsLaminar (insert (pairSplit i j) 𝒯)) ∧
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (pairSplit i j))
        ∈ laminarSpace 𝒯 := by
  obtain ⟨U, hUin, hU3⟩ := exists_node_three_children hn h𝒯 hlt
  have hUall : U ∈ allSplits 𝒯 := by
    rcases Finset.mem_insert.mp hUin with rfl | hT
    · exact nonroot_mem_allSplits 𝒯
    · exact Finset.mem_union_right _ hT
  have hU2 : 2 ≤ U.card := by
    rcases Finset.mem_insert.mp hUin with rfl | hT
    · rw [card_nonroot]; omega
    · exact (h𝒯.1 U hT).2.1
  let k := (children 𝒯 U).card
  have hk3 : 3 ≤ k := hU3
  let eC : Fin k ≃ (children 𝒯 U) := (Fintype.equivFinOfCardEq (Fintype.card_coe (children 𝒯 U))).symm
  let r := k + 1
  have hr4 : 4 ≤ r := by omega
  -- Branches B_0, ..., B_{k-1} are the children of U; B_k = univ \ U
  let B : Fin r → Finset (Fin n) := fun i =>
    if hi : i.val < k then (eC ⟨i.val, hi⟩).1 else Finset.univ \ U
  -- Basic properties of B
  have hB_mem : ∀ i : Fin r, (hi : i.val < k) → B i ∈ children 𝒯 U := by
    intro i hi; simp [B, hi]
  have hB_last : ∀ i : Fin r, ¬ i.val < k → B i = Finset.univ \ U := by
    intro i hi; simp [B, hi]
  have hB_nonempty : ∀ i : Fin r, (B i).Nonempty := by
    intro i
    by_cases hi : i.val < k
    · exact mem_allSplits_nonempty hn h𝒯 (Finset.mem_filter.mp (hB_mem i hi)).1
    · rw [hB_last i hi]
      exact ⟨0, Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, zero_notMem_of_mem_allSplits h𝒯 hUall⟩⟩
  have hB_disj : ∀ i j : Fin r, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · have hne : (eC ⟨i.val, hi⟩).1 ≠ (eC ⟨j.val, hj⟩).1 := by
        intro heq
        have hsub : eC ⟨i.val, hi⟩ = eC ⟨j.val, hj⟩ := Subtype.ext heq
        have hfin : (⟨i.val, hi⟩ : Fin k) = ⟨j.val, hj⟩ := eC.injective hsub
        exact hij (Fin.ext (by simpa using congrArg Fin.val hfin))
      have hBi : B i = (eC ⟨i.val, hi⟩).1 := by simp [B, hi]
      have hBj : B j = (eC ⟨j.val, hj⟩).1 := by simp [B, hj]
      rw [hBi, hBj]
      exact children_pairwise_disjoint h𝒯 (eC ⟨i.val, hi⟩).2 (eC ⟨j.val, hj⟩).2 hne
    · rw [hB_last j hj, Finset.disjoint_right]
      intro x hx hxi
      have hsub : B i ⊆ U := (Finset.mem_filter.mp (hB_mem i hi)).2.1.1
      exact (Finset.mem_sdiff.mp hx).2 (hsub hxi)
    · rw [hB_last i hi, Finset.disjoint_left]
      intro x hx hxj
      have hsub : B j ⊆ U := (Finset.mem_filter.mp (hB_mem j hj)).2.1.1
      exact (Finset.mem_sdiff.mp hx).2 (hsub hxj)
    · exfalso; exact hij (Fin.ext (by omega))
  have hB_cover : ∀ x : Fin n, ∃ i : Fin r, x ∈ B i := by
    intro x
    by_cases hxU : x ∈ U
    · rw [← biUnion_children h𝒯 hUall hU2, Finset.mem_biUnion] at hxU
      rcases hxU with ⟨c, hc, hxc⟩
      let idx := eC.symm ⟨c, hc⟩
      refine ⟨⟨idx.val, by omega⟩, ?_⟩
      simp only [B, dif_pos idx.isLt]
      have h : (⟨idx.val, idx.isLt⟩ : Fin k) = idx := Fin.eta idx idx.isLt
      rw [h, Equiv.apply_symm_apply]
      exact hxc
    · refine ⟨⟨k, by omega⟩, ?_⟩
      simp only [B, dif_neg (lt_irrefl k), Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact hxU
  have hB_cutVec_mem : ∀ i : Fin r, cutVec (B i) ∈ laminarSpace 𝒯 := by
    intro i
    by_cases hi : i.val < k
    · exact Submodule.subset_span ⟨B i, (Finset.mem_filter.mp (hB_mem i hi)).1, rfl⟩
    · rw [hB_last i hi, cutVec_compl]
      exact Submodule.subset_span ⟨U, hUall, rfl⟩
  -- Define pairSplit i j (the side of B i ∪ B j not containing 0)
  let pairSplit : Fin r → Fin r → Finset (Fin n) := fun i j =>
    if (0 : Fin n) ∈ B i ∪ B j then Finset.univ \ (B i ∪ B j) else B i ∪ B j
  have hps_cutVec : ∀ i j : Fin r, cutVec (pairSplit i j) = cutVec (B i ∪ B j) := by
    intro i j
    dsimp [pairSplit]
    split_ifs
    · exact cutVec_compl (B i ∪ B j)
    · rfl
  -- Note: 0 ∈ B i iff i.val = k
  have hzero_B : ∀ i : Fin r, (0 : Fin n) ∈ B i ↔ ¬ i.val < k := by
    intro i
    constructor
    · intro h0 hi
      have hsub := (Finset.mem_filter.mp (hB_mem i hi)).2.1.1
      exact zero_notMem_of_mem_allSplits h𝒯 hUall (hsub h0)
    · intro hi
      rw [hB_last i hi]
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, zero_notMem_of_mem_allSplits h𝒯 hUall⟩
  -- For i < j, check properties of pairSplit i j
  have hps_props : ∀ i j : Fin r, i < j →
      IsInternalSplit (pairSplit i j) ∧
      pairSplit i j ∉ allSplits 𝒯 ∧
      IsLaminar (insert (pairSplit i j) 𝒯) := by
    intro i j hij
    have hi_lt : i.val < k := by omega
    have hsub_U : pairSplit i j ⊆ U := by
      dsimp [pairSplit]
      split_ifs with h0
      · intro x hx
        have hx' := (Finset.mem_sdiff.mp hx).2
        by_contra hxU
        have hj_not : ¬ j.val < k := by
          rcases Finset.mem_union.mp h0 with h0i | h0j
          · exact False.elim (((hzero_B i).mp h0i) hi_lt)
          · exact (hzero_B j).mp h0j
        exact hx' (Finset.mem_union_right _ (by rw [hB_last j hj_not]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩))
      · have hj_lt : j.val < k := by
          by_contra hjn
          exact h0 (Finset.mem_union_right _ ((hzero_B j).mpr hjn))
        exact Finset.union_subset
          (Finset.mem_filter.mp (hB_mem i hi_lt)).2.1.1
          (Finset.mem_filter.mp (hB_mem j hj_lt)).2.1.1
    -- Express pairSplit i j as union of a proper subset of children of U of size ≥ 2 and < k
    have hps_card_ge2 : 2 ≤ (pairSplit i j).card := by
      -- Always contains two disjoint nonempty branches!
      dsimp [pairSplit]
      split_ifs with h0
      · -- j.val = k, so univ \ (B i ∪ B j) = U \ B i contains 2 other children (since k ≥ 3)
        have hj_not : ¬ j.val < k := by
          rcases Finset.mem_union.mp h0 with h0i | h0j
          · exact False.elim (((hzero_B i).mp h0i) hi_lt)
          · exact (hzero_B j).mp h0j
        -- Pick two distinct indices a, b < k both ≠ i
        have hex : ∃ a b : Fin r, a.val < k ∧ b.val < k ∧ a ≠ b ∧ a ≠ i ∧ b ≠ i := by
          let S : Finset (Fin r) := Finset.univ.filter fun t => t.val < k ∧ t ≠ i
          have hScard : 2 ≤ S.card := by
            let S0 : Finset (Fin r) := Finset.univ.filter fun t => t.val < k
            have hS0 : S0.card = k := by
              have : S0 = (Finset.univ : Finset (Fin k)).map
                  ⟨fun t => ⟨t.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
                ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                constructor
                · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
                · rintro ⟨t, rfl⟩; exact t.isLt
              rw [this, Finset.card_map, Finset.card_fin]
            have hSeq : S = S0.erase i := by
              ext x; simp [S, S0, and_comm]
            have hiS0 : i ∈ S0 := by simp [S0, hi_lt]
            rw [hSeq, Finset.card_erase_of_mem hiS0, hS0]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
          rcases Finset.mem_filter.mp ha with ⟨_, hak, hai⟩
          rcases Finset.mem_filter.mp hb with ⟨_, hbk, hbi⟩
          exact ⟨a, b, hak, hbk, hab, hai, hbi⟩
        obtain ⟨a, b, hak, hbk, hab, hai, hbi⟩ := hex
        obtain ⟨xa, hxa⟩ := hB_nonempty a
        obtain ⟨xb, hxb⟩ := hB_nonempty b
        have hxa_in : xa ∈ Finset.univ \ (B i ∪ B j) := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
          rcases Finset.mem_union.mp hmem with hxi | hxj
          · exact Finset.disjoint_left.mp (hB_disj a i hai) hxa hxi
          · exact Finset.disjoint_left.mp (hB_disj a j (fun h => hj_not (h ▸ hak))) hxa hxj
        have hxb_in : xb ∈ Finset.univ \ (B i ∪ B j) := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
          rcases Finset.mem_union.mp hmem with hxi | hxj
          · exact Finset.disjoint_left.mp (hB_disj b i hbi) hxb hxi
          · exact Finset.disjoint_left.mp (hB_disj b j (fun h => hj_not (h ▸ hbk))) hxb hxj
        have hxab : xa ≠ xb := fun h => Finset.disjoint_left.mp (hB_disj a b hab) hxa (h ▸ hxb)
        exact Finset.one_lt_card.mpr ⟨xa, hxa_in, xb, hxb_in, hxab⟩
      · obtain ⟨xi, hxi⟩ := hB_nonempty i
        obtain ⟨xj, hxj⟩ := hB_nonempty j
        have hxij : xi ≠ xj :=
          fun h => Finset.disjoint_left.mp (hB_disj i j (ne_of_lt hij)) hxi (h ▸ hxj)
        exact Finset.one_lt_card.mpr ⟨xi, Finset.mem_union_left _ hxi, xj, Finset.mem_union_right _ hxj, hxij⟩
    have hps_card_le : (pairSplit i j).card ≤ n - 2 := by
      -- Its complement always contains at least 2 disjoint nonempty branches!
      have hcomp_ge2 : 2 ≤ (Finset.univ \ pairSplit i j).card := by
        dsimp [pairSplit]
        split_ifs with h0
        · rw [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
          obtain ⟨xi, hxi⟩ := hB_nonempty i
          obtain ⟨xj, hxj⟩ := hB_nonempty j
          have hxij : xi ≠ xj :=
            fun h => Finset.disjoint_left.mp (hB_disj i j (ne_of_lt hij)) hxi (h ▸ hxj)
          exact Finset.one_lt_card.mpr ⟨xi, Finset.mem_union_left _ hxi, xj, Finset.mem_union_right _ hxj, hxij⟩
        · have hj_lt : j.val < k := by
            by_contra hjn
            exact h0 (Finset.mem_union_right _ ((hzero_B j).mpr hjn))
          -- Complement contains B k (has 0) and a third child c ≠ i, j
          let S : Finset (Fin r) := Finset.univ.filter fun t => t.val < k ∧ t ≠ i ∧ t ≠ j
          have hSne : S.Nonempty := by
            let S0 : Finset (Fin r) := Finset.univ.filter fun t => t.val < k
            have hS0 : S0.card = k := by
              have : S0 = (Finset.univ : Finset (Fin k)).map
                  ⟨fun t => ⟨t.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
                ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                constructor
                · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
                · rintro ⟨t, rfl⟩; exact t.isLt
              rw [this, Finset.card_map, Finset.card_fin]
            have hsub : S0 ⊆ S ∪ {i, j} := by
              intro x hx
              by_cases hxi : x = i
              · simp [hxi]
              · by_cases hxj : x = j
                · simp [hxj]
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hxi, hxj⟩)
            have hc := Finset.card_le_card hsub
            have hcu := Finset.card_union_le S {i, j}
            have hij2 : ({i, j} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
            exact Finset.card_pos.mp (by omega)
          obtain ⟨c, hcS⟩ := hSne
          rcases Finset.mem_filter.mp hcS with ⟨_, hck, hci, hcj⟩
          let last : Fin r := ⟨k, by omega⟩
          have hcl : c ≠ last := fun h => by have hv := congrArg Fin.val h; dsimp [last] at hv; omega
          have hli : last ≠ i := fun h => by have hv := congrArg Fin.val h; dsimp [last] at hv; omega
          have hlj : last ≠ j := fun h => by have hv := congrArg Fin.val h; dsimp [last] at hv; omega
          obtain ⟨xc, hxc⟩ := hB_nonempty c
          obtain ⟨xl, hxl⟩ := hB_nonempty last
          have hxc_in : xc ∈ Finset.univ \ (B i ∪ B j) := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            rcases Finset.mem_union.mp hmem with hxi | hxj
            · exact Finset.disjoint_left.mp (hB_disj c i hci) hxc hxi
            · exact Finset.disjoint_left.mp (hB_disj c j hcj) hxc hxj
          have hxl_in : xl ∈ Finset.univ \ (B i ∪ B j) := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            rcases Finset.mem_union.mp hmem with hxi | hxj
            · exact Finset.disjoint_left.mp (hB_disj last i hli) hxl hxi
            · exact Finset.disjoint_left.mp (hB_disj last j hlj) hxl hxj
          have hxcl : xc ≠ xl := fun h => Finset.disjoint_left.mp (hB_disj c last hcl) hxc (h ▸ hxl)
          exact Finset.one_lt_card.mpr ⟨xc, hxc_in, xl, hxl_in, hxcl⟩
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (pairSplit i j))
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      omega
    have hisInt : IsInternalSplit (pairSplit i j) :=
      ⟨Finset.Subset.trans hsub_U (mem_allSplits_subset_nonroot h𝒯 hUall), hps_card_ge2, hps_card_le⟩
    -- Check that every child c ∈ children 𝒯 U is either ⊆ pairSplit i j or disjoint from pairSplit i j
    have hchild_dich : ∀ t : Fin r, (ht : t.val < k) →
        B t ⊆ pairSplit i j ∨ Disjoint (B t) (pairSplit i j) := by
      intro t ht
      dsimp [pairSplit]
      split_ifs with h0
      · by_cases hti : t = i
        · right; subst hti; rw [Finset.disjoint_right]; intro x hx; exact fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ h)
        · left
          intro x hx
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
          rcases Finset.mem_union.mp hmem with hxi | hxj
          · exact Finset.disjoint_left.mp (hB_disj t i hti) hx hxi
          · have hj_not : ¬ j.val < k := by
              rcases Finset.mem_union.mp h0 with h0i | h0j
              · exact False.elim (((hzero_B i).mp h0i) hi_lt)
              · exact (hzero_B j).mp h0j
            exact Finset.disjoint_left.mp (hB_disj t j (fun h => hj_not (h ▸ ht))) hx hxj
      · by_cases hti : t = i
        · left; subst hti; exact Finset.subset_union_left
        · by_cases htj : t = j
          · left; subst htj; exact Finset.subset_union_right
          · right
            exact Finset.disjoint_union_right.mpr ⟨hB_disj t i hti, hB_disj t j htj⟩
    -- Also pairSplit i j strictly lies between some child and U
    have hps_strict : ∃ c₁ c₂ : Fin r, c₁.val < k ∧ c₂.val < k ∧ c₁ ≠ c₂ ∧
        B c₁ ⊆ pairSplit i j ∧ Disjoint (B c₂) (pairSplit i j) := by
      dsimp [pairSplit]
      split_ifs with h0
      · -- B i is disjoint, and some other child a < k, a ≠ i is contained
        have hex : ∃ a : Fin r, a.val < k ∧ a ≠ i := by
          let S0 : Finset (Fin r) := Finset.univ.filter fun t => t.val < k
          have hS0 : S0.card = k := by
            have : S0 = (Finset.univ : Finset (Fin k)).map
                ⟨fun t => ⟨t.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
              ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
              · rintro ⟨t, rfl⟩; exact t.isLt
            rw [this, Finset.card_map, Finset.card_fin]
          have hne : (S0.erase i).Nonempty := Finset.card_pos.mp (by
            rw [Finset.card_erase_of_mem (by simp [S0, hi_lt]), hS0]; omega)
          obtain ⟨a, ha⟩ := hne
          exact ⟨a, (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2, Finset.ne_of_mem_erase ha⟩
        obtain ⟨a, hak, hai⟩ := hex
        have hda := hchild_dich a hak
        dsimp [pairSplit] at hda
        rw [if_pos h0] at hda
        have ha_sub : B a ⊆ Finset.univ \ (B i ∪ B j) := by
          rcases hda with hsub | hdisj
          · exact hsub
          · exfalso
            obtain ⟨xa, hxa⟩ := hB_nonempty a
            have hxa_in : xa ∈ Finset.univ \ (B i ∪ B j) := by
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
              rcases Finset.mem_union.mp hmem with hxi | hxj
              · exact Finset.disjoint_left.mp (hB_disj a i hai) hxa hxi
              · have hj_not : ¬ j.val < k := by
                  rcases Finset.mem_union.mp h0 with h0i | h0j
                  · exact False.elim (((hzero_B i).mp h0i) hi_lt)
                  · exact (hzero_B j).mp h0j
                exact Finset.disjoint_left.mp (hB_disj a j (fun h => hj_not (h ▸ hak))) hxa hxj
            exact Finset.disjoint_left.mp hdisj hxa hxa_in
        refine ⟨a, i, hak, hi_lt, hai, ha_sub, ?_⟩
        rw [Finset.disjoint_right]
        intro x hx hxi; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxi)
      · have hj_lt : j.val < k := by
          by_contra hjn; exact h0 (Finset.mem_union_right _ ((hzero_B j).mpr hjn))
        let S : Finset (Fin r) := Finset.univ.filter fun t => t.val < k ∧ t ≠ i ∧ t ≠ j
        have hSne : S.Nonempty := by
          let S0 : Finset (Fin r) := Finset.univ.filter fun t => t.val < k
          have hS0 : S0.card = k := by
            have : S0 = (Finset.univ : Finset (Fin k)).map
                ⟨fun t => ⟨t.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
              ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Function.Embedding.coeFn_mk]
              constructor
              · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
              · rintro ⟨t, rfl⟩; exact t.isLt
            rw [this, Finset.card_map, Finset.card_fin]
          have hsub : S0 ⊆ S ∪ {i, j} := by
            intro x hx
            by_cases hxi : x = i
            · simp [hxi]
            · by_cases hxj : x = j
              · simp [hxj]
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hxi, hxj⟩)
          have hc := Finset.card_le_card hsub
          have hcu := Finset.card_union_le S {i, j}
          have hij2 : ({i, j} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
          exact Finset.card_pos.mp (by omega)
        obtain ⟨c, hcS⟩ := hSne
        rcases Finset.mem_filter.mp hcS with ⟨_, hck, hci, hcj⟩
        refine ⟨i, c, hi_lt, hck, hci.symm, Finset.subset_union_left, ?_⟩
        exact Finset.disjoint_union_right.mpr ⟨hB_disj c i hci, hB_disj c j hcj⟩
    -- Prove pairSplit i j ∉ allSplits 𝒯
    have hps_notmem : pairSplit i j ∉ allSplits 𝒯 := by
      intro hmem
      obtain ⟨c₁, c₂, hc₁k, hc₂k, _, hBc₁_sub, hBc₂_disj⟩ := hps_strict
      have hc₁mem := hB_mem c₁ hc₁k
      have hmax₁ := (Finset.mem_filter.mp hc₁mem).2.2
      have hps_lt_U : pairSplit i j ⊂ U := by
        refine ssubset_iff_subset_ne.mpr ⟨hsub_U, fun heq => ?_⟩
        obtain ⟨x₂, hx₂⟩ := hB_nonempty c₂
        have hx₂U : x₂ ∈ U := (Finset.mem_filter.mp (hB_mem c₂ hc₂k)).2.1.1 hx₂
        exact Finset.disjoint_left.mp hBc₂_disj hx₂ (heq ▸ hx₂U)
      -- Also B c₁ ⊂ pairSplit i j because pairSplit i j contains a second child!
      have hBc₁_lt : B c₁ ⊂ pairSplit i j := by
        refine ssubset_iff_subset_ne.mpr ⟨hBc₁_sub, fun heq => ?_⟩
        dsimp [pairSplit] at heq
        split_ifs at heq with h0
        · -- univ \ (B i ∪ B j) contains 2 distinct children, can't equal a single child B c₁
          have hj_not : ¬ j.val < k := by
            rcases Finset.mem_union.mp h0 with h0i | h0j
            · exact False.elim (((hzero_B i).mp h0i) hi_lt)
            · exact (hzero_B j).mp h0j
          let S : Finset (Fin r) := Finset.univ.filter fun t => t.val < k ∧ t ≠ i ∧ t ≠ c₁
          have hSne : S.Nonempty := by
            let S0 : Finset (Fin r) := Finset.univ.filter fun t => t.val < k
            have hS0 : S0.card = k := by
              have : S0 = (Finset.univ : Finset (Fin k)).map
                  ⟨fun t => ⟨t.val, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩ := by
                ext x; simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                  Function.Embedding.coeFn_mk]
                constructor
                · intro hx; exact ⟨⟨x.val, hx⟩, rfl⟩
                · rintro ⟨t, rfl⟩; exact t.isLt
              rw [this, Finset.card_map, Finset.card_fin]
            have hsub : S0 ⊆ S ∪ {i, c₁} := by
              intro x hx
              by_cases hxi : x = i
              · simp [hxi]
              · by_cases hxc : x = c₁
                · simp [hxc]
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hxi, hxc⟩)
            have hc := Finset.card_le_card hsub
            have hcu := Finset.card_union_le S {i, c₁}
            have h2 : ({i, c₁} : Finset (Fin r)).card ≤ 2 := Finset.card_le_two
            exact Finset.card_pos.mp (by omega)
          obtain ⟨d, hdS⟩ := hSne
          rcases Finset.mem_filter.mp hdS with ⟨_, hdk, hdi, hdc⟩
          obtain ⟨xd, hxd⟩ := hB_nonempty d
          have hxd_in : xd ∈ Finset.univ \ (B i ∪ B j) := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem2 => ?_⟩
            rcases Finset.mem_union.mp hmem2 with hxi | hxj
            · exact Finset.disjoint_left.mp (hB_disj d i hdi) hxd hxi
            · exact Finset.disjoint_left.mp (hB_disj d j (fun h => hj_not (h ▸ hdk))) hxd hxj
          rw [← heq] at hxd_in
          exact Finset.disjoint_left.mp (hB_disj d c₁ hdc) hxd hxd_in
        · -- B i ∪ B j = B c₁ contradicts disjoint nonempty B i, B j
          have hne_c : c₁ ≠ i ∨ c₁ ≠ j := by
            by_cases hci : c₁ = i
            · right; rw [hci]; exact ne_of_lt hij
            · left; exact hci
          rcases hne_c with hci | hcj
          · obtain ⟨xi, hxi⟩ := hB_nonempty i
            have hxi' : xi ∈ B c₁ := heq.symm ▸ Finset.mem_union_left _ hxi
            exact Finset.disjoint_left.mp (hB_disj c₁ i hci) hxi' hxi
          · obtain ⟨xj, hxj⟩ := hB_nonempty j
            have hxj' : xj ∈ B c₁ := heq.symm ▸ Finset.mem_union_right _ hxj
            exact Finset.disjoint_left.mp (hB_disj c₁ j hcj) hxj' hxj
      exact hmax₁ (pairSplit i j) hmem hBc₁_lt hps_lt_U
    -- Prove IsLaminar (insert (pairSplit i j) 𝒯)
    have hps_lam : IsLaminar (insert (pairSplit i j) 𝒯) := by
      refine ⟨?_, ?_⟩
      · intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hT
        · exact hisInt
        · exact h𝒯.1 S hT
      · have hcompat : ∀ T ∈ 𝒯, Disjoint (pairSplit i j) T ∨ pairSplit i j ⊆ T ∨ T ⊆ pairSplit i j := by
          intro T hT
          have hTall : T ∈ allSplits 𝒯 := Finset.mem_union_right _ hT
          rcases allSplits_laminar h𝒯 hTall hUall with hdisj | hTU | hUT
          · exact Or.inl (Finset.disjoint_of_subset_left hsub_U hdisj.symm)
          · by_cases heq : T = U
            · exact Or.inr (Or.inl (heq ▸ hsub_U))
            · have hTlt : T ⊂ U := ssubset_iff_subset_ne.mpr ⟨hTU, heq⟩
              obtain ⟨x, hxT⟩ := mem_allSplits_nonempty hn h𝒯 hTall
              obtain ⟨c, hcU, hxc⟩ := exists_child_containing h𝒯 hUall hU2 (hTU hxT)
              have hTc : T ⊆ c := by
                rcases Finset.mem_filter.mp hcU with ⟨hcall, _, hcmax⟩
                rcases allSplits_laminar h𝒯 hTall hcall with hdisj2 | hTc' | hcT
                · exact False.elim (Finset.disjoint_left.mp hdisj2 hxT hxc)
                · exact hTc'
                · by_cases heqc : c = T
                  · exact heqc ▸ Finset.Subset.refl T
                  · exact False.elim (hcmax T hTall (ssubset_iff_subset_ne.mpr ⟨hcT, heqc⟩) hTlt)
              let idx := eC.symm ⟨c, hcU⟩
              have hBc : B ⟨idx.val, by omega⟩ = c := by
                simp only [B, dif_pos idx.isLt]
                have h : (⟨idx.val, idx.isLt⟩ : Fin k) = idx := Fin.eta idx idx.isLt
                rw [h, Equiv.apply_symm_apply]
              rcases hchild_dich ⟨idx.val, by omega⟩ idx.isLt with hsub | hdisj2
              · rw [hBc] at hsub
                exact Or.inr (Or.inr (Finset.Subset.trans hTc hsub))
              · rw [hBc] at hdisj2
                exact Or.inl (Finset.disjoint_of_subset_right hTc hdisj2.symm)
          · exact Or.inr (Or.inl (Finset.Subset.trans hsub_U hUT))
        intro A hA B' hB'
        rcases Finset.mem_insert.mp hA with rfl | hAT <;>
        rcases Finset.mem_insert.mp hB' with rfl | hBT
        · exact Or.inr (Or.inl (Finset.Subset.refl _))
        · exact hcompat B' hBT
        · rcases hcompat A hAT with h1 | h2 | h3
          · exact Or.inl h1.symm
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl h3)
        · exact h𝒯.2 A hAT B' hBT
    exact ⟨hisInt, hps_notmem, hps_lam⟩
  -- Prove the balanced sum identity: ∑_{i < j} cutVec (pairSplit i j) = (r - 2) • ∑_i cutVec (B i)
  have hsum_eq :
      (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (pairSplit i j)) =
      ((r - 2 : ℕ) : ℝ) • ∑ i : Fin r, cutVec (B i) := by
    ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hps_cutVec]
    obtain ⟨a₀, ha₀⟩ := hB_cover e.1.1
    obtain ⟨b₀, hb₀⟩ := hB_cover e.1.2
    have hmem_uniq : ∀ (x : Fin n) (a b : Fin r), x ∈ B a → x ∈ B b → a = b := by
      intro x a b ha hb
      by_contra hab
      exact Finset.disjoint_left.mp (hB_disj a b hab) ha hb
    have hcutB : ∀ i : Fin r, cutVec (B i) e = if (i = a₀) ≠ (i = b₀) then 1 else 0 := by
      intro i
      have h1 : e.1.1 ∈ B i ↔ i = a₀ := ⟨fun h => hmem_uniq _ _ _ h ha₀, fun h => h ▸ ha₀⟩
      have h2 : e.1.2 ∈ B i ↔ i = b₀ := ⟨fun h => hmem_uniq _ _ _ h hb₀, fun h => h ▸ hb₀⟩
      simp only [cutVec, h1, h2]
    have hcutPair : ∀ i j : Fin r,
        cutVec (B i ∪ B j) e = if (i = a₀ ∨ j = a₀) ≠ (i = b₀ ∨ j = b₀) then 1 else 0 := by
      intro i j
      have h1 : e.1.1 ∈ B i ∪ B j ↔ i = a₀ ∨ j = a₀ := by
        simp only [Finset.mem_union]
        exact ⟨fun h => h.imp (fun h' => hmem_uniq _ _ _ h' ha₀) (fun h' => hmem_uniq _ _ _ h' ha₀),
          fun h => h.imp (fun h' => by rw [h']; exact ha₀) (fun h' => by rw [h']; exact ha₀)⟩
      have h2 : e.1.2 ∈ B i ∪ B j ↔ i = b₀ ∨ j = b₀ := by
        simp only [Finset.mem_union]
        exact ⟨fun h => h.imp (fun h' => hmem_uniq _ _ _ h' hb₀) (fun h' => hmem_uniq _ _ _ h' hb₀),
          fun h => h.imp (fun h' => by rw [h']; exact hb₀) (fun h' => by rw [h']; exact hb₀)⟩
      simp only [cutVec, h1, h2]
    by_cases hab : a₀ = b₀
    · subst hab
      have hL : ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (B i ∪ B j) e = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [hcutPair]; simp
      have hR : ∑ i : Fin r, cutVec (B i) e = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hcutB]; simp
      rw [hL, hR, mul_zero]
    · -- a₀ ≠ b₀: RHS = (r - 2) * 2
      have hR : ∑ i : Fin r, cutVec (B i) e = 2 := by
        have h1 : ∑ i : Fin r, cutVec (B i) e =
            ∑ i ∈ ({a₀, b₀} : Finset (Fin r)), cutVec (B i) e := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).symm
          rw [hcutB]
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [hi.1, hi.2]
        rw [h1, Finset.sum_pair hab, hcutB, hcutB]
        simp [hab, Ne.symm hab]; norm_num
      -- LHS: rewrite over unordered pairs {i, j} (or double sum / 2)
      -- Cleaner: double sum over i ≠ j equals 2 * LHS!
      have h2L : 2 * (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (B i ∪ B j) e) =
          ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), cutVec (B i ∪ B j) e := by
        have hsym : ∀ i j : Fin r, cutVec (B i ∪ B j) e = cutVec (B j ∪ B i) e := by
          intro i j; rw [Finset.union_comm]
        have hgt : ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => j < i), cutVec (B i ∪ B j) e =
            ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (B i ∪ B j) e := by
          trans ∑ i : Fin r, ∑ j : Fin r, if j < i then cutVec (B i ∪ B j) e else 0
          · congr 1; ext i; rw [Finset.sum_filter]
          · rw [Finset.sum_comm]
            trans ∑ i : Fin r, ∑ j : Fin r, if i < j then cutVec (B i ∪ B j) e else 0
            · congr 1; ext i; congr 1; ext j; rw [hsym j i]
            · congr 1; ext i; rw [Finset.sum_filter]
        have hsplit : ∀ i : Fin r,
            ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), cutVec (B i ∪ B j) e =
            (∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (B i ∪ B j) e) +
            (∑ j ∈ Finset.univ.filter (fun j => j < i), cutVec (B i ∪ B j) e) := by
          intro i
          rw [← Finset.sum_union]
          · congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            exact ne_iff_lt_or_gt
          · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact lt_asymm h1 h2
        calc 2 * (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (B i ∪ B j) e)
            = (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (B i ∪ B j) e) +
              (∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => j < i), cutVec (B i ∪ B j) e) := by
                rw [hgt]; ring
          _ = ∑ i : Fin r, ((∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (B i ∪ B j) e) +
              (∑ j ∈ Finset.univ.filter (fun j => j < i), cutVec (B i ∪ B j) e)) := by
                rw [Finset.sum_add_distrib]
          _ = ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), cutVec (B i ∪ B j) e := by
                congr 1; ext i; exact (hsplit i).symm
      -- Compute the ordered off-diagonal double sum directly: 4 * (r - 2)!
      have hdouble :
          ∑ i : Fin r, ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), cutVec (B i ∪ B j) e =
          4 * ((r - 2 : ℕ) : ℝ) := by
        -- For each i: if i = a₀ or i = b₀, count j ∉ {a₀, b₀} (r - 2 terms);
        -- if i ∉ {a₀, b₀}, count j ∈ {a₀, b₀} (2 terms).
        have hinner : ∀ i : Fin r,
            ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), cutVec (B i ∪ B j) e =
            if i = a₀ ∨ i = b₀ then ((r - 2 : ℕ) : ℝ) else 2 := by
          intro i
          by_cases hia : i = a₀
          · rw [hia, if_pos (Or.inl rfl)]
            have hfilt : ∀ j ∈ Finset.univ.filter (fun j => a₀ ≠ j),
                cutVec (B a₀ ∪ B j) e = if j ≠ b₀ then 1 else 0 := by
              intro j hj
              rw [hcutPair]; by_cases hjb : j = b₀ <;> simp [hab, hjb]
            rw [Finset.sum_congr rfl hfilt, ← Finset.sum_filter]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 1
            have hset : (Finset.univ.filter (fun j : Fin r => a₀ ≠ j)).filter (fun j => j ≠ b₀) =
                (Finset.univ.erase a₀).erase b₀ := by
              ext j; simp [Finset.mem_erase, ne_comm, and_comm]
            rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
            omega
          · by_cases hib : i = b₀
            · rw [hib, if_pos (Or.inr rfl)]
              have hfilt : ∀ j ∈ Finset.univ.filter (fun j => b₀ ≠ j),
                  cutVec (B b₀ ∪ B j) e = if j ≠ a₀ then 1 else 0 := by
                intro j hj
                rw [hcutPair]; by_cases hja : j = a₀ <;> simp [hab, Ne.symm hab, hja]
              rw [Finset.sum_congr rfl hfilt, ← Finset.sum_filter]
              simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
              congr 1
              have hset : (Finset.univ.filter (fun j : Fin r => b₀ ≠ j)).filter (fun j => j ≠ a₀) =
                  (Finset.univ.erase b₀).erase a₀ := by
                ext j; simp [Finset.mem_erase, ne_comm, and_comm]
              rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              omega
            · rw [if_neg (not_or.mpr ⟨hia, hib⟩)]
              have hsub : ({a₀, b₀} : Finset (Fin r)) ⊆ Finset.univ.filter (fun j => i ≠ j) := by
                intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rcases Finset.mem_insert.mp hj with rfl | hj'
                · exact hia
                · rw [Finset.mem_singleton.mp hj']; exact hib
              rw [← Finset.sum_subset hsub]
              · rw [Finset.sum_pair hab, hcutPair, hcutPair]
                simp [hia, hib, hab, Ne.symm hab]; norm_num
              · intro j _ hjnot
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
                rw [hcutPair]; simp [hia, hib, hjnot.1, hjnot.2]
        rw [Finset.sum_congr rfl fun i _ => hinner i]
        have hsplit2 :
            ∑ i : Fin r, (if i = a₀ ∨ i = b₀ then ((r - 2 : ℕ) : ℝ) else 2) =
            (∑ i ∈ ({a₀, b₀} : Finset (Fin r)), ((r - 2 : ℕ) : ℝ)) +
            (∑ i ∈ ((Finset.univ : Finset (Fin r)) \ {a₀, b₀}), (2 : ℝ)) := by
          have huniv : (Finset.univ : Finset (Fin r)) = {a₀, b₀} ∪ (Finset.univ \ {a₀, b₀}) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and, true_iff]
            exact em _
          have hdisj_u : Disjoint ({a₀, b₀} : Finset (Fin r)) (Finset.univ \ {a₀, b₀}) :=
            Finset.disjoint_sdiff
          conv_lhs => rw [huniv, Finset.sum_union hdisj_u]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi
            simp [hi]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hnot : ¬ (i = a₀ ∨ i = b₀) := by simpa using (Finset.mem_sdiff.mp hi).2
            simp [hnot]
        rw [hsplit2, Finset.sum_pair hab, Finset.sum_const, nsmul_eq_mul]
        have hcard_diff : ((Finset.univ : Finset (Fin r)) \ {a₀, b₀}).card = r - 2 := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_pair hab]
        rw [hcard_diff]; ring
      rw [hR]; linarith
  refine ⟨r, hr4, pairSplit, hps_props, ?_⟩
  rw [hsum_eq]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => hB_cutVec_mem i)

/-! ### Subtree Restriction Rank Bound (Laman Sparsity) -/

/-- General laminar cardinality bound on any nonempty finite set `K` with `2 ≤ |K|`:
a laminar family of subsets `S ⊆ K \ {k₀}` with `2 ≤ |S| ≤ |K| - 2` has size `≤ |K| - 3`. -/
lemma laminar_card_le_general {α : Type} [DecidableEq α] {K : Finset α}
    (hK : 2 ≤ K.card) (k₀ : α) (hk₀ : k₀ ∈ K)
    {ℱ : Finset (Finset α)}
    (hsub : ∀ S ∈ ℱ, S ⊆ K.erase k₀ ∧ 2 ≤ S.card ∧ S.card ≤ K.card - 2)
    (hlam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A) :
    ℱ.card ≤ K.card - 3 := by
  by_cases hK2 : K.card = 2
  · have hEmpty : ℱ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      have := (hsub S hS).2
      omega
    simp [hEmpty]
  · have hK3 : 3 ≤ K.card := by omega
    let e : K ≃ Fin K.card := Fintype.equivFinOfCardEq (Fintype.card_coe K)
    -- Swap so k₀ maps to 0
    haveI : NeZero K.card := ⟨by omega⟩
    let σ := Equiv.swap (e ⟨k₀, hk₀⟩) (0 : Fin K.card)
    let f : K ≃ Fin K.card := e.trans σ
    have hf0 : f ⟨k₀, hk₀⟩ = 0 := by simp [f, σ]
    let mapSet (S : Finset α) : Finset (Fin K.card) :=
      (K.attach.filter fun x => x.1 ∈ S).image f
    let 𝒯 : Finset (Finset (Fin K.card)) := ℱ.image mapSet
    have hmap_card : ∀ S, S ⊆ K → (mapSet S).card = S.card := by
      intro S hSK
      rw [Finset.card_image_of_injective _ f.injective]
      have hbi : (K.attach.filter fun x => x.1 ∈ S).image Subtype.val = S := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
          Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hSK h, h⟩⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, hbi]
    have hmap_sub : ∀ S₁ S₂, S₁ ⊆ K → S₂ ⊆ K → (S₁ ⊆ S₂ ↔ mapSet S₁ ⊆ mapSet S₂) := by
      intro S₁ S₂ h1 h2
      constructor
      · intro h y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h (Finset.mem_filter.mp hx).2⟩, rfl⟩
      · intro h x hx
        have hfx : f ⟨x, h1 hx⟩ ∈ mapSet S₂ :=
          h (Finset.mem_image.mpr ⟨⟨x, h1 hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩, rfl⟩)
        rcases Finset.mem_image.mp hfx with ⟨y, hy, hfy⟩
        have hxy : y = ⟨x, h1 hx⟩ := f.injective hfy
        have hval : y.1 = x := congrArg Subtype.val hxy
        exact hval ▸ (Finset.mem_filter.mp hy).2
    have hmap_disj : ∀ S₁ S₂, S₁ ⊆ K → S₂ ⊆ K → Disjoint S₁ S₂ → Disjoint (mapSet S₁) (mapSet S₂) := by
      intro S₁ S₂ _ _ hd
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨x₂, hx₂, hfx⟩
      have heq : x₂ = x₁ := f.injective hfx
      exact Finset.disjoint_left.mp hd (Finset.mem_filter.mp hx₁).2 (heq ▸ (Finset.mem_filter.mp hx₂).2)
    have h𝒯 : IsLaminar 𝒯 := by
      refine ⟨?_, ?_⟩
      · intro T hT
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        have ⟨hSK0, h2, hn2⟩ := hsub S hS
        have hSK : S ⊆ K := Finset.Subset.trans hSK0 (Finset.erase_subset _ _)
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rw [mem_nonroot_iff]
          intro h0
          have hx0 : x = ⟨k₀, hk₀⟩ := f.injective (h0.trans hf0.symm)
          have hval : x.1 = k₀ := congrArg Subtype.val hx0
          have hk₀S : k₀ ∈ S := hval ▸ (Finset.mem_filter.mp hx).2
          exact (Finset.mem_erase.mp (hSK0 hk₀S)).1 rfl
        · rw [hmap_card S hSK]; exact h2
        · rw [hmap_card S hSK]; exact hn2
      · intro A hA B hB
        rcases Finset.mem_image.mp hA with ⟨S₁, hS₁, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨S₂, hS₂, rfl⟩
        have h1 : S₁ ⊆ K := Finset.Subset.trans (hsub S₁ hS₁).1 (Finset.erase_subset _ _)
        have h2 : S₂ ⊆ K := Finset.Subset.trans (hsub S₂ hS₂).1 (Finset.erase_subset _ _)
        rcases hlam S₁ hS₁ S₂ hS₂ with hd | hs1 | hs2
        · exact Or.inl (hmap_disj S₁ S₂ h1 h2 hd)
        · exact Or.inr (Or.inl ((hmap_sub S₁ S₂ h1 h2).mp hs1))
        · exact Or.inr (Or.inr ((hmap_sub S₂ S₁ h2 h1).mp hs2))
    have hinj : Set.InjOn mapSet (ℱ : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : S₁ ⊆ K := Finset.Subset.trans (hsub S₁ hS₁).1 (Finset.erase_subset _ _)
      have h2 : S₂ ⊆ K := Finset.Subset.trans (hsub S₂ hS₂).1 (Finset.erase_subset _ _)
      exact Finset.Subset.antisymm
        ((hmap_sub S₁ S₂ h1 h2).mpr (heq ▸ Finset.Subset.refl _))
        ((hmap_sub S₂ S₁ h2 h1).mpr (heq ▸ Finset.Subset.refl _))
    have hcard : 𝒯.card = ℱ.card := Finset.card_image_of_injOn hinj
    rw [← hcard]
    exact laminar_card_le hK3 h𝒯

/-- For a laminar family `𝒯`, the restriction of `laminarSpace 𝒯` to the edges induced by a vertex subset `K` with `|K| ≥ 2`
has dimension at most `2 * |K| - 3`. -/
theorem finrank_restrict_laminarSpace_le {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    (K : Finset (Fin n)) (hK : 2 ≤ K.card) :
    Module.finrank ℝ (LinearMap.range
      (LinearMap.comp (LinearMap.funLeft ℝ ℝ (fun e : inducedEdges Finset.univ K => e.1))
        (laminarSpace 𝒯).subtype)) ≤ 2 * K.card - 3 := by
  let rest : (Edge n → ℝ) →ₗ[ℝ] (inducedEdges Finset.univ K → ℝ) :=
    LinearMap.funLeft ℝ ℝ (fun e : inducedEdges Finset.univ K => e.1)
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  let canon (s : Finset (Fin n)) : Finset (Fin n) :=
    if k₀ ∈ s ∩ K then K \ (s ∩ K) else s ∩ K
  -- Canonical cut agrees with s on all edges inside K
  have hcanon_eq : ∀ s : Finset (Fin n), rest (cutVec s) = rest (cutVec (canon s)) := by
    intro s
    ext ⟨e, he⟩
    have he' := (Finset.mem_filter.mp he).2
    have h1K : e.1.1 ∈ K := he'.1
    have h2K : e.1.2 ∈ K := he'.2
    simp only [rest, LinearMap.funLeft_apply, cutVec, canon]
    by_cases h0 : k₀ ∈ s ∩ K
    · simp only [h0, ↓reduceIte, Finset.mem_sdiff, Finset.mem_inter, h1K, h2K, and_true, true_and]
      by_cases h1 : e.1.1 ∈ s <;> by_cases h2 : e.1.2 ∈ s <;> simp [h1, h2]
    · simp only [h0, ↓reduceIte, Finset.mem_inter, h1K, h2K, and_true]
  -- Helper properties of canon s
  have hcanon_subK : ∀ s : Finset (Fin n), canon s ⊆ K := fun s => by
    dsimp [canon]; split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.inter_subset_right
  have hcanon_not_k0 : ∀ s : Finset (Fin n), k₀ ∉ canon s := fun s => by
    dsimp [canon]; by_cases h0 : k₀ ∈ s ∩ K
    · rw [if_pos h0]; simp [h0]; exact fun _ => (Finset.mem_inter.mp h0).1
    · simp [h0]
  have hcanon_subK0 : ∀ s : Finset (Fin n), canon s ⊆ K.erase k₀ := fun s =>
    Finset.subset_erase.mpr ⟨hcanon_subK s, hcanon_not_k0 s⟩
  -- Non-trivial canonical restrictions form a laminar family on K \ {k₀} plus K \ {k₀} and singletons
  let nontrivial := ((allSplits 𝒯).image canon).filter fun A => 1 ≤ A.card ∧ A.card ≤ K.card - 1
  have hrange_le : LinearMap.range (rest.comp (laminarSpace 𝒯).subtype) ≤
      Submodule.span ℝ ((fun A => rest (cutVec A)) '' (nontrivial : Set (Finset (Fin n)))) := by
    rintro _ ⟨⟨d, hd⟩, rfl⟩
    change rest d ∈ _
    refine Submodule.span_induction (p := fun x _ => rest x ∈ _) ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨s, hs, rfl⟩
      rw [hcanon_eq s]
      have hcard_lt : (canon s).card ≤ K.card - 1 := by
        have := Finset.card_le_card (hcanon_subK0 s)
        rw [Finset.card_erase_of_mem hk₀] at this
        exact this
      by_cases h0c : (canon s).card = 0
      · have hempty : canon s = ∅ := Finset.card_eq_zero.mp h0c
        rw [hempty, cutVec_empty, map_zero]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨canon s, Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨s, hs, rfl⟩, by omega, hcard_lt⟩, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ _ hx
  -- Bound nontrivial.card ≤ 2 * K.card - 3!
  have hnt_card : nontrivial.card ≤ 2 * K.card - 3 := by
    by_cases hK2 : K.card = 2
    · have hsub : nontrivial ⊆ {K.erase k₀} := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAimg, h1, hle⟩
        rcases Finset.mem_image.mp hAimg with ⟨s, _, rfl⟩
        have heq : canon s = K.erase k₀ :=
          Finset.eq_of_subset_of_card_le (hcanon_subK0 s) (by rw [Finset.card_erase_of_mem hk₀]; omega)
        exact Finset.mem_singleton.mpr heq
      calc nontrivial.card ≤ ({K.erase k₀} : Finset _).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ = 2 * K.card - 3 := by omega
    · -- K.card ≥ 3: partition nontrivial into (singletons / K.erase k₀) and internal (2 ≤ |A| ≤ |K|-2)
      let ℱ := nontrivial.filter fun A => 2 ≤ A.card ∧ A.card ≤ K.card - 2
      let pend : Finset (Finset (Fin n)) := insert (K.erase k₀) ((K.erase k₀).image fun x => {x})
      have hnt_sub : nontrivial ⊆ pend ∪ ℱ := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAimg, h1, hle⟩
        rcases Finset.mem_image.mp hAimg with ⟨s, _, rfl⟩
        have hsubK0 := hcanon_subK0 s
        by_cases hc1 : (canon s).card = 1
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
          have hxK0 : x ∈ K.erase k₀ := hsubK0 (hx ▸ Finset.mem_singleton_self x)
          exact Finset.mem_union_left _ (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨x, hxK0, hx.symm⟩))
        · by_cases hcm : (canon s).card = K.card - 1
          · have heq : canon s = K.erase k₀ :=
              Finset.eq_of_subset_of_card_le hsubK0 (by rw [Finset.card_erase_of_mem hk₀]; omega)
            exact Finset.mem_union_left _ (Finset.mem_insert_self _ _ |> fun h => heq ▸ h)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, by omega, by omega⟩)
      have hℱ_sub : ∀ A ∈ ℱ, A ⊆ K.erase k₀ ∧ 2 ≤ A.card ∧ A.card ≤ K.card - 2 := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAnt, h2, hn2⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp hAnt).1 with ⟨s, _, rfl⟩
        exact ⟨hcanon_subK0 s, h2, hn2⟩
      have hℱ_lam : ∀ A ∈ ℱ, ∀ B ∈ ℱ, Disjoint A B ∨ A ⊆ B ∨ B ⊆ A := by
        intro A hA B hB
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1 with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).1 with ⟨s₂, hs₂, rfl⟩
        rcases allSplits_laminar h𝒯 hs₁ hs₂ with hdisj | h12 | h21
        · dsimp [canon]
          by_cases h01 : k₀ ∈ s₁ ∩ K <;> by_cases h02 : k₀ ∈ s₂ ∩ K <;> simp only [h01, h02, ↓reduceIte]
          · exact False.elim (Finset.disjoint_left.mp hdisj
              (Finset.mem_inter.mp h01).1 (Finset.mem_inter.mp h02).1)
          · right; right
            intro x hx
            have hx2 := Finset.mem_inter.mp hx
            exact Finset.mem_sdiff.mpr ⟨hx2.2, fun h1 =>
              Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp h1).1 hx2.1⟩
          · right; left
            intro x hx
            have hx1 := Finset.mem_inter.mp hx
            exact Finset.mem_sdiff.mpr ⟨hx1.2, fun h2 =>
              Finset.disjoint_left.mp hdisj hx1.1 (Finset.mem_inter.mp h2).1⟩
          · left
            exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left hdisj
        · dsimp [canon]
          by_cases h01 : k₀ ∈ s₁ ∩ K <;> by_cases h02 : k₀ ∈ s₂ ∩ K <;> simp only [h01, h02, ↓reduceIte]
          · right; right
            exact Finset.sdiff_subset_sdiff (Finset.Subset.refl K)
              (Finset.inter_subset_inter_right h12)
          · exfalso
            exact h02 (Finset.mem_inter.mpr ⟨h12 (Finset.mem_inter.mp h01).1, hk₀⟩)
          · left
            rw [Finset.disjoint_right]
            intro x hx2 hx1
            exact (Finset.mem_sdiff.mp hx2).2
              (Finset.mem_inter.mpr ⟨h12 (Finset.mem_inter.mp hx1).1, (Finset.mem_inter.mp hx1).2⟩)
          · right; left
            exact Finset.inter_subset_inter_right h12
        · dsimp [canon]
          by_cases h01 : k₀ ∈ s₁ ∩ K <;> by_cases h02 : k₀ ∈ s₂ ∩ K <;> simp only [h01, h02, ↓reduceIte]
          · right; left
            exact Finset.sdiff_subset_sdiff (Finset.Subset.refl K)
              (Finset.inter_subset_inter_right h21)
          · left
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp hx1).2
              (Finset.mem_inter.mpr ⟨h21 (Finset.mem_inter.mp hx2).1, (Finset.mem_inter.mp hx2).2⟩)
          · exfalso
            exact h01 (Finset.mem_inter.mpr ⟨h21 (Finset.mem_inter.mp h02).1, hk₀⟩)
          · right; right
            exact Finset.inter_subset_inter_right h21
      have hℱ_le := laminar_card_le_general hK k₀ hk₀ hℱ_sub hℱ_lam
      have hpend_le : pend.card ≤ K.card := by
        calc pend.card ≤ ((K.erase k₀).image fun x => ({x} : Finset (Fin n))).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ (K.erase k₀).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ = K.card := by rw [Finset.card_erase_of_mem hk₀]; omega
      calc nontrivial.card ≤ (pend ∪ ℱ).card := Finset.card_le_card hnt_sub
        _ ≤ pend.card + ℱ.card := Finset.card_union_le _ _
        _ ≤ K.card + (K.card - 3) := Nat.add_le_add hpend_le hℱ_le
        _ = 2 * K.card - 3 := by omega
  calc Module.finrank ℝ (LinearMap.range (rest.comp (laminarSpace 𝒯).subtype))
      ≤ Module.finrank ℝ (Submodule.span ℝ ((fun A => rest (cutVec A)) '' (nontrivial : Set _))) :=
        Submodule.finrank_mono hrange_le
    _ ≤ ((nontrivial.image fun A => rest (cutVec A)) : Finset _).card := by
        have hcoe : ((fun A => rest (cutVec A)) '' (nontrivial : Set _)) =
            ((nontrivial.image fun A => rest (cutVec A)) : Finset _) := by
          ext v; simp
        rw [hcoe]
        let Simg : Finset (inducedEdges Finset.univ K → ℝ) := nontrivial.image fun A => rest (cutVec A)
        have h2 := finrank_span_le_card (R := ℝ) (Simg : Set (inducedEdges Finset.univ K → ℝ))
        have h3 : (Simg : Set (inducedEdges Finset.univ K → ℝ)).toFinset = Simg := by
          ext v; simp
        rwa [h3] at h2
    _ ≤ nontrivial.card := Finset.card_image_le
    _ ≤ 2 * K.card - 3 := hnt_card

/-! ### Four-Leaf Maximum-Occurs-Twice Inequality and Planarity of Tight Pairs -/

/-- On any four distinct vertices, a laminar tree distance with nonnegative internal lengths
satisfies the four-point inequality: the sum on `(a, b), (c, d)` is bounded by the maximum
of the two alternative pairings `(a, c), (b, d)` and `(a, d), (b, c)`. -/
theorem laminarDist_four_point {n : ℕ} [NeZero n]
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {len : Finset (Fin n) → ℝ} (hlen : ∀ S ∈ 𝒯, 0 ≤ len S)
    {e₁ e₂ : Edge n} (hdisj : edgeDisjoint e₁ e₂) :
    laminarDist 𝒯 len e₁ + laminarDist 𝒯 len e₂ ≤
      max (edgeCost (laminarDist 𝒯 len) e₁.1.1 e₂.1.1 + edgeCost (laminarDist 𝒯 len) e₁.1.2 e₂.1.2)
          (edgeCost (laminarDist 𝒯 len) e₁.1.1 e₂.1.2 + edgeCost (laminarDist 𝒯 len) e₁.1.2 e₂.1.1) := by
  let a := e₁.1.1; let b := e₁.1.2; let c := e₂.1.1; let d := e₂.1.2
  have hab : a ≠ b := ne_of_lt e₁.2
  have hcd : c ≠ d := ne_of_lt e₂.2
  have hac : a ≠ c := hdisj.1
  have had : a ≠ d := hdisj.2.1
  have hbc : b ≠ c := hdisj.2.2.1
  have hbd : b ≠ d := hdisj.2.2.2
  -- Helper: expand edgeCost of laminarDist as linear combination of edgeCost of cutVec
  have hdist_ev : ∀ u v : Fin n,
      edgeCost (laminarDist 𝒯 len) u v =
      ∑ s ∈ allSplits 𝒯, len s * edgeCost (cutVec s) u v := by
    intro u v
    unfold edgeCost
    split_ifs with huv
    · simp only [laminarDist, cutVec_mkEdge]
    · simp
  -- Every pendant split contributes identically to all 3 pairings!
  have hpend_eq : ∀ s ∈ pendantSplits (n := n),
      edgeCost (cutVec s) a b + edgeCost (cutVec s) c d =
      edgeCost (cutVec s) a c + edgeCost (cutVec s) b d ∧
      edgeCost (cutVec s) a b + edgeCost (cutVec s) c d =
      edgeCost (cutVec s) a d + edgeCost (cutVec s) b c := by
    intro s hs
    simp only [edgeCost_cutVec]
    rcases Finset.mem_insert.mp hs with rfl | himg
    · -- s = nonroot: membership is x ≠ 0, at most one of a,b,c,d can be 0
      simp only [mem_nonroot_iff]
      by_cases ha0 : a = 0
      · have hb0 : b ≠ 0 := ha0 ▸ hab.symm
        have hc0 : c ≠ 0 := ha0 ▸ hac.symm
        have hd0 : d ≠ 0 := ha0 ▸ had.symm
        simp [ha0, hb0, hc0, hd0]
      · by_cases hb0 : b = 0
        · have hc0 : c ≠ 0 := hb0 ▸ hbc.symm
          have hd0 : d ≠ 0 := hb0 ▸ hbd.symm
          simp [ha0, hb0, hc0, hd0]
        · by_cases hc0 : c = 0
          · have hd0 : d ≠ 0 := hc0 ▸ hcd.symm
            simp [ha0, hb0, hc0, hd0]
          · by_cases hd0 : d = 0 <;> simp [ha0, hb0, hc0, hd0]
    · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
      simp only [Finset.mem_singleton]
      by_cases hai : a = i
      · have hbi : b ≠ i := hai ▸ hab.symm
        have hci : c ≠ i := hai ▸ hac.symm
        have hdi : d ≠ i := hai ▸ had.symm
        simp [hai, hbi, hci, hdi]
      · by_cases hbi : b = i
        · have hci : c ≠ i := hbi ▸ hbc.symm
          have hdi : d ≠ i := hbi ▸ hbd.symm
          simp [hai, hbi, hci, hdi]
        · by_cases hci : c = i
          · have hdi : d ≠ i := hci ▸ hcd.symm
            simp [hai, hbi, hci, hdi]
          · by_cases hdi : d = i <;> simp [hai, hbi, hci, hdi]
  -- By laminarity, 𝒯 cannot contain both an {a,c}|{b,d} separator and an {a,d}|{b,c} separator!
  let sepAC (s : Finset (Fin n)) : Prop :=
    (a ∈ s ∧ c ∈ s ∧ b ∉ s ∧ d ∉ s) ∨ (b ∈ s ∧ d ∈ s ∧ a ∉ s ∧ c ∉ s)
  let sepAD (s : Finset (Fin n)) : Prop :=
    (a ∈ s ∧ d ∈ s ∧ b ∉ s ∧ c ∉ s) ∨ (b ∈ s ∧ c ∈ s ∧ a ∉ s ∧ d ∉ s)
  have hno_both : (∀ s ∈ 𝒯, ¬ sepAC s) ∨ (∀ s ∈ 𝒯, ¬ sepAD s) := by
    by_contra h
    push_neg at h
    rcases h with ⟨⟨A, hA, hAC⟩, ⟨B, hB, hAD⟩⟩
    rcases h𝒯.2 A hA B hB with hdisjAB | hAB | hBA
    · rcases hAC with ⟨haA, hcA, _, _⟩ | ⟨hbA, hdA, _, _⟩ <;>
      rcases hAD with ⟨haB, hdB, _, _⟩ | ⟨hbB, hcB, _, _⟩
      · exact Finset.disjoint_left.mp hdisjAB haA haB
      · exact Finset.disjoint_left.mp hdisjAB hcA hcB
      · exact Finset.disjoint_left.mp hdisjAB hdA hdB
      · exact Finset.disjoint_left.mp hdisjAB hbA hbB
    · rcases hAC with ⟨haA, hcA, _, _⟩ | ⟨hbA, hdA, _, _⟩ <;>
      rcases hAD with ⟨_, _, hbB, hcB⟩ | ⟨_, _, haB, hdB⟩
      · exact hcB (hAB hcA)
      · exact haB (hAB haA)
      · exact hbB (hAB hbA)
      · exact hdB (hAB hdA)
    · rcases hAC with ⟨_, _, hbA, hdA⟩ | ⟨_, _, haA, hcA⟩ <;>
      rcases hAD with ⟨haB, hdB, _, _⟩ | ⟨hbB, hcB, _, _⟩
      · exact hdA (hBA hdB)
      · exact hbA (hBA hbB)
      · exact haA (hBA haB)
      · exact hcA (hBA hcB)
  have hdisj_pt := disjoint_pendantSplits_internal h𝒯
  have hLHS : laminarDist 𝒯 len e₁ + laminarDist 𝒯 len e₂ =
      ∑ s ∈ allSplits 𝒯, len s * (edgeCost (cutVec s) a b + edgeCost (cutVec s) c d) := by
    rw [← edgeCost_edge (laminarDist 𝒯 len) e₁, ← edgeCost_edge (laminarDist 𝒯 len) e₂,
      hdist_ev a b, hdist_ev c d, ← Finset.sum_add_distrib]
    congr 1; ext s; ring
  rcases hno_both with hnoAC | hnoAD
  · apply le_max_of_le_left
    rw [hLHS, hdist_ev a c, hdist_ev b d, ← Finset.sum_add_distrib]
    have hRHS : ∑ x ∈ allSplits 𝒯, (len x * edgeCost (cutVec x) a c + len x * edgeCost (cutVec x) b d) =
        ∑ s ∈ allSplits 𝒯, len s * (edgeCost (cutVec s) a c + edgeCost (cutVec s) b d) := by
      congr 1; ext s; ring
    rw [hRHS, allSplits, Finset.sum_union hdisj_pt, Finset.sum_union hdisj_pt]
    apply add_le_add
    · exact le_of_eq (Finset.sum_congr rfl fun s hs => by rw [(hpend_eq s hs).1])
    · refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hlen s hs)
      have hnot := hnoAC s hs
      simp only [edgeCost_cutVec, sepAC, not_or, not_and, not_not] at hnot ⊢
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s <;> by_cases hd : d ∈ s <;>
        simp_all <;> norm_num
  · apply le_max_of_le_right
    rw [hLHS, hdist_ev a d, hdist_ev b c, ← Finset.sum_add_distrib]
    have hRHS : ∑ x ∈ allSplits 𝒯, (len x * edgeCost (cutVec x) a d + len x * edgeCost (cutVec x) b c) =
        ∑ s ∈ allSplits 𝒯, len s * (edgeCost (cutVec s) a d + edgeCost (cutVec s) b c) := by
      congr 1; ext s; ring
    rw [hRHS, allSplits, Finset.sum_union hdisj_pt, Finset.sum_union hdisj_pt]
    apply add_le_add
    · exact le_of_eq (Finset.sum_congr rfl fun s hs => by rw [(hpend_eq s hs).2])
    · refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (hlen s hs)
      have hnot := hnoAD s hs
      simp only [edgeCost_cutVec, sepAD, not_or, not_and, not_not] at hnot ⊢
      by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> by_cases hc : c ∈ s <;> by_cases hd : d ∈ s <;>
        simp_all <;> norm_num

/-- For a simple crossing relation with strict uncrossing costs `w` and a laminar tree distance
with nonnegative internal lengths that is at most `w` on every edge, every set of tight edges
is plane. -/
theorem laminar_tight_isPlane {n : ℕ} [NeZero n]
    {cross : Edge n → Edge n → Prop} (hcross : IsSimpleCrossingRel cross)
    {w : Edge n → ℝ} (hw : StrictUncrossing cross w)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯)
    {len : Finset (Fin n) → ℝ} (hlen : ∀ S ∈ 𝒯, 0 ≤ len S)
    (hle : ∀ e : Edge n, laminarDist 𝒯 len e ≤ w e)
    {H : Finset (Edge n)} (hH : ∀ e ∈ H, laminarDist 𝒯 len e = w e) :
    IsPlane cross H := by
  intro e₁ he₁ e₂ he₂ hc
  have hdisj := hcross.2 e₁ e₂ hc
  have h4 := laminarDist_four_point h𝒯 hlen hdisj
  have hstrict := hw e₁ e₂ hc
  have hle_ev : ∀ u v : Fin n, edgeCost (laminarDist 𝒯 len) u v ≤ edgeCost w u v := by
    intro u v; unfold edgeCost; split_ifs with h
    · exact hle (mkEdge u v h)
    · exact le_refl 0
  have h1 : edgeCost (laminarDist 𝒯 len) e₁.1.1 e₂.1.1 + edgeCost (laminarDist 𝒯 len) e₁.1.2 e₂.1.2 <
      w e₁ + w e₂ := lt_of_le_of_lt (add_le_add (hle_ev _ _) (hle_ev _ _)) hstrict.1
  have h2 : edgeCost (laminarDist 𝒯 len) e₁.1.1 e₂.1.2 + edgeCost (laminarDist 𝒯 len) e₁.1.2 e₂.1.1 <
      w e₁ + w e₂ := lt_of_le_of_lt (add_le_add (hle_ev _ _) (hle_ev _ _)) hstrict.2
  rw [hH e₁ he₁, hH e₂ he₂] at h4
  have hmax := max_lt h1 h2
  linarith

end PlaneLamanTour
