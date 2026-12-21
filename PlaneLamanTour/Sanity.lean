/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour.Sanity

/-! ### 1. Positive and Negated Negative Calibration Tests for Spec Definitions -/

/-- `mkEdge` canonicalizes unordered endpoints in ascending order. -/
theorem test_mkEdge_pos :
    (mkEdge (0 : Fin 3) 2 (by decide)).1 = (0, 2) ∧
    (mkEdge (2 : Fin 3) 0 (by decide)).1 = (0, 2) := by
  decide

theorem test_mkEdge_neg :
    ¬ ((mkEdge (2 : Fin 3) 0 (by decide)).1 = (2, 0)) := by
  decide

/-- `edgeDisjoint` holds for disjoint pairs and fails for adjacent edges. -/
theorem test_edgeDisjoint_pos :
    edgeDisjoint (mkEdge (0 : Fin 4) 2 (by decide)) (mkEdge (1 : Fin 4) 3 (by decide)) := by
  unfold edgeDisjoint; decide

theorem test_edgeDisjoint_neg :
    ¬ edgeDisjoint (mkEdge (0 : Fin 4) 2 (by decide)) (mkEdge (0 : Fin 4) 3 (by decide)) := by
  unfold edgeDisjoint; decide

/-- `edgeCost` returns the edge weight on distinct endpoints and `0` on equal endpoints. -/
theorem test_edgeCost_pos :
    edgeCost (fun _ : Edge 3 => (5 : ℝ)) 0 2 = 5 ∧
    edgeCost (fun _ : Edge 3 => (5 : ℝ)) 0 0 = 0 := by
  simp [edgeCost]

theorem test_edgeCost_neg :
    ¬ (edgeCost (fun _ : Edge 3 => (5 : ℝ)) 0 0 = 5) := by
  simp [edgeCost]

/-- `IsSimpleCrossingRel` holds for `rotCross (convexRot 4)` and fails for the all-true relation. -/
theorem test_isSimpleCrossingRel_pos :
    IsSimpleCrossingRel (rotCross (convexRot 4)) :=
  rotCross_isSimpleCrossingRel (convexRot 4)

theorem test_isSimpleCrossingRel_neg :
    ¬ IsSimpleCrossingRel (fun _ _ : Edge 3 => True) := by
  intro h
  have hd := h.2 (mkEdge (0 : Fin 3) 1 (by decide)) (mkEdge (0 : Fin 3) 2 (by decide)) trivial
  exact hd.1 rfl

/-- `IsPlane` holds for two boundary edges of `convexRot 4` and fails for its two diagonals. -/
theorem test_isPlane_pos :
    IsPlane (rotCross (convexRot 4))
      {mkEdge (0 : Fin 4) 1 (by decide), mkEdge (1 : Fin 4) 2 (by decide)} := by
  intro e₁ h₁ e₂ h₂ hc
  have hd := (rotCross_isSimpleCrossingRel (convexRot 4)).2 e₁ e₂ hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    exact (by unfold edgeDisjoint; decide : ¬ edgeDisjoint _ _) hd

theorem test_isPlane_neg :
    ¬ IsPlane (rotCross (convexRot 4))
      {mkEdge (0 : Fin 4) 2 (by decide), mkEdge (1 : Fin 4) 3 (by decide)} := by
  intro hP
  have hcr : rotCross (convexRot 4)
      (mkEdge (0 : Fin 4) 2 (by decide)) (mkEdge (1 : Fin 4) 3 (by decide)) := by
    rw [rotCross_convexRot_iff]
    unfold convexCross; decide
  exact hP _ (by simp) _ (by simp) hcr

/-- `StrictUncrossing` holds on `convexRot 4` with unit diagonal cost and fails for zero costs. -/
theorem test_strictUncrossing_pos :
    StrictUncrossing (rotCross (convexRot 4))
      (fun e => if e.1 = (0, 2) then (1 : ℝ) else 0) := by
  intro e₁ e₂ hc
  rw [rotCross_convexRot_iff] at hc
  have hcases : (e₁.1 = (0, 2) ∧ e₂.1 = (1, 3)) ∨ (e₁.1 = (1, 3) ∧ e₂.1 = (0, 2)) := by
    unfold convexCross at hc; revert e₁ e₂ hc; decide
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have he1 : e₁ = ⟨(0, 2), by decide⟩ := Subtype.ext h1
    have he2 : e₂ = ⟨(1, 3), by decide⟩ := Subtype.ext h2
    subst he1; subst he2
    simp [edgeCost, mkEdge]
  · have he1 : e₁ = ⟨(1, 3), by decide⟩ := Subtype.ext h1
    have he2 : e₂ = ⟨(0, 2), by decide⟩ := Subtype.ext h2
    subst he1; subst he2
    simp [edgeCost, mkEdge]

theorem test_strictUncrossing_neg :
    ¬ StrictUncrossing (rotCross (convexRot 4)) (fun _ => (0 : ℝ)) := by
  intro hS
  have hcr : rotCross (convexRot 4)
      (mkEdge (0 : Fin 4) 2 (by decide)) (mkEdge (1 : Fin 4) 3 (by decide)) := by
    rw [rotCross_convexRot_iff]; unfold convexCross; decide
  have hlt := (hS _ _ hcr).1
  simp [edgeCost] at hlt

/-- `nextFin`, `tourEdges`, and `IsTour` positive and negative checks. -/
theorem test_nextFin_tour_pos :
    nextFin (by decide : 0 < 3) 2 = 0 ∧
    IsTour (by decide : 3 ≤ 3) (Finset.univ : Finset (Edge 3)) := by
  refine ⟨by decide, Equiv.refl (Fin 3), ?_⟩
  ext e
  simp only [Finset.mem_univ, tourEdges, Finset.mem_filter, true_and, true_iff]
  revert e; decide

theorem test_isTour_neg :
    ¬ IsTour (by decide : 3 ≤ 3) (∅ : Finset (Edge 3)) := by
  rintro ⟨σ, h⟩
  have hmem : mkEdge (σ 0) (σ (nextFin (by decide : 0 < 3) 0))
      (fun heq => by have := σ.injective heq; exact (by decide : (0 : Fin 3) ≠ 1) this) ∈
      tourEdges (by decide : 0 < 3) σ := by
    simp only [tourEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨0, ?_⟩
    unfold mkEdge; split_ifs <;> simp
  rw [← h] at hmem
  exact Finset.notMem_empty _ hmem

/-- `IsMinCostTour` positive and negative checks on `Fin 4`. -/
theorem test_isMinCostTour_pos :
    IsMinCostTour (by decide : 3 ≤ 4)
      (fun e => if e.1 = (0, 2) then (1 : ℝ) else 0)
      (tourEdges (by decide : 0 < 4) (Equiv.refl (Fin 4))) := by
  refine ⟨⟨Equiv.refl (Fin 4), rfl⟩, fun C' _ => ?_⟩
  have h0 : ∑ e ∈ tourEdges (by decide : 0 < 4) (Equiv.refl (Fin 4)),
      (if e.1 = (0, 2) then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hne : e.1 ≠ (0, 2) := by revert e he; decide
    simp [hne]
  rw [h0]
  exact Finset.sum_nonneg fun e _ => by split_ifs <;> norm_num

theorem test_isMinCostTour_neg :
    ¬ IsMinCostTour (by decide : 3 ≤ 4)
      (fun e => if e.1 = (0, 2) then (1 : ℝ) else 0)
      (tourEdges (by decide : 0 < 4) (Equiv.ofBijective ![0, 2, 1, 3] (by decide))) := by
  intro hM
  have hle := hM.2 (tourEdges (by decide : 0 < 4) (Equiv.refl (Fin 4))) ⟨Equiv.refl (Fin 4), rfl⟩
  have h0 : ∑ e ∈ tourEdges (by decide : 0 < 4) (Equiv.refl (Fin 4)),
      (if e.1 = (0, 2) then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun e he => ?_
    have hne : e.1 ≠ (0, 2) := by revert e he; decide
    simp [hne]
  have h1 : (1 : ℝ) ≤ ∑ e ∈ tourEdges (by decide : 0 < 4)
      (Equiv.ofBijective ![0, 2, 1, 3] (by decide)),
      (if e.1 = (0, 2) then (1 : ℝ) else 0) := by
    have hmem : (⟨(0, 2), by decide⟩ : Edge 4) ∈
        tourEdges (by decide : 0 < 4) (Equiv.ofBijective ![0, 2, 1, 3] (by decide)) := by decide
    have hle1 := Finset.single_le_sum
      (f := fun e : Edge 4 => if e.1 = (0, 2) then (1 : ℝ) else 0)
      (fun e _ => by split_ifs <;> norm_num) hmem
    simpa using hle1
  linarith

/-- `starEdges` and `inducedEdges` positive and negative checks. -/
theorem test_star_and_induced_pos :
    (starEdges (0 : Fin 4)).card = 3 ∧
    (inducedEdges (Finset.univ : Finset (Edge 4)) ({0, 1, 2} : Finset (Fin 4))).card = 3 := by
  decide

theorem test_star_neg :
    ¬ (mkEdge (1 : Fin 4) 2 (by decide) ∈ starEdges 0) := by
  decide

theorem test_induced_neg :
    ¬ (mkEdge (0 : Fin 4) 3 (by decide) ∈
      inducedEdges (Finset.univ : Finset (Edge 4)) ({0, 1, 2} : Finset (Fin 4))) := by
  decide

/-- `IsLamanGraph` holds on `K_3`, fails on `K_4` (too many edges), and fails on `K_4 + e` on
`Fin 5` (right total edge count `7 = 2*5 - 3`, but violates hereditary `2k - 3` sparsity on `K_4`). -/
theorem test_isLamanGraph_pos :
    IsLamanGraph (Finset.univ : Finset (Edge 3)) := by
  refine ⟨by decide, fun S hS => ?_⟩
  revert S hS; decide

theorem test_isLamanGraph_neg_card :
    ¬ IsLamanGraph (Finset.univ : Finset (Edge 4)) := by
  intro hL
  have hc := hL.1
  exact (by decide : (Finset.univ : Finset (Edge 4)).card ≠ 2 * 4 - 3) hc

theorem test_isLamanGraph_neg_hereditary :
    ¬ IsLamanGraph
      ((Finset.univ.filter fun e : Edge 5 => e.1.2.val < 4) ∪
        {mkEdge (0 : Fin 5) 4 (by decide)}) := by
  intro hL
  have hsp := hL.2 ({0, 1, 2, 3} : Finset (Fin 5)) (by decide)
  exact (by decide : ¬ (inducedEdges
    ((Finset.univ.filter fun e : Edge 5 => e.1.2.val < 4) ∪ {mkEdge (0 : Fin 5) 4 (by decide)})
    ({0, 1, 2, 3} : Finset (Fin 5))).card ≤ 2 * ({0, 1, 2, 3} : Finset (Fin 5)).card - 3) hsp

/-- `cutEdges` and `cutVec` positive and negative checks. -/
theorem test_cut_pos :
    (cutEdges ({0} : Finset (Fin 4))).card = 3 ∧
    cutVec ({0} : Finset (Fin 4)) (mkEdge 0 1 (by decide)) = 1 := by
  refine ⟨by decide, ?_⟩
  simp [cutVec, mkEdge]

theorem test_cutVec_neg :
    ¬ (cutVec ({0} : Finset (Fin 4)) (mkEdge 1 2 (by decide)) = 1) := by
  simp [cutVec, mkEdge]

/-- `IsSubtourFeasible` holds for the all-ones tour on `K_3` and fails for the zero vector. -/
theorem test_isSubtourFeasible_pos :
    IsSubtourFeasible (fun _ : Edge 3 => (1 : ℝ)) := by
  refine ⟨fun _ => by norm_num, fun i => ?_, fun S hne hnu => ?_⟩
  · have hc : (cutEdges ({i} : Finset (Fin 3))).card = 2 := by revert i; decide
    simp [hc]
  · have hc : 2 ≤ (cutEdges S).card := by revert S hne hnu; decide
    have hcast : (2 : ℝ) ≤ ((cutEdges S).card : ℝ) := by exact_mod_cast hc
    simpa using hcast

theorem test_isSubtourFeasible_neg :
    ¬ IsSubtourFeasible (fun _ : Edge 3 => (0 : ℝ)) := by
  intro hF
  have h0 := hF.2.1 0
  simp at h0

/-- `IsSubtourExact` holds on `K_3` with zero costs and fails on the 6-vertex triangular prism
instance where the fractional half-triangle + unit-matching point has cost `3` while every tour
has cost at least `4`. -/
theorem test_isSubtourExact_pos :
    IsSubtourExact (by decide : 3 ≤ 3) (fun _ : Edge 3 => (0 : ℝ)) :=
  ⟨Finset.univ, ⟨Equiv.refl (Fin 3), by
    ext e; simp only [Finset.mem_univ, tourEdges, Finset.mem_filter, true_and, true_iff]
    revert e; decide⟩, fun _ _ => by simp⟩

def prismMatch (e : Edge 6) : Bool :=
  e.1 == (0, 3) || e.1 == (1, 4) || e.1 == (2, 5)

def prismTri (e : Edge 6) : Bool :=
  (e.1.1.val < 3 && e.1.2.val < 3) || (3 ≤ e.1.1.val && 3 ≤ e.1.2.val)

noncomputable def prismCost (e : Edge 6) : ℝ :=
  if prismMatch e then 0 else if prismTri e then 1 else 10

noncomputable def prismFrac (e : Edge 6) : ℝ :=
  if prismMatch e then 1 else if prismTri e then (1 / 2 : ℝ) else 0

theorem test_isSubtourExact_neg :
    ¬ IsSubtourExact (by decide : 3 ≤ 6) prismCost := by
  rintro ⟨C₀, ⟨σ, rfl⟩, hopt⟩
  have hfeas : IsSubtourFeasible prismFrac := by
    refine ⟨fun e => by unfold prismFrac; split_ifs <;> norm_num, fun i => ?_, fun S hne hnu => ?_⟩
    · have h2 : (∑ e ∈ cutEdges {i}, (if prismMatch e then (2 : ℕ) else if prismTri e then 1 else 0)) = 4 := by
        revert i; decide
      have hcast : (∑ e ∈ cutEdges {i}, prismFrac e) * 2 =
          ((∑ e ∈ cutEdges {i}, (if prismMatch e then (2 : ℕ) else if prismTri e then 1 else 0) : ℕ) : ℝ) := by
        rw [Finset.sum_mul, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        unfold prismFrac; split_ifs <;> norm_num
      rw [h2] at hcast; norm_num at hcast; linarith
    · have h4 : 4 ≤ ∑ e ∈ cutEdges S, (if prismMatch e then (2 : ℕ) else if prismTri e then 1 else 0) := by
        revert S hne hnu; decide
      have hcast : (∑ e ∈ cutEdges S, prismFrac e) * 2 =
          ((∑ e ∈ cutEdges S, (if prismMatch e then (2 : ℕ) else if prismTri e then 1 else 0) : ℕ) : ℝ) := by
        rw [Finset.sum_mul, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        unfold prismFrac; split_ifs <;> norm_num
      have h4R : (4 : ℝ) ≤ ((∑ e ∈ cutEdges S,
          (if prismMatch e then (2 : ℕ) else if prismTri e then 1 else 0) : ℕ) : ℝ) := by exact_mod_cast h4
      linarith
  have hfrac_val : ∑ e : Edge 6, prismCost e * prismFrac e = 3 := by
    have h2 : ∑ e : Edge 6, (if prismMatch e then (0 : ℕ) else if prismTri e then 1 else 0) = 6 := by decide
    have hcast : (∑ e : Edge 6, prismCost e * prismFrac e) * 2 =
        ((∑ e : Edge 6, (if prismMatch e then (0 : ℕ) else if prismTri e then 1 else 0) : ℕ) : ℝ) := by
      rw [Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      unfold prismCost prismFrac; split_ifs <;> norm_num
    rw [h2] at hcast; norm_num at hcast; linarith
  -- Every tour on Fin 6 has prismCost ≥ 4!
  let L : Finset (Fin 6) := {0, 1, 2}
  let C := tourEdges (by decide : 0 < 6) σ
  have hne_step : ∀ i : Fin 6, σ i ≠ σ (nextFin (by decide : 0 < 6) i) := fun i h =>
    nextFin_ne_self (by decide) i (σ.injective h)
  have hstep_inj : Function.Injective (fun i : Fin 6 =>
      mkEdge (σ i) (σ (nextFin (by decide : 0 < 6) i)) (hne_step i)) := by
    intro i j hij
    have hset := congrArg (fun e : Edge 6 => ({e.1.1, e.1.2} : Finset (Fin 6))) hij
    have hmk : ∀ (a b : Fin 6) (h : a ≠ b),
        ({(mkEdge a b h).1.1, (mkEdge a b h).1.2} : Finset (Fin 6)) = {a, b} := fun a b h => by
      unfold mkEdge; split_ifs <;> simp [Finset.pair_comm]
    simp only [hmk] at hset
    have hpre : ({i, nextFin (by decide : 0 < 6) i} : Finset (Fin 6)) =
        {j, nextFin (by decide : 0 < 6) j} := by
      ext x
      have := congrArg (fun S => σ x ∈ S) hset
      simpa [σ.injective.eq_iff] using this
    have hpair_inj : ∀ a b : Fin 6,
        ({a, nextFin (by decide : 0 < 6) a} : Finset (Fin 6)) =
        {b, nextFin (by decide : 0 < 6) b} → a = b := by decide
    exact hpair_inj i j hpre
  have hC_card : C.card = 6 := by
    have hbij : C = Finset.univ.image (fun i : Fin 6 =>
        mkEdge (σ i) (σ (nextFin (by decide : 0 < 6) i)) (hne_step i)) := by
      ext e
      simp only [C, tourEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨i, h⟩
        refine ⟨i, ?_⟩
        apply Subtype.ext; unfold mkEdge
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hlt : σ i < σ (nextFin (by decide : 0 < 6) i) := by rw [← h1, ← h2]; exact e.2
          simp only [hlt, ↓reduceDIte]; exact Prod.ext h1.symm h2.symm
        · have hlt : σ (nextFin (by decide : 0 < 6) i) < σ i := by rw [← h1, ← h2]; exact e.2
          simp only [not_lt.mpr (le_of_lt hlt), ↓reduceDIte]; exact Prod.ext h1.symm h2.symm
      · rintro ⟨i, rfl⟩
        refine ⟨i, ?_⟩
        unfold mkEdge; split_ifs <;> simp
    rw [hbij, Finset.card_image_of_injective _ hstep_inj]
    simp
  -- Count parity of crossings of L = {0,1,2} along σ: sum over i of (σ i ∈ L != σ (next i) ∈ L) is even!
  have hcut_even : Even (C ∩ cutEdges L).card := by
    have hmap : (C ∩ cutEdges L) = (Finset.univ.filter fun i : Fin 6 =>
        (σ i ∈ L) ≠ (σ (nextFin (by decide : 0 < 6) i) ∈ L)).image
        (fun i : Fin 6 => mkEdge (σ i) (σ (nextFin (by decide : 0 < 6) i)) (hne_step i)) := by
      ext e
      simp only [Finset.mem_inter, C, tourEdges, cutEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, h⟩, hcut⟩
        refine ⟨i, ?_, ?_⟩
        · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rwa [← h1, ← h2]
          · rw [h1, h2] at hcut; exact hcut.symm
        · apply Subtype.ext; unfold mkEdge
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hlt : σ i < σ (nextFin (by decide : 0 < 6) i) := by rw [← h1, ← h2]; exact e.2
            simp only [hlt, ↓reduceDIte]; exact Prod.ext h1.symm h2.symm
          · have hlt : σ (nextFin (by decide : 0 < 6) i) < σ i := by rw [← h1, ← h2]; exact e.2
            simp only [not_lt.mpr (le_of_lt hlt), ↓reduceDIte]; exact Prod.ext h1.symm h2.symm
      · rintro ⟨i, hne, rfl⟩
        refine ⟨⟨i, by unfold mkEdge; split_ifs <;> simp⟩, ?_⟩
        unfold mkEdge; split_ifs
        · exact hne
        · exact hne.symm
    rw [hmap, Finset.card_image_of_injective _ hstep_inj]
    -- Parity of transitions of any boolean function f : Fin 6 → Bool around the 6-cycle is even!
    have hbool : ∀ f : Fin 6 → Bool,
        Even ((Finset.univ.filter fun i : Fin 6 => f i ≠ f (nextFin (by decide : 0 < 6) i)).card) := by
      intro f
      have hxor : ∀ b₀ b₁ b₂ b₃ b₄ b₅ : Bool,
          Even ((if b₀ != b₁ then 1 else 0) + (if b₁ != b₂ then 1 else 0) +
                (if b₂ != b₃ then 1 else 0) + (if b₃ != b₄ then 1 else 0) +
                (if b₄ != b₅ then 1 else 0) + (if b₅ != b₀ then 1 else 0)) := by decide
      have hite : ∀ a b : Bool, (if a ≠ b then 1 else 0) = (if (a != b) = true then 1 else 0) := by decide
      have hsum : (Finset.univ.filter fun i : Fin 6 => f i ≠ f (nextFin (by decide : 0 < 6) i)).card =
          (if f 0 != f 1 then 1 else 0) + (if f 1 != f 2 then 1 else 0) +
          (if f 2 != f 3 then 1 else 0) + (if f 3 != f 4 then 1 else 0) +
          (if f 4 != f 5 then 1 else 0) + (if f 5 != f 0 then 1 else 0) := by
        rw [Finset.card_filter, Fin.sum_univ_six]
        simp only [hite]; rfl
      rw [hsum]; exact hxor (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)
    convert hbool (fun i => decide (σ i ∈ L)) using 2
    ext i; simp
  have hcost_ge4 : (4 : ℝ) ≤ ∑ e ∈ C, prismCost e := by
    by_cases hnon : ∃ e ∈ C, !prismMatch e && !prismTri e
    · rcases hnon with ⟨e₀, he₀C, hbad⟩
      have h10 : prismCost e₀ = 10 := by
        unfold prismCost; simp_all
      have hle10 := Finset.single_le_sum (f := prismCost)
        (fun e _ => by unfold prismCost; split_ifs <;> norm_num) he₀C
      linarith
    · -- Every edge of C is either prismMatch (crossing L) or prismTri (staying inside L or Lᶜ)!
      have hm_cut : ∀ x : Edge 6, prismMatch x = true → (x.1.1 ∈ L) ≠ (x.1.2 ∈ L) := by decide
      have htri_not : ∀ x : Edge 6, prismTri x = true → ((x.1.1 ∈ L) ≠ (x.1.2 ∈ L)) → False := by decide
      have hM_eq : C.filter (fun e => prismMatch e) = C ∩ cutEdges L := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_inter, cutEdges, Finset.mem_univ, true_and]
        constructor
        · intro ⟨heC, hm⟩; exact ⟨heC, hm_cut e hm⟩
        · intro ⟨heC, hcut⟩
          refine ⟨heC, ?_⟩
          by_contra hnm
          have htri : prismTri e = true := by
            by_contra hnt
            exact hnon ⟨e, heC, by simp [hnm, hnt]⟩
          exact htri_not e htri hcut
      have hM_le3 : (C.filter fun e => prismMatch e).card ≤ 3 := by
        have hsub : C.filter (fun e => prismMatch e) ⊆ Finset.univ.filter (fun e : Edge 6 => prismMatch e) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        exact le_trans (Finset.card_le_card hsub) (by decide)
      have hM_le2 : (C.filter fun e => prismMatch e).card ≤ 2 := by
        rw [hM_eq] at hM_le3 ⊢
        rcases hcut_even with ⟨k, hk⟩
        omega
      have hnonM : 4 ≤ (C.filter fun e => !prismMatch e).card := by
        have hadd : (C.filter fun e => prismMatch e).card +
            (C.filter fun e => !prismMatch e).card = C.card := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp_all)]
          congr 1; ext e; cases h : prismMatch e <;> simp [h]
        omega
      have hge1 : ∀ e ∈ C.filter (fun e => !prismMatch e), (1 : ℝ) ≤ prismCost e := by
        intro e he
        have hnm : prismMatch e = false := by simpa using (Finset.mem_filter.mp he).2
        unfold prismCost; simp [hnm]; split_ifs <;> norm_num
      have hsum_ge : ((C.filter fun e => !prismMatch e).card : ℝ) ≤ ∑ e ∈ C, prismCost e := by
        calc ((C.filter fun e => !prismMatch e).card : ℝ)
            = ∑ _e ∈ C.filter (fun e => !prismMatch e), (1 : ℝ) := by simp
          _ ≤ ∑ e ∈ C.filter (fun e => !prismMatch e), prismCost e := Finset.sum_le_sum hge1
          _ ≤ ∑ e ∈ C, prismCost e :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun e _ _ => by unfold prismCost; split_ifs <;> norm_num)
      have h4R : (4 : ℝ) ≤ ((C.filter fun e => !prismMatch e).card : ℝ) := by exact_mod_cast hnonM
      linarith
  have hle3 := hopt prismFrac hfeas
  linarith

/-- Concrete 4-vertex trivalent star `K_{1,3}` on `Fin 4` (leaves `0, 1, 2`, center `3`). -/
def star3Graph : SimpleGraph (Fin 4) where
  Adj u v := (u = 3 ∧ v ≠ 3) ∨ (v = 3 ∧ u ≠ 3)
  symm := ⟨by rintro u v (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> simp [h]⟩
  loopless := ⟨by rintro u (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h rfl⟩

instance : DecidableRel star3Graph.Adj := fun u v => by
  unfold star3Graph; infer_instance

private theorem star3Graph_isTree : star3Graph.IsTree := by
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · by_cases hu : u = 3
    · subst hu
      by_cases hv : v = 3
      · subst hv; exact ⟨SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨rfl, hv⟩) SimpleGraph.Walk.nil⟩
    · by_cases hv : v = 3
      · subst hv; exact ⟨SimpleGraph.Walk.cons (Or.inr ⟨rfl, hu⟩) SimpleGraph.Walk.nil⟩
      · exact ⟨SimpleGraph.Walk.cons (Or.inr ⟨rfl, hu⟩)
          (SimpleGraph.Walk.cons (Or.inl ⟨rfl, hv⟩) SimpleGraph.Walk.nil)⟩
  · intro u c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    cases c with
    | nil => simp at hlen
    | cons h1 p1 =>
      cases p1 with
      | nil => simp at hlen
      | cons h2 p2 =>
        cases p2 with
        | nil => simp at hlen
        | cons h3 p3 =>
          have hnd := hc.support_nodup
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons] at hnd
          rcases h1 with ⟨rfl, hv1⟩ | ⟨rfl, hu1⟩
          · rcases h2 with ⟨h3', _⟩ | ⟨rfl, _⟩
            · exact hv1 h3'
            · have h3_in : (3 : Fin 4) ∈ p3.support := SimpleGraph.Walk.end_mem_support p3
              rcases List.nodup_cons.mp hnd with ⟨_, hnd2⟩
              rcases List.nodup_cons.mp hnd2 with ⟨h3_not, _⟩
              exact h3_not h3_in
          · rcases h2 with ⟨_, hv2⟩ | ⟨_, h3ne3⟩
            · rcases h3 with ⟨h3', _⟩ | ⟨h3', _⟩
              · exact hv2 h3'
              · rcases List.nodup_cons.mp hnd with ⟨h3_not, _⟩
                exact h3_not (List.mem_cons_of_mem _ (h3' ▸ SimpleGraph.Walk.start_mem_support p3))
            · exact h3ne3 rfl

def star3Leaf : Fin 3 ↪ Fin 4 := Fin.castSuccEmb

private lemma star3Leaf_ne3 (i : Fin 3) : star3Leaf i ≠ (3 : Fin 4) := by
  revert i; decide

private def star3Path (i j : Fin 3) : star3Graph.Walk (star3Leaf i) (star3Leaf j) :=
  SimpleGraph.Walk.cons (Or.inr ⟨rfl, star3Leaf_ne3 i⟩)
    (SimpleGraph.Walk.cons (Or.inl ⟨rfl, star3Leaf_ne3 j⟩) SimpleGraph.Walk.nil)

private lemma star3Path_isPath {i j : Fin 3} (hij : i ≠ j) : (star3Path i j).IsPath := by
  unfold star3Path
  refine SimpleGraph.Walk.IsPath.cons (SimpleGraph.Walk.IsPath.cons .nil ?_) ?_
  · change (3 : Fin 4) ∉ [star3Leaf j]
    simp only [List.mem_singleton]
    exact (star3Leaf_ne3 j).symm
  · change star3Leaf i ∉ [(3 : Fin 4), star3Leaf j]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨star3Leaf_ne3 i, fun h => hij (star3Leaf.injective h)⟩

private lemma star3Path_edges (i j : Fin 3) :
    (star3Path i j).edges = [s(star3Leaf i, (3 : Fin 4)), s((3 : Fin 4), star3Leaf j)] :=
  rfl

/-- `treePathDist` and `treePathVec` positive and negative checks on `star3Graph`. -/
theorem test_treePathDist_pos_and_neg :
    ∃ hT : star3Graph.IsTree,
      treePathDist hT star3Leaf (fun _ => (1 : ℝ)) (mkEdge 0 1 (by decide)) = 2 ∧
      ¬ (treePathDist hT star3Leaf (fun _ => (1 : ℝ)) (mkEdge 0 1 (by decide)) = 1) := by
  refine ⟨star3Graph_isTree, ?_⟩
  have hp_eq : (star3Graph_isTree.existsUnique_path (star3Leaf 0) (star3Leaf 1)).choose = star3Path 0 1 := by
    apply (star3Graph_isTree.existsUnique_path (star3Leaf 0) (star3Leaf 1)).unique
    · exact (star3Graph_isTree.existsUnique_path (star3Leaf 0) (star3Leaf 1)).choose_spec.1
    · exact star3Path_isPath (by decide)
  have hval : treePathDist star3Graph_isTree star3Leaf (fun _ => (1 : ℝ)) (mkEdge 0 1 (by decide)) = 2 := by
    change treePathDist star3Graph_isTree star3Leaf (fun _ => (1 : ℝ)) ⟨(0, 1), by decide⟩ = 2
    unfold treePathDist treePathVec
    rw [hp_eq, star3Path_edges]
    simp only [List.mem_cons, List.not_mem_nil, or_false, mul_one]
    have hcard : (Finset.univ.filter fun te : star3Graph.edgeFinset =>
        te.1 = s(star3Leaf 0, (3 : Fin 4)) ∨ te.1 = s((3 : Fin 4), star3Leaf 1)).card = 2 := by
      decide
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero, hcard]
    norm_num
  exact ⟨hval, by linarith⟩

/-- `IsValidRotSys`, `IsCyclicShift`, `RotEquiv`, `restrictRot`, `reverseRot`, `SubRotIso`,
`IsKynclRealizable`, `quadRot`, `rotCross`, `convexRot`, `twistedRot`, `d6Rot`, `a8Rot`,
`predOfSuccAbove`, and `joinRot` positive and negative checks. -/
theorem test_rotSys_defs_pos :
    IsValidRotSys (convexRot 4) ∧
    IsCyclicShift [1, 2, 3] [2, 3, 1] ∧
    RotEquiv (convexRot 4) (convexRot 4) ∧
    reverseRot (convexRot 3) 0 = [2, 1] ∧
    SubRotIso badRot4 badRot4 ∧
    IsKynclRealizable (convexRot 5) ∧
    rotCross quadRot (mkEdge 0 2 (by decide)) (mkEdge 1 3 (by decide)) ∧
    rotCross (twistedRot 4) (mkEdge 0 3 (by decide)) (mkEdge 1 2 (by decide)) ∧
    predOfSuccAbove (0 : Fin 4) 1 = some 0 ∧
    IsValidRotSys (joinRot (convexRot 3) 0 (convexRot 3) 0) := by
  refine ⟨convexRot_isValid 4, ⟨1, by decide⟩, fun v => ⟨0, by simp⟩, by decide,
    ⟨Function.Embedding.refl _, false, fun v => ⟨0, by simp [restrictRot]; fin_cases v <;> decide⟩⟩,
    convexRot_isKynclRealizable 5, ?_, ?_, by decide,
    joinRot_isValid (convexRot_isValid 3) (convexRot_isValid 3)⟩
  · refine ⟨Function.Embedding.refl _, fun v => ⟨0, by fin_cases v <;> decide⟩, by decide, by decide⟩
  · rw [rotCross_twistedRot_iff]; unfold twistedCross; decide

theorem test_isValidRotSys_neg :
    ¬ IsValidRotSys (fun _ : Fin 3 => []) := by
  intro hV
  have h := ((hV 0).2 1).mpr (by decide)
  simp at h

private lemma list_rotate_mod_self {α : Type} (l : List α) (k : ℕ) :
    l.rotate k = l.rotate (k % l.length) := by
  have h : k = l.length * (k / l.length) + k % l.length := (Nat.div_add_mod k l.length).symm
  conv_lhs => rw [h, ← List.rotate_rotate]
  have hmul : ∀ m : ℕ, l.rotate (l.length * m) = l := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, List.rotate_length]
  rw [hmul]

theorem test_isCyclicShift_neg :
    ¬ IsCyclicShift [1, 2, 3] [1, 3, 2] := by
  rintro ⟨k, hk⟩
  rw [list_rotate_mod_self] at hk
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h3 with h | h | h <;> simp [h] at hk

theorem test_rotEquiv_neg :
    ¬ RotEquiv quadRot badRot4 := by
  intro hE
  rcases hE 2 with ⟨k, hk⟩
  rw [list_rotate_mod_self] at hk
  have hlen : (quadRot 2).length = 3 := by decide
  rw [hlen] at hk
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h3 with h | h | h <;> rw [h] at hk <;> simp [quadRot, badRot4] at hk

theorem test_subRotIso_neg :
    ¬ SubRotIso (convexRot 4) badRot4 :=
  (convexRot_isKynclRealizable 4).1

theorem test_isKynclRealizable_neg_bad4 :
    ¬ IsKynclRealizable badRot4 := fun h =>
  h.1 ⟨Function.Embedding.refl _, false, fun v => ⟨0, by fin_cases v <;> decide⟩⟩

theorem test_isKynclRealizable_neg_bad5A :
    ¬ IsKynclRealizable badRot5A := fun h =>
  h.2.1 ⟨Function.Embedding.refl _, false, fun v => ⟨0, by fin_cases v <;> decide⟩⟩

theorem test_isKynclRealizable_neg_bad5B :
    ¬ IsKynclRealizable badRot5B := fun h =>
  h.2.2 ⟨Function.Embedding.refl _, false, fun v => ⟨0, by fin_cases v <;> decide⟩⟩

theorem test_rotCross_quadRot_neg :
    ¬ rotCross quadRot (mkEdge 0 1 (by decide)) (mkEdge 2 3 (by decide)) := by
  rw [rotCross_four_iff (by intro v; fin_cases v <;> decide : IsValidRotSys quadRot)]
  decide

theorem test_rotCross_twistedRot_neg :
    ¬ rotCross (twistedRot 4) (mkEdge 0 2 (by decide)) (mkEdge 1 3 (by decide)) := by
  rw [rotCross_twistedRot_iff]
  unfold twistedCross; decide

theorem test_predOfSuccAbove_neg :
    ¬ (predOfSuccAbove (0 : Fin 4) 0 = some 0) := by
  decide

theorem test_joinRot_disjoint_neg :
    ¬ rotCross (joinRot (convexRot 3) 0 (convexRot 3) 0)
      (mkEdge (Fin.castAdd 2 0) (Fin.castAdd 2 1) (by decide))
      (mkEdge (Fin.natAdd 2 0) (Fin.natAdd 2 1) (by decide)) :=
  (joinRot_rotCross_cases (convexRot_isValid 3) (convexRot_isValid 3)).2.2.2.2.2
    0 1 0 1 (by decide) (by decide)

/-! ### 1b. Separate Negative and Affirmative Calibration Tests -/

/-- `treePathVec` marks the tree edge `{0, 3}` on the star path `0 - 3 - 1`. -/
theorem test_treePathVec_pos :
    ∀ hT : star3Graph.IsTree,
      treePathVec hT star3Leaf (mkEdge 0 1 (by decide)) ⟨s(0, 3), by decide⟩ = 1 := by
  intro hT
  have hp_eq : (hT.existsUnique_path (star3Leaf 0) (star3Leaf 1)).choose = star3Path 0 1 :=
    (hT.existsUnique_path _ _).unique (hT.existsUnique_path _ _).choose_spec.1
      (star3Path_isPath (by decide))
  change treePathVec hT star3Leaf ⟨(0, 1), by decide⟩ ⟨s(0, 3), by decide⟩ = 1
  unfold treePathVec
  rw [hp_eq, star3Path_edges]
  simp [star3Leaf]

/-- `treePathVec` does not mark the tree edge `{2, 3}`, which is off the star path `0 - 3 - 1`. -/
theorem test_treePathVec_neg :
    ∀ hT : star3Graph.IsTree,
      ¬ (treePathVec hT star3Leaf (mkEdge 0 1 (by decide)) ⟨s(2, 3), by decide⟩ = 1) := by
  intro hT
  have hp_eq : (hT.existsUnique_path (star3Leaf 0) (star3Leaf 1)).choose = star3Path 0 1 :=
    (hT.existsUnique_path _ _).unique (hT.existsUnique_path _ _).choose_spec.1
      (star3Path_isPath (by decide))
  change ¬ (treePathVec hT star3Leaf ⟨(0, 1), by decide⟩ ⟨s(2, 3), by decide⟩ = 1)
  unfold treePathVec
  rw [hp_eq, star3Path_edges]
  simp [star3Leaf]

/-- `treePathDist` with unit lengths between leaves `0` and `1` is not `1` (it is `2`). -/
theorem test_treePathDist_neg :
    ∀ hT : star3Graph.IsTree,
      ¬ (treePathDist hT star3Leaf (fun _ => (1 : ℝ)) (mkEdge 0 1 (by decide)) = 1) := by
  intro hT h1
  obtain ⟨_, h2, _⟩ := test_treePathDist_pos_and_neg
  have h2' : treePathDist hT star3Leaf (fun _ => (1 : ℝ)) (mkEdge 0 1 (by decide)) = 2 := h2
  rw [h1] at h2'
  norm_num at h2'

/-- `nextFin` on `Fin 3` sends `2` to `0`, not to itself. -/
theorem test_nextFin_neg :
    nextFin (by decide : 0 < 3) 2 ≠ 2 := by
  decide

/-- `cutEdges {0}` on `Fin 4` excludes the edge `{1, 2}`, which has no endpoint in `{0}`. -/
theorem test_cutEdges_neg :
    ¬ (mkEdge (1 : Fin 4) 2 (by decide) ∈ cutEdges ({0} : Finset (Fin 4))) := by
  decide

/-- Restricting `convexRot 4` to `{0, 1, 2}` keeps row `2 ↦ [3, 0, 1]` as `[0, 1]`. -/
theorem test_restrictRot_pos :
    restrictRot (convexRot 4) (Fin.castSuccEmb : Fin 3 ↪ Fin 4) 2 = [0, 1] := by
  decide

/-- The restricted row keeps the cyclic order of `convexRot 4`, so it is not `[1, 0]`. -/
theorem test_restrictRot_neg :
    restrictRot (convexRot 4) (Fin.castSuccEmb : Fin 3 ↪ Fin 4) 2 ≠ [1, 0] := by
  decide

/-- `reverseRot (convexRot 3)` reverses row `0 ↦ [1, 2]`, so it is not `[1, 2]`. -/
theorem test_reverseRot_neg :
    ¬ (reverseRot (convexRot 3) 0 = [1, 2]) := by
  decide

/-- `badRot5A` is a valid rotation system on `Fin 5`. -/
theorem test_badRot5A_pos :
    IsValidRotSys badRot5A := by
  intro v; fin_cases v <;> decide

/-- `badRot5B` is a valid rotation system on `Fin 5`. -/
theorem test_badRot5B_pos :
    IsValidRotSys badRot5B := by
  intro v; fin_cases v <;> decide

/-- `d6Rot` is a valid rotation system on `Fin 6`. -/
theorem test_d6Rot_pos :
    IsValidRotSys d6Rot :=
  d6Rot_isValid

/-- In `d6Rot` the edges `{0, 4}` and `{1, 2}` cross, so they do not form a plane set. -/
theorem test_d6Rot_neg :
    ¬ IsPlane (rotCross d6Rot)
      {mkEdge (0 : Fin 6) 4 (by decide), mkEdge (1 : Fin 6) 2 (by decide)} := by
  intro hP
  have hc : rotCross d6Rot ⟨(0, 4), by decide⟩ ⟨(1, 2), by decide⟩ :=
    rotCross_of_mkOrd4 d6Rot_isValid 0 1 2 4 (by decide) (by decide) (by decide)
      ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩ (by decide)
  exact hP _ (by decide) _ (by decide) hc

/-- `a8Rot` is a valid rotation system on `Fin 8`. -/
theorem test_a8Rot_pos :
    IsValidRotSys a8Rot :=
  a8Rot_isValid

/-- In `a8Rot` the edges `{0, 3}` and `{1, 2}` cross, so they do not form a plane set. -/
theorem test_a8Rot_neg :
    ¬ IsPlane (rotCross a8Rot)
      {mkEdge (0 : Fin 8) 3 (by decide), mkEdge (1 : Fin 8) 2 (by decide)} := by
  intro hP
  have hc : rotCross a8Rot ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩ :=
    rotCross_of_mkOrd4 a8Rot_isValid 0 1 2 3 (by decide) (by decide) (by decide)
      ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩ (by decide)
  exact hP _ (by decide) _ (by decide) hc

/-! ### 2. Hypothesis-Satisfiability Witnesses for All Binder-Bearing Compared Theorems -/

/-- Witness that all hypotheses of `tightPath_laman_completion` are jointly satisfiable
(4-vertex trivalent star `star3Graph` with `n = 3` leaves, unit edge lengths, `w = 2`, `F = univ`). -/
theorem witness_tightPath_laman_completion :
    ∃ (n : ℕ) (_hn : 3 ≤ n)
      (cross : Edge n → Edge n → Prop) (_hcross : IsSimpleCrossingRel cross)
      (w : Edge n → ℝ) (_hw : StrictUncrossing cross w)
      (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (G : SimpleGraph W) (_ : DecidableRel G.Adj)
      (hTree : G.IsTree)
      (leaf : Fin n ↪ W)
      (_hLeafDeg : ∀ i : Fin n, G.degree (leaf i) = 1)
      (_hNonLeafDeg : ∀ v : W, v ∉ Set.range leaf → G.degree v = 3)
      (len : G.edgeFinset → ℝ)
      (_hIntNonneg : ∀ te : G.edgeFinset, (∀ i : Fin n, leaf i ∉ te.1) → 0 ≤ len te)
      (_hLe : ∀ e : Edge n, treePathDist hTree leaf len e ≤ w e)
      (F : Finset (Edge n))
      (_hTight : ∀ e ∈ F, treePathDist hTree leaf len e = w e)
      (_hIndep : LinearIndependent ℝ (fun e : F => treePathVec hTree leaf e.1)),
      True := by
  have hpath_all : ∀ e : Edge 3,
      (star3Graph_isTree.existsUnique_path (star3Leaf e.1.1) (star3Leaf e.1.2)).choose =
      star3Path e.1.1 e.1.2 := fun e =>
    (star3Graph_isTree.existsUnique_path (star3Leaf e.1.1) (star3Leaf e.1.2)).unique
      (star3Graph_isTree.existsUnique_path _ _).choose_spec.1
      (star3Path_isPath (ne_of_lt e.2))
  have hcard_all : ∀ e : Edge 3,
      (Finset.univ.filter fun te : star3Graph.edgeFinset =>
        te.1 = s(star3Leaf e.1.1, (3 : Fin 4)) ∨ te.1 = s((3 : Fin 4), star3Leaf e.1.2)).card = 2 := by
    decide
  have hdist : ∀ e : Edge 3,
      treePathDist star3Graph_isTree star3Leaf (fun _ => (1 : ℝ)) e = 2 := by
    intro e
    unfold treePathDist treePathVec
    rw [hpath_all e, star3Path_edges]
    simp only [List.mem_cons, List.not_mem_nil, or_false, mul_one,
      Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero, hcard_all e]
    norm_num
  have hindep : LinearIndependent ℝ
      (fun e : (Finset.univ : Finset (Edge 3)) => treePathVec star3Graph_isTree star3Leaf e.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvec : ∀ (e : Edge 3) (te : star3Graph.edgeFinset),
        treePathVec star3Graph_isTree star3Leaf e te =
        if te.1 = s(star3Leaf e.1.1, (3 : Fin 4)) ∨ te.1 = s((3 : Fin 4), star3Leaf e.1.2) then 1 else 0 := by
      intro e te
      unfold treePathVec; rw [hpath_all e, star3Path_edges]; simp
    let e01 : (Finset.univ : Finset (Edge 3)) := ⟨⟨(0, 1), by decide⟩, Finset.mem_univ _⟩
    let e02 : (Finset.univ : Finset (Edge 3)) := ⟨⟨(0, 2), by decide⟩, Finset.mem_univ _⟩
    let e12 : (Finset.univ : Finset (Edge 3)) := ⟨⟨(1, 2), by decide⟩, Finset.mem_univ _⟩
    have hsum_eq : ∀ te : star3Graph.edgeFinset,
        g e01 * treePathVec star3Graph_isTree star3Leaf e01.1 te +
        g e02 * treePathVec star3Graph_isTree star3Leaf e02.1 te +
        g e12 * treePathVec star3Graph_isTree star3Leaf e12.1 te = 0 := by
      intro te
      have h0 := congrFun hg te
      have huniv : (Finset.univ : Finset (Finset.univ : Finset (Edge 3))) = {e01, e02, e12} := by decide
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [huniv] at h0
      simpa [e01, e02, e12, add_assoc] using h0
    have hte0 : g e01 + g e02 = 0 := by
      have h := hsum_eq ⟨s(0, 3), by decide⟩
      rw [hvec, hvec, hvec] at h
      simp [e01, e02, e12, star3Leaf] at h; linarith
    have hte1 : g e01 + g e12 = 0 := by
      have h := hsum_eq ⟨s(1, 3), by decide⟩
      rw [hvec, hvec, hvec] at h
      simp [e01, e02, e12, star3Leaf] at h; linarith
    have hte2 : g e02 + g e12 = 0 := by
      have h := hsum_eq ⟨s(2, 3), by decide⟩
      rw [hvec, hvec, hvec] at h
      simp [e01, e02, e12, star3Leaf] at h; linarith
    intro i
    have hcases : i = e01 ∨ i = e02 ∨ i = e12 := by revert i; decide
    rcases hcases with rfl | rfl | rfl <;> linarith
  exact ⟨3, by decide, fun _ _ => False, ⟨fun _ _ h => h, fun _ _ h => h.elim⟩,
    fun _ => 2, fun _ _ h => h.elim,
    Fin 4, inferInstance, inferInstance, star3Graph, inferInstance, star3Graph_isTree,
    star3Leaf, fun i => by revert i; decide,
    fun v hv => by
      have hv3 : v = 3 := by
        fin_cases v
        · exact False.elim (hv ⟨0, rfl⟩)
        · exact False.elim (hv ⟨1, rfl⟩)
        · exact False.elim (hv ⟨2, rfl⟩)
        · rfl
      subst hv3; decide,
    fun _ => 1, fun _ _ => by norm_num, fun e => le_of_eq (hdist e),
    Finset.univ, fun e _ => hdist e, hindep, trivial⟩

/-- Witness that all hypotheses of `subtourExact_minTour_extends_to_plane_laman` are jointly satisfiable. -/
theorem witness_subtourExact_minTour_extends_to_plane_laman :
    ∃ (n : ℕ) (hn : 3 ≤ n)
      (cross : Edge n → Edge n → Prop) (_hcross : IsSimpleCrossingRel cross)
      (w : Edge n → ℝ) (_hw : StrictUncrossing cross w)
      (_hexact : IsSubtourExact hn w)
      (C : Finset (Edge n)) (_hC : IsMinCostTour hn w C),
      True :=
  ⟨3, by decide, rotCross (convexRot 3), rotCross_isSimpleCrossingRel (convexRot 3),
    fun _ => 0,
    fun e₁ e₂ ⟨f, _, _, _⟩ => by have := Fintype.card_le_of_injective f f.injective; simp at this,
    test_isSubtourExact_pos,
    Finset.univ,
    ⟨test_nextFin_tour_pos.2, fun _ _ => by simp⟩,
    trivial⟩

/-- Witness that all hypotheses of `small_orders_3_4_5_admit_exact_strict_uncrossing` are jointly satisfiable. -/
theorem witness_small_orders_3_4_5 :
    ∃ (n : ℕ) (_hn3 : 3 ≤ n) (_hn5 : n ≤ 5)
      (R : RotSys n) (_hV : IsValidRotSys R) (_hK : IsKynclRealizable R),
      True :=
  ⟨4, by decide, by decide, convexRot 4, convexRot_isValid 4, convexRot_isKynclRealizable 4, trivial⟩

/-- Witness that all hypotheses of `join_preserves_realizable_strict_uncrossing_and_subtour_exact` are jointly satisfiable. -/
theorem witness_join_preserves :
    ∃ (m₁ m₂ : ℕ) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
      (R₁ : RotSys (m₁ + 1)) (_p : Fin (m₁ + 1))
      (R₂ : RotSys (m₂ + 1)) (_q : Fin (m₂ + 1))
      (_hV₁ : IsValidRotSys R₁) (_hV₂ : IsValidRotSys R₂)
      (_hK₁ : IsKynclRealizable R₁) (_hK₂ : IsKynclRealizable R₂)
      (w₁ : Edge (m₁ + 1) → ℝ) (w₂ : Edge (m₂ + 1) → ℝ)
      (_hS₁ : StrictUncrossing (rotCross R₁) w₁) (_hS₂ : StrictUncrossing (rotCross R₂) w₂)
      (_hE₁ : IsSubtourExact (by omega : 3 ≤ m₁ + 1) w₁)
      (_hE₂ : IsSubtourExact (by omega : 3 ≤ m₂ + 1) w₂),
      True :=
  ⟨2, 2, by decide, by decide, convexRot 3, 0, convexRot 3, 0,
    convexRot_isValid 3, convexRot_isValid 3,
    convexRot_isKynclRealizable 3, convexRot_isKynclRealizable 3,
    fun _ => 0, fun _ => 0,
    fun e₁ e₂ ⟨f, _, _, _⟩ => by have := Fintype.card_le_of_injective f f.injective; simp at this,
    fun e₁ e₂ ⟨f, _, _, _⟩ => by have := Fintype.card_le_of_injective f f.injective; simp at this,
    test_isSubtourExact_pos, test_isSubtourExact_pos, trivial⟩

/-- Witness that all hypotheses of `convex_sharpness_2n_minus_3` are jointly satisfiable. -/
theorem witness_convex_sharpness_2n_minus_3 :
    ∃ (n : ℕ) (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

/-- Witness that all hypotheses of `order_ge_32_all_crossed_no_plane_star_tour` are jointly satisfiable. -/
theorem witness_order_ge_32 :
    ∃ (n : ℕ) (_ : 32 ≤ n), True :=
  ⟨32, le_rfl, trivial⟩

/-- Witness that all hypotheses of `rotCross_isSimpleCrossingRel` are jointly satisfiable. -/
theorem witness_rotCross_isSimpleCrossingRel :
    ∃ (n : ℕ) (_R : RotSys n), True :=
  ⟨3, convexRot 3, trivial⟩

/-- Witness that all hypotheses of `twistedRot_realizable_and_exact_strict_uncrossing` are jointly satisfiable. -/
theorem witness_twistedRot :
    ∃ (m : ℕ) (_ : 3 ≤ m), True :=
  ⟨3, le_rfl, trivial⟩

end PlaneLamanTour.Sanity
