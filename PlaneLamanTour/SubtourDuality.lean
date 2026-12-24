/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour.LamanCompletion
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Self-Contained Finite-Dimensional Conic LP Duality and Attainment -/

section ConicLP

/-- Finitely generated convex cone `{ ∑ i, λ i • A i | λ ≥ 0 }` in `κ → ℝ`. -/
def fgCone {ι κ : Type} [Fintype ι] (A : ι → (κ → ℝ)) : Set (κ → ℝ) :=
  { y | ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i : ι, l i • A i = y }

lemma fgCone_convex {ι κ : Type} [Fintype ι] (A : ι → (κ → ℝ)) :
    Convex ℝ (fgCone A) := by
  rintro x ⟨lx, hlx, rfl⟩ y ⟨ly, hly, rfl⟩ a b ha hb _
  refine ⟨fun i => a * lx i + b * ly i, fun i => add_nonneg (mul_nonneg ha (hlx i)) (mul_nonneg hb (hly i)), ?_⟩
  ext k
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring

lemma fgCone_zero_mem {ι κ : Type} [Fintype ι] (A : ι → (κ → ℝ)) :
    (0 : κ → ℝ) ∈ fgCone A :=
  ⟨0, fun _ => le_refl 0, by simp⟩

lemma fgCone_smul_mem {ι κ : Type} [Fintype ι] (A : ι → (κ → ℝ))
    {y : κ → ℝ} (hy : y ∈ fgCone A) {t : ℝ} (ht : 0 ≤ t) :
    t • y ∈ fgCone A := by
  rcases hy with ⟨l, hl, rfl⟩
  refine ⟨fun i => t * l i, fun i => mul_nonneg ht (hl i), ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [smul_smul]

/-- Carathéodory's theorem for finitely generated cones: every point in `fgCone A`
is a nonnegative combination of a linearly independent subset of generators. -/
lemma fgCone_caratheodory {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (A : ι → (κ → ℝ)) {y : κ → ℝ} (hy : y ∈ fgCone A) :
    ∃ (S : Finset ι), LinearIndependent ℝ (fun i : S => A i.1) ∧
      ∃ l : S → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i : S, l i • A i.1 = y := by
  classical
  -- Strong induction on the support size of l
  have haux : ∀ m : ℕ, ∀ l : ι → ℝ, (∀ i, 0 ≤ l i) → ∑ i : ι, l i • A i = y →
      (Finset.univ.filter fun i => 0 < l i).card ≤ m →
      ∃ (S : Finset ι), LinearIndependent ℝ (fun i : S => A i.1) ∧
        ∃ l' : S → ℝ, (∀ i, 0 ≤ l' i) ∧ ∑ i : S, l' i • A i.1 = y := by
    intro m
    induction m with
    | zero =>
      intro l hl hsum hcard
      have hemp : Finset.univ.filter (fun i => 0 < l i) = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hl0 : ∀ i, l i = 0 := fun i => by
        by_contra hne
        have hpos : 0 < l i := lt_of_le_of_ne (hl i) (Ne.symm hne)
        have hmem : i ∈ Finset.univ.filter (fun j => 0 < l j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
        rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
      refine ⟨∅, linearIndependent_empty_type, fun i => False.elim (Finset.notMem_empty _ i.2),
        fun i => False.elim (Finset.notMem_empty _ i.2), ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rw [← hsum]
      exact (Finset.sum_eq_zero fun i _ => by rw [hl0 i, zero_smul]).symm
    | succ m ih =>
      intro l hl hsum hcard
      let S : Finset ι := Finset.univ.filter fun i => 0 < l i
      by_cases hli : LinearIndependent ℝ (fun i : S => A i.1)
      · refine ⟨S, hli, fun i => l i.1, fun i => hl i.1, ?_⟩
        rw [← hsum, Finset.sum_coe_sort S (fun i => l i • A i)]
        refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
        have hnotpos : ¬ 0 < l i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have h0 : l i = 0 := le_antisymm (not_lt.mp hnotpos) (hl i)
        rw [h0, zero_smul]
      · -- Dependent on S: obtain nonzero c : S → ℝ with ∑ c i • A i = 0 and some c i₀ > 0
        rw [Fintype.linearIndependent_iff] at hli
        push_neg at hli
        obtain ⟨c₀, hc₀_sum, i₀, hi₀_ne⟩ := hli
        obtain ⟨c, hc_sum, i₁, hi₁_pos⟩ : ∃ c : S → ℝ,
            (∑ i : S, c i • A i.1 = 0) ∧ ∃ i₁ : S, 0 < c i₁ := by
          rcases lt_or_gt_of_ne hi₀_ne with hlt | hgt
          · refine ⟨-c₀, ?_, i₀, by simp [hlt]⟩
            simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hc₀_sum, neg_zero]
          · exact ⟨c₀, hc₀_sum, i₀, hgt⟩
        let pos : Finset S := Finset.univ.filter fun i => 0 < c i
        have hpos_ne : pos.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁_pos⟩⟩
        obtain ⟨i_min, hi_min_pos, hi_min_le⟩ :=
          Finset.exists_min_image pos (fun i => l i.1 / c i) hpos_ne
        let t : ℝ := l i_min.1 / c i_min
        have hc_min_pos : 0 < c i_min := (Finset.mem_filter.mp hi_min_pos).2
        have hl_min_pos : 0 < l i_min.1 := (Finset.mem_filter.mp i_min.2).2
        have ht_pos : 0 < t := div_pos hl_min_pos hc_min_pos
        let l' : ι → ℝ := fun i => if hi : i ∈ S then l i - t * c ⟨i, hi⟩ else 0
        have hl'_nn : ∀ i, 0 ≤ l' i := by
          intro i
          dsimp [l']
          split_ifs with hi
          · by_cases hci : 0 < c ⟨i, hi⟩
            · have hle : t ≤ l i / c ⟨i, hi⟩ :=
                hi_min_le ⟨i, hi⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩)
              have hmul : t * c ⟨i, hi⟩ ≤ l i := (le_div_iff₀ hci).mp hle
              linarith
            · have hle0 : c ⟨i, hi⟩ ≤ 0 := not_lt.mp hci
              have hprod : t * c ⟨i, hi⟩ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) hle0
              linarith [hl i]
          · exact le_refl 0
        have hl'_sum : ∑ i : ι, l' i • A i = y := by
          have h1 : ∑ i : ι, l' i • A i = ∑ i ∈ S, l' i • A i := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
            simp [l', hi]
          have h2 : ∑ i : ι, l i • A i = ∑ i ∈ S, l i • A i := by
            refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
            have hnotpos : ¬ 0 < l i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have h0 : l i = 0 := le_antisymm (not_lt.mp hnotpos) (hl i)
            rw [h0, zero_smul]
          rw [h1, ← hsum, h2, ← Finset.sum_coe_sort S, ← Finset.sum_coe_sort S]
          have hsub : ∑ i : S, l' i.1 • A i.1 =
              (∑ i : S, l i.1 • A i.1) - t • (∑ i : S, c i • A i.1) := by
            rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [l', dif_pos i.2, sub_smul, smul_smul]
          rw [hsub, hc_sum, smul_zero, sub_zero]
        have hsupp_sub : Finset.univ.filter (fun i => 0 < l' i) ⊆ S.erase i_min.1 := by
          intro i hi
          have hpos' := (Finset.mem_filter.mp hi).2
          have hiS : i ∈ S := by
            by_contra hns; simp [l', hns] at hpos'
          refine Finset.mem_erase.mpr ⟨?_, hiS⟩
          intro heq
          subst heq
          have hval : l' i_min.1 = 0 := by
            simp only [l', dif_pos i_min.2, t]
            have hsub : (⟨i_min.1, i_min.2⟩ : S) = i_min := Subtype.eta i_min i_min.2
            rw [hsub]
            field_simp [ne_of_gt hc_min_pos]; ring
          linarith
        have hcard' : (Finset.univ.filter fun i => 0 < l' i).card ≤ m := by
          have h1 := Finset.card_le_card hsupp_sub
          have hScard : S.card ≤ m + 1 := hcard
          rw [Finset.card_erase_of_mem i_min.2] at h1
          omega
        exact ih l' hl'_nn hl'_sum hcard'
  rcases hy with ⟨l, hl, hsum⟩
  exact haux (Finset.univ.filter fun i => 0 < l i).card l hl hsum (le_refl _)

/-- Every finitely generated cone in finite dimensions is closed. -/
theorem fgCone_isClosed {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → (κ → ℝ)) : IsClosed (fgCone A) := by
  classical
  let indSets : Finset (Finset ι) :=
    Finset.univ.filter fun S => LinearIndependent ℝ (fun i : S => A i.1)
  let piece (S : Finset ι) : Set (κ → ℝ) :=
    { y | ∃ l : S → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i : S, l i • A i.1 = y }
  have hEq : fgCone A = ⋃ S ∈ (indSets : Set (Finset ι)), piece S := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_coe, indSets, Finset.mem_filter, Finset.mem_univ,
      true_and, piece, Set.mem_setOf_eq]
    constructor
    · intro hy
      obtain ⟨S, hli, l, hl, hsum⟩ := fgCone_caratheodory A hy
      exact ⟨S, hli, l, hl, hsum⟩
    · rintro ⟨S, _, l, hl, rfl⟩
      refine ⟨fun i => if hi : i ∈ S then l ⟨i, hi⟩ else 0, fun i => by
        dsimp only
        split_ifs with hi
        · exact hl ⟨i, hi⟩
        · exact le_refl 0, ?_⟩
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · rw [← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun i _ => by simp [i.2]
      · intro i _ hi; simp [hi]
  rw [hEq]
  refine (Finset.finite_toSet indSets).isClosed_biUnion fun S hS => ?_
  have hli : LinearIndependent ℝ (fun i : S => A i.1) := (Finset.mem_filter.mp hS).2
  let L : (S → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun l => ∑ i : S, l i • A i.1
      map_add' := fun l₁ l₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a l => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, smul_smul] }
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro l hl
    rw [Fintype.linearIndependent_iff] at hli
    ext i
    exact hli l hl i
  obtain ⟨G, hGL⟩ := L.exists_leftInverse_of_injective hker
  have hpiece_eq : piece S =
      (LinearMap.range L : Set (κ → ℝ)) ∩ G ⁻¹' { l : S → ℝ | ∀ i : S, 0 ≤ l i } := by
    ext y
    simp only [piece, Set.mem_setOf_eq, Set.mem_inter_iff, SetLike.mem_coe, LinearMap.mem_range,
      Set.mem_preimage]
    constructor
    · rintro ⟨l, hl, rfl⟩
      refine ⟨⟨l, rfl⟩, ?_⟩
      have hGl : G (∑ i : S, l i • A i.1) = l := LinearMap.congr_fun hGL l
      rwa [hGl]
    · rintro ⟨⟨l, rfl⟩, hGl⟩
      have hEqL : G (L l) = l := LinearMap.congr_fun hGL l
      rw [hEqL] at hGl
      exact ⟨l, hGl, rfl⟩
  rw [hpiece_eq]
  refine (LinearMap.range L).closed_of_finiteDimensional.inter ?_
  have horth_closed : IsClosed { l : S → ℝ | ∀ i : S, 0 ≤ l i } := by
    have : { l : S → ℝ | ∀ i : S, 0 ≤ l i } = ⋂ i : S, { l : S → ℝ | 0 ≤ l i } := by
      ext l; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  exact horth_closed.preimage G.continuous_of_finiteDimensional

/-- Conic LP Attainment: every feasible bounded-below standard-form finite-dimensional LP
attains its exact infimum. -/
theorem conic_lp_attains_inf {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : ι → (κ → ℝ)) (b : κ → ℝ) (c : ι → ℝ)
    (hFeas : ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i • M i = b)
    (hBdd : ∃ B : ℝ, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i : ι, x i • M i = b → B ≤ ∑ i : ι, c i * x i) :
    ∃ x_opt : ι → ℝ, (∀ i, 0 ≤ x_opt i) ∧ ∑ i : ι, x_opt i • M i = b ∧
      ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i : ι, x i • M i = b →
        ∑ i : ι, c i * x_opt i ≤ ∑ i : ι, c i * x i := by
  classical
  let vals : Set ℝ := { v | ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i • M i = b ∧ ∑ i : ι, c i * x i = v }
  have hne : vals.Nonempty := by
    rcases hFeas with ⟨x, hx, hMx⟩; exact ⟨_, x, hx, hMx, rfl⟩
  have hlb : BddBelow vals := by
    rcases hBdd with ⟨B, hB⟩
    exact ⟨B, by rintro _ ⟨x, hx, hMx, rfl⟩; exact hB x hx hMx⟩
  let v_star : ℝ := sInf vals
  -- Generators in (κ ⊕ Unit) → ℝ: A (inl i) = (M i, c i), A (inr ()) = (0, 1)
  let A : ι ⊕ Unit → (κ ⊕ Unit → ℝ) := fun j =>
    match j with
    | Sum.inl i => Sum.elim (M i) (fun _ => c i)
    | Sum.inr _ => Sum.elim 0 (fun _ => 1)
  have hK_closed : IsClosed (fgCone A) := fgCone_isClosed A
  -- Point (b, v_star + 1 / (m + 1)) lies in fgCone A for every m : ℕ
  let pt (t : ℝ) : κ ⊕ Unit → ℝ := Sum.elim b (fun _ => t)
  have hmem_approx : ∀ m : ℕ, pt (v_star + 1 / ((m : ℝ) + 1)) ∈ fgCone A := by
    intro m
    have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨v, ⟨x, hx, hMx, rfl⟩, hv_lt⟩ := Real.lt_sInf_add_pos hne hpos
    let r : ℝ := v_star + 1 / ((m : ℝ) + 1) - ∑ i : ι, c i * x i
    have hr_nn : 0 ≤ r := by linarith
    refine ⟨Sum.elim x (fun _ => r), fun j => by cases j with | inl i => exact hx i | inr _ => exact hr_nn, ?_⟩
    ext u
    rw [Fintype.sum_sum_type]
    cases u with
    | inl k =>
      have hk := congrFun hMx k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, pt, Sum.elim_inl,
        Fintype.sum_unique, Pi.zero_apply, mul_zero, add_zero]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
    | inr _ =>
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, pt, Sum.elim_inl,
        Sum.elim_inr, Fintype.sum_unique, mul_one, r]
      have hcomm : ∑ i : ι, x i * c i = ∑ i : ι, c i * x i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [hcomm]; ring
  -- Limit as m → ∞ gives pt v_star ∈ fgCone A!
  have htend : Filter.Tendsto (fun m : ℕ => pt (v_star + 1 / ((m : ℝ) + 1)))
      Filter.atTop (nhds (pt v_star)) := by
    rw [tendsto_pi_nhds]
    intro u
    cases u with
    | inl k => exact tendsto_const_nhds
    | inr _ =>
      simp only [pt, Sum.elim_inr]
      have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.add h0
  have hmem_lim : pt v_star ∈ fgCone A :=
    hK_closed.mem_of_tendsto htend (Filter.Eventually.of_forall hmem_approx)
  rcases hmem_lim with ⟨l, hl, hsum⟩
  let x_opt : ι → ℝ := fun i => l (Sum.inl i)
  have hx_nn : ∀ i, 0 ≤ x_opt i := fun i => hl (Sum.inl i)
  have hMx : ∑ i : ι, x_opt i • M i = b := by
    ext k
    have hk := congrFun hsum (Sum.inl k)
    rw [Fintype.sum_sum_type] at hk
    simpa [x_opt, A, pt, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_unique] using hk
  have hobj : ∑ i : ι, c i * x_opt i ≤ v_star := by
    have hu := congrFun hsum (Sum.inr ())
    rw [Fintype.sum_sum_type] at hu
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, pt, Sum.elim_inr,
      Fintype.sum_unique, mul_one] at hu
    have hr_nn : 0 ≤ l (Sum.inr ()) := hl (Sum.inr ())
    have hcomm : ∑ i : ι, x_opt i * c i = ∑ i : ι, c i * x_opt i :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith
  refine ⟨x_opt, hx_nn, hMx, fun x hx hM => ?_⟩
  have hge : v_star ≤ ∑ i : ι, c i * x i := csInf_le hlb ⟨x, hx, hM, rfl⟩
  linarith

/-- Conic LP Strong Duality: every feasible bounded-below standard-form finite-dimensional LP
has an exact dual solution `y : κ → ℝ` attaining zero duality gap. -/
theorem conic_lp_strong_duality {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : ι → (κ → ℝ)) (b : κ → ℝ) (c : ι → ℝ)
    (hFeas : ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i : ι, x i • M i = b)
    (hBdd : ∃ B : ℝ, ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → ∑ i : ι, x i • M i = b → B ≤ ∑ i : ι, c i * x i) :
    ∃ (x_opt : ι → ℝ) (y : κ → ℝ),
      (∀ i, 0 ≤ x_opt i) ∧ ∑ i : ι, x_opt i • M i = b ∧
      (∀ i, ∑ k : κ, y k * M i k ≤ c i) ∧
      ∑ k : κ, y k * b k = ∑ i : ι, c i * x_opt i := by
  classical
  obtain ⟨x_opt, hx_nn, hMx_opt, hopt⟩ := conic_lp_attains_inf M b c hFeas hBdd
  let v_star : ℝ := ∑ i : ι, c i * x_opt i
  -- Same closed convex cone K in (κ ⊕ Unit) → ℝ
  let A : ι ⊕ Unit → (κ ⊕ Unit → ℝ) := fun j =>
    match j with
    | Sum.inl i => Sum.elim (M i) (fun _ => c i)
    | Sum.inr _ => Sum.elim 0 (fun _ => 1)
  have hK_closed : IsClosed (fgCone A) := fgCone_isClosed A
  have hK_conv : Convex ℝ (fgCone A) := fgCone_convex A
  -- Step 1: For every ε > 0, there exists dual-feasible y with ∑ y k * b k > v_star - ε
  have hdual_approx : ∀ ε : ℝ, 0 < ε →
      ∃ y : κ → ℝ, (∀ i, ∑ k : κ, y k * M i k ≤ c i) ∧ v_star - ε < ∑ k : κ, y k * b k := by
    intro ε hε
    let p : κ ⊕ Unit → ℝ := Sum.elim b (fun _ => v_star - ε)
    have hp_not : p ∉ fgCone A := by
      rintro ⟨l, hl, hsum⟩
      let x : ι → ℝ := fun i => l (Sum.inl i)
      have hx : ∀ i, 0 ≤ x i := fun i => hl (Sum.inl i)
      have hMx : ∑ i : ι, x i • M i = b := by
        ext k
        have hk := congrFun hsum (Sum.inl k)
        rw [Fintype.sum_sum_type] at hk
        simpa [x, A, p, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Fintype.sum_unique] using hk
      have hu := congrFun hsum (Sum.inr ())
      rw [Fintype.sum_sum_type] at hu
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, p, Sum.elim_inr,
        Fintype.sum_unique, mul_one] at hu
      have hr : 0 ≤ l (Sum.inr ()) := hl (Sum.inr ())
      have hcomm : ∑ i : ι, x i * c i = ∑ i : ι, c i * x i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hge := hopt x hx hMx
      linarith
    obtain ⟨f, u, hf_lt, hf_gt⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hp_not
    have hu_neg : u < 0 := by
      have h0 := hf_gt 0 (fgCone_zero_mem A)
      rw [map_zero] at h0; exact h0
    have hf_nonneg : ∀ z ∈ fgCone A, 0 ≤ f z := by
      intro z hz
      by_contra hlt
      push_neg at hlt
      let t : ℝ := (-u) / (-f z) + 1
      have ht_pos : 0 < t := by
        have h1 : 0 < -u := by linarith
        have h2 : 0 < -f z := by linarith
        positivity
      have htz := hf_gt (t • z) (fgCone_smul_mem A hz (le_of_lt ht_pos))
      rw [map_smul, smul_eq_mul] at htz
      have hprod : t * f z = u + f z := by
        dsimp [t]; field_simp [ne_of_lt hlt]
      linarith
    -- Extract coordinates α : κ → ℝ and τ : ℝ of f
    let α : κ → ℝ := fun k => f (Pi.single (Sum.inl k) 1)
    let τ : ℝ := f (Pi.single (Sum.inr ()) 1)
    have hf_eval : ∀ z : κ ⊕ Unit → ℝ, f z = ∑ k : κ, α k * z (Sum.inl k) + τ * z (Sum.inr ()) := by
      intro z
      have hdecomp : z = ∑ j : κ ⊕ Unit, z j • Pi.single j (1 : ℝ) := by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Pi.single_eq_of_ne (Ne.symm hj')]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      conv_lhs => rw [hdecomp, map_sum]
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_smul, smul_eq_mul, α, τ]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      · exact mul_comm _ _
    have hτ_nn : 0 ≤ τ := by
      have hR_mem : A (Sum.inr ()) ∈ fgCone A :=
        ⟨Pi.single (Sum.inr ()) 1, fun j => by
          by_cases hj : j = Sum.inr ()
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj],
         by
          rw [Finset.sum_eq_single (Sum.inr ())]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact False.elim (h (Finset.mem_univ _))⟩
      have h := hf_nonneg _ hR_mem
      rw [hf_eval] at h
      simpa [A] using h
    have hτ_pos : 0 < τ := by
      by_contra h0
      have hτ0 : τ = 0 := le_antisymm (not_lt.mp h0) hτ_nn
      -- Evaluate on (b, v_star) ∈ fgCone A vs p = (b, v_star - ε)!
      have hopt_mem : Sum.elim b (fun _ => v_star) ∈ fgCone A := by
        refine ⟨Sum.elim x_opt (fun _ => 0), fun j => by cases j with | inl i => exact hx_nn i | inr _ => exact le_refl 0, ?_⟩
        ext u; rw [Fintype.sum_sum_type]
        cases u with
        | inl k =>
          have hk := congrFun hMx_opt k
          simpa [A, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_unique] using hk
        | inr _ =>
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, A, Sum.elim_inl,
            Sum.elim_inr, Fintype.sum_unique, mul_one, add_zero, v_star]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hge := hf_nonneg _ hopt_mem
      rw [hf_eval, hτ0] at hge
      have hlt_p : f p < 0 := lt_trans hf_lt hu_neg
      rw [hf_eval, hτ0] at hlt_p
      simp only [p, Sum.elim_inl, Sum.elim_inr, zero_mul, add_zero] at hge hlt_p
      linarith
    -- Set y k := -α k / τ!
    refine ⟨fun k => -α k / τ, fun i => ?_, ?_⟩
    · have hAi_mem : A (Sum.inl i) ∈ fgCone A :=
        ⟨Pi.single (Sum.inl i) 1, fun j => by
          by_cases hj : j = Sum.inl i
          · subst hj; simp
          · simp [Pi.single_eq_of_ne hj],
         by
          rw [Finset.sum_eq_single (Sum.inl i)]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro h; exact False.elim (h (Finset.mem_univ _))⟩
      have h := hf_nonneg _ hAi_mem
      rw [hf_eval] at h
      simp only [A, Sum.elim_inl, Sum.elim_inr] at h
      have hsum_eq : ∑ k : κ, (-α k / τ) * M i k = -(∑ k : κ, α k * M i k) / τ := by
        rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_eq, div_le_iff₀ hτ_pos]
      linarith
    · have hlt_p : f p < 0 := lt_trans hf_lt hu_neg
      rw [hf_eval] at hlt_p
      simp only [p, Sum.elim_inl, Sum.elim_inr] at hlt_p
      have hsum_eq : ∑ k : κ, (-α k / τ) * b k = -(∑ k : κ, α k * b k) / τ := by
        rw [div_eq_mul_inv, ← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsum_eq, lt_div_iff₀ hτ_pos]
      linarith
  -- Step 2: Apply conic_lp_attains_inf to the dual LP to get EXACT attainment ∑ y k * b k = v_star!
  -- Variables: (κ ⊕ κ) ⊕ ι representing (y⁺, y⁻, slack s) ≥ 0,
  -- constraint: ∑ k, (y⁺ k - y⁻ k) * M i k + s i = c i,
  -- objective: minimize ∑ k, (-b k) * y⁺ k + b k * y⁻ k + 0 * s i!
  let ιD := (κ ⊕ κ) ⊕ ι
  let MD : ιD → (ι → ℝ) := fun j =>
    match j with
    | Sum.inl (Sum.inl k) => fun i => M i k
    | Sum.inl (Sum.inr k) => fun i => -M i k
    | Sum.inr i₀ => Pi.single i₀ 1
  let cD : ιD → ℝ := fun j =>
    match j with
    | Sum.inl (Sum.inl k) => -b k
    | Sum.inl (Sum.inr k) => b k
    | Sum.inr _ => 0
  have hD_feas : ∃ z : ιD → ℝ, (∀ j, 0 ≤ z j) ∧ ∑ j : ιD, z j • MD j = c := by
    obtain ⟨y₁, hy₁_feas, _⟩ := hdual_approx 1 zero_lt_one
    let z : ιD → ℝ := fun j =>
      match j with
      | Sum.inl (Sum.inl k) => max (y₁ k) 0
      | Sum.inl (Sum.inr k) => max (-y₁ k) 0
      | Sum.inr i => c i - ∑ k : κ, y₁ k * M i k
    refine ⟨z, fun j => ?_, ?_⟩
    · rcases j with (k | k) | i
      · exact le_max_right _ _
      · exact le_max_right _ _
      · linarith [hy₁_feas i]
    · ext i
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MD, z]
      have hsingle : ∑ i₀ : ι, (c i₀ - ∑ k : κ, y₁ k * M i₀ k) * (Pi.single i₀ (1 : ℝ) : ι → ℝ) i =
          c i - ∑ k : κ, y₁ k * M i k := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i₀ _ hi₀; simp [Pi.single_eq_of_ne (Ne.symm hi₀)]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hdiff : ∑ k : κ, max (y₁ k) 0 * M i k + ∑ k : κ, max (-y₁ k) 0 * -M i k =
          ∑ k : κ, y₁ k * M i k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsplit : max (y₁ k) 0 - max (-y₁ k) 0 = y₁ k := by
          by_cases h : 0 ≤ y₁ k
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
        calc max (y₁ k) 0 * M i k + max (-y₁ k) 0 * -M i k
            = (max (y₁ k) 0 - max (-y₁ k) 0) * M i k := by ring
          _ = y₁ k * M i k := by rw [hsplit]
      rw [hsingle, hdiff]; ring
  have hD_weak : ∀ z : ιD → ℝ, (∀ j, 0 ≤ z j) → ∑ j : ιD, z j • MD j = c →
      -v_star ≤ ∑ j : ιD, cD j * z j := by
    intro z hz hMz
    let y : κ → ℝ := fun k => z (Sum.inl (Sum.inl k)) - z (Sum.inl (Sum.inr k))
    have hy_feas : ∀ i, ∑ k : κ, y k * M i k ≤ c i := by
      intro i
      have hi := congrFun hMz i
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MD] at hi
      have hs : ∑ i₀ : ι, z (Sum.inr i₀) * (Pi.single i₀ (1 : ℝ) : ι → ℝ) i = z (Sum.inr i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i₀ _ hi₀; simp [Pi.single_eq_of_ne (Ne.symm hi₀)]
        · intro h; exact False.elim (h (Finset.mem_univ i))
      have hdiff : ∑ k : κ, y k * M i k =
          ∑ k : κ, z (Sum.inl (Sum.inl k)) * M i k + ∑ k : κ, z (Sum.inl (Sum.inr k)) * -M i k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by dsimp [y]; ring
      have hznn := hz (Sum.inr i)
      linarith
    have hobj_eq : ∑ j : ιD, cD j * z j = -(∑ k : κ, y k * b k) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [cD, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp [y]; ring
    rw [hobj_eq]
    -- Weak duality: ∑ y k * b k = ∑ x_opt i * (∑ y k * M i k) ≤ ∑ x_opt i * c i = v_star!
    have hweak : ∑ k : κ, y k * b k ≤ v_star := by
      have h1 : ∑ k : κ, y k * b k = ∑ i : ι, x_opt i * (∑ k : κ, y k * M i k) := by
        calc ∑ k : κ, y k * b k
            = ∑ k : κ, y k * (∑ i : ι, x_opt i * M i k) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have hk := congrFun hMx_opt k
              simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrArg (y k * ·) hk.symm
          _ = ∑ i : ι, x_opt i * (∑ k : κ, y k * M i k) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      calc ∑ i : ι, x_opt i * (∑ k : κ, y k * M i k)
          ≤ ∑ i : ι, x_opt i * c i :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy_feas i) (hx_nn i)
        _ = v_star := Finset.sum_congr rfl fun i _ => mul_comm _ _
    linarith
  obtain ⟨z_opt, hz_nn, hMz_opt, hz_min⟩ :=
    conic_lp_attains_inf MD c cD hD_feas ⟨-v_star, hD_weak⟩
  let y_opt : κ → ℝ := fun k => z_opt (Sum.inl (Sum.inl k)) - z_opt (Sum.inl (Sum.inr k))
  have hy_opt_feas : ∀ i, ∑ k : κ, y_opt k * M i k ≤ c i := by
    intro i
    have hi := congrFun hMz_opt i
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hi
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MD] at hi
    have hs : ∑ i₀ : ι, z_opt (Sum.inr i₀) * (Pi.single i₀ (1 : ℝ) : ι → ℝ) i = z_opt (Sum.inr i) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i₀ _ hi₀; simp [Pi.single_eq_of_ne (Ne.symm hi₀)]
      · intro h; exact False.elim (h (Finset.mem_univ i))
    have hdiff : ∑ k : κ, y_opt k * M i k =
        ∑ k : κ, z_opt (Sum.inl (Sum.inl k)) * M i k + ∑ k : κ, z_opt (Sum.inl (Sum.inr k)) * -M i k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp [y_opt]; ring
    have hznn := hz_nn (Sum.inr i)
    linarith
  have hy_opt_obj : ∑ j : ιD, cD j * z_opt j = -(∑ k : κ, y_opt k * b k) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [cD, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by dsimp [y_opt]; ring
  have hge_v : v_star ≤ ∑ k : κ, y_opt k * b k := by
    by_contra hlt
    push_neg at hlt
    let ε := (v_star - ∑ k : κ, y_opt k * b k) / 2
    have hε_def : ε = (v_star - ∑ k : κ, y_opt k * b k) / 2 := rfl
    have hε_pos : 0 < ε := by linarith
    obtain ⟨y', hy'_feas, hy'_gt⟩ := hdual_approx ε hε_pos
    let z' : ιD → ℝ := fun j =>
      match j with
      | Sum.inl (Sum.inl k) => max (y' k) 0
      | Sum.inl (Sum.inr k) => max (-y' k) 0
      | Sum.inr i => c i - ∑ k : κ, y' k * M i k
    have hz'_nn : ∀ j, 0 ≤ z' j := fun j => by
      rcases j with (k | k) | i
      · exact le_max_right _ _
      · exact le_max_right _ _
      · linarith [hy'_feas i]
    have hz'_eq : ∑ j : ιD, z' j • MD j = c := by
      ext i
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, MD, z']
      have hsingle : ∑ i₀ : ι, (c i₀ - ∑ k : κ, y' k * M i₀ k) * (Pi.single i₀ (1 : ℝ) : ι → ℝ) i =
          c i - ∑ k : κ, y' k * M i k := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro i₀ _ hi₀; simp [Pi.single_eq_of_ne (Ne.symm hi₀)]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hdiff : ∑ k : κ, max (y' k) 0 * M i k + ∑ k : κ, max (-y' k) 0 * -M i k =
          ∑ k : κ, y' k * M i k := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsplit : max (y' k) 0 - max (-y' k) 0 = y' k := by
          by_cases h : 0 ≤ y' k
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
          · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
        calc max (y' k) 0 * M i k + max (-y' k) 0 * -M i k
            = (max (y' k) 0 - max (-y' k) 0) * M i k := by ring
          _ = y' k * M i k := by rw [hsplit]
      rw [hsingle, hdiff]; ring
    have hobj' : ∑ j : ιD, cD j * z' j = -(∑ k : κ, y' k * b k) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [cD, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_add_distrib,
        ← Finset.sum_neg_distrib, z']
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsplit : max (y' k) 0 - max (-y' k) 0 = y' k := by
        by_cases h : 0 ≤ y' k
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
        · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
      calc -b k * max (y' k) 0 + b k * max (-y' k) 0 = -(max (y' k) 0 - max (-y' k) 0) * b k := by ring
        _ = -(y' k * b k) := by rw [hsplit]; ring
    have hle := hz_min z' hz'_nn hz'_eq
    rw [hy_opt_obj, hobj'] at hle
    linarith
  have hle_v := hD_weak z_opt hz_nn hMz_opt
  rw [hy_opt_obj] at hle_v
  exact ⟨x_opt, y_opt, hx_nn, hMx_opt, hy_opt_feas, by linarith⟩

end ConicLP

/-! ### Tour Combinatorics and Subtour Feasibility -/

lemma nextFin_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    i ≠ nextFin (by omega : 0 < n) i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextFin] at hv
  by_cases hi : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have : i.val + 1 = n := by omega
    rw [this, Nat.mod_self] at hv; omega

lemma nextFin_bijective {n : ℕ} (hn : 0 < n) : Function.Bijective (nextFin hn) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro a b h
  have hv := congrArg Fin.val h
  simp only [nextFin] at hv
  apply Fin.ext
  by_cases ha : a.val + 1 < n <;> by_cases hb : b.val + 1 < n
  · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
  · have hbn : b.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt ha, hbn, Nat.mod_self] at hv; omega
  · have han : a.val + 1 = n := by omega
    rw [han, Nat.mod_self, Nat.mod_eq_of_lt hb] at hv; omega
  · omega

/-- The `i`-th edge of the tour `σ` on `Fin n` (`n ≥ 3`). -/
def tourStepEdge {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (i : Fin n) : Edge n :=
  mkEdge (σ i) (σ (nextFin (by omega) i))
    (fun h => nextFin_ne_self (by omega) i (σ.injective h))

lemma tourStepEdge_injective {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (tourStepEdge hn σ) := by
  intro i j hij
  have h1 := congrArg (fun e : Edge n => ({e.1.1, e.1.2} : Finset (Fin n))) hij
  have hmk : ∀ (a b : Fin n) (h : a ≠ b),
      ({(mkEdge a b h).1.1, (mkEdge a b h).1.2} : Finset (Fin n)) = {a, b} := by
    intro a b h; unfold mkEdge; split_ifs
    · rfl
    · exact Finset.pair_comm b a
  simp only [tourStepEdge, hmk] at h1
  have hmem : σ i ∈ ({σ j, σ (nextFin (by omega) j)} : Finset (Fin n)) := by
    rw [← h1]; exact Finset.mem_insert_self _ _
  have hmem2 : σ (nextFin (by omega) i) ∈ ({σ j, σ (nextFin (by omega) j)} : Finset (Fin n)) := by
    rw [← h1]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hmem2
  rcases hmem with h | h
  · exact σ.injective h
  · exfalso
    have hi_eq : i = nextFin (by omega) j := σ.injective h
    rcases hmem2 with h2 | h2
    · have hni : nextFin (by omega) i = j := σ.injective h2
      -- Then nextFin (nextFin j) = j, impossible for n ≥ 3!
      have hv := congrArg Fin.val (hi_eq ▸ hni)
      simp only [nextFin] at hv
      have hmod : ((j.val + 1) % n + 1) % n = (j.val + 2) % n := by
        rw [Nat.mod_add_mod]
      rw [hmod] at hv
      have h2mod : (j.val + 2) % n ≠ j.val := by
        by_cases hlt : j.val + 2 < n
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hsub : j.val + 2 - n < n := by omega
          have heq : (j.val + 2) % n = j.val + 2 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
          rw [heq]; omega
      exact h2mod hv
    · have hni : nextFin (by omega) i = nextFin (by omega) j := σ.injective h2
      exact nextFin_ne_self (by omega) i (hi_eq.trans hni.symm)

lemma tourEdges_eq_image {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ =
    Finset.univ.image (tourStepEdge hn σ) := by
  ext e
  simp only [tourEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨i, h | h⟩
    · refine ⟨i, ?_⟩
      apply Subtype.ext; apply Prod.ext <;>
      · unfold tourStepEdge mkEdge
        have hlt : σ i < σ (nextFin (by omega) i) := by rw [← h.1, ← h.2]; exact e.2
        simp [hlt, h.1, h.2]
    · refine ⟨i, ?_⟩
      apply Subtype.ext; apply Prod.ext <;>
      · unfold tourStepEdge mkEdge
        have hgt : ¬ σ i < σ (nextFin (by omega) i) := by
          rw [← h.1, ← h.2]; exact not_lt.mpr (le_of_lt e.2)
        simp [hgt, h.1, h.2]
  · rintro ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    unfold tourStepEdge mkEdge
    split_ifs <;> simp

lemma tourEdges_card {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ).card = n := by
  rw [tourEdges_eq_image hn σ, Finset.card_image_of_injective _ (tourStepEdge_injective hn σ),
    Finset.card_univ, Fintype.card_fin]

lemma tourStepEdge_mem_cutEdges_iff {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    tourStepEdge hn σ i ∈ cutEdges S ↔
      ((σ i ∈ S) ≠ (σ (nextFin (by omega) i) ∈ S)) := by
  unfold tourStepEdge mkEdge cutEdges
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs
  · rfl
  · exact ne_comm

lemma card_tour_inter_cutEdges_singleton {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    (tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ ∩ cutEdges {v}).card = 2 := by
  let hn0 : 0 < n := by omega
  let prev (k : Fin n) : Fin n := ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn0⟩
  have hnext_prev : ∀ k : Fin n, nextFin hn0 (prev k) = k := by
    intro k; apply Fin.ext; simp only [nextFin, prev]
    by_cases hk : k.val = 0
    · rw [hk, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    · have h1 : k.val + n - 1 = n + (k.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : k.val - 1 < n)]
      have : k.val - 1 + 1 = k.val := by omega
      rw [this, Nat.mod_eq_of_lt k.isLt]
  let k := σ.symm v
  have hset : tourEdges hn0 σ ∩ cutEdges {v} =
      ({tourStepEdge hn σ k, tourStepEdge hn σ (prev k)} : Finset (Edge n)) := by
    rw [tourEdges_eq_image hn σ]
    ext e
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, rfl⟩, hcut⟩
      rw [tourStepEdge_mem_cutEdges_iff hn σ {v} i] at hcut
      simp only [Finset.mem_singleton] at hcut
      by_cases hik : σ i = v
      · left; congr 1; exact (σ.symm_apply_eq.mpr hik.symm).symm
      · right
        have hni : σ (nextFin hn0 i) = v := by
          by_contra h2; exact hcut (propext ⟨fun h => absurd h hik, fun h => absurd h h2⟩)
        have hnik : nextFin hn0 i = k := (σ.symm_apply_eq.mpr hni.symm).symm
        congr 1
        exact (nextFin_bijective hn0).1 (hnik.trans (hnext_prev k).symm)
    · rintro (rfl | rfl)
      · refine ⟨⟨k, rfl⟩, (tourStepEdge_mem_cutEdges_iff hn σ {v} k).mpr ?_⟩
        have h1 : σ k = v := σ.apply_symm_apply v
        have h2 : σ (nextFin hn0 k) ≠ v := fun h =>
          nextFin_ne_self (by omega) k (σ.injective (h1.trans h.symm))
        simp [h1, h2]
      · refine ⟨⟨prev k, rfl⟩, (tourStepEdge_mem_cutEdges_iff hn σ {v} (prev k)).mpr ?_⟩
        have h2 : σ (nextFin hn0 (prev k)) = v := by rw [hnext_prev]; exact σ.apply_symm_apply v
        have h1 : σ (prev k) ≠ v := fun h =>
          nextFin_ne_self (by omega) (prev k) (σ.injective (h.trans h2.symm))
        simp [h1, h2]
  rw [hset, Finset.card_pair]
  intro heq
  have hkp := tourStepEdge_injective hn σ heq
  have h1 := hnext_prev k
  rw [← hkp] at h1
  exact nextFin_ne_self (by omega) k h1.symm

lemma card_tour_inter_cutEdges_ge_two {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    {S : Finset (Fin n)} (hne : S.Nonempty) (hproper : S ≠ Finset.univ) :
    2 ≤ (tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ ∩ cutEdges S).card := by
  let hn0 : 0 < n := by omega
  -- Find an entering step (outside S -> inside S) and an exiting step (inside S -> outside S)!
  have hex_in : ∃ a : Fin n, σ a ∈ S := by
    obtain ⟨v, hv⟩ := hne; exact ⟨σ.symm v, by simpa using hv⟩
  have hex_out : ∃ b : Fin n, σ b ∉ S := by
    have : (Finset.univ \ S).Nonempty := by
      rw [Finset.sdiff_nonempty]; intro hsub; exact hproper (Finset.Subset.antisymm (Finset.subset_univ _) hsub)
    obtain ⟨v, hv⟩ := this; exact ⟨σ.symm v, by simpa using (Finset.mem_sdiff.mp hv).2⟩
  -- Walk forward from b (outside S) until first hitting S -> entering index i_in (σ i_in ∉ S, σ (next i_in) ∈ S)
  -- Walk forward from a (inside S) until first leaving S -> exiting index i_out (σ i_out ∈ S, σ (next i_out) ∉ S)
  have hstep_find : ∀ (P : Fin n → Prop) [DecidablePred P],
      (∃ a, P a) → (∃ b, ¬ P b) → ∃ i : Fin n, ¬ P i ∧ P (nextFin hn0 i) := by
    intro P _ ⟨a, ha⟩ ⟨b, hb⟩
    by_contra hall
    push_neg at hall
    -- If ¬ P i → ¬ P (nextFin i) for all i, induction shows ¬ P (b + k mod n) for all k : ℕ!
    have hloop : ∀ k : ℕ, ¬ P ⟨(b.val + k) % n, Nat.mod_lt _ hn0⟩ := by
      intro k
      induction k with
      | zero =>
        have h0 : (⟨(b.val + 0) % n, Nat.mod_lt _ hn0⟩ : Fin n) = b :=
          Fin.ext (by simp [Nat.mod_eq_of_lt b.isLt])
        rwa [h0]
      | succ k ih =>
        have hstep := hall ⟨(b.val + k) % n, Nat.mod_lt _ hn0⟩ ih
        have heq : nextFin hn0 ⟨(b.val + k) % n, Nat.mod_lt _ hn0⟩ =
            ⟨(b.val + (k + 1)) % n, Nat.mod_lt _ hn0⟩ := by
          apply Fin.ext; simp only [nextFin]; rw [Nat.mod_add_mod]; ring_nf
        rwa [heq] at hstep
    let k := (a.val + n - b.val) % n
    have ha_eq : (⟨(b.val + k) % n, Nat.mod_lt _ hn0⟩ : Fin n) = a := by
      apply Fin.ext
      dsimp [k]
      rw [Nat.add_mod_mod]
      have : b.val + (a.val + n - b.val) = a.val + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    exact hloop k (ha_eq ▸ ha)
  obtain ⟨i_in, hi_out, hi_in⟩ := hstep_find (fun i => σ i ∈ S) hex_in hex_out
  obtain ⟨i_ex, he_in, he_out⟩ := hstep_find (fun i => σ i ∉ S) hex_out (by
    rcases hex_in with ⟨a, ha⟩; exact ⟨a, not_not.mpr ha⟩)
  have he_in' : σ i_ex ∈ S := not_not.mp he_in
  have hne_idx : i_in ≠ i_ex := fun h => hi_out (h ▸ he_in')
  have h1 : tourStepEdge hn σ i_in ∈ tourEdges hn0 σ ∩ cutEdges S := by
    rw [Finset.mem_inter, tourEdges_eq_image hn σ]
    exact ⟨Finset.mem_image.mpr ⟨i_in, Finset.mem_univ _, rfl⟩,
      (tourStepEdge_mem_cutEdges_iff hn σ S i_in).mpr (by simp [hi_out, hi_in])⟩
  have h2 : tourStepEdge hn σ i_ex ∈ tourEdges hn0 σ ∩ cutEdges S := by
    rw [Finset.mem_inter, tourEdges_eq_image hn σ]
    exact ⟨Finset.mem_image.mpr ⟨i_ex, Finset.mem_univ _, rfl⟩,
      (tourStepEdge_mem_cutEdges_iff hn σ S i_ex).mpr (by simp [he_in', he_out])⟩
  exact Finset.one_lt_card.mpr ⟨_, h1, _, h2, fun h => hne_idx (tourStepEdge_injective hn σ h)⟩

/-- For `n ≥ 3`, the indicator vector of any tour is feasible in the subtour relaxation. -/
lemma tourInd_isSubtourFeasible {n : ℕ} (hn : 3 ≤ n) {C : Finset (Edge n)} (hC : IsTour hn C) :
    IsSubtourFeasible (fun e => if e ∈ C then (1 : ℝ) else 0) := by
  rcases hC with ⟨σ, rfl⟩
  refine ⟨fun e => by dsimp only; split_ifs <;> norm_num, fun i => ?_, fun S hne hprop => ?_⟩
  · have hsum : ∑ e ∈ cutEdges {i}, (if e ∈ tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ then (1 : ℝ) else 0) =
        ((tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ ∩ cutEdges {i}).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext e; simp [Finset.mem_inter, and_comm]
    rw [hsum, card_tour_inter_cutEdges_singleton hn σ i]; norm_num
  · have hsum : ∑ e ∈ cutEdges S, (if e ∈ tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ then (1 : ℝ) else 0) =
        ((tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ ∩ cutEdges S).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; congr 1; ext e; simp [Finset.mem_inter, and_comm]
    rw [hsum]
    exact_mod_cast card_tour_inter_cutEdges_ge_two hn σ hne hprop

/-! ### Laminar Optimal Subtour Dual via Strong Duality + Uncrossing -/

/-- For `n ≥ 3`, exact subtour relaxation yields a laminar optimal dual tree `(𝒯, len)` with
nonnegative internal lengths, `laminarDist 𝒯 len ≤ w`, and
`2 * ∑ s ∈ allSplits 𝒯, len s = ∑ e ∈ C, w e` for every minimum-cost tour `C`. -/
theorem subtourExact_exists_laminar_dual {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {w : Edge n → ℝ} (hexact : IsSubtourExact hn w) :
    ∃ (𝒯 : Finset (Finset (Fin n))) (_h𝒯 : IsLaminar 𝒯)
      (len : Finset (Fin n) → ℝ) (_hlen : ∀ S ∈ 𝒯, 0 ≤ len S),
      (∀ e : Edge n, laminarDist 𝒯 len e ≤ w e) ∧
      ∀ C : Finset (Edge n), IsMinCostTour hn w C →
        2 * (∑ s ∈ allSplits 𝒯, len s) = ∑ e ∈ C, w e := by
  classical
  rcases hexact with ⟨C₀, hC₀_tour, hC₀_opt⟩
  let IntS := { S : Finset (Fin n) // IsInternalSplit S }
  -- Step 1: Set up primal LP in standard form `∑ j, z j • M j = b, z ≥ 0`:
  -- variables: Edge n ⊕ IntS (x_e ≥ 0, slack_S ≥ 0)
  -- constraints: Fin n ⊕ IntS (x(δ{i}) = 2, x(δS) - slack_S = 2)
  let M : Edge n ⊕ IntS → (Fin n ⊕ IntS → ℝ) := fun j =>
    match j with
    | Sum.inl e => Sum.elim (fun i => cutVec {i} e) (fun S => cutVec S.1 e)
    | Sum.inr S₀ => Sum.elim 0 (fun S => if S = S₀ then -1 else 0)
  let b : Fin n ⊕ IntS → ℝ := fun _ => 2
  let c : Edge n ⊕ IntS → ℝ := fun j =>
    match j with
    | Sum.inl e => w e
    | Sum.inr _ => 0
  -- Any standard-form feasible (x, slack) yields IsSubtourFeasible x!
  have hprimal_to_subtour : ∀ z : Edge n ⊕ IntS → ℝ, (∀ j, 0 ≤ z j) →
      ∑ j : Edge n ⊕ IntS, z j • M j = b → IsSubtourFeasible (fun e => z (Sum.inl e)) := by
    intro z hz hMz
    refine ⟨fun e => hz (Sum.inl e), fun i => ?_, fun S hne hprop => ?_⟩
    · have hi := congrFun hMz (Sum.inl i)
      rw [Fintype.sum_sum_type] at hi
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, b, Sum.elim_inl,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hi
      have hcut : ∑ e ∈ cutEdges {i}, z (Sum.inl e) = ∑ e : Edge n, z (Sum.inl e) * cutVec {i} e := by
        simp only [cutEdges, cutVec, mul_ite, mul_one, mul_zero, Finset.sum_filter]
      rw [hcut]; exact hi
    · -- Reduce general S to internal split or singleton!
      have hsub : ∀ T : Finset (Fin n), T ⊆ nonroot → T.Nonempty →
          2 ≤ ∑ e ∈ cutEdges T, z (Sum.inl e) := by
        intro T hTsub hTne
        have hTle : T.card ≤ n - 1 := by
          calc T.card ≤ (nonroot (n := n)).card := Finset.card_le_card hTsub
            _ = n - 1 := card_nonroot
        by_cases h1 : T.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          have hi := congrFun hMz (Sum.inl i)
          rw [Fintype.sum_sum_type] at hi
          simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, b, Sum.elim_inl,
            Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hi
          have hcut : ∑ e ∈ cutEdges {i}, z (Sum.inl e) = ∑ e : Edge n, z (Sum.inl e) * cutVec {i} e := by
            simp only [cutEdges, cutVec, mul_ite, mul_one, mul_zero, Finset.sum_filter]
          rw [hcut, hi]
        · by_cases htop : T.card = n - 1
          · have hTeq : T = nonroot := Finset.eq_of_subset_of_card_le hTsub (by rw [card_nonroot]; omega)
            subst hTeq
            have hcut_eq : cutEdges (nonroot (n := n)) = cutEdges {(0 : Fin n)} := by
              ext e; simp [cutEdges, nonroot]; by_cases h1 : e.1.1 = 0 <;> by_cases h2 : e.1.2 = 0 <;> simp [h1, h2]
            rw [hcut_eq]
            have hi := congrFun hMz (Sum.inl 0)
            rw [Fintype.sum_sum_type] at hi
            simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, b, Sum.elim_inl,
              Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hi
            have hcut : ∑ e ∈ cutEdges {(0 : Fin n)}, z (Sum.inl e) =
                ∑ e : Edge n, z (Sum.inl e) * cutVec {(0 : Fin n)} e := by
              simp only [cutEdges, cutVec, mul_ite, mul_one, mul_zero, Finset.sum_filter]
            rw [hcut, hi]
          · have hTint : IsInternalSplit T := ⟨hTsub, by have := Finset.card_pos.mpr hTne; omega, by omega⟩
            have hS := congrFun hMz (Sum.inr ⟨T, hTint⟩)
            rw [Fintype.sum_sum_type] at hS
            simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, b, Sum.elim_inr] at hS
            have hsl : ∑ S₀ : IntS, z (Sum.inr S₀) * (if (⟨T, hTint⟩ : IntS) = S₀ then (-1 : ℝ) else 0) =
                -z (Sum.inr ⟨T, hTint⟩) := by
              rw [Finset.sum_eq_single ⟨T, hTint⟩]
              · simp
              · intro S₀ _ hne; simp [Ne.symm hne]
              · intro h; exact False.elim (h (Finset.mem_univ _))
            have hcut : ∑ e ∈ cutEdges T, z (Sum.inl e) = ∑ e : Edge n, z (Sum.inl e) * cutVec T e := by
              simp only [cutEdges, cutVec, mul_ite, mul_one, mul_zero, Finset.sum_filter]
            have hsnn := hz (Sum.inr ⟨T, hTint⟩)
            rw [hsl] at hS
            linarith
      by_cases h0 : (0 : Fin n) ∈ S
      · have hcomp_cut : cutEdges S = cutEdges (Finset.univ \ S) := by
          ext e; simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
          by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]
        rw [hcomp_cut]
        refine hsub (Finset.univ \ S) (fun x hx => mem_nonroot_iff.mpr fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ h0)) ?_
        rw [Finset.sdiff_nonempty]; intro hsub'; exact hprop (Finset.Subset.antisymm (Finset.subset_univ _) hsub')
      · exact hsub S (fun x hx => mem_nonroot_iff.mpr fun h => h0 (h ▸ hx)) hne
  -- Tour C₀ gives a feasible standard-form primal point of value ∑ e ∈ C₀, w e!
  let xC₀ : Edge n → ℝ := fun e => if e ∈ C₀ then 1 else 0
  have hxC₀_feas := tourInd_isSubtourFeasible hn hC₀_tour
  let zC₀ : Edge n ⊕ IntS → ℝ := fun j =>
    match j with
    | Sum.inl e => xC₀ e
    | Sum.inr S => (∑ e ∈ cutEdges S.1, xC₀ e) - 2
  have hzC₀_nn : ∀ j, 0 ≤ zC₀ j := fun j => by
    cases j with
    | inl e => exact hxC₀_feas.1 e
    | inr S =>
      have hne : S.1.Nonempty := Finset.card_pos.mp (by have := S.2.2.1; omega)
      have hprop : S.1 ≠ Finset.univ := by
        intro h; have := S.2.1 (h ▸ Finset.mem_univ (0 : Fin n)); exact zero_notMem_nonroot this
      linarith [hxC₀_feas.2.2 S.1 hne hprop]
  have hzC₀_eq : ∑ j : Edge n ⊕ IntS, zC₀ j • M j = b := by
    ext u
    rw [Fintype.sum_sum_type]
    cases u with
    | inl i =>
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, b, zC₀,
        Sum.elim_inl, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
      have hcut : ∑ e : Edge n, xC₀ e * cutVec {i} e = ∑ e ∈ cutEdges {i}, xC₀ e := by
        simp only [cutEdges, cutVec, mul_ite, mul_one, mul_zero, Finset.sum_filter]
      rw [hcut, hxC₀_feas.2.1 i]
    | inr S =>
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M, b, zC₀, Sum.elim_inr]
      have hcut : ∑ e : Edge n, xC₀ e * cutVec S.1 e = ∑ e ∈ cutEdges S.1, xC₀ e := by
        simp only [cutEdges, cutVec, mul_ite, mul_one, mul_zero, Finset.sum_filter]
      have hsl : ∑ S₀ : IntS, ((∑ e ∈ cutEdges S₀.1, xC₀ e) - 2) * (if S = S₀ then (-1 : ℝ) else 0) =
          -((∑ e ∈ cutEdges S.1, xC₀ e) - 2) := by
        rw [Finset.sum_eq_single S]
        · simp
        · intro S₀ _ hne; simp [Ne.symm hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hcut, hsl]; ring
  have hBdd : ∀ z : Edge n ⊕ IntS → ℝ, (∀ j, 0 ≤ z j) → ∑ j, z j • M j = b →
      ∑ e ∈ C₀, w e ≤ ∑ j, c j * z j := by
    intro z hz hMz
    have hsub := hprimal_to_subtour z hz hMz
    have hobj : ∑ j : Edge n ⊕ IntS, c j * z j = ∑ e : Edge n, w e * z (Sum.inl e) := by
      rw [Fintype.sum_sum_type]; simp [c]
    rw [hobj]
    exact hC₀_opt _ hsub
  -- Strong duality gives an optimal dual (p₀, z₀)!
  obtain ⟨z_opt, y₀, hz_opt_nn, hMz_opt, hy₀_feas, hy₀_eq⟩ :=
    conic_lp_strong_duality M b c ⟨zC₀, hzC₀_nn, hzC₀_eq⟩ ⟨∑ e ∈ C₀, w e, hBdd⟩
  let OPT : ℝ := ∑ e ∈ C₀, w e
  have hOPT_eq : ∑ j : Edge n ⊕ IntS, c j * z_opt j = OPT := by
    have h1 := hBdd z_opt hz_opt_nn hMz_opt
    have h2 : ∑ j : Edge n ⊕ IntS, c j * z_opt j ≤ ∑ j : Edge n ⊕ IntS, c j * zC₀ j := by
      -- Since y₀ is dual feasible and attains ∑ y₀ * b = ∑ c * z_opt, weak duality gives ≤ c · zC₀!
      have hw : ∑ k, y₀ k * b k ≤ ∑ j, c j * zC₀ j := by
        have h1' : ∑ k, y₀ k * b k = ∑ j, zC₀ j * (∑ k, y₀ k * M j k) := by
          calc ∑ k, y₀ k * b k
              = ∑ k, y₀ k * (∑ j, zC₀ j * M j k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have hk := congrFun hzC₀_eq k
                simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrArg (y₀ k * ·) hk.symm
            _ = ∑ j, zC₀ j * (∑ k, y₀ k * M j k) := by
                simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [h1']
        calc ∑ j, zC₀ j * (∑ k, y₀ k * M j k)
            ≤ ∑ j, zC₀ j * c j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hy₀_feas j) (hzC₀_nn j)
          _ = ∑ j, c j * zC₀ j := Finset.sum_congr rfl fun j _ => mul_comm _ _
      linarith
    have hC₀_val : ∑ j : Edge n ⊕ IntS, c j * zC₀ j = OPT := by
      rw [Fintype.sum_sum_type]
      simp only [c, zC₀, xC₀, zero_mul, Finset.sum_const_zero, add_zero, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem, Finset.univ_inter, OPT]
    linarith
  -- Unpack y₀ = (p₀, z₀)
  have hy₀_z_nn : ∀ S : IntS, 0 ≤ y₀ (Sum.inr S) := by
    intro S
    have h := hy₀_feas (Sum.inr S)
    rw [Fintype.sum_sum_type] at h
    simp only [M, c, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add] at h
    have hs : ∑ S' : IntS, y₀ (Sum.inr S') * (if S' = S then (-1 : ℝ) else 0) = -y₀ (Sum.inr S) := by
      rw [Finset.sum_eq_single S]
      · simp
      · intro S' _ hne; simp [hne]
      · intro h'; exact False.elim (h' (Finset.mem_univ _))
    linarith
  have hy₀_edge : ∀ e : Edge n,
      ∑ i : Fin n, y₀ (Sum.inl i) * cutVec {i} e + ∑ S : IntS, y₀ (Sum.inr S) * cutVec S.1 e ≤ w e := by
    intro e
    have h := hy₀_feas (Sum.inl e)
    rw [Fintype.sum_sum_type] at h
    simpa [M, c] using h
  have hy₀_val : 2 * ∑ i : Fin n, y₀ (Sum.inl i) + 2 * ∑ S : IntS, y₀ (Sum.inr S) = OPT := by
    have h := hy₀_eq.trans hOPT_eq
    rw [Fintype.sum_sum_type] at h
    simp only [b, ← Finset.sum_mul] at h
    linarith

  -- Step 2: Minimize secondary objective Φ(z) = ∑ S : IntS, z S * (|S| * (n - |S|)) on the optimal dual face
  -- Standard-form variables: (p⁺ : Fin n, p⁻ : Fin n, z : IntS, slack : Edge n) ≥ 0
  -- Constraints: Edge n ⊕ Unit:
  --   for e : Edge n: ∑ (p⁺ i - p⁻ i) * cutVec {i} e + ∑ z S * cutVec S.1 e + slack e = w e
  --   for () : Unit:  2 ∑ (p⁺ i - p⁻ i) + 2 ∑ z S = OPT
  let ι2 := (Fin n ⊕ Fin n) ⊕ (IntS ⊕ Edge n)
  let M2 : ι2 → (Edge n ⊕ Unit → ℝ) := fun j =>
    match j with
    | Sum.inl (Sum.inl i) => Sum.elim (fun e => cutVec {i} e) (fun _ => 2)
    | Sum.inl (Sum.inr i) => Sum.elim (fun e => -cutVec {i} e) (fun _ => -2)
    | Sum.inr (Sum.inl S) => Sum.elim (fun e => cutVec S.1 e) (fun _ => 2)
    | Sum.inr (Sum.inr e₀) => Sum.elim (Pi.single e₀ 1) (fun _ => 0)
  let b2 : Edge n ⊕ Unit → ℝ := Sum.elim w (fun _ => OPT)
  let secW (S : IntS) : ℝ := (S.1.card : ℝ) * ((n - S.1.card : ℕ) : ℝ)
  let c2 : ι2 → ℝ := fun j =>
    match j with
    | Sum.inr (Sum.inl S) => secW S
    | _ => 0
  -- Encode any optimal dual (p, z) into standard form
  let encodeDual (p : Fin n → ℝ) (z : IntS → ℝ) : ι2 → ℝ := fun j =>
    match j with
    | Sum.inl (Sum.inl i) => max (p i) 0
    | Sum.inl (Sum.inr i) => max (-p i) 0
    | Sum.inr (Sum.inl S) => z S
    | Sum.inr (Sum.inr e) => w e - (∑ i : Fin n, p i * cutVec {i} e + ∑ S : IntS, z S * cutVec S.1 e)
  have hencode_ok : ∀ (p : Fin n → ℝ) (z : IntS → ℝ),
      (∀ S, 0 ≤ z S) →
      (∀ e, ∑ i : Fin n, p i * cutVec {i} e + ∑ S : IntS, z S * cutVec S.1 e ≤ w e) →
      (2 * ∑ i : Fin n, p i + 2 * ∑ S : IntS, z S = OPT) →
      (∀ j, 0 ≤ encodeDual p z j) ∧ ∑ j : ι2, encodeDual p z j • M2 j = b2 ∧
      ∑ j : ι2, c2 j * encodeDual p z j = ∑ S : IntS, secW S * z S := by
    intro p z hz hedge hval
    have hsplit_p : ∀ i : Fin n, max (p i) 0 - max (-p i) 0 = p i := fun i => by
      by_cases h : 0 ≤ p i
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)]; ring
    refine ⟨fun j => ?_, ?_, ?_⟩
    · rcases j with (i | i) | (S | e)
      · exact le_max_right _ _
      · exact le_max_right _ _
      · exact hz S
      · linarith [hedge e]
    · ext u
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      cases u with
      | inl e =>
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M2, b2, encodeDual,
          Sum.elim_inl]
        have hpe : ∑ i : Fin n, max (p i) 0 * cutVec {i} e + ∑ i : Fin n, max (-p i) 0 * -cutVec {i} e =
            ∑ i : Fin n, p i * cutVec {i} e := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by
            calc max (p i) 0 * cutVec {i} e + max (-p i) 0 * -cutVec {i} e
                = (max (p i) 0 - max (-p i) 0) * cutVec {i} e := by ring
              _ = p i * cutVec {i} e := by rw [hsplit_p i]
        have hse : ∑ e₀ : Edge n,
            (w e₀ - (∑ i : Fin n, p i * cutVec {i} e₀ + ∑ S : IntS, z S * cutVec S.1 e₀)) *
              (Pi.single e₀ (1 : ℝ) : Edge n → ℝ) e =
            w e - (∑ i : Fin n, p i * cutVec {i} e + ∑ S : IntS, z S * cutVec S.1 e) := by
          rw [Finset.sum_eq_single e]
          · simp
          · intro e₀ _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hpe, hse]; ring
      | inr _ =>
        simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M2, b2, encodeDual,
          Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
        have hp2 : ∑ i : Fin n, max (p i) 0 * 2 + ∑ i : Fin n, max (-p i) 0 * -2 =
            2 * ∑ i : Fin n, p i := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by have := hsplit_p i; linarith
        have hz2 : ∑ S : IntS, z S * 2 = 2 * ∑ S : IntS, z S := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => mul_comm _ _
        rw [hp2, hz2, hval]
    · rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [c2, encodeDual]
  have h2_feas : ∃ v : ι2 → ℝ, (∀ j, 0 ≤ v j) ∧ ∑ j : ι2, v j • M2 j = b2 := by
    have h := hencode_ok (fun i => y₀ (Sum.inl i)) (fun S => y₀ (Sum.inr S)) hy₀_z_nn hy₀_edge hy₀_val
    exact ⟨_, h.1, h.2.1⟩
  have h2_bdd : ∀ v : ι2 → ℝ, (∀ j, 0 ≤ v j) → ∑ j : ι2, v j • M2 j = b2 →
      (0 : ℝ) ≤ ∑ j : ι2, c2 j * v j := by
    intro v hv _
    refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ (hv j)
    rcases j with (i | i) | (S | e)
    · simp [c2]
    · simp [c2]
    · simp only [c2, secW]; positivity
    · simp [c2]
  obtain ⟨v_opt, hv_nn, hMv_opt, hv_min⟩ :=
    conic_lp_attains_inf M2 b2 c2 h2_feas ⟨0, h2_bdd⟩
  let p : Fin n → ℝ := fun i => v_opt (Sum.inl (Sum.inl i)) - v_opt (Sum.inl (Sum.inr i))
  let z : IntS → ℝ := fun S => v_opt (Sum.inr (Sum.inl S))
  have hz_nn : ∀ S, 0 ≤ z S := fun S => hv_nn (Sum.inr (Sum.inl S))
  have hpz_edge : ∀ e : Edge n,
      ∑ i : Fin n, p i * cutVec {i} e + ∑ S : IntS, z S * cutVec S.1 e ≤ w e := by
    intro e
    have he := congrFun hMv_opt (Sum.inl e)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at he
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M2, b2, Sum.elim_inl] at he
    have hpe : ∑ i : Fin n, p i * cutVec {i} e =
        ∑ i : Fin n, v_opt (Sum.inl (Sum.inl i)) * cutVec {i} e +
        ∑ i : Fin n, v_opt (Sum.inl (Sum.inr i)) * -cutVec {i} e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp [p]; ring
    have hse : ∑ e₀ : Edge n, v_opt (Sum.inr (Sum.inr e₀)) * (Pi.single e₀ (1 : ℝ) : Edge n → ℝ) e =
        v_opt (Sum.inr (Sum.inr e)) := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro e₀ _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hsnn := hv_nn (Sum.inr (Sum.inr e))
    linarith
  have hpz_val : 2 * ∑ i : Fin n, p i + 2 * ∑ S : IntS, z S = OPT := by
    have hu := congrFun hMv_opt (Sum.inr ())
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hu
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, M2, b2, Sum.elim_inr,
      mul_zero, Finset.sum_const_zero, add_zero] at hu
    have hp2 : 2 * ∑ i : Fin n, p i =
        ∑ i : Fin n, v_opt (Sum.inl (Sum.inl i)) * 2 + ∑ i : Fin n, v_opt (Sum.inl (Sum.inr i)) * -2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by dsimp [p]; ring
    have hz2 : 2 * ∑ S : IntS, z S = ∑ S : IntS, z S * 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => mul_comm _ _
    linarith
  have hpz_min : ∀ (p' : Fin n → ℝ) (z' : IntS → ℝ),
      (∀ S, 0 ≤ z' S) →
      (∀ e, ∑ i : Fin n, p' i * cutVec {i} e + ∑ S : IntS, z' S * cutVec S.1 e ≤ w e) →
      (2 * ∑ i : Fin n, p' i + 2 * ∑ S : IntS, z' S = OPT) →
      ∑ S : IntS, secW S * z S ≤ ∑ S : IntS, secW S * z' S := by
    intro p' z' hz' hedge' hval'
    have henc := hencode_ok p' z' hz' hedge' hval'
    have hle := hv_min (encodeDual p' z') henc.1 henc.2.1
    have hcur : ∑ j : ι2, c2 j * v_opt j = ∑ S : IntS, secW S * z S := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp [c2, z]
    linarith

  -- Step 3: Uncrossing proves positive support of z is laminar!
  let 𝒯 : Finset (Finset (Fin n)) := (Finset.univ.filter fun S : IntS => 0 < z S).image Subtype.val
  have h𝒯_lam : IsLaminar 𝒯 := by
    refine ⟨?_, ?_⟩
    · intro S hS
      rcases Finset.mem_image.mp hS with ⟨S', _, rfl⟩
      exact S'.2
    · intro A hA B hB
      rcases Finset.mem_image.mp hA with ⟨A', hA', rfl⟩
      rcases Finset.mem_image.mp hB with ⟨B', hB', rfl⟩
      have hzA : 0 < z A' := (Finset.mem_filter.mp hA').2
      have hzB : 0 < z B' := (Finset.mem_filter.mp hB').2
      by_contra hcross
      push_neg at hcross
      rcases hcross with ⟨hndisj, hnsub1, hnsub2⟩
      have hAB_ne : A' ≠ B' := fun h => hnsub1 (h ▸ Finset.Subset.refl _)
      have hInter_ne : (A'.1 ∩ B'.1).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hndisj
      have hDiffA_ne : (A'.1 \ B'.1).Nonempty := Finset.sdiff_nonempty.mpr hnsub1
      have hDiffB_ne : (B'.1 \ A'.1).Nonempty := Finset.sdiff_nonempty.mpr hnsub2
      let t : ℝ := min (z A') (z B')
      have ht_pos : 0 < t := lt_min hzA hzB
      -- Cut uncrossing inequality: cutVec (A ∩ B) + cutVec (A ∪ B) ≤ cutVec A + cutVec B
      have hcut_uncross : ∀ e : Edge n,
          cutVec (A'.1 ∩ B'.1) e + cutVec (A'.1 ∪ B'.1) e ≤ cutVec A'.1 e + cutVec B'.1 e := by
        intro e
        simp only [cutVec, Finset.mem_inter, Finset.mem_union]
        by_cases h1A : e.1.1 ∈ A'.1 <;> by_cases h1B : e.1.1 ∈ B'.1 <;>
        by_cases h2A : e.1.2 ∈ A'.1 <;> by_cases h2B : e.1.2 ∈ B'.1 <;>
          simp [h1A, h1B, h2A, h2B] <;> norm_num
      -- Compute strict drop in secondary weight:
      -- sec(A) + sec(B) - sec(A ∩ B) - sec(A ∪ B) = 2 * |A \ B| * |B \ A| > 0!
      have hsec_drop :
          ((A'.1.card : ℝ) * ((n - A'.1.card : ℕ) : ℝ) + (B'.1.card : ℝ) * ((n - B'.1.card : ℕ) : ℝ)) -
          (((A'.1 ∩ B'.1).card : ℝ) * ((n - (A'.1 ∩ B'.1).card : ℕ) : ℝ) +
           ((A'.1 ∪ B'.1).card : ℝ) * ((n - (A'.1 ∪ B'.1).card : ℕ) : ℝ)) =
          2 * ((A'.1 \ B'.1).card : ℝ) * ((B'.1 \ A'.1).card : ℝ) := by
        have hA_le : A'.1.card ≤ n := by have := A'.2.2.2; omega
        have hB_le : B'.1.card ≤ n := by have := B'.2.2.2; omega
        have hI_le : (A'.1 ∩ B'.1).card ≤ n := le_trans (Finset.card_le_card Finset.inter_subset_left) hA_le
        have hU_sub : A'.1 ∪ B'.1 ⊆ nonroot := Finset.union_subset A'.2.1 B'.2.1
        have hU_le : (A'.1 ∪ B'.1).card ≤ n := by
          have := Finset.card_le_card hU_sub; rw [card_nonroot] at this; omega
        have hA_split : A'.1.card = (A'.1 \ B'.1).card + (A'.1 ∩ B'.1).card :=
          (Finset.card_sdiff_add_card_inter A'.1 B'.1).symm
        have hB_split : B'.1.card = (B'.1 \ A'.1).card + (A'.1 ∩ B'.1).card := by
          rw [Finset.inter_comm]; exact (Finset.card_sdiff_add_card_inter B'.1 A'.1).symm
        have hU_split : (A'.1 ∪ B'.1).card + (A'.1 ∩ B'.1).card = A'.1.card + B'.1.card :=
          Finset.card_union_add_card_inter A'.1 B'.1
        have hU_eq : (A'.1 ∪ B'.1).card = (A'.1 \ B'.1).card + (B'.1 \ A'.1).card + (A'.1 ∩ B'.1).card := by
          omega
        rw [Nat.cast_sub hA_le, Nat.cast_sub hB_le, Nat.cast_sub hI_le, Nat.cast_sub hU_le]
        have h1 : (A'.1.card : ℝ) = ((A'.1 \ B'.1).card : ℝ) + ((A'.1 ∩ B'.1).card : ℝ) := by exact_mod_cast hA_split
        have h2 : (B'.1.card : ℝ) = ((B'.1 \ A'.1).card : ℝ) + ((A'.1 ∩ B'.1).card : ℝ) := by exact_mod_cast hB_split
        have h3 : ((A'.1 ∪ B'.1).card : ℝ) = ((A'.1 \ B'.1).card : ℝ) + ((B'.1 \ A'.1).card : ℝ) + ((A'.1 ∩ B'.1).card : ℝ) := by exact_mod_cast hU_eq
        rw [h1, h2, h3]; ring
      -- Update (p, z) by subtracting t from A', B' and adding t to A ∩ B and A ∪ B
      have hI_sub_nr : A'.1 ∩ B'.1 ⊆ nonroot := Finset.Subset.trans Finset.inter_subset_left A'.2.1
      have hU_sub_nr : A'.1 ∪ B'.1 ⊆ nonroot := Finset.union_subset A'.2.1 B'.2.1
      have hI_lt_A : (A'.1 ∩ B'.1).card < A'.1.card := by
        have := Finset.card_sdiff_add_card_inter A'.1 B'.1
        have := Finset.card_pos.mpr hDiffA_ne; omega
      have hU_gt_A : A'.1.card < (A'.1 ∪ B'.1).card := by
        have h1 := Finset.card_union_add_card_inter A'.1 B'.1
        have h2 := Finset.card_sdiff_add_card_inter B'.1 A'.1
        have h3 := Finset.card_pos.mpr hDiffB_ne
        rw [Finset.inter_comm] at h2; omega
      have hI_ne_A : A'.1 ∩ B'.1 ≠ A'.1 := fun h => by rw [h] at hI_lt_A; exact lt_irrefl _ hI_lt_A
      have hI_ne_B : A'.1 ∩ B'.1 ≠ B'.1 := by
        have hlt : (A'.1 ∩ B'.1).card < B'.1.card := by
          have := Finset.card_sdiff_add_card_inter B'.1 A'.1
          rw [Finset.inter_comm] at this
          have := Finset.card_pos.mpr hDiffB_ne; omega
        intro h; rw [h] at hlt; exact lt_irrefl _ hlt
      have hU_ne_A : A'.1 ∪ B'.1 ≠ A'.1 := fun h => by rw [h] at hU_gt_A; exact lt_irrefl _ hU_gt_A
      have hU_ne_B : A'.1 ∪ B'.1 ≠ B'.1 := by
        have hgt : B'.1.card < (A'.1 ∪ B'.1).card := by
          have h1 := Finset.card_union_add_card_inter A'.1 B'.1
          have h2 := Finset.card_sdiff_add_card_inter A'.1 B'.1
          have h3 := Finset.card_pos.mpr hDiffA_ne; omega
        intro h; rw [h] at hgt; exact lt_irrefl _ hgt
      have hI_ne_U : A'.1 ∩ B'.1 ≠ A'.1 ∪ B'.1 := fun h => by
        rw [h] at hI_lt_A; omega
      -- Contributions to p and z from I = A ∩ B and U = A ∪ B:
      let dpI (i : Fin n) : ℝ := if A'.1 ∩ B'.1 = {i} then t else 0
      let dpU (i : Fin n) : ℝ := if i = 0 ∧ A'.1 ∪ B'.1 = nonroot then t else 0
      let dzI (S : IntS) : ℝ := if S.1 = A'.1 ∩ B'.1 then t else 0
      let dzU (S : IntS) : ℝ := if S.1 = A'.1 ∪ B'.1 then t else 0
      let p' : Fin n → ℝ := fun i => p i + dpI i + dpU i
      let z' : IntS → ℝ := fun S =>
        z S - (if S = A' then t else 0) - (if S = B' then t else 0) + dzI S + dzU S
      -- Check sum of dpI + dzI = t, sum of dpU + dzU = t, and their cutVec contributions!
      have hI_cases : (∃ i₀ : Fin n, A'.1 ∩ B'.1 = {i₀}) ∨ IsInternalSplit (A'.1 ∩ B'.1) := by
        have hpos := Finset.card_pos.mpr hInter_ne
        have hle : (A'.1 ∩ B'.1).card ≤ n - 2 := by have := A'.2.2.2; omega
        by_cases h1 : (A'.1 ∩ B'.1).card = 1
        · left; exact Finset.card_eq_one.mp h1
        · right; exact ⟨hI_sub_nr, by omega, hle⟩
      have hU_cases : A'.1 ∪ B'.1 = nonroot ∨ IsInternalSplit (A'.1 ∪ B'.1) := by
        have hcard_le : (A'.1 ∪ B'.1).card ≤ n - 1 := by
          have := Finset.card_le_card hU_sub_nr; rwa [card_nonroot] at this
        have hge2 : 2 ≤ (A'.1 ∪ B'.1).card := by have := A'.2.2.1; omega
        by_cases htop : (A'.1 ∪ B'.1).card = n - 1
        · left; exact Finset.eq_of_subset_of_card_le hU_sub_nr (by rw [card_nonroot]; omega)
        · right; exact ⟨hU_sub_nr, hge2, by omega⟩
      have hI_sum : ∑ i : Fin n, dpI i + ∑ S : IntS, dzI S = t := by
        rcases hI_cases with ⟨i₀, hi₀⟩ | hInt
        · have h1 : ∑ i : Fin n, dpI i = t := by
            rw [Finset.sum_eq_single i₀]
            · simp [dpI, hi₀]
            · intro i _ hne
              have hne' : ({i₀} : Finset (Fin n)) ≠ {i} := fun h => hne (Finset.singleton_injective h).symm
              simp only [dpI, hi₀, if_neg hne']
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have h2 : ∑ S : IntS, dzI S = 0 := Finset.sum_eq_zero fun S _ => by
            have hne' : S.1 ≠ {i₀} := fun h => by have := S.2.2.1; rw [h] at this; simp at this
            simp only [dzI, hi₀, if_neg hne']
          linarith
        · have h1 : ∑ i : Fin n, dpI i = 0 := Finset.sum_eq_zero fun i _ => by
            have hne' : A'.1 ∩ B'.1 ≠ {i} := fun h => by have := hInt.2.1; rw [h] at this; simp at this
            simp only [dpI, if_neg hne']
          have h2 : ∑ S : IntS, dzI S = t := by
            rw [Finset.sum_eq_single ⟨A'.1 ∩ B'.1, hInt⟩]
            · simp [dzI]
            · intro S _ hne
              have hne' : S.1 ≠ A'.1 ∩ B'.1 := fun h => hne (Subtype.ext h)
              simp only [dzI, if_neg hne']
            · intro h; exact False.elim (h (Finset.mem_univ _))
          linarith
      have hU_sum : ∑ i : Fin n, dpU i + ∑ S : IntS, dzU S = t := by
        rcases hU_cases with hnr | hInt
        · have h1 : ∑ i : Fin n, dpU i = t := by
            rw [Finset.sum_eq_single 0]
            · simp [dpU, hnr]
            · intro i _ hne; simp [dpU, hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have h2 : ∑ S : IntS, dzU S = 0 := Finset.sum_eq_zero fun S _ => by
            have hne' : S.1 ≠ nonroot := fun h => by have := S.2.2.2; rw [h, card_nonroot] at this; omega
            simp only [dzU, hnr, if_neg hne']
          linarith
        · have h1 : ∑ i : Fin n, dpU i = 0 := Finset.sum_eq_zero fun i _ => by
            have hne' : ¬ (i = 0 ∧ A'.1 ∪ B'.1 = nonroot) := fun h => by
              have := hInt.2.2; rw [h.2, card_nonroot] at this; omega
            simp only [dpU, if_neg hne']
          have h2 : ∑ S : IntS, dzU S = t := by
            rw [Finset.sum_eq_single ⟨A'.1 ∪ B'.1, hInt⟩]
            · simp [dzU]
            · intro S _ hne
              have hne' : S.1 ≠ A'.1 ∪ B'.1 := fun h => hne (Subtype.ext h)
              simp only [dzU, if_neg hne']
            · intro h; exact False.elim (h (Finset.mem_univ _))
          linarith
      have hI_cut : ∀ e : Edge n,
          ∑ i : Fin n, dpI i * cutVec {i} e + ∑ S : IntS, dzI S * cutVec S.1 e =
          t * cutVec (A'.1 ∩ B'.1) e := by
        intro e
        rcases hI_cases with ⟨i₀, hi₀⟩ | hInt
        · have h1 : ∑ i : Fin n, dpI i * cutVec {i} e = t * cutVec {i₀} e := by
            rw [Finset.sum_eq_single i₀]
            · simp [dpI, hi₀]
            · intro i _ hne
              have hne' : ({i₀} : Finset (Fin n)) ≠ {i} := fun h => hne (Finset.singleton_injective h).symm
              simp only [dpI, hi₀, if_neg hne', zero_mul]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have h2 : ∑ S : IntS, dzI S * cutVec S.1 e = 0 := Finset.sum_eq_zero fun S _ => by
            have hne' : S.1 ≠ {i₀} := fun h => by have := S.2.2.1; rw [h] at this; simp at this
            simp only [dzI, hi₀, if_neg hne', zero_mul]
          rw [h1, h2, add_zero, hi₀]
        · have h1 : ∑ i : Fin n, dpI i * cutVec {i} e = 0 := Finset.sum_eq_zero fun i _ => by
            have hne' : A'.1 ∩ B'.1 ≠ {i} := fun h => by have := hInt.2.1; rw [h] at this; simp at this
            simp only [dpI, if_neg hne', zero_mul]
          have h2 : ∑ S : IntS, dzI S * cutVec S.1 e = t * cutVec (A'.1 ∩ B'.1) e := by
            rw [Finset.sum_eq_single ⟨A'.1 ∩ B'.1, hInt⟩]
            · simp [dzI]
            · intro S _ hne
              have hne' : S.1 ≠ A'.1 ∩ B'.1 := fun h => hne (Subtype.ext h)
              simp only [dzI, if_neg hne', zero_mul]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [h1, h2, zero_add]
      have hU_cut : ∀ e : Edge n,
          ∑ i : Fin n, dpU i * cutVec {i} e + ∑ S : IntS, dzU S * cutVec S.1 e =
          t * cutVec (A'.1 ∪ B'.1) e := by
        intro e
        rcases hU_cases with hnr | hInt
        · have h1 : ∑ i : Fin n, dpU i * cutVec {i} e = t * cutVec {(0 : Fin n)} e := by
            rw [Finset.sum_eq_single 0]
            · simp [dpU, hnr]
            · intro i _ hne; simp [dpU, hne]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          have h2 : ∑ S : IntS, dzU S * cutVec S.1 e = 0 := Finset.sum_eq_zero fun S _ => by
            have hne' : S.1 ≠ nonroot := fun h => by have := S.2.2.2; rw [h, card_nonroot] at this; omega
            simp only [dzU, hnr, if_neg hne', zero_mul]
          have hcut0 : cutVec {(0 : Fin n)} e = cutVec (nonroot (n := n)) e := by
            simp only [cutVec, nonroot, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
            by_cases h1 : e.1.1 = 0 <;> by_cases h2 : e.1.2 = 0 <;> simp [h1, h2]
          rw [h1, h2, add_zero, hnr, hcut0]
        · have h1 : ∑ i : Fin n, dpU i * cutVec {i} e = 0 := Finset.sum_eq_zero fun i _ => by
            have hne' : ¬ (i = 0 ∧ A'.1 ∪ B'.1 = nonroot) := fun h => by
              have := hInt.2.2; rw [h.2, card_nonroot] at this; omega
            simp only [dpU, if_neg hne', zero_mul]
          have h2 : ∑ S : IntS, dzU S * cutVec S.1 e = t * cutVec (A'.1 ∪ B'.1) e := by
            rw [Finset.sum_eq_single ⟨A'.1 ∪ B'.1, hInt⟩]
            · simp [dzU]
            · intro S _ hne
              have hne' : S.1 ≠ A'.1 ∪ B'.1 := fun h => hne (Subtype.ext h)
              simp only [dzU, if_neg hne', zero_mul]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          rw [h1, h2, zero_add]
      -- Verify (p', z') is feasible on optimal dual face!
      have hz'_nn : ∀ S, 0 ≤ z' S := by
        intro S
        dsimp [z']
        have hdzI : 0 ≤ dzI S := by dsimp [dzI]; split_ifs <;> linarith
        have hdzU : 0 ≤ dzU S := by dsimp [dzU]; split_ifs <;> linarith
        have htA : t ≤ z A' := min_le_left (z A') (z B')
        have htB : t ≤ z B' := min_le_right (z A') (z B')
        by_cases hSA : S = A'
        · rw [hSA] at hdzI hdzU ⊢
          rw [if_pos rfl, if_neg hAB_ne]; linarith
        · by_cases hSB : S = B'
          · rw [hSB] at hdzI hdzU ⊢
            rw [if_neg (Ne.symm hAB_ne), if_pos rfl]; linarith
          · simp only [if_neg hSA, if_neg hSB]; linarith [hz_nn S]
      have hp'z'_edge : ∀ e : Edge n,
          ∑ i : Fin n, p' i * cutVec {i} e + ∑ S : IntS, z' S * cutVec S.1 e ≤ w e := by
        intro e
        have hsumA : ∑ S : IntS, (if S = A' then t else 0) * cutVec S.1 e = t * cutVec A'.1 e := by
          rw [Finset.sum_eq_single A']
          · simp
          · intro S _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hsumB : ∑ S : IntS, (if S = B' then t else 0) * cutVec S.1 e = t * cutVec B'.1 e := by
          rw [Finset.sum_eq_single B']
          · simp
          · intro S _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hexpand : ∑ i : Fin n, p' i * cutVec {i} e + ∑ S : IntS, z' S * cutVec S.1 e =
            (∑ i : Fin n, p i * cutVec {i} e + ∑ S : IntS, z S * cutVec S.1 e) +
            t * (cutVec (A'.1 ∩ B'.1) e + cutVec (A'.1 ∪ B'.1) e - cutVec A'.1 e - cutVec B'.1 e) := by
          simp only [p', z', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            hsumA, hsumB]
          have h1 := hI_cut e; have h2 := hU_cut e
          linarith
        rw [hexpand]
        have hdec : t * (cutVec (A'.1 ∩ B'.1) e + cutVec (A'.1 ∪ B'.1) e - cutVec A'.1 e - cutVec B'.1 e) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos) (by linarith [hcut_uncross e])
        linarith [hpz_edge e]
      have hp'z'_val : 2 * ∑ i : Fin n, p' i + 2 * ∑ S : IntS, z' S = OPT := by
        have hsumA : ∑ S : IntS, (if S = A' then t else 0) = t := by
          rw [Finset.sum_eq_single A']
          · simp
          · intro S _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hsumB : ∑ S : IntS, (if S = B' then t else 0) = t := by
          rw [Finset.sum_eq_single B']
          · simp
          · intro S _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        simp only [p', z', Finset.sum_add_distrib, Finset.sum_sub_distrib, hsumA, hsumB]
        linarith [hI_sum, hU_sum, hpz_val]
      -- Compute strict drop in ∑ secW S * z' S!
      have hsec_I : ∑ S : IntS, secW S * dzI S ≤
          t * ((A'.1 ∩ B'.1).card : ℝ) * ((n - (A'.1 ∩ B'.1).card : ℕ) : ℝ) := by
        rcases hI_cases with ⟨i₀, hi₀⟩ | hInt
        · have h0 : ∑ S : IntS, secW S * dzI S = 0 := Finset.sum_eq_zero fun S _ => by
            have hne' : S.1 ≠ {i₀} := fun h => by have := S.2.2.1; rw [h] at this; simp at this
            simp only [dzI, hi₀, if_neg hne', mul_zero]
          rw [h0]; positivity
        · rw [Finset.sum_eq_single ⟨A'.1 ∩ B'.1, hInt⟩]
          · simp [dzI, secW]; ring_nf; exact le_refl _
          · intro S _ hne
            have hne' : S.1 ≠ A'.1 ∩ B'.1 := fun h => hne (Subtype.ext h)
            simp only [dzI, if_neg hne', mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      have hsec_U : ∑ S : IntS, secW S * dzU S ≤
          t * ((A'.1 ∪ B'.1).card : ℝ) * ((n - (A'.1 ∪ B'.1).card : ℕ) : ℝ) := by
        rcases hU_cases with hnr | hInt
        · have h0 : ∑ S : IntS, secW S * dzU S = 0 := Finset.sum_eq_zero fun S _ => by
            have hne' : S.1 ≠ nonroot := fun h => by have := S.2.2.2; rw [h, card_nonroot] at this; omega
            simp only [dzU, hnr, if_neg hne', mul_zero]
          rw [h0]; positivity
        · rw [Finset.sum_eq_single ⟨A'.1 ∪ B'.1, hInt⟩]
          · simp [dzU, secW]; ring_nf; exact le_refl _
          · intro S _ hne
            have hne' : S.1 ≠ A'.1 ∪ B'.1 := fun h => hne (Subtype.ext h)
            simp only [dzU, if_neg hne', mul_zero]
          · intro h; exact False.elim (h (Finset.mem_univ _))
      have hsumA_sec : ∑ S : IntS, secW S * (if S = A' then t else 0) = secW A' * t := by
        rw [Finset.sum_eq_single A']
        · simp
        · intro S _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hsumB_sec : ∑ S : IntS, secW S * (if S = B' then t else 0) = secW B' * t := by
        rw [Finset.sum_eq_single B']
        · simp
        · intro S _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      have hsec_lt : ∑ S : IntS, secW S * z' S < ∑ S : IntS, secW S * z S := by
        have hexp : ∑ S : IntS, secW S * z' S =
            ∑ S : IntS, secW S * z S - secW A' * t - secW B' * t +
            ∑ S : IntS, secW S * dzI S + ∑ S : IntS, secW S * dzU S := by
          simp only [z', mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            hsumA_sec, hsumB_sec]
        rw [hexp]
        have hpos_drop : (0 : ℝ) < 2 * ((A'.1 \ B'.1).card : ℝ) * ((B'.1 \ A'.1).card : ℝ) := by
          have h1 : (0 : ℝ) < ((A'.1 \ B'.1).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hDiffA_ne
          have h2 : (0 : ℝ) < ((B'.1 \ A'.1).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hDiffB_ne
          positivity
        have hmul_pos : 0 < t * (2 * ((A'.1 \ B'.1).card : ℝ) * ((B'.1 \ A'.1).card : ℝ)) :=
          mul_pos ht_pos hpos_drop
        dsimp [secW] at hsec_I hsec_U ⊢
        nlinarith
      exact not_lt.mpr (hpz_min p' z' hz'_nn hp'z'_edge hp'z'_val) hsec_lt

  -- Step 4: Package (p, z) into len on allSplits 𝒯!
  let len : Finset (Fin n) → ℝ := fun s =>
    if s = nonroot then p 0
    else if hs : s.card = 1 then p (Finset.card_eq_one.mp hs).choose
    else if hs : IsInternalSplit s then z ⟨s, hs⟩
    else 0
  have hlen_nn : ∀ S ∈ 𝒯, 0 ≤ len S := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨S', _, rfl⟩
    have hnr : S'.1 ≠ nonroot := fun h => by have := S'.2.2.2; rw [h, card_nonroot] at this; omega
    have h1 : S'.1.card ≠ 1 := by have := S'.2.2.1; omega
    simp only [len, if_neg hnr, dif_neg h1, dif_pos S'.2]
    exact hz_nn S'
  have hlen_pendant0 : len nonroot = p 0 := by simp [len]
  have hlen_pendantI : ∀ i : Fin n, i ≠ 0 → len {i} = p i := by
    intro i hi
    have hnr : ({i} : Finset (Fin n)) ≠ nonroot := fun h => by
      have hc := congrArg Finset.card h; rw [Finset.card_singleton, card_nonroot] at hc; omega
    have h1 : ({i} : Finset (Fin n)).card = 1 := Finset.card_singleton i
    simp only [len, if_neg hnr, dif_pos h1]
    have heq : (Finset.card_eq_one.mp h1).choose = i :=
      Finset.singleton_injective (Finset.card_eq_one.mp h1).choose_spec.symm
    rw [heq]
  have hlen_int : ∀ S : IntS, S.1 ∈ 𝒯 → len S.1 = z S := by
    intro S _
    have hnr : S.1 ≠ nonroot := fun h => by have := S.2.2.2; rw [h, card_nonroot] at this; omega
    have h1 : S.1.card ≠ 1 := by have := S.2.2.1; omega
    simp only [len, if_neg hnr, dif_neg h1, dif_pos S.2, Subtype.eta]
  have hdist_eq : ∀ e : Edge n,
      laminarDist 𝒯 len e = ∑ i : Fin n, p i * cutVec {i} e + ∑ S : IntS, z S * cutVec S.1 e := by
    intro e
    rw [laminarDist, allSplits, Finset.sum_union (disjoint_pendantSplits_internal h𝒯_lam)]
    congr 1
    · -- Pendant splits sum equals ∑ i, p i * cutVec {i} e!
      have hnotmem : nonroot (n := n) ∉ nonroot.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
        intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
        have hc := congrArg Finset.card hi; simp [card_nonroot] at hc; omega
      rw [pendantSplits, Finset.sum_insert hnotmem, hlen_pendant0]
      rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      have hcut0 : cutVec (nonroot (n := n)) e = cutVec {(0 : Fin n)} e := by
        simp only [cutVec, nonroot, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton]
        by_cases h1 : e.1.1 = 0 <;> by_cases h2 : e.1.2 = 0 <;> simp [h1, h2]
      rw [hcut0]
      have hbody : ∀ i ∈ nonroot (n := n), len {i} * cutVec {i} e = p i * cutVec {i} e :=
        fun i hi => by rw [hlen_pendantI i (mem_nonroot_iff.mp hi)]
      rw [Finset.sum_congr rfl hbody]
      exact Finset.add_sum_erase Finset.univ (fun i : Fin n => p i * cutVec {i} e) (Finset.mem_univ (0 : Fin n))
    · -- Internal splits sum over 𝒯 equals sum over all IntS (since z S = 0 outside 𝒯)!
      rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      have h1 : ∑ S ∈ Finset.univ.filter (fun S : IntS => 0 < z S), len S.1 * cutVec S.1 e =
          ∑ S ∈ Finset.univ.filter (fun S : IntS => 0 < z S), z S * cutVec S.1 e :=
        Finset.sum_congr rfl fun S hS => by
          rw [hlen_int S (Finset.mem_image.mpr ⟨S, hS, rfl⟩)]
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
      have hnotpos : ¬ 0 < z S := fun h => hSnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h0 : z S = 0 := le_antisymm (not_lt.mp hnotpos) (hz_nn S)
      rw [h0, zero_mul]
  have hsum_len : ∑ s ∈ allSplits 𝒯, len s = ∑ i : Fin n, p i + ∑ S : IntS, z S := by
    rw [allSplits, Finset.sum_union (disjoint_pendantSplits_internal h𝒯_lam)]
    congr 1
    · have hnotmem : nonroot (n := n) ∉ nonroot.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
        intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
        have hc := congrArg Finset.card hi; simp [card_nonroot] at hc; omega
      rw [pendantSplits, Finset.sum_insert hnotmem, hlen_pendant0,
        Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
      rw [Finset.sum_congr rfl fun i hi => hlen_pendantI i (mem_nonroot_iff.mp hi)]
      exact Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n))
    · rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
      rw [Finset.sum_congr rfl fun S hS => hlen_int S (Finset.mem_image.mpr ⟨S, hS, rfl⟩)]
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hSnot => ?_
      have hnotpos : ¬ 0 < z S := fun h => hSnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact le_antisymm (not_lt.mp hnotpos) (hz_nn S)
  refine ⟨𝒯, h𝒯_lam, len, hlen_nn, fun e => hdist_eq e ▸ hpz_edge e, fun C hC_min => ?_⟩
  have hC_eq_OPT : ∑ e ∈ C, w e = OPT := by
    have h1 := hC_min.2 C₀ hC₀_tour
    have h2 := hC₀_opt (fun e => if e ∈ C then 1 else 0) (tourInd_isSubtourFeasible hn hC_min.1)
    have hC_sum : ∑ e : Edge n, w e * (if e ∈ C then (1 : ℝ) else 0) = ∑ e ∈ C, w e := by
      simp [mul_ite, Finset.sum_filter]
    linarith
  rw [hsum_len, hC_eq_OPT]; linarith

/-! ### Tour Intervals, Binary Resolution, and Linear Independence of Tour Path Rows -/

/-- For `n ≥ 3`, a nonempty subset `S ⊆ nonroot` that crosses a tour `σ` (with `σ 0 = 0`) in exactly 2 edges
is a contiguous interval `σ '' [a, b]` (`1 ≤ a ≤ b < n`). -/
lemma tour_cut_two_is_interval {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ0 : σ 0 = 0)
    {S : Finset (Fin n)} (hSsub : S ⊆ nonroot) (hSne : S.Nonempty)
    (hcut2 : (tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ ∩ cutEdges S).card = 2) :
    ∃ (a b : ℕ), 1 ≤ a ∧ a ≤ b ∧ b < n ∧
      ∀ k : Fin n, σ k ∈ S ↔ a ≤ k.val ∧ k.val ≤ b := by
  let hn0 : 0 < n := by omega
  let idxS : Finset (Fin n) := Finset.univ.filter fun k => σ k ∈ S
  have hidx_ne : idxS.Nonempty := by
    obtain ⟨v, hv⟩ := hSne; exact ⟨σ.symm v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hv⟩⟩
  obtain ⟨k_min, hk_min_mem, hk_min_le⟩ := Finset.exists_min_image idxS Fin.val hidx_ne
  obtain ⟨k_max, hk_max_mem, hk_max_ge⟩ := Finset.exists_max_image idxS Fin.val hidx_ne
  have h0not : σ 0 ∉ S := fun h => zero_notMem_nonroot (hSsub (hσ0 ▸ h))
  have ha_ge1 : 1 ≤ k_min.val := by
    by_contra h0
    have hk0 : k_min = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact h0not (hk0 ▸ (Finset.mem_filter.mp hk_min_mem).2)
  have hab : k_min.val ≤ k_max.val := hk_min_le k_max hk_max_mem
  refine ⟨k_min.val, k_max.val, ha_ge1, hab, k_max.isLt, fun k => ?_⟩
  constructor
  · intro hk
    have hkmem : k ∈ idxS := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    exact ⟨hk_min_le k hkmem, hk_max_ge k hkmem⟩
  · rintro ⟨hlo, hhi⟩
    by_contra hknot
    -- Count cut indices: entering before k_min, exiting at k_max, plus an exit before k and re-entry after k -> ≥ 3!
    let cutIdx : Finset (Fin n) := Finset.univ.filter fun i =>
      (σ i ∈ S) ≠ (σ (nextFin hn0 i) ∈ S)
    have hcut_card : cutIdx.card = 2 := by
      have hbi : tourEdges hn0 σ ∩ cutEdges S = cutIdx.image (tourStepEdge hn σ) := by
        rw [tourEdges_eq_image hn σ]
        ext e; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
          cutIdx, Finset.mem_filter]
        constructor
        · rintro ⟨⟨i, rfl⟩, hc⟩
          exact ⟨i, (tourStepEdge_mem_cutEdges_iff hn σ S i).mp hc, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, rfl⟩, (tourStepEdge_mem_cutEdges_iff hn σ S i).mpr hi⟩
      rw [hbi, Finset.card_image_of_injective _ (tourStepEdge_injective hn σ)] at hcut2
      exact hcut2
    -- Index 1: i₁ = k_min - 1 (σ i₁ ∉ S, σ (i₁ + 1) = σ k_min ∈ S)
    let i₁ : Fin n := ⟨k_min.val - 1, by omega⟩
    have hi₁_next : nextFin hn0 i₁ = k_min := by
      apply Fin.ext; simp only [nextFin, i₁]
      have : k_min.val - 1 + 1 = k_min.val := by omega
      rw [this, Nat.mod_eq_of_lt k_min.isLt]
    have hi₁_out : σ i₁ ∉ S := fun h => by
      have := hk_min_le i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      dsimp [i₁] at this; omega
    have hi₁_mem : i₁ ∈ cutIdx := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hi₁_next]; simp [hi₁_out, (Finset.mem_filter.mp hk_min_mem).2]
    -- Index 2: i₂ = k_max (σ k_max ∈ S, σ (next k_max) ∉ S)
    have hi₂_out : σ (nextFin hn0 k_max) ∉ S := fun h => by
      by_cases hlast : k_max.val + 1 < n
      · have := hk_max_ge (nextFin hn0 k_max) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [nextFin, Nat.mod_eq_of_lt hlast] at this
      · have h0 : nextFin hn0 k_max = 0 := by
          apply Fin.ext; simp only [nextFin]; have : k_max.val + 1 = n := by omega
          rw [this, Nat.mod_self]; rfl
        rw [h0] at h; exact h0not h
    have hi₂_mem : k_max ∈ cutIdx := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp [(Finset.mem_filter.mp hk_max_mem).2, hi₂_out]
    -- Index 3: last index i₃ with k_min ≤ i₃ < k and σ i₃ ∈ S (exists since k_min < k, σ k_min ∈ S, σ k ∉ S!)
    have hlt_k : k_min.val < k.val := by
      by_contra hge
      have heq : k = k_min := Fin.ext (by omega)
      exact hknot (heq ▸ (Finset.mem_filter.mp hk_min_mem).2)
    have hk_lt_max : k.val < k_max.val := by
      by_contra hge
      have heq : k = k_max := Fin.ext (by omega)
      exact hknot (heq ▸ (Finset.mem_filter.mp hk_max_mem).2)
    let leftS : Finset (Fin n) := Finset.univ.filter fun j => j.val < k.val ∧ σ j ∈ S
    have hleft_ne : leftS.Nonempty :=
      ⟨k_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_k, (Finset.mem_filter.mp hk_min_mem).2⟩⟩
    obtain ⟨i₃, hi₃_left, hi₃_max⟩ := Finset.exists_max_image leftS Fin.val hleft_ne
    have hi₃_in : σ i₃ ∈ S := (Finset.mem_filter.mp hi₃_left).2.2
    have hi₃_lt : i₃.val < k.val := (Finset.mem_filter.mp hi₃_left).2.1
    have hi₃_next_out : σ (nextFin hn0 i₃) ∉ S := by
      intro hmem
      have hlt_n : i₃.val + 1 < n := by omega
      have hnv : (nextFin hn0 i₃).val = i₃.val + 1 := by simp [nextFin, Nat.mod_eq_of_lt hlt_n]
      by_cases heq : i₃.val + 1 = k.val
      · have hnk : nextFin hn0 i₃ = k := Fin.ext (hnv.trans heq)
        exact hknot (hnk ▸ hmem)
      · have hle := hi₃_max (nextFin hn0 i₃)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hmem⟩)
        omega
    have hi₃_mem : i₃ ∈ cutIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi₃_in, hi₃_next_out]⟩
    -- All three indices i₁, i₃, k_max are pairwise distinct: i₁ < k_min ≤ i₃ < k < k_max!
    have hi₃_ge : k_min.val ≤ i₃.val := hk_min_le i₃ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₃_in⟩)
    have h13 : i₁ ≠ i₃ := fun h => by have := congrArg Fin.val h; dsimp [i₁] at this; omega
    have h12 : i₁ ≠ k_max := fun h => by have := congrArg Fin.val h; dsimp [i₁] at this; omega
    have h32 : i₃ ≠ k_max := fun h => by have := congrArg Fin.val h; omega
    have hsub : ({i₁, i₃, k_max} : Finset (Fin n)) ⊆ cutIdx := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({i₁, i₃, k_max} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h13, h12]), Finset.card_pair h32]
    have hle := Finset.card_le_card hsub
    omega

/-- For `n ≥ 3` and a tour `σ` with `σ 0 = 0`, any laminar family `𝒯` of contiguous tour
intervals `σ '' [a, b]` (`1 ≤ a ≤ b < n`) extends to a maximal (trivalent,
`|𝒯'| = n - 3`) laminar family `𝒯' ⊇ 𝒯` of contiguous tour intervals. -/
lemma extend_laminar_intervals_to_trivalent {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ0 : σ 0 = 0)
    (𝒯 : Finset (Finset (Fin n))) (h𝒯 : IsLaminar 𝒯)
    (hInt : ∀ S ∈ 𝒯, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b < n ∧ ∀ k : Fin n, σ k ∈ S ↔ a ≤ k.val ∧ k.val ≤ b) :
    ∃ 𝒯' : Finset (Finset (Fin n)), 𝒯 ⊆ 𝒯' ∧ IsLaminar 𝒯' ∧ 𝒯'.card = n - 3 ∧
      ∀ S ∈ 𝒯', ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b < n ∧ ∀ k : Fin n, σ k ∈ S ↔ a ≤ k.val ∧ k.val ≤ b := by
  classical
  -- Induction on m = (n - 3) - 𝒯.card
  have haux : ∀ m : ℕ, ∀ 𝒯 : Finset (Finset (Fin n)), IsLaminar 𝒯 →
      (∀ S ∈ 𝒯, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b < n ∧ ∀ k : Fin n, σ k ∈ S ↔ a ≤ k.val ∧ k.val ≤ b) →
      (n - 3) - 𝒯.card ≤ m →
      ∃ 𝒯' : Finset (Finset (Fin n)), 𝒯 ⊆ 𝒯' ∧ IsLaminar 𝒯' ∧ 𝒯'.card = n - 3 ∧
        ∀ S ∈ 𝒯', ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b < n ∧ ∀ k : Fin n, σ k ∈ S ↔ a ≤ k.val ∧ k.val ≤ b := by
    intro m
    induction m with
    | zero =>
      intro 𝒯 h𝒯 hI hm
      have hle := laminar_card_le hn h𝒯
      exact ⟨𝒯, Finset.Subset.refl _, h𝒯, by omega, hI⟩
    | succ m ih =>
      intro 𝒯 h𝒯 hI hm
      have hle := laminar_card_le hn h𝒯
      by_cases heq : 𝒯.card = n - 3
      · exact ⟨𝒯, Finset.Subset.refl _, h𝒯, heq, hI⟩
      · have hlt : 𝒯.card < n - 3 := lt_of_le_of_ne hle heq
        obtain ⟨U, hUin, hU3⟩ := exists_node_three_children hn h𝒯 hlt
        have hUall : U ∈ allSplits 𝒯 := by
          rcases Finset.mem_insert.mp hUin with rfl | hT
          · exact nonroot_mem_allSplits 𝒯
          · exact Finset.mem_union_right _ hT
        have hU2 : 2 ≤ U.card := by
          rcases Finset.mem_insert.mp hUin with rfl | hT
          · rw [card_nonroot]; omega
          · exact (h𝒯.1 U hT).2.1
        -- Every s ∈ allSplits 𝒯 is an interval in σ!
        have hall_int : ∀ s ∈ allSplits 𝒯, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b < n ∧
            ∀ k : Fin n, σ k ∈ s ↔ a ≤ k.val ∧ k.val ≤ b := by
          intro s hs
          rcases Finset.mem_union.mp hs with hp | hi
          · rcases Finset.mem_insert.mp hp with rfl | himg
            · refine ⟨1, n - 1, le_refl 1, by omega, by omega, fun k => ?_⟩
              simp only [mem_nonroot_iff]
              constructor
              · intro hk
                have hk0 : k ≠ 0 := fun h => hk (h ▸ hσ0)
                have : 0 < k.val := Nat.pos_of_ne_zero (fun hv => hk0 (Fin.ext hv))
                omega
              · intro ⟨h1, _⟩ h0
                have hk0 : k = 0 := σ.injective (h0.trans hσ0.symm)
                rw [hk0] at h1; simp at h1
            · rcases Finset.mem_image.mp himg with ⟨v, hv, rfl⟩
              let k₀ := σ.symm v
              have hk₀1 : 1 ≤ k₀.val := by
                by_contra h0
                have : k₀ = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
                have hv0 : v = 0 := by rw [← σ.apply_symm_apply v, show σ.symm v = k₀ from rfl, this, hσ0]
                exact (mem_nonroot_iff.mp hv) hv0
              refine ⟨k₀.val, k₀.val, hk₀1, le_refl _, k₀.isLt, fun k => ?_⟩
              simp only [Finset.mem_singleton]
              constructor
              · intro h; have : k = k₀ := (σ.symm_apply_eq.mpr h.symm).symm; rw [this]; exact ⟨le_refl _, le_refl _⟩
              · rintro ⟨h1, h2⟩; have : k = k₀ := Fin.ext (by omega); rw [this]; exact σ.apply_symm_apply v
          · exact hI s hi
        obtain ⟨L, R, hL1, hLR, hRn, hU_int⟩ := hall_int U hUall
        -- Child c₁ containing σ L, with interval [L, r₁]
        have hσL_U : σ ⟨L, by omega⟩ ∈ U := (hU_int ⟨L, by omega⟩).mpr ⟨le_refl L, hLR⟩
        obtain ⟨c₁, hc₁, hσL_c₁⟩ := exists_child_containing h𝒯 hUall hU2 hσL_U
        have hc₁all : c₁ ∈ allSplits 𝒯 := (Finset.mem_filter.mp hc₁).1
        obtain ⟨a₁, b₁, ha₁1, ha₁b₁, hb₁n, hc₁_int⟩ := hall_int c₁ hc₁all
        have ha₁L : a₁ = L := by
          have h1 : a₁ ≤ L := ((hc₁_int ⟨L, by omega⟩).mp hσL_c₁).1
          have h2 : L ≤ a₁ := ((hU_int ⟨a₁, by omega⟩).mp
            ((Finset.mem_filter.mp hc₁).2.1.1 ((hc₁_int ⟨a₁, by omega⟩).mpr ⟨le_refl _, ha₁b₁⟩))).1
          omega
        have hb₁_lt_R : b₁ < R := by
          have hb₁_le_R : b₁ ≤ R := ((hU_int ⟨b₁, by omega⟩).mp
            ((Finset.mem_filter.mp hc₁).2.1.1 ((hc₁_int ⟨b₁, by omega⟩).mpr ⟨ha₁b₁, le_refl _⟩))).2
          by_contra hge
          have heq : b₁ = R := by omega
          have hUeq : c₁ = U := by
            ext v
            have := hc₁_int (σ.symm v); have := hU_int (σ.symm v)
            simp only [Equiv.apply_symm_apply] at *
            rw [ha₁L, heq] at *; tauto
          exact (Finset.mem_filter.mp hc₁).2.1.2 (hUeq.symm ▸ Finset.Subset.refl U)
        -- Child c₂ containing σ (b₁ + 1), with interval [b₁ + 1, b₂]
        have hσnext_U : σ ⟨b₁ + 1, by omega⟩ ∈ U := (hU_int ⟨b₁ + 1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
        obtain ⟨c₂, hc₂, hσnext_c₂⟩ := exists_child_containing h𝒯 hUall hU2 hσnext_U
        have hc₂all : c₂ ∈ allSplits 𝒯 := (Finset.mem_filter.mp hc₂).1
        obtain ⟨a₂, b₂, ha₂1, ha₂b₂, hb₂n, hc₂_int⟩ := hall_int c₂ hc₂all
        have hc₁₂ : c₁ ≠ c₂ := fun h => by
          have := (hc₁_int ⟨b₁ + 1, by omega⟩).mp (h ▸ hσnext_c₂); dsimp at this; omega
        have ha₂_eq : a₂ = b₁ + 1 := by
          have hle : a₂ ≤ b₁ + 1 := ((hc₂_int ⟨b₁ + 1, by omega⟩).mp hσnext_c₂).1
          have hge : b₁ + 1 ≤ a₂ := by
            by_contra hlt2
            have ha₂_in_U := (Finset.mem_filter.mp hc₂).2.1.1 ((hc₂_int ⟨a₂, by omega⟩).mpr ⟨le_refl _, ha₂b₂⟩)
            have ha₂_ge_L : L ≤ a₂ := ((hU_int ⟨a₂, by omega⟩).mp ha₂_in_U).1
            have ha₂_in_c₁ := (hc₁_int ⟨a₂, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
            exact Finset.disjoint_left.mp (children_pairwise_disjoint h𝒯 hc₁ hc₂ hc₁₂)
              ha₂_in_c₁ ((hc₂_int ⟨a₂, by omega⟩).mpr ⟨le_refl _, ha₂b₂⟩)
          omega
        -- New split S_new = c₁ ∪ c₂ = [L, b₂]!
        let S_new : Finset (Fin n) := c₁ ∪ c₂
        have hS_int : ∀ k : Fin n, σ k ∈ S_new ↔ L ≤ k.val ∧ k.val ≤ b₂ := by
          intro k
          simp only [S_new, Finset.mem_union, hc₁_int k, hc₂_int k, ha₁L, ha₂_eq]
          omega
        have hS_sub_U : S_new ⊆ U :=
          Finset.union_subset (Finset.mem_filter.mp hc₁).2.1.1 (Finset.mem_filter.mp hc₂).2.1.1
        -- Since children 𝒯 U has ≥ 3 elements, pick a third child c₃ ≠ c₁, c₂!
        have hex_c₃ : ∃ c₃ ∈ children 𝒯 U, c₃ ≠ c₁ ∧ c₃ ≠ c₂ := by
          have hcard : ((children 𝒯 U).erase c₁ |>.erase c₂).card ≥ 1 := by
            have h1 := Finset.card_erase_of_mem hc₁
            have h2 := Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc₁₂.symm, hc₂⟩)
            omega
          obtain ⟨c₃, hc₃⟩ := Finset.card_pos.mp (by omega : 0 < (((children 𝒯 U).erase c₁).erase c₂).card)
          exact ⟨c₃, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₃),
            Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc₃), Finset.ne_of_mem_erase hc₃⟩
        obtain ⟨c₃, hc₃, hc₃1, hc₃2⟩ := hex_c₃
        have hS_lt_U : S_new ⊂ U := by
          refine ssubset_iff_subset_ne.mpr ⟨hS_sub_U, fun heq => ?_⟩
          obtain ⟨x₃, hx₃⟩ := mem_allSplits_nonempty hn h𝒯 (Finset.mem_filter.mp hc₃).1
          have hx₃S : x₃ ∈ c₁ ∪ c₂ := by
            rw [show c₁ ∪ c₂ = S_new from rfl, heq]
            exact (Finset.mem_filter.mp hc₃).2.1.1 hx₃
          rcases Finset.mem_union.mp hx₃S with h1 | h2
          · exact Finset.disjoint_left.mp (children_pairwise_disjoint h𝒯 hc₃ hc₁ hc₃1) hx₃ h1
          · exact Finset.disjoint_left.mp (children_pairwise_disjoint h𝒯 hc₃ hc₂ hc₃2) hx₃ h2
        have hS_int_split : IsInternalSplit S_new := by
          refine ⟨Finset.Subset.trans hS_sub_U (mem_allSplits_subset_nonroot h𝒯 hUall), ?_, ?_⟩
          · obtain ⟨x₁, hx₁⟩ := mem_allSplits_nonempty hn h𝒯 hc₁all
            obtain ⟨x₂, hx₂⟩ := mem_allSplits_nonempty hn h𝒯 hc₂all
            have hx12 : x₁ ≠ x₂ := fun h =>
              Finset.disjoint_left.mp (children_pairwise_disjoint h𝒯 hc₁ hc₂ hc₁₂) hx₁ (h ▸ hx₂)
            exact Finset.one_lt_card.mpr ⟨x₁, Finset.mem_union_left _ hx₁, x₂, Finset.mem_union_right _ hx₂, hx12⟩
          · have hlt_nr : S_new.card < (nonroot (n := n)).card :=
              lt_of_lt_of_le (Finset.card_lt_card hS_lt_U)
                (Finset.card_le_card (mem_allSplits_subset_nonroot h𝒯 hUall))
            rw [card_nonroot] at hlt_nr; omega
        have hS_notmem : S_new ∉ 𝒯 := by
          intro hmem
          have hSall : S_new ∈ allSplits 𝒯 := Finset.mem_union_right _ hmem
          have hc₁_lt_S : c₁ ⊂ S_new := by
            refine ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => ?_⟩
            obtain ⟨x₂, hx₂⟩ := mem_allSplits_nonempty hn h𝒯 hc₂all
            exact Finset.disjoint_left.mp (children_pairwise_disjoint h𝒯 hc₁ hc₂ hc₁₂)
              (heq.symm ▸ Finset.mem_union_right _ hx₂) hx₂
          exact (Finset.mem_filter.mp hc₁).2.2 S_new hSall hc₁_lt_S hS_lt_U
        have hS_lam : IsLaminar (insert S_new 𝒯) := by
          refine ⟨fun S hS => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hS with rfl | hT
            · exact hS_int_split
            · exact h𝒯.1 S hT
          · have hcompat : ∀ T ∈ 𝒯, Disjoint S_new T ∨ S_new ⊆ T ∨ T ⊆ S_new := by
              intro T hT
              have hTall : T ∈ allSplits 𝒯 := Finset.mem_union_right _ hT
              rcases allSplits_laminar h𝒯 hTall hUall with hdisj | hTU | hUT
              · exact Or.inl (Finset.disjoint_of_subset_left hS_sub_U hdisj.symm)
              · by_cases heqU : T = U
                · exact Or.inr (Or.inl (heqU ▸ hS_sub_U))
                · have hTlt : T ⊂ U := ssubset_iff_subset_ne.mpr ⟨hTU, heqU⟩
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
                  by_cases hcc1 : c = c₁
                  · exact Or.inr (Or.inr (Finset.Subset.trans hTc (hcc1 ▸ Finset.subset_union_left)))
                  · by_cases hcc2 : c = c₂
                    · exact Or.inr (Or.inr (Finset.Subset.trans hTc (hcc2 ▸ Finset.subset_union_right)))
                    · refine Or.inl (Finset.disjoint_of_subset_right hTc ?_)
                      exact Finset.disjoint_union_left.mpr
                        ⟨children_pairwise_disjoint h𝒯 hc₁ hcU (Ne.symm hcc1),
                         children_pairwise_disjoint h𝒯 hc₂ hcU (Ne.symm hcc2)⟩
              · exact Or.inr (Or.inl (Finset.Subset.trans hS_sub_U hUT))
            intro A hA B hB
            rcases Finset.mem_insert.mp hA with rfl | hAT <;>
            rcases Finset.mem_insert.mp hB with rfl | hBT
            · exact Or.inr (Or.inl (Finset.Subset.refl _))
            · exact hcompat B hBT
            · rcases hcompat A hAT with h1 | h2 | h3
              · exact Or.inl h1.symm
              · exact Or.inr (Or.inr h2)
              · exact Or.inr (Or.inl h3)
            · exact h𝒯.2 A hAT B hBT
        have hI_ins : ∀ S ∈ insert S_new 𝒯, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b < n ∧
            ∀ k : Fin n, σ k ∈ S ↔ a ≤ k.val ∧ k.val ≤ b := by
          intro S hS
          rcases Finset.mem_insert.mp hS with rfl | hT
          · exact ⟨L, b₂, hL1, by omega, hb₂n, hS_int⟩
          · exact hI S hT
        have hcard_ins : (insert S_new 𝒯).card = 𝒯.card + 1 := Finset.card_insert_of_notMem hS_notmem
        obtain ⟨𝒯', hsub', hlam', hcard', hI'⟩ := ih (insert S_new 𝒯) hS_lam hI_ins (by omega)
        exact ⟨𝒯', Finset.Subset.trans (Finset.subset_insert _ _) hsub', hlam', hcard', hI'⟩
  exact haux ((n - 3) - 𝒯.card) 𝒯 h𝒯 hInt (le_refl _)

/-- In a maximal (trivalent, `|𝒯| = n - 3`) laminar tree on `Fin n` (`n ≥ 3`) whose splits are
intervals `σ '' [a, b]` (`1 ≤ a ≤ b < n`) of a tour `σ` with `σ 0 = 0`, the path incidence
vectors of the edges of `σ` are linearly independent over `ℝ`. -/
lemma tour_path_rows_linearIndependent {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ0 : σ 0 = 0)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) (h𝒯_triv : 𝒯.card = n - 3)
    (hInt : ∀ S ∈ 𝒯, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b < n ∧ ∀ k : Fin n, σ k ∈ S ↔ a ≤ k.val ∧ k.val ≤ b) :
    LinearIndependent ℝ
      (fun e : tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ =>
        fun s : allSplits 𝒯 => cutVec s.1 e.1) := by
  let hn0 : 0 < n := by omega
  let C := tourEdges hn0 σ
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- Define a_k := g (tourStepEdge hn σ k) for k : Fin n
  have hstep_mem : ∀ k : Fin n, tourStepEdge hn σ k ∈ C := fun k => by
    rw [show C = Finset.univ.image (tourStepEdge hn σ) from tourEdges_eq_image hn σ]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  let a (k : Fin n) : ℝ := g ⟨tourStepEdge hn σ k, hstep_mem k⟩
  -- Rewrite hg at any s ∈ allSplits 𝒯 as a sum over k : Fin n!
  have hsum_s : ∀ s ∈ allSplits 𝒯,
      ∑ k : Fin n, a k * cutVec s (tourStepEdge hn σ k) = 0 := by
    intro s hs
    have hs0 := congrFun hg ⟨s, hs⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs0
    have hbij : Function.Bijective (fun k : Fin n => (⟨tourStepEdge hn σ k, hstep_mem k⟩ : C)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h =>
        tourStepEdge_injective hn σ (congrArg Subtype.val h), ?_⟩
      simp [C, tourEdges_card hn σ]
    have hrew := Fintype.sum_bijective (fun k : Fin n => (⟨tourStepEdge hn σ k, hstep_mem k⟩ : C)) hbij
      (fun k : Fin n => a k * cutVec s (tourStepEdge hn σ k))
      (fun e : C => g e * cutVec s e.1)
      (fun _ => rfl)
    exact hrew.trans hs0
  -- For every k : Fin n, evaluating at the pendant split of σ k gives a (prev k) + a k = 0!
  have hcut_val : ∀ (s : Finset (Fin n)) (k : Fin n),
      cutVec s (tourStepEdge hn σ k) = if (σ k ∈ s) ≠ (σ (nextFin hn0 k) ∈ s) then 1 else 0 := by
    intro s k
    have hiff := tourStepEdge_mem_cutEdges_iff hn σ s k
    simp only [cutVec, cutEdges, Finset.mem_filter, Finset.mem_univ, true_and] at hiff ⊢
    by_cases h : (σ k ∈ s) ≠ (σ (nextFin hn0 k) ∈ s)
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  have hadj : ∀ k : Fin n, a k + a (nextFin hn0 k) = 0 := by
    intro k
    let v := σ (nextFin hn0 k)
    let s : Finset (Fin n) := if v = 0 then nonroot else {v}
    have hs_mem : s ∈ allSplits 𝒯 := by
      dsimp [s]; split_ifs with hv0
      · exact nonroot_mem_allSplits 𝒯
      · exact singleton_mem_allSplits 𝒯 hv0
    have hcut_s : ∀ j : Fin n, cutVec s (tourStepEdge hn σ j) =
        if j = k ∨ j = nextFin hn0 k then 1 else 0 := by
      intro j
      rw [hcut_val s j]
      have hiff_eq : ∀ x y : Fin n, ((x ∈ s) ≠ (y ∈ s)) ↔ ((x = v) ≠ (y = v)) := by
        intro x y; dsimp [s]; split_ifs with hv0
        · rw [hv0]; simp only [mem_nonroot_iff]
          by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy]
        · simp only [Finset.mem_singleton]
      have hj1 : σ j = v ↔ j = nextFin hn0 k := ⟨fun h => σ.injective h, fun h => by rw [h]⟩
      have hj2 : σ (nextFin hn0 j) = v ↔ j = k :=
        ⟨fun h => (nextFin_bijective hn0).1 (σ.injective h), fun h => by rw [h]⟩
      have hcond : ((σ j ∈ s) ≠ (σ (nextFin hn0 j) ∈ s)) ↔ (j = k ∨ j = nextFin hn0 k) := by
        rw [hiff_eq, hj1, hj2]
        by_cases hjk : j = k
        · subst hjk
          have hne := nextFin_ne_self (by omega) j
          simp [hne, hne.symm]
        · by_cases hjn : j = nextFin hn0 k
          · subst hjn
            simp [hjk, Ne.symm hjk]
          · simp [hjk, hjn]
      by_cases hc : j = k ∨ j = nextFin hn0 k
      · rw [if_pos (hcond.mpr hc), if_pos hc]
      · rw [if_neg (mt hcond.mp hc), if_neg hc]
    have h0 := hsum_s s hs_mem
    simp_rw [hcut_s] at h0
    have hne_kn : k ≠ nextFin hn0 k := nextFin_ne_self (by omega) k
    have hsub : ({k, nextFin hn0 k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hpair : ∑ j : Fin n, a j * (if j = k ∨ j = nextFin hn0 k then (1 : ℝ) else 0) =
        a k + a (nextFin hn0 k) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hne_kn]; simp
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        simp [hj.1, hj.2]
    linarith
  -- By induction, a ⟨m, _⟩ = (-1)^m * a 0 for all m < n!
  have halt : ∀ m : ℕ, (hm : m < n) → a ⟨m, hm⟩ = (-1 : ℝ) ^ m * a 0 := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hm' : m < n := by omega
      have hnext : nextFin hn0 ⟨m, hm'⟩ = ⟨m + 1, hm⟩ := by
        apply Fin.ext; simp [nextFin, Nat.mod_eq_of_lt hm]
      have h1 := hadj ⟨m, hm'⟩
      rw [hnext, ih hm'] at h1
      rw [pow_succ]; linarith
  -- Deduce a 0 = 0!
  have ha0 : a 0 = 0 := by
    by_cases hodd : Odd n
    · -- Odd n: n - 1 is even, so a ⟨n - 1, _⟩ = a 0, while nextFin (n - 1) = 0 gives a (n - 1) + a 0 = 0!
      have hlast_next : nextFin hn0 ⟨n - 1, by omega⟩ = 0 := by
        apply Fin.ext; simp only [nextFin]
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]; rfl
      have h1 := hadj ⟨n - 1, by omega⟩
      rw [hlast_next, halt (n - 1) (by omega)] at h1
      rcases hodd with ⟨m, rfl⟩
      have heven : (-1 : ℝ) ^ (2 * m + 1 - 1) = 1 := by
        have : 2 * m + 1 - 1 = 2 * m := by omega
        rw [this, pow_mul]; norm_num
      rw [heven] at h1
      linarith
    · -- Even n ≥ 4: 𝒯 is nonempty (card = n - 3 ≥ 1); take a minimal split S ∈ 𝒯!
      have hn4 : 4 ≤ n := by
        rw [Nat.not_odd_iff_even] at hodd
        rcases hodd with ⟨m, rfl⟩; omega
      have h𝒯_ne : 𝒯.Nonempty := Finset.card_pos.mp (by omega : 0 < 𝒯.card)
      obtain ⟨S, hSmem, hSmin⟩ := Finset.exists_min_image 𝒯 Finset.card h𝒯_ne
      have hSall : S ∈ allSplits 𝒯 := Finset.mem_union_right _ hSmem
      have hS2 : 2 ≤ S.card := (h𝒯.1 S hSmem).2.1
      -- Every child of S is a singleton (no smaller internal split in 𝒯!), and S has exactly 2 children!
      have hch_card2 : (children 𝒯 S).card = 2 := by
        have hge := card_children_ge_two h𝒯 hSall hS2
        by_contra hne2
        have hge3 : 3 ≤ (children 𝒯 S).card := by omega
        -- Summing |children 𝒯 U| ≥ 2 over internalNodes (with ≥ 3 at S) contradicts sum_card_children!
        have hge_all : ∀ U ∈ internalNodes 𝒯, 2 ≤ (children 𝒯 U).card := fun U hU => by
          rcases Finset.mem_insert.mp hU with rfl | hT
          · exact card_children_ge_two h𝒯 (nonroot_mem_allSplits 𝒯) (by rw [card_nonroot]; omega)
          · exact card_children_ge_two h𝒯 (Finset.mem_union_right _ hT) (h𝒯.1 U hT).2.1
        have hSin : S ∈ internalNodes 𝒯 := Finset.mem_insert_of_mem hSmem
        have hsum_gt : 2 * (internalNodes 𝒯).card < ∑ U ∈ internalNodes 𝒯, (children 𝒯 U).card := by
          have h1 := Finset.sum_lt_sum hge_all ⟨S, hSin, by omega⟩
          simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h1
        rw [card_internalNodes h𝒯, sum_card_children hn h𝒯] at hsum_gt
        omega
      have hch_sing : ∀ c ∈ children 𝒯 S, c.card = 1 := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcall, hcS, _⟩
        rcases Finset.mem_union.mp hcall with hp | hT
        · rcases Finset.mem_insert.mp hp with rfl | himg
          · exfalso
            have hlt_nr := Finset.card_lt_card hcS
            have hle_S := (h𝒯.1 S hSmem).2.2
            have hnr_card : (nonroot (n := n)).card = n - 1 := card_nonroot
            omega
          · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
            exact Finset.card_singleton i
        · exfalso
          have hle := hSmin c hT
          have hlt := Finset.card_lt_card hcS
          omega
      have hS_eq2 : S.card = 2 := by
        rw [← biUnion_children h𝒯 hSall hS2,
          Finset.card_biUnion (children_pairwise_disjoint h𝒯)]
        simp only [id_eq]
        rw [Finset.sum_congr rfl hch_sing, Finset.sum_const, smul_eq_mul, mul_one, hch_card2]
      -- Since S is a contiguous interval [l, r] with |S| = 2, r = l + 1!
      obtain ⟨l, r, hl1, hlr, hrn, hS_int⟩ := hInt S hSmem
      have hr_eq : r = l + 1 := by
        have hcard_int : S.card = r + 1 - l := by
          let I_fin : Finset (Fin n) := Finset.univ.filter fun k => l ≤ k.val ∧ k.val ≤ r
          have hS_img : S = I_fin.image σ := by
            ext v; simp only [Finset.mem_image, I_fin, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hv; exact ⟨σ.symm v, (hS_int (σ.symm v)).mp (by simpa using hv), σ.apply_symm_apply v⟩
            · rintro ⟨k, hk, rfl⟩; exact (hS_int k).mpr hk
          rw [hS_img, Finset.card_image_of_injective _ σ.injective]
          have hbij : I_fin = (Finset.Icc l r).attach.image (fun x => (⟨x.1, by
              have := (Finset.mem_Icc.mp x.2).2; omega⟩ : Fin n)) := by
            ext k; simp only [I_fin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_Icc]
            constructor
            · intro hk; exact ⟨k.val, hk, Fin.ext rfl⟩
            · rintro ⟨x, hx, rfl⟩; exact hx
          rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)),
            Finset.card_attach, Nat.card_Icc]
        omega
      -- The ONLY two tour edges crossing S = {σ l, σ (l + 1)} are index l - 1 and index l + 1!
      let k₁ : Fin n := ⟨l - 1, by omega⟩
      let k₂ : Fin n := ⟨l + 1, by omega⟩
      have hcut_S : ∀ j : Fin n, cutVec S (tourStepEdge hn σ j) = if j = k₁ ∨ j = k₂ then 1 else 0 := by
        intro j
        rw [hcut_val S j]
        simp only [hS_int, hr_eq]
        have hnv : (nextFin hn0 j).val = if j.val + 1 < n then j.val + 1 else 0 := by
          simp only [nextFin]
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · have : j.val + 1 = n := by omega
            rw [this, Nat.mod_self]
        rw [hnv]
        by_cases hj1 : j = k₁
        · subst hj1
          have hlt : k₁.val + 1 < n := by dsimp [k₁]; omega
          simp only [true_or, ↓reduceIte, hlt]
          rw [if_pos]; dsimp [k₁]; intro h; have := h.mpr ⟨by omega, by omega⟩; omega
        · by_cases hj2 : j = k₂
          · subst hj2
            simp only [hj1, or_true, ↓reduceIte]
            by_cases hlt : k₂.val + 1 < n
            · simp only [hlt, ↓reduceIte]
              rw [if_pos]; dsimp [k₂]; intro h; have := h.mp ⟨by omega, le_refl _⟩; omega
            · simp only [hlt, ↓reduceIte]
              rw [if_pos]; dsimp [k₂]; intro h; have := h.mp ⟨by omega, le_refl _⟩; omega
          · have hv1 : j.val ≠ l - 1 := fun h => hj1 (Fin.ext h)
            have hv2 : j.val ≠ l + 1 := fun h => hj2 (Fin.ext h)
            simp only [hj1, hj2, or_self, ↓reduceIte]
            by_cases hlt : j.val + 1 < n
            · simp only [hlt, ↓reduceIte]
              rw [if_neg]; push Not; exact propext (by omega)
            · simp only [hlt, ↓reduceIte]
              rw [if_neg]; push Not; exact propext (by omega)
      have h0 := hsum_s S hSall
      simp_rw [hcut_S] at h0
      have hk12 : k₁ ≠ k₂ := fun h => by have := congrArg Fin.val h; dsimp [k₁, k₂] at this; omega
      have hpair : ∑ j : Fin n, a j * (if j = k₁ ∨ j = k₂ then (1 : ℝ) else 0) = a k₁ + a k₂ := by
        rw [← Finset.sum_subset (Finset.subset_univ ({k₁, k₂} : Finset (Fin n)))]
        · rw [Finset.sum_pair hk12]; simp
        · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [hj.1, hj.2]
      rw [hpair, halt (l - 1) (by omega), halt (l + 1) (by omega)] at h0
      have hpow : (-1 : ℝ) ^ (l + 1) = (-1 : ℝ) ^ (l - 1) := by
        have : l + 1 = (l - 1) + 2 := by omega
        rw [this, pow_add]; norm_num
      rw [hpow] at h0
      have hne0 : (-1 : ℝ) ^ (l - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2 : 2 * ((-1 : ℝ) ^ (l - 1) * a 0) = 0 := by linarith
      have hprod0 : (-1 : ℝ) ^ (l - 1) * a 0 = 0 := by linarith
      exact (mul_eq_zero.mp hprod0).resolve_left hne0
  -- Conclude g = 0!
  intro ⟨e, he⟩
  have hmem : e ∈ Finset.univ.image (tourStepEdge hn σ) := by
    rwa [← tourEdges_eq_image hn σ]
  rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
  have heq : a k = 0 := by
    have hk := halt k.val k.isLt
    have hfin : (⟨k.val, k.isLt⟩ : Fin n) = k := Fin.eta k k.isLt
    rw [hfin, ha0, mul_zero] at hk
    exact hk
  exact heq

/-! ### Supporting Theorem (Section 2 Structural) & Core Theorem 2 -/

/-- **Section 2 Structural Theorem:**
When the subtour relaxation is exact for edge costs `w` (`n ≥ 3`), every minimum-cost tour `C`
admits a trivalent laminar dual tree `(𝒯, len)` (`|𝒯| = n - 3`, `len ≥ 0` on `𝒯`) such that
`laminarDist 𝒯 len ≤ w`, every edge of `C` is tight, and the path incidence vectors of `C`
are linearly independent over `ℝ`. -/
theorem subtourExact_yields_laminar_dual_and_indep_tour
    {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {w : Edge n → ℝ} (hexact : IsSubtourExact hn w)
    {C : Finset (Edge n)} (hC : IsMinCostTour hn w C) :
    ∃ (𝒯 : Finset (Finset (Fin n))) (_h𝒯 : IsLaminar 𝒯)
      (len : Finset (Fin n) → ℝ) (_hlen : ∀ S ∈ 𝒯, 0 ≤ len S),
      𝒯.card = n - 3 ∧
      (∀ e : Edge n, laminarDist 𝒯 len e ≤ w e) ∧
      (∀ e ∈ C, laminarDist 𝒯 len e = w e) ∧
      LinearIndependent ℝ (fun e : C => fun s : allSplits 𝒯 => cutVec s.1 e.1) := by
  classical
  obtain ⟨𝒯₀, h𝒯₀, len₀, hlen₀, hle₀, hval₀⟩ := subtourExact_exists_laminar_dual hn hexact
  -- Contract zero internal splits so every S ∈ 𝒯₁ has len₀ S > 0!
  let 𝒯₁ : Finset (Finset (Fin n)) := 𝒯₀.filter fun S => 0 < len₀ S
  have h𝒯₁_sub : 𝒯₁ ⊆ 𝒯₀ := Finset.filter_subset _ _
  have h𝒯₁_lam : IsLaminar 𝒯₁ :=
    ⟨fun S hS => h𝒯₀.1 S (h𝒯₁_sub hS), fun A hA B hB => h𝒯₀.2 A (h𝒯₁_sub hA) B (h𝒯₁_sub hB)⟩
  have hlen₁_pos : ∀ S ∈ 𝒯₁, 0 < len₀ S := fun S hS => (Finset.mem_filter.mp hS).2
  have hdist₁ : ∀ e : Edge n, laminarDist 𝒯₁ len₀ e = laminarDist 𝒯₀ len₀ e := by
    intro e
    simp only [laminarDist, allSplits,
      Finset.sum_union (disjoint_pendantSplits_internal h𝒯₁_lam),
      Finset.sum_union (disjoint_pendantSplits_internal h𝒯₀)]
    congr 1
    refine Finset.sum_subset h𝒯₁_sub fun S hS hSnot => ?_
    have h0 : len₀ S = 0 := le_antisymm (not_lt.mp fun h => hSnot (Finset.mem_filter.mpr ⟨hS, h⟩)) (hlen₀ S hS)
    rw [h0, zero_mul]
  have hsum₁ : ∑ s ∈ allSplits 𝒯₁, len₀ s = ∑ s ∈ allSplits 𝒯₀, len₀ s := by
    simp only [allSplits,
      Finset.sum_union (disjoint_pendantSplits_internal h𝒯₁_lam),
      Finset.sum_union (disjoint_pendantSplits_internal h𝒯₀)]
    congr 1
    refine Finset.sum_subset h𝒯₁_sub fun S hS hSnot =>
      le_antisymm (not_lt.mp fun h => hSnot (Finset.mem_filter.mpr ⟨hS, h⟩)) (hlen₀ S hS)
  -- Rotate the tour permutation σ so σ 0 = 0!
  rcases hC.1 with ⟨σ₀, hC_eq⟩
  let hn0 : 0 < n := by omega
  let shift : ℕ := (σ₀.symm 0).val
  let rot : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(i.val + shift) % n, Nat.mod_lt _ hn0⟩
      invFun := fun i => ⟨(i.val + n - shift) % n, Nat.mod_lt _ hn0⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        have hshift : shift < n := (σ₀.symm 0).isLt
        by_cases hlt : i.val + shift < n
        · rw [Nat.mod_eq_of_lt hlt]
          have h1 : i.val + shift + n - shift = i.val + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hsub : (i.val + shift) % n = i.val + shift - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hsub]
          have h1 : i.val + shift - n + n - shift = i.val := by omega
          rw [h1, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        apply Fin.ext; dsimp
        have hshift : shift < n := (σ₀.symm 0).isLt
        by_cases hge : shift ≤ i.val
        · have h1 : (i.val + n - shift) % n = i.val - shift := by
            have : i.val + n - shift = (i.val - shift) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : i.val - shift + shift = i.val := by omega
          rw [this, Nat.mod_eq_of_lt i.isLt]
        · have h1 : (i.val + n - shift) % n = i.val + n - shift :=
            Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : i.val + n - shift + shift = i.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  let σ : Equiv.Perm (Fin n) := rot.trans σ₀
  have hσ0 : σ 0 = 0 := by
    simp only [σ, Equiv.trans_apply, rot, Equiv.coe_fn_mk, Fin.val_zero, zero_add]
    have hshift : shift < n := (σ₀.symm 0).isLt
    have hmod : (⟨shift % n, Nat.mod_lt _ hn0⟩ : Fin n) = σ₀.symm 0 := by
      apply Fin.ext; exact Nat.mod_eq_of_lt hshift
    rw [hmod, σ₀.apply_symm_apply]
  have hrot_next : ∀ i : Fin n, rot (nextFin hn0 i) = nextFin hn0 (rot i) := by
    intro i; apply Fin.ext; simp only [rot, nextFin, Equiv.coe_fn_mk]
    rw [Nat.mod_add_mod, Nat.mod_add_mod]; ring_nf
  have hC_σ : C = tourEdges hn0 σ := by
    rw [hC_eq]
    ext e; simp only [tourEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, h⟩
      refine ⟨rot.symm j, ?_⟩
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, hrot_next]
      exact h
    · rintro ⟨i, h⟩
      refine ⟨rot i, ?_⟩
      simp only [σ, Equiv.trans_apply, hrot_next] at h
      exact h
  -- Complementary slackness on C!
  have hcut_card_pendant : ∀ s ∈ pendantSplits (n := n), (C ∩ cutEdges s).card = 2 := by
    intro s hs
    rw [hC_σ]
    rcases Finset.mem_insert.mp hs with rfl | himg
    · have heq : cutEdges (nonroot (n := n)) = cutEdges {(0 : Fin n)} := by
        ext e; simp [cutEdges, nonroot]; by_cases h1 : e.1.1 = 0 <;> by_cases h2 : e.1.2 = 0 <;> simp [h1, h2]
      rw [heq]; exact card_tour_inter_cutEdges_singleton hn σ 0
    · rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
      exact card_tour_inter_cutEdges_singleton hn σ i
  have hcut_card_int : ∀ S ∈ 𝒯₁, 2 ≤ (C ∩ cutEdges S).card := by
    intro S hS
    rw [hC_σ]
    have hne : S.Nonempty := Finset.card_pos.mp (by have := (h𝒯₁_lam.1 S hS).2.1; omega)
    have hprop : S ≠ Finset.univ := fun h => zero_notMem_nonroot ((h𝒯₁_lam.1 S hS).1 (h ▸ Finset.mem_univ 0))
    exact card_tour_inter_cutEdges_ge_two hn σ hne hprop
  have hsum_C_dist : ∑ e ∈ C, laminarDist 𝒯₁ len₀ e =
      ∑ s ∈ allSplits 𝒯₁, len₀ s * ((C ∩ cutEdges s).card : ℝ) := by
    simp only [laminarDist]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have h1 : ∑ e ∈ C, cutVec s e = ((C.filter fun e => (e.1.1 ∈ s) ≠ (e.1.2 ∈ s)).card : ℝ) := by
      simp [cutVec, Finset.sum_ite]
    rw [h1]; congr 1; congr 1; ext e; simp [cutEdges, Finset.mem_inter]
  have hdual_gap_ge : 2 * ∑ s ∈ allSplits 𝒯₁, len₀ s ≤ ∑ e ∈ C, laminarDist 𝒯₁ len₀ e := by
    rw [hsum_C_dist, Finset.mul_sum, allSplits,
      Finset.sum_union (disjoint_pendantSplits_internal h𝒯₁_lam),
      Finset.sum_union (disjoint_pendantSplits_internal h𝒯₁_lam)]
    apply add_le_add
    · exact le_of_eq (Finset.sum_congr rfl fun s hs => by rw [hcut_card_pendant s hs]; ring)
    · refine Finset.sum_le_sum fun S hS => ?_
      have hge : (2 : ℝ) ≤ ((C ∩ cutEdges S).card : ℝ) := by exact_mod_cast hcut_card_int S hS
      have hpos := hlen₁_pos S hS
      nlinarith
  have hdist_le_w : ∑ e ∈ C, laminarDist 𝒯₁ len₀ e ≤ ∑ e ∈ C, w e :=
    Finset.sum_le_sum fun e _ => hdist₁ e ▸ hle₀ e
  have hval_eq := hval₀ C hC
  rw [← hsum₁] at hval_eq
  have hC_tight : ∀ e ∈ C, laminarDist 𝒯₁ len₀ e = w e := by
    intro e he
    by_contra hne
    have hlt : laminarDist 𝒯₁ len₀ e < w e := lt_of_le_of_ne (hdist₁ e ▸ hle₀ e) hne
    have hstrict := Finset.sum_lt_sum (fun e' _ => hdist₁ e' ▸ hle₀ e') ⟨e, he, hlt⟩
    linarith
  have hS_cut2 : ∀ S ∈ 𝒯₁, (C ∩ cutEdges S).card = 2 := by
    intro S hS
    by_contra hne2
    have hgt : (2 : ℝ) < ((C ∩ cutEdges S).card : ℝ) := by
      have := hcut_card_int S hS; exact_mod_cast (show 2 < (C ∩ cutEdges S).card by omega)
    have hstrict : ∑ s ∈ 𝒯₁, 2 * len₀ s < ∑ s ∈ 𝒯₁, len₀ s * ((C ∩ cutEdges s).card : ℝ) := by
      refine Finset.sum_lt_sum (fun T hT => ?_) ⟨S, hS, by nlinarith [hlen₁_pos S hS]⟩
      have hge : (2 : ℝ) ≤ ((C ∩ cutEdges T).card : ℝ) := by exact_mod_cast hcut_card_int T hT
      nlinarith [hlen₁_pos T hT]
    have hpend_eq : ∑ s ∈ pendantSplits (n := n), 2 * len₀ s =
        ∑ s ∈ pendantSplits (n := n), len₀ s * ((C ∩ cutEdges s).card : ℝ) :=
      Finset.sum_congr rfl fun s hs => by rw [hcut_card_pendant s hs]; ring
    have htot_lt : 2 * ∑ s ∈ allSplits 𝒯₁, len₀ s < ∑ e ∈ C, laminarDist 𝒯₁ len₀ e := by
      rw [hsum_C_dist, Finset.mul_sum, allSplits,
        Finset.sum_union (disjoint_pendantSplits_internal h𝒯₁_lam),
        Finset.sum_union (disjoint_pendantSplits_internal h𝒯₁_lam)]
      linarith
    linarith
  -- Every S ∈ 𝒯₁ is a contiguous interval in σ; extend 𝒯₁ to trivalent 𝒯!
  have hInt₁ : ∀ S ∈ 𝒯₁, ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧ b < n ∧
      ∀ k : Fin n, σ k ∈ S ↔ a ≤ k.val ∧ k.val ≤ b := fun S hS =>
    tour_cut_two_is_interval hn hσ0 (h𝒯₁_lam.1 S hS).1
      (Finset.card_pos.mp (by have := (h𝒯₁_lam.1 S hS).2.1; omega))
      (hC_σ ▸ hS_cut2 S hS)
  obtain ⟨𝒯, h𝒯₁_sub_𝒯, h𝒯_lam, h𝒯_card, hInt_𝒯⟩ :=
    extend_laminar_intervals_to_trivalent hn hσ0 𝒯₁ h𝒯₁_lam hInt₁
  let len : Finset (Fin n) → ℝ := fun s => if s ∈ allSplits 𝒯₁ then len₀ s else 0
  have hlen_nn : ∀ S ∈ 𝒯, 0 ≤ len S := fun S _ => by
    dsimp [len]; split_ifs with hs
    · rcases Finset.mem_union.mp hs with hp | hT₁
      · exact False.elim (Finset.disjoint_left.mp (disjoint_pendantSplits_internal h𝒯_lam) hp ‹_›)
      · exact le_of_lt (hlen₁_pos S hT₁)
    · exact le_refl 0
  have hdist_eq : ∀ e : Edge n, laminarDist 𝒯 len e = laminarDist 𝒯₁ len₀ e := by
    intro e
    unfold laminarDist
    have hsub_all : allSplits 𝒯₁ ⊆ allSplits 𝒯 := Finset.union_subset_union_right h𝒯₁_sub_𝒯
    rw [← Finset.sum_subset hsub_all]
    · exact Finset.sum_congr rfl fun s hs => by simp [len, hs]
    · intro s _ hs; simp [len, hs]
  have hIndep := tour_path_rows_linearIndependent hn hσ0 h𝒯_lam h𝒯_card hInt_𝒯
  refine ⟨𝒯, h𝒯_lam, len, hlen_nn, h𝒯_card, fun e => by rw [hdist_eq e, hdist₁ e]; exact hle₀ e,
    fun e he => by rw [hdist_eq e]; exact hC_tight e he, ?_⟩
  subst hC_σ
  exact hIndep

/-- **Core Theorem 2 (Subtour-Exact Minimum-Cost Tour Extension to a Plane Laman Graph):**
For every `n ≥ 3`, every simple crossing relation `cross`, every strict uncrossing cost vector `w`
with exact subtour relaxation, and **every** minimum-cost tour `C`, there exists a plane Laman
graph `H` containing `C`. -/
theorem subtourExact_minTour_extends_to_plane_laman
    {n : ℕ} (hn : 3 ≤ n)
    {cross : Edge n → Edge n → Prop} (hcross : IsSimpleCrossingRel cross)
    {w : Edge n → ℝ} (hw : StrictUncrossing cross w)
    (hexact : IsSubtourExact hn w)
    {C : Finset (Edge n)} (hC : IsMinCostTour hn w C) :
    ∃ H : Finset (Edge n), C ⊆ H ∧ IsPlane cross H ∧ IsLamanGraph H := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨𝒯, h𝒯, len, hlen, _, hle, htight, hindep⟩ :=
    subtourExact_yields_laminar_dual_and_indep_tour hn hexact hC
  exact laminar_tightPath_laman_completion hn hcross hw h𝒯 hlen hle C htight hindep

end PlaneLamanTour
