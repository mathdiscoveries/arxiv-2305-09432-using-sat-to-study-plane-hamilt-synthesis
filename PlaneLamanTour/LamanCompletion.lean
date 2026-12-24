/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour.SimpleGraphTreeBridge

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Generic Points in Open Boxes Avoiding Finitely Many Proper Subspaces -/

/-- Every open box around `x₀` in `ι → ℝ` contains a point outside a finite family
of proper linear subspaces. -/
lemma exists_in_box_avoiding_subspaces {ι : Type} [Fintype ι] [DecidableEq ι]
    (x₀ : ι → ℝ) {r : ℝ} (hr : 0 < r)
    (S : Finset (Submodule ℝ (ι → ℝ))) (hS : ∀ U ∈ S, U ≠ ⊤) :
    ∃ x : ι → ℝ, (∀ i, |x i - x₀ i| < r) ∧ ∀ U ∈ S, x ∉ U := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨x₀, fun i => by simpa using hr, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert U S' hUnot ih =>
    have hS' : ∀ V ∈ S', V ≠ ⊤ := fun V hV => hS V (Finset.mem_insert_of_mem hV)
    obtain ⟨x₁, hx₁_box, hx₁_out⟩ := ih hS'
    have hU : U ≠ ⊤ := hS U (Finset.mem_insert_self U S')
    -- Pick v ∉ U
    have hv_ex : ∃ v : ι → ℝ, v ∉ U := by
      by_contra hall
      push Not at hall
      exact hU (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨v, hv⟩ := hv_ex
    -- Margin δ > 0 so that |x₁ i - x₀ i| + δ < r for all i
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i : ι, |x₁ i - x₀ i| + δ < r := by
      by_cases hne : (Finset.univ : Finset ι).Nonempty
      · let m := (Finset.univ : Finset ι).sup' hne fun i => |x₁ i - x₀ i|
        have hm_lt : m < r := (Finset.sup'_lt_iff hne).mpr fun i _ => hx₁_box i
        refine ⟨(r - m) / 2, by linarith, fun i => ?_⟩
        have hle : |x₁ i - x₀ i| ≤ m := Finset.le_sup' (fun j => |x₁ j - x₀ j|) (Finset.mem_univ i)
        linarith
      · refine ⟨r / 2, by linarith, fun i => False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩
    -- Scale v to u with ∀ i, |u i| ≤ δ and u ∉ U
    let scale : ℝ := δ / (1 + ∑ i : ι, |v i|)
    have hden_pos : 0 < 1 + ∑ i : ι, |v i| := by
      have hsum : 0 ≤ ∑ i : ι, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    have hscale_pos : 0 < scale := div_pos hδ_pos hden_pos
    let u : ι → ℝ := scale • v
    have hu_out : u ∉ U := by
      intro hu
      have : v = scale⁻¹ • u := by
        ext i; simp [u, Pi.smul_apply, smul_eq_mul]; field_simp [ne_of_gt hscale_pos]
      rw [this] at hv
      exact hv (U.smul_mem _ hu)
    have hu_le : ∀ i : ι, |u i| ≤ δ := by
      intro i
      simp only [u, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hscale_pos]
      have hvi : |v i| ≤ 1 + ∑ j : ι, |v j| := by
        have h1 : |v i| ≤ ∑ j : ι, |v j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
        linarith
      calc scale * |v i| = δ * (|v i| / (1 + ∑ j : ι, |v j|)) := by ring
        _ ≤ δ * 1 := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hδ_pos)
          exact (div_le_one hden_pos).mpr hvi
        _ = δ := mul_one δ
    -- Pigeonhole over m = S'.card + 2 values t_k = (k : ℝ) / (m : ℝ) ∈ [0, 1)
    let m : ℕ := S'.card + 2
    let pt : Fin m → (ι → ℝ) := fun k => x₁ + ((k.val : ℝ) / (m : ℝ)) • u
    -- Each V ∈ insert U S' contains at most one k : Fin m!
    have hatmost : ∀ V ∈ insert U S',
        ((Finset.univ : Finset (Fin m)).filter fun k => pt k ∈ V).card ≤ 1 := by
      intro V hV
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      by_contra hne
      have h1 : pt k₁ ∈ V := (Finset.mem_filter.mp hk₁).2
      have h2 : pt k₂ ∈ V := (Finset.mem_filter.mp hk₂).2
      let t₁ : ℝ := (k₁.val : ℝ) / (m : ℝ)
      let t₂ : ℝ := (k₂.val : ℝ) / (m : ℝ)
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have htne : t₁ - t₂ ≠ 0 := by
        intro h0
        have heq : (k₁.val : ℝ) = (k₂.val : ℝ) := by
          have : t₁ = t₂ := sub_eq_zero.mp h0
          dsimp [t₁, t₂] at this
          exact (div_left_inj' (ne_of_gt hm_pos)).mp this
        exact hne (Fin.ext (Nat.cast_injective heq))
      have hdiff : (t₁ - t₂) • u ∈ V := by
        have : (t₁ - t₂) • u = pt k₁ - pt k₂ := by
          ext i; simp [pt, t₁, t₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [this]
        exact V.sub_mem h1 h2
      have huV : u ∈ V := by
        have : u = (t₁ - t₂)⁻¹ • ((t₁ - t₂) • u) := by
          rw [smul_smul, inv_mul_cancel₀ htne, one_smul]
        rw [this]
        exact V.smul_mem _ hdiff
      rcases Finset.mem_insert.mp hV with rfl | hVS'
      · exact hu_out huV
      · have hx₁V : x₁ ∈ V := by
          have : x₁ = pt k₁ - t₁ • u := by
            ext i; simp [pt, t₁, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [this]
          exact V.sub_mem h1 (V.smul_mem t₁ huV)
        exact hx₁_out V hVS' hx₁V
    -- Total bad k's ≤ (insert U S').card = S'.card + 1 < m = S'.card + 2!
    let bad : Finset (Fin m) := (insert U S').biUnion fun V =>
      (Finset.univ : Finset (Fin m)).filter fun k => pt k ∈ V
    have hbad_lt : bad.card < m := by
      calc bad.card ≤ ∑ V ∈ insert U S',
              ((Finset.univ : Finset (Fin m)).filter fun k => pt k ∈ V).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _V ∈ insert U S', 1 := Finset.sum_le_sum hatmost
        _ = (insert U S').card := by simp
        _ = S'.card + 1 := Finset.card_insert_of_notMem hUnot
        _ < m := by omega
    have hex_good : ∃ k : Fin m, k ∉ bad := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin m)) ⊆ bad := fun k _ => hall k
      have hle := Finset.card_le_card hsub
      simp at hle
      omega
    obtain ⟨k, hk⟩ := hex_good
    refine ⟨pt k, ?_, ?_⟩
    · intro i
      have ht0 : 0 ≤ (k.val : ℝ) / (m : ℝ) := by positivity
      have ht1 : (k.val : ℝ) / (m : ℝ) ≤ 1 := by
        have hkm : (k.val : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt k.isLt
        exact (div_le_one (by positivity : (0 : ℝ) < (m : ℝ))).mpr hkm
      have htri : |pt k i - x₀ i| ≤ |x₁ i - x₀ i| + |(k.val : ℝ) / (m : ℝ) * u i| := by
        have hsplit : pt k i - x₀ i = (x₁ i - x₀ i) + (k.val : ℝ) / (m : ℝ) * u i := by
          simp [pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hsplit]
        exact abs_add_le _ _
      have hprod : |(k.val : ℝ) / (m : ℝ) * u i| ≤ δ := by
        rw [abs_mul, abs_of_nonneg ht0]
        calc (k.val : ℝ) / (m : ℝ) * |u i| ≤ 1 * δ :=
              mul_le_mul ht1 (hu_le i) (abs_nonneg _) zero_le_one
          _ = δ := one_mul δ
      linarith [hδ_lt i]
    · intro V hV hmem
      exact hk (Finset.mem_biUnion.mpr ⟨V, hV, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmem⟩⟩)

/-! ### Projection Maps, Right Inverse, and General-Position Perturbation -/

/-- Coordinate restriction of `Edge n → ℝ` to a subset `I : Finset (Edge n)`. -/
def edgeRestrict {n : ℕ} (I : Finset (Edge n)) : (Edge n → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun e : I => e.1)

/-- Projection `proj_{𝒯, I} : laminarSpace 𝒯 →ₗ[ℝ] (I → ℝ)`. -/
def laminarProj {n : ℕ} [NeZero n] (𝒯 : Finset (Finset (Fin n))) (I : Finset (Edge n)) :
    laminarSpace 𝒯 →ₗ[ℝ] (I → ℝ) :=
  (edgeRestrict I).comp (laminarSpace 𝒯).subtype

lemma laminarDist_mem_laminarSpace {n : ℕ} [NeZero n]
    (𝒯 : Finset (Finset (Fin n))) (len : Finset (Fin n) → ℝ) :
    laminarDist 𝒯 len ∈ laminarSpace 𝒯 := by
  have heq : laminarDist 𝒯 len = ∑ s ∈ allSplits 𝒯, len s • cutVec s := by
    ext e; simp [laminarDist, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  exact Submodule.sum_mem _ fun s hs =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)

/-- For `n ≥ 3` and a laminar family `𝒯`, every `d ∈ laminarSpace 𝒯` has a unique representation as `laminarDist 𝒯 len`
(zero outside `allSplits 𝒯`), extracted by dual functionals. -/
lemma laminarSpace_exists_coords {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    ∃ coord : Finset (Fin n) → ((Edge n → ℝ) →ₗ[ℝ] ℝ),
      (∀ s ∈ allSplits 𝒯, ∀ t ∈ allSplits 𝒯,
        coord s (cutVec t) = if t = s then 1 else 0) ∧
      (∀ d ∈ laminarSpace 𝒯, laminarDist 𝒯 (fun s => coord s d) = d) ∧
      (∀ len : Finset (Fin n) → ℝ, ∀ s ∈ allSplits 𝒯,
        coord s (laminarDist 𝒯 len) = len s) := by
  classical
  let coord : Finset (Fin n) → ((Edge n → ℝ) →ₗ[ℝ] ℝ) := fun s =>
    if hs : s ∈ allSplits 𝒯 then (exists_dual_coord hn h𝒯 hs).choose else 0
  have hdual : ∀ s ∈ allSplits 𝒯, ∀ t ∈ allSplits 𝒯,
      coord s (cutVec t) = if t = s then 1 else 0 := by
    intro s hs t ht
    simp only [coord, dif_pos hs]
    have hspec := (exists_dual_coord hn h𝒯 hs).choose_spec
    split_ifs with hts
    · subst hts; exact hspec.1
    · exact hspec.2 t ht hts
  have hcoord_dist : ∀ len : Finset (Fin n) → ℝ, ∀ s ∈ allSplits 𝒯,
      coord s (laminarDist 𝒯 len) = len s := by
    intro len s hs
    have heq : laminarDist 𝒯 len = ∑ t ∈ allSplits 𝒯, len t • cutVec t := by
      ext e; simp [laminarDist, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq, map_sum]
    rw [Finset.sum_eq_single s]
    · rw [map_smul, hdual s hs s hs, if_pos rfl, smul_eq_mul, mul_one]
    · intro t ht hts
      rw [map_smul, hdual s hs t ht, if_neg hts, smul_eq_mul, mul_zero]
    · intro hns; exact False.elim (hns hs)
  have hrecon : ∀ d ∈ laminarSpace 𝒯, laminarDist 𝒯 (fun s => coord s d) = d := by
    intro d hd
    refine Submodule.span_induction (p := fun x _ => laminarDist 𝒯 (fun s => coord s x) = x)
      ?_ ?_ ?_ ?_ hd
    · rintro _ ⟨t, ht, rfl⟩
      ext e
      simp only [laminarDist]
      rw [Finset.sum_eq_single t]
      · rw [hdual t ht t ht, if_pos rfl, one_mul]
      · intro s hs hst
        rw [hdual s hs t ht, if_neg (Ne.symm hst), zero_mul]
      · intro hnt; exact False.elim (hnt ht)
    · ext e; simp [laminarDist]
    · intro x y _ _ hx hy
      ext e
      have h1 : laminarDist 𝒯 (fun s => coord s (x + y)) e =
          laminarDist 𝒯 (fun s => coord s x) e + laminarDist 𝒯 (fun s => coord s y) e := by
        simp only [laminarDist, map_add, add_mul, Finset.sum_add_distrib]
      rw [h1, hx, hy]; rfl
    · intro a x _ hx
      ext e
      have h1 : laminarDist 𝒯 (fun s => coord s (a • x)) e =
          a * laminarDist 𝒯 (fun s => coord s x) e := by
        simp only [laminarDist, map_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [h1, hx]; rfl
  exact ⟨coord, hdual, hrecon, hcoord_dist⟩

lemma finrank_laminarSpace {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {𝒯 : Finset (Finset (Fin n))} (h𝒯 : IsLaminar 𝒯) :
    Module.finrank ℝ (laminarSpace 𝒯) = n + 𝒯.card := by
  have hli := cutVec_linearIndependent hn h𝒯
  have hspan : laminarSpace 𝒯 = Submodule.span ℝ (Set.range fun s : allSplits 𝒯 => cutVec s.1) := by
    unfold laminarSpace
    congr 1
    ext v
    simp
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe, card_allSplits hn h𝒯]

/-- Linear right inverse for linearly independent rows `R : ι → (κ → ℝ)`:
exists `Ψ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)` with `∑ k, Ψ y k * R i k = y i`. -/
lemma exists_linear_right_inverse {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : ι → (κ → ℝ)} (hli : LinearIndependent ℝ R) :
    ∃ Ψ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ),
      ∀ (y : ι → ℝ) (i : ι), ∑ k : κ, Ψ y k * R i k = y i := by
  -- Transpose map T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ), c ↦ ∑ i, c i • R i
  let T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun c k => ∑ i : ι, c i * R i k
      map_add' := fun c₁ c₂ => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by ext k; simp [mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    rw [Fintype.linearIndependent_iff] at hli
    ext i
    apply hli c
    ext k
    have hck := congrFun hc k
    simpa [T, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hck
  obtain ⟨L, hLT⟩ := T.exists_leftInverse_of_injective hker
  -- Define Ψ y k := ∑ i, y i * L (Pi.single k 1) i
  let Ψ : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun y k => ∑ i : ι, y i * L (Pi.single k 1) i
      map_add' := fun y₁ y₂ => by ext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a y => by ext k; simp [mul_assoc, Finset.mul_sum] }
  refine ⟨Ψ, fun y i => ?_⟩
  have hswap : ∑ k : κ, Ψ y k * R i k =
      ∑ j : ι, y j * (∑ k : κ, R i k * L (Pi.single k 1) j) := by
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hswap]
  have hinner : ∀ j : ι, ∑ k : κ, R i k * L (Pi.single k 1) j = if j = i then 1 else 0 := by
    intro j
    have hsum_single : ∑ k : κ, R i k • (Pi.single k (1 : ℝ) : κ → ℝ) = T (Pi.single i 1) := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single k]
      · simp only [Pi.single_eq_same, mul_one]
        rw [Finset.sum_eq_single i]
        · simp
        · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
        · intro hi'; exact False.elim (hi' (Finset.mem_univ i))
      · intro k' _ hk'; simp [Pi.single_eq_of_ne (Ne.symm hk')]
      · intro hk'; exact False.elim (hk' (Finset.mem_univ k))
    have hLval : L (T (Pi.single i 1)) = Pi.single i 1 := LinearMap.congr_fun hLT (Pi.single i 1)
    calc ∑ k : κ, R i k * L (Pi.single k 1) j
        = (∑ k : κ, R i k • L (Pi.single k 1)) j := by
          simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = L (∑ k : κ, R i k • (Pi.single k (1 : ℝ) : κ → ℝ)) j := by
          rw [map_sum]; simp [map_smul]
      _ = L (T (Pi.single i 1)) j := by rw [hsum_single]
      _ = (Pi.single i (1 : ℝ) : ι → ℝ) j := by rw [hLval]
      _ = if j = i then 1 else 0 := by
          by_cases hji : j = i
          · subst hji; simp
          · simp [Pi.single_eq_of_ne hji, hji]
  simp only [hinner]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-! ### Core Laminar Tight-Path Laman Completion Theorem -/

/-- Laminar version of Section 1: for `n ≥ 3` and a simple crossing relation `cross`, given any
laminar tree `(𝒯₀, len₀)` with nonnegative internal lengths whose distances are at most the
strict uncrossing costs `w`, and a tight set `F` whose path incidence vectors are linearly independent, there exists a plane Laman graph `H` containing `F`. -/
theorem laminar_tightPath_laman_completion
    {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {cross : Edge n → Edge n → Prop} (hcross : IsSimpleCrossingRel cross)
    {w : Edge n → ℝ} (hw : StrictUncrossing cross w)
    {𝒯₀ : Finset (Finset (Fin n))} (h𝒯₀ : IsLaminar 𝒯₀)
    {len₀ : Finset (Fin n) → ℝ} (hlen₀ : ∀ S ∈ 𝒯₀, 0 ≤ len₀ S)
    (hle₀ : ∀ e : Edge n, laminarDist 𝒯₀ len₀ e ≤ w e)
    (F : Finset (Edge n))
    (hTight₀ : ∀ e ∈ F, laminarDist 𝒯₀ len₀ e = w e)
    (hIndep₀ : LinearIndependent ℝ (fun e : F => fun s : allSplits 𝒯₀ => cutVec s.1 e.1)) :
    ∃ H : Finset (Edge n), F ⊆ H ∧ IsPlane cross H ∧ IsLamanGraph H := by
  classical
  -- Step 1: Strict uncrossing margin η > 0 so any w' within η of w still satisfies StrictUncrossing
  obtain ⟨η, hη_pos, hη_uncross⟩ : ∃ η : ℝ, 0 < η ∧
      ∀ w' : Edge n → ℝ, (∀ e, |w' e - w e| < η) → StrictUncrossing cross w' := by
    let pairs : Finset (Edge n × Edge n) := Finset.univ.filter fun p => cross p.1 p.2
    by_cases hne : pairs.Nonempty
    · let gap (p : Edge n × Edge n) : ℝ :=
        min ((w p.1 + w p.2) - (edgeCost w p.1.1.1 p.2.1.1 + edgeCost w p.1.1.2 p.2.1.2))
            ((w p.1 + w p.2) - (edgeCost w p.1.1.1 p.2.1.2 + edgeCost w p.1.1.2 p.2.1.1))
      let m := pairs.inf' hne gap
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff hne]
        intro p hp
        have hc := (Finset.mem_filter.mp hp).2
        have ⟨h1, h2⟩ := hw p.1 p.2 hc
        exact lt_min (by linarith) (by linarith)
      refine ⟨m / 4, by linarith, fun w' hw' e₁ e₂ hc => ?_⟩
      have hp : (e₁, e₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      have hgap : m ≤ gap (e₁, e₂) := Finset.inf'_le gap hp
      have hdiff_ev : ∀ a b : Fin n, |edgeCost w' a b - edgeCost w a b| < m / 4 := by
        intro a b; unfold edgeCost; split_ifs with h
        · exact hw' (mkEdge a b h)
        · simp; linarith
      have h1 := le_trans hgap (min_le_left _ _)
      have h2 := le_trans hgap (min_le_right _ _)
      have ha1 := abs_lt.mp (hw' e₁)
      have ha2 := abs_lt.mp (hw' e₂)
      have hb1 := abs_lt.mp (hdiff_ev e₁.1.1 e₂.1.1)
      have hb2 := abs_lt.mp (hdiff_ev e₁.1.2 e₂.1.2)
      have hc1 := abs_lt.mp (hdiff_ev e₁.1.1 e₂.1.2)
      have hc2 := abs_lt.mp (hdiff_ev e₁.1.2 e₂.1.1)
      exact ⟨by linarith, by linarith⟩
    · refine ⟨1, zero_lt_one, fun w' _ e₁ e₂ hc => False.elim (hne ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩)⟩

  -- Step 2: Perturb w to general-position w' retaining StrictUncrossing and a tight tree on F
  obtain ⟨Ψ, hΨ⟩ := exists_linear_right_inverse hIndep₀
  let K : ℝ := ((allSplits 𝒯₀).card : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let δ₀ : ℝ := η / (8 * K)
  have hδ₀_pos : 0 < δ₀ := by positivity
  let len₁ : Finset (Fin n) → ℝ := fun s => if s ∈ 𝒯₀ then len₀ s + δ₀ else len₀ s
  have hlen₁_diff : ∀ e : Edge n, |laminarDist 𝒯₀ len₁ e - laminarDist 𝒯₀ len₀ e| < η / 8 := by
    intro e
    have hsub : laminarDist 𝒯₀ len₁ e - laminarDist 𝒯₀ len₀ e =
        ∑ s ∈ allSplits 𝒯₀, (len₁ s - len₀ s) * cutVec s e := by
      simp only [laminarDist, ← Finset.sum_sub_distrib, sub_mul]
    rw [hsub]
    calc |∑ s ∈ allSplits 𝒯₀, (len₁ s - len₀ s) * cutVec s e|
        ≤ ∑ s ∈ allSplits 𝒯₀, |(len₁ s - len₀ s) * cutVec s e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ allSplits 𝒯₀, δ₀ := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul]
          have h1 : |len₁ s - len₀ s| ≤ δ₀ := by
            dsimp [len₁]; split_ifs
            · simp [abs_of_pos hδ₀_pos]
            · simp [le_of_lt hδ₀_pos]
          have h2 : |cutVec s e| ≤ 1 := by
            unfold cutVec; split_ifs <;> norm_num
          calc |len₁ s - len₀ s| * |cutVec s e| ≤ δ₀ * 1 :=
                mul_le_mul h1 h2 (abs_nonneg _) (le_of_lt hδ₀_pos)
            _ = δ₀ := mul_one δ₀
      _ = ((allSplits 𝒯₀).card : ℝ) * δ₀ := by simp
      _ < K * δ₀ := by
          apply mul_lt_mul_of_pos_right _ hδ₀_pos
          dsimp [K]; linarith
      _ = η / 8 := by dsimp [δ₀]; field_simp [ne_of_gt hK_pos]
  let C_Ψ : ℝ := 1 + ∑ s : allSplits 𝒯₀, ∑ e : F, |Ψ (Pi.single e 1) s|
  have hC_pos : 0 < C_Ψ := by
    have : 0 ≤ ∑ s : allSplits 𝒯₀, ∑ e : F, |Ψ (Pi.single e 1) s| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hΨ_bd : ∀ (y : F → ℝ) {r : ℝ}, 0 ≤ r → (∀ e : F, |y e| ≤ r) →
      ∀ s : allSplits 𝒯₀, |Ψ y s| ≤ C_Ψ * r := by
    intro y r hr0 hy s
    have hexp : y = ∑ e : F, y e • Pi.single e (1 : ℝ) := by
      ext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ he'; simp [Pi.single_eq_of_ne (Ne.symm he')]
      · intro hne; exact False.elim (hne (Finset.mem_univ e))
    have hΨy : Ψ y s = ∑ e : F, y e * Ψ (Pi.single e 1) s := by
      conv_lhs => rw [hexp, map_sum]
      simp [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hΨy]
    calc |∑ e : F, y e * Ψ (Pi.single e 1) s|
        ≤ ∑ e : F, |y e * Ψ (Pi.single e 1) s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ e : F, r * |Ψ (Pi.single e 1) s| := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hy e) (abs_nonneg _)
      _ = (∑ e : F, |Ψ (Pi.single e 1) s|) * r := by rw [← Finset.mul_sum, mul_comm]
      _ ≤ C_Ψ * r := by
          apply mul_le_mul_of_nonneg_right _ hr0
          have hsingle : ∑ e : F, |Ψ (Pi.single e 1) s| ≤
              ∑ s' : allSplits 𝒯₀, ∑ e : F, |Ψ (Pi.single e 1) s'| :=
            Finset.single_le_sum (f := fun s' : allSplits 𝒯₀ => ∑ e : F, |Ψ (Pi.single e 1) s'|)
              (fun s' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ s)
          have hC_def : C_Ψ = 1 + ∑ s' : allSplits 𝒯₀, ∑ e : F, |Ψ (Pi.single e 1) s'| := rfl
          linarith

  let r : ℝ := min (η / 8) (min (δ₀ / (2 * C_Ψ)) (η / (8 * K * C_Ψ)))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let w₀ : Edge n → ℝ := fun e => if e ∈ F then laminarDist 𝒯₀ len₁ e else w e + η / 2

  -- Finite collection of proper subspaces in cost space for non-surjective projections
  let allPairs := (Finset.univ : Finset (Finset (Finset (Fin n)) × Finset (Edge n))).filter fun p =>
    IsLaminar p.1 ∧ LinearMap.range (laminarProj p.1 p.2) ≠ ⊤
  let badCostSubspaces : Finset (Submodule ℝ (Edge n → ℝ)) :=
    allPairs.image fun p => (LinearMap.range (laminarProj p.1 p.2)).comap (edgeRestrict p.2)
  have hbadCost_proper : ∀ U ∈ badCostSubspaces, U ≠ ⊤ := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨⟨𝒯, I⟩, hp, rfl⟩
    have hns := (Finset.mem_filter.mp hp).2.2
    intro htop
    apply hns
    rw [Submodule.eq_top_iff']
    intro y
    -- Extend y : I → ℝ by 0 outside I
    let v : Edge n → ℝ := fun e => if he : e ∈ I then y ⟨e, he⟩ else 0
    have hv_in : v ∈ (LinearMap.range (laminarProj 𝒯 I)).comap (edgeRestrict I) := by
      rw [htop]; trivial
    have hrv : edgeRestrict I v = y := by
      ext ⟨e, he⟩; simp [edgeRestrict, v, he]
    rwa [Submodule.mem_comap, hrv] at hv_in

  obtain ⟨w', hw'_box, hw'_gen⟩ :=
    exists_in_box_avoiding_subspaces w₀ hr_pos badCostSubspaces hbadCost_proper

  -- Verify w' satisfies StrictUncrossing, general position, and admits feasible (𝒯₀, len₀')
  have hw'_strict : StrictUncrossing cross w' := by
    apply hη_uncross w'
    intro e
    have h1 := hw'_box e
    have hr1 : r ≤ η / 8 := min_le_left _ _
    dsimp [w₀] at h1
    split_ifs at h1 with heF
    · have h2 := hlen₁_diff e
      rw [hTight₀ e heF] at h2
      have htri : |w' e - w e| ≤ |w' e - laminarDist 𝒯₀ len₁ e| + |laminarDist 𝒯₀ len₁ e - w e| := by
        have : w' e - w e = (w' e - laminarDist 𝒯₀ len₁ e) + (laminarDist 𝒯₀ len₁ e - w e) := by ring
        rw [this]; exact abs_add_le _ _
      linarith
    · have htri : |w' e - w e| ≤ |w' e - (w e + η / 2)| + |η / 2| := by
        have : w' e - w e = (w' e - (w e + η / 2)) + η / 2 := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_of_pos (by linarith : 0 < η / 2)] at htri
      linarith

  have hw'_genpos : ∀ (𝒯 : Finset (Finset (Fin n))) (I : Finset (Edge n)),
      IsLaminar 𝒯 → edgeRestrict I w' ∈ LinearMap.range (laminarProj 𝒯 I) →
      LinearMap.range (laminarProj 𝒯 I) = ⊤ := by
    intro 𝒯 I h𝒯 hmem
    by_contra hns
    have hpin : (𝒯, I) ∈ allPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒯, hns⟩
    have hUin : (LinearMap.range (laminarProj 𝒯 I)).comap (edgeRestrict I) ∈ badCostSubspaces :=
      Finset.mem_image.mpr ⟨(𝒯, I), hpin, rfl⟩
    exact hw'_gen _ hUin (Submodule.mem_comap.mpr hmem)

  -- Construct feasible d₀' for w' on 𝒯₀
  let Δ : F → ℝ := fun e => w' e.1 - laminarDist 𝒯₀ len₁ e.1
  have hΔ_bd : ∀ e : F, |Δ e| ≤ r := by
    intro e
    have h := hw'_box e.1
    dsimp [w₀] at h; rw [if_pos e.2] at h
    exact le_of_lt h
  let len₀' : Finset (Fin n) → ℝ := fun s =>
    len₁ s + if hs : s ∈ allSplits 𝒯₀ then Ψ Δ ⟨s, hs⟩ else 0
  have hlen₀'_pos : ∀ S ∈ 𝒯₀, 0 ≤ len₀' S := by
    intro S hS
    have hSall : S ∈ allSplits 𝒯₀ := Finset.mem_union_right _ hS
    simp only [len₀', len₁, if_pos hS, dif_pos hSall]
    have hbd := hΨ_bd Δ (le_of_lt hr_pos) hΔ_bd ⟨S, hSall⟩
    have hr2 : r ≤ δ₀ / (2 * C_Ψ) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hC_r : C_Ψ * r ≤ δ₀ / 2 := by
      calc C_Ψ * r ≤ C_Ψ * (δ₀ / (2 * C_Ψ)) := mul_le_mul_of_nonneg_left hr2 (le_of_lt hC_pos)
        _ = δ₀ / 2 := by field_simp [ne_of_gt hC_pos]
    have hab := (abs_le.mp hbd).1
    have h0 := hlen₀ S hS
    linarith
  let d₀' : Edge n → ℝ := laminarDist 𝒯₀ len₀'
  have hd₀'_expand : ∀ e : Edge n,
      d₀' e = laminarDist 𝒯₀ len₁ e + ∑ s : allSplits 𝒯₀, Ψ Δ s * cutVec s.1 e := by
    intro e
    simp only [d₀', laminarDist, len₀']
    rw [Finset.sum_congr rfl (fun s _ => add_mul _ _ _), Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_coe_sort (allSplits 𝒯₀)
      (fun s => (if hs : s ∈ allSplits 𝒯₀ then Ψ Δ ⟨s, hs⟩ else 0) * cutVec s e)]
    exact Finset.sum_congr rfl fun s _ => by rw [dif_pos s.2]
  have hd₀'_tight : ∀ e ∈ F, d₀' e = w' e := by
    intro e he
    rw [hd₀'_expand e, hΨ Δ ⟨e, he⟩]
    dsimp [Δ]; ring
  have hd₀'_le : ∀ e : Edge n, d₀' e ≤ w' e := by
    intro e
    by_cases heF : e ∈ F
    · exact le_of_eq (hd₀'_tight e heF)
    · have hdiff : |d₀' e - laminarDist 𝒯₀ len₁ e| ≤ η / 8 := by
        have hsub : d₀' e - laminarDist 𝒯₀ len₁ e =
            ∑ s : allSplits 𝒯₀, Ψ Δ s * cutVec s.1 e := by
          rw [hd₀'_expand e]; ring
        rw [hsub]
        have hr3 : r ≤ η / (8 * K * C_Ψ) := le_trans (min_le_right _ _) (min_le_right _ _)
        calc |∑ s : allSplits 𝒯₀, Ψ Δ s * cutVec s.1 e|
            ≤ ∑ s : allSplits 𝒯₀, |Ψ Δ s * cutVec s.1 e| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _s : allSplits 𝒯₀, C_Ψ * r := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul]
              have h1 := hΨ_bd Δ (le_of_lt hr_pos) hΔ_bd s
              have h2 : |cutVec s.1 e| ≤ 1 := by unfold cutVec; split_ifs <;> norm_num
              calc |Ψ Δ s| * |cutVec s.1 e| ≤ (C_Ψ * r) * 1 :=
                    mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (le_of_lt hC_pos) (le_of_lt hr_pos))
                _ = C_Ψ * r := mul_one _
          _ = ((allSplits 𝒯₀).card : ℝ) * (C_Ψ * r) := by simp
          _ ≤ K * (C_Ψ * r) := by
              apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_of_lt hC_pos) (le_of_lt hr_pos))
              dsimp [K]; linarith
          _ ≤ K * (C_Ψ * (η / (8 * K * C_Ψ))) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt hK_pos)
              exact mul_le_mul_of_nonneg_left hr3 (le_of_lt hC_pos)
          _ = η / 8 := by field_simp [ne_of_gt hK_pos, ne_of_gt hC_pos]
      have h1 := (abs_le.mp hdiff).2
      have h2 := (abs_lt.mp (hlen₁_diff e)).2
      have hw'e : |w' e - (w e + η / 2)| < r := by
        have h := hw'_box e; dsimp [w₀] at h; rwa [if_neg heF] at h
      have h3 := (abs_lt.mp hw'e).1
      have hr1 : r ≤ η / 8 := min_le_left _ _
      have hle := hle₀ e
      linarith

  -- Step 3: Choose a generic strictly positive vector c avoiding finitely many orthogonal complements
  let orth (v : Edge n → ℝ) : Submodule ℝ (Edge n → ℝ) :=
    LinearMap.ker
      ({ toFun := fun c => ∑ e : Edge n, c e * v e
         map_add' := fun c₁ c₂ => by simp [add_mul, Finset.sum_add_distrib]
         map_smul' := fun a c => by
           simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
        : (Edge n → ℝ) →ₗ[ℝ] ℝ)
  have horth_proper : ∀ v : Edge n → ℝ, v ≠ 0 → orth v ≠ ⊤ := by
    intro v hv htop
    have hvin : v ∈ orth v := by rw [htop]; trivial
    have hsum0 : ∑ e : Edge n, v e * v e = 0 := hvin
    have hall0 : ∀ e : Edge n, v e * v e = 0 := fun e =>
      (Finset.sum_eq_zero_iff_of_nonneg fun e' _ => mul_self_nonneg (v e')).mp hsum0 e (Finset.mem_univ e)
    apply hv; ext e; exact mul_self_eq_zero.mp (hall0 e)
  -- (a) One nonzero kernel direction per (𝒯, I) with ker (laminarProj 𝒯 I) ≠ ⊥
  let kerPairs := (Finset.univ : Finset (Finset (Finset (Fin n)) × Finset (Edge n))).filter fun p =>
    IsLaminar p.1 ∧ LinearMap.ker (laminarProj p.1 p.2) ≠ ⊥
  let kerDir (p : Finset (Finset (Fin n)) × Finset (Edge n)) : Edge n → ℝ :=
    if h : LinearMap.ker (laminarProj p.1 p.2) ≠ ⊥ then
      (Submodule.exists_mem_ne_zero_of_ne_bot h).choose.1
    else 0
  have hkerDir_spec : ∀ (𝒯 : Finset (Finset (Fin n))) (I : Finset (Edge n)),
      IsLaminar 𝒯 → LinearMap.ker (laminarProj 𝒯 I) ≠ ⊥ →
      kerDir (𝒯, I) ∈ laminarSpace 𝒯 ∧
      edgeRestrict I (kerDir (𝒯, I)) = 0 ∧
      kerDir (𝒯, I) ≠ 0 := by
    intro 𝒯 I _ hne
    simp only [kerDir, dif_pos hne]
    let x := (Submodule.exists_mem_ne_zero_of_ne_bot hne).choose
    have hx := (Submodule.exists_mem_ne_zero_of_ne_bot hne).choose_spec
    refine ⟨x.2, hx.1, fun h0 => hx.2 (Subtype.ext h0)⟩
  -- (b) Split direction h_{𝒯, I, S} = cutVec S - P_{𝒯, I}(cutVec S) for bijective laminarProj 𝒯 I
  let splitProj (𝒯 : Finset (Finset (Fin n))) (I : Finset (Edge n))
      (hbij : Function.Bijective (laminarProj 𝒯 I)) : (Edge n → ℝ) →ₗ[ℝ] (Edge n → ℝ) :=
    (laminarSpace 𝒯).subtype.comp
      ((LinearEquiv.ofBijective (laminarProj 𝒯 I) hbij).symm.toLinearMap.comp (edgeRestrict I))
  have hsplitProj_mem : ∀ 𝒯 I hbij u, splitProj 𝒯 I hbij u ∈ laminarSpace 𝒯 :=
    fun 𝒯 I hbij u => ((LinearEquiv.ofBijective (laminarProj 𝒯 I) hbij).symm (edgeRestrict I u)).2
  have hsplitProj_restrict : ∀ 𝒯 I hbij u, edgeRestrict I (splitProj 𝒯 I hbij u) = edgeRestrict I u := by
    intro 𝒯 I hbij u
    change laminarProj 𝒯 I ((LinearEquiv.ofBijective (laminarProj 𝒯 I) hbij).symm (edgeRestrict I u)) = _
    exact (LinearEquiv.ofBijective (laminarProj 𝒯 I) hbij).apply_symm_apply (edgeRestrict I u)
  have hsplitProj_self : ∀ 𝒯 I hbij u, u ∈ laminarSpace 𝒯 → splitProj 𝒯 I hbij u = u := by
    intro 𝒯 I hbij u hu
    have h1 : laminarProj 𝒯 I ⟨splitProj 𝒯 I hbij u, hsplitProj_mem 𝒯 I hbij u⟩ =
        laminarProj 𝒯 I ⟨u, hu⟩ := hsplitProj_restrict 𝒯 I hbij u
    exact congrArg Subtype.val (hbij.1 h1)
  let splitTriples :=
    (Finset.univ : Finset (Finset (Finset (Fin n)) × Finset (Edge n) × Finset (Fin n))).filter fun t =>
      IsLaminar t.1 ∧ Function.Bijective (laminarProj t.1 t.2.1) ∧
      t.2.2 ∉ allSplits t.1 ∧ IsLaminar (insert t.2.2 t.1)
  let splitDir (t : Finset (Finset (Fin n)) × Finset (Edge n) × Finset (Fin n)) : Edge n → ℝ :=
    if h : Function.Bijective (laminarProj t.1 t.2.1) then
      cutVec t.2.2 - splitProj t.1 t.2.1 h (cutVec t.2.2)
    else 0
  have hsplitDir_ne : ∀ t ∈ splitTriples, splitDir t ≠ 0 := by
    intro ⟨𝒯, I, S⟩ ht
    rcases Finset.mem_filter.mp ht with ⟨_, _, hbij, hSnot, hlam_ins⟩
    simp only [splitDir, dif_pos hbij]
    intro h0
    have hmem : cutVec S ∈ laminarSpace 𝒯 := by
      have : cutVec S = splitProj 𝒯 I hbij (cutVec S) := sub_eq_zero.mp h0
      rw [this]; exact hsplitProj_mem 𝒯 I hbij (cutVec S)
    -- Contradicts cutVec_linearIndependent on insert S 𝒯!
    obtain ⟨coord, hdual, _, hcd⟩ := laminarSpace_exists_coords hn hlam_ins
    have hSall_ins : S ∈ allSplits (insert S 𝒯) :=
      Finset.mem_union_right _ (Finset.mem_insert_self S 𝒯)
    have hall_sub : allSplits 𝒯 ⊆ allSplits (insert S 𝒯) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hp | hi
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem hi)
    have hcoord_zero : ∀ d ∈ laminarSpace 𝒯, coord S d = 0 := by
      intro d hd
      refine Submodule.span_induction (p := fun x _ => coord S x = 0) ?_ ?_ ?_ ?_ hd
      · rintro _ ⟨s, hs, rfl⟩
        rw [hdual S hSall_ins s (hall_sub hs), if_neg (fun (h : s = S) => hSnot (h ▸ hs))]
      · exact map_zero _
      · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
      · intro a x _ hx; rw [map_smul, hx, smul_zero]
    have h0' := hcoord_zero (cutVec S) hmem
    rw [hdual S hSall_ins S hSall_ins, if_pos rfl] at h0'
    norm_num at h0'

  let badObjSubspaces : Finset (Submodule ℝ (Edge n → ℝ)) :=
    (kerPairs.image fun p => orth (kerDir p)) ∪
    (splitTriples.image fun t => orth (splitDir t))
  have hbadObj_proper : ∀ U ∈ badObjSubspaces, U ≠ ⊤ := by
    intro U hU
    rcases Finset.mem_union.mp hU with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨⟨𝒯, I⟩, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨_, h𝒯, hne⟩
      exact horth_proper _ (hkerDir_spec 𝒯 I h𝒯 hne).2.2
    · rcases Finset.mem_image.mp h2 with ⟨t, ht, rfl⟩
      exact horth_proper _ (hsplitDir_ne t ht)

  obtain ⟨c, hc_box, hc_gen⟩ :=
    exists_in_box_avoiding_subspaces (fun _ : Edge n => (1 : ℝ)) (by norm_num : (0 : ℝ) < 1 / 2)
      badObjSubspaces hbadObj_proper
  have hc_pos : ∀ e : Edge n, 0 < c e := fun e => by
    have := (abs_lt.mp (hc_box e)).1; linarith
  let obj : (Edge n → ℝ) → ℝ := fun d => ∑ e : Edge n, c e * d e
  have hobj_cont : Continuous obj :=
    continuous_finset_sum Finset.univ fun e _ => continuous_const.mul (continuous_apply e)

  -- Step 4: Maximize `obj d` over all laminar topologies 𝒯 and feasible d ∈ Feas 𝒯
  let Feas (𝒯 : Finset (Finset (Fin n))) : Set (Edge n → ℝ) :=
    { d | (∀ e, d e ≤ w' e) ∧ (∀ e ∈ F, d e = w' e) ∧
      ∃ len : Finset (Fin n) → ℝ, (∀ S ∈ 𝒯, 0 ≤ len S) ∧ laminarDist 𝒯 len = d }
  let Upper (𝒯 : Finset (Finset (Fin n))) : Set (Edge n → ℝ) :=
    Feas 𝒯 ∩ { d | obj d₀' ≤ obj d }

  have hUpper_compact : ∀ 𝒯 : Finset (Finset (Fin n)), IsLaminar 𝒯 → IsCompact (Upper 𝒯) := by
    intro 𝒯 h𝒯
    obtain ⟨coord, _, hrecon, hcd⟩ := laminarSpace_exists_coords hn h𝒯
    -- Characterize Feas 𝒯 as closed intersection
    have hFeas_eq : Feas 𝒯 =
        (laminarSpace 𝒯 : Set (Edge n → ℝ)) ∩
        (⋂ S ∈ 𝒯, { d | 0 ≤ coord S d }) ∩
        (⋂ e : Edge n, { d | d e ≤ w' e }) ∩
        (⋂ e ∈ F, { d | d e = w' e }) := by
      ext d
      simp only [Feas, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe]
      constructor
      · rintro ⟨hle, hF, len, hlen, rfl⟩
        refine ⟨⟨⟨laminarDist_mem_laminarSpace 𝒯 len, fun S hS => ?_⟩, hle⟩, hF⟩
        rw [hcd len S (Finset.mem_union_right _ hS)]
        exact hlen S hS
      · rintro ⟨⟨⟨hd_mem, hcoord_nn⟩, hle⟩, hF⟩
        exact ⟨hle, hF, fun s => coord s d, hcoord_nn, hrecon d hd_mem⟩
    have hFeas_closed : IsClosed (Feas 𝒯) := by
      rw [hFeas_eq]
      refine (((laminarSpace 𝒯).closed_of_finiteDimensional.inter ?_).inter ?_).inter ?_
      · refine isClosed_biInter fun S _ =>
          isClosed_le continuous_const (coord S).continuous_of_finiteDimensional
      · refine isClosed_iInter fun e => isClosed_le (continuous_apply e) continuous_const
      · refine isClosed_biInter fun e _ => isClosed_eq (continuous_apply e) continuous_const
    have hUpper_closed : IsClosed (Upper 𝒯) :=
      hFeas_closed.inter (isClosed_le continuous_const hobj_cont)
    -- Bound every coordinate from below on Upper 𝒯
    let L : Edge n → ℝ := fun e₀ =>
      (obj d₀' - ∑ e ∈ Finset.univ.erase e₀, c e * w' e) / c e₀
    have hbox_sub : Upper 𝒯 ⊆ Set.univ.pi fun e => Set.Icc (L e) (w' e) := by
      intro d ⟨hdF, hobj_ge⟩ e₀ _
      refine ⟨?_, hdF.1 e₀⟩
      have hrest : ∑ e ∈ Finset.univ.erase e₀, c e * d e ≤
          ∑ e ∈ Finset.univ.erase e₀, c e * w' e :=
        Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hdF.1 e) (le_of_lt (hc_pos e))
      have hsplit : obj d = c e₀ * d e₀ + ∑ e ∈ Finset.univ.erase e₀, c e * d e := by
        dsimp [obj]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀)]
      have hge : obj d₀' ≤ obj d := hobj_ge
      have hmul : obj d₀' - ∑ e ∈ Finset.univ.erase e₀, c e * w' e ≤ c e₀ * d e₀ := by linarith
      exact (div_le_iff₀' (hc_pos e₀)).mpr hmul
    exact (isCompact_univ_pi fun e => isCompact_Icc).of_isClosed_subset hUpper_closed hbox_sub

  -- Maximize over the finite nonempty set of laminar 𝒯 with nonempty Upper 𝒯
  let validTops : Finset (Finset (Finset (Fin n))) :=
    Finset.univ.filter fun 𝒯 => IsLaminar 𝒯 ∧ (Upper 𝒯).Nonempty
  have h𝒯₀_valid : 𝒯₀ ∈ validTops := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒯₀, d₀', ?_, show obj d₀' ≤ obj d₀' from le_refl _⟩
    exact ⟨hd₀'_le, hd₀'_tight, len₀', hlen₀'_pos, rfl⟩
  let maxFor (𝒯 : Finset (Finset (Fin n))) : Edge n → ℝ :=
    if h : IsLaminar 𝒯 ∧ (Upper 𝒯).Nonempty then
      ((hUpper_compact 𝒯 h.1).exists_isMaxOn h.2 hobj_cont.continuousOn).choose
    else d₀'
  have hmaxFor_spec : ∀ 𝒯 ∈ validTops,
      maxFor 𝒯 ∈ Upper 𝒯 ∧ IsMaxOn obj (Upper 𝒯) (maxFor 𝒯) := by
    intro 𝒯 h𝒯
    have h : IsLaminar 𝒯 ∧ (Upper 𝒯).Nonempty := (Finset.mem_filter.mp h𝒯).2
    simpa [maxFor, dif_pos h] using
      ((hUpper_compact 𝒯 h.1).exists_isMaxOn h.2 hobj_cont.continuousOn).choose_spec
  obtain ⟨𝒯_max, h𝒯_max_valid, h𝒯_max_opt⟩ :=
    Finset.exists_max_image validTops (fun 𝒯 => obj (maxFor 𝒯)) ⟨𝒯₀, h𝒯₀_valid⟩
  let d_star : Edge n → ℝ := maxFor 𝒯_max
  have h𝒯_max_lam : IsLaminar 𝒯_max := (Finset.mem_filter.mp h𝒯_max_valid).2.1
  have hd_star_upper : d_star ∈ Upper 𝒯_max := (hmaxFor_spec 𝒯_max h𝒯_max_valid).1
  have hd_star_global : ∀ 𝒯 : Finset (Finset (Fin n)), IsLaminar 𝒯 →
      ∀ d ∈ Feas 𝒯, obj d ≤ obj d_star := by
    intro 𝒯 h𝒯 d hd
    by_cases hge : obj d₀' ≤ obj d
    · have h𝒯v : 𝒯 ∈ validTops := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒯, d, hd, hge⟩
      have hle1 : obj d ≤ obj (maxFor 𝒯) := (hmaxFor_spec 𝒯 h𝒯v).2 ⟨hd, hge⟩
      have hle2 : obj (maxFor 𝒯) ≤ obj d_star := h𝒯_max_opt 𝒯 h𝒯v
      exact le_trans hle1 hle2
    · exact le_trans (le_of_not_ge hge) hd_star_upper.2

  -- Step 5: Contract all zero internal edges of 𝒯_max
  obtain ⟨len_max, hlen_max_nn, hd_star_eq⟩ := hd_star_upper.1.2.2
  let 𝒯 : Finset (Finset (Fin n)) := 𝒯_max.filter fun S => 0 < len_max S
  have h𝒯_sub : 𝒯 ⊆ 𝒯_max := Finset.filter_subset _ _
  have h𝒯_lam : IsLaminar 𝒯 :=
    ⟨fun S hS => h𝒯_max_lam.1 S (h𝒯_sub hS),
     fun A hA B hB => h𝒯_max_lam.2 A (h𝒯_sub hA) B (h𝒯_sub hB)⟩
  have hlen_pos : ∀ S ∈ 𝒯, 0 < len_max S := fun S hS => (Finset.mem_filter.mp hS).2
  have hd_star_𝒯 : laminarDist 𝒯 len_max = d_star := by
    rw [← hd_star_eq]
    ext e
    simp only [laminarDist, allSplits,
      Finset.sum_union (disjoint_pendantSplits_internal h𝒯_lam),
      Finset.sum_union (disjoint_pendantSplits_internal h𝒯_max_lam)]
    congr 1
    refine Finset.sum_subset h𝒯_sub fun S hS hSnot => ?_
    have hnn := hlen_max_nn S hS
    have hnotpos : ¬ 0 < len_max S := fun hp => hSnot (Finset.mem_filter.mpr ⟨hS, hp⟩)
    have h0 : len_max S = 0 := le_antisymm (not_lt.mp hnotpos) hnn
    rw [h0, zero_mul]

  -- Step 6: Tight set I of d_star
  let I : Finset (Edge n) := Finset.univ.filter fun e => d_star e = w' e
  have hFI : F ⊆ I := fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_star_upper.1.2.1 e he⟩
  have hI_plane : IsPlane cross I :=
    laminar_tight_isPlane hcross hw'_strict h𝒯_lam (fun S hS => le_of_lt (hlen_pos S hS))
      (fun e => hd_star_𝒯.symm ▸ hd_star_upper.1.1 e)
      (fun e he => hd_star_𝒯.symm ▸ (Finset.mem_filter.mp he).2)

  -- Surjectivity of laminarProj 𝒯 I from general position of w'
  have hproj_surj : LinearMap.range (laminarProj 𝒯 I) = ⊤ := by
    apply hw'_genpos 𝒯 I h𝒯_lam
    refine ⟨⟨d_star, hd_star_𝒯 ▸ laminarDist_mem_laminarSpace 𝒯 len_max⟩, ?_⟩
    ext ⟨e, he⟩
    exact (Finset.mem_filter.mp he).2

  -- Injectivity of laminarProj 𝒯 I from genericity of c + optimality of d_star
  obtain ⟨coord, _, hrecon, hcd⟩ := laminarSpace_exists_coords hn h𝒯_lam
  have hproj_inj : LinearMap.ker (laminarProj 𝒯 I) = ⊥ := by
    by_contra hne
    have hpin : (𝒯, I) ∈ kerPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒯_lam, hne⟩
    have hUin : orth (kerDir (𝒯, I)) ∈ badObjSubspaces :=
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(𝒯, I), hpin, rfl⟩)
    have hobj_ne : obj (kerDir (𝒯, I)) ≠ 0 := fun h0 => hc_gen _ hUin h0
    have ⟨hv_mem, hv_I, _⟩ := hkerDir_spec 𝒯 I h𝒯_lam hne
    -- Pick v = ± kerDir with obj v > 0
    obtain ⟨v, hv_space, hv_rest, hv_obj_pos⟩ :
        ∃ v : Edge n → ℝ, v ∈ laminarSpace 𝒯 ∧ edgeRestrict I v = 0 ∧ 0 < obj v := by
      rcases lt_or_gt_of_ne hobj_ne with hlt | hgt
      · refine ⟨-kerDir (𝒯, I), (laminarSpace 𝒯).neg_mem hv_mem, by rw [map_neg, hv_I, neg_zero], ?_⟩
        have : obj (-kerDir (𝒯, I)) = -obj (kerDir (𝒯, I)) := by
          simp [obj, Finset.sum_neg_distrib]
        linarith
      · exact ⟨kerDir (𝒯, I), hv_mem, hv_I, hgt⟩
    -- Find small ε > 0 so d_star + ε • v ∈ Feas 𝒯
    obtain ⟨ε, hε_pos, hε_len, hε_slack⟩ : ∃ ε : ℝ, 0 < ε ∧
        (∀ S ∈ 𝒯, 0 ≤ len_max S + ε * coord S v) ∧
        (∀ e : Edge n, e ∉ I → d_star e + ε * v e ≤ w' e) := by
      let B : Finset ℝ :=
        insert 1 ((𝒯.image fun S => len_max S / (|coord S v| + 1)) ∪
          ((Finset.univ \ I).image fun e => (w' e - d_star e) / (|v e| + 1)))
      have hBne : B.Nonempty := Finset.insert_nonempty _ _
      let ε := B.inf' hBne id
      have hε_pos : 0 < ε := by
        rw [Finset.lt_inf'_iff hBne]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact zero_lt_one
        · rcases Finset.mem_union.mp hx' with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨S, hS, rfl⟩
            exact div_pos (hlen_pos S hS) (by positivity)
          · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
            have henotI : e ∉ I := (Finset.mem_sdiff.mp he).2
            have hlt : d_star e < w' e :=
              lt_of_le_of_ne (hd_star_upper.1.1 e) (fun h => henotI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
            exact div_pos (by linarith) (by positivity)
      refine ⟨ε, hε_pos, fun S hS => ?_, fun e henotI => ?_⟩
      · have hle : ε ≤ len_max S / (|coord S v| + 1) :=
          Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)))
        have hmul : ε * (|coord S v| + 1) ≤ len_max S :=
          (le_div_iff₀ (by positivity)).mp hle
        have h1 : -(ε * |coord S v|) ≤ ε * coord S v := by
          have := neg_abs_le (coord S v); nlinarith
        nlinarith
      · have he : e ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, henotI⟩
        have hle : ε ≤ (w' e - d_star e) / (|v e| + 1) :=
          Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)))
        have hmul : ε * (|v e| + 1) ≤ w' e - d_star e :=
          (le_div_iff₀ (by positivity)).mp hle
        have h1 : ε * v e ≤ ε * |v e| :=
          mul_le_mul_of_nonneg_left (le_abs_self (v e)) (le_of_lt hε_pos)
        nlinarith
    have hfeas : d_star + ε • v ∈ Feas 𝒯 := by
      refine ⟨?_, ?_, fun s => len_max s + ε * coord s v, hε_len, ?_⟩
      · intro e
        by_cases heI : e ∈ I
        · have hve0 : v e = 0 := congrFun hv_rest ⟨e, heI⟩
          have hde : d_star e = w' e := (Finset.mem_filter.mp heI).2
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hve0, hde]
        · exact hε_slack e heI
      · intro e heF
        have heI : e ∈ I := hFI heF
        have hve0 : v e = 0 := congrFun hv_rest ⟨e, heI⟩
        have hde : d_star e = w' e := (Finset.mem_filter.mp heI).2
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hve0, hde]
      · ext e
        have hv_eq := congrFun (hrecon v hv_space) e
        have hd_eq := congrFun hd_star_𝒯 e
        simp only [laminarDist] at hd_eq hv_eq
        simp only [laminarDist, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        rw [hd_eq, hv_eq]; rfl
    have hopt := hd_star_global 𝒯 h𝒯_lam (d_star + ε • v) hfeas
    have hinc : obj (d_star + ε • v) = obj d_star + ε * obj v := by
      simp only [obj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun e _ => by ring
    nlinarith

  have hproj_bij : Function.Bijective (laminarProj 𝒯 I) :=
    ⟨LinearMap.ker_eq_bot.mp hproj_inj, LinearMap.range_eq_top.mp hproj_surj⟩

  -- Step 7: Trivalence (𝒯.card = n - 3) via balanced degree-r splitting
  have h𝒯_card : 𝒯.card = n - 3 := by
    have hle := laminar_card_le hn h𝒯_lam
    by_contra hne
    have hlt : 𝒯.card < n - 3 := lt_of_le_of_ne hle hne
    obtain ⟨r_deg, hr4, pairSplit, hps_props, hsum_in_L⟩ :=
      exists_balanced_splits_of_nonmaximal hn h𝒯_lam hlt
    let P := splitProj 𝒯 I hproj_bij
    let hdir (i j : Fin r_deg) : Edge n → ℝ := cutVec (pairSplit i j) - P (cutVec (pairSplit i j))
    -- Sum of hdir over i < j is 0!
    have hsum_zero :
        ∑ i : Fin r_deg, ∑ j ∈ Finset.univ.filter (fun j => i < j), hdir i j = 0 := by
      have h1 : (∑ i : Fin r_deg, ∑ j ∈ Finset.univ.filter (fun j => i < j), hdir i j) =
          (∑ i : Fin r_deg, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (pairSplit i j)) -
          P (∑ i : Fin r_deg, ∑ j ∈ Finset.univ.filter (fun j => i < j), cutVec (pairSplit i j)) := by
        simp only [hdir, map_sum, Finset.sum_sub_distrib]
      rw [h1, hsplitProj_self 𝒯 I hproj_bij _ hsum_in_L, sub_self]
    -- Sum of obj (hdir i j) over i < j is 0!
    have hsum_obj_zero :
        ∑ i : Fin r_deg, ∑ j ∈ Finset.univ.filter (fun j => i < j), obj (hdir i j) = 0 := by
      have hlin : ∑ i : Fin r_deg, ∑ j ∈ Finset.univ.filter (fun j => i < j), obj (hdir i j) =
          obj (∑ i : Fin r_deg, ∑ j ∈ Finset.univ.filter (fun j => i < j), hdir i j) := by
        symm
        simp only [obj, Finset.sum_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [hlin, hsum_zero]; simp [obj]
    -- Every i < j has obj (hdir i j) ≠ 0 by genericity of c!
    have hne_zero : ∀ i j : Fin r_deg, i < j → obj (hdir i j) ≠ 0 := by
      intro i j hij
      have ⟨_, hnotmem, hlam_ins⟩ := hps_props i j hij
      have ht_in : (𝒯, I, pairSplit i j) ∈ splitTriples :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h𝒯_lam, hproj_bij, hnotmem, hlam_ins⟩
      have hUin : orth (splitDir (𝒯, I, pairSplit i j)) ∈ badObjSubspaces :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ht_in, rfl⟩)
      intro h0
      apply hc_gen _ hUin
      change obj (splitDir (𝒯, I, pairSplit i j)) = 0
      simpa [splitDir, dif_pos hproj_bij, hdir, P] using h0
    -- Since r_deg ≥ 4, pair (0, 1) exists; since sum = 0 and all terms ≠ 0, some pair has obj > 0!
    have hex_pos : ∃ i j : Fin r_deg, i < j ∧ 0 < obj (hdir i j) := by
      by_contra hall
      push Not at hall
      have hneg : ∀ i : Fin r_deg, ∀ j ∈ Finset.univ.filter (fun j => i < j), obj (hdir i j) ≤ 0 :=
        fun i j hj => hall i j (Finset.mem_filter.mp hj).2
      have hi0 : (⟨0, by omega⟩ : Fin r_deg) < ⟨1, by omega⟩ := Fin.lt_def.mpr Nat.zero_lt_one
      have hstrict : obj (hdir ⟨0, by omega⟩ ⟨1, by omega⟩) < 0 :=
        lt_of_le_of_ne (hall _ _ hi0) (hne_zero _ _ hi0)
      have hsum_neg :
          ∑ i : Fin r_deg, ∑ j ∈ Finset.univ.filter (fun j => i < j), obj (hdir i j) < 0 := by
        simpa using Finset.sum_lt_sum (fun i _ => Finset.sum_nonpos (hneg i))
          ⟨⟨0, by omega⟩, Finset.mem_univ _,
            by simpa using (Finset.sum_lt_sum (fun j hj => hneg _ j hj)
              ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩, hstrict⟩)⟩
      linarith
    obtain ⟨i₀, j₀, hij₀, hpos⟩ := hex_pos
    let S_new := pairSplit i₀ j₀
    have ⟨_, hSnot, hlam_ins⟩ := hps_props i₀ j₀ hij₀
    let h := hdir i₀ j₀
    let p_vec := P (cutVec S_new)
    have hp_mem : p_vec ∈ laminarSpace 𝒯 := hsplitProj_mem 𝒯 I hproj_bij (cutVec S_new)
    have hh_I : edgeRestrict I h = 0 := by
      dsimp [h, hdir, P]; rw [map_sub, hsplitProj_restrict, sub_self]
    -- Small positive step d_star + ε • h ∈ Feas (insert S_new 𝒯) improves obj!
    obtain ⟨ε, hε_pos, hε_len, hε_slack⟩ : ∃ ε : ℝ, 0 < ε ∧
        (∀ S ∈ 𝒯, 0 ≤ len_max S - ε * coord S p_vec) ∧
        (∀ e : Edge n, e ∉ I → d_star e + ε * h e ≤ w' e) := by
      let B : Finset ℝ :=
        insert 1 ((𝒯.image fun S => len_max S / (|coord S p_vec| + 1)) ∪
          ((Finset.univ \ I).image fun e => (w' e - d_star e) / (|h e| + 1)))
      have hBne : B.Nonempty := Finset.insert_nonempty _ _
      let ε := B.inf' hBne id
      have hε_pos : 0 < ε := by
        rw [Finset.lt_inf'_iff hBne]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact zero_lt_one
        · rcases Finset.mem_union.mp hx' with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨S, hS, rfl⟩
            exact div_pos (hlen_pos S hS) (by positivity)
          · rcases Finset.mem_image.mp h2 with ⟨e, he, rfl⟩
            have henotI : e ∉ I := (Finset.mem_sdiff.mp he).2
            have hlt : d_star e < w' e :=
              lt_of_le_of_ne (hd_star_upper.1.1 e) (fun heq => henotI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
            exact div_pos (by linarith) (by positivity)
      refine ⟨ε, hε_pos, fun S hS => ?_, fun e henotI => ?_⟩
      · have hle : ε ≤ len_max S / (|coord S p_vec| + 1) :=
          Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)))
        have hmul : ε * (|coord S p_vec| + 1) ≤ len_max S :=
          (le_div_iff₀ (by positivity)).mp hle
        have h1 : ε * coord S p_vec ≤ ε * |coord S p_vec| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε_pos)
        nlinarith
      · have he : e ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, henotI⟩
        have hle : ε ≤ (w' e - d_star e) / (|h e| + 1) :=
          Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)))
        have hmul : ε * (|h e| + 1) ≤ w' e - d_star e :=
          (le_div_iff₀ (by positivity)).mp hle
        have h1 : ε * h e ≤ ε * |h e| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hε_pos)
        nlinarith
    let len_new : Finset (Fin n) → ℝ := fun s =>
      if s = S_new then ε else len_max s - ε * coord s p_vec
    have hSnot' : S_new ∉ allSplits 𝒯 := hSnot
    have hfeas_new : d_star + ε • h ∈ Feas (insert S_new 𝒯) := by
      refine ⟨?_, ?_, len_new, ?_, ?_⟩
      · intro e
        by_cases heI : e ∈ I
        · have hhe0 : h e = 0 := congrFun hh_I ⟨e, heI⟩
          have hde : d_star e = w' e := (Finset.mem_filter.mp heI).2
          simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hhe0, hde]
        · exact hε_slack e heI
      · intro e heF
        have heI : e ∈ I := hFI heF
        have hhe0 : h e = 0 := congrFun hh_I ⟨e, heI⟩
        have hde : d_star e = w' e := (Finset.mem_filter.mp heI).2
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hhe0, hde]
      · intro S hS
        rcases Finset.mem_insert.mp hS with rfl | hST
        · simp [len_new, le_of_lt hε_pos]
        · have hneS : S ≠ S_new := fun heq => hSnot' (Finset.mem_union_right _ (heq ▸ hST))
          simp [len_new, hneS, hε_len S hST]
      · ext e
        have hall_eq : allSplits (insert S_new 𝒯) = insert S_new (allSplits 𝒯) := by
          ext s; simp [allSplits, or_left_comm]
        rw [laminarDist, hall_eq, Finset.sum_insert hSnot']
        have hhead : len_new S_new * cutVec S_new e = ε * cutVec S_new e := by simp [len_new]
        have htail : ∑ s ∈ allSplits 𝒯, len_new s * cutVec s e =
            d_star e - ε * p_vec e := by
          have h1 : ∀ s ∈ allSplits 𝒯,
              len_new s * cutVec s e = len_max s * cutVec s e - ε * (coord s p_vec * cutVec s e) := by
            intro s hs
            have hneS : s ≠ S_new := fun heq => hSnot' (heq ▸ hs)
            simp [len_new, hneS]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hd_eq := congrFun hd_star_𝒯 e
          have hp_eq := congrFun (hrecon p_vec hp_mem) e
          simp only [laminarDist] at hd_eq hp_eq
          rw [hd_eq, hp_eq]
        rw [hhead, htail]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, hdir, Pi.sub_apply, p_vec, S_new, P]
        ring
    have hopt := hd_star_global (insert S_new 𝒯) hlam_ins (d_star + ε • h) hfeas_new
    have hinc : obj (d_star + ε • h) = obj d_star + ε * obj h := by
      simp only [obj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun e _ => by ring
    nlinarith

  -- Step 8: Deduce IsLamanGraph I!
  have hI_card : I.card = 2 * n - 3 := by
    have hdim := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (laminarProj 𝒯 I) hproj_bij)
    rw [finrank_laminarSpace hn h𝒯_lam, Module.finrank_pi_fintype] at hdim
    simp only [Module.finrank_self, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_coe] at hdim
    omega
  have hI_sparse : ∀ K : Finset (Fin n), 2 ≤ K.card → (inducedEdges I K).card ≤ 2 * K.card - 3 := by
    intro K hK
    -- Surjective map: laminarSpace 𝒯 → (I → ℝ) → (inducedEdges I K → ℝ)
    -- Factors through: laminarSpace 𝒯 → (inducedEdges univ K → ℝ) → (inducedEdges I K → ℝ)!
    let incIK : inducedEdges I K → I := fun e => ⟨e.1, (Finset.mem_filter.mp e.2).1⟩
    let incUK : inducedEdges I K → inducedEdges Finset.univ K := fun e =>
      ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp e.2).2⟩⟩
    let π₁ : (I → ℝ) →ₗ[ℝ] (inducedEdges I K → ℝ) := LinearMap.funLeft ℝ ℝ incIK
    let π₂ : (inducedEdges Finset.univ K → ℝ) →ₗ[ℝ] (inducedEdges I K → ℝ) :=
      LinearMap.funLeft ℝ ℝ incUK
    let restK : laminarSpace 𝒯 →ₗ[ℝ] (inducedEdges Finset.univ K → ℝ) :=
      (LinearMap.funLeft ℝ ℝ (fun e : inducedEdges Finset.univ K => e.1)).comp (laminarSpace 𝒯).subtype
    have hcomp : π₂.comp restK = π₁.comp (laminarProj 𝒯 I) := by
      ext x e; rfl
    have hπ₁_surj : Function.Surjective π₁ := by
      intro y
      refine ⟨fun e => if he : e.1 ∈ inducedEdges I K then y ⟨e.1, he⟩ else 0, ?_⟩
      ext ⟨e, he⟩; simp [π₁, incIK, he]
    have hcomp_surj : Function.Surjective (π₂.comp restK) := by
      rw [hcomp]; exact hπ₁_surj.comp hproj_bij.2
    -- Therefore (inducedEdges I K).card = finrank (inducedEdges I K → ℝ) ≤ finrank (range restK) ≤ 2|K| - 3!
    have hdim_le : Module.finrank ℝ (inducedEdges I K → ℝ) ≤
        Module.finrank ℝ (LinearMap.range restK) := by
      have hsurj_range : Function.Surjective (π₂.domRestrict (LinearMap.range restK)) := by
        intro y
        obtain ⟨x, rfl⟩ := hcomp_surj y
        exact ⟨⟨restK x, ⟨x, rfl⟩⟩, rfl⟩
      exact LinearMap.finrank_le_finrank_of_surjective hsurj_range
    have hdim_IK : Module.finrank ℝ (inducedEdges I K → ℝ) = (inducedEdges I K).card := by
      simp [Module.finrank_pi_fintype]
    rw [hdim_IK] at hdim_le
    exact le_trans hdim_le (finrank_restrict_laminarSpace_le h𝒯_lam K hK)

  exact ⟨I, hFI, hI_plane, hI_card, hI_sparse⟩

/-! ### Core Theorem 1 (General Tight-Path Laman Completion on `SimpleGraph.IsTree`) -/

/-- **General Tight-Path Laman Completion Theorem (Section 1):**
For any simple crossing relation with strict uncrossing costs `w`, any trivalent tree `G` with
leaf set `Fin n` (`n ≥ 3`), real pendant lengths, and nonnegative internal lengths whose leaf-to-leaf
path lengths satisfy `d ≤ w`, every tight subset `F` whose path incidence vectors in `ℝ^{E(G)}` are
linearly independent extends to a plane Laman graph. -/
theorem tightPath_laman_completion
    {n : ℕ} (hn : 3 ≤ n)
    {cross : Edge n → Edge n → Prop} (hcross : IsSimpleCrossingRel cross)
    {w : Edge n → ℝ} (hw : StrictUncrossing cross w)
    {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hTree : G.IsTree)
    (leaf : Fin n ↪ W)
    (hLeafDeg : ∀ i : Fin n, G.degree (leaf i) = 1)
    (hNonLeafDeg : ∀ v : W, v ∉ Set.range leaf → G.degree v = 3)
    (len : G.edgeFinset → ℝ)
    (hIntNonneg : ∀ te : G.edgeFinset, (∀ i : Fin n, leaf i ∉ te.1) → 0 ≤ len te)
    (hLe : ∀ e : Edge n, treePathDist hTree leaf len e ≤ w e)
    (F : Finset (Edge n))
    (hTight : ∀ e ∈ F, treePathDist hTree leaf len e = w e)
    (hIndep : LinearIndependent ℝ (fun e : F => treePathVec hTree leaf e.1)) :
    ∃ H : Finset (Edge n), F ⊆ H ∧ IsPlane cross H ∧ IsLamanGraph H := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨𝒯, h𝒯, len', hlen', eMap, hvec, hdist⟩ :=
    simpleGraph_tree_to_laminar hn hTree leaf hLeafDeg hNonLeafDeg len hIntNonneg
  have hIndep_lam : LinearIndependent ℝ (fun e : F => fun s : allSplits 𝒯 => cutVec s.1 e.1) := by
    rw [Fintype.linearIndependent_iff] at hIndep ⊢
    intro g hg
    apply hIndep g
    ext te
    have hte := congrFun hg (eMap te)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hte ⊢
    convert hte using 2 with e
    rw [hvec e.1 te]
  exact laminar_tightPath_laman_completion hn hcross hw h𝒯 hlen'
    (fun e => hdist e ▸ hLe e) F (fun e he => hdist e ▸ hTight e he) hIndep_lam

end PlaneLamanTour
