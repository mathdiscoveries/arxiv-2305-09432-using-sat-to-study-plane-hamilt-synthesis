/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour.SubtourDuality
public import PlaneLamanTour.SmallCertificates

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Helper Lemmas on `edgeCost`, `mkEdge`, and Tour Rotations -/

lemma edgeCost_mkEdge {n : ℕ} (w : Edge n → ℝ) (a b : Fin n) (h : a ≠ b) :
    w (mkEdge a b h) = edgeCost w a b := by
  simp [edgeCost, h]

lemma edgeCost_self_edge {n : ℕ} (w : Edge n → ℝ) (e : Edge n) :
    edgeCost w e.1.1 e.1.2 = w e := by
  unfold edgeCost
  rw [dif_pos (ne_of_lt e.2)]
  congr 1
  apply Subtype.ext
  simp [mkEdge, e.2]

/-- For `m ≥ 2` and a valid rotation system `R`, write any tour `C` on `Fin (m + 1)` as a tour
permutation, rotated and optionally reversed, so that `0 ↦ p` and the two neighbors `u₁, u₂ : Fin m` of `p` satisfy `rowRank R p u₁ < rowRank R p u₂`. -/
lemma tour_normalize_at_vertex {m : ℕ} (hm : 2 ≤ m) {R : RotSys (m + 1)} (hV : IsValidRotSys R)
    (p : Fin (m + 1)) {C : Finset (Edge (m + 1))} (hC : IsTour (by omega : 3 ≤ m + 1) C) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (u₁ u₂ : Fin m),
      C = tourEdges (by omega : 0 < m + 1) σ ∧
      σ 0 = p ∧
      σ ⟨1, by omega⟩ = p.succAbove u₁ ∧
      σ ⟨m, by omega⟩ = p.succAbove u₂ ∧
      rowRank R p u₁ < rowRank R p u₂ := by
  rcases hC with ⟨σ₀, rfl⟩
  let N := m + 1
  have hN0 : 0 < N := by omega
  -- Cyclic shift permutation `i ↦ i + k (mod N)` where `σ₀ k = p`
  let k := σ₀.symm p
  let shiftFn : Fin N → Fin N := fun i => ⟨(i.val + k.val) % N, Nat.mod_lt _ hN0⟩
  have hshift_inj : Function.Injective shiftFn := by
    intro a b hab
    have hv := congrArg Fin.val hab
    simp only [shiftFn] at hv
    have ha : a.val < N := a.isLt
    have hb : b.val < N := b.isLt
    have hk : k.val < N := k.isLt
    by_cases h1 : a.val + k.val < N <;> by_cases h2 : b.val + k.val < N
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · have h2' : (b.val + k.val) % N = b.val + k.val - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt h1, h2'] at hv; exact Fin.ext (by omega)
    · have h1' : (a.val + k.val) % N = a.val + k.val - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', Nat.mod_eq_of_lt h2] at hv; exact Fin.ext (by omega)
    · have h1' : (a.val + k.val) % N = a.val + k.val - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h2' : (b.val + k.val) % N = b.val + k.val - N := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1', h2'] at hv; exact Fin.ext (by omega)
  let shiftPerm : Equiv.Perm (Fin N) :=
    Equiv.ofBijective shiftFn ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hshift_inj, rfl⟩)
  let σ₁ : Equiv.Perm (Fin N) := shiftPerm.trans σ₀
  have hshift_next : ∀ i : Fin N, shiftPerm (nextFin hN0 i) = nextFin hN0 (shiftPerm i) := by
    intro i; apply Fin.ext
    change ((i.val + 1) % N + k.val) % N = ((i.val + k.val) % N + 1) % N
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1; omega
  have hC₁ : tourEdges hN0 σ₀ = tourEdges hN0 σ₁ := by
    ext e
    simp only [tourEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, h⟩
      refine ⟨shiftPerm.symm i, ?_⟩
      have h1 : σ₁ (shiftPerm.symm i) = σ₀ i := by
        simp [σ₁]
      have h2 : σ₁ (nextFin hN0 (shiftPerm.symm i)) = σ₀ (nextFin hN0 i) := by
        change σ₀ (shiftPerm (nextFin hN0 (shiftPerm.symm i))) = _
        rw [hshift_next, shiftPerm.apply_symm_apply]
      simpa [h1, h2] using h
    · rintro ⟨i, h⟩
      refine ⟨shiftPerm i, ?_⟩
      have h2 : σ₁ (nextFin hN0 i) = σ₀ (nextFin hN0 (shiftPerm i)) := by
        change σ₀ (shiftPerm (nextFin hN0 i)) = _; rw [hshift_next]
      simpa [σ₁, h2] using h
  have hσ₁0 : σ₁ 0 = p := by
    change σ₀ (shiftFn 0) = p
    have h0 : shiftFn 0 = k := Fin.ext (by dsimp [shiftFn]; rw [zero_add, Nat.mod_eq_of_lt k.isLt])
    rw [h0]; exact σ₀.apply_symm_apply p
  -- Extract preimages of σ₁ 1 and σ₁ m along p.succAbove
  have hne1 : σ₁ ⟨1, by omega⟩ ≠ p := by
    intro h; have h' : σ₁ ⟨1, by omega⟩ = σ₁ 0 := h.trans hσ₁0.symm
    have := congrArg Fin.val (σ₁.injective h'); simp at this
  have hnem : σ₁ ⟨m, by omega⟩ ≠ p := by
    intro h; have h' : σ₁ ⟨m, by omega⟩ = σ₁ 0 := h.trans hσ₁0.symm
    have := congrArg Fin.val (σ₁.injective h'); simp at this; omega
  obtain ⟨u₁, hu₁⟩ := Fin.exists_succAbove_eq hne1
  obtain ⟨u₂, hu₂⟩ := Fin.exists_succAbove_eq hnem
  have hu12 : u₁ ≠ u₂ := by
    intro h; subst h
    have := σ₁.injective (hu₁.symm.trans hu₂)
    have hv := congrArg Fin.val this; simp at hv; omega
  have hrne : rowRank R p u₁ ≠ rowRank R p u₂ := fun h => hu12 (rowRank_injective hV h)
  rcases Nat.lt_or_gt_of_ne hrne with hlt | hgt
  · exact ⟨σ₁, u₁, u₂, hC₁, hσ₁0, hu₁.symm, hu₂.symm, hlt⟩
  · -- Reverse σ₁ keeping 0 fixed: `revFn i = (N - i) % N`
    let revFn : Fin N → Fin N := fun i => ⟨(N - i.val) % N, Nat.mod_lt _ hN0⟩
    have hrev_invol : Function.Involutive revFn := by
      intro i; apply Fin.ext; simp only [revFn]
      by_cases hi : i.val = 0
      · simp [hi]
      · have h1 : N - i.val < N := by omega
        rw [Nat.mod_eq_of_lt h1]
        have h2 : N - (N - i.val) = i.val := by omega
        rw [h2, Nat.mod_eq_of_lt i.isLt]
    let revPerm : Equiv.Perm (Fin N) := hrev_invol.toPerm revFn
    let σ₂ : Equiv.Perm (Fin N) := revPerm.trans σ₁
    have hC₂ : tourEdges hN0 σ₁ = tourEdges hN0 σ₂ := by
      have hrev_next : ∀ i : Fin N, nextFin hN0 (revPerm (nextFin hN0 i)) = revPerm i := by
        intro i; apply Fin.ext
        change ((N - (i.val + 1) % N) % N + 1) % N = (N - i.val) % N
        by_cases hi0 : i.val = 0
        · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < N),
            Nat.mod_eq_of_lt (by omega : N - 1 < N), Nat.sub_add_cancel (by omega : 1 ≤ N),
            Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        · by_cases him : i.val + 1 = N
          · rw [him, Nat.mod_self, Nat.sub_zero, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt (by omega : 1 < N)]
            have : N - i.val = 1 := by omega
            rw [this, Nat.mod_eq_of_lt (by omega : 1 < N)]
          · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < N),
              Nat.mod_eq_of_lt (by omega : N - (i.val + 1) < N)]
            have h1 : N - (i.val + 1) + 1 = N - i.val := by omega
            rw [h1]
      ext e
      simp only [tourEdges, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, h⟩
        let j := revPerm (nextFin hN0 i)
        have hj1 : σ₂ j = σ₁ (nextFin hN0 i) := by
          change σ₁ (revFn (revFn (nextFin hN0 i))) = _
          rw [hrev_invol (nextFin hN0 i)]
        have hj2 : σ₂ (nextFin hN0 j) = σ₁ i := by
          change σ₁ (revPerm (nextFin hN0 (revPerm (nextFin hN0 i)))) = _
          rw [hrev_next i]; exact congrArg σ₁ (hrev_invol i)
        refine ⟨j, ?_⟩
        rw [hj1, hj2]; exact h.symm
      · rintro ⟨j, h⟩
        let i := revPerm (nextFin hN0 j)
        have hi1 : σ₁ i = σ₂ (nextFin hN0 j) := rfl
        have hi2 : σ₁ (nextFin hN0 i) = σ₂ j := by
          rw [show nextFin hN0 i = revPerm j from hrev_next j]; rfl
        refine ⟨i, ?_⟩
        rw [hi1, hi2]; exact h.symm
    have hσ₂0 : σ₂ 0 = p := by
      change σ₁ (revFn 0) = p
      have h0 : revFn 0 = 0 := Fin.ext (by simp [revFn])
      rw [h0]; exact hσ₁0
    have hσ₂1 : σ₂ ⟨1, by omega⟩ = p.succAbove u₂ := by
      change σ₁ (revFn ⟨1, by omega⟩) = _
      have h1 : revFn ⟨1, by omega⟩ = ⟨m, by omega⟩ := Fin.ext (by
        simp only [revFn, N, Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt (by omega))
      rw [h1]; exact hu₂.symm
    have hσ₂m : σ₂ ⟨m, by omega⟩ = p.succAbove u₁ := by
      change σ₁ (revFn ⟨m, by omega⟩) = _
      have hm' : revFn ⟨m, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by
        simp only [revFn, N]; have : m + 1 - m = 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)])
      rw [hm']; exact hu₁.symm
    exact ⟨σ₂, u₂, u₁, hC₁.trans hC₂, hσ₂0, hσ₂1, hσ₂m, hgt⟩

/-! ### Supporting Theorem (Section 4): Join Preserves Realizability, Strict Uncrossing, and Exact Subtour Relaxation -/

set_option maxHeartbeats 600000 in
/-- **Section 4 Joining Theorem:**
Joining two valid Kynčl-realizable rotation systems `R₁` on `Fin (m₁ + 1)` at `p` and `R₂` on
`Fin (m₂ + 1)` at `q` (`m₁, m₂ ≥ 2`), each equipped with strict uncrossing edge costs whose subtour
relaxation is exact, yields a valid Kynčl-realizable rotation system `joinRot R₁ p R₂ q` on
`Fin (m₁ + m₂)` that again admits strict uncrossing edge costs with an exact subtour relaxation. -/
theorem join_preserves_realizable_strict_uncrossing_and_subtour_exact
    {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂)
    {R₁ : RotSys (m₁ + 1)} {p : Fin (m₁ + 1)}
    {R₂ : RotSys (m₂ + 1)} {q : Fin (m₂ + 1)}
    (hV₁ : IsValidRotSys R₁) (hV₂ : IsValidRotSys R₂)
    (hK₁ : IsKynclRealizable R₁) (hK₂ : IsKynclRealizable R₂)
    {w₁ : Edge (m₁ + 1) → ℝ} {w₂ : Edge (m₂ + 1) → ℝ}
    (hS₁ : StrictUncrossing (rotCross R₁) w₁) (hS₂ : StrictUncrossing (rotCross R₂) w₂)
    (hE₁ : IsSubtourExact (Nat.succ_le_succ hm₁) w₁)
    (hE₂ : IsSubtourExact (Nat.succ_le_succ hm₂) w₂) :
    IsValidRotSys (joinRot R₁ p R₂ q) ∧
    IsKynclRealizable (joinRot R₁ p R₂ q) ∧
    ∃ w : Edge (m₁ + m₂) → ℝ,
      StrictUncrossing (rotCross (joinRot R₁ p R₂ q)) w ∧
      IsSubtourExact
        (Nat.le_trans (Nat.le_add_right 3 1) (Nat.add_le_add hm₁ hm₂ : 2 + 2 ≤ m₁ + m₂)) w := by
  classical
  refine ⟨joinRot_isValid hV₁ hV₂, joinRot_isKynclRealizable hV₁ hV₂ hK₁ hK₂, ?_⟩
  -- Step 1: Extract laminar optimal duals and normalized optimal tours from hE₁, hE₂!
  obtain ⟨𝒯₁, h𝒯₁, len₁, hlen₁, hle₁, htight₁⟩ :=
    subtourExact_exists_laminar_dual (by omega : 3 ≤ m₁ + 1) hE₁
  obtain ⟨𝒯₂, h𝒯₂, len₂, hlen₂, hle₂, htight₂⟩ :=
    subtourExact_exists_laminar_dual (by omega : 3 ≤ m₂ + 1) hE₂
  rcases hE₁ with ⟨C₁, hC₁_tour, hC₁_lp⟩
  rcases hE₂ with ⟨C₂, hC₂_tour, hC₂_lp⟩
  have hC₁_min : IsMinCostTour (by omega : 3 ≤ m₁ + 1) w₁ C₁ := by
    refine ⟨hC₁_tour, fun C' hC' => ?_⟩
    have h := hC₁_lp (fun e => if e ∈ C' then 1 else 0) (tourInd_isSubtourFeasible (by omega) hC')
    simpa [mul_ite, mul_one, mul_zero, Finset.sum_filter] using h
  have hC₂_min : IsMinCostTour (by omega : 3 ≤ m₂ + 1) w₂ C₂ := by
    refine ⟨hC₂_tour, fun C' hC' => ?_⟩
    have h := hC₂_lp (fun e => if e ∈ C' then 1 else 0) (tourInd_isSubtourFeasible (by omega) hC')
    simpa [mul_ite, mul_one, mul_zero, Finset.sum_filter] using h
  have hdual₁ : 2 * ∑ s ∈ allSplits 𝒯₁, len₁ s = ∑ e ∈ C₁, w₁ e := htight₁ C₁ hC₁_min
  have hdual₂ : 2 * ∑ s ∈ allSplits 𝒯₂, len₂ s = ∑ e ∈ C₂, w₂ e := htight₂ C₂ hC₂_min
  obtain ⟨σ₁, u₁, u₂, hC₁_eq, hσ₁0, hσ₁1, hσ₁m, hu_rk⟩ :=
    tour_normalize_at_vertex hm₁ hV₁ p hC₁_tour
  obtain ⟨σ₂, w₁v, w₂v, hC₂_eq, hσ₂0, hσ₂1, hσ₂m, hw_rk⟩ :=
    tour_normalize_at_vertex hm₂ hV₂ q hC₂_tour
  -- Step 2: Linear coordinates `s` increasing on R₁ p (s u₁ = 0, s u₂ = 1) and
  -- `t` decreasing on R₂ q (t w₁v = 1, t w₂v = 0).
  let r₁ : ℝ := (rowRank R₁ p u₁ : ℝ)
  let r₂ : ℝ := (rowRank R₁ p u₂ : ℝ)
  have hr_pos : 0 < r₂ - r₁ := by
    have : (rowRank R₁ p u₁ : ℝ) < (rowRank R₁ p u₂ : ℝ) := by exact_mod_cast hu_rk
    dsimp only [r₁, r₂]; linarith
  let s : Fin m₁ → ℝ := fun u => ((rowRank R₁ p u : ℝ) - r₁) / (r₂ - r₁)
  have hs_u₁ : s u₁ = 0 := by simp [s, r₁]
  have hs_u₂ : s u₂ = 1 := by simp [s, r₁, r₂, div_self (ne_of_gt hr_pos)]
  have hs_lt : ∀ a b : Fin m₁, rowRank R₁ p a < rowRank R₁ p b → s a < s b := by
    intro a b hab
    have hlt : (rowRank R₁ p a : ℝ) < (rowRank R₁ p b : ℝ) := by exact_mod_cast hab
    exact div_lt_div_of_pos_right (by linarith) hr_pos
  let q₁ : ℝ := (rowRank R₂ q w₁v : ℝ)
  let q₂ : ℝ := (rowRank R₂ q w₂v : ℝ)
  have hq_pos : 0 < q₂ - q₁ := by
    have : (rowRank R₂ q w₁v : ℝ) < (rowRank R₂ q w₂v : ℝ) := by exact_mod_cast hw_rk
    dsimp only [q₁, q₂]; linarith
  let t : Fin m₂ → ℝ := fun w => (q₂ - (rowRank R₂ q w : ℝ)) / (q₂ - q₁)
  have ht_w₁ : t w₁v = 1 := by simp [t, q₁, q₂, div_self (ne_of_gt hq_pos)]
  have ht_w₂ : t w₂v = 0 := by simp [t, q₂]
  have ht_gt : ∀ a b : Fin m₂, rowRank R₂ q a < rowRank R₂ q b → t b < t a := by
    intro a b hab
    have hlt : (rowRank R₂ q a : ℝ) < (rowRank R₂ q b : ℝ) := by exact_mod_cast hab
    exact div_lt_div_of_pos_right (by linarith) hq_pos
  -- Step 3: Choose M large enough for (a) non-cross pairing of cross-vs-cross, (b) nonnegative bridge dual.
  let sp₁ : Fin (m₁ + 1) → Finset (Fin (m₁ + 1)) := fun i => if i = 0 then nonroot else {i}
  let sp₂ : Fin (m₂ + 1) → Finset (Fin (m₂ + 1)) := fun j => if j = 0 then nonroot else {j}
  let pairBound (a b : Fin m₁) (c d : Fin m₂) : ℝ :=
    (edgeCost w₁ (p.succAbove a) (p.succAbove b) + edgeCost w₂ (q.succAbove c) (q.succAbove d) -
     edgeCost w₁ (p.succAbove a) p - edgeCost w₁ (p.succAbove b) p -
     edgeCost w₂ (q.succAbove c) q - edgeCost w₂ (q.succAbove d) q) / 2 + 1
  obtain ⟨B_cross, hB_cross⟩ : ∃ B : ℝ, ∀ a b : Fin m₁, ∀ c d : Fin m₂, pairBound a b c d ≤ B := by
    refine ⟨∑ a : Fin m₁, ∑ b : Fin m₁, ∑ c : Fin m₂, ∑ d : Fin m₂, |pairBound a b c d|, fun a b c d => ?_⟩
    have h1 : |pairBound a b c d| ≤ ∑ d' : Fin m₂, |pairBound a b c d'| :=
      Finset.single_le_sum (f := fun d' => |pairBound a b c d'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ d)
    have h2 : ∑ d' : Fin m₂, |pairBound a b c d'| ≤ ∑ c' : Fin m₂, ∑ d' : Fin m₂, |pairBound a b c' d'| :=
      Finset.single_le_sum (f := fun c' => ∑ d' : Fin m₂, |pairBound a b c' d'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have h3 : ∑ c' : Fin m₂, ∑ d' : Fin m₂, |pairBound a b c' d'| ≤
        ∑ b' : Fin m₁, ∑ c' : Fin m₂, ∑ d' : Fin m₂, |pairBound a b' c' d'| :=
      Finset.single_le_sum (f := fun b' => ∑ c' : Fin m₂, ∑ d' : Fin m₂, |pairBound a b' c' d'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have h4 : ∑ b' : Fin m₁, ∑ c' : Fin m₂, ∑ d' : Fin m₂, |pairBound a b' c' d'| ≤
        ∑ a' : Fin m₁, ∑ b' : Fin m₁, ∑ c' : Fin m₂, ∑ d' : Fin m₂, |pairBound a' b' c' d'| :=
      Finset.single_le_sum (f := fun a' => ∑ b' : Fin m₁, ∑ c' : Fin m₂, ∑ d' : Fin m₂, |pairBound a' b' c' d'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    exact le_trans (le_abs_self _) (le_trans h1 (le_trans h2 (le_trans h3 h4)))
  let M : ℝ := max (B_cross + 1) (-(len₁ (sp₁ p) + len₂ (sp₂ q)) + 1)
  have hM_bridge : 0 ≤ len₁ (sp₁ p) + len₂ (sp₂ q) + M := by
    have h : -(len₁ (sp₁ p) + len₂ (sp₂ q)) + 1 ≤ M := le_max_right _ _
    linarith
  have hM_pair : ∀ a b : Fin m₁, ∀ c d : Fin m₂,
      edgeCost w₁ (p.succAbove a) (p.succAbove b) + edgeCost w₂ (q.succAbove c) (q.succAbove d) <
      edgeCost w₁ (p.succAbove a) p + edgeCost w₂ (q.succAbove c) q + M +
      (edgeCost w₁ (p.succAbove b) p + edgeCost w₂ (q.succAbove d) q + M) := by
    intro a b c d
    have hle : pairBound a b c d ≤ B_cross := hB_cross a b c d
    have hM1 : B_cross + 1 ≤ M := le_max_left _ _
    have hpb : pairBound a b c d + 1 ≤ M := by linarith
    dsimp only [pairBound] at hpb
    linarith
  -- Step 4: Choose ε > 0 small enough so Cases (3) and (4) preserve strict uncrossing!
  -- Collect all positive uncrossing gaps from w₁ and w₂!
  let gap₁ (e₁ e₂ : Edge (m₁ + 1)) : ℝ :=
    min (w₁ e₁ + w₁ e₂ - (edgeCost w₁ e₁.1.1 e₂.1.1 + edgeCost w₁ e₁.1.2 e₂.1.2))
        (w₁ e₁ + w₁ e₂ - (edgeCost w₁ e₁.1.1 e₂.1.2 + edgeCost w₁ e₁.1.2 e₂.1.1))
  let gap₂ (e₁ e₂ : Edge (m₂ + 1)) : ℝ :=
    min (w₂ e₁ + w₂ e₂ - (edgeCost w₂ e₁.1.1 e₂.1.1 + edgeCost w₂ e₁.1.2 e₂.1.2))
        (w₂ e₁ + w₂ e₂ - (edgeCost w₂ e₁.1.1 e₂.1.2 + edgeCost w₂ e₁.1.2 e₂.1.1))
  let gaps₁ : Finset ℝ := (Finset.univ.filter fun p : Edge (m₁ + 1) × Edge (m₁ + 1) => rotCross R₁ p.1 p.2).image
    (fun p => gap₁ p.1 p.2)
  let gaps₂ : Finset ℝ := (Finset.univ.filter fun p : Edge (m₂ + 1) × Edge (m₂ + 1) => rotCross R₂ p.1 p.2).image
    (fun p => gap₂ p.1 p.2)
  let allGaps : Finset ℝ := insert 1 (gaps₁ ∪ gaps₂)
  have hallGaps_ne : allGaps.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := allGaps.min' hallGaps_ne
  have hδ_pos : 0 < δ := by
    have hmem : δ ∈ allGaps := Finset.min'_mem allGaps hallGaps_ne
    rcases Finset.mem_insert.mp hmem with h1 | hu
    · rw [h1]; norm_num
    · rcases Finset.mem_union.mp hu with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨⟨e₁, e₂⟩, hf, heq⟩
        rw [← heq]
        have ⟨ha, hb⟩ := hS₁ e₁ e₂ (Finset.mem_filter.mp hf).2
        exact lt_min (by linarith) (by linarith)
      · rcases Finset.mem_image.mp h2 with ⟨⟨e₁, e₂⟩, hf, heq⟩
        rw [← heq]
        have ⟨ha, hb⟩ := hS₂ e₁ e₂ (Finset.mem_filter.mp hf).2
        exact lt_min (by linarith) (by linarith)
  have hδ_le₁ : ∀ e₁ e₂ : Edge (m₁ + 1), rotCross R₁ e₁ e₂ → δ ≤ gap₁ e₁ e₂ := by
    intro e₁ e₂ hc
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩))
  have hδ_le₂ : ∀ e₁ e₂ : Edge (m₂ + 1), rotCross R₂ e₁ e₂ → δ ≤ gap₂ e₁ e₂ := by
    intro e₁ e₂ hc
    apply Finset.min'_le
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(e₁, e₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩))
  obtain ⟨Qmax, hQmax_pos, hsq_le_Q⟩ : ∃ Q : ℝ, 0 < Q ∧ ∀ (a : Fin m₁) (b : Fin m₂), (s a - t b) ^ 2 ≤ Q := by
    refine ⟨1 + ∑ a : Fin m₁, ∑ b : Fin m₂, (s a - t b) ^ 2, ?_, fun a b => ?_⟩
    · have hnn : 0 ≤ ∑ a : Fin m₁, ∑ b : Fin m₂, (s a - t b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    · have h1 : (s a - t b) ^ 2 ≤ ∑ b' : Fin m₂, (s a - t b') ^ 2 :=
        Finset.single_le_sum (f := fun b' => (s a - t b') ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ b' : Fin m₂, (s a - t b') ^ 2 ≤ ∑ a' : Fin m₁, ∑ b' : Fin m₂, (s a' - t b') ^ 2 :=
        Finset.single_le_sum (f := fun a' => ∑ b' : Fin m₂, (s a' - t b') ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ a)
      linarith
  let ε : ℝ := δ / (2 * Qmax)
  have hε_pos : 0 < ε := div_pos hδ_pos (by linarith)
  have hε_diff : ∀ (a₁ a₂ : Fin m₁) (b₁ b₂ : Fin m₂),
      ε * ((s a₁ - t b₁) ^ 2 - (s a₂ - t b₂) ^ 2) < δ := by
    intro a₁ a₂ b₁ b₂
    have h1 : (s a₁ - t b₁) ^ 2 ≤ Qmax := hsq_le_Q a₁ b₁
    have h2 : 0 ≤ (s a₂ - t b₂) ^ 2 := sq_nonneg _
    have hdiff : (s a₁ - t b₁) ^ 2 - (s a₂ - t b₂) ^ 2 ≤ Qmax := by linarith
    calc ε * ((s a₁ - t b₁) ^ 2 - (s a₂ - t b₂) ^ 2)
        ≤ ε * Qmax := mul_le_mul_of_nonneg_left hdiff (le_of_lt hε_pos)
      _ = δ / 2 := by dsimp only [ε]; field_simp [ne_of_gt hQmax_pos]
      _ < δ := by linarith
  -- Step 5: Define symmetric cost function `joinCostFn` and `w_join`!
  let joinCostFn (x y : Fin (m₁ + m₂)) : ℝ :=
    if hx : x.val < m₁ then
      if hy : y.val < m₁ then
        edgeCost w₁ (p.succAbove ⟨x.val, hx⟩) (p.succAbove ⟨y.val, hy⟩)
      else
        let u : Fin m₁ := ⟨x.val, hx⟩
        let v : Fin m₂ := ⟨y.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hy) y.isLt⟩
        edgeCost w₁ (p.succAbove u) p + edgeCost w₂ (q.succAbove v) q + M + ε * (s u - t v) ^ 2
    else
      if hy : y.val < m₁ then
        let u : Fin m₁ := ⟨y.val, hy⟩
        let v : Fin m₂ := ⟨x.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hx) x.isLt⟩
        edgeCost w₁ (p.succAbove u) p + edgeCost w₂ (q.succAbove v) q + M + ε * (s u - t v) ^ 2
      else
        let v₁ : Fin m₂ := ⟨x.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hx) x.isLt⟩
        let v₂ : Fin m₂ := ⟨y.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hy) y.isLt⟩
        edgeCost w₂ (q.succAbove v₁) (q.succAbove v₂)
  have hjoinCost_symm : ∀ x y : Fin (m₁ + m₂), joinCostFn x y = joinCostFn y x := by
    intro x y; unfold joinCostFn
    by_cases hx : x.val < m₁ <;> by_cases hy : y.val < m₁
    · simp only [hx, hy, ↓reduceDIte]; exact edgeCost_symm w₁ _ _
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]
    · simp only [hx, hy, ↓reduceDIte]; exact edgeCost_symm w₂ _ _
  let w_join : Edge (m₁ + m₂) → ℝ := fun e => joinCostFn e.1.1 e.1.2
  have hedgeCost_join : ∀ x y : Fin (m₁ + m₂), x ≠ y → edgeCost w_join x y = joinCostFn x y := by
    intro x y hxy
    unfold edgeCost w_join mkEdge
    rw [dif_pos hxy]
    split_ifs
    · rfl
    · exact hjoinCost_symm y x
  -- Evaluation lemmas for joinCostFn on castAdd / natAdd!
  have hLL : ∀ a b : Fin m₁, joinCostFn (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) =
      edgeCost w₁ (p.succAbove a) (p.succAbove b) := fun a b => by
    simp [joinCostFn, a.isLt, b.isLt]
  have hRR : ∀ a b : Fin m₂, joinCostFn (Fin.natAdd m₁ a) (Fin.natAdd m₁ b) =
      edgeCost w₂ (q.succAbove a) (q.succAbove b) := fun a b => by
    have ha : ¬ m₁ + a.val < m₁ := by omega
    have hb : ¬ m₁ + b.val < m₁ := by omega
    simp only [joinCostFn, Fin.val_natAdd, ha, hb, ↓reduceDIte]
    have h1 : (⟨m₁ + a.val - m₁, by omega⟩ : Fin m₂) = a := Fin.ext (by simp)
    have h2 : (⟨m₁ + b.val - m₁, by omega⟩ : Fin m₂) = b := Fin.ext (by simp)
    rw [h1, h2]
  have hLR : ∀ (a : Fin m₁) (b : Fin m₂), joinCostFn (Fin.castAdd m₂ a) (Fin.natAdd m₁ b) =
      edgeCost w₁ (p.succAbove a) p + edgeCost w₂ (q.succAbove b) q + M + ε * (s a - t b) ^ 2 := fun a b => by
    have hb : ¬ m₁ + b.val < m₁ := by omega
    simp only [joinCostFn, Fin.val_castAdd, Fin.val_natAdd, a.isLt, hb, ↓reduceDIte]
    have h2 : (⟨m₁ + b.val - m₁, by omega⟩ : Fin m₂) = b := Fin.ext (by simp)
    rw [h2]
  have hRL : ∀ (b : Fin m₂) (a : Fin m₁), joinCostFn (Fin.natAdd m₁ b) (Fin.castAdd m₂ a) =
      edgeCost w₁ (p.succAbove a) p + edgeCost w₂ (q.succAbove b) q + M + ε * (s a - t b) ^ 2 := fun b a => by
    rw [hjoinCost_symm, hLR]
  refine ⟨w_join, ?_, ?_⟩
  · -- Step 6: Verify StrictUncrossing (rotCross (joinRot R₁ p R₂ q)) w_join!
    have hcases := joinRot_rotCross_cases hV₁ hV₂ (p := p) (q := q)
    intro e₁ e₂ hc
    have hdisj := (rotCross_isSimpleCrossingRel _).2 e₁ e₂ hc
    have ⟨h13, h14, h23, h24⟩ := hdisj
    rw [hedgeCost_join _ _ h13, hedgeCost_join _ _ h24, hedgeCost_join _ _ h14, hedgeCost_join _ _ h23]
    change joinCostFn e₁.1.1 e₂.1.1 + joinCostFn e₁.1.2 e₂.1.2 < joinCostFn e₁.1.1 e₁.1.2 + joinCostFn e₂.1.1 e₂.1.2 ∧
           joinCostFn e₁.1.1 e₂.1.2 + joinCostFn e₁.1.2 e₂.1.1 < joinCostFn e₁.1.1 e₁.1.2 + joinCostFn e₂.1.1 e₂.1.2
    -- Helper: write any vertex v : Fin (m₁ + m₂) as castAdd u or natAdd w!
    have hsplit_v : ∀ v : Fin (m₁ + m₂),
        (∃ u : Fin m₁, v = Fin.castAdd m₂ u) ∨ (∃ w : Fin m₂, v = Fin.natAdd m₁ w) := fun v => by
      by_cases hv : v.val < m₁
      · left; exact ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
      · right; exact ⟨⟨v.val - m₁, by omega⟩, Fin.ext (by simp; omega)⟩
    -- Helper: for any edge e = (a, b), since a < b, only 3 patterns: LL, LR, RR!
    have hsplit_e : ∀ e : Edge (m₁ + m₂),
        (∃ (a b : Fin m₁) (hab : a ≠ b), e = mkEdge (Fin.castAdd m₂ a) (Fin.castAdd m₂ b)
          (fun h => hab (Fin.castAdd_injective m₁ m₂ h)) ∧ e.1.1 = Fin.castAdd m₂ a ∧ e.1.2 = Fin.castAdd m₂ b) ∨
        (∃ (a : Fin m₁) (b : Fin m₂), e = mkEdge (Fin.castAdd m₂ a) (Fin.natAdd m₁ b)
          (fun h => by have := congrArg Fin.val h; simp at this; omega) ∧ e.1.1 = Fin.castAdd m₂ a ∧ e.1.2 = Fin.natAdd m₁ b) ∨
        (∃ (a b : Fin m₂) (hab : a ≠ b), e = mkEdge (Fin.natAdd m₁ a) (Fin.natAdd m₁ b)
          (fun h => hab (Fin.natAdd_injective m₂ m₁ h)) ∧ e.1.1 = Fin.natAdd m₁ a ∧ e.1.2 = Fin.natAdd m₁ b) := by
      intro e
      rcases hsplit_v e.1.1 with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases hsplit_v e.1.2 with ⟨b, hb⟩ | ⟨b, hb⟩
      · left
        have hab : a ≠ b := fun h => ne_of_lt e.2 (by rw [ha, hb, h])
        refine ⟨a, b, hab, ?_, ha, hb⟩
        apply Subtype.ext; simp [mkEdge, ← ha, ← hb, e.2]
      · right; left
        refine ⟨a, b, ?_, ha, hb⟩
        apply Subtype.ext; simp [mkEdge, ← ha, ← hb, e.2]
      · exfalso
        have hlt := e.2
        rw [ha, hb] at hlt
        have := Fin.lt_def.mp hlt; simp at this; omega
      · right; right
        have hab : a ≠ b := fun h => ne_of_lt e.2 (by rw [ha, hb, h])
        refine ⟨a, b, hab, ?_, ha, hb⟩
        apply Subtype.ext; simp [mkEdge, ← ha, ← hb, e.2]
    -- Helper for Case (3): LL vs LR!
    have hcase3 : ∀ (a₁ a₂ a₃ : Fin m₁) (b : Fin m₂) (h12 : a₁ ≠ a₂),
        rotCross R₁
          (mkEdge (p.succAbove a₁) (p.succAbove a₂) (fun h => h12 (p.succAbove_right_injective h)))
          (mkEdge (p.succAbove a₃) p (p.succAbove_ne a₃)) →
        joinCostFn (Fin.castAdd m₂ a₁) (Fin.castAdd m₂ a₃) + joinCostFn (Fin.castAdd m₂ a₂) (Fin.natAdd m₁ b) <
          joinCostFn (Fin.castAdd m₂ a₁) (Fin.castAdd m₂ a₂) + joinCostFn (Fin.castAdd m₂ a₃) (Fin.natAdd m₁ b) ∧
        joinCostFn (Fin.castAdd m₂ a₁) (Fin.natAdd m₁ b) + joinCostFn (Fin.castAdd m₂ a₂) (Fin.castAdd m₂ a₃) <
          joinCostFn (Fin.castAdd m₂ a₁) (Fin.castAdd m₂ a₂) + joinCostFn (Fin.castAdd m₂ a₃) (Fin.natAdd m₁ b) := by
      intro a₁ a₂ a₃ b h12 hrc
      rw [hLL, hLR, hLL, hLR, hLR, hLL]
      let f₁ := mkEdge (p.succAbove a₁) (p.succAbove a₂) (fun h => h12 (p.succAbove_right_injective h))
      let f₂ := mkEdge (p.succAbove a₃) p (p.succAbove_ne a₃)
      have hgap := hδ_le₁ f₁ f₂ hrc
      have hwf₁ : w₁ f₁ = edgeCost w₁ (p.succAbove a₁) (p.succAbove a₂) := edgeCost_mkEdge w₁ _ _ _
      have hwf₂ : w₁ f₂ = edgeCost w₁ (p.succAbove a₃) p := edgeCost_mkEdge w₁ _ _ _
      -- Match the two alternative pairings of (f₁, f₂) regardless of endpoint order in mkEdge!
      have hpair :
          δ ≤ edgeCost w₁ (p.succAbove a₁) (p.succAbove a₂) + edgeCost w₁ (p.succAbove a₃) p -
              (edgeCost w₁ (p.succAbove a₁) (p.succAbove a₃) + edgeCost w₁ (p.succAbove a₂) p) ∧
          δ ≤ edgeCost w₁ (p.succAbove a₁) (p.succAbove a₂) + edgeCost w₁ (p.succAbove a₃) p -
              (edgeCost w₁ (p.succAbove a₁) p + edgeCost w₁ (p.succAbove a₂) (p.succAbove a₃)) := by
        have hga : δ ≤ w₁ f₁ + w₁ f₂ - (edgeCost w₁ f₁.1.1 f₂.1.1 + edgeCost w₁ f₁.1.2 f₂.1.2) :=
          le_trans hgap (min_le_left _ _)
        have hgb : δ ≤ w₁ f₁ + w₁ f₂ - (edgeCost w₁ f₁.1.1 f₂.1.2 + edgeCost w₁ f₁.1.2 f₂.1.1) :=
          le_trans hgap (min_le_right _ _)
        rw [hwf₁, hwf₂] at hga hgb
        have he1 : (f₁.1.1 = p.succAbove a₁ ∧ f₁.1.2 = p.succAbove a₂) ∨ (f₁.1.1 = p.succAbove a₂ ∧ f₁.1.2 = p.succAbove a₁) := by
          unfold f₁ mkEdge; split_ifs <;> simp
        have he2 : (f₂.1.1 = p.succAbove a₃ ∧ f₂.1.2 = p) ∨ (f₂.1.1 = p ∧ f₂.1.2 = p.succAbove a₃) := by
          unfold f₂ mkEdge; split_ifs <;> simp
        rcases he1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases he2 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;>
        · rw [r1, r2, s1, s2] at hga hgb
          exact ⟨by linarith [edgeCost_symm w₁ (p.succAbove a₁) (p.succAbove a₃), edgeCost_symm w₁ (p.succAbove a₂) (p.succAbove a₃),
                              edgeCost_symm w₁ (p.succAbove a₁) p, edgeCost_symm w₁ (p.succAbove a₂) p],
                 by linarith [edgeCost_symm w₁ (p.succAbove a₁) (p.succAbove a₃), edgeCost_symm w₁ (p.succAbove a₂) (p.succAbove a₃),
                              edgeCost_symm w₁ (p.succAbove a₁) p, edgeCost_symm w₁ (p.succAbove a₂) p]⟩
      have hd1 := hε_diff a₂ a₃ b b
      have hd2 := hε_diff a₁ a₃ b b
      exact ⟨by linarith [hpair.1, hd1], by linarith [hpair.2, hd2]⟩
    -- Helper for Case (4): RR vs LR!
    have hcase4 : ∀ (b₁ b₂ b₃ : Fin m₂) (a : Fin m₁) (h12 : b₁ ≠ b₂),
        rotCross R₂
          (mkEdge (q.succAbove b₁) (q.succAbove b₂) (fun h => h12 (q.succAbove_right_injective h)))
          (mkEdge (q.succAbove b₃) q (q.succAbove_ne b₃)) →
        joinCostFn (Fin.natAdd m₁ b₁) (Fin.castAdd m₂ a) + joinCostFn (Fin.natAdd m₁ b₂) (Fin.natAdd m₁ b₃) <
          joinCostFn (Fin.natAdd m₁ b₁) (Fin.natAdd m₁ b₂) + joinCostFn (Fin.castAdd m₂ a) (Fin.natAdd m₁ b₃) ∧
        joinCostFn (Fin.natAdd m₁ b₁) (Fin.natAdd m₁ b₃) + joinCostFn (Fin.natAdd m₁ b₂) (Fin.castAdd m₂ a) <
          joinCostFn (Fin.natAdd m₁ b₁) (Fin.natAdd m₁ b₂) + joinCostFn (Fin.castAdd m₂ a) (Fin.natAdd m₁ b₃) := by
      intro b₁ b₂ b₃ a h12 hrc
      rw [hRL, hRR, hRR, hLR, hRR, hRL]
      let f₁ := mkEdge (q.succAbove b₁) (q.succAbove b₂) (fun h => h12 (q.succAbove_right_injective h))
      let f₂ := mkEdge (q.succAbove b₃) q (q.succAbove_ne b₃)
      have hgap := hδ_le₂ f₁ f₂ hrc
      have hwf₁ : w₂ f₁ = edgeCost w₂ (q.succAbove b₁) (q.succAbove b₂) := edgeCost_mkEdge w₂ _ _ _
      have hwf₂ : w₂ f₂ = edgeCost w₂ (q.succAbove b₃) q := edgeCost_mkEdge w₂ _ _ _
      have hpair :
          δ ≤ edgeCost w₂ (q.succAbove b₁) (q.succAbove b₂) + edgeCost w₂ (q.succAbove b₃) q -
              (edgeCost w₂ (q.succAbove b₁) q + edgeCost w₂ (q.succAbove b₂) (q.succAbove b₃)) ∧
          δ ≤ edgeCost w₂ (q.succAbove b₁) (q.succAbove b₂) + edgeCost w₂ (q.succAbove b₃) q -
              (edgeCost w₂ (q.succAbove b₁) (q.succAbove b₃) + edgeCost w₂ (q.succAbove b₂) q) := by
        have hga : δ ≤ w₂ f₁ + w₂ f₂ - (edgeCost w₂ f₁.1.1 f₂.1.1 + edgeCost w₂ f₁.1.2 f₂.1.2) :=
          le_trans hgap (min_le_left _ _)
        have hgb : δ ≤ w₂ f₁ + w₂ f₂ - (edgeCost w₂ f₁.1.1 f₂.1.2 + edgeCost w₂ f₁.1.2 f₂.1.1) :=
          le_trans hgap (min_le_right _ _)
        rw [hwf₁, hwf₂] at hga hgb
        have he1 : (f₁.1.1 = q.succAbove b₁ ∧ f₁.1.2 = q.succAbove b₂) ∨ (f₁.1.1 = q.succAbove b₂ ∧ f₁.1.2 = q.succAbove b₁) := by
          unfold f₁ mkEdge; split_ifs <;> simp
        have he2 : (f₂.1.1 = q.succAbove b₃ ∧ f₂.1.2 = q) ∨ (f₂.1.1 = q ∧ f₂.1.2 = q.succAbove b₃) := by
          unfold f₂ mkEdge; split_ifs <;> simp
        rcases he1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases he2 with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;>
        · rw [r1, r2, s1, s2] at hga hgb
          exact ⟨by linarith [edgeCost_symm w₂ (q.succAbove b₁) (q.succAbove b₃), edgeCost_symm w₂ (q.succAbove b₂) (q.succAbove b₃),
                              edgeCost_symm w₂ (q.succAbove b₁) q, edgeCost_symm w₂ (q.succAbove b₂) q],
                 by linarith [edgeCost_symm w₂ (q.succAbove b₁) (q.succAbove b₃), edgeCost_symm w₂ (q.succAbove b₂) (q.succAbove b₃),
                              edgeCost_symm w₂ (q.succAbove b₁) q, edgeCost_symm w₂ (q.succAbove b₂) q]⟩
      have hd1 := hε_diff a a b₁ b₃
      have hd2 := hε_diff a a b₂ b₃
      exact ⟨by linarith [hpair.1, hd1], by linarith [hpair.2, hd2]⟩
    -- Dispatch all 3 × 3 combinations of (e₁, e₂)!
    rcases hsplit_e e₁ with ⟨a₁, a₂, ha12, he₁_mk, he₁1, he₁2⟩ | ⟨a₁, b₁, he₁_mk, he₁1, he₁2⟩ | ⟨b₁, b₂, hb12, he₁_mk, he₁1, he₁2⟩ <;>
    rcases hsplit_e e₂ with ⟨a₃, a₄, ha34, he₂_mk, he₂1, he₂2⟩ | ⟨a₃, b₃, he₂_mk, he₂1, he₂2⟩ | ⟨b₃, b₄, hb34, he₂_mk, he₂1, he₂2⟩
    · -- (LL, LL): direct from hS₁!
      rw [he₁_mk, he₂_mk] at hc
      have hrc := (hcases.1 a₁ a₂ a₃ a₄ ha12 ha34).mp hc
      rw [he₁1, he₁2, he₂1, he₂2, hLL, hLL, hLL, hLL, hLL, hLL]
      let f₁ := mkEdge (p.succAbove a₁) (p.succAbove a₂) (fun h => ha12 (p.succAbove_right_injective h))
      let f₂ := mkEdge (p.succAbove a₃) (p.succAbove a₄) (fun h => ha34 (p.succAbove_right_injective h))
      have ⟨ha, hb⟩ := hS₁ f₁ f₂ hrc
      rw [edgeCost_mkEdge w₁, edgeCost_mkEdge w₁] at ha hb
      have h1 : (f₁.1.1 = p.succAbove a₁ ∧ f₁.1.2 = p.succAbove a₂) ∨ (f₁.1.1 = p.succAbove a₂ ∧ f₁.1.2 = p.succAbove a₁) := by
        unfold f₁ mkEdge; split_ifs <;> simp
      have h2 : (f₂.1.1 = p.succAbove a₃ ∧ f₂.1.2 = p.succAbove a₄) ∨ (f₂.1.1 = p.succAbove a₄ ∧ f₂.1.2 = p.succAbove a₃) := by
        unfold f₂ mkEdge; split_ifs <;> simp
      rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases h2 with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [r1, r2, s1, s2] at ha hb; exact ⟨ha, hb⟩
      · rw [r1, r2, s1, s2] at ha hb; exact ⟨hb, ha⟩
      · rw [r1, r2, s1, s2] at ha hb; exact ⟨by linarith, by linarith⟩
      · rw [r1, r2, s1, s2] at ha hb; exact ⟨by linarith, by linarith⟩
    · -- (LL, LR): Case (3)!
      rw [he₁_mk, he₂_mk] at hc
      have hrc := (hcases.2.2.1 a₁ a₂ a₃ b₃ ha12).mp hc
      rw [he₁1, he₁2, he₂1, he₂2]
      exact hcase3 a₁ a₂ a₃ b₃ ha12 hrc
    · -- (LL, RR): impossible by (6)!
      rw [he₁_mk, he₂_mk] at hc
      exact False.elim (hcases.2.2.2.2.2 a₁ a₂ b₃ b₄ ha12 hb34 hc)
    · -- (LR, LL): symmetric to Case (3)!
      have hc' := (rotCross_isSimpleCrossingRel _).1 _ _ hc
      rw [he₁_mk, he₂_mk] at hc'
      have hrc := (hcases.2.2.1 a₃ a₄ a₁ b₁ ha34).mp hc'
      have ⟨h1, h2⟩ := hcase3 a₃ a₄ a₁ b₁ ha34 hrc
      rw [he₁1, he₁2, he₂1, he₂2]
      rw [hjoinCost_symm (Fin.castAdd m₂ a₁) (Fin.castAdd m₂ a₃),
          hjoinCost_symm (Fin.natAdd m₁ b₁) (Fin.castAdd m₂ a₄),
          hjoinCost_symm (Fin.castAdd m₂ a₁) (Fin.castAdd m₂ a₄),
          hjoinCost_symm (Fin.natAdd m₁ b₁) (Fin.castAdd m₂ a₃)]
      exact ⟨by linarith, by linarith⟩
    · -- (LR, LR): Case (5)!
      rw [he₁_mk, he₂_mk] at hc
      obtain ⟨hau, hbw, hiff⟩ := (hcases.2.2.2.2.1 a₁ a₃ b₁ b₃).mp hc
      rw [he₁1, he₁2, he₂1, he₂2, hLL, hRR, hLR, hLR, hLR, hRL]
      constructor
      · -- Alt B: LL + RR < Cross + Cross (from hM_pair + sq_nonneg!)
        have h1 := hM_pair a₁ a₃ b₁ b₃
        have h2 : 0 ≤ ε * (s a₁ - t b₁) ^ 2 := mul_nonneg (le_of_lt hε_pos) (sq_nonneg _)
        have h3 : 0 ≤ ε * (s a₃ - t b₃) ^ 2 := mul_nonneg (le_of_lt hε_pos) (sq_nonneg _)
        linarith
      · -- Alt A: Cross + Cross < Cross + Cross (from 2 ε (s a₃ - s a₁)(t b₁ - t b₃) > 0!)
        have hprod : 0 < (s a₃ - s a₁) * (t b₁ - t b₃) := by
          have hr1 : rowRank R₁ p a₁ ≠ rowRank R₁ p a₃ := fun h => hau (rowRank_injective hV₁ h)
          rcases Nat.lt_or_gt_of_ne hr1 with hlt | hgt
          · have hlt2 := hiff.mp hlt
            have hs1 : s a₁ < s a₃ := hs_lt a₁ a₃ hlt
            have ht1 : t b₃ < t b₁ := ht_gt b₁ b₃ hlt2
            exact mul_pos (by linarith) (by linarith)
          · have hgt2 : rowRank R₂ q b₃ < rowRank R₂ q b₁ := by
              have hne2 : rowRank R₂ q b₁ ≠ rowRank R₂ q b₃ := fun h => hbw (rowRank_injective hV₂ h)
              rcases Nat.lt_or_gt_of_ne hne2 with h | h
              · exact False.elim (lt_asymm hgt (hiff.mpr h))
              · exact h
            have hs1 : s a₃ < s a₁ := hs_lt a₃ a₁ hgt
            have ht1 : t b₁ < t b₃ := ht_gt b₃ b₁ hgt2
            exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
        have hident :
            (s a₁ - t b₁) ^ 2 + (s a₃ - t b₃) ^ 2 - ((s a₁ - t b₃) ^ 2 + (s a₃ - t b₁) ^ 2) =
            2 * ((s a₃ - s a₁) * (t b₁ - t b₃)) := by ring
        have hpos : 0 < ε * ((s a₁ - t b₁) ^ 2 + (s a₃ - t b₃) ^ 2 - ((s a₁ - t b₃) ^ 2 + (s a₃ - t b₁) ^ 2)) := by
          rw [hident]; nlinarith
        linarith
    · -- (LR, RR): symmetric to Case (4)!
      have hc' := (rotCross_isSimpleCrossingRel _).1 _ _ hc
      rw [he₁_mk, he₂_mk] at hc'
      have hrc := (hcases.2.2.2.1 b₃ b₄ b₁ a₁ hb34).mp hc'
      have ⟨h1, h2⟩ := hcase4 b₃ b₄ b₁ a₁ hb34 hrc
      rw [he₁1, he₁2, he₂1, he₂2]
      rw [hjoinCost_symm (Fin.castAdd m₂ a₁) (Fin.natAdd m₁ b₃),
          hjoinCost_symm (Fin.natAdd m₁ b₁) (Fin.natAdd m₁ b₄),
          hjoinCost_symm (Fin.castAdd m₂ a₁) (Fin.natAdd m₁ b₄),
          hjoinCost_symm (Fin.natAdd m₁ b₁) (Fin.natAdd m₁ b₃)]
      exact ⟨by linarith, by linarith⟩
    · -- (RR, LL): impossible by (6)!
      have hc' := (rotCross_isSimpleCrossingRel _).1 _ _ hc
      rw [he₁_mk, he₂_mk] at hc'
      exact False.elim (hcases.2.2.2.2.2 a₃ a₄ b₁ b₂ ha34 hb12 hc')
    · -- (RR, LR): Case (4)!
      rw [he₁_mk, he₂_mk] at hc
      have hrc := (hcases.2.2.2.1 b₁ b₂ b₃ a₃ hb12).mp hc
      rw [he₁1, he₁2, he₂1, he₂2]
      exact hcase4 b₁ b₂ b₃ a₃ hb12 hrc
    · -- (RR, RR): direct from hS₂!
      rw [he₁_mk, he₂_mk] at hc
      have hrc := (hcases.2.1 b₁ b₂ b₃ b₄ hb12 hb34).mp hc
      rw [he₁1, he₁2, he₂1, he₂2, hRR, hRR, hRR, hRR, hRR, hRR]
      let f₁ := mkEdge (q.succAbove b₁) (q.succAbove b₂) (fun h => hb12 (q.succAbove_right_injective h))
      let f₂ := mkEdge (q.succAbove b₃) (q.succAbove b₄) (fun h => hb34 (q.succAbove_right_injective h))
      have ⟨ha, hb⟩ := hS₂ f₁ f₂ hrc
      rw [edgeCost_mkEdge w₂, edgeCost_mkEdge w₂] at ha hb
      have h1 : (f₁.1.1 = q.succAbove b₁ ∧ f₁.1.2 = q.succAbove b₂) ∨ (f₁.1.1 = q.succAbove b₂ ∧ f₁.1.2 = q.succAbove b₁) := by
        unfold f₁ mkEdge; split_ifs <;> simp
      have h2 : (f₂.1.1 = q.succAbove b₃ ∧ f₂.1.2 = q.succAbove b₄) ∨ (f₂.1.1 = q.succAbove b₄ ∧ f₂.1.2 = q.succAbove b₃) := by
        unfold f₂ mkEdge; split_ifs <;> simp
      rcases h1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases h2 with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [r1, r2, s1, s2] at ha hb; exact ⟨ha, hb⟩
      · rw [r1, r2, s1, s2] at ha hb; exact ⟨hb, ha⟩
      · rw [r1, r2, s1, s2] at ha hb; exact ⟨by linarith, by linarith⟩
      · rw [r1, r2, s1, s2] at ha hb; exact ⟨by linarith, by linarith⟩
  · -- Step 7: Build the spliced tour C_join and prove IsSubtourExact via lifted dual cuts!
    have hpre₁ : ∀ j : Fin m₁, ∃ u : Fin m₁, p.succAbove u = σ₁ j.succ := fun j =>
      Fin.exists_succAbove_eq (by
        rw [← hσ₁0]; intro h; have := congrArg Fin.val (σ₁.injective h); simp at this)
    have hpre₂ : ∀ j : Fin m₂, ∃ w : Fin m₂, q.succAbove w = σ₂ j.succ := fun j =>
      Fin.exists_succAbove_eq (by
        rw [← hσ₂0]; intro h; have := congrArg Fin.val (σ₂.injective h); simp at this)
    let τ₁ : Fin m₁ → Fin m₁ := fun j => (hpre₁ j).choose
    let τ₂ : Fin m₂ → Fin m₂ := fun j => (hpre₂ j).choose
    have hτ₁_spec : ∀ j : Fin m₁, p.succAbove (τ₁ j) = σ₁ j.succ := fun j => (hpre₁ j).choose_spec
    have hτ₂_spec : ∀ j : Fin m₂, q.succAbove (τ₂ j) = σ₂ j.succ := fun j => (hpre₂ j).choose_spec
    have hτ₁_inj : Function.Injective τ₁ := fun a b h => by
      have := σ₁.injective ((hτ₁_spec a).symm.trans ((congrArg p.succAbove h).trans (hτ₁_spec b)))
      exact Fin.succ_injective _ this
    have hτ₂_inj : Function.Injective τ₂ := fun a b h => by
      have := σ₂.injective ((hτ₂_spec a).symm.trans ((congrArg q.succAbove h).trans (hτ₂_spec b)))
      exact Fin.succ_injective _ this
    have hτ₁_0 : τ₁ ⟨0, by omega⟩ = u₁ := p.succAbove_right_injective ((hτ₁_spec ⟨0, by omega⟩).trans hσ₁1)
    have hτ₁_last : τ₁ ⟨m₁ - 1, by omega⟩ = u₂ := p.succAbove_right_injective (by
      have heq : (⟨m₁ - 1, by omega⟩ : Fin m₁).succ = ⟨m₁, by omega⟩ := Fin.ext (by simp; omega)
      rw [hτ₁_spec, heq]; exact hσ₁m)
    have hτ₂_0 : τ₂ ⟨0, by omega⟩ = w₁v := q.succAbove_right_injective ((hτ₂_spec ⟨0, by omega⟩).trans hσ₂1)
    have hτ₂_last : τ₂ ⟨m₂ - 1, by omega⟩ = w₂v := q.succAbove_right_injective (by
      have heq : (⟨m₂ - 1, by omega⟩ : Fin m₂).succ = ⟨m₂, by omega⟩ := Fin.ext (by simp; omega)
      rw [hτ₂_spec, heq]; exact hσ₂m)
    let σJ_fn : Fin (m₁ + m₂) → Fin (m₁ + m₂) := fun i =>
      if hi : i.val < m₁ then Fin.castAdd m₂ (τ₁ ⟨i.val, hi⟩)
      else Fin.natAdd m₁ (τ₂ ⟨i.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) i.isLt⟩)
    have hσJ_inj : Function.Injective σJ_fn := by
      intro a b hab
      by_cases ha : a.val < m₁ <;> by_cases hb : b.val < m₁
      · simp only [σJ_fn, ha, hb, ↓reduceDIte] at hab
        have h := congrArg Fin.val (hτ₁_inj (Fin.castAdd_injective m₁ m₂ hab))
        exact Fin.ext h
      · simp only [σJ_fn, ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val hab; simp at this; omega
      · simp only [σJ_fn, ha, hb, ↓reduceDIte] at hab
        have := congrArg Fin.val hab; simp at this; omega
      · simp only [σJ_fn, ha, hb, ↓reduceDIte] at hab
        have h := congrArg Fin.val (hτ₂_inj (Fin.natAdd_injective m₂ m₁ hab))
        simp at h; exact Fin.ext (by omega)
    let σJ : Equiv.Perm (Fin (m₁ + m₂)) :=
      Equiv.ofBijective σJ_fn ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hσJ_inj, rfl⟩)
    let CJ : Finset (Edge (m₁ + m₂)) := tourEdges (by omega : 0 < m₁ + m₂) σJ
    -- Compute exact cost of CJ = ∑_{C₁} w₁ + ∑_{C₂} w₂ + 2 * M!
    have hCJ_cost : ∑ e ∈ CJ, w_join e = (∑ e ∈ C₁, w₁ e) + (∑ e ∈ C₂, w₂ e) + 2 * M := by
      have hsum_tour : ∀ {N : ℕ} (hN : 3 ≤ N) (σ : Equiv.Perm (Fin N)) (w : Edge N → ℝ),
          ∑ e ∈ tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hN) σ, w e =
          ∑ i : Fin N, edgeCost w (σ i) (σ (nextFin (by omega) i)) := by
        intro N hN σ w
        rw [tourEdges_eq_image hN σ, Finset.sum_image (fun a _ b _ h => tourStepEdge_injective hN σ h)]
        refine Finset.sum_congr rfl fun i _ => ?_
        exact edgeCost_mkEdge w _ _ _
      rw [hC₁_eq, hC₂_eq, hsum_tour (by omega) σJ w_join,
          hsum_tour (by omega) σ₁ w₁, hsum_tour (by omega) σ₂ w₂]
      -- Split ∑_{Fin (m₁ + m₂)} into left Fin m₁ and right Fin m₂!
      rw [Fin.sum_univ_add]
      -- Split ∑_{Fin (m₁ + 1)} into 0 and Fin m₁ (succ), and ∑_{Fin (m₂ + 1)} into 0 and Fin m₂ (succ)!
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      -- On the left (j : Fin m₁):
      --   if j.val < m₁ - 1: edgeCost w_join (σJ (castAdd j)) (σJ (castAdd (j+1))) = edgeCost w₁ (σ₁ j.succ) (σ₁ (nextFin j.succ))
      --   if j.val = m₁ - 1: edgeCost w_join (castAdd u₂) (natAdd w₁v) = edgeCost w₁ (σ₁ m₁) p + edgeCost w₂ (σ₂ 1) q + M
      have hleft_step : ∀ j : Fin m₁,
          edgeCost w_join (σJ (Fin.castAdd m₂ j)) (σJ (nextFin (by omega) (Fin.castAdd m₂ j))) =
          if hj : j.val + 1 < m₁ then
            edgeCost w₁ (σ₁ j.succ) (σ₁ (nextFin (by omega) j.succ))
          else
            edgeCost w₁ (σ₁ ⟨m₁, by omega⟩) p + edgeCost w₂ (σ₂ ⟨1, by omega⟩) q + M := by
        intro j
        rw [hedgeCost_join _ _ (fun h => nextFin_ne_self (by omega) _ (σJ.injective h))]
        have hcur : σJ (Fin.castAdd m₂ j) = Fin.castAdd m₂ (τ₁ j) := by
          change σJ_fn (Fin.castAdd m₂ j) = _; simp [σJ_fn, j.isLt]
        by_cases hj : j.val + 1 < m₁
        · rw [dif_pos hj]
          have hnxt_idx : nextFin (by omega) (Fin.castAdd m₂ j) = Fin.castAdd m₂ ⟨j.val + 1, hj⟩ :=
            Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt (by omega : j.val + 1 < m₁ + m₂)])
          have hnxt : σJ (nextFin (by omega) (Fin.castAdd m₂ j)) = Fin.castAdd m₂ (τ₁ ⟨j.val + 1, hj⟩) := by
            rw [hnxt_idx]; change σJ_fn _ = _; simp [σJ_fn, hj]
          rw [hcur, hnxt, hLL, hτ₁_spec j, hτ₁_spec ⟨j.val + 1, hj⟩]
          have hns : nextFin (by omega : 0 < m₁ + 1) j.succ = (⟨j.val + 1, hj⟩ : Fin m₁).succ :=
            Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < m₁ + 1)])
          rw [hns]
        · rw [dif_neg hj]
          have hjeq : j = ⟨m₁ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hnxt_idx : nextFin (by omega) (Fin.castAdd m₂ j) = Fin.natAdd m₁ ⟨0, by omega⟩ :=
            Fin.ext (by
              simp only [nextFin, Fin.val_castAdd, Fin.val_natAdd, add_zero]
              rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < m₁ + m₂)]; omega)
          have hnxt : σJ (nextFin (by omega) (Fin.castAdd m₂ j)) = Fin.natAdd m₁ w₁v := by
            rw [hnxt_idx]; change σJ_fn _ = _
            have hnot : ¬ (m₁ + 0 < m₁) := by omega
            simp only [σJ_fn, Fin.val_natAdd, hnot, ↓reduceDIte]
            have h0 : (⟨m₁ + 0 - m₁, by omega⟩ : Fin m₂) = ⟨0, by omega⟩ := Fin.ext (by simp)
            rw [h0, hτ₂_0]
          rw [hcur, hnxt, hjeq, hτ₁_last, hLR, hs_u₂, ht_w₁]
          rw [← hσ₁m, ← hσ₂1]
          ring
      have hright_step : ∀ j : Fin m₂,
          edgeCost w_join (σJ (Fin.natAdd m₁ j)) (σJ (nextFin (by omega) (Fin.natAdd m₁ j))) =
          if hj : j.val + 1 < m₂ then
            edgeCost w₂ (σ₂ j.succ) (σ₂ (nextFin (by omega) j.succ))
          else
            edgeCost w₁ (σ₁ ⟨1, by omega⟩) p + edgeCost w₂ (σ₂ ⟨m₂, by omega⟩) q + M := by
        intro j
        rw [hedgeCost_join _ _ (fun h => nextFin_ne_self (by omega) _ (σJ.injective h))]
        have hcur : σJ (Fin.natAdd m₁ j) = Fin.natAdd m₁ (τ₂ j) := by
          change σJ_fn (Fin.natAdd m₁ j) = _
          have hnot : ¬ (m₁ + j.val < m₁) := by omega
          simp only [σJ_fn, Fin.val_natAdd, hnot, ↓reduceDIte]
          have h0 : (⟨m₁ + j.val - m₁, by omega⟩ : Fin m₂) = j := Fin.ext (by simp)
          rw [h0]
        by_cases hj : j.val + 1 < m₂
        · rw [dif_pos hj]
          have hnxt_idx : nextFin (by omega) (Fin.natAdd m₁ j) = Fin.natAdd m₁ ⟨j.val + 1, hj⟩ :=
            Fin.ext (by
              simp only [nextFin, Fin.val_natAdd]
              rw [Nat.mod_eq_of_lt (by omega : m₁ + j.val + 1 < m₁ + m₂)]; omega)
          have hnxt : σJ (nextFin (by omega) (Fin.natAdd m₁ j)) = Fin.natAdd m₁ (τ₂ ⟨j.val + 1, hj⟩) := by
            rw [hnxt_idx]; change σJ_fn _ = _
            have hnot : ¬ (m₁ + (j.val + 1) < m₁) := by omega
            simp only [σJ_fn, Fin.val_natAdd, hnot, ↓reduceDIte]
            have h0 : (⟨m₁ + (j.val + 1) - m₁, by omega⟩ : Fin m₂) = ⟨j.val + 1, hj⟩ := Fin.ext (by simp)
            rw [h0]
          rw [hcur, hnxt, hRR, hτ₂_spec j, hτ₂_spec ⟨j.val + 1, hj⟩]
          have hns : nextFin (by omega : 0 < m₂ + 1) j.succ = (⟨j.val + 1, hj⟩ : Fin m₂).succ :=
            Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt (by omega : j.val + 1 + 1 < m₂ + 1)])
          rw [hns]
        · rw [dif_neg hj]
          have hjeq : j = ⟨m₂ - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hnxt_idx : nextFin (by omega) (Fin.natAdd m₁ j) = Fin.castAdd m₂ ⟨0, by omega⟩ :=
            Fin.ext (by
              simp only [nextFin, Fin.val_natAdd, Fin.val_castAdd]
              have : m₁ + j.val + 1 = m₁ + m₂ := by omega
              rw [this, Nat.mod_self])
          have hnxt : σJ (nextFin (by omega) (Fin.natAdd m₁ j)) = Fin.castAdd m₂ u₁ := by
            rw [hnxt_idx]; change σJ_fn _ = _
            simp only [σJ_fn, Fin.val_castAdd, show 0 < m₁ by omega, ↓reduceDIte, hτ₁_0]
          rw [hcur, hnxt, hjeq, hτ₂_last, hRL, hs_u₁, ht_w₂]
          rw [← hσ₁1, ← hσ₂m]
          ring
      -- Separate the last term (j = m - 1) from each sum over Fin m₁ and Fin m₂!
      have hsum_split : ∀ {k : ℕ} (hk : 1 ≤ k) (f : Fin k → ℝ),
          ∑ j : Fin k, f j = f ⟨k - 1, by omega⟩ + ∑ j ∈ Finset.univ.erase ⟨k - 1, by omega⟩, f j := by
        intro k hk f; rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
      rw [Finset.sum_congr rfl (fun j _ => hleft_step j),
          Finset.sum_congr rfl (fun j _ => hright_step j)]
      rw [hsum_split (by omega : 1 ≤ m₁), hsum_split (by omega : 1 ≤ m₂)]
      conv_rhs =>
        rw [hsum_split (by omega : 1 ≤ m₁) (fun j : Fin m₁ => edgeCost w₁ (σ₁ j.succ) (σ₁ (nextFin (by omega) j.succ))),
            hsum_split (by omega : 1 ≤ m₂) (fun j : Fin m₂ => edgeCost w₂ (σ₂ j.succ) (σ₂ (nextFin (by omega) j.succ)))]
      have hlast₁ : ¬ ((⟨m₁ - 1, by omega⟩ : Fin m₁).val + 1 < m₁) := by simp; omega
      have hlast₂ : ¬ ((⟨m₂ - 1, by omega⟩ : Fin m₂).val + 1 < m₂) := by simp; omega
      rw [dif_neg hlast₁, dif_neg hlast₂]
      have hrem₁ : ∑ j ∈ Finset.univ.erase (⟨m₁ - 1, by omega⟩ : Fin m₁),
          (if hj : j.val + 1 < m₁ then edgeCost w₁ (σ₁ j.succ) (σ₁ (nextFin (by omega) j.succ))
           else edgeCost w₁ (σ₁ ⟨m₁, by omega⟩) p + edgeCost w₂ (σ₂ ⟨1, by omega⟩) q + M) =
          ∑ j ∈ Finset.univ.erase (⟨m₁ - 1, by omega⟩ : Fin m₁),
            edgeCost w₁ (σ₁ j.succ) (σ₁ (nextFin (by omega) j.succ)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ ⟨m₁ - 1, by omega⟩ := Finset.ne_of_mem_erase hj
        have hlt : j.val + 1 < m₁ := by have := Fin.val_ne_of_ne hne; simp at this; omega
        rw [dif_pos hlt]
      have hrem₂ : ∑ j ∈ Finset.univ.erase (⟨m₂ - 1, by omega⟩ : Fin m₂),
          (if hj : j.val + 1 < m₂ then edgeCost w₂ (σ₂ j.succ) (σ₂ (nextFin (by omega) j.succ))
           else edgeCost w₁ (σ₁ ⟨1, by omega⟩) p + edgeCost w₂ (σ₂ ⟨m₂, by omega⟩) q + M) =
          ∑ j ∈ Finset.univ.erase (⟨m₂ - 1, by omega⟩ : Fin m₂),
            edgeCost w₂ (σ₂ j.succ) (σ₂ (nextFin (by omega) j.succ)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ ⟨m₂ - 1, by omega⟩ := Finset.ne_of_mem_erase hj
        have hlt : j.val + 1 < m₂ := by have := Fin.val_ne_of_ne hne; simp at this; omega
        rw [dif_pos hlt]
      rw [hrem₁, hrem₂]
      have h01_eq : nextFin (by omega : 0 < m₁ + 1) 0 = ⟨1, by omega⟩ :=
        Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt (by omega : 1 < m₁ + 1)])
      have h02_eq : nextFin (by omega : 0 < m₂ + 1) 0 = ⟨1, by omega⟩ :=
        Fin.ext (by simp [nextFin, Nat.mod_eq_of_lt (by omega : 1 < m₂ + 1)])
      have hm1_succ : (⟨m₁ - 1, by omega⟩ : Fin m₁).succ = ⟨m₁, by omega⟩ := Fin.ext (by simp; omega)
      have hm2_succ : (⟨m₂ - 1, by omega⟩ : Fin m₂).succ = ⟨m₂, by omega⟩ := Fin.ext (by simp; omega)
      have hm1_nxt : nextFin (by omega : 0 < m₁ + 1) ⟨m₁, by omega⟩ = 0 :=
        Fin.ext (by simp [nextFin])
      have hm2_nxt : nextFin (by omega : 0 < m₂ + 1) ⟨m₂, by omega⟩ = 0 :=
        Fin.ext (by simp [nextFin])
      rw [h01_eq, h02_eq, hm1_succ, hm2_succ, hm1_nxt, hm2_nxt, hσ₁0, hσ₂0,
          edgeCost_symm w₁ p (σ₁ ⟨1, by omega⟩), edgeCost_symm w₂ q (σ₂ ⟨1, by omega⟩)]
      ring
    -- Dual lower bound via lifted cuts of 𝒯₁, 𝒯₂ and the bridge cut rightSet!
    refine ⟨CJ, ⟨σJ, rfl⟩, fun x hx => ?_⟩
    rw [hCJ_cost, ← hdual₁, ← hdual₂]
    -- Lift any subset A ⊆ Fin (m₁ + 1) to Fin (m₁ + m₂) putting all of Fin m₂ on p's side!
    let lift₁ (A : Finset (Fin (m₁ + 1))) : Finset (Fin (m₁ + m₂)) :=
      Finset.univ.filter fun v =>
        if hv : v.val < m₁ then p.succAbove ⟨v.val, hv⟩ ∈ A else p ∈ A
    let lift₂ (B : Finset (Fin (m₂ + 1))) : Finset (Fin (m₁ + m₂)) :=
      Finset.univ.filter fun v =>
        if hv : v.val < m₁ then q ∈ B else q.succAbove ⟨v.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hv) v.isLt⟩ ∈ B
    let rightSet : Finset (Fin (m₁ + m₂)) := Finset.univ.filter fun v => ¬ v.val < m₁
    -- Canonicalized cut P₁ s = {0} if s = nonroot else s (has identical cutVec to s!)
    let P₁ (s : Finset (Fin (m₁ + 1))) : Finset (Fin (m₁ + 1)) := if s = nonroot then {0} else s
    let P₂ (s : Finset (Fin (m₂ + 1))) : Finset (Fin (m₂ + 1)) := if s = nonroot then {0} else s
    have hP₁_cut : ∀ s e, cutVec (P₁ s) e = cutVec s e := fun s e => by
      unfold P₁; split_ifs with h
      · subst h; unfold cutVec; simp [nonroot]; by_cases h1 : e.1.1 = 0 <;> by_cases h2 : e.1.2 = 0 <;> simp [h1, h2]
      · rfl
    have hP₂_cut : ∀ s e, cutVec (P₂ s) e = cutVec s e := fun s e => by
      unfold P₂; split_ifs with h
      · subst h; unfold cutVec; simp [nonroot]; by_cases h1 : e.1.1 = 0 <;> by_cases h2 : e.1.2 = 0 <;> simp [h1, h2]
      · rfl
    have hP₁_sp : ∀ i : Fin (m₁ + 1), P₁ (sp₁ i) = {i} := fun i => by
      unfold P₁ sp₁; by_cases hi : i = 0
      · subst hi; simp
      · have hne : ({i} : Finset (Fin (m₁ + 1))) ≠ nonroot := by
          intro heq
          have hcard := congrArg Finset.card heq
          rw [Finset.card_singleton, card_nonroot] at hcard; omega
        simp [hi, hne]
    have hP₂_sp : ∀ j : Fin (m₂ + 1), P₂ (sp₂ j) = {j} := fun j => by
      unfold P₂ sp₂; by_cases hj : j = 0
      · subst hj; simp
      · have hne : ({j} : Finset (Fin (m₂ + 1))) ≠ nonroot := by
          intro heq
          have hcard := congrArg Finset.card heq
          rw [Finset.card_singleton, card_nonroot] at hcard; omega
        simp [hj, hne]
    have hlift₁_p : lift₁ (P₁ (sp₁ p)) = rightSet := by
      rw [hP₁_sp p]; ext v; simp only [lift₁, rightSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      split_ifs with hv
      · simp [p.succAbove_ne, hv]
      · simp [Nat.le_of_not_lt hv]
    have hlift₂_q_cut : ∀ e : Edge (m₁ + m₂), cutVec (lift₂ (P₂ (sp₂ q))) e = cutVec rightSet e := by
      intro e; rw [hP₂_sp q]
      have hl : lift₂ {q} = Finset.univ.filter fun v : Fin (m₁ + m₂) => v.val < m₁ := by
        ext v; simp only [lift₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        split_ifs with hv
        · simp [hv]
        · simp [q.succAbove_ne, Nat.le_of_not_lt hv]
      rw [hl]; unfold cutVec rightSet
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : e.1.1.val < m₁ <;> by_cases h2 : e.1.2.val < m₁ <;> simp [h1, h2]
    -- Helper: cutVec of lift₁ A and lift₂ B on any edge e : Edge (m₁ + m₂)!
    have hcut_lift : ∀ e : Edge (m₁ + m₂),
        (∑ s ∈ allSplits 𝒯₁, len₁ s * cutVec (lift₁ (P₁ s)) e) +
        (∑ r ∈ allSplits 𝒯₂, len₂ r * cutVec (lift₂ (P₂ r)) e) +
        M * cutVec rightSet e ≤ w_join e := by
      intro e
      have hcut_sym : ∀ {N : ℕ} (A : Finset (Fin N)) (a b : Fin N) (hab : a ≠ b),
          (if (a ∈ A) ≠ (b ∈ A) then (1 : ℝ) else 0) = cutVec A (mkEdge a b hab) := by
        intro N A a b hab; unfold cutVec mkEdge
        by_cases hlt : a < b
        · simp [hlt]
        · simp only [hlt, ↓reduceDIte]; rw [if_congr ne_comm rfl rfl]
      by_cases h2 : e.1.2.val < m₁
      · -- Left-left edge!
        have h1 : e.1.1.val < m₁ := lt_trans (Fin.lt_def.mp e.2) h2
        let u₁' : Fin m₁ := ⟨e.1.1.val, h1⟩
        let u₂' : Fin m₁ := ⟨e.1.2.val, h2⟩
        have hu12' : u₁' ≠ u₂' := fun h => ne_of_lt e.2 (by have hv := congrArg Fin.val h; exact Fin.ext hv)
        let e₁ := mkEdge (p.succAbove u₁') (p.succAbove u₂') (fun h => hu12' (p.succAbove_right_injective h))
        have hS1 : ∑ s ∈ allSplits 𝒯₁, len₁ s * cutVec (lift₁ (P₁ s)) e = laminarDist 𝒯₁ len₁ e₁ := by
          unfold laminarDist
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hP₁_cut s e₁]
          congr 1
          simp only [cutVec, lift₁, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, ↓reduceDIte]
          exact hcut_sym (P₁ s) (p.succAbove u₁') (p.succAbove u₂') _
        have hS2 : ∑ r ∈ allSplits 𝒯₂, len₂ r * cutVec (lift₂ (P₂ r)) e = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          have hc0 : cutVec (lift₂ (P₂ r)) e = 0 := by
            simp [cutVec, lift₂, h1, h2]
          simp [hc0]
        have hS3 : cutVec rightSet e = 0 := by simp [cutVec, rightSet, not_le.mpr h1, not_le.mpr h2]
        have hw : w_join e = w₁ e₁ := by
          change joinCostFn e.1.1 e.1.2 = _
          simp only [joinCostFn, h1, h2, ↓reduceDIte]
          exact (edgeCost_mkEdge w₁ _ _ _).symm
        rw [hS1, hS2, hS3, hw, mul_zero, add_zero, add_zero]
        exact hle₁ e₁
      · by_cases h1 : e.1.1.val < m₁
        · -- Cross-edge!
          let u' : Fin m₁ := ⟨e.1.1.val, h1⟩
          let v' : Fin m₂ := ⟨e.1.2.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) e.1.2.isLt⟩
          let e₁ := mkEdge (p.succAbove u') p (p.succAbove_ne u')
          let e₂ := mkEdge (q.succAbove v') q (q.succAbove_ne v')
          have hS1 : ∑ s ∈ allSplits 𝒯₁, len₁ s * cutVec (lift₁ (P₁ s)) e = laminarDist 𝒯₁ len₁ e₁ := by
            unfold laminarDist
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← hP₁_cut s e₁]
            congr 1
            simp only [cutVec, lift₁, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, ↓reduceDIte]
            exact hcut_sym (P₁ s) (p.succAbove u') p _
          have hS2 : ∑ r ∈ allSplits 𝒯₂, len₂ r * cutVec (lift₂ (P₂ r)) e = laminarDist 𝒯₂ len₂ e₂ := by
            unfold laminarDist
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← hP₂_cut r e₂]
            congr 1
            simp only [cutVec, lift₂, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, ↓reduceDIte]
            have hsym_ne : ((q ∈ P₂ r) ≠ (q.succAbove v' ∈ P₂ r)) ↔ ((q.succAbove v' ∈ P₂ r) ≠ (q ∈ P₂ r)) := ne_comm
            rw [if_congr hsym_ne rfl rfl]
            exact hcut_sym (P₂ r) (q.succAbove v') q _
          have hS3 : cutVec rightSet e = 1 := by simp [cutVec, rightSet, not_le.mpr h1, Nat.le_of_not_lt h2]
          have hw : w_join e = w₁ e₁ + w₂ e₂ + M + ε * (s u' - t v') ^ 2 := by
            change joinCostFn e.1.1 e.1.2 = _
            simp only [joinCostFn, h1, h2, ↓reduceDIte]
            rw [edgeCost_mkEdge w₁, edgeCost_mkEdge w₂]
          rw [hS1, hS2, hS3, hw, mul_one]
          have hsq : 0 ≤ ε * (s u' - t v') ^ 2 := mul_nonneg (le_of_lt hε_pos) (sq_nonneg _)
          linarith [hle₁ e₁, hle₂ e₂]
        · -- Right-right edge!
          let v₁' : Fin m₂ := ⟨e.1.1.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) e.1.1.isLt⟩
          let v₂' : Fin m₂ := ⟨e.1.2.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h2) e.1.2.isLt⟩
          have hv12' : v₁' ≠ v₂' := fun h => ne_of_lt e.2 (Fin.ext (by have := congrArg Fin.val h; simp [v₁', v₂'] at this; omega))
          let e₂ := mkEdge (q.succAbove v₁') (q.succAbove v₂') (fun h => hv12' (q.succAbove_right_injective h))
          have hS1 : ∑ s ∈ allSplits 𝒯₁, len₁ s * cutVec (lift₁ (P₁ s)) e = 0 := by
            refine Finset.sum_eq_zero fun s _ => ?_
            have hc0 : cutVec (lift₁ (P₁ s)) e = 0 := by simp [cutVec, lift₁, h1, h2]
            simp [hc0]
          have hS2 : ∑ r ∈ allSplits 𝒯₂, len₂ r * cutVec (lift₂ (P₂ r)) e = laminarDist 𝒯₂ len₂ e₂ := by
            unfold laminarDist
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← hP₂_cut r e₂]
            congr 1
            simp only [cutVec, lift₂, Finset.mem_filter, Finset.mem_univ, true_and, h1, h2, ↓reduceDIte]
            exact hcut_sym (P₂ r) (q.succAbove v₁') (q.succAbove v₂') _
          have hS3 : cutVec rightSet e = 0 := by simp [cutVec, rightSet, Nat.le_of_not_lt h1, Nat.le_of_not_lt h2]
          have hw : w_join e = w₂ e₂ := by
            change joinCostFn e.1.1 e.1.2 = _
            simp only [joinCostFn, h1, h2, ↓reduceDIte]
            exact (edgeCost_mkEdge w₂ _ _ _).symm
          rw [hS1, hS2, hS3, hw, mul_zero, zero_add, add_zero]
          exact hle₂ e₂
    -- Now multiply by x e ≥ 0, sum over e, and group bridge weight!
    have hsp₁_mem : sp₁ p ∈ allSplits 𝒯₁ := by
      unfold sp₁; split_ifs with h
      · exact nonroot_mem_allSplits 𝒯₁
      · exact singleton_mem_allSplits 𝒯₁ h
    have hsp₂_mem : sp₂ q ∈ allSplits 𝒯₂ := by
      unfold sp₂; split_ifs with h
      · exact nonroot_mem_allSplits 𝒯₂
      · exact singleton_mem_allSplits 𝒯₂ h
    have hcut_eval : ∀ A : Finset (Fin (m₁ + m₂)),
        ∑ e : Edge (m₁ + m₂), cutVec A e * x e = ∑ e ∈ cutEdges A, x e := fun A => by
      simp only [cutVec, cutEdges, ite_mul, one_mul, zero_mul, Finset.sum_filter]
    -- Each lifted cut in (allSplits 𝒯₁).erase (sp₁ p) satisfies `2 * len₁ S ≤ len₁ S * x(δ lift₁ (P₁ S))`!
    have hterm₁ : ∀ S ∈ (allSplits 𝒯₁).erase (sp₁ p),
        2 * len₁ S ≤ len₁ S * ∑ e : Edge (m₁ + m₂), cutVec (lift₁ (P₁ S)) e * x e := by
      intro S hS
      rw [hcut_eval]
      have hS_ne : S ≠ sp₁ p := Finset.ne_of_mem_erase hS
      have hS_all : S ∈ allSplits 𝒯₁ := Finset.mem_of_mem_erase hS
      rcases Finset.mem_union.mp hS_all with hp | hi
      · -- Pendant split ≠ sp₁ p -> lift₁ (P₁ S) is a singleton {castAdd u}!
        have hex : ∃ i : Fin (m₁ + 1), S = sp₁ i ∧ i ≠ p := by
          rcases Finset.mem_insert.mp hp with rfl | himg
          · exact ⟨0, by simp [sp₁], fun h => hS_ne (by simp [sp₁, h])⟩
          · rcases Finset.mem_image.mp himg with ⟨i, hi, rfl⟩
            have hi0 : i ≠ 0 := mem_nonroot_iff.mp hi
            exact ⟨i, by simp [sp₁, hi0], fun h => hS_ne (by subst h; simp [sp₁, hi0])⟩
        obtain ⟨i, rfl, hip⟩ := hex
        obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hip
        have hl_sing : lift₁ (P₁ (sp₁ i)) = {Fin.castAdd m₂ u} := by
          rw [hP₁_sp i]; ext v
          simp only [lift₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          split_ifs with hv
          · constructor
            · intro h
              have hval : v.val = u.val := congrArg Fin.val (p.succAbove_right_injective (h.trans hu.symm))
              exact Fin.ext hval
            · rintro rfl; exact hu
          · exact ⟨fun h => False.elim (hip h.symm), fun h => by have := congrArg Fin.val h; simp at this; omega⟩
        rw [hl_sing, hx.2.1 (Fin.castAdd m₂ u)]; linarith
      · -- Internal split S ∈ 𝒯₁: len₁ S ≥ 0, lift₁ (P₁ S) is nonempty & proper!
        have hlen_nn : 0 ≤ len₁ S := hlen₁ S hi
        have hS_int : IsInternalSplit S := h𝒯₁.1 S hi
        have hP_eq : P₁ S = S := by
          unfold P₁; split_ifs with h
          · exfalso; subst h; have h1 := hS_int.2.2; rw [card_nonroot] at h1; omega
          · rfl
        rw [hP_eq]
        have hne : (lift₁ S).Nonempty := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have := hS_int.2.1; omega : 0 < S.card)
          by_cases hap : a = p
          · subst hap
            refine ⟨Fin.natAdd m₁ ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hnot : ¬ (m₁ + 0 < m₁) := by omega
            simp [hnot, ha]
          · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hap
            refine ⟨Fin.castAdd m₂ u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            simp [u.isLt, hu, ha]
        have hprop : lift₁ S ≠ Finset.univ := by
          have h0_not : (0 : Fin (m₁ + 1)) ∉ S := fun h =>
            (mem_nonroot_iff.mp (hS_int.1 h)) rfl
          intro heq
          by_cases hp0 : p = 0
          · subst hp0
            have hmem : Fin.natAdd m₁ ⟨0, by omega⟩ ∈ lift₁ S := heq ▸ Finset.mem_univ _
            have hnot : ¬ (m₁ + 0 < m₁) := by omega
            simp only [lift₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd, hnot, ↓reduceDIte] at hmem
            exact h0_not hmem
          · obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq (Ne.symm hp0)
            have hmem : Fin.castAdd m₂ u ∈ lift₁ S := heq ▸ Finset.mem_univ _
            simp only [lift₁, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd, u.isLt, ↓reduceDIte, hu] at hmem
            exact h0_not hmem
        have h2 := hx.2.2 (lift₁ S) hne hprop
        nlinarith
    have hterm₂ : ∀ r ∈ (allSplits 𝒯₂).erase (sp₂ q),
        2 * len₂ r ≤ len₂ r * ∑ e : Edge (m₁ + m₂), cutVec (lift₂ (P₂ r)) e * x e := by
      intro r hr
      rw [hcut_eval]
      have hr_ne : r ≠ sp₂ q := Finset.ne_of_mem_erase hr
      have hr_all : r ∈ allSplits 𝒯₂ := Finset.mem_of_mem_erase hr
      rcases Finset.mem_union.mp hr_all with hp | hi
      · have hex : ∃ j : Fin (m₂ + 1), r = sp₂ j ∧ j ≠ q := by
          rcases Finset.mem_insert.mp hp with rfl | himg
          · exact ⟨0, by simp [sp₂], fun h => hr_ne (by simp [sp₂, h])⟩
          · rcases Finset.mem_image.mp himg with ⟨j, hj, rfl⟩
            have hj0 : j ≠ 0 := mem_nonroot_iff.mp hj
            exact ⟨j, by simp [sp₂, hj0], fun h => hr_ne (by subst h; simp [sp₂, hj0])⟩
        obtain ⟨j, rfl, hjq⟩ := hex
        obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq hjq
        have hl_sing : lift₂ (P₂ (sp₂ j)) = {Fin.natAdd m₁ w} := by
          rw [hP₂_sp j]; ext v
          simp only [lift₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          split_ifs with hv
          · exact ⟨fun h => False.elim (hjq h.symm), fun h => by have := congrArg Fin.val h; simp at this; omega⟩
          · constructor
            · intro h
              have hval := congrArg Fin.val (q.succAbove_right_injective (h.trans hw.symm))
              simp at hval; exact Fin.ext (by simp; omega)
            · rintro rfl
              simp only [Fin.val_natAdd]
              have h0 : (⟨m₁ + w.val - m₁, by omega⟩ : Fin m₂) = w := Fin.ext (by simp)
              rw [h0]; exact hw
        rw [hl_sing, hx.2.1 (Fin.natAdd m₁ w)]; linarith
      · have hlen_nn : 0 ≤ len₂ r := hlen₂ r hi
        have hr_int : IsInternalSplit r := h𝒯₂.1 r hi
        have hP_eq : P₂ r = r := by
          unfold P₂; split_ifs with h
          · exfalso; subst h; have h1 := hr_int.2.2; rw [card_nonroot] at h1; omega
          · rfl
        rw [hP_eq]
        have hne : (lift₂ r).Nonempty := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have := hr_int.2.1; omega : 0 < r.card)
          by_cases haq : a = q
          · subst haq
            exact ⟨Fin.castAdd m₂ ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [show 0 < m₁ by omega, ha]⟩⟩
          · obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq haq
            refine ⟨Fin.natAdd m₁ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have hnot : ¬ (m₁ + w.val < m₁) := by omega
            simp only [Fin.val_natAdd, hnot, ↓reduceDIte]
            have h0 : (⟨m₁ + w.val - m₁, by omega⟩ : Fin m₂) = w := Fin.ext (by simp)
            rw [h0, hw]; exact ha
        have hprop : lift₂ r ≠ Finset.univ := by
          have h0_not : (0 : Fin (m₂ + 1)) ∉ r := fun h =>
            (mem_nonroot_iff.mp (hr_int.1 h)) rfl
          intro heq
          by_cases hq0 : q = 0
          · subst hq0
            have hmem : Fin.castAdd m₂ ⟨0, by omega⟩ ∈ lift₂ r := heq ▸ Finset.mem_univ _
            simp only [lift₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd,
              show 0 < m₁ by omega, ↓reduceDIte] at hmem
            exact h0_not hmem
          · obtain ⟨w, hw⟩ := Fin.exists_succAbove_eq (Ne.symm hq0)
            have hmem : Fin.natAdd m₁ w ∈ lift₂ r := heq ▸ Finset.mem_univ _
            have hnot : ¬ (m₁ + w.val < m₁) := by omega
            simp only [lift₂, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd, hnot, ↓reduceDIte] at hmem
            have h0 : (⟨m₁ + w.val - m₁, by omega⟩ : Fin m₂) = w := Fin.ext (by simp)
            rw [h0, hw] at hmem
            exact h0_not hmem
        have h2 := hx.2.2 (lift₂ r) hne hprop
        nlinarith
    have hright_ne : rightSet.Nonempty :=
      ⟨Fin.natAdd m₁ ⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    have hright_prop : rightSet ≠ Finset.univ := by
      intro heq
      have hmem : Fin.castAdd m₂ ⟨0, by omega⟩ ∈ rightSet := heq ▸ Finset.mem_univ _
      simp [rightSet] at hmem; omega
    have hterm_bridge : 2 * (len₁ (sp₁ p) + len₂ (sp₂ q) + M) ≤
        (len₁ (sp₁ p) + len₂ (sp₂ q) + M) * ∑ e : Edge (m₁ + m₂), cutVec rightSet e * x e := by
      rw [hcut_eval]
      have h2 := hx.2.2 rightSet hright_ne hright_prop
      nlinarith
    -- Assemble full sum bound!
    have hsum_ge :
        2 * ∑ s ∈ allSplits 𝒯₁, len₁ s + 2 * ∑ r ∈ allSplits 𝒯₂, len₂ r + 2 * M ≤
        ∑ e : Edge (m₁ + m₂),
          ((∑ s ∈ allSplits 𝒯₁, len₁ s * cutVec (lift₁ (P₁ s)) e) +
           (∑ r ∈ allSplits 𝒯₂, len₂ r * cutVec (lift₂ (P₂ r)) e) +
           M * cutVec rightSet e) * x e := by
      have hre : ∀ e : Edge (m₁ + m₂),
          ((∑ s ∈ allSplits 𝒯₁, len₁ s * cutVec (lift₁ (P₁ s)) e) +
           (∑ r ∈ allSplits 𝒯₂, len₂ r * cutVec (lift₂ (P₂ r)) e) +
           M * cutVec rightSet e) * x e =
          (∑ s ∈ (allSplits 𝒯₁).erase (sp₁ p), len₁ s * (cutVec (lift₁ (P₁ s)) e * x e)) +
          (∑ r ∈ (allSplits 𝒯₂).erase (sp₂ q), len₂ r * (cutVec (lift₂ (P₂ r)) e * x e)) +
          (len₁ (sp₁ p) + len₂ (sp₂ q) + M) * (cutVec rightSet e * x e) := by
        intro e
        rw [← Finset.add_sum_erase _ _ hsp₁_mem, ← Finset.add_sum_erase _ _ hsp₂_mem,
            hlift₁_p, hlift₂_q_cut e]
        simp only [add_mul, Finset.sum_mul, mul_assoc]
        ring
      simp_rw [hre, Finset.sum_add_distrib]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := (allSplits 𝒯₂).erase (sp₂ q)),
          ← Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
      have h1 := Finset.sum_le_sum hterm₁
      have h2 := Finset.sum_le_sum hterm₂
      rw [← Finset.mul_sum] at h1 h2
      rw [← Finset.add_sum_erase _ _ hsp₁_mem, ← Finset.add_sum_erase _ _ hsp₂_mem]
      linarith
    have hsum_le : ∑ e : Edge (m₁ + m₂),
        ((∑ s ∈ allSplits 𝒯₁, len₁ s * cutVec (lift₁ (P₁ s)) e) +
         (∑ r ∈ allSplits 𝒯₂, len₂ r * cutVec (lift₂ (P₂ r)) e) +
         M * cutVec rightSet e) * x e ≤ ∑ e : Edge (m₁ + m₂), w_join e * x e :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hcut_lift e) (hx.1 e)
    linarith

/-! ### Supporting Theorem (Section 5): Twisted Drawing Realizability and Exact Strict Uncrossing -/

/-- Quadratic edge costs `w(i, j) = (j - i)^2` for the twisted drawing `twistedRot m`. -/
def twistedCost {m : ℕ} (e : Edge m) : ℝ :=
  ((e.1.2.val : ℝ) - (e.1.1.val : ℝ)) ^ 2

/-- Parity-path tour permutation `0, 2, 4, ..., 5, 3, 1` on `Fin m` (`m ≥ 3`), attaining cost `4m - 6`. -/
def twistedTourFn (m : ℕ) (i : Fin m) : Fin m :=
  let eCount := (m + 1) / 2
  if h : i.val < eCount then
    ⟨2 * i.val, by omega⟩
  else
    ⟨2 * (m - 1 - i.val) + 1, by omega⟩

lemma twistedTourFn_val (m : ℕ) (i : Fin m) :
    (twistedTourFn m i).val =
      if i.val < (m + 1) / 2 then 2 * i.val else 2 * (m - 1 - i.val) + 1 := by
  unfold twistedTourFn; dsimp only; split_ifs <;> rfl

lemma twistedTourFn_injective (m : ℕ) : Function.Injective (twistedTourFn m) := by
  intro a b hab
  unfold twistedTourFn at hab
  by_cases ha : a.val < (m + 1) / 2 <;> by_cases hb : b.val < (m + 1) / 2
  · simp only [ha, hb, ↓reduceDIte] at hab
    have := congrArg Fin.val hab; dsimp at this; exact Fin.ext (by omega)
  · simp only [ha, hb, ↓reduceDIte] at hab
    have := congrArg Fin.val hab; simp at this; omega
  · simp only [ha, hb, ↓reduceDIte] at hab
    have := congrArg Fin.val hab; simp at this; omega
  · simp only [ha, hb, ↓reduceDIte] at hab
    have := congrArg Fin.val hab; simp at this; exact Fin.ext (by omega)

/-- **Section 5 Twisted Drawing Certificate:**
For every `m ≥ 3`, the twisted rotation system `twistedRot m` is valid and Kynčl-realizable
and admits strict uncrossing edge costs with an exact subtour relaxation. The proof uses
`twistedCost`, with the parity-path tour of cost `4m - 6` against the prefix-cut dual
`3(j - i) - 2`. -/
theorem twistedRot_realizable_and_exact_strict_uncrossing {m : ℕ} (hm : 3 ≤ m) :
    IsValidRotSys (twistedRot m) ∧
    IsKynclRealizable (twistedRot m) ∧
    ∃ w : Edge m → ℝ,
      StrictUncrossing (rotCross (twistedRot m)) w ∧
      IsSubtourExact hm w := by
  refine ⟨twistedRot_isValid m, twistedRot_isKynclRealizable m, twistedCost, ?_, ?_⟩
  · -- Strict uncrossing via algebraic identity on nested quadruples!
    have hev : ∀ a b : Fin m, a ≠ b → edgeCost twistedCost a b = ((b.val : ℝ) - (a.val : ℝ)) ^ 2 := by
      intro a b hab
      unfold edgeCost twistedCost mkEdge
      rw [dif_pos hab]
      split_ifs
      · rfl
      · ring
    intro e₁ e₂ hc
    have hdisj := (rotCross_isSimpleCrossingRel _).2 e₁ e₂ hc
    have htw := (rotCross_twistedRot_iff e₁ e₂).mp hc
    rw [hev _ _ hdisj.1, hev _ _ hdisj.2.2.2, hev _ _ hdisj.2.1, hev _ _ hdisj.2.2.1]
    unfold twistedCost
    have he1 : (e₁.1.1.val : ℝ) < (e₁.1.2.val : ℝ) := by exact_mod_cast e₁.2
    have he2 : (e₂.1.1.val : ℝ) < (e₂.1.2.val : ℝ) := by exact_mod_cast e₂.2
    rcases htw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (e₁.1.1.val : ℝ) < (e₂.1.1.val : ℝ) := by exact_mod_cast h1
      have h2' : (e₂.1.2.val : ℝ) < (e₁.1.2.val : ℝ) := by exact_mod_cast h2
      exact ⟨by nlinarith, by nlinarith⟩
    · have h1' : (e₂.1.1.val : ℝ) < (e₁.1.1.val : ℝ) := by exact_mod_cast h1
      have h2' : (e₁.1.2.val : ℝ) < (e₂.1.2.val : ℝ) := by exact_mod_cast h2
      exact ⟨by nlinarith, by nlinarith⟩
  · -- Exact subtour relaxation: parity-path tour has cost 4m - 6, matching prefix-cut dual!
    let τ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective (twistedTourFn m)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨twistedTourFn_injective m, rfl⟩)
    let C₀ := tourEdges (by omega : 0 < m) τ
    have hev : ∀ a b : Fin m, a ≠ b → edgeCost twistedCost a b = ((b.val : ℝ) - (a.val : ℝ)) ^ 2 := by
      intro a b hab
      unfold edgeCost twistedCost mkEdge
      rw [dif_pos hab]; split_ifs <;> ring
    have hC₀_val : ∑ e ∈ C₀, twistedCost e = 4 * (m : ℝ) - 6 := by
      dsimp only [C₀]
      rw [tourEdges_eq_image hm τ, Finset.sum_image (fun a _ b _ h => tourStepEdge_injective hm τ h)]
      let eCount := (m + 1) / 2
      have hstep : ∀ i : Fin m,
          twistedCost (tourStepEdge hm τ i) =
          if i.val = eCount - 1 ∨ i.val = m - 1 then (1 : ℝ) else 4 := by
        intro i
        unfold tourStepEdge
        rw [edgeCost_mkEdge twistedCost, hev _ _ (fun h => nextFin_ne_self (by omega) i (τ.injective h))]
        change ((twistedTourFn m (nextFin (by omega) i)).val - (twistedTourFn m i).val : ℝ) ^ 2 = _
        by_cases h1 : i.val = eCount - 1
        · rw [if_pos (Or.inl h1)]
          have hi_lt : i.val < (m + 1) / 2 := by omega
          have hnxt_val : (nextFin (by omega : 0 < m) i).val = eCount := by
            simp only [nextFin]; rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < m)]; omega
          have he_ge : ¬ eCount < (m + 1) / 2 := by omega
          rw [twistedTourFn_val, twistedTourFn_val, hnxt_val, if_pos hi_lt, if_neg he_ge]
          have hdiff : ((2 * (m - 1 - eCount) + 1 : ℕ) : ℝ) - ((2 * i.val : ℕ) : ℝ) = 1 ∨
                       ((2 * (m - 1 - eCount) + 1 : ℕ) : ℝ) - ((2 * i.val : ℕ) : ℝ) = -1 := by
            by_cases hpar : m % 2 = 0
            · left
              have heq : 2 * (m - 1 - eCount) + 1 = 2 * i.val + 1 := by omega
              rw [heq]; push_cast; ring
            · right
              have heq : 2 * i.val = 2 * (m - 1 - eCount) + 1 + 1 := by omega
              rw [heq]; push_cast; ring
          rcases hdiff with h | h <;> rw [h] <;> norm_num
        · by_cases h2 : i.val = m - 1
          · rw [if_pos (Or.inr h2)]
            have hm1_ge : ¬ m - 1 < (m + 1) / 2 := by omega
            have h0_lt : 0 < (m + 1) / 2 := by omega
            have hnxt_val : (nextFin (by omega : 0 < m) i).val = 0 := by
              simp only [nextFin]; have : i.val + 1 = m := by omega
              rw [this, Nat.mod_self]
            rw [twistedTourFn_val, twistedTourFn_val, hnxt_val, h2, if_pos h0_lt, if_neg hm1_ge]
            have : m - 1 - (m - 1) = 0 := by omega
            rw [this]; norm_num
          · rw [if_neg (by tauto)]
            have hnxt_val : (nextFin (by omega : 0 < m) i).val = i.val + 1 := by
              simp only [nextFin]; exact Nat.mod_eq_of_lt (by omega)
            by_cases hi_lt : i.val < (m + 1) / 2
            · have hnxt_lt : i.val + 1 < (m + 1) / 2 := by omega
              rw [twistedTourFn_val, twistedTourFn_val, hnxt_val, if_pos hi_lt, if_pos hnxt_lt]
              push_cast; ring
            · have hnxt_ge : ¬ i.val + 1 < (m + 1) / 2 := by omega
              rw [twistedTourFn_val, twistedTourFn_val, hnxt_val, if_neg hi_lt, if_neg hnxt_ge]
              have hsub : 2 * (m - 1 - i.val) + 1 = 2 * (m - 1 - (i.val + 1)) + 1 + 2 := by omega
              rw [hsub]; push_cast; ring
      simp_rw [hstep]
      let p1 : Fin m := ⟨eCount - 1, by omega⟩
      let p2 : Fin m := ⟨m - 1, by omega⟩
      have hp12 : p1 ≠ p2 := by intro h; have := congrArg Fin.val h; simp [p1, p2, eCount] at this; omega
      have hcard_pair : (Finset.univ.filter fun i : Fin m => i.val = eCount - 1 ∨ i.val = m - 1) = {p1, p2} := by
        ext i; simp [p1, p2, Fin.ext_iff]
      have hsum_ite : ∑ i : Fin m, (if i.val = eCount - 1 ∨ i.val = m - 1 then (1 : ℝ) else 4) =
          ∑ i : Fin m, (4 - if i.val = eCount - 1 ∨ i.val = m - 1 then (3 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
      rw [hsum_ite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.sum_filter, hcard_pair, Finset.sum_pair hp12]
      ring
    refine ⟨C₀, ⟨τ, rfl⟩, fun x hx => ?_⟩
    rw [hC₀_val]
    -- Prefix cuts P_k = {i | i.val < k + 1} for k : Fin (m - 1), weight 3; singletons {v}, weight -1!
    let P (k : Fin (m - 1)) : Finset (Fin m) := Finset.univ.filter fun i => i.val < k.val + 1
    have hdual_le : ∀ e : Edge m,
        (∑ k : Fin (m - 1), 3 * cutVec (P k) e) - (∑ v : Fin m, cutVec {v} e) ≤ twistedCost e := by
      intro e
      -- Count how many k : Fin (m - 1) satisfy cutVec (P k) e = 1: exactly e.1.2 - e.1.1!
      have hsum_P : ∑ k : Fin (m - 1), cutVec (P k) e = (e.1.2.val : ℝ) - (e.1.1.val : ℝ) := by
        have hfilt : (Finset.univ.filter fun k : Fin (m - 1) => (e.1.1 ∈ P k) ≠ (e.1.2 ∈ P k)) =
            Finset.univ.filter fun k : Fin (m - 1) => e.1.1.val ≤ k.val ∧ k.val < e.1.2.val := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          have hlt := Fin.lt_def.mp e.2
          constructor
          · intro h; by_contra hnot
            push Not at hnot
            by_cases h1 : k.val < e.1.1.val
            · exact h (propext ⟨fun ha => by omega, fun hb => by omega⟩)
            · have h2 : e.1.2.val ≤ k.val := hnot (by omega)
              exact h (propext ⟨fun _ => by omega, fun _ => by omega⟩)
          · rintro ⟨h1, h2⟩ heq
            have hA : e.1.1.val < k.val + 1 := by omega
            have hB : e.1.2.val < k.val + 1 := heq ▸ hA
            omega
        have hcard : (Finset.univ.filter fun k : Fin (m - 1) => e.1.1.val ≤ k.val ∧ k.val < e.1.2.val).card =
            e.1.2.val - e.1.1.val := by
          have hbij : (Finset.univ.filter fun k : Fin (m - 1) => e.1.1.val ≤ k.val ∧ k.val < e.1.2.val).image Fin.val =
              Finset.Ico e.1.1.val e.1.2.val := by
            ext t; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
            constructor
            · rintro ⟨k, hk, rfl⟩; exact hk
            · rintro ⟨h1, h2⟩
              exact ⟨⟨t, by omega⟩, ⟨h1, h2⟩, rfl⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
        simp only [cutVec, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
          mul_zero, add_zero, hfilt, hcard]
        have hlt : e.1.1.val ≤ e.1.2.val := le_of_lt e.2
        rw [Nat.cast_sub hlt]
      have hsum_v : ∑ v : Fin m, cutVec {v} e = 2 := by
        have hfilt : (Finset.univ.filter fun v : Fin m => (e.1.1 ∈ ({v} : Finset (Fin m))) ≠ (e.1.2 ∈ ({v} : Finset (Fin m)))) =
            {e.1.1, e.1.2} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Finset.mem_insert]
          have hne := ne_of_lt e.2
          by_cases h1 : e.1.1 = v <;> by_cases h2 : e.1.2 = v
          · exact False.elim (hne (h1.trans h2.symm))
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2, Ne.symm h1, Ne.symm h2]
        simp only [cutVec, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one,
          mul_zero, add_zero, hfilt, Finset.card_pair (ne_of_lt e.2)]
        norm_num
      rw [← Finset.mul_sum, hsum_P, hsum_v]
      unfold twistedCost
      -- d^2 - (3d - 2) = (d - 1)(d - 2) ≥ 0 for every integer d ≥ 1!
      have hd_nat : 1 ≤ e.1.2.val - e.1.1.val := by have := Fin.lt_def.mp e.2; omega
      have hprod : (0 : ℝ) ≤ (((e.1.2.val - e.1.1.val : ℕ) : ℝ) - 1) * (((e.1.2.val - e.1.1.val : ℕ) : ℝ) - 2) := by
        by_cases h1 : e.1.2.val - e.1.1.val = 1
        · rw [h1]; norm_num
        · have h2 : 2 ≤ e.1.2.val - e.1.1.val := by omega
          have h2r : (2 : ℝ) ≤ ((e.1.2.val - e.1.1.val : ℕ) : ℝ) := by exact_mod_cast h2
          nlinarith
      have hcast : ((e.1.2.val - e.1.1.val : ℕ) : ℝ) = (e.1.2.val : ℝ) - (e.1.1.val : ℝ) :=
        Nat.cast_sub (le_of_lt e.2)
      rw [hcast] at hprod
      nlinarith
    have hstep1 :
        ∑ e : Edge m, ((∑ k : Fin (m - 1), 3 * cutVec (P k) e) - (∑ v : Fin m, cutVec {v} e)) * x e ≤
        ∑ e : Edge m, twistedCost e * x e :=
      Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hdual_le e) (hx.1 e)
    have hstep2 :
        4 * (m : ℝ) - 6 ≤
        ∑ e : Edge m, ((∑ k : Fin (m - 1), 3 * cutVec (P k) e) - (∑ v : Fin m, cutVec {v} e)) * x e := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin m)))]
      have hP_lb : ∀ k : Fin (m - 1), (6 : ℝ) ≤ ∑ e : Edge m, 3 * cutVec (P k) e * x e := by
        intro k
        have hne : (P k).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        have hprop : P k ≠ Finset.univ := by
          intro heq
          have hm1 : (⟨m - 1, by omega⟩ : Fin m) ∈ P k := heq ▸ Finset.mem_univ _
          simp [P] at hm1; omega
        have h2 := hx.2.2 (P k) hne hprop
        have hsum : ∑ e : Edge m, 3 * cutVec (P k) e * x e = 3 * ∑ e ∈ cutEdges (P k), x e := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1; simp [cutVec, cutEdges, ite_mul, Finset.sum_filter]
        rw [hsum]; linarith
      have hv_eq : ∀ v : Fin m, ∑ e : Edge m, cutVec {v} e * x e = 2 := by
        intro v
        have hsum : ∑ e : Edge m, cutVec {v} e * x e = ∑ e ∈ cutEdges {v}, x e := by
          simp [cutVec, cutEdges, ite_mul, Finset.sum_filter]
        rw [hsum]; exact hx.2.1 v
      have hA : ∑ k : Fin (m - 1), (6 : ℝ) ≤ ∑ k : Fin (m - 1), ∑ e : Edge m, 3 * cutVec (P k) e * x e :=
        Finset.sum_le_sum fun k _ => hP_lb k
      have hB : ∑ v : Fin m, ∑ e : Edge m, cutVec {v} e * x e = 2 * (m : ℝ) := by
        simp_rw [hv_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hA_val : ∑ k : Fin (m - 1), (6 : ℝ) = 6 * ((m : ℝ) - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_sub (by omega : 1 ≤ m)]
        ring
      linarith
    linarith

/-! ### Core Theorem 6 (Section 5): Universal Order ≥ 32 Family with All Edges Crossed and No Plane Star-Plus-Tour -/

set_option maxHeartbeats 600000 in
private lemma order_ge_32_aux {k : ℕ} (hk : 18 ≤ k) :
    ∃ (R : RotSys ((k + 7) + 7)) (w : Edge ((k + 7) + 7) → ℝ),
      IsValidRotSys R ∧
      IsKynclRealizable R ∧
      StrictUncrossing (rotCross R) w ∧
      IsSubtourExact (by omega : 3 ≤ (k + 7) + 7) w ∧
      (∀ e : Edge ((k + 7) + 7), ∃ f : Edge ((k + 7) + 7), rotCross R e f) ∧
      (∀ (v : Fin ((k + 7) + 7)) (C : Finset (Edge ((k + 7) + 7))),
        IsTour (by omega : 3 ≤ (k + 7) + 7) C →
        ¬ IsPlane (rotCross R) (starEdges v ∪ C)) := by
  -- Step 1: Double-A8 join onto twistedRot (k + 2)!
  --   T  := twistedRot ((k + 1) + 1)
  --   R₁ := joinRot T (Fin.last (k + 1)) a8Rot 0   on Fin ((k + 1) + 7) = Fin (k + 8) = Fin ((k + 7) + 1)
  --   R₂ := joinRot R₁ 0 a8Rot 0                   on Fin ((k + 7) + 7)
  let T : RotSys ((k + 1) + 1) := twistedRot ((k + 1) + 1)
  obtain ⟨hT_val, hT_real, wT, hT_str, hT_ex⟩ :=
    twistedRot_realizable_and_exact_strict_uncrossing (by omega : 3 ≤ (k + 1) + 1)
  obtain ⟨hA_val, hA_real, hA_all, hA_str, hA_ex⟩ := a8_all_edges_crossed_exact_strict_uncrossing
  let R₁ : RotSys ((k + 1) + 7) := joinRot T (Fin.last (k + 1)) a8Rot 0
  obtain ⟨hR₁_val, hR₁_real, w₁, hR₁_str, hR₁_ex⟩ :=
    join_preserves_realizable_strict_uncrossing_and_subtour_exact
      (by omega : 2 ≤ k + 1) (by decide : 2 ≤ 7)
      hT_val hA_val hT_real hA_real hT_str hA_str hT_ex hA_ex
  -- Notice (k + 1) + 7 = (k + 7) + 1 definitionally? Not definitionally in ℕ!
  -- Actually (k + 1) + 7 = k + 8 and (k + 7) + 1 = k + 8 ARE definitionally equal!
  -- Let's verify: (k + 1) + 7 = Nat.succ (Nat.succ ... (k + 1)) = Nat.succ^8 k, and (k + 7) + 1 = Nat.succ^8 k!
  let R₁' : RotSys ((k + 7) + 1) := R₁
  let R₂ : RotSys ((k + 7) + 7) := joinRot R₁' 0 a8Rot 0
  obtain ⟨hR₂_val, hR₂_real, w₂, hR₂_str, hR₂_ex⟩ :=
    join_preserves_realizable_strict_uncrossing_and_subtour_exact
      (by omega : 2 ≤ k + 7) (by decide : 2 ≤ 7)
      hR₁_val hA_val hR₁_real hA_real hR₁_str hA_str hR₁_ex hA_ex
  -- Shared crossing characterizations for the two joins!
  -- Block M = {0, ..., k - 1}, Block A = {k, ..., k + 6}, Block B = {k + 7, ..., k + 13}!
  have hc₂ := joinRot_rotCross_cases hR₁_val hA_val (p := (0 : Fin ((k + 7) + 1))) (q := (0 : Fin 8))
  have hc₁ := joinRot_rotCross_cases hT_val hA_val (p := Fin.last (k + 1)) (q := (0 : Fin 8))
  -- Key helper 1: Every M-M edge (i, j) crosses every A-B edge (a, b)!
  have hMM_cross_AB : ∀ (i j : Fin k) (hij : i ≠ j) (a b : Fin 7),
      rotCross R₂
        (mkEdge (Fin.castAdd 7 ⟨i.val, by omega⟩) (Fin.castAdd 7 ⟨j.val, by omega⟩)
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))))
        (mkEdge (Fin.castAdd 7 ⟨k + a.val, by omega⟩) (Fin.natAdd (k + 7) b)
          (fun h => by have := congrArg Fin.val h; simp at this; omega)) := by
    intro i j hij a b
    -- Step through second join (Case 3: LL vs LR in R₂ -> R₁)!
    have h2 := (hc₂.2.2.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k + a.val, by omega⟩ b
      (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simpa using this)))).mpr
    apply h2
    -- Now goal is rotCross R₁' (mkEdge (i+1) (j+1)) (mkEdge (k+a+1) 0)!
    have h1 := (hc₁.2.2.1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨0, by omega⟩ a
      (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))).mpr
    have he1 : mkEdge ((0 : Fin ((k + 7) + 1)).succAbove ⟨i.val, by omega⟩)
        ((0 : Fin ((k + 7) + 1)).succAbove ⟨j.val, by omega⟩)
        (fun h => (fun h' => hij (Fin.ext (by have := congrArg Fin.val h'; simpa using this)))
          ((0 : Fin ((k + 7) + 1)).succAbove_right_injective h)) =
        mkEdge (Fin.castAdd 7 ⟨i.val + 1, by omega⟩) (Fin.castAdd 7 ⟨j.val + 1, by omega⟩)
          (fun h => (fun h' => hij (Fin.ext (by have := congrArg Fin.val h'; simp at this; omega)))
            (Fin.castAdd_injective (k + 1) 7 h)) := by
      congr 1 <;> exact Fin.ext (by simp [Fin.succAbove_zero])
    have he2 : mkEdge ((0 : Fin ((k + 7) + 1)).succAbove ⟨k + a.val, by omega⟩) 0
        ((0 : Fin ((k + 7) + 1)).succAbove_ne _) =
        mkEdge (Fin.castAdd 7 ⟨0, by omega⟩) (Fin.natAdd (k + 1) a)
          (fun h => by have := congrArg Fin.val h; simp at this; omega) := by
      have ha_eq : (0 : Fin ((k + 7) + 1)).succAbove ⟨k + a.val, by omega⟩ = Fin.natAdd (k + 1) a :=
        Fin.ext (by simp [Fin.succAbove_zero]; omega)
      have hgt : ¬ Fin.natAdd (k + 1) a < (0 : Fin ((k + 7) + 1)) := Fin.not_lt_zero _
      have hlt : Fin.castAdd 7 (⟨0, by omega⟩ : Fin (k + 1)) < Fin.natAdd (k + 1) a :=
        Fin.lt_def.mpr (by simp)
      apply Subtype.ext
      simp only [mkEdge, ha_eq, hgt, hlt, ↓reduceDIte]
      exact Prod.ext (Fin.ext rfl) rfl
    rw [he1, he2]
    apply h1
    -- Now goal is rotCross T (i+1, j+1) (0, k+1), which holds by rotCross_twistedRot_iff!
    rw [rotCross_twistedRot_iff]
    unfold twistedCross mkEdge
    have h0_lt : (Fin.last (k + 1)).succAbove ⟨0, by omega⟩ < Fin.last (k + 1) :=
      Fin.lt_def.mpr (by simp [Fin.succAbove_last])
    simp only [h0_lt, ↓reduceDIte]
    by_cases hlt : i < j
    · have hij' : (Fin.last (k + 1)).succAbove ⟨i.val + 1, by omega⟩ < (Fin.last (k + 1)).succAbove ⟨j.val + 1, by omega⟩ :=
        Fin.lt_def.mpr (by simp [Fin.succAbove_last]; exact Fin.lt_def.mp hlt)
      simp only [hij', ↓reduceDIte]
      right; exact ⟨Fin.lt_def.mpr (by simp [Fin.succAbove_last]),
                    Fin.lt_def.mpr (by simp [Fin.succAbove_last])⟩
    · have hji : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
      have hij' : ¬ (Fin.last (k + 1)).succAbove ⟨i.val + 1, by omega⟩ < (Fin.last (k + 1)).succAbove ⟨j.val + 1, by omega⟩ :=
        not_lt.mpr (le_of_lt (Fin.lt_def.mpr (by simp [Fin.succAbove_last]; exact Fin.lt_def.mp hji)))
      simp only [hij', ↓reduceDIte]
      right; exact ⟨Fin.lt_def.mpr (by simp [Fin.succAbove_last]),
                    Fin.lt_def.mpr (by simp [Fin.succAbove_last])⟩
  refine ⟨R₂, w₂, hR₂_val, hR₂_real, hR₂_str, hR₂_ex, ?_, ?_⟩
  -- Key helper 2: Every edge of R₂ is crossed!
  · intro e
    -- Helper: for any edge f of a8Rot, lift crossing partner into any join with a8Rot at 0!
    have ha8_cross_right : ∀ {m₁ : ℕ} {Ra : RotSys (m₁ + 1)} {pa : Fin (m₁ + 1)}
        (hVa : IsValidRotSys Ra) (u₀ : Fin m₁)
        (b₁ b₂ : Fin 7) (hb12 : b₁ ≠ b₂),
        ∃ g : Edge (m₁ + 7), rotCross (joinRot Ra pa a8Rot 0)
          (mkEdge (Fin.natAdd m₁ b₁) (Fin.natAdd m₁ b₂) (fun h => hb12 (Fin.natAdd_injective 7 m₁ h))) g := by
      intro m₁ Ra pa hVa u₀ b₁ b₂ hb12
      have hcj := joinRot_rotCross_cases hVa hA_val (p := pa) (q := (0 : Fin 8))
      let ea := mkEdge ((0 : Fin 8).succAbove b₁) ((0 : Fin 8).succAbove b₂)
        (fun h => hb12 ((0 : Fin 8).succAbove_right_injective h))
      obtain ⟨fa, hfa⟩ := hA_all ea
      by_cases h01 : fa.1.1 = 0
      · have h02 : fa.1.2 ≠ 0 := by rw [← h01]; exact ne_of_gt fa.2
        obtain ⟨b₃, hb₃⟩ := Fin.exists_succAbove_eq h02
        have hfa_eq : fa = mkEdge ((0 : Fin 8).succAbove b₃) 0 ((0 : Fin 8).succAbove_ne b₃) := by
          apply Subtype.ext; simp only [mkEdge, Fin.not_lt_zero, ↓reduceDIte]; exact Prod.ext h01 hb₃.symm
        rw [hfa_eq] at hfa
        exact ⟨_, (hcj.2.2.2.1 b₁ b₂ b₃ u₀ hb12).mpr hfa⟩
      · have h02 : fa.1.2 ≠ 0 := fun h => by
          have := fa.2; rw [h] at this; exact Fin.not_lt_zero _ this
        obtain ⟨b₃, hb₃⟩ := Fin.exists_succAbove_eq h01
        obtain ⟨b₄, hb₄⟩ := Fin.exists_succAbove_eq h02
        have hb34 : b₃ ≠ b₄ := fun h => ne_of_lt fa.2 (by rw [← hb₃, ← hb₄, h])
        have hfa_eq : fa = mkEdge ((0 : Fin 8).succAbove b₃) ((0 : Fin 8).succAbove b₄)
            (fun h => hb34 ((0 : Fin 8).succAbove_right_injective h)) := by
          apply Subtype.ext; simp [mkEdge, hb₃, hb₄, fa.2]
        rw [hfa_eq] at hfa
        exact ⟨_, (hcj.2.1 b₁ b₂ b₃ b₄ hb12 hb34).mpr hfa⟩
    have ha8_cross_spoke : ∀ {m₁ : ℕ} {Ra : RotSys (m₁ + 1)} {pa : Fin (m₁ + 1)}
        (hVa : IsValidRotSys Ra) (u : Fin m₁) (b : Fin 7),
        ∃ g : Edge (m₁ + 7), rotCross (joinRot Ra pa a8Rot 0)
          (mkEdge (Fin.castAdd 7 u) (Fin.natAdd m₁ b)
            (fun h => by have := congrArg Fin.val h; simp at this; omega)) g := by
      intro m₁ Ra pa hVa u b
      have hcj := joinRot_rotCross_cases hVa hA_val (p := pa) (q := (0 : Fin 8))
      let ea := mkEdge ((0 : Fin 8).succAbove b) 0 ((0 : Fin 8).succAbove_ne b)
      obtain ⟨fa, hfa⟩ := hA_all ea
      have hdisj := (rotCross_isSimpleCrossingRel a8Rot).2 ea fa hfa
      have h0_ea : ea.1.1 = 0 := by simp [ea, mkEdge, Fin.not_lt_zero]
      have h01 : fa.1.1 ≠ 0 := by rw [← h0_ea]; exact hdisj.1.symm
      have h02 : fa.1.2 ≠ 0 := by rw [← h0_ea]; exact hdisj.2.1.symm
      obtain ⟨b₁, hb₁⟩ := Fin.exists_succAbove_eq h01
      obtain ⟨b₂, hb₂⟩ := Fin.exists_succAbove_eq h02
      have hb12 : b₁ ≠ b₂ := fun h => ne_of_lt fa.2 (by rw [← hb₁, ← hb₂, h])
      have hfa_eq : fa = mkEdge ((0 : Fin 8).succAbove b₁) ((0 : Fin 8).succAbove b₂)
          (fun h => hb12 ((0 : Fin 8).succAbove_right_injective h)) := by
        apply Subtype.ext; simp [mkEdge, hb₁, hb₂, fa.2]
      rw [hfa_eq] at hfa
      exact ⟨_, (rotCross_isSimpleCrossingRel _).1 _ _
        ((hcj.2.2.2.1 b₁ b₂ b u hb12).mpr ((rotCross_isSimpleCrossingRel a8Rot).1 _ _ hfa))⟩
    -- Dispatch on where e.1.1 and e.1.2 lie!
    by_cases h2 : e.1.2.val < k + 7
    · have h1 : e.1.1.val < k + 7 := lt_trans (Fin.lt_def.mp e.2) h2
      by_cases h2m : e.1.2.val < k
      · -- Both endpoints in M! Crosses (A_0, B_0)!
        have h1m : e.1.1.val < k := lt_trans (Fin.lt_def.mp e.2) h2m
        have hij : (⟨e.1.1.val, h1m⟩ : Fin k) ≠ ⟨e.1.2.val, h2m⟩ :=
          fun h => ne_of_lt e.2 (by have hv := congrArg Fin.val h; exact Fin.ext hv)
        have he_eq : e = mkEdge (Fin.castAdd 7 (⟨e.1.1.val, h1⟩ : Fin (k + 7)))
            (Fin.castAdd 7 (⟨e.1.2.val, h2⟩ : Fin (k + 7)))
            (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))) := by
          apply Subtype.ext; simp [mkEdge, e.2]
        rw [he_eq]
        exact ⟨_, hMM_cross_AB ⟨e.1.1.val, h1m⟩ ⟨e.1.2.val, h2m⟩ hij 0 0⟩
      · -- e lies in R₁' \ {0} and touches block A! Lift crossing inside R₁' \ {0} to R₂!
        -- Helper: push any crossing in R₁' avoiding vertex 0 into R₂ via hc₂.1!
        have hlift_R1 : ∀ (u₁ u₂ u₃ u₄ : Fin (k + 7)) (h12 : u₁ ≠ u₂) (h34 : u₃ ≠ u₄),
            rotCross R₁'
              (mkEdge ((0 : Fin ((k + 7) + 1)).succAbove u₁) ((0 : Fin ((k + 7) + 1)).succAbove u₂)
                (fun h => h12 ((0 : Fin ((k + 7) + 1)).succAbove_right_injective h)))
              (mkEdge ((0 : Fin ((k + 7) + 1)).succAbove u₃) ((0 : Fin ((k + 7) + 1)).succAbove u₄)
                (fun h => h34 ((0 : Fin ((k + 7) + 1)).succAbove_right_injective h))) →
            ∃ f : Edge ((k + 7) + 7), rotCross R₂
              (mkEdge (Fin.castAdd 7 u₁) (Fin.castAdd 7 u₂) (fun h => h12 (Fin.castAdd_injective _ _ h))) f :=
          fun u₁ u₂ u₃ u₄ h12 h34 hrc => ⟨_, (hc₂.1 u₁ u₂ u₃ u₄ h12 h34).mpr hrc⟩
        by_cases h1m : e.1.1.val < k
        · -- e is M-A edge! Its R₁ image is a spoke (u_M, a) of the first A8 join!
          let u₁ : Fin (k + 7) := ⟨e.1.1.val, h1⟩
          let u₂ : Fin (k + 7) := ⟨e.1.2.val, h2⟩
          have h12 : u₁ ≠ u₂ := fun h => ne_of_lt e.2 (by have hv := congrArg Fin.val h; exact Fin.ext hv)
          have he_eq : e = mkEdge (Fin.castAdd 7 u₁) (Fin.castAdd 7 u₂)
              (fun h => h12 (Fin.castAdd_injective _ _ h)) := by
            apply Subtype.ext; simp [mkEdge, u₁, u₂, e.2]
          rw [he_eq]
          let a : Fin 7 := ⟨e.1.2.val - k, by omega⟩
          let uT : Fin (k + 1) := ⟨e.1.1.val + 1, by omega⟩
          let ea := mkEdge ((0 : Fin 8).succAbove a) 0 ((0 : Fin 8).succAbove_ne a)
          obtain ⟨fa, hfa⟩ := hA_all ea
          have hdisj := (rotCross_isSimpleCrossingRel a8Rot).2 ea fa hfa
          have h0_ea : ea.1.1 = 0 := by simp [ea, mkEdge, Fin.not_lt_zero]
          obtain ⟨b₁, hb₁⟩ := Fin.exists_succAbove_eq (show fa.1.1 ≠ 0 by rw [← h0_ea]; exact hdisj.1.symm)
          obtain ⟨b₂, hb₂⟩ := Fin.exists_succAbove_eq (show fa.1.2 ≠ 0 by rw [← h0_ea]; exact hdisj.2.1.symm)
          have hb12 : b₁ ≠ b₂ := fun h => ne_of_lt fa.2 (by rw [← hb₁, ← hb₂, h])
          have hfa_eq : fa = mkEdge ((0 : Fin 8).succAbove b₁) ((0 : Fin 8).succAbove b₂)
              (fun h => hb12 ((0 : Fin 8).succAbove_right_injective h)) := by
            apply Subtype.ext; simp [mkEdge, hb₁, hb₂, fa.2]
          rw [hfa_eq] at hfa
          have hrc1 := (rotCross_isSimpleCrossingRel _).1 _ _
            ((hc₁.2.2.2.1 b₁ b₂ a uT hb12).mpr ((rotCross_isSimpleCrossingRel a8Rot).1 _ _ hfa))
          let u₃ : Fin (k + 7) := ⟨k + b₁.val, by omega⟩
          let u₄ : Fin (k + 7) := ⟨k + b₂.val, by omega⟩
          have h34 : u₃ ≠ u₄ := fun h => hb12 (Fin.ext (by have := congrArg Fin.val h; simp [u₃, u₄] at this; omega))
          apply hlift_R1 u₁ u₂ u₃ u₄ h12 h34
          have h1' : (0 : Fin ((k + 7) + 1)).succAbove u₁ = Fin.castAdd 7 uT :=
            Fin.ext (by rw [Fin.succAbove_zero]; rfl)
          have h2' : (0 : Fin ((k + 7) + 1)).succAbove u₂ = Fin.natAdd (k + 1) a :=
            Fin.ext (by rw [Fin.succAbove_zero]; simp [u₂, a]; omega)
          have h3' : (0 : Fin ((k + 7) + 1)).succAbove u₃ = Fin.natAdd (k + 1) b₁ :=
            Fin.ext (by rw [Fin.succAbove_zero]; simp [u₃]; omega)
          have h4' : (0 : Fin ((k + 7) + 1)).succAbove u₄ = Fin.natAdd (k + 1) b₂ :=
            Fin.ext (by rw [Fin.succAbove_zero]; simp [u₄]; omega)
          simp only [h1', h2', h3', h4']; exact hrc1
        · -- e is A-A edge! Its crossing partner in R₁ using u₀ = ⟨1, _⟩ ∈ M avoids 0!
          let u₁ : Fin (k + 7) := ⟨e.1.1.val, h1⟩
          let u₂ : Fin (k + 7) := ⟨e.1.2.val, h2⟩
          have h12 : u₁ ≠ u₂ := fun h => ne_of_lt e.2 (by have hv := congrArg Fin.val h; exact Fin.ext hv)
          have he_eq : e = mkEdge (Fin.castAdd 7 u₁) (Fin.castAdd 7 u₂)
              (fun h => h12 (Fin.castAdd_injective _ _ h)) := by
            apply Subtype.ext; simp [mkEdge, u₁, u₂, e.2]
          rw [he_eq]
          let a₁ : Fin 7 := ⟨e.1.1.val - k, by omega⟩
          let a₂ : Fin 7 := ⟨e.1.2.val - k, by omega⟩
          have ha12 : a₁ ≠ a₂ := fun h => h12 (Fin.ext (by have := congrArg Fin.val h; simp [u₁, u₂, a₁, a₂] at this ⊢; omega))
          let ea := mkEdge ((0 : Fin 8).succAbove a₁) ((0 : Fin 8).succAbove a₂)
            (fun h => ha12 ((0 : Fin 8).succAbove_right_injective h))
          obtain ⟨fa, hfa⟩ := hA_all ea
          have h1' : (0 : Fin ((k + 7) + 1)).succAbove u₁ = Fin.natAdd (k + 1) a₁ :=
            Fin.ext (by rw [Fin.succAbove_zero]; simp [u₁, a₁]; omega)
          have h2' : (0 : Fin ((k + 7) + 1)).succAbove u₂ = Fin.natAdd (k + 1) a₂ :=
            Fin.ext (by rw [Fin.succAbove_zero]; simp [u₂, a₂]; omega)
          by_cases h01 : fa.1.1 = 0
          · have h02 : fa.1.2 ≠ 0 := by rw [← h01]; exact ne_of_gt fa.2
            obtain ⟨b₃, hb₃⟩ := Fin.exists_succAbove_eq h02
            have hfa_eq : fa = mkEdge ((0 : Fin 8).succAbove b₃) 0 ((0 : Fin 8).succAbove_ne b₃) := by
              apply Subtype.ext; simp only [mkEdge, Fin.not_lt_zero, ↓reduceDIte]; exact Prod.ext h01 hb₃.symm
            rw [hfa_eq] at hfa
            have hrc1 := (hc₁.2.2.2.1 a₁ a₂ b₃ ⟨1, by omega⟩ ha12).mpr hfa
            let u₃ : Fin (k + 7) := ⟨0, by omega⟩
            let u₄ : Fin (k + 7) := ⟨k + b₃.val, by omega⟩
            have h34 : u₃ ≠ u₄ := fun h => by have := congrArg Fin.val h; simp [u₃, u₄] at this; omega
            apply hlift_R1 u₁ u₂ u₃ u₄ h12 h34
            have h3' : (0 : Fin ((k + 7) + 1)).succAbove u₃ = Fin.castAdd 7 ⟨1, by omega⟩ :=
              Fin.ext (by rw [Fin.succAbove_zero]; rfl)
            have h4' : (0 : Fin ((k + 7) + 1)).succAbove u₄ = Fin.natAdd (k + 1) b₃ :=
              Fin.ext (by rw [Fin.succAbove_zero]; simp [u₄]; omega)
            simp only [h1', h2', h3', h4']; exact hrc1
          · have h02 : fa.1.2 ≠ 0 := fun h => by
              have := fa.2; rw [h] at this; exact Fin.not_lt_zero _ this
            obtain ⟨b₃, hb₃⟩ := Fin.exists_succAbove_eq h01
            obtain ⟨b₄, hb₄⟩ := Fin.exists_succAbove_eq h02
            have hb34 : b₃ ≠ b₄ := fun h => ne_of_lt fa.2 (by rw [← hb₃, ← hb₄, h])
            have hfa_eq : fa = mkEdge ((0 : Fin 8).succAbove b₃) ((0 : Fin 8).succAbove b₄)
                (fun h => hb34 ((0 : Fin 8).succAbove_right_injective h)) := by
              apply Subtype.ext; simp [mkEdge, hb₃, hb₄, fa.2]
            rw [hfa_eq] at hfa
            have hrc1 := (hc₁.2.1 a₁ a₂ b₃ b₄ ha12 hb34).mpr hfa
            let u₃ : Fin (k + 7) := ⟨k + b₃.val, by omega⟩
            let u₄ : Fin (k + 7) := ⟨k + b₄.val, by omega⟩
            have h34 : u₃ ≠ u₄ := fun h => hb34 (Fin.ext (by have := congrArg Fin.val h; simp [u₃, u₄] at this; omega))
            apply hlift_R1 u₁ u₂ u₃ u₄ h12 h34
            have h3' : (0 : Fin ((k + 7) + 1)).succAbove u₃ = Fin.natAdd (k + 1) b₃ :=
              Fin.ext (by rw [Fin.succAbove_zero]; simp [u₃]; omega)
            have h4' : (0 : Fin ((k + 7) + 1)).succAbove u₄ = Fin.natAdd (k + 1) b₄ :=
              Fin.ext (by rw [Fin.succAbove_zero]; simp [u₄]; omega)
            simp only [h1', h2', h3', h4']; exact hrc1
    · -- e touches block B!
      by_cases h1 : e.1.1.val < k + 7
      · -- Cross-edge (u, b) of the second join!
        let u : Fin (k + 7) := ⟨e.1.1.val, h1⟩
        let b : Fin 7 := ⟨e.1.2.val - (k + 7), by omega⟩
        have he_eq : e = mkEdge (Fin.castAdd 7 u) (Fin.natAdd (k + 7) b)
            (fun h => by have := congrArg Fin.val h; simp at this; omega) := by
          have hlt : Fin.castAdd 7 u < Fin.natAdd (k + 7) b := Fin.lt_def.mpr (by simp [u, b]; omega)
          apply Subtype.ext; simp only [mkEdge, hlt, ↓reduceDIte]
          apply Prod.ext
          · exact Fin.ext rfl
          · exact Fin.ext (by simp [b]; omega)
        rw [he_eq]
        exact ha8_cross_spoke hR₁_val u b
      · -- B-B edge!
        let b₁ : Fin 7 := ⟨e.1.1.val - (k + 7), by omega⟩
        let b₂ : Fin 7 := ⟨e.1.2.val - (k + 7), by omega⟩
        have hb12 : b₁ ≠ b₂ := fun h => ne_of_lt e.2 (Fin.ext (by have := congrArg Fin.val h; simp [b₁, b₂] at this; omega))
        have he_eq : e = mkEdge (Fin.natAdd (k + 7) b₁) (Fin.natAdd (k + 7) b₂)
            (fun h => hb12 (Fin.natAdd_injective 7 (k + 7) h)) := by
          apply Subtype.ext
          have hlt : Fin.natAdd (k + 7) b₁ < Fin.natAdd (k + 7) b₂ := Fin.lt_def.mpr (by
            have := Fin.lt_def.mp e.2; simp [b₁, b₂]; omega)
          simp only [mkEdge, hlt, ↓reduceDIte]
          apply Prod.ext <;> exact Fin.ext (by simp [b₁, b₂]; omega)
        rw [he_eq]
        exact ha8_cross_right hR₁_val ⟨0, by omega⟩ b₁ b₂ hb12
  -- Key helper 3: For no vertex v and tour C is starEdges v ∪ C plane!
  · intro v C hC hPlane
    rcases hC with ⟨σ, rfl⟩
    let Mset : Finset (Fin ((k + 7) + 7)) := Finset.univ.filter fun u => u.val < k
    let C' := tourEdges (by omega : 0 < (k + 7) + 7) σ
    -- First prove |inducedEdges C' Mset| ≥ 4 (since |C'| = k + 14 and at most 2 * 14 = 28 edges touch Msetᶜ)!
    have hind_ge_4 : 4 ≤ (inducedEdges C' Mset).card := by
      let Out : Finset (Fin ((k + 7) + 7)) := Finset.univ.filter fun u => ¬ u.val < k
      have hOut_card : Out.card = 14 := by
        have hbij : Out.image Fin.val = Finset.Ico k ((k + 7) + 7) := by
          ext t; simp only [Finset.mem_image, Out, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨Nat.le_of_not_lt hu, u.isLt⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨t, h2⟩, by dsimp; omega, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]; omega
      have hsub_sdiff : C' \ inducedEdges C' Mset ⊆ Out.biUnion (fun u => C' ∩ cutEdges {u}) := by
        intro e he
        have heC : e ∈ C' := (Finset.mem_sdiff.mp he).1
        have heNot : ¬ (e.1.1 ∈ Mset ∧ e.1.2 ∈ Mset) := fun h =>
          (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heC, h⟩)
        rw [Finset.mem_biUnion]
        by_cases h1 : e.1.1.val < k
        · have h2 : ¬ e.1.2.val < k := fun h2 => heNot ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩
          refine ⟨e.1.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩,
            Finset.mem_inter.mpr ⟨heC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ne_of_lt e.2]⟩⟩⟩
        · refine ⟨e.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
            Finset.mem_inter.mpr ⟨heC, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ne_of_gt e.2]⟩⟩⟩
      have hsdiff_le : (C' \ inducedEdges C' Mset).card ≤ 28 := by
        calc (C' \ inducedEdges C' Mset).card
            ≤ (Out.biUnion (fun u => C' ∩ cutEdges {u})).card := Finset.card_le_card hsub_sdiff
          _ ≤ ∑ u ∈ Out, (C' ∩ cutEdges {u}).card := Finset.card_biUnion_le
          _ = ∑ _u ∈ Out, 2 := Finset.sum_congr rfl fun u _ => card_tour_inter_cutEdges_singleton (by omega) σ u
          _ = 28 := by rw [Finset.sum_const, hOut_card]; norm_num
      have hC'_card : C'.card = (k + 7) + 7 := tourEdges_card (by omega) σ
      have hsub : inducedEdges C' Mset ⊆ C' := Finset.filter_subset _ _
      have hadd := Finset.card_sdiff_add_card_eq_card hsub
      omega
    -- Dispatch on whether v ∈ M, v ∈ A, or v ∈ B!
    by_cases hvM : v.val < k
    · -- Case 3: v ∈ M! Every edge of inducedEdges C' Mset not incident to v has i + 1 = v and j = v + 1 (≤ 1 edge)!
      let E_inc := (inducedEdges C' Mset).filter fun e => e.1.1 = v ∨ e.1.2 = v
      let E_oth := (inducedEdges C' Mset).filter fun e => ¬ (e.1.1 = v ∨ e.1.2 = v)
      have hpart : (inducedEdges C' Mset).card = E_inc.card + E_oth.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
        congr 1; ext e
        simp only [E_inc, E_oth, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by by_cases hp : e.1.1 = v ∨ e.1.2 = v; exact Or.inl ⟨h, hp⟩; exact Or.inr ⟨h, hp⟩,
               fun h => h.elim And.left And.left⟩
      have hinc_le : E_inc.card ≤ 2 := by
        have hsub : E_inc ⊆ C' ∩ cutEdges {v} := by
          intro e he
          have heI := (Finset.mem_filter.mp he).1
          have hor := (Finset.mem_filter.mp he).2
          refine Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp heI).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          simp only [Finset.mem_singleton]
          rcases hor with rfl | rfl
          · exact fun h => ne_of_lt e.2 (h ▸ rfl).symm
          · exact fun h => ne_of_lt e.2 (h.symm ▸ rfl)
        exact le_trans (Finset.card_le_card hsub) (le_of_eq (card_tour_inter_cutEdges_singleton (by omega) σ v))
      -- Helper: crossings of an M-M edge (i, j) with starEdges v!
      have hM_star_B : ∀ (i j : Fin k) (hij : i < j), j.val < v.val →
          rotCross R₂
            (mkEdge (Fin.castAdd 7 ⟨i.val, by omega⟩) (Fin.castAdd 7 ⟨j.val, by omega⟩)
              (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))))
            (mkEdge v (Fin.natAdd (k + 7) 0) (fun h => by have := congrArg Fin.val h; simp at this; omega)) := by
        intro i j hij hjv
        have hv_eq : mkEdge v (Fin.natAdd (k + 7) 0) (fun h => by have := congrArg Fin.val h; simp at this; omega) =
            mkEdge (Fin.castAdd 7 ⟨v.val, by omega⟩) (Fin.natAdd (k + 7) 0)
              (fun h => by have := congrArg Fin.val h; simp at this; omega) := by
          congr 1
        rw [hv_eq]
        apply (hc₂.2.2.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨v.val, by omega⟩ 0
          (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simpa using this)))).mpr
        -- In R₁: (i+1, j+1) vs (v+1, 0), both left-left in R₁ -> T: (i+1, j+1) vs (0, v+1)!
        have he1 : mkEdge ((0 : Fin ((k + 7) + 1)).succAbove ⟨i.val, by omega⟩)
            ((0 : Fin ((k + 7) + 1)).succAbove ⟨j.val, by omega⟩)
            (fun h => (fun h' => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h'; simpa using this)))
              ((0 : Fin ((k + 7) + 1)).succAbove_right_injective h)) =
            mkEdge (Fin.castAdd 7 ⟨i.val + 1, by omega⟩) (Fin.castAdd 7 ⟨j.val + 1, by omega⟩)
              (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))) := by
          congr 1 <;> exact Fin.ext (by simp [Fin.succAbove_zero])
        have he2 : mkEdge ((0 : Fin ((k + 7) + 1)).succAbove ⟨v.val, by omega⟩) 0
            ((0 : Fin ((k + 7) + 1)).succAbove_ne _) =
            mkEdge (Fin.castAdd 7 ⟨v.val + 1, by omega⟩) (Fin.castAdd 7 ⟨0, by omega⟩)
              (fun h => by have := congrArg Fin.val h; simp at this) := by
          have hv' : (0 : Fin ((k + 7) + 1)).succAbove ⟨v.val, by omega⟩ = Fin.castAdd 7 ⟨v.val + 1, by omega⟩ :=
            Fin.ext (by rw [Fin.succAbove_zero]; rfl)
          simp only [hv']; rfl
        rw [he1, he2]
        apply (hc₁.1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨v.val + 1, by omega⟩ ⟨0, by omega⟩
          (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))
          (fun h => by have := congrArg Fin.val h; simp at this)).mpr
        rw [rotCross_twistedRot_iff]
        unfold twistedCross mkEdge
        have hlt1 : (Fin.last (k + 1)).succAbove ⟨i.val + 1, by omega⟩ < (Fin.last (k + 1)).succAbove ⟨j.val + 1, by omega⟩ :=
          Fin.lt_def.mpr (by simp [Fin.succAbove_last]; exact Fin.lt_def.mp hij)
        have hgt2 : ¬ (Fin.last (k + 1)).succAbove ⟨v.val + 1, by omega⟩ < (Fin.last (k + 1)).succAbove ⟨0, by omega⟩ :=
          not_lt.mpr (le_of_lt (Fin.lt_def.mpr (by simp [Fin.succAbove_last])))
        simp only [hlt1, hgt2, ↓reduceDIte]
        right; exact ⟨Fin.lt_def.mpr (by simp [Fin.succAbove_last]),
                      Fin.lt_def.mpr (by simp [Fin.succAbove_last]; omega)⟩
      have hM_star_A : ∀ (i j : Fin k) (hij : i < j), v.val < i.val →
          rotCross R₂
            (mkEdge (Fin.castAdd 7 ⟨i.val, by omega⟩) (Fin.castAdd 7 ⟨j.val, by omega⟩)
              (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))))
            (mkEdge v (Fin.castAdd 7 ⟨k, by omega⟩) (fun h => by have := congrArg Fin.val h; simp at this; omega)) := by
        intro i j hij hvi
        have hv_eq : mkEdge v (Fin.castAdd 7 ⟨k, by omega⟩) (fun h => by have := congrArg Fin.val h; simp at this; omega) =
            mkEdge (Fin.castAdd 7 ⟨v.val, by omega⟩) (Fin.castAdd 7 ⟨k, by omega⟩)
              (fun h => by have := congrArg Fin.val h; simp at this; omega) := by
          congr 1
        rw [hv_eq]
        apply (hc₂.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨v.val, by omega⟩ ⟨k, by omega⟩
          (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simpa using this)))
          (fun h => by have := congrArg Fin.val h; simp at this; omega)).mpr
        have he1 : mkEdge ((0 : Fin ((k + 7) + 1)).succAbove ⟨i.val, by omega⟩)
            ((0 : Fin ((k + 7) + 1)).succAbove ⟨j.val, by omega⟩)
            (fun h => (fun h' => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h'; simpa using this)))
              ((0 : Fin ((k + 7) + 1)).succAbove_right_injective h)) =
            mkEdge (Fin.castAdd 7 ⟨i.val + 1, by omega⟩) (Fin.castAdd 7 ⟨j.val + 1, by omega⟩)
              (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))) := by
          congr 1 <;> exact Fin.ext (by simp [Fin.succAbove_zero])
        have he2 : mkEdge ((0 : Fin ((k + 7) + 1)).succAbove ⟨v.val, by omega⟩)
            ((0 : Fin ((k + 7) + 1)).succAbove ⟨k, by omega⟩)
            (fun h => (fun h' : (⟨v.val, by omega⟩ : Fin (k + 7)) = ⟨k, by omega⟩ =>
              by have := congrArg Fin.val h'; simp at this; omega)
              ((0 : Fin ((k + 7) + 1)).succAbove_right_injective h)) =
            mkEdge (Fin.castAdd 7 ⟨v.val + 1, by omega⟩) (Fin.natAdd (k + 1) 0)
              (fun h => by have := congrArg Fin.val h; simp at this; omega) := by
          have hv' : (0 : Fin ((k + 7) + 1)).succAbove ⟨v.val, by omega⟩ = Fin.castAdd 7 ⟨v.val + 1, by omega⟩ :=
            Fin.ext (by rw [Fin.succAbove_zero]; rfl)
          have hk' : (0 : Fin ((k + 7) + 1)).succAbove ⟨k, by omega⟩ = Fin.natAdd (k + 1) (0 : Fin 7) :=
            Fin.ext (by rw [Fin.succAbove_zero]; simp)
          simp only [hv', hk']
        rw [he1, he2]
        apply (hc₁.2.2.1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨v.val + 1, by omega⟩ 0
          (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))).mpr
        rw [rotCross_twistedRot_iff]
        unfold twistedCross mkEdge
        have hlt1 : (Fin.last (k + 1)).succAbove ⟨i.val + 1, by omega⟩ < (Fin.last (k + 1)).succAbove ⟨j.val + 1, by omega⟩ :=
          Fin.lt_def.mpr (by simp [Fin.succAbove_last]; exact Fin.lt_def.mp hij)
        have hlt2 : (Fin.last (k + 1)).succAbove ⟨v.val + 1, by omega⟩ < Fin.last (k + 1) :=
          Fin.lt_def.mpr (by simp [Fin.succAbove_last]; exact hvM)
        simp only [hlt1, hlt2, ↓reduceDIte]
        right; exact ⟨Fin.lt_def.mpr (by simp [Fin.succAbove_last]; omega),
                      Fin.lt_def.mpr (by simp [Fin.succAbove_last])⟩
      have hM_star_M : ∀ (i j w : Fin k) (hij : i < j), i < w → w < j → (hwv : w.val ≠ v.val) → i.val < v.val → v.val < j.val →
          rotCross R₂
            (mkEdge (Fin.castAdd 7 ⟨i.val, by omega⟩) (Fin.castAdd 7 ⟨j.val, by omega⟩)
              (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))))
            (mkEdge v (Fin.castAdd 7 ⟨w.val, by omega⟩)
              (fun h => hwv (by have := congrArg Fin.val h; simp at this; omega))) := by
        intro i j w hij hiw hwj hwv hiv hvj
        have hv_eq : mkEdge v (Fin.castAdd 7 ⟨w.val, by omega⟩)
              (fun h => hwv (by have := congrArg Fin.val h; simp at this; omega)) =
            mkEdge (Fin.castAdd 7 ⟨v.val, by omega⟩) (Fin.castAdd 7 ⟨w.val, by omega⟩)
              (fun h => hwv (by have := congrArg Fin.val h; simp at this; omega)) := by
          congr 1
        rw [hv_eq]
        apply (hc₂.1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨v.val, by omega⟩ ⟨w.val, by omega⟩
          (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simpa using this)))
          (fun h => hwv (by have := congrArg Fin.val h; simp at this; omega))).mpr
        have he1 : mkEdge ((0 : Fin ((k + 7) + 1)).succAbove ⟨i.val, by omega⟩)
            ((0 : Fin ((k + 7) + 1)).succAbove ⟨j.val, by omega⟩)
            (fun h => (fun h' => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h'; simpa using this)))
              ((0 : Fin ((k + 7) + 1)).succAbove_right_injective h)) =
            mkEdge (Fin.castAdd 7 ⟨i.val + 1, by omega⟩) (Fin.castAdd 7 ⟨j.val + 1, by omega⟩)
              (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))) := by
          congr 1 <;> exact Fin.ext (by simp [Fin.succAbove_zero])
        have he2 : mkEdge ((0 : Fin ((k + 7) + 1)).succAbove ⟨v.val, by omega⟩)
            ((0 : Fin ((k + 7) + 1)).succAbove ⟨w.val, by omega⟩)
            (fun h => (fun h' : (⟨v.val, by omega⟩ : Fin (k + 7)) = ⟨w.val, by omega⟩ =>
              hwv (by have := congrArg Fin.val h'; simp at this; omega))
              ((0 : Fin ((k + 7) + 1)).succAbove_right_injective h)) =
            mkEdge (Fin.castAdd 7 ⟨v.val + 1, by omega⟩) (Fin.castAdd 7 ⟨w.val + 1, by omega⟩)
              (fun h => hwv (by have := congrArg Fin.val h; simp at this; omega)) := by
          congr 1 <;> exact Fin.ext (by simp [Fin.succAbove_zero])
        rw [he1, he2]
        apply (hc₁.1 ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ ⟨v.val + 1, by omega⟩ ⟨w.val + 1, by omega⟩
          (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simp at this; omega)))
          (fun h => hwv (by have := congrArg Fin.val h; simp at this; omega))).mpr
        rw [rotCross_twistedRot_iff]
        unfold twistedCross mkEdge
        have hlt1 : (Fin.last (k + 1)).succAbove ⟨i.val + 1, by omega⟩ < (Fin.last (k + 1)).succAbove ⟨j.val + 1, by omega⟩ :=
          Fin.lt_def.mpr (by simp [Fin.succAbove_last]; exact Fin.lt_def.mp hij)
        simp only [hlt1, ↓reduceDIte]
        by_cases hvw : v.val < w.val
        · have hlt2 : (Fin.last (k + 1)).succAbove ⟨v.val + 1, by omega⟩ < (Fin.last (k + 1)).succAbove ⟨w.val + 1, by omega⟩ :=
            Fin.lt_def.mpr (by simp [Fin.succAbove_last]; omega)
          simp only [hlt2, ↓reduceDIte]
          left; exact ⟨Fin.lt_def.mpr (by simp [Fin.succAbove_last]; omega),
                       Fin.lt_def.mpr (by simp [Fin.succAbove_last]; exact Fin.lt_def.mp hwj)⟩
        · have hlt2 : ¬ (Fin.last (k + 1)).succAbove ⟨v.val + 1, by omega⟩ < (Fin.last (k + 1)).succAbove ⟨w.val + 1, by omega⟩ :=
            not_lt.mpr (le_of_lt (Fin.lt_def.mpr (by simp [Fin.succAbove_last]; omega)))
          simp only [hlt2, ↓reduceDIte]
          left; exact ⟨Fin.lt_def.mpr (by simp [Fin.succAbove_last]; exact Fin.lt_def.mp hiw),
                       Fin.lt_def.mpr (by simp [Fin.succAbove_last]; omega)⟩
      -- Show every edge in E_oth has e.1.1.val + 1 = v.val and e.1.2.val = v.val + 1, so |E_oth| ≤ 1!
      have hoth_eq : ∀ e ∈ E_oth, e.1.1.val + 1 = v.val ∧ e.1.2.val = v.val + 1 := by
        intro e he
        have heI := (Finset.mem_filter.mp he).1
        have hnv := (Finset.mem_filter.mp he).2
        have heC : e ∈ C' := (Finset.mem_filter.mp heI).1
        have ⟨h1m, h2m⟩ := (Finset.mem_filter.mp heI).2
        have h1k : e.1.1.val < k := (Finset.mem_filter.mp h1m).2
        have h2k : e.1.2.val < k := (Finset.mem_filter.mp h2m).2
        let i : Fin k := ⟨e.1.1.val, h1k⟩
        let j : Fin k := ⟨e.1.2.val, h2k⟩
        have hij : i < j := Fin.lt_def.mpr (Fin.lt_def.mp e.2)
        have he_mk : e = mkEdge (Fin.castAdd 7 (⟨i.val, by omega⟩ : Fin (k + 7)))
            (Fin.castAdd 7 (⟨j.val, by omega⟩ : Fin (k + 7)))
            (fun h => ne_of_lt hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))) := by
          have hlt : Fin.castAdd 7 (⟨i.val, by omega⟩ : Fin (k + 7)) < Fin.castAdd 7 (⟨j.val, by omega⟩ : Fin (k + 7)) :=
            Fin.lt_def.mpr (by dsimp [i, j]; exact Fin.lt_def.mp e.2)
          apply Subtype.ext; simp only [mkEdge, hlt, ↓reduceDIte]; rfl
        have hne1 : e.1.1 ≠ v := fun h => hnv (Or.inl h)
        have hne2 : e.1.2 ≠ v := fun h => hnv (Or.inr h)
        have hstar_mem : ∀ (x : Fin ((k + 7) + 7)) (hvx : v ≠ x),
            mkEdge v x hvx ∈ starEdges v ∪ C' := fun x hvx =>
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by unfold mkEdge; split_ifs <;> simp⟩)
        have hj_not_lt : ¬ j.val < v.val := fun h =>
          hPlane e (Finset.mem_union_right _ heC) _ (hstar_mem _ _) (he_mk ▸ hM_star_B i j hij h)
        have hi_not_gt : ¬ v.val < i.val := fun h =>
          hPlane e (Finset.mem_union_right _ heC) _ (hstar_mem _ _) (he_mk ▸ hM_star_A i j hij h)
        have hiv : i.val < v.val := by have := Fin.val_ne_of_ne hne1; dsimp only [i] at *; omega
        have hvj : v.val < j.val := by have := Fin.val_ne_of_ne hne2; dsimp only [j] at *; omega
        have hleft_adj : i.val + 1 = v.val := by
          by_contra hne
          let w : Fin k := ⟨i.val + 1, by omega⟩
          exact hPlane e (Finset.mem_union_right _ heC) _ (hstar_mem _ _)
            (he_mk ▸ hM_star_M i j w hij (Fin.lt_def.mpr (by simp [w])) (Fin.lt_def.mpr (by simp [w]; omega))
              (by simp [w]; omega) hiv hvj)
        have hright_adj : j.val = v.val + 1 := by
          by_contra hne
          let w : Fin k := ⟨v.val + 1, by omega⟩
          exact hPlane e (Finset.mem_union_right _ heC) _ (hstar_mem _ _)
            (he_mk ▸ hM_star_M i j w hij (Fin.lt_def.mpr (by simp [w]; omega)) (Fin.lt_def.mpr (by simp [w]; omega))
              (by simp [w]) hiv hvj)
        exact ⟨hleft_adj, hright_adj⟩
      have hoth_le : E_oth.card ≤ 1 := Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => by
        have ⟨a1, b1⟩ := hoth_eq e₁ h1
        have ⟨a2, b2⟩ := hoth_eq e₂ h2
        apply Subtype.ext; apply Prod.ext <;> exact Fin.ext (by omega)
      omega
    · -- Case 1 & Case 2: v ∈ A or v ∈ B! Every edge in inducedEdges C' Mset crosses an A-B edge in starEdges v!
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (inducedEdges C' Mset).card)
      have heC : e ∈ C' := (Finset.mem_filter.mp he).1
      have ⟨h1m, h2m⟩ := (Finset.mem_filter.mp he).2
      have h1k : e.1.1.val < k := (Finset.mem_filter.mp h1m).2
      have h2k : e.1.2.val < k := (Finset.mem_filter.mp h2m).2
      let i : Fin k := ⟨e.1.1.val, h1k⟩
      let j : Fin k := ⟨e.1.2.val, h2k⟩
      have hij : i ≠ j := fun h => ne_of_lt e.2 (by have hv := congrArg Fin.val h; exact Fin.ext hv)
      have he_mk : e = mkEdge (Fin.castAdd 7 (⟨i.val, by omega⟩ : Fin (k + 7)))
          (Fin.castAdd 7 (⟨j.val, by omega⟩ : Fin (k + 7)))
          (fun h => hij (Fin.ext (by have := congrArg Fin.val h; simpa using this))) := by
        have hlt : Fin.castAdd 7 (⟨i.val, by omega⟩ : Fin (k + 7)) < Fin.castAdd 7 (⟨j.val, by omega⟩ : Fin (k + 7)) :=
          Fin.lt_def.mpr (by dsimp [i, j]; exact Fin.lt_def.mp e.2)
        apply Subtype.ext; simp only [mkEdge, hlt, ↓reduceDIte]; rfl
      by_cases hvA : v.val < k + 7
      · -- v ∈ A! Pair v with b = 0 ∈ B!
        let a : Fin 7 := ⟨v.val - k, by omega⟩
        let eAB := mkEdge (Fin.castAdd 7 ⟨k + a.val, by omega⟩) (Fin.natAdd (k + 7) 0)
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
        have heAB_star : eAB ∈ starEdges v ∪ C' := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hv_eq : Fin.castAdd 7 (⟨k + a.val, by omega⟩ : Fin (k + 7)) = v := Fin.ext (by simp [a]; omega)
          unfold eAB mkEdge; split_ifs <;> simp [hv_eq]⟩)
        exact hPlane e (Finset.mem_union_right _ heC) eAB heAB_star (he_mk ▸ hMM_cross_AB i j hij a 0)
      · -- v ∈ B! Pair a = 0 ∈ A with v!
        let b : Fin 7 := ⟨v.val - (k + 7), by omega⟩
        let eAB := mkEdge (Fin.castAdd 7 ⟨k + (0 : Fin 7).val, by omega⟩) (Fin.natAdd (k + 7) b)
          (fun h => by have := congrArg Fin.val h; simp at this; omega)
        have heAB_star : eAB ∈ starEdges v ∪ C' := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hv_eq : Fin.natAdd (k + 7) b = v := Fin.ext (by simp [b]; omega)
          unfold eAB mkEdge; split_ifs <;> simp [hv_eq]⟩)
        exact hPlane e (Finset.mem_union_right _ heC) eAB heAB_star (he_mk ▸ hMM_cross_AB i j hij 0 b)

/-- **Core Theorem 6 (Universal Order `≥ 32` All-Crossed Family Without Any Plane Star-Plus-Tour, Section 5):**
For every `n ≥ 32`, there exists a valid Kynčl-realizable rotation system `R` on `Fin n` and an
edge cost vector `w : Edge n → ℝ` such that `w` satisfies strict uncrossing, the subtour
relaxation of `w` is exact, every edge of `K_n` is crossed in `R`, and no vertex star `starEdges v`
together with any Hamiltonian cycle `C` forms a plane subgraph of `R`. -/
theorem order_ge_32_all_crossed_no_plane_star_tour {n : ℕ} (hn : 32 ≤ n) :
    ∃ (R : RotSys n) (w : Edge n → ℝ),
      IsValidRotSys R ∧
      IsKynclRealizable R ∧
      StrictUncrossing (rotCross R) w ∧
      IsSubtourExact (Nat.le_trans (Nat.le_add_right 3 29) hn) w ∧
      (∀ e : Edge n, ∃ f : Edge n, rotCross R e f) ∧
      (∀ (v : Fin n) (C : Finset (Edge n)),
        IsTour (Nat.le_trans (Nat.le_add_right 3 29) hn) C →
        ¬ IsPlane (rotCross R) (starEdges v ∪ C)) := by
  obtain ⟨k, hk, rfl⟩ : ∃ k : ℕ, 18 ≤ k ∧ n = (k + 7) + 7 := ⟨n - 14, by omega, by omega⟩
  exact order_ge_32_aux hk

end PlaneLamanTour
