/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour.RotationSys

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Helper: Fast 4- and 5-Tuple Enumeration for Finite Kynčl Realizability Checks -/

/-- Build a strictly increasing embedding `Fin 4 ↪o Fin n` from four sorted indices `a < b < c < d`. -/
def mkOrd4 {n : ℕ} (a b c d : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d) : Fin 4 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b, c, d] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [lt_trans hab hbc, lt_trans hbc hcd, lt_trans hab (lt_trans hbc hcd)])

/-- Build a strictly increasing embedding `Fin 5 ↪o Fin n` from five sorted indices `a < b < c < d < e`. -/
def mkOrd5 {n : ℕ} (a b c d e : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    Fin 5 ↪o Fin n :=
  OrderEmbedding.ofStrictMono ![a, b, c, d, e] (by
    intro i j hij
    have hac := lt_trans hab hbc
    have had := lt_trans hac hcd
    have hae := lt_trans had hde
    have hbd := lt_trans hbc hcd
    have hbe := lt_trans hbd hde
    have hce := lt_trans hcd hde
    fin_cases i <;> fin_cases j <;> simp_all)

lemma orderEmb4_eq_mkOrd4 {n : ℕ} (g : Fin 4 ↪o Fin n) :
    g = mkOrd4 (g 0) (g 1) (g 2) (g 3) (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide)) := by
  ext i; fin_cases i <;> rfl

lemma orderEmb5_eq_mkOrd5 {n : ℕ} (g : Fin 5 ↪o Fin n) :
    g = mkOrd5 (g 0) (g 1) (g 2) (g 3) (g 4)
      (g.strictMono (by decide)) (g.strictMono (by decide))
      (g.strictMono (by decide)) (g.strictMono (by decide)) := by
  ext i; fin_cases i <;> rfl

/-! ### Core Theorem 4: `D6` Realizability and Obstruction to Strict Uncrossing -/

lemma d6Rot_isValid : IsValidRotSys d6Rot := by
  intro v; fin_cases v <;> decide

lemma d6Rot_isKynclRealizable : IsKynclRealizable d6Rot := by
  rw [isKynclRealizable_iff_fast d6Rot_isValid]
  constructor
  · intro g
    rw [orderEmb4_eq_mkOrd4 g]
    have h4 : ∀ a b c d : Fin 6, (hab : a < b) → (hbc : b < c) → (hcd : c < d) →
        isBad4Fast (restrictRot d6Rot (mkOrd4 a b c d hab hbc hcd).toEmbedding) = false := by
      decide
    exact h4 (g 0) (g 1) (g 2) (g 3) _ _ _
  · intro g
    rw [orderEmb5_eq_mkOrd5 g]
    have h5 : ∀ a b c d e : Fin 6, (hab : a < b) → (hbc : b < c) → (hcd : c < d) → (hde : d < e) →
        isBad5Fast (restrictRot d6Rot (mkOrd5 a b c d e hab hbc hcd hde).toEmbedding) = false := by
      decide
    exact h5 (g 0) (g 1) (g 2) (g 3) (g 4) _ _ _ _

/-- Helper for a valid rotation system `R`: certify a specific crossing under `rotCross R` from a
sorted 4-tuple `v0 < v1 < v2 < v3` and the value of `quadCross4Fast` on its restriction. -/
lemma rotCross_of_mkOrd4 {n : ℕ} {R : RotSys n} (hR : IsValidRotSys R)
    (v0 v1 v2 v3 : Fin n) (h01 : v0 < v1) (h12 : v1 < v2) (h23 : v2 < v3)
    (u₁ u₂ : Edge 4)
    (hq : quadCross4Fast (restrictRot R (mkOrd4 v0 v1 v2 v3 h01 h12 h23).toEmbedding) = some (u₁.1, u₂.1)) :
    rotCross R
      (mkEdge (mkOrd4 v0 v1 v2 v3 h01 h12 h23 u₁.1.1) (mkOrd4 v0 v1 v2 v3 h01 h12 h23 u₁.1.2)
        (fun h => ne_of_lt u₁.2 ((mkOrd4 v0 v1 v2 v3 h01 h12 h23).injective h)))
      (mkEdge (mkOrd4 v0 v1 v2 v3 h01 h12 h23 u₂.1.1) (mkOrd4 v0 v1 v2 v3 h01 h12 h23 u₂.1.2)
        (fun h => ne_of_lt u₂.2 ((mkOrd4 v0 v1 v2 v3 h01 h12 h23).injective h))) :=
  (rotCross_of_orderEmb hR (mkOrd4 v0 v1 v2 v3 h01 h12 h23) u₁ u₂).mpr (Or.inl hq)

/-- **Core Theorem 4 (`D6` Obstruction, Section 3):**
The 6-vertex rotation system `d6Rot` is valid and Kynčl-realizable, yet admits no real edge
cost vector satisfying strict uncrossing. -/
theorem d6_no_strict_uncrossing :
    IsValidRotSys d6Rot ∧ IsKynclRealizable d6Rot ∧ ¬ ∃ w : Edge 6 → ℝ, StrictUncrossing (rotCross d6Rot) w := by
  refine ⟨d6Rot_isValid, d6Rot_isKynclRealizable, ?_⟩
  rintro ⟨w, hw⟩
  -- Six crossing pairs in D6 whose strict uncrossing inequalities sum to 0 < 0:
  -- 04/12 > 01+24, 01/35 > 03+15, 03/24 > 02+34, 02/45 > 04+25, 13/25 > 12+35, 15/34 > 13+45!
  have hc1 : rotCross d6Rot ⟨(0, 4), by decide⟩ ⟨(1, 2), by decide⟩ := by
    have h := rotCross_of_mkOrd4 d6Rot_isValid 0 1 2 4 (by decide) (by decide) (by decide)
      ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩ (by decide)
    exact h
  have hc2 : rotCross d6Rot ⟨(0, 1), by decide⟩ ⟨(3, 5), by decide⟩ := by
    have h := rotCross_of_mkOrd4 d6Rot_isValid 0 1 3 5 (by decide) (by decide) (by decide)
      ⟨(0, 1), by decide⟩ ⟨(2, 3), by decide⟩ (by decide)
    exact h
  have hc3 : rotCross d6Rot ⟨(0, 3), by decide⟩ ⟨(2, 4), by decide⟩ := by
    have h := rotCross_of_mkOrd4 d6Rot_isValid 0 2 3 4 (by decide) (by decide) (by decide)
      ⟨(0, 2), by decide⟩ ⟨(1, 3), by decide⟩ (by decide)
    exact h
  have hc4 : rotCross d6Rot ⟨(0, 2), by decide⟩ ⟨(4, 5), by decide⟩ := by
    have h := rotCross_of_mkOrd4 d6Rot_isValid 0 2 4 5 (by decide) (by decide) (by decide)
      ⟨(0, 1), by decide⟩ ⟨(2, 3), by decide⟩ (by decide)
    exact h
  have hc5 : rotCross d6Rot ⟨(1, 3), by decide⟩ ⟨(2, 5), by decide⟩ := by
    have h := rotCross_of_mkOrd4 d6Rot_isValid 1 2 3 5 (by decide) (by decide) (by decide)
      ⟨(0, 2), by decide⟩ ⟨(1, 3), by decide⟩ (by decide)
    exact h
  have hc6 : rotCross d6Rot ⟨(1, 5), by decide⟩ ⟨(3, 4), by decide⟩ := by
    have h := rotCross_of_mkOrd4 d6Rot_isValid 1 3 4 5 (by decide) (by decide) (by decide)
      ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩ (by decide)
    exact h
  have h1 := (hw _ _ hc1).1
  have h2 := (hw _ _ hc2).1
  have h3 := (hw _ _ hc3).1
  have h4 := (hw _ _ hc4).1
  have h5 := (hw _ _ hc5).1
  have h6 := (hw _ _ hc6).1
  -- Evaluate edgeCost on concrete distinct pairs in Fin 6
  have hev : ∀ (a b : Fin 6) (h : a < b), edgeCost w a b = w ⟨(a, b), h⟩ := fun a b h => by
    simp [edgeCost, ne_of_lt h, mkEdge, h]
  have hev' : ∀ (a b : Fin 6) (h : b < a), edgeCost w a b = w ⟨(b, a), h⟩ := fun a b h => by
    simp [edgeCost, ne_of_gt h, mkEdge, not_lt.mpr (le_of_lt h)]
  rw [hev 0 1 (by decide), hev' 4 2 (by decide)] at h1
  rw [hev 0 3 (by decide), hev 1 5 (by decide)] at h2
  rw [hev 0 2 (by decide), hev 3 4 (by decide)] at h3
  rw [hev 0 4 (by decide), hev 2 5 (by decide)] at h4
  rw [hev 1 2 (by decide), hev 3 5 (by decide)] at h5
  rw [hev 1 3 (by decide), hev' 5 4 (by decide)] at h6
  linarith

/-! ### Supporting Theorem: `A8` Realizability, All Edges Crossed, and Exact Strict Uncrossing -/

/-- Integer edge costs for `A8` (symmetric lookup on `Fin 8 × Fin 8`). -/
def a8CostNat (a b : Fin 8) : ℕ :=
  let (x, y) := if a ≤ b then (a, b) else (b, a)
  match x, y with
  | 0, 1 => 17 | 0, 2 => 0  | 0, 3 => 15 | 0, 4 => 7  | 0, 5 => 5  | 0, 6 => 13 | 0, 7 => 0
  | 1, 2 => 5  | 1, 3 => 0  | 1, 4 => 0  | 1, 5 => 0  | 1, 6 => 0  | 1, 7 => 15
  | 2, 3 => 1  | 2, 4 => 9  | 2, 5 => 7  | 2, 6 => 3  | 2, 7 => 0
  | 3, 4 => 6  | 3, 5 => 10 | 3, 6 => 0  | 3, 7 => 17
  | 4, 5 => 0  | 4, 6 => 10 | 4, 7 => 11
  | 5, 6 => 12 | 5, 7 => 1
  | 6, 7 => 7
  | _, _ => 0

/-- Real edge cost vector for `A8`. -/
def a8Cost (e : Edge 8) : ℝ := (a8CostNat e.1.1 e.1.2 : ℝ)

lemma a8Rot_isValid : IsValidRotSys a8Rot := by
  intro v; fin_cases v <;> decide

lemma a8Rot_isKynclRealizable : IsKynclRealizable a8Rot := by
  rw [isKynclRealizable_iff_fast a8Rot_isValid]
  constructor
  · intro g
    rw [orderEmb4_eq_mkOrd4 g]
    have h4 : ∀ a b c d : Fin 8, (hab : a < b) → (hbc : b < c) → (hcd : c < d) →
        isBad4Fast (restrictRot a8Rot (mkOrd4 a b c d hab hbc hcd).toEmbedding) = false := by
      decide
    exact h4 (g 0) (g 1) (g 2) (g 3) _ _ _
  · intro g
    rw [orderEmb5_eq_mkOrd5 g]
    have h5 : ∀ a b c d e : Fin 8, (hab : a < b) → (hbc : b < c) → (hcd : c < d) → (hde : d < e) →
        isBad5Fast (restrictRot a8Rot (mkOrd5 a b c d e hab hbc hcd hde).toEmbedding) = false := by
      decide
    exact h5 (g 0) (g 1) (g 2) (g 3) (g 4) _ _ _ _

/-- Optimal tour permutation `(0, 2, 3, 6, 1, 4, 5, 7)` for `A8`. -/
def a8TourPerm : Equiv.Perm (Fin 8) where
  toFun := ![0, 2, 3, 6, 1, 4, 5, 7]
  invFun := ![0, 4, 1, 2, 5, 6, 3, 7]
  left_inv := by decide
  right_inv := by decide

lemma quadCross4Fast_lt (S4 : RotSys 4) (a1 a2 b1 b2 : Fin 4)
    (hqq : quadCross4Fast S4 = some ((a1, a2), (b1, b2))) : a1 < a2 ∧ b1 < b2 := by
  cases h0 : bit4 S4 0 <;> cases h1 : bit4 S4 1 <;> cases h2 : bit4 S4 2 <;> cases h3 : bit4 S4 3 <;>
    simp [quadCross4Fast, h0, h1, h2, h3] at hqq
  all_goals (rcases hqq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; decide)

/-- Boolean check that the sorted 4-tuple `(a, b, c, d)` crosses edge `e` in `a8Rot`. -/
def a8QuadCrossesEdge (a b c d : Fin 8) (e : Edge 8) : Bool :=
  if h : a < b ∧ b < c ∧ c < d then
    let g := mkOrd4 a b c d h.1 h.2.1 h.2.2
    match quadCross4Fast (restrictRot a8Rot g.toEmbedding) with
    | some ((i1, i2), (j1, j2)) =>
      (g i1 == e.1.1 && g i2 == e.1.2) || (g j1 == e.1.1 && g j2 == e.1.2)
    | none => false
  else false

/-- Boolean check that edge `e` of `A8` belongs to at least one crossing 4-tuple. -/
def a8HasCrossEdge (e : Edge 8) : Bool :=
  (List.finRange 8).any fun a => (List.finRange 8).any fun b =>
  (List.finRange 8).any fun c => (List.finRange 8).any fun d =>
    a8QuadCrossesEdge a b c d e

/-- Boolean strict-uncrossing check for `a8CostNat` on a 4-tuple `(a, b, c, d)`. -/
def a8StrictQuadOk (a b c d : Fin 8) : Bool :=
  if h : a < b ∧ b < c ∧ c < d then
    let g := mkOrd4 a b c d h.1 h.2.1 h.2.2
    match quadCross4Fast (restrictRot a8Rot g.toEmbedding) with
    | some ((i1, i2), (j1, j2)) =>
      decide (a8CostNat (g i1) (g j1) + a8CostNat (g i2) (g j2) <
        a8CostNat (g i1) (g i2) + a8CostNat (g j1) (g j2)) &&
      decide (a8CostNat (g i1) (g j2) + a8CostNat (g i2) (g j1) <
        a8CostNat (g i1) (g i2) + a8CostNat (g j1) (g j2))
    | none => true
  else true

/-- **Section 3 `A8` Certificate:**
`a8Rot` is valid and Kynčl-realizable, every one of its 28 edges is crossed, and `a8Cost`
satisfies strict uncrossing and exact subtour relaxation (the proof uses the tour `a8TourPerm` of
cost `2`). -/
theorem a8_all_edges_crossed_exact_strict_uncrossing :
    IsValidRotSys a8Rot ∧
    IsKynclRealizable a8Rot ∧
    (∀ e : Edge 8, ∃ f : Edge 8, rotCross a8Rot e f) ∧
    StrictUncrossing (rotCross a8Rot) a8Cost ∧
    IsSubtourExact (by decide : 3 ≤ 8) a8Cost := by
  refine ⟨a8Rot_isValid, a8Rot_isKynclRealizable, ?_, ?_, ?_⟩
  · -- Every edge e ∈ Edge 8 is crossed by some edge f ∈ Edge 8!
    have hcov : ∀ e : Edge 8, ∃ (a b c d : Fin 8) (hab : a < b) (hbc : b < c) (hcd : c < d)
        (u₁ u₂ : Edge 4),
        quadCross4Fast (restrictRot a8Rot (mkOrd4 a b c d hab hbc hcd).toEmbedding) = some (u₁.1, u₂.1) ∧
        ((mkOrd4 a b c d hab hbc hcd u₁.1.1 = e.1.1 ∧ mkOrd4 a b c d hab hbc hcd u₁.1.2 = e.1.2) ∨
         (mkOrd4 a b c d hab hbc hcd u₂.1.1 = e.1.1 ∧ mkOrd4 a b c d hab hbc hcd u₂.1.2 = e.1.2)) := by
      have hfast : ∀ e : Edge 8, a8HasCrossEdge e = true := by decide
      intro e
      have h := hfast e
      unfold a8HasCrossEdge at h
      simp only [List.any_eq_true] at h
      rcases h with ⟨a, _, b, _, c, _, d, _, hquad⟩
      unfold a8QuadCrossesEdge at hquad
      split_ifs at hquad with hlt
      rcases hlt with ⟨hab, hbc, hcd⟩
      cases hq : quadCross4Fast (restrictRot a8Rot (mkOrd4 a b c d hab hbc hcd).toEmbedding) with
      | none => simp [hq] at hquad
      | some p =>
        rcases p with ⟨⟨i1, i2⟩, ⟨j1, j2⟩⟩
        have ⟨hi, hj⟩ := quadCross4Fast_lt _ i1 i2 j1 j2 hq
        simp only [hq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hquad
        exact ⟨a, b, c, d, hab, hbc, hcd, ⟨(i1, i2), hi⟩, ⟨(j1, j2), hj⟩, hq, hquad⟩
    intro e
    obtain ⟨a, b, c, d, hab, hbc, hcd, u₁, u₂, hq, hor⟩ := hcov e
    have hcr := rotCross_of_mkOrd4 a8Rot_isValid a b c d hab hbc hcd u₁ u₂ hq
    let g := mkOrd4 a b c d hab hbc hcd
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hlt := g.strictMono u₁.2
      have he1 : mkEdge (g u₁.1.1) (g u₁.1.2) (fun h => ne_of_lt u₁.2 (g.injective h)) = e := by
        apply Subtype.ext; simp only [mkEdge, hlt, ↓reduceDIte]; exact Prod.ext h1 h2
      exact ⟨_, he1 ▸ hcr⟩
    · have hlt := g.strictMono u₂.2
      have he2 : mkEdge (g u₂.1.1) (g u₂.1.2) (fun h => ne_of_lt u₂.2 (g.injective h)) = e := by
        apply Subtype.ext; simp only [mkEdge, hlt, ↓reduceDIte]; exact Prod.ext h1 h2
      exact ⟨_, (rotCross_isSimpleCrossingRel a8Rot).1 _ _ (he2 ▸ hcr)⟩
  · -- Strict uncrossing on all 70 4-subsets of A8 via pure integer decide!
    have hnat : ∀ a b c d : Fin 8, a8StrictQuadOk a b c d = true := by decide
    intro e₁ e₂ hc
    have hdisj := (rotCross_isSimpleCrossingRel a8Rot).2 e₁ e₂ hc
    -- Pull back to the sorted 4-tuple g = S.orderEmbOfFin!
    let S : Finset (Fin 8) := {e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2}
    have hcard : S.card = 4 := by
      have h12 : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2
      have h34 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2
      have ⟨h13, h14, h23, h24⟩ := hdisj
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
    let g : Fin 4 ↪o Fin 8 := S.orderEmbOfFin hcard
    let iso : Fin 4 ≃o S := S.orderIsoOfFin hcard
    let idx (x : Fin 8) (hx : x ∈ S) : Fin 4 := iso.symm ⟨x, hx⟩
    have hg_idx : ∀ x hx, g (idx x hx) = x := fun x hx => congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
    let u₁ : Edge 4 := ⟨(idx e₁.1.1 (by simp [S]), idx e₁.1.2 (by simp [S])),
      g.lt_iff_lt.mp (by rw [hg_idx, hg_idx]; exact e₁.2)⟩
    let u₂ : Edge 4 := ⟨(idx e₂.1.1 (by simp [S]), idx e₂.1.2 (by simp [S])),
      g.lt_iff_lt.mp (by rw [hg_idx, hg_idx]; exact e₂.2)⟩
    have he1 : mkEdge (g u₁.1.1) (g u₁.1.2) (fun h => ne_of_lt u₁.2 (g.injective h)) = e₁ := by
      apply Subtype.ext; simp [mkEdge, u₁, hg_idx, e₁.2]
    have he2 : mkEdge (g u₂.1.1) (g u₂.1.2) (fun h => ne_of_lt u₂.2 (g.injective h)) = e₂ := by
      apply Subtype.ext; simp [mkEdge, u₂, hg_idx, e₂.2]
    have hrc := (rotCross_of_orderEmb a8Rot_isValid g u₁ u₂).mp (by rwa [he1, he2])
    have hg_eq := orderEmb4_eq_mkOrd4 g
    have hcheck := hnat (g 0) (g 1) (g 2) (g 3)
    unfold a8StrictQuadOk at hcheck
    have h01 : g 0 < g 1 := g.strictMono (by decide)
    have h12 : g 1 < g 2 := g.strictMono (by decide)
    have h23 : g 2 < g 3 := g.strictMono (by decide)
    rw [dif_pos ⟨h01, h12, h23⟩] at hcheck
    dsimp only at hcheck
    rw [← hg_eq] at hcheck
    have hsym : ∀ x y : Fin 8, a8CostNat x y = a8CostNat y x := by decide
    have hev : ∀ x y : Fin 8, x ≠ y → edgeCost a8Cost x y = (a8CostNat x y : ℝ) := fun x y hxy => by
      unfold edgeCost a8Cost mkEdge
      rw [dif_pos hxy]
      split_ifs
      · rfl
      · exact congrArg Nat.cast (hsym y x)
    have ⟨h13, h14, h23', h24⟩ := hdisj
    rw [hev _ _ h13, hev _ _ h24, hev _ _ h14, hev _ _ h23']
    unfold a8Cost
    rcases hrc with hq | hq
    · rw [hq] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      have hu11 : g u₁.1.1 = e₁.1.1 := hg_idx _ _
      have hu12 : g u₁.1.2 = e₁.1.2 := hg_idx _ _
      have hu21 : g u₂.1.1 = e₂.1.1 := hg_idx _ _
      have hu22 : g u₂.1.2 = e₂.1.2 := hg_idx _ _
      rw [hu11, hu12, hu21, hu22] at hcheck
      exact ⟨by exact_mod_cast hcheck.1, by exact_mod_cast hcheck.2⟩
    · rw [hq] at hcheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
      have hu11 : g u₁.1.1 = e₁.1.1 := hg_idx _ _
      have hu12 : g u₁.1.2 = e₁.1.2 := hg_idx _ _
      have hu21 : g u₂.1.1 = e₂.1.1 := hg_idx _ _
      have hu22 : g u₂.1.2 = e₂.1.2 := hg_idx _ _
      rw [hu11, hu12, hu21, hu22, hsym e₂.1.1 e₁.1.1, hsym e₂.1.2 e₁.1.2,
          hsym e₂.1.1 e₁.1.2, hsym e₂.1.2 e₁.1.1] at hcheck
      have h1' : (a8CostNat e₁.1.1 e₂.1.1 : ℝ) + (a8CostNat e₁.1.2 e₂.1.2 : ℝ) <
          (a8CostNat e₂.1.1 e₂.1.2 : ℝ) + (a8CostNat e₁.1.1 e₁.1.2 : ℝ) := by exact_mod_cast hcheck.1
      have h2' : (a8CostNat e₁.1.2 e₂.1.1 : ℝ) + (a8CostNat e₁.1.1 e₂.1.2 : ℝ) <
          (a8CostNat e₂.1.1 e₂.1.2 : ℝ) + (a8CostNat e₁.1.1 e₁.1.2 : ℝ) := by exact_mod_cast hcheck.2
      exact ⟨by linarith, by linarith⟩
  · -- Exact subtour relaxation: dual cut {0, 2, 7} ≤ a8Cost, tour a8TourPerm has cost 2!
    let C₀ := tourEdges (by decide : 0 < 8) a8TourPerm
    refine ⟨C₀, ⟨a8TourPerm, rfl⟩, fun x hx => ?_⟩
    have hC₀_val : ∑ e ∈ C₀, a8Cost e = 2 := by
      have hnat_sum : ∑ e ∈ C₀, a8CostNat e.1.1 e.1.2 = 2 := by decide
      unfold a8Cost
      exact_mod_cast hnat_sum
    let S : Finset (Fin 8) := {0, 2, 7}
    have hcut_le : ∀ e : Edge 8, (if e ∈ cutEdges S then (1 : ℝ) else 0) ≤ a8Cost e := by
      have hnat_le : ∀ e : Edge 8, (if e ∈ cutEdges S then 1 else 0) ≤ a8CostNat e.1.1 e.1.2 := by decide
      intro e
      have h := hnat_le e
      unfold a8Cost
      split_ifs at h ⊢ <;> exact_mod_cast h
    have h2_le : (2 : ℝ) ≤ ∑ e ∈ cutEdges S, x e :=
      hx.2.2 S (by decide) (by decide)
    have hsum_cut : ∑ e ∈ cutEdges S, x e = ∑ e : Edge 8, (if e ∈ cutEdges S then (1 : ℝ) else 0) * x e := by
      simp [ite_mul, Finset.sum_filter]
    have hle_obj : ∑ e ∈ cutEdges S, x e ≤ ∑ e : Edge 8, a8Cost e * x e := by
      rw [hsum_cut]
      exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hcut_le e) (hx.1 e)
    linarith

/-- **Supporting Theorem 2 (Section 3 `A8` Certificate):**
`a8Rot` is valid and Kynčl-realizable, every one of its 28 edges is crossed, and it admits
strict uncrossing edge costs with an exact subtour relaxation. -/
theorem a8_exists_all_edges_crossed_exact_strict_uncrossing :
    IsValidRotSys a8Rot ∧
    IsKynclRealizable a8Rot ∧
    (∀ e : Edge 8, ∃ f : Edge 8, rotCross a8Rot e f) ∧
    ∃ w : Edge 8 → ℝ,
      StrictUncrossing (rotCross a8Rot) w ∧
      IsSubtourExact (Nat.le_add_right 3 5) w :=
  let ⟨h1, h2, h3, h4, h5⟩ := a8_all_edges_crossed_exact_strict_uncrossing
  ⟨h1, h2, h3, a8Cost, h4, h5⟩

/-! ### Core Theorem 5: Orders 3, 4, and 5 Always Admit Exact Strict Uncrossing Costs -/

/-- The 6 permutations of 3 elements, indexed `0..5`. -/
def perm3List {α : Type} (a b c : α) : Fin 6 → List α
  | 0 => [a, b, c]
  | 1 => [a, c, b]
  | 2 => [b, a, c]
  | 3 => [b, c, a]
  | 4 => [c, a, b]
  | 5 => [c, b, a]

/-- Normalized 5-vertex rotation system indexed by `(a, b, c, d) : Fin 6 × Fin 6 × Fin 6 × Fin 6`. -/
def k5FromIdx (a b c d : Fin 6) : RotSys 5
  | 0 => [1, 2, 3, 4]
  | 1 => 0 :: perm3List 2 3 4 a
  | 2 => 0 :: perm3List 1 3 4 b
  | 3 => 0 :: perm3List 1 2 4 c
  | 4 => 0 :: perm3List 1 2 3 d

/-- Nonnegative integer costs for the 5 canonical `K_5` crossing classes (symmetric on `Fin 5 × Fin 5`). -/
def k5CaseCostNat (ci : Fin 5) (u v : Fin 5) : ℕ :=
  let (x, y) := if u ≤ v then (u, v) else (v, u)
  match ci, x, y with
  | 0, 2, 3 => 1
  | 1, 0, 3 => 1 | 1, 2, 3 => 2 | 1, 2, 4 => 1
  | 2, 0, 1 => 1 | 2, 2, 4 => 1
  | 3, 0, 1 => 3 | 3, 0, 2 => 1 | 3, 1, 3 => 1
  | 4, 0, 1 => 1 | 4, 0, 3 => 1 | 4, 1, 4 => 1 | 4, 2, 3 => 1 | 4, 2, 4 => 1
  | _, _, _ => 0

/-- Zero-cost tour permutation for each of the 5 canonical `K_5` crossing classes. -/
def k5CaseTourVec : Fin 5 → Fin 5 → Fin 5
  | 0 => ![0, 1, 2, 4, 3]
  | 1 => ![0, 2, 1, 3, 4]
  | 2 => ![0, 2, 1, 3, 4]
  | 3 => ![0, 3, 2, 1, 4]
  | 4 => ![0, 2, 1, 3, 4]

/-- Exact 69-entry lookup table mapping every Kynčl-realizable normalized `K_5` system
`(a, b, c, d) : Fin 6` to `(caseIdx, relabeling_perm)`. -/
def k5Witness (a b c d : Fin 6) : Option (Fin 5 × (Fin 5 → Fin 5)) :=
  match a, b, c, d with
  | 0, 0, 0, 0 => some (4, ![0, 2, 1, 3, 4])
  | 0, 0, 1, 1 => some (3, ![2, 1, 4, 3, 0])
  | 0, 0, 4, 4 => some (3, ![4, 0, 3, 1, 2])
  | 0, 1, 0, 1 => some (2, ![0, 2, 1, 3, 4])
  | 0, 1, 1, 0 => some (3, ![0, 3, 1, 2, 4])
  | 0, 2, 2, 0 => some (3, ![0, 4, 2, 1, 3])
  | 0, 3, 2, 2 => some (3, ![0, 4, 3, 1, 2])
  | 0, 3, 3, 3 => some (4, ![0, 2, 4, 3, 1])
  | 0, 3, 5, 5 => some (3, ![0, 3, 4, 2, 1])
  | 0, 4, 4, 3 => some (3, ![4, 0, 2, 1, 3])
  | 0, 5, 3, 5 => some (2, ![0, 2, 4, 3, 1])
  | 0, 5, 5, 3 => some (3, ![2, 1, 0, 3, 4])
  | 1, 0, 1, 4 => some (1, ![0, 2, 1, 4, 3])
  | 1, 1, 0, 4 => some (2, ![1, 2, 0, 3, 4])
  | 1, 1, 4, 0 => some (3, ![0, 2, 1, 3, 4])
  | 1, 3, 2, 3 => some (2, ![0, 4, 2, 1, 3])
  | 1, 3, 3, 2 => some (3, ![2, 0, 1, 4, 3])
  | 1, 4, 0, 5 => some (1, ![3, 1, 0, 4, 2])
  | 1, 4, 1, 3 => some (1, ![0, 4, 1, 2, 3])
  | 1, 4, 4, 2 => some (3, ![2, 3, 4, 1, 0])
  | 1, 5, 2, 5 => some (1, ![2, 0, 1, 3, 4])
  | 2, 0, 2, 0 => some (2, ![0, 4, 3, 1, 2])
  | 2, 0, 5, 4 => some (1, ![0, 4, 3, 2, 1])
  | 2, 1, 2, 1 => some (1, ![2, 0, 4, 3, 1])
  | 2, 1, 3, 4 => some (1, ![3, 1, 2, 4, 0])
  | 2, 2, 0, 0 => some (3, ![2, 0, 3, 4, 1])
  | 2, 2, 4, 4 => some (3, ![2, 3, 0, 1, 4])
  | 2, 3, 4, 5 => some (3, ![0, 2, 4, 3, 1])
  | 2, 4, 3, 5 => some (2, ![1, 2, 4, 3, 0])
  | 2, 4, 5, 3 => some (1, ![0, 2, 3, 4, 1])
  | 3, 0, 2, 2 => some (2, ![1, 4, 3, 0, 2])
  | 3, 0, 3, 3 => some (2, ![3, 1, 4, 0, 2])
  | 3, 0, 5, 5 => some (2, ![1, 3, 4, 2, 0])
  | 3, 1, 3, 5 => some (0, ![0, 2, 4, 3, 1])
  | 3, 1, 5, 3 => some (1, ![3, 4, 2, 1, 0])
  | 3, 2, 0, 2 => some (1, ![0, 3, 4, 1, 2])
  | 3, 2, 4, 5 => some (2, ![0, 3, 4, 2, 1])
  | 3, 3, 0, 0 => some (3, ![4, 2, 1, 3, 0])
  | 3, 3, 1, 1 => some (3, ![2, 4, 1, 0, 3])
  | 3, 3, 4, 4 => some (4, ![0, 1, 2, 4, 3])
  | 3, 4, 2, 1 => some (1, ![3, 0, 4, 2, 1])
  | 3, 4, 3, 4 => some (2, ![3, 0, 4, 1, 2])
  | 3, 5, 0, 1 => some (1, ![0, 1, 2, 3, 4])
  | 4, 0, 0, 3 => some (2, ![3, 1, 2, 0, 4])
  | 4, 0, 1, 5 => some (1, ![3, 4, 0, 1, 2])
  | 4, 1, 0, 5 => some (0, ![0, 2, 1, 3, 4])
  | 4, 1, 1, 3 => some (2, ![1, 3, 0, 2, 4])
  | 4, 1, 4, 2 => some (2, ![0, 3, 1, 2, 4])
  | 4, 2, 2, 3 => some (2, ![1, 4, 2, 0, 3])
  | 4, 2, 3, 2 => some (1, ![0, 3, 2, 1, 4])
  | 4, 3, 3, 0 => some (3, ![4, 2, 0, 3, 1])
  | 4, 4, 0, 4 => some (2, ![3, 0, 2, 1, 4])
  | 4, 4, 4, 0 => some (4, ![0, 1, 3, 4, 2])
  | 4, 5, 2, 4 => some (1, ![3, 0, 1, 2, 4])
  | 4, 5, 3, 1 => some (1, ![0, 1, 4, 3, 2])
  | 4, 5, 5, 0 => some (3, ![2, 4, 3, 0, 1])
  | 5, 0, 2, 3 => some (0, ![0, 4, 2, 1, 3])
  | 5, 0, 3, 2 => some (1, ![3, 2, 4, 0, 1])
  | 5, 1, 2, 5 => some (0, ![4, 0, 2, 1, 3])
  | 5, 1, 5, 2 => some (1, ![2, 3, 4, 0, 1])
  | 5, 2, 0, 3 => some (1, ![3, 2, 1, 0, 4])
  | 5, 2, 1, 5 => some (1, ![2, 3, 1, 0, 4])
  | 5, 3, 1, 4 => some (2, ![0, 1, 2, 4, 3])
  | 5, 3, 4, 1 => some (3, ![0, 1, 3, 4, 2])
  | 5, 4, 2, 4 => some (0, ![0, 1, 2, 4, 3])
  | 5, 4, 3, 1 => some (2, ![1, 0, 3, 4, 2])
  | 5, 4, 5, 0 => some (2, ![0, 1, 3, 4, 2])
  | 5, 5, 0, 4 => some (2, ![1, 0, 2, 4, 3])
  | 5, 5, 4, 0 => some (3, ![0, 1, 2, 4, 3])
  | _, _, _, _ => none

/-- The five 4-subsets of `Fin 5` as strictly increasing embeddings `Fin 4 ↪o Fin 5`. -/
def k5Sub4 (k : Fin 5) : Fin 4 ↪o Fin 5 :=
  match k with
  | 0 => mkOrd4 1 2 3 4 (by decide) (by decide) (by decide)
  | 1 => mkOrd4 0 2 3 4 (by decide) (by decide) (by decide)
  | 2 => mkOrd4 0 1 3 4 (by decide) (by decide) (by decide)
  | 3 => mkOrd4 0 1 2 4 (by decide) (by decide) (by decide)
  | 4 => mkOrd4 0 1 2 3 (by decide) (by decide) (by decide)

/-- O(1)-per-case pure-kernel verification over all `6^4 = 1296` normalized `K_5` systems! -/
def checkK5Entry (a b c d : Fin 6) : Bool :=
  let R := k5FromIdx a b c d
  let ok4 := (List.finRange 5).all fun k => !isBad4Fast (restrictRot R (k5Sub4 k).toEmbedding)
  let ok5 := !((R 1, R 2, R 3, R 4) ∈ bad5RowsTable)
  if ok4 && ok5 then
    match k5Witness a b c d with
    | none => false
    | some (ci, p) =>
      let pinj := (List.finRange 5).all fun i => (List.finRange 5).all fun j => (p i == p j) == (i == j)
      let strictOk := (List.finRange 5).all fun k =>
        let g := k5Sub4 k
        match quadCross4Fast (restrictRot R g.toEmbedding) with
        | none => true
        | some ((i1, i2), (j1, j2)) =>
          let u1 := p (g i1); let u2 := p (g i2); let v1 := p (g j1); let v2 := p (g j2)
          decide (k5CaseCostNat ci u1 v1 + k5CaseCostNat ci u2 v2 < k5CaseCostNat ci u1 u2 + k5CaseCostNat ci v1 v2) &&
          decide (k5CaseCostNat ci u1 v2 + k5CaseCostNat ci u2 v1 < k5CaseCostNat ci u1 u2 + k5CaseCostNat ci v1 v2)
      pinj && strictOk
  else true

lemma checkK5Entry_all : ∀ a b c d : Fin 6, checkK5Entry a b c d = true := by
  decide

lemma k5CaseTour_ok : ∀ ci : Fin 5,
    Function.Injective (k5CaseTourVec ci) ∧
    ∀ i : Fin 5, k5CaseCostNat ci (k5CaseTourVec ci i) (k5CaseTourVec ci (nextFin (by decide) i)) = 0 := by
  decide

/-- Every valid Kynčl-realizable 5-vertex rotation system admits strict uncrossing costs
with exact subtour relaxation. -/
theorem order5_admits_exact_strict_uncrossing
    {R : RotSys 5} (hV : IsValidRotSys R) (hK : IsKynclRealizable R) :
    ∃ w : Edge 5 → ℝ, StrictUncrossing (rotCross R) w ∧ IsSubtourExact (by decide : 3 ≤ 5) w := by
  -- Normalize row 0 of R via σ₀ = normRow0Fn R!
  let σ₀ : Equiv.Perm (Fin 5) := Equiv.ofBijective (normRow0Fn R) (normRow0Fn_bijective hV)
  let N : RotSys 5 := normRow0Rot R
  have hN_equiv : RotEquiv (restrictRot R σ₀.toEmbedding) N := fun i => rotMin_isCyclicShift _
  have hN_valid : IsValidRotSys N := rotEquiv_isValid hN_equiv (restrictRot_isValid hV σ₀.toEmbedding)
  have hN_row0 : N 0 = [1, 2, 3, 4] := normRow0Rot_row0 hV
  have hN_real : IsKynclRealizable N := by
    have h1 : IsKynclRealizable (restrictRot R σ₀.toEmbedding) := (isKynclRealizable_relabel R σ₀).mpr hK
    have htrans : ∀ {k : ℕ} (B : RotSys k), SubRotIso N B → SubRotIso (restrictRot R σ₀.toEmbedding) B := by
      rintro k B ⟨f, rev, hrot⟩
      refine ⟨f, rev, ?_⟩
      cases rev
      · exact (hN_equiv.restrict f).trans hrot
      · exact (hN_equiv.reverse.restrict f).trans hrot
    exact ⟨fun h => h1.1 (htrans _ h), fun h => h1.2.1 (htrans _ h), fun h => h1.2.2 (htrans _ h)⟩
  -- Express each row N 1..4 as 0 :: perm3List ... idx!
  have hrow_idx : ∀ (v : Fin 5) (hv : v ≠ 0) (l : List (Fin 5)),
      l = rotMin l → l.Nodup → (∀ u : Fin 5, u ∈ l ↔ u ≠ v) →
      ∃ idx : Fin 6, l = 0 :: perm3List
        (if v = 1 then 2 else 1)
        (if v = 1 ∨ v = 2 then 3 else 2)
        (if v = 4 then 3 else 4) idx := by
    intro v hv l hrm hnd hmem
    -- Head of l = rotMin l is 0 (the unique minimum element ≠ v)!
    have h0_mem : (0 : Fin 5) ∈ l := (hmem 0).mpr hv.symm
    have hlen : l.length = 4 := by
      have hperm : l.Perm ((List.finRange 5).filter (· ≠ v)) := by
        refine (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange 5).filter _)).mpr fun u => ?_
        simp [hmem, List.mem_finRange]
      rw [hperm.length_eq]; fin_cases v <;> decide
    -- Destructure l = [a0, a1, a2, a3] and verify a0 = 0 (since l = rotMin l)!
    match hl : l with
    | [x0, x1, x2, x3] =>
      have hx0 : x0 = 0 := by
        -- Since l = rotMin l and 0 ∈ l, foldl min x0 [x1, x2, x3] = 0, so rotMin l starts with 0!
        have hmin0 : [x1, x2, x3].foldl min x0 = 0 := by
          have hle0 : [x1, x2, x3].foldl min x0 ≤ 0 := by
            have hfold : ∀ (z : Fin 5) (zs : List (Fin 5)), ∀ w ∈ z :: zs, zs.foldl min z ≤ w := by
              intro z zs; induction zs generalizing z with
              | nil => simp
              | cons y ys ih =>
                intro w hw; simp only [List.foldl_cons]
                rcases List.mem_cons.mp hw with h | hw'
                · rw [h]; exact le_trans (ih (min z y) (min z y) (List.mem_cons_self ..)) (min_le_left z y)
                · rcases List.mem_cons.mp hw' with h | hws
                  · rw [h]; exact le_trans (ih (min z y) (min z y) (List.mem_cons_self ..)) (min_le_right z y)
                  · exact ih (min z y) w (List.mem_cons_of_mem _ hws)
            exact hfold x0 [x1, x2, x3] 0 (hl ▸ h0_mem)
          exact Fin.ext (Nat.eq_zero_of_le_zero hle0)
        have hget : (rotMin [x0, x1, x2, x3])[0]? = some 0 := by
          simp only [rotMin, hmin0]
          have hlt : [x0, x1, x2, x3].idxOf 0 < [x0, x1, x2, x3].length :=
            List.idxOf_lt_length_of_mem (hl ▸ h0_mem)
          have hlt4 : [x0, x1, x2, x3].idxOf 0 < 4 := hlt
          rw [List.getElem?_rotate (by omega)]
          simp [Nat.mod_eq_of_lt hlt4, List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
        rw [← hrm] at hget
        exact Option.some.inj hget
      subst hx0
      have hnd' : ([0, x1, x2, x3] : List (Fin 5)).Nodup := hl ▸ hnd
      have hmem' : ∀ u : Fin 5, u ∈ ([0, x1, x2, x3] : List (Fin 5)) ↔ u ≠ v := hl ▸ hmem
      have hfin : ∀ (v : Fin 5) (x1 x2 x3 : Fin 5), v ≠ 0 →
          ([0, x1, x2, x3] : List (Fin 5)).Nodup →
          (∀ u : Fin 5, u ∈ ([0, x1, x2, x3] : List (Fin 5)) ↔ u ≠ v) →
          ∃ idx : Fin 6, ([0, x1, x2, x3] : List (Fin 5)) =
            0 :: perm3List (if v = 1 then 2 else 1) (if v = 1 ∨ v = 2 then 3 else 2) (if v = 4 then 3 else 4) idx := by
        decide
      exact hfin v x1 x2 x3 hv hnd' hmem'
    | [] => simp [hl] at hlen
    | [_] => simp [hl] at hlen
    | [_, _] => simp [hl] at hlen
    | [_, _, _] => simp [hl] at hlen
    | _ :: _ :: _ :: _ :: _ :: _ => simp [hl] at hlen
  have hN_idem : ∀ v : Fin 5, N v = rotMin (N v) := fun v => by
    have hnd_src := (restrictRot_isValid hV σ₀.toEmbedding v).1
    exact rotMin_eq_of_isCyclicShift hnd_src (rotMin_isCyclicShift _)
  obtain ⟨a, ha⟩ := hrow_idx 1 (by decide) (N 1) (hN_idem 1) (hN_valid 1).1 (hN_valid 1).2
  obtain ⟨b, hb⟩ := hrow_idx 2 (by decide) (N 2) (hN_idem 2) (hN_valid 2).1 (hN_valid 2).2
  obtain ⟨c, hc⟩ := hrow_idx 3 (by decide) (N 3) (hN_idem 3) (hN_valid 3).1 (hN_valid 3).2
  obtain ⟨d, hd⟩ := hrow_idx 4 (by decide) (N 4) (hN_idem 4) (hN_valid 4).1 (hN_valid 4).2
  have hN_eq : N = k5FromIdx a b c d := by
    funext v; fin_cases v
    · exact hN_row0
    · simpa [k5FromIdx] using ha
    · simpa [k5FromIdx] using hb
    · simpa [k5FromIdx] using hc
    · simpa [k5FromIdx] using hd
  -- Unpack checkK5Entry_all a b c d!
  have hfast := (isKynclRealizable_iff_fast hN_valid).mp hN_real
  have hok4 : ((List.finRange 5).all fun k => !isBad4Fast (restrictRot (k5FromIdx a b c d) (k5Sub4 k).toEmbedding)) = true := by
    rw [List.all_eq_true]
    intro k _
    rw [← hN_eq, hfast.1 (k5Sub4 k)]; rfl
  have hok5 : (!((k5FromIdx a b c d 1, k5FromIdx a b c d 2, k5FromIdx a b c d 3, k5FromIdx a b c d 4) ∈ bad5RowsTable)) = true := by
    have h5 := hfast.2 (OrderIso.refl (Fin 5)).toOrderEmbedding
    have hN_isBad : isBad5Fast N = false := by
      have hId : restrictRot N (OrderIso.refl (Fin 5)).toOrderEmbedding.toEmbedding = N := by
        have hcoe : ∀ x : Fin 5, ((OrderIso.refl (Fin 5)).toOrderEmbedding.toEmbedding) x = x := fun _ => rfl
        funext i; simp only [restrictRot, hcoe]
        have hmap : ∀ x : Fin 5, ((List.finRange 5).find? fun j => j == x) = some x := fun x =>
          (find?_finRange_eq_some_iff (Function.Embedding.refl (Fin 5)) x x).mpr rfl
        simp [hmap]
      rwa [hId] at h5
    have hnr_id : normRow0Rot N = N := by
      have hfn_id : ∀ i : Fin 5, normRow0Fn N i = i := fun i => by
        have hrm0 : rotMin (N 0) = [1, 2, 3, 4] := by rw [hN_row0]; decide
        fin_cases i <;> simp [normRow0Fn, hrm0]
      funext i; simp only [normRow0Rot, hfn_id]
      have hmap : ∀ x : Fin 5, ((List.finRange 5).find? fun j => j == x) = some x := fun x =>
        (find?_finRange_eq_some_iff (Function.Embedding.refl (Fin 5)) x x).mpr rfl
      simp [hmap, ← hN_idem i]
    rw [← hN_eq]
    simp only [isBad5Fast, hnr_id] at hN_isBad
    simp [hN_isBad]
  have hchk := checkK5Entry_all a b c d
  simp only [checkK5Entry, hok4, hok5, Bool.and_self, ↓reduceIte] at hchk
  cases hwit : k5Witness a b c d with
  | none => simp [hwit] at hchk
  | some cp =>
    rcases cp with ⟨ci, p⟩
    simp only [hwit, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hpinj_b, hstrict_b⟩
    have hpinj : Function.Injective p := by
      intro i j hij
      rw [List.all_eq_true] at hpinj_b
      have h1 := hpinj_b i (List.mem_finRange i)
      rw [List.all_eq_true] at h1
      have h2 := h1 j (List.mem_finRange j)
      simpa [hij] using h2
    let pPerm : Equiv.Perm (Fin 5) :=
      Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hpinj, rfl⟩)
    -- Define cost vector wN on N via k5CaseCostNat ci ∘ p!
    let wN : Edge 5 → ℝ := fun e => (k5CaseCostNat ci (p e.1.1) (p e.1.2) : ℝ)
    have hsym_k5_all : ∀ (c u v : Fin 5), k5CaseCostNat c u v = k5CaseCostNat c v u := by decide
    have hsym_k5 : ∀ u v : Fin 5, k5CaseCostNat ci u v = k5CaseCostNat ci v u := hsym_k5_all ci
    have hwN_strict : StrictUncrossing (rotCross N) wN := by
      intro e₁ e₂ hc
      have hdisj := (rotCross_isSimpleCrossingRel N).2 e₁ e₂ hc
      -- Find the unique vertex k ∉ {e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2}; then k5Sub4 k enumerates the 4 endpoints!
      let S : Finset (Fin 5) := {e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2}
      have hcard : S.card = 4 := by
        have h12 : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2
        have h34 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2
        have ⟨h13, h14, h23, h24⟩ := hdisj
        rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
            Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
      let g : Fin 4 ↪o Fin 5 := S.orderEmbOfFin hcard
      -- Every strictly increasing Fin 4 ↪o Fin 5 equals k5Sub4 k for some k : Fin 5!
      have hg_sub4 : ∃ k : Fin 5, g = k5Sub4 k := by
        have hfin : ∀ (x0 x1 x2 x3 : Fin 5) (h01 : x0 < x1) (h12 : x1 < x2) (h23 : x2 < x3),
            ∃ k : Fin 5, ∀ i : Fin 4, mkOrd4 x0 x1 x2 x3 h01 h12 h23 i = k5Sub4 k i := by
          decide
        obtain ⟨k, hk⟩ := hfin (g 0) (g 1) (g 2) (g 3) (g.strictMono (by decide)) (g.strictMono (by decide)) (g.strictMono (by decide))
        exact ⟨k, DFunLike.ext _ _ fun i => by rw [orderEmb4_eq_mkOrd4 g]; exact hk i⟩
      obtain ⟨k, hgk⟩ := hg_sub4
      let iso : Fin 4 ≃o S := S.orderIsoOfFin hcard
      let idx (x : Fin 5) (hx : x ∈ S) : Fin 4 := iso.symm ⟨x, hx⟩
      have hg_idx : ∀ x hx, g (idx x hx) = x := fun x hx => congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
      let u₁ : Edge 4 := ⟨(idx e₁.1.1 (by simp [S]), idx e₁.1.2 (by simp [S])),
        g.lt_iff_lt.mp (by rw [hg_idx, hg_idx]; exact e₁.2)⟩
      let u₂ : Edge 4 := ⟨(idx e₂.1.1 (by simp [S]), idx e₂.1.2 (by simp [S])),
        g.lt_iff_lt.mp (by rw [hg_idx, hg_idx]; exact e₂.2)⟩
      have he1 : mkEdge (g u₁.1.1) (g u₁.1.2) (fun h => ne_of_lt u₁.2 (g.injective h)) = e₁ := by
        apply Subtype.ext; simp [mkEdge, u₁, hg_idx, e₁.2]
      have he2 : mkEdge (g u₂.1.1) (g u₂.1.2) (fun h => ne_of_lt u₂.2 (g.injective h)) = e₂ := by
        apply Subtype.ext; simp [mkEdge, u₂, hg_idx, e₂.2]
      have hrc := (rotCross_of_orderEmb hN_valid g u₁ u₂).mp (by rwa [he1, he2])
      rw [List.all_eq_true] at hstrict_b
      have hsk := hstrict_b k (List.mem_finRange k)
      rw [← hN_eq, ← hgk] at hsk
      have hev : ∀ x y : Fin 5, x ≠ y → edgeCost wN x y = (k5CaseCostNat ci (p x) (p y) : ℝ) := fun x y hxy => by
        unfold edgeCost wN mkEdge
        rw [dif_pos hxy]
        split_ifs
        · rfl
        · exact congrArg Nat.cast (hsym_k5 (p y) (p x))
      have ⟨h13, h14, h23, h24⟩ := hdisj
      rw [hev _ _ h13, hev _ _ h24, hev _ _ h14, hev _ _ h23]
      unfold wN
      rcases hrc with hq | hq
      · rw [hq] at hsk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsk
        have hu11 : g u₁.1.1 = e₁.1.1 := hg_idx _ _
        have hu12 : g u₁.1.2 = e₁.1.2 := hg_idx _ _
        have hu21 : g u₂.1.1 = e₂.1.1 := hg_idx _ _
        have hu22 : g u₂.1.2 = e₂.1.2 := hg_idx _ _
        rw [hu11, hu12, hu21, hu22] at hsk
        exact ⟨by exact_mod_cast hsk.1, by exact_mod_cast hsk.2⟩
      · rw [hq] at hsk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsk
        have hu11 : g u₁.1.1 = e₁.1.1 := hg_idx _ _
        have hu12 : g u₁.1.2 = e₁.1.2 := hg_idx _ _
        have hu21 : g u₂.1.1 = e₂.1.1 := hg_idx _ _
        have hu22 : g u₂.1.2 = e₂.1.2 := hg_idx _ _
        rw [hu11, hu12, hu21, hu22, hsym_k5 (p e₂.1.1) (p e₁.1.1), hsym_k5 (p e₂.1.2) (p e₁.1.2),
            hsym_k5 (p e₂.1.1) (p e₁.1.2), hsym_k5 (p e₂.1.2) (p e₁.1.1)] at hsk
        have h1' : (k5CaseCostNat ci (p e₁.1.1) (p e₂.1.1) : ℝ) + (k5CaseCostNat ci (p e₁.1.2) (p e₂.1.2) : ℝ) <
            (k5CaseCostNat ci (p e₂.1.1) (p e₂.1.2) : ℝ) + (k5CaseCostNat ci (p e₁.1.1) (p e₁.1.2) : ℝ) := by exact_mod_cast hsk.1
        have h2' : (k5CaseCostNat ci (p e₁.1.2) (p e₂.1.1) : ℝ) + (k5CaseCostNat ci (p e₁.1.1) (p e₂.1.2) : ℝ) <
            (k5CaseCostNat ci (p e₂.1.1) (p e₂.1.2) : ℝ) + (k5CaseCostNat ci (p e₁.1.1) (p e₁.1.2) : ℝ) := by exact_mod_cast hsk.2
        exact ⟨by linarith, by linarith⟩
    -- Zero-cost tour for wN: τ := (k5CaseTourPerm ci).trans pPerm.symm!
    have ⟨htour_inj, htour_zero⟩ := k5CaseTour_ok ci
    let tourPerm : Equiv.Perm (Fin 5) :=
      (Equiv.ofBijective (k5CaseTourVec ci) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨htour_inj, rfl⟩)).trans pPerm.symm
    have hwN_exact : IsSubtourExact (by decide : 3 ≤ 5) wN := by
      refine ⟨tourEdges (by decide) tourPerm, ⟨tourPerm, rfl⟩, fun x hx => ?_⟩
      have hzero : ∑ e ∈ tourEdges (by decide) tourPerm, wN e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        rcases (Finset.mem_filter.mp he).2 with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · have hp1 : p e.1.1 = k5CaseTourVec ci i := by
            rw [h1]; exact pPerm.apply_symm_apply _
          have hp2 : p e.1.2 = k5CaseTourVec ci (nextFin (by decide) i) := by
            rw [h2]; exact pPerm.apply_symm_apply _
          simp [wN, hp1, hp2, htour_zero i]
        · have hp1 : p e.1.1 = k5CaseTourVec ci (nextFin (by decide) i) := by
            rw [h1]; exact pPerm.apply_symm_apply _
          have hp2 : p e.1.2 = k5CaseTourVec ci i := by
            rw [h2]; exact pPerm.apply_symm_apply _
          simp [wN, hp1, hp2, hsym_k5, htour_zero i]
      rw [hzero]
      exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 e)
    -- Transfer from N to restrictRot R σ₀ (via hN_equiv) and then pull back to R via σ₀!
    have hw_rel : StrictUncrossing (rotCross (restrictRot R σ₀.toEmbedding)) wN := by
      intro e₁ e₂ hc
      apply hwN_strict e₁ e₂
      rcases hc with ⟨f, hf, h1, h2⟩
      exact ⟨f, (hN_equiv.symm.restrict f).trans hf, h1, h2⟩
    exact ⟨fun e => wN (permEdge σ₀.symm e),
      strictUncrossing_pullback σ₀ hw_rel,
      isSubtourExact_pullback (by decide) σ₀ hwN_exact⟩

/-- **Core Theorem 5 (Minimality at Order 6: Orders 3, 4, and 5 Always Admit Exact Strict Uncrossing Costs):**
Every valid Kynčl-realizable rotation system of order `n ∈ {3, 4, 5}` admits strict uncrossing
edge costs with an exact subtour relaxation. Together with `d6_no_strict_uncrossing`, six is the
least order at least three of a valid Kynčl-realizable rotation system admitting no strict
uncrossing costs. -/
theorem small_orders_3_4_5_admit_exact_strict_uncrossing
    {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    {R : RotSys n} (hV : IsValidRotSys R) (hK : IsKynclRealizable R) :
    ∃ w : Edge n → ℝ, StrictUncrossing (rotCross R) w ∧ IsSubtourExact hn3 w := by
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- Order 3: zero crossings, w = 0 is exact with identity tour!
    refine ⟨fun _ => 0, ?_, ⟨tourEdges (by decide) (Equiv.refl (Fin 3)), ⟨Equiv.refl (Fin 3), rfl⟩,
      fun x _ => by simp⟩⟩
    intro e₁ e₂ ⟨f, _, _, _⟩
    have hcard := Fintype.card_le_of_injective f f.injective
    simp at hcard
  · -- Order 4: at most one crossing pair (from quadCross4Fast R); give one crossing edge cost 1, others 0!
    cases hq : quadCross4Fast R with
    | none =>
      refine ⟨fun _ => 0, ?_, ⟨tourEdges (by decide) (Equiv.refl (Fin 4)), ⟨Equiv.refl (Fin 4), rfl⟩,
        fun x _ => by simp⟩⟩
      intro e₁ e₂ hc
      have h := (rotCross_four_iff hV e₁ e₂).mp hc
      simp [hq] at h
    | some p =>
      -- Only 3 possible values of quadCross4Fast R: ((0,2),(1,3)), ((0,3),(1,2)), ((0,1),(2,3))
      have h3 : p = ((0, 2), (1, 3)) ∨ p = ((0, 3), (1, 2)) ∨ p = ((0, 1), (2, 3)) := by
        cases h0 : bit4 R 0 <;> cases h1 : bit4 R 1 <;> cases h2 : bit4 R 2 <;> cases h3 : bit4 R 3 <;>
          simp [quadCross4Fast, h0, h1, h2, h3] at hq <;> subst hq <;> simp
      have hsolve : ∀ (e_hi : Edge 4) (τ : Equiv.Perm (Fin 4)),
          (∀ e₁ e₂ : Edge 4, (p = (e₁.1, e₂.1) ∨ p = (e₂.1, e₁.1)) →
            let wN : Fin 4 → Fin 4 → ℕ := fun a b =>
              if (a = e_hi.1.1 ∧ b = e_hi.1.2) ∨ (a = e_hi.1.2 ∧ b = e_hi.1.1) then 1 else 0
            wN e₁.1.1 e₂.1.1 + wN e₁.1.2 e₂.1.2 < wN e₁.1.1 e₁.1.2 + wN e₂.1.1 e₂.1.2 ∧
            wN e₁.1.1 e₂.1.2 + wN e₁.1.2 e₂.1.1 < wN e₁.1.1 e₁.1.2 + wN e₂.1.1 e₂.1.2) →
          e_hi ∉ tourEdges (by decide : 0 < 4) τ →
          ∃ w : Edge 4 → ℝ, StrictUncrossing (rotCross R) w ∧ IsSubtourExact (by decide : 3 ≤ 4) w := by
        intro e_hi τ hstr hnot
        let wN : Fin 4 → Fin 4 → ℕ := fun a b =>
          if (a = e_hi.1.1 ∧ b = e_hi.1.2) ∨ (a = e_hi.1.2 ∧ b = e_hi.1.1) then 1 else 0
        let w : Edge 4 → ℝ := fun e => (wN e.1.1 e.1.2 : ℝ)
        have hev : ∀ a b : Fin 4, a ≠ b → edgeCost w a b = (wN a b : ℝ) := fun a b hab => by
          unfold edgeCost w mkEdge
          rw [dif_pos hab]
          split_ifs
          · rfl
          · exact congrArg Nat.cast (by unfold wN; simp [or_comm, and_comm])
        refine ⟨w, fun e₁ e₂ hc => ?_, ⟨tourEdges (by decide) τ, ⟨τ, rfl⟩, fun x hx => ?_⟩⟩
        · have hdisj := (rotCross_isSimpleCrossingRel R).2 e₁ e₂ hc
          have h := (rotCross_four_iff hV e₁ e₂).mp hc
          rw [hq] at h
          simp only [Option.some.injEq] at h
          have ⟨h1, h2⟩ := hstr e₁ e₂ h
          rw [hev _ _ hdisj.1, hev _ _ hdisj.2.2.2, hev _ _ hdisj.2.1, hev _ _ hdisj.2.2.1]
          dsimp only [w]
          exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        · have h0 : ∑ e ∈ tourEdges (by decide) τ, w e = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            have hne : e ≠ e_hi := fun h => hnot (h ▸ he)
            have hw0 : wN e.1.1 e.1.2 = 0 := by
              unfold wN; split_ifs with h
              · exfalso; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hne (Subtype.ext (Prod.ext h1 h2))
                · have he2 := e.2; have hhi2 := e_hi.2; rw [h1, h2] at he2; exact lt_asymm he2 hhi2
              · rfl
            simp [w, hw0]
          rw [h0]
          exact Finset.sum_nonneg fun e _ => mul_nonneg (Nat.cast_nonneg _) (hx.1 e)
      rcases h3 with rfl | rfl | rfl
      · -- Crossing (0, 2) vs (1, 3): cost 1 on (0, 2), tour 0-1-2-3!
        exact hsolve ⟨(0, 2), by decide⟩ (Equiv.refl (Fin 4)) (by decide) (by decide)
      · -- Crossing (0, 3) vs (1, 2): cost 1 on (0, 3), tour 0-1-3-2!
        exact hsolve ⟨(0, 3), by decide⟩ ⟨![0, 1, 3, 2], ![0, 1, 3, 2], by decide, by decide⟩ (by decide) (by decide)
      · -- Crossing (0, 1) vs (2, 3): cost 1 on (0, 1), tour 0-2-1-3!
        exact hsolve ⟨(0, 1), by decide⟩ ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩ (by decide) (by decide)
  · exact order5_admits_exact_strict_uncrossing hV hK

end PlaneLamanTour
