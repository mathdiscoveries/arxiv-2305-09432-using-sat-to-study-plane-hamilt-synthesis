/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour.RotationSys
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Real.Sqrt

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Regular `n`-gon Chord Lengths, Strict Uncrossing, and Exact Subtour Bound -/

/-- Vertex `k` of the regular `n`-gon on the unit circle in `ℝ²`. -/
noncomputable def ngonPt (n : ℕ) (k : Fin n) : ℝ × ℝ :=
  (Real.cos (2 * Real.pi * (k.val : ℝ) / (n : ℝ)),
   Real.sin (2 * Real.pi * (k.val : ℝ) / (n : ℝ)))

/-- Euclidean distance in `ℝ²`. -/
noncomputable def dist2 (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Regular `n`-gon chord-length cost function `w e = ‖pt e.1 - pt e.2‖₂`. -/
noncomputable def ngonCost (n : ℕ) (e : Edge n) : ℝ :=
  dist2 (ngonPt n e.1.1) (ngonPt n e.1.2)

lemma dist2_symm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by
  unfold dist2; congr 1; ring

lemma dist2_nonneg (p q : ℝ × ℝ) : 0 ≤ dist2 p q :=
  Real.sqrt_nonneg _

lemma dist2_sq (p q : ℝ × ℝ) : dist2 p q ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Strict 2D triangle inequality: if `(p - r)` and `(q - r)` are not collinear
(`det(p - r, q - r) ≠ 0`), then `dist2 p q < dist2 p r + dist2 r q`. -/
lemma dist2_triangle_strict (p q r : ℝ × ℝ)
    (hdet : (p.1 - r.1) * (r.2 - q.2) - (p.2 - r.2) * (r.1 - q.1) ≠ 0) :
    dist2 p q < dist2 p r + dist2 r q := by
  let u1 := p.1 - r.1; let u2 := p.2 - r.2
  let v1 := r.1 - q.1; let v2 := r.2 - q.2
  have hsq_pos : 0 < (u1 * v2 - u2 * v1) ^ 2 := sq_pos_of_ne_zero hdet
  have hcs_sq : (u1 * v1 + u2 * v2) ^ 2 < (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
    nlinarith
  have hprod_eq : (dist2 p r * dist2 r q) ^ 2 = (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) := by
    rw [mul_pow, dist2_sq, dist2_sq]
  have hprod_nn : 0 ≤ dist2 p r * dist2 r q := mul_nonneg (dist2_nonneg _ _) (dist2_nonneg _ _)
  have hdot_lt : u1 * v1 + u2 * v2 < dist2 p r * dist2 r q := by
    by_contra hge
    push Not at hge
    nlinarith
  have hpq_sq : dist2 p q ^ 2 < (dist2 p r + dist2 r q) ^ 2 := by
    have h1 : dist2 p q ^ 2 = (u1 + v1) ^ 2 + (u2 + v2) ^ 2 := by
      rw [dist2_sq]; dsimp [u1, u2, v1, v2]; ring
    have h2 : (dist2 p r + dist2 r q) ^ 2 = (u1 ^ 2 + u2 ^ 2) + (v1 ^ 2 + v2 ^ 2) + 2 * (dist2 p r * dist2 r q) := by
      have hr1 := dist2_sq p r; have hr2 := dist2_sq r q
      dsimp [u1, u2, v1, v2]; nlinarith
    nlinarith
  have hsum_nn : 0 ≤ dist2 p r + dist2 r q := add_nonneg (dist2_nonneg _ _) (dist2_nonneg _ _)
  nlinarith [dist2_nonneg p q]

/-- Collinear segment split: if `P = (1 - t) • A + t • B` with `0 ≤ t ≤ 1`, then
`dist2 A P + dist2 P B = dist2 A B`. -/
lemma dist2_collinear_split (A B : ℝ × ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let P : ℝ × ℝ := ((1 - t) * A.1 + t * B.1, (1 - t) * A.2 + t * B.2)
    dist2 A P + dist2 P B = dist2 A B := by
  intro P
  have h1 : dist2 A P = t * dist2 A B := by
    unfold dist2
    have hsq : (A.1 - P.1) ^ 2 + (A.2 - P.2) ^ 2 = t ^ 2 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) := by
      dsimp [P]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0]
  have h2 : dist2 P B = (1 - t) * dist2 A B := by
    unfold dist2
    have hsq : (P.1 - B.1) ^ 2 + (P.2 - B.2) ^ 2 = (1 - t) ^ 2 * ((A.1 - B.1) ^ 2 + (A.2 - B.2) ^ 2) := by
      dsimp [P]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg (1 - t)), Real.sqrt_sq (by linarith)]
  rw [h1, h2]; ring

/-- Closed-form chord length on the unit circle: for `α < β < α + 2π`,
`dist2 (cos α, sin α) (cos β, sin β) = 2 * sin ((β - α) / 2)`. -/
lemma dist2_unitCircle (α β : ℝ) (h1 : α < β) (h2 : β - α < 2 * Real.pi) :
    dist2 (Real.cos α, Real.sin α) (Real.cos β, Real.sin β) = 2 * Real.sin ((β - α) / 2) := by
  unfold dist2
  have htrig : (Real.cos α - Real.cos β) ^ 2 + (Real.sin α - Real.sin β) ^ 2 =
      (2 * Real.sin ((β - α) / 2)) ^ 2 := by
    have hcs1 := Real.cos_sq_add_sin_sq α
    have hcs2 := Real.cos_sq_add_sin_sq β
    have hsub := Real.cos_sub β α
    have hdouble : Real.cos (β - α) = 1 - 2 * Real.sin ((β - α) / 2) ^ 2 := by
      have h := Real.cos_two_mul' ((β - α) / 2)
      have hsq := Real.cos_sq_add_sin_sq ((β - α) / 2)
      have h2eq : 2 * ((β - α) / 2) = β - α := by ring
      rw [h2eq] at h; linarith
    nlinarith
  rw [htrig, Real.sqrt_sq]
  have hsin_pos : 0 < Real.sin ((β - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  linarith

/-- Positive signed area of a counterclockwise triple on the unit circle, at angles
`α < β < γ < α + 2π`. -/
lemma det_unitCircle_triple_pos {α β γ : ℝ} (h1 : α < β) (h2 : β < γ) (h3 : γ < α + 2 * Real.pi) :
    0 < (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
        (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) := by
  let x := (β - α) / 2
  let y := (γ - β) / 2
  have hid :
      (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
      (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
      4 * Real.sin x * Real.sin y * Real.sin (x + y) := by
    have h1' : Real.sin (β - α) = Real.sin β * Real.cos α - Real.cos β * Real.sin α := Real.sin_sub β α
    have h2' : Real.sin (γ - β) = Real.sin γ * Real.cos β - Real.cos γ * Real.sin β := Real.sin_sub γ β
    have h3' : Real.sin (γ - α) = Real.sin γ * Real.cos α - Real.cos γ * Real.sin α := Real.sin_sub γ α
    have hdet :
        (Real.cos β - Real.cos α) * (Real.sin γ - Real.sin α) -
        (Real.sin β - Real.sin α) * (Real.cos γ - Real.cos α) =
        Real.sin (β - α) + Real.sin (γ - β) - Real.sin (γ - α) := by linarith
    have hx : β - α = 2 * x := by dsimp [x]; ring
    have hy : γ - β = 2 * y := by dsimp [y]; ring
    have hxy : γ - α = 2 * (x + y) := by dsimp [x, y]; ring
    rw [hdet, hx, hy, hxy, Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul,
      Real.sin_add, Real.cos_add]
    have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
    have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := Real.cos_sq' y
    have hstep : 2 * Real.sin x * Real.cos x + 2 * Real.sin y * Real.cos y -
        2 * (Real.sin x * Real.cos y + Real.cos x * Real.sin y) *
          (Real.cos x * Real.cos y - Real.sin x * Real.sin y) =
        2 * Real.sin x * Real.cos x * (1 - Real.cos y ^ 2 + Real.sin y ^ 2) +
        2 * Real.sin y * Real.cos y * (1 - Real.cos x ^ 2 + Real.sin x ^ 2) := by ring
    rw [hstep, hcx, hcy]; ring
  rw [hid]
  have hx_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  have hy_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by dsimp [y]; linarith) (by dsimp [y]; linarith)
  have hxy_pos : 0 < Real.sin (x + y) := Real.sin_pos_of_pos_of_lt_pi (by dsimp [x, y]; linarith) (by dsimp [x, y]; linarith)
  positivity

/-- Four strictly cyclic points on the unit circle satisfy the strict crossing inequality:
the sum of diagonal lengths strictly exceeds both opposite-side sums. -/
lemma unitCircle_strict_crossing {φ₁ φ₂ φ₃ φ₄ : ℝ}
    (h12 : φ₁ < φ₂) (h23 : φ₂ < φ₃) (h34 : φ₃ < φ₄) (h41 : φ₄ < φ₁ + 2 * Real.pi) :
    let A : ℝ × ℝ := (Real.cos φ₁, Real.sin φ₁)
    let B : ℝ × ℝ := (Real.cos φ₂, Real.sin φ₂)
    let C : ℝ × ℝ := (Real.cos φ₃, Real.sin φ₃)
    let D : ℝ × ℝ := (Real.cos φ₄, Real.sin φ₄)
    dist2 A B + dist2 C D < dist2 A C + dist2 B D ∧
    dist2 A D + dist2 B C < dist2 A C + dist2 B D := by
  intro A B C D
  let det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1
  let dABC : ℝ := det2 (B.1 - A.1, B.2 - A.2) (C.1 - A.1, C.2 - A.2)
  let dACD : ℝ := det2 (C.1 - A.1, C.2 - A.2) (D.1 - A.1, D.2 - A.2)
  let dABD : ℝ := det2 (B.1 - A.1, B.2 - A.2) (D.1 - A.1, D.2 - A.2)
  let dBCD : ℝ := det2 (C.1 - B.1, C.2 - B.2) (D.1 - B.1, D.2 - B.2)
  have hABC : 0 < dABC := det_unitCircle_triple_pos h12 h23 (by linarith)
  have hACD : 0 < dACD := det_unitCircle_triple_pos (lt_trans h12 h23) h34 h41
  have hABD : 0 < dABD := det_unitCircle_triple_pos h12 (lt_trans h23 h34) h41
  have hBCD : 0 < dBCD := det_unitCircle_triple_pos h23 h34 (by linarith)
  -- Key 2D identity: dABC + dACD = dABD + dBCD = det2 (C - A) (D - B)
  have harea_eq : dABC + dACD = dABD + dBCD := by
    dsimp [dABC, dACD, dABD, dBCD, det2]; ring
  have htot_pos : 0 < dABC + dACD := by linarith
  let s : ℝ := dABD / (dABD + dBCD)
  let t : ℝ := dABC / (dABC + dACD)
  have hs0 : 0 < s := div_pos hABD (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have ht0 : 0 < t := div_pos hABC htot_pos
  have ht1 : t < 1 := (div_lt_one htot_pos).mpr (by linarith)
  let P : ℝ × ℝ := ((1 - s) * A.1 + s * C.1, (1 - s) * A.2 + s * C.2)
  have hP_BD : P = ((1 - t) * B.1 + t * D.1, (1 - t) * B.2 + t * D.2) := by
    have hdenom : dABD + dBCD ≠ 0 := ne_of_gt (by linarith)
    have hdenom2 : dABC + dACD ≠ 0 := ne_of_gt htot_pos
    apply Prod.ext
    · dsimp [P, s, t]
      rw [← harea_eq]
      field_simp [hdenom2]
      dsimp [dABC, dACD, dABD, dBCD, det2]; ring
    · dsimp [P, s, t]
      rw [← harea_eq]
      field_simp [hdenom2]
      dsimp [dABC, dACD, dABD, dBCD, det2]; ring
  have hAC : dist2 A P + dist2 P C = dist2 A C := dist2_collinear_split A C (le_of_lt hs0) (le_of_lt hs1)
  have hBD : dist2 B P + dist2 P D = dist2 B D := by
    have h := dist2_collinear_split B D (le_of_lt ht0) (le_of_lt ht1)
    rwa [← hP_BD] at h
  -- Non-collinearity of (A, P, B), (C, P, D), (A, P, D), (B, P, C)
  have hdet_eq : (C.1 - A.1) * (D.2 - B.2) - (C.2 - A.2) * (D.1 - B.1) = dABC + dACD := by
    dsimp [dABC, dACD, det2]; ring
  have hAB : dist2 A B < dist2 A P + dist2 P B := by
    apply dist2_triangle_strict A B P
    have h1 : (A.1 - P.1) * (P.2 - B.2) - (A.2 - P.2) * (P.1 - B.1) = -(s * t * (dABC + dACD)) := by
      have hP1 : P.1 = (1 - t) * B.1 + t * D.1 := congrArg Prod.fst hP_BD
      have hP2 : P.2 = (1 - t) * B.2 + t * D.2 := congrArg Prod.snd hP_BD
      have hA1 : A.1 - P.1 = -s * (C.1 - A.1) := by dsimp [P]; ring
      have hA2 : A.2 - P.2 = -s * (C.2 - A.2) := by dsimp [P]; ring
      have hB1 : P.1 - B.1 = t * (D.1 - B.1) := by rw [hP1]; ring
      have hB2 : P.2 - B.2 = t * (D.2 - B.2) := by rw [hP2]; ring
      rw [hA1, hA2, hB1, hB2, ← hdet_eq]; ring
    rw [h1]; exact ne_of_lt (neg_lt_zero.mpr (mul_pos (mul_pos hs0 ht0) htot_pos))
  have hCD : dist2 C D < dist2 C P + dist2 P D := by
    apply dist2_triangle_strict C D P
    have h1 : (C.1 - P.1) * (P.2 - D.2) - (C.2 - P.2) * (P.1 - D.1) = -((1 - s) * (1 - t) * (dABC + dACD)) := by
      have hP1 : P.1 = (1 - t) * B.1 + t * D.1 := congrArg Prod.fst hP_BD
      have hP2 : P.2 = (1 - t) * B.2 + t * D.2 := congrArg Prod.snd hP_BD
      have hC1 : C.1 - P.1 = (1 - s) * (C.1 - A.1) := by dsimp [P]; ring
      have hC2 : C.2 - P.2 = (1 - s) * (C.2 - A.2) := by dsimp [P]; ring
      have hD1 : P.1 - D.1 = -(1 - t) * (D.1 - B.1) := by rw [hP1]; ring
      have hD2 : P.2 - D.2 = -(1 - t) * (D.2 - B.2) := by rw [hP2]; ring
      rw [hC1, hC2, hD1, hD2, ← hdet_eq]; ring
    rw [h1]; exact ne_of_lt (neg_lt_zero.mpr (mul_pos (mul_pos (sub_pos.mpr hs1) (sub_pos.mpr ht1)) htot_pos))
  have hAD : dist2 A D < dist2 A P + dist2 P D := by
    apply dist2_triangle_strict A D P
    have h1 : (A.1 - P.1) * (P.2 - D.2) - (A.2 - P.2) * (P.1 - D.1) = s * (1 - t) * (dABC + dACD) := by
      have hP1 : P.1 = (1 - t) * B.1 + t * D.1 := congrArg Prod.fst hP_BD
      have hP2 : P.2 = (1 - t) * B.2 + t * D.2 := congrArg Prod.snd hP_BD
      have hA1 : A.1 - P.1 = -s * (C.1 - A.1) := by dsimp [P]; ring
      have hA2 : A.2 - P.2 = -s * (C.2 - A.2) := by dsimp [P]; ring
      have hD1 : P.1 - D.1 = -(1 - t) * (D.1 - B.1) := by rw [hP1]; ring
      have hD2 : P.2 - D.2 = -(1 - t) * (D.2 - B.2) := by rw [hP2]; ring
      rw [hA1, hA2, hD1, hD2, ← hdet_eq]; ring
    rw [h1]; exact ne_of_gt (mul_pos (mul_pos hs0 (sub_pos.mpr ht1)) htot_pos)
  have hBC : dist2 B C < dist2 B P + dist2 P C := by
    apply dist2_triangle_strict B C P
    have h1 : (B.1 - P.1) * (P.2 - C.2) - (B.2 - P.2) * (P.1 - C.1) = -(t * (1 - s) * (dABC + dACD)) := by
      have hP1 : P.1 = (1 - t) * B.1 + t * D.1 := congrArg Prod.fst hP_BD
      have hP2 : P.2 = (1 - t) * B.2 + t * D.2 := congrArg Prod.snd hP_BD
      have hB1 : B.1 - P.1 = -t * (D.1 - B.1) := by rw [hP1]; ring
      have hB2 : B.2 - P.2 = -t * (D.2 - B.2) := by rw [hP2]; ring
      have hC1 : P.1 - C.1 = -(1 - s) * (C.1 - A.1) := by dsimp [P]; ring
      have hC2 : P.2 - C.2 = -(1 - s) * (C.2 - A.2) := by dsimp [P]; ring
      rw [hB1, hB2, hC1, hC2, ← hdet_eq]; ring
    rw [h1]; exact ne_of_lt (neg_lt_zero.mpr (mul_pos (mul_pos ht0 (sub_pos.mpr hs1)) htot_pos))
  have hPB : dist2 P B = dist2 B P := dist2_symm P B
  have hCP : dist2 C P = dist2 P C := dist2_symm C P
  constructor
  · calc dist2 A B + dist2 C D
        < (dist2 A P + dist2 P B) + (dist2 C P + dist2 P D) := add_lt_add hAB hCD
      _ = (dist2 A P + dist2 P C) + (dist2 B P + dist2 P D) := by rw [hPB, hCP]; ring
      _ = dist2 A C + dist2 B D := by rw [hAC, hBD]
  · calc dist2 A D + dist2 B C
        < (dist2 A P + dist2 P D) + (dist2 B P + dist2 P C) := add_lt_add hAD hBC
      _ = (dist2 A P + dist2 P C) + (dist2 B P + dist2 P D) := by ring
      _ = dist2 A C + dist2 B D := by rw [hAC, hBD]

/-- For `n ≥ 3`, regular `n`-gon chord costs satisfy strict uncrossing for `rotCross (convexRot n)`. -/
theorem ngonCost_strictUncrossing {n : ℕ} (hn : 3 ≤ n) :
    StrictUncrossing (rotCross (convexRot n)) (ngonCost n) := by
  intro e₁ e₂ hc
  rw [rotCross_convexRot_iff] at hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcost_ev : ∀ u v : Fin n, u ≠ v → edgeCost (ngonCost n) u v = dist2 (ngonPt n u) (ngonPt n v) := by
    intro u v huv
    unfold edgeCost ngonCost mkEdge
    rw [dif_pos huv]
    split_ifs
    · rfl
    · exact dist2_symm _ _
  have hangle_lt : ∀ {u v : Fin n}, u < v →
      2 * Real.pi * (u.val : ℝ) / (n : ℝ) < 2 * Real.pi * (v.val : ℝ) / (n : ℝ) := by
    intro u v huv
    have huv' : (u.val : ℝ) < (v.val : ℝ) := by exact_mod_cast huv
    have hpi : 0 < 2 * Real.pi := by positivity
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left huv' hpi) hn_pos
  have hangle_span : ∀ (u v : Fin n),
      2 * Real.pi * (v.val : ℝ) / (n : ℝ) < 2 * Real.pi * (u.val : ℝ) / (n : ℝ) + 2 * Real.pi := by
    intro u v
    have hvn : (v.val : ℝ) < (n : ℝ) := by exact_mod_cast v.isLt
    have hu0 : (0 : ℝ) ≤ (u.val : ℝ) := Nat.cast_nonneg _
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : 2 * Real.pi * (v.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ hn_pos]; nlinarith
    have h2 : 0 ≤ 2 * Real.pi * (u.val : ℝ) / (n : ℝ) := by positivity
    linarith
  rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · -- e₁ = (a, b), e₂ = (c, d) with a < c < b < d
    have ⟨hx, hy⟩ := unitCircle_strict_crossing
      (hangle_lt h1) (hangle_lt h2) (hangle_lt h3) (hangle_span e₁.1.1 e₂.1.2)
    rw [hcost_ev _ _ (ne_of_lt h1), hcost_ev _ _ (ne_of_lt h3),
      hcost_ev _ _ (ne_of_lt (lt_trans h1 (lt_trans h2 h3))), hcost_ev _ _ (ne_of_gt h2)]
    rw [dist2_symm (ngonPt n e₁.1.2) (ngonPt n e₂.1.1)]
    exact ⟨hx, hy⟩
  · -- e₂ = (c, d), e₁ = (a, b) with c < a < d < b
    have ⟨hx, hy⟩ := unitCircle_strict_crossing
      (hangle_lt h1) (hangle_lt h2) (hangle_lt h3) (hangle_span e₂.1.1 e₁.1.2)
    change dist2 (ngonPt n e₂.1.1) (ngonPt n e₁.1.1) + dist2 (ngonPt n e₂.1.2) (ngonPt n e₁.1.2) <
      dist2 (ngonPt n e₂.1.1) (ngonPt n e₂.1.2) + dist2 (ngonPt n e₁.1.1) (ngonPt n e₁.1.2) at hx
    change dist2 (ngonPt n e₂.1.1) (ngonPt n e₁.1.2) + dist2 (ngonPt n e₁.1.1) (ngonPt n e₂.1.2) <
      dist2 (ngonPt n e₂.1.1) (ngonPt n e₂.1.2) + dist2 (ngonPt n e₁.1.1) (ngonPt n e₁.1.2) at hy
    rw [hcost_ev _ _ (ne_of_gt h1), hcost_ev _ _ (ne_of_gt h3),
      hcost_ev _ _ (ne_of_lt h2), hcost_ev _ _ (ne_of_gt (lt_trans h1 (lt_trans h2 h3)))]
    have h1s : dist2 (ngonPt n e₁.1.1) (ngonPt n e₂.1.1) = dist2 (ngonPt n e₂.1.1) (ngonPt n e₁.1.1) := dist2_symm _ _
    have h2s : dist2 (ngonPt n e₁.1.2) (ngonPt n e₂.1.2) = dist2 (ngonPt n e₂.1.2) (ngonPt n e₁.1.2) := dist2_symm _ _
    have h3s : dist2 (ngonPt n e₁.1.2) (ngonPt n e₂.1.1) = dist2 (ngonPt n e₂.1.1) (ngonPt n e₁.1.2) := dist2_symm _ _
    unfold ngonCost
    rw [h1s, h2s, h3s]
    exact ⟨by linarith, by linarith⟩

/-- For `n ≥ 3`, regular `n`-gon chord costs have exact subtour relaxation (the proof uses the
boundary `n`-gon tour). -/
theorem ngonCost_isSubtourExact {n : ℕ} (hn : 3 ≤ n) :
    IsSubtourExact hn (ngonCost n) := by
  let hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  -- Closed form of ngonCost e = 2 * sin (π * (e.2 - e.1) / n)
  have hchord : ∀ e : Edge n,
      ngonCost n e = 2 * Real.sin (Real.pi * ((e.1.2.val - e.1.1.val : ℕ) : ℝ) / (n : ℝ)) := by
    intro e
    unfold ngonCost ngonPt
    have hlt : e.1.1.val < e.1.2.val := e.2
    have h1 : 2 * Real.pi * (e.1.1.val : ℝ) / (n : ℝ) < 2 * Real.pi * (e.1.2.val : ℝ) / (n : ℝ) := by
      have : (e.1.1.val : ℝ) < (e.1.2.val : ℝ) := by exact_mod_cast hlt
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left this (by positivity)) hn_pos
    have h2 : 2 * Real.pi * (e.1.2.val : ℝ) / (n : ℝ) - 2 * Real.pi * (e.1.1.val : ℝ) / (n : ℝ) < 2 * Real.pi := by
      have hdiff : ((e.1.2.val - e.1.1.val : ℕ) : ℝ) < (n : ℝ) := by
        exact_mod_cast (show e.1.2.val - e.1.1.val < n by have := e.1.2.isLt; omega)
      have hrew : 2 * Real.pi * (e.1.2.val : ℝ) / (n : ℝ) - 2 * Real.pi * (e.1.1.val : ℝ) / (n : ℝ) =
          2 * Real.pi * ((e.1.2.val - e.1.1.val : ℕ) : ℝ) / (n : ℝ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; ring
      rw [hrew, div_lt_iff₀ hn_pos]; nlinarith [Real.pi_pos]
    rw [dist2_unitCircle _ _ h1 h2]
    congr 2
    rw [Nat.cast_sub (le_of_lt hlt)]; ring
  -- Lower bound: every edge has cost ≥ 2 * sin (π / n)!
  let sMin : ℝ := 2 * Real.sin (Real.pi / (n : ℝ))
  have hge_min : ∀ e : Edge n, sMin ≤ ngonCost n e := by
    intro e
    rw [hchord e]
    dsimp [sMin]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    let k := e.1.2.val - e.1.1.val
    have hk1 : 1 ≤ k := by have := e.2; omega
    have hkn : k ≤ n - 1 := by have := e.1.2.isLt; omega
    by_cases hhalf : Real.pi * (k : ℝ) / (n : ℝ) ≤ Real.pi / 2
    · apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : 0 ≤ Real.pi / (n : ℝ) := by positivity
        linarith [Real.pi_pos]
      · exact hhalf
      · have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hn_pos)
    · push Not at hhalf
      rw [← Real.sin_pi_sub (Real.pi * (k : ℝ) / (n : ℝ))]
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · have : 0 ≤ Real.pi / (n : ℝ) := by positivity
        linarith [Real.pi_pos]
      · linarith
      · have hkn' : (k : ℝ) ≤ (n : ℝ) - 1 := by
          have : k + 1 ≤ n := by omega
          have h' : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast this
          linarith
        have hsub : Real.pi - Real.pi * (k : ℝ) / (n : ℝ) = Real.pi * ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        rw [hsub]
        exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (le_of_lt hn_pos)
  -- Boundary tour C₀ = tourEdges hn0 (Equiv.refl (Fin n)) has every edge of cost EXACTLY sMin!
  let C₀ := tourEdges hn0 (Equiv.refl (Fin n))
  have hC₀_cost : ∀ e ∈ C₀, ngonCost n e = sMin := by
    intro e he
    rw [hchord e]
    rcases (Finset.mem_filter.mp he).2 with ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · simp only [Equiv.refl_apply] at h1 h2
      by_cases hi : i.val + 1 < n
      · have hdiff : e.1.2.val - e.1.1.val = 1 := by
          rw [h1, h2]; simp [nextFin, Nat.mod_eq_of_lt hi]
        simp [hdiff, sMin]
      · exfalso
        have h0 : (nextFin hn0 i).val = 0 := by
          dsimp [nextFin]; rw [show i.val + 1 = n by omega, Nat.mod_self]
        have hlt := Fin.lt_def.mp e.2
        rw [h1, h2, h0] at hlt
        omega
    · simp only [Equiv.refl_apply] at h1 h2
      by_cases hi : i.val + 1 < n
      · exfalso
        have hlt := Fin.lt_def.mp e.2
        rw [h1, h2] at hlt
        simp only [nextFin, Nat.mod_eq_of_lt hi] at hlt
        omega
      · have hi_eq : i.val = n - 1 := by have := i.isLt; omega
        have h0 : (nextFin hn0 i).val = 0 := by
          dsimp [nextFin]; rw [show i.val + 1 = n by omega, Nat.mod_self]
        have hdiff : e.1.2.val - e.1.1.val = n - 1 := by rw [h1, h2, h0, hi_eq]; omega
        rw [hdiff, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hrew : Real.pi * ((n : ℝ) - 1) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) := by
          field_simp [ne_of_gt hn_pos]
        rw [hrew, Real.sin_pi_sub]
  have hC₀_card : C₀.card = n := by
    -- Reuse direct bijection with Fin n
    have hbij : C₀ = Finset.univ.image fun i : Fin n =>
        mkEdge i (nextFin hn0 i) (by
          intro h; have hv := congrArg Fin.val h; dsimp only [nextFin] at hv
          by_cases hi : i.val + 1 < n
          · rw [Nat.mod_eq_of_lt hi] at hv; omega
          · rw [show i.val + 1 = n by omega, Nat.mod_self] at hv; omega) := by
      ext e
      change e ∈ tourEdges hn0 (Equiv.refl (Fin n)) ↔ _
      unfold tourEdges
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Equiv.refl_apply, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · refine ⟨i, ?_⟩
          apply Subtype.ext; apply Prod.ext <;>
          · unfold mkEdge
            have hlt : i < nextFin hn0 i := by rw [← h2, ← h1]; exact e.2
            simp [hlt, h1, h2]
        · refine ⟨i, ?_⟩
          apply Subtype.ext; apply Prod.ext <;>
          · unfold mkEdge
            have hgt : ¬ i < nextFin hn0 i := by rw [← h1, ← h2]; exact not_lt.mpr (le_of_lt e.2)
            simp [hgt, h1, h2]
      · rintro ⟨i, rfl⟩; refine ⟨i, ?_⟩; unfold mkEdge; by_cases h : i < nextFin hn0 i <;> simp [h]
    rw [hbij, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j hij
    have hset := congrArg (fun e : Edge n => ({e.1.1, e.1.2} : Finset (Fin n))) hij
    have hmk : ∀ (a b : Fin n) (h : a ≠ b),
        ({(mkEdge a b h).1.1, (mkEdge a b h).1.2} : Finset (Fin n)) = {a, b} := fun a b h => by
      unfold mkEdge; split_ifs <;> simp [Finset.pair_comm]
    simp only [hmk] at hset
    have hi : i ∈ ({j, nextFin hn0 j} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self _ _
    have hni : nextFin hn0 i ∈ ({j, nextFin hn0 j} : Finset (Fin n)) :=
      hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hni
    rcases hi with rfl | rfl
    · rfl
    · rcases hni with h2 | h2
      · exfalso
        have hv := congrArg Fin.val h2
        simp only [nextFin] at hv
        rw [Nat.mod_add_mod] at hv
        by_cases hlt : j.val + 2 < n
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · have : (j.val + 2) % n = j.val + 2 - n := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [this] at hv; omega
      · exfalso
        let k := nextFin hn0 j
        have hv : (nextFin hn0 k).val = k.val := congrArg Fin.val h2
        dsimp only [nextFin] at hv
        have hlt := k.isLt
        by_cases h1 : k.val + 1 < n
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [show k.val + 1 = n by omega, Nat.mod_self] at hv; omega
  refine ⟨C₀, ⟨Equiv.refl (Fin n), rfl⟩, fun x hx => ?_⟩
  -- For any subtour-feasible x, ∑ e, x e = n!
  have hsum_x : ∑ e : Edge n, x e = (n : ℝ) := by
    have hdouble : 2 * ∑ e : Edge n, x e = ∑ i : Fin n, ∑ e ∈ cutEdges {i}, x e := by
      have h1 : ∀ i : Fin n, ∑ e ∈ cutEdges {i}, x e = ∑ e : Edge n, (if e.1.1 = i ∨ e.1.2 = i then x e else 0) := by
        intro i
        rw [← Finset.sum_filter]
        congr 1; ext e
        simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
        by_cases h1' : e.1.1 = i <;> by_cases h2' : e.1.2 = i <;> simp [h1', h2', hne]
        exact False.elim (hne (h1'.trans h2'.symm))
      simp_rw [h1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
      rw [← Finset.sum_subset (Finset.subset_univ ({e.1.1, e.1.2} : Finset (Fin n)))]
      · rw [Finset.sum_pair hne]; simp; ring
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [Ne.symm hi.1, Ne.symm hi.2]
    have hdeg : ∑ i : Fin n, ∑ e ∈ cutEdges {i}, x e = 2 * (n : ℝ) := by
      rw [Finset.sum_congr rfl fun i _ => hx.2.1 i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  have hL : ∑ e ∈ C₀, ngonCost n e = (n : ℝ) * sMin := by
    rw [Finset.sum_congr rfl hC₀_cost, Finset.sum_const, hC₀_card, nsmul_eq_mul]
  have hR : (n : ℝ) * sMin ≤ ∑ e : Edge n, ngonCost n e * x e := by
    calc (n : ℝ) * sMin = ∑ e : Edge n, sMin * x e := by rw [← Finset.mul_sum, hsum_x, mul_comm]
      _ ≤ ∑ e : Edge n, ngonCost n e * x e :=
          Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hge_min e) (hx.1 e)
  linarith

/-! ### Sharpness Upper Bound `|H| ≤ 2n - 3` for Every Plane Edge Set in `convexRot n` -/

/-- Every edge set plane under `convexCross` on `n ≥ 3` vertices has at most `2n - 3` edges. -/
theorem convexCross_plane_card_le :
    ∀ n : ℕ, 3 ≤ n → ∀ H : Finset (Edge n), IsPlane convexCross H → H.card ≤ 2 * n - 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn H hH
    by_cases hn3 : n = 3
    · subst hn3
      calc H.card ≤ (Finset.univ : Finset (Edge 3)).card := Finset.card_le_univ H
        _ = 3 := by decide
        _ = 2 * 3 - 3 := rfl
    · have hn4 : 4 ≤ n := by omega
      -- Distinguish whether H contains an interior diagonal (2 ≤ b - a ≤ n - 2)
      let diag : Finset (Edge n) := H.filter fun e => 2 ≤ e.1.2.val - e.1.1.val ∧ e.1.2.val - e.1.1.val ≤ n - 2
      by_cases hdiag : diag.Nonempty
      · -- Split along an interior diagonal e₀ = (a, b) into L = [a, b] and R = [0, a] ∪ [b, n-1]!
        obtain ⟨e₀, he₀⟩ := hdiag
        have he₀H : e₀ ∈ H := (Finset.mem_filter.mp he₀).1
        have ⟨hgap_lo, hgap_hi⟩ := (Finset.mem_filter.mp he₀).2
        let a := e₀.1.1; let b := e₀.1.2
        have hab : a < b := e₀.2
        let L : Finset (Fin n) := Finset.univ.filter fun x => a ≤ x ∧ x ≤ b
        let R : Finset (Fin n) := Finset.univ.filter fun x => x ≤ a ∨ b ≤ x
        -- Cardinalities of L and R
        have hL_card : L.card = b.val - a.val + 1 := by
          have hbij : L = (Finset.Icc a.val b.val).attach.image fun t =>
              (⟨t.1, by have := (Finset.mem_Icc.mp t.2).2; have := b.isLt; omega⟩ : Fin n) := by
            ext x; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_Icc, Fin.le_def]
            exact ⟨fun hx => ⟨x.val, hx, Fin.eta x x.isLt⟩, fun ⟨t, ht, htx⟩ => htx ▸ ht⟩
          rw [hbij, Finset.card_image_of_injective _ (fun x y h => Subtype.ext (Fin.mk.inj h)),
            Finset.card_attach, Nat.card_Icc]
          omega
        have hLU_R : L ∪ R = Finset.univ := by
          ext x; simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h1 : a ≤ x <;> by_cases h2 : x ≤ b
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr (Or.inr (le_of_lt (not_le.mp h2)))
          · exact Or.inr (Or.inl (le_of_lt (not_le.mp h1)))
          · exact Or.inr (Or.inl (le_of_lt (not_le.mp h1)))
        have hLI_R : L ∩ R = {a, b} := by
          ext x; simp only [L, R, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3 | h4⟩
            · left; exact le_antisymm h3 h1
            · right; exact le_antisymm h2 h4
          · rintro (rfl | rfl)
            · exact ⟨⟨le_refl _, le_of_lt hab⟩, Or.inl (le_refl _)⟩
            · exact ⟨⟨le_of_lt hab, le_refl _⟩, Or.inr (le_refl _)⟩
        have hLR_sum : L.card + R.card = n + 2 := by
          have h := Finset.card_union_add_card_inter L R
          rw [hLU_R, hLI_R, Finset.card_univ, Fintype.card_fin, Finset.card_pair (ne_of_lt hab)] at h
          exact h.symm
        have hL_ge3 : 3 ≤ L.card := by omega
        have hL_ltn : L.card < n := by omega
        have hR_ge3 : 3 ≤ R.card := by omega
        have hR_ltn : R.card < n := by omega
        -- Every edge of H lies in inducedEdges H L ∪ inducedEdges H R (otherwise it crosses e₀!)
        have hH_sub : H ⊆ inducedEdges H L ∪ inducedEdges H R := by
          intro e he
          simp only [Finset.mem_union, inducedEdges, Finset.mem_filter, L, R, Finset.mem_univ, true_and]
          by_contra hnot
          push Not at hnot
          rcases hnot with ⟨hnotL, hnotR⟩
          have h1 := hnotL he; have h2 := hnotR he
          -- One endpoint is strictly in (a, b) and the other strictly outside [a, b]!
          have hcross : convexCross e₀ e := by
            unfold convexCross
            have he_lt := e.2
            have ha_le_b : a.val < b.val := hab
            simp only [Fin.le_def, Fin.lt_def] at h1 h2 he_lt ⊢
            by_cases h1a : a.val < e.1.1.val ∧ e.1.1.val < b.val
            · -- e.1.1 ∈ (a, b), so e.1.2 > b!
              left; refine ⟨h1a.1, h1a.2, ?_⟩; omega
            · -- e.1.1 ∉ (a, b): then e.1.1 < a and e.1.2 ∈ (a, b)!
              right; refine ⟨?_, ?_, ?_⟩ <;> omega
          exact hH e₀ he₀H e he hcross
        -- e₀ lies in BOTH inducedEdges H L and inducedEdges H R!
        have he₀_inter : e₀ ∈ inducedEdges H L ∩ inducedEdges H R := by
          simp only [Finset.mem_inter, inducedEdges, Finset.mem_filter, L, R, Finset.mem_univ, true_and]
          exact ⟨⟨he₀H, ⟨le_refl _, le_of_lt hab⟩, ⟨le_of_lt hab, le_refl _⟩⟩,
                 ⟨he₀H, Or.inl (le_refl _), Or.inr (le_refl _)⟩⟩
        have hinter_pos : 1 ≤ (inducedEdges H L ∩ inducedEdges H R).card :=
          Finset.card_pos.mpr ⟨e₀, he₀_inter⟩
        -- Pull back inducedEdges H S along S.orderEmbOfFin to apply IH!
        have hbound_S : ∀ S : Finset (Fin n), 3 ≤ S.card → S.card < n →
            (inducedEdges H S).card ≤ 2 * S.card - 3 := by
          intro S hS3 hSn
          let iso : Fin S.card ≃o S := S.orderIsoOfFin rfl
          let g : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
          let mapE (e : Edge S.card) : Edge n := ⟨(g e.1.1, g e.1.2), g.strictMono e.2⟩
          let H_S : Finset (Edge S.card) := Finset.univ.filter fun e => mapE e ∈ inducedEdges H S
          have hH_S_plane : IsPlane convexCross H_S := by
            intro u₁ hu₁ u₂ hu₂ hc
            have h1 : mapE u₁ ∈ H := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).2).1
            have h2 : mapE u₂ ∈ H := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).2).1
            have hc' : convexCross (mapE u₁) (mapE u₂) := by
              rcases hc with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
              · exact Or.inl ⟨g.strictMono c1, g.strictMono c2, g.strictMono c3⟩
              · exact Or.inr ⟨g.strictMono c1, g.strictMono c2, g.strictMono c3⟩
            exact hH _ h1 _ h2 hc'
          have hcard_eq : (inducedEdges H S).card = H_S.card := by
            have himg : H_S.image mapE = inducedEdges H S := by
              ext e
              simp only [Finset.mem_image, H_S, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨u, hu, rfl⟩; exact hu
              · intro he
                have ⟨heH, h1S, h2S⟩ := Finset.mem_filter.mp he
                let i₁ := iso.symm ⟨e.1.1, h1S⟩
                let i₂ := iso.symm ⟨e.1.2, h2S⟩
                have hg1 : g i₁ = e.1.1 := congrArg Subtype.val (iso.apply_symm_apply ⟨e.1.1, h1S⟩)
                have hg2 : g i₂ = e.1.2 := congrArg Subtype.val (iso.apply_symm_apply ⟨e.1.2, h2S⟩)
                have hlt : i₁ < i₂ := g.lt_iff_lt.mp (by rw [hg1, hg2]; exact e.2)
                refine ⟨⟨(i₁, i₂), hlt⟩, ?_, ?_⟩
                · have hme : mapE ⟨(i₁, i₂), hlt⟩ = e := Subtype.ext (Prod.ext hg1 hg2)
                  rwa [hme]
                · exact Subtype.ext (Prod.ext hg1 hg2)
            rw [← himg, Finset.card_image_of_injective]
            intro u₁ u₂ hu
            have h1 := congrArg (fun e : Edge n => e.1.1) hu
            have h2 := congrArg (fun e : Edge n => e.1.2) hu
            exact Subtype.ext (Prod.ext (g.injective h1) (g.injective h2))
          rw [hcard_eq]
          exact ih S.card hSn hS3 H_S hH_S_plane
        have hL_le := hbound_S L hL_ge3 hL_ltn
        have hR_le := hbound_S R hR_ge3 hR_ltn
        have hu_le : H.card ≤ (inducedEdges H L ∪ inducedEdges H R).card := Finset.card_le_card hH_sub
        have hui := Finset.card_union_add_card_inter (inducedEdges H L) (inducedEdges H R)
        omega
      · -- No interior diagonals: every edge of H is a boundary edge (at most n of them)!
        let bdry : Finset (Edge n) := Finset.univ.filter fun e =>
          e.1.2.val - e.1.1.val = 1 ∨ e.1.2.val - e.1.1.val = n - 1
        have hsub_bdry : H ⊆ bdry := by
          intro e he
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hnot
          have hlt := e.2
          have h2 : e.1.2.val < n := e.1.2.isLt
          exact hdiag ⟨e, Finset.mem_filter.mpr ⟨he, by omega, by omega⟩⟩
        -- Map each boundary edge injectively to a vertex in Fin n (smaller endpoint if diff = 1, n - 1 if diff = n - 1)
        have hbdry_le : bdry.card ≤ n := by
          let key (e : Edge n) : Fin n := if e.1.2.val - e.1.1.val = 1 then e.1.1 else ⟨n - 1, by omega⟩
          have hinj : Set.InjOn key (bdry : Set (Edge n)) := by
            intro e₁ he₁ e₂ he₂ hk
            have h1 := (Finset.mem_filter.mp he₁).2
            have h2 := (Finset.mem_filter.mp he₂).2
            have h1lt := e₁.2; have h2lt := e₂.2
            have h1b := e₁.1.2.isLt; have h2b := e₂.1.2.isLt
            dsimp [key] at hk
            split_ifs at hk with c1 c2 c2
            · exact Subtype.ext (Prod.ext hk (Fin.ext (by have := congrArg Fin.val hk; omega)))
            · exfalso; have hv := congrArg Fin.val hk; dsimp at hv; omega
            · exfalso; have hv := congrArg Fin.val hk; dsimp at hv; omega
            · rcases h1 with h1' | h1'
              · exact False.elim (c1 h1')
              · rcases h2 with h2' | h2'
                · exact False.elim (c2 h2')
                · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
          calc bdry.card = (bdry.image key).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
        calc H.card ≤ bdry.card := Finset.card_le_card hsub_bdry
          _ ≤ n := hbdry_le
          _ ≤ 2 * n - 3 := by omega

/-! ### Core Theorem 3 (Sharpness of `2n - 3` in the Subtour-Exact Strict-Uncrossing Class) -/

/-- **Core Theorem 3 (Convex Sharpness, Section 2):**
For every `n ≥ 3`, there exist a valid Kynčl-realizable rotation system `R : RotSys n` and
edge costs `w : Edge n → ℝ` satisfying strict uncrossing and exact subtour relaxation such that
every plane edge set `H` has cardinality at most `2n - 3`. The proof takes `R = convexRot n` and
the regular `n`-gon chord lengths `w = ngonCost n`. -/
theorem convex_sharpness_2n_minus_3 {n : ℕ} (hn : 3 ≤ n) :
    ∃ (R : RotSys n) (w : Edge n → ℝ),
      IsValidRotSys R ∧
      IsKynclRealizable R ∧
      StrictUncrossing (rotCross R) w ∧
      IsSubtourExact hn w ∧
      ∀ H : Finset (Edge n), IsPlane (rotCross R) H → H.card ≤ 2 * n - 3 := by
  refine ⟨convexRot n, ngonCost n, convexRot_isValid n, convexRot_isKynclRealizable n,
    ngonCost_strictUncrossing hn, ngonCost_isSubtourExact hn, fun H hH => ?_⟩
  apply convexCross_plane_card_le n hn H
  intro e₁ he₁ e₂ he₂ hc
  exact hH e₁ he₁ e₂ he₂ ((rotCross_convexRot_iff e₁ e₂).mpr hc)

end PlaneLamanTour
