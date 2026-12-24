/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import PlaneLamanTour.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Cyclic Shift, Rotation Equivalence, and Restriction Functoriality -/

lemma isCyclicShift_iff_isRotated {α : Type} {l₁ l₂ : List α} :
    IsCyclicShift l₁ l₂ ↔ l₁ ~r l₂ := by
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, h⟩; exact ⟨k, h.symm⟩

lemma IsCyclicShift.refl {α : Type} (l : List α) : IsCyclicShift l l :=
  ⟨0, by simp⟩

lemma IsCyclicShift.symm {α : Type} {l₁ l₂ : List α} (h : IsCyclicShift l₁ l₂) :
    IsCyclicShift l₂ l₁ :=
  isCyclicShift_iff_isRotated.mpr (isCyclicShift_iff_isRotated.mp h).symm

lemma IsCyclicShift.trans {α : Type} {l₁ l₂ l₃ : List α}
    (h₁ : IsCyclicShift l₁ l₂) (h₂ : IsCyclicShift l₂ l₃) : IsCyclicShift l₁ l₃ :=
  isCyclicShift_iff_isRotated.mpr ((isCyclicShift_iff_isRotated.mp h₁).trans (isCyclicShift_iff_isRotated.mp h₂))

lemma IsCyclicShift.reverse {α : Type} {l₁ l₂ : List α} (h : IsCyclicShift l₁ l₂) :
    IsCyclicShift l₁.reverse l₂.reverse :=
  isCyclicShift_iff_isRotated.mpr (isCyclicShift_iff_isRotated.mp h).reverse

lemma IsCyclicShift.map {α β : Type} (f : α → β) {l₁ l₂ : List α} (h : IsCyclicShift l₁ l₂) :
    IsCyclicShift (l₁.map f) (l₂.map f) :=
  isCyclicShift_iff_isRotated.mpr ((isCyclicShift_iff_isRotated.mp h).map f)

lemma isCyclicShift_exists_split {α : Type} {l₁ l₂ : List α} (h : IsCyclicShift l₁ l₂) :
    ∃ a b : List α, l₁ = a ++ b ∧ l₂ = b ++ a := by
  obtain ⟨k, hk, rfl⟩ := List.isRotated_iff_mod.mp (isCyclicShift_iff_isRotated.mp h)
  exact ⟨l₁.take k, l₁.drop k, (List.take_append_drop k l₁).symm, List.rotate_eq_drop_append_take hk⟩

lemma IsCyclicShift.filterMap {α β : Type} (f : α → Option β) {l₁ l₂ : List α}
    (h : IsCyclicShift l₁ l₂) : IsCyclicShift (l₁.filterMap f) (l₂.filterMap f) := by
  obtain ⟨a, b, rfl, rfl⟩ := isCyclicShift_exists_split h
  rw [List.filterMap_append, List.filterMap_append]
  exact isCyclicShift_iff_isRotated.mpr List.isRotated_append

lemma IsCyclicShift.flatMap {α β : Type} (f : α → List β) {l₁ l₂ : List α}
    (h : IsCyclicShift l₁ l₂) : IsCyclicShift (l₁.flatMap f) (l₂.flatMap f) := by
  obtain ⟨a, b, rfl, rfl⟩ := isCyclicShift_exists_split h
  rw [List.flatMap_append, List.flatMap_append]
  exact isCyclicShift_iff_isRotated.mpr List.isRotated_append

lemma IsCyclicShift.perm {α : Type} {l₁ l₂ : List α} (h : IsCyclicShift l₁ l₂) :
    l₁.Perm l₂ :=
  (isCyclicShift_iff_isRotated.mp h).perm

lemma RotEquiv.refl {n : ℕ} (R : RotSys n) : RotEquiv R R :=
  fun _ => IsCyclicShift.refl _

lemma RotEquiv.symm {n : ℕ} {R₁ R₂ : RotSys n} (h : RotEquiv R₁ R₂) : RotEquiv R₂ R₁ :=
  fun v => (h v).symm

lemma RotEquiv.trans {n : ℕ} {R₁ R₂ R₃ : RotSys n} (h₁ : RotEquiv R₁ R₂) (h₂ : RotEquiv R₂ R₃) :
    RotEquiv R₁ R₃ :=
  fun v => (h₁ v).trans (h₂ v)

lemma RotEquiv.reverse {n : ℕ} {R₁ R₂ : RotSys n} (h : RotEquiv R₁ R₂) :
    RotEquiv (reverseRot R₁) (reverseRot R₂) :=
  fun v => (h v).reverse

lemma RotEquiv.restrict {n k : ℕ} {R₁ R₂ : RotSys n} (h : RotEquiv R₁ R₂) (f : Fin k ↪ Fin n) :
    RotEquiv (restrictRot R₁ f) (restrictRot R₂ f) :=
  fun i => (h (f i)).filterMap _

lemma find?_finRange_fn_eq_some_iff {n k : ℕ} {f : Fin k → Fin n} (hf : Function.Injective f)
    (x : Fin n) (j : Fin k) :
    ((List.finRange k).find? fun i => f i == x) = some j ↔ f j = x := by
  constructor
  · intro h
    have hp := List.find?_some h
    simpa [beq_iff_eq] using hp
  · intro h
    have hmem : j ∈ List.finRange k := List.mem_finRange j
    cases hfind : (List.finRange k).find? fun i => f i == x with
    | none =>
      have hnot := List.find?_eq_none.mp hfind j hmem
      simp [h] at hnot
    | some j' =>
      have hp : f j' = x := by simpa [beq_iff_eq] using List.find?_some hfind
      exact congrArg some (hf (hp.trans h.symm))

lemma find?_finRange_fn_eq_none_iff {n k : ℕ} (f : Fin k → Fin n) (x : Fin n) :
    ((List.finRange k).find? fun i => f i == x) = none ↔ ∀ j : Fin k, f j ≠ x := by
  rw [List.find?_eq_none]
  simp [List.mem_finRange, beq_iff_eq]

lemma find?_finRange_eq_some_iff {n k : ℕ} (f : Fin k ↪ Fin n) (x : Fin n) (j : Fin k) :
    ((List.finRange k).find? fun i => f i == x) = some j ↔ f j = x :=
  find?_finRange_fn_eq_some_iff f.injective x j

lemma find?_finRange_eq_none_iff {n k : ℕ} (f : Fin k ↪ Fin n) (x : Fin n) :
    ((List.finRange k).find? fun i => f i == x) = none ↔ ∀ j : Fin k, f j ≠ x :=
  find?_finRange_fn_eq_none_iff f x

/-- Functoriality of `restrictRot`: restricting along `f` then `g` equals restricting along `g.trans f`. -/
lemma restrictRot_comp {n k m : ℕ} (R : RotSys n) (f : Fin k ↪ Fin n) (g : Fin m ↪ Fin k) :
    restrictRot (restrictRot R f) g = restrictRot R (g.trans f) := by
  funext i
  simp only [restrictRot, Function.Embedding.trans_apply, List.filterMap_filterMap]
  congr 1
  funext x
  cases hfx : (List.finRange k).find? fun j => f j == x with
  | none =>
    simp only [Option.bind_none]
    symm
    rw [find?_finRange_fn_eq_none_iff]
    intro t ht
    exact (find?_finRange_eq_none_iff f x).mp hfx (g t) ht
  | some j =>
    have hj : f j = x := (find?_finRange_eq_some_iff f x j).mp hfx
    simp only [Option.bind_some]
    cases hgj : (List.finRange m).find? fun t => g t == j with
    | none =>
      symm
      rw [find?_finRange_fn_eq_none_iff]
      intro t ht
      exact (find?_finRange_eq_none_iff g j).mp hgj t (f.injective (ht.trans hj.symm))
    | some t =>
      have ht : g t = j := (find?_finRange_eq_some_iff g j t).mp hgj
      symm
      rw [find?_finRange_fn_eq_some_iff (f := fun u => f (g u)) (f.injective.comp g.injective)]
      exact (congrArg f ht).trans hj

lemma restrictRot_reverse {n k : ℕ} (R : RotSys n) (f : Fin k ↪ Fin n) :
    restrictRot (reverseRot R) f = reverseRot (restrictRot R f) := by
  funext i
  simp [restrictRot, reverseRot, List.filterMap_reverse]

lemma restrictRot_isValid {n k : ℕ} {R : RotSys n} (hR : IsValidRotSys R) (f : Fin k ↪ Fin n) :
    IsValidRotSys (restrictRot R f) := by
  intro i
  obtain ⟨hnodup, hmem⟩ := hR (f i)
  refine ⟨?_, ?_⟩
  · -- Nodup of filterMap with injective key
    have hinj : ∀ a b c,
        c ∈ ((List.finRange k).find? fun j => f j == a) →
        c ∈ ((List.finRange k).find? fun j => f j == b) → a = b := by
      intro a b c ha hb
      rw [Option.mem_def, find?_finRange_eq_some_iff] at ha hb
      exact ha.symm.trans hb
    exact hnodup.filterMap hinj
  · intro j
    simp only [restrictRot, List.mem_filterMap, find?_finRange_eq_some_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      intro hji
      exact (hmem (f j)).mp hx (congrArg f hji)
    · intro hji
      exact ⟨f j, (hmem (f j)).mpr fun h => hji (f.injective h), rfl⟩

lemma reverseRot_isValid {n : ℕ} {R : RotSys n} (hR : IsValidRotSys R) :
    IsValidRotSys (reverseRot R) := by
  intro v
  obtain ⟨hnd, hm⟩ := hR v
  exact ⟨List.nodup_reverse.mpr hnd, fun u => by simp [reverseRot, hm]⟩

lemma rotEquiv_isValid {n : ℕ} {R₁ R₂ : RotSys n} (h : RotEquiv R₁ R₂) (h₁ : IsValidRotSys R₁) :
    IsValidRotSys R₂ := by
  intro v
  have hp := (h v).perm
  obtain ⟨hnd, hm⟩ := h₁ v
  exact ⟨hp.nodup_iff.mp hnd, fun u => by rw [← hp.mem_iff]; exact hm u⟩

/-- `rotCross R` is always a simple crossing relation (symmetric and endpoint-disjoint). -/
theorem rotCross_isSimpleCrossingRel {n : ℕ} (R : RotSys n) :
    IsSimpleCrossingRel (rotCross R) := by
  constructor
  · -- Symmetry via cyclic shift (0 ↦ 1, 1 ↦ 2, 2 ↦ 3, 3 ↦ 0)
    intro e₁ e₂ ⟨f, heq, h1, h2⟩
    let cyc : Fin 4 ↪ Fin 4 :=
      ⟨![1, 2, 3, 0], by intro a b h; fin_cases a <;> fin_cases b <;> simp_all⟩
    have hquad_cyc : RotEquiv (restrictRot quadRot cyc) quadRot := by
      intro v
      fin_cases v
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨1, by decide⟩
      · exact ⟨3, by decide⟩
    have hcyc0 : cyc 0 = 1 := rfl
    have hcyc1 : cyc 1 = 2 := rfl
    have hcyc2 : cyc 2 = 3 := rfl
    have hcyc3 : cyc 3 = 0 := rfl
    refine ⟨cyc.trans f, ?_, ?_, ?_⟩
    · rw [← restrictRot_comp]
      exact (heq.restrict cyc).trans hquad_cyc
    · simpa [hcyc0, hcyc2] using h2
    · simpa [hcyc1, hcyc3, or_comm] using h1
  · -- Endpoint disjointness via f.injective
    intro e₁ e₂ ⟨f, _, h1, h2⟩
    have h01 : f 0 ≠ f 1 := fun h => by have := f.injective h; exact absurd this (by decide)
    have h03 : f 0 ≠ f 3 := fun h => by have := f.injective h; exact absurd this (by decide)
    have h21 : f 2 ≠ f 1 := fun h => by have := f.injective h; exact absurd this (by decide)
    have h23 : f 2 ≠ f 3 := fun h => by have := f.injective h; exact absurd this (by decide)
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
      simp [edgeDisjoint, ha, hb, hc, hd, h01, h03, h21, h23]

/-! ### Vertex Relabeling Invariance -/

/-- Push an edge forward along a vertex permutation `σ : Equiv.Perm (Fin n)`. -/
def permEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  mkEdge (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h))

lemma permEdge_symm_cancel {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    permEdge σ.symm (permEdge σ e) = e := by
  unfold permEdge mkEdge
  by_cases h : σ e.1.1 < σ e.1.2
  · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply, e.2]
  · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
    have hnot : ¬ e.1.2 < e.1.1 := not_lt.mpr (le_of_lt e.2)
    simp only [hnot, ↓reduceDIte]

/-- Edge bijection induced by a vertex permutation `σ`. -/
def permEdgeEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : Edge n ≃ Edge n where
  toFun := permEdge σ
  invFun := permEdge σ.symm
  left_inv := permEdge_symm_cancel σ
  right_inv := permEdge_symm_cancel σ.symm

lemma permEdge_endpoints {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    ((permEdge σ e).1.1 = σ e.1.1 ∧ (permEdge σ e).1.2 = σ e.1.2) ∨
    ((permEdge σ e).1.1 = σ e.1.2 ∧ (permEdge σ e).1.2 = σ e.1.1) := by
  unfold permEdge mkEdge
  split_ifs <;> simp

lemma edgeCost_pullback {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Edge n → ℝ) (a b : Fin n) :
    edgeCost (fun e => w (permEdge σ e)) a b = edgeCost w (σ a) (σ b) := by
  unfold edgeCost
  by_cases hab : a = b
  · subst hab; simp
  · have hσ : σ a ≠ σ b := fun h => hab (σ.injective h)
    rw [dif_pos hab, dif_pos hσ]
    congr 1
    unfold permEdge mkEdge
    by_cases h1 : a < b <;> by_cases h2 : σ a < σ b
    · simp [h1, h2]
    · simp [h1, h2]
    · have hba : ¬ σ b < σ a := not_lt.mpr (le_of_lt h2)
      simp [h1, h2, hba]
    · have hba : σ b < σ a := lt_of_le_of_ne (not_lt.mp h2) hσ.symm
      simp [h1, h2, hba]

lemma rotCross_relabel {n : ℕ} (R : RotSys n) (σ : Equiv.Perm (Fin n)) (e₁ e₂ : Edge n) :
    rotCross (restrictRot R σ.toEmbedding) e₁ e₂ ↔ rotCross R (permEdge σ e₁) (permEdge σ e₂) := by
  constructor
  · rintro ⟨f, heq, h1, h2⟩
    refine ⟨f.trans σ.toEmbedding, ?_, ?_, ?_⟩
    · rwa [← restrictRot_comp]
    · rcases permEdge_endpoints σ e₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> simp [ha, hb, h1a, h1b]
    · rcases permEdge_endpoints σ e₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> simp [ha, hb, h2a, h2b]
  · rintro ⟨f, heq, h1, h2⟩
    refine ⟨f.trans σ.symm.toEmbedding, ?_, ?_, ?_⟩
    · rw [restrictRot_comp]
      have hcomp : (f.trans σ.symm.toEmbedding).trans σ.toEmbedding = f := by
        ext i; simp
      rwa [hcomp]
    · rcases permEdge_endpoints σ e₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
      · left; exact ⟨by rw [← σ.symm_apply_apply e₁.1.1, ← ha, h1a]; rfl,
                     by rw [← σ.symm_apply_apply e₁.1.2, ← hb, h1b]; rfl⟩
      · right; exact ⟨by rw [← σ.symm_apply_apply e₁.1.1, ← ha, h1a]; rfl,
                      by rw [← σ.symm_apply_apply e₁.1.2, ← hb, h1b]; rfl⟩
      · right; exact ⟨by rw [← σ.symm_apply_apply e₁.1.1, ← hb, h1b]; rfl,
                      by rw [← σ.symm_apply_apply e₁.1.2, ← ha, h1a]; rfl⟩
      · left; exact ⟨by rw [← σ.symm_apply_apply e₁.1.1, ← hb, h1b]; rfl,
                     by rw [← σ.symm_apply_apply e₁.1.2, ← ha, h1a]; rfl⟩
    · rcases permEdge_endpoints σ e₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
      · left; exact ⟨by rw [← σ.symm_apply_apply e₂.1.1, ← ha, h2a]; rfl,
                     by rw [← σ.symm_apply_apply e₂.1.2, ← hb, h2b]; rfl⟩
      · right; exact ⟨by rw [← σ.symm_apply_apply e₂.1.1, ← ha, h2a]; rfl,
                      by rw [← σ.symm_apply_apply e₂.1.2, ← hb, h2b]; rfl⟩
      · right; exact ⟨by rw [← σ.symm_apply_apply e₂.1.1, ← hb, h2b]; rfl,
                      by rw [← σ.symm_apply_apply e₂.1.2, ← ha, h2a]; rfl⟩
      · left; exact ⟨by rw [← σ.symm_apply_apply e₂.1.1, ← hb, h2b]; rfl,
                     by rw [← σ.symm_apply_apply e₂.1.2, ← ha, h2a]; rfl⟩

lemma isKynclRealizable_relabel {n : ℕ} (R : RotSys n) (σ : Equiv.Perm (Fin n)) :
    IsKynclRealizable (restrictRot R σ.toEmbedding) ↔ IsKynclRealizable R := by
  have hsub : ∀ {k : ℕ} (S : RotSys k),
      SubRotIso (restrictRot R σ.toEmbedding) S ↔ SubRotIso R S := by
    intro k S
    constructor
    · rintro ⟨f, rev, heq⟩
      refine ⟨f.trans σ.toEmbedding, rev, ?_⟩
      cases rev
      · simpa [restrictRot_comp] using heq
      · simpa [restrictRot_reverse, restrictRot_comp] using heq
    · rintro ⟨f, rev, heq⟩
      refine ⟨f.trans σ.symm.toEmbedding, rev, ?_⟩
      cases rev
      · have hcomp : (f.trans σ.symm.toEmbedding).trans σ.toEmbedding = f := by ext i; simp
        simpa [restrictRot_comp, hcomp] using heq
      · have hcomp : (f.trans σ.symm.toEmbedding).trans σ.toEmbedding = f := by ext i; simp
        simpa [restrictRot_reverse, restrictRot_comp, hcomp] using heq
  simp only [IsKynclRealizable, hsub]

lemma strictUncrossing_pullback {n : ℕ} {R : RotSys n} (σ : Equiv.Perm (Fin n))
    {w : Edge n → ℝ} (hw : StrictUncrossing (rotCross (restrictRot R σ.toEmbedding)) w) :
    StrictUncrossing (rotCross R) (fun e => w (permEdge σ.symm e)) := by
  intro e₁ e₂ hc
  have hcancel : ∀ e : Edge n, permEdge σ (permEdge σ.symm e) = e := fun e => by
    simpa using permEdge_symm_cancel σ.symm e
  have hc' : rotCross (restrictRot R σ.toEmbedding) (permEdge σ.symm e₁) (permEdge σ.symm e₂) := by
    rw [rotCross_relabel, hcancel, hcancel]
    exact hc
  have ⟨h1, h2⟩ := hw _ _ hc'
  have hev : ∀ a b : Fin n, edgeCost (fun e => w (permEdge σ.symm e)) a b = edgeCost w (σ.symm a) (σ.symm b) :=
    fun a b => edgeCost_pullback σ.symm w a b
  have hsym : ∀ u v : Fin n, edgeCost w u v = edgeCost w v u := fun u v => by
    unfold edgeCost; by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      rw [dif_pos h, dif_pos h']; congr 1
      unfold mkEdge; by_cases hlt : u < v
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · simp [hlt, lt_of_le_of_ne (not_lt.mp hlt) h']
  rw [hev, hev, hev, hev]
  rcases permEdge_endpoints σ.symm e₁ with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
  rcases permEdge_endpoints σ.symm e₂ with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
  · rw [h1a, h1b, h2a, h2b] at h1 h2
    exact ⟨by linarith [hsym (σ.symm e₁.1.1) (σ.symm e₂.1.1), hsym (σ.symm e₁.1.2) (σ.symm e₂.1.2)],
           by linarith [hsym (σ.symm e₁.1.1) (σ.symm e₂.1.2), hsym (σ.symm e₁.1.2) (σ.symm e₂.1.1)]⟩

lemma isSubtourExact_pullback {n : ℕ} (hn : 3 ≤ n) (σ : Equiv.Perm (Fin n))
    {w : Edge n → ℝ} (hex : IsSubtourExact hn w) :
    IsSubtourExact hn (fun e => w (permEdge σ.symm e)) := by
  rcases hex with ⟨C₀, ⟨τ, rfl⟩, hopt⟩
  let hn0 : 0 < n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
  refine ⟨tourEdges hn0 (τ.trans σ), ⟨τ.trans σ, rfl⟩, fun x hx => ?_⟩
  -- Pull back x along σ: x' e' := x (permEdge σ e')
  let x' : Edge n → ℝ := fun e' => x (permEdge σ e')
  have hcut_map : ∀ (S : Finset (Fin n)),
      cutEdges (S.image σ) = (cutEdges S).map (permEdgeEquiv σ).toEmbedding := by
    intro S
    ext e
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, permEdgeEquiv, Equiv.coe_fn_mk]
    constructor
    · intro h
      refine ⟨permEdge σ.symm e, ?_, by simpa using permEdge_symm_cancel σ.symm e⟩
      rcases permEdge_endpoints σ.symm e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        have hm : ∀ u : Fin n, σ.symm u ∈ S ↔ u ∈ S.image σ := fun u => by
          simp only [Finset.mem_image]
          exact ⟨fun hu => ⟨σ.symm u, hu, σ.apply_symm_apply u⟩,
                 fun ⟨a, ha, hau⟩ => by rwa [← hau, Equiv.symm_apply_apply]⟩
        rwa [hm, hm]
      · rw [h1, h2]
        have hm : ∀ u : Fin n, σ.symm u ∈ S ↔ u ∈ S.image σ := fun u => by
          simp only [Finset.mem_image]
          exact ⟨fun hu => ⟨σ.symm u, hu, σ.apply_symm_apply u⟩,
                 fun ⟨a, ha, hau⟩ => by rwa [← hau, Equiv.symm_apply_apply]⟩
        rw [hm, hm]; exact Ne.symm h
    · rintro ⟨e', he', rfl⟩
      rcases permEdge_endpoints σ e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
        have hm : ∀ u : Fin n, σ u ∈ S.image σ ↔ u ∈ S := fun u => by
          simp [σ.injective.eq_iff]
        rwa [hm, hm]
      · rw [h1, h2]
        have hm : ∀ u : Fin n, σ u ∈ S.image σ ↔ u ∈ S := fun u => by
          simp [σ.injective.eq_iff]
        rw [hm, hm]; exact Ne.symm he'
  have hx'_feas : IsSubtourFeasible x' := by
    refine ⟨fun e' => hx.1 _, fun i => ?_, fun S hne hprop => ?_⟩
    · have h1 := hx.2.1 (σ i)
      have himg : ({i} : Finset (Fin n)).image σ = {σ i} := Finset.image_singleton σ i
      rw [← himg, hcut_map {i}, Finset.sum_map] at h1
      exact h1
    · have hne' : (S.image σ).Nonempty := hne.image σ
      have hprop' : S.image σ ≠ Finset.univ := by
        intro heq; apply hprop
        ext u; simp only [Finset.mem_univ, iff_true]
        have hu : σ u ∈ S.image σ := heq ▸ Finset.mem_univ _
        rcases Finset.mem_image.mp hu with ⟨a, ha, hau⟩
        exact σ.injective hau ▸ ha
      have h1 := hx.2.2 (S.image σ) hne' hprop'
      rw [hcut_map S, Finset.sum_map] at h1
      exact h1
  have htour_map : tourEdges hn0 (τ.trans σ) = (tourEdges hn0 τ).map (permEdgeEquiv σ).toEmbedding := by
    ext e
    simp only [Finset.mem_map, tourEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Equiv.toEmbedding_apply, permEdgeEquiv, Equiv.coe_fn_mk, Equiv.trans_apply]
    constructor
    · rintro ⟨i, h | h⟩
      · refine ⟨permEdge σ.symm e, ⟨i, ?_⟩, by simpa using permEdge_symm_cancel σ.symm e⟩
        rcases permEdge_endpoints σ.symm e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [h1, h2, h.1, h.2]; simp
        · right; rw [h1, h2, h.1, h.2]; simp
      · refine ⟨permEdge σ.symm e, ⟨i, ?_⟩, by simpa using permEdge_symm_cancel σ.symm e⟩
        rcases permEdge_endpoints σ.symm e with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; rw [h1, h2, h.1, h.2]; simp
        · left; rw [h1, h2, h.1, h.2]; simp
    · rintro ⟨e', ⟨i, h | h⟩, rfl⟩
      · refine ⟨i, ?_⟩
        rcases permEdge_endpoints σ e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by rw [h1, h.1], by rw [h2, h.2]⟩
        · right; exact ⟨by rw [h1, h.2], by rw [h2, h.1]⟩
      · refine ⟨i, ?_⟩
        rcases permEdge_endpoints σ e' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨by rw [h1, h.1], by rw [h2, h.2]⟩
        · left; exact ⟨by rw [h1, h.2], by rw [h2, h.1]⟩
  have hL : ∑ e ∈ tourEdges hn0 (τ.trans σ), w (permEdge σ.symm e) = ∑ e' ∈ tourEdges hn0 τ, w e' := by
    rw [htour_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun e' _ => by simp [permEdgeEquiv, permEdge_symm_cancel]
  have hR : ∑ e : Edge n, w (permEdge σ.symm e) * x e = ∑ e' : Edge n, w e' * x' e' := by
    refine Fintype.sum_equiv (permEdgeEquiv σ.symm) _ _ fun e => ?_
    simp only [permEdgeEquiv, Equiv.coe_fn_mk, x']
    congr 2
    exact (permEdge_symm_cancel σ.symm e).symm
  rw [hL, hR]
  exact hopt x' hx'_feas

/-! ### Fast O(1) Pure-Kernel Deciders for 4-Vertex and 5-Vertex Rotation Systems -/

/-- Rotate a nonempty list of `Fin k` so its smallest element comes first. -/
def rotMin {k : ℕ} (l : List (Fin k)) : List (Fin k) :=
  match l with
  | [] => []
  | a :: rest =>
    let m := rest.foldl min a
    l.rotate (l.idxOf m)

lemma rotMin_isCyclicShift {k : ℕ} (l : List (Fin k)) : IsCyclicShift l (rotMin l) := by
  cases l with
  | nil => exact IsCyclicShift.refl []
  | cons a rest => exact ⟨_, rfl⟩

/-- Every cyclic shift of a row without repeated entries has the same `rotMin`. -/
lemma rotMin_eq_of_isCyclicShift {k : ℕ} {l₁ l₂ : List (Fin k)}
    (hnd : l₁.Nodup) (hc : IsCyclicShift l₁ l₂) : rotMin l₁ = rotMin l₂ := by
  have hp := hc.perm
  have hnd₂ : l₂.Nodup := hp.nodup_iff.mp hnd
  cases hl₁ : l₁ with
  | nil =>
    have hl₂ : l₂ = [] := (List.Perm.nil_eq (hl₁ ▸ hp)).symm
    rw [hl₂]
  | cons a rest =>
    cases hl₂ : l₂ with
    | nil =>
      exact False.elim (List.cons_ne_nil a rest (List.Perm.nil_eq (hl₁ ▸ hl₂ ▸ hp.symm)).symm)
    | cons b rest₂ =>
      -- Both lists are nonempty, Nodup, cyclic shifts of each other, with the same minimum element m!
      have hfold_mem : ∀ (z0 : Fin k) (xs : List (Fin k)),
          xs.foldl min z0 ∈ z0 :: xs ∧ ∀ w ∈ z0 :: xs, xs.foldl min z0 ≤ w := by
        intro z0 xs
        induction xs generalizing z0 with
        | nil => simp
        | cons y ys ih =>
          simp only [List.foldl_cons]
          obtain ⟨hm, hle⟩ := ih (min z0 y)
          refine ⟨?_, ?_⟩
          · rcases List.mem_cons.mp hm with heq | hys
            · rw [heq]
              rcases min_choice z0 y with hmin | hmin <;> rw [hmin] <;> simp
            · exact List.mem_cons_of_mem z0 (List.mem_cons_of_mem y hys)
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact le_trans (hle _ List.mem_cons_self) (min_le_left _ _)
            · rcases List.mem_cons.mp hw' with rfl | hws
              · exact le_trans (hle _ List.mem_cons_self) (min_le_right _ _)
              · exact hle w (List.mem_cons_of_mem _ hws)
      let m₁ := rest.foldl min a
      let m₂ := rest₂.foldl min b
      have hm₁ := hfold_mem a rest
      have hm₂ := hfold_mem b rest₂
      have hm_eq : m₁ = m₂ := by
        have h1 : m₁ ≤ m₂ := hm₁.2 m₂ ((hl₁ ▸ hl₂ ▸ hp).symm.mem_iff.mp hm₂.1)
        have h2 : m₂ ≤ m₁ := hm₂.2 m₁ ((hl₁ ▸ hl₂ ▸ hp).mem_iff.mp hm₁.1)
        exact le_antisymm h1 h2
      have hrot_shift : IsCyclicShift (rotMin (a :: rest)) (rotMin (b :: rest₂)) :=
        ((rotMin_isCyclicShift (a :: rest)).symm.trans (hl₁ ▸ hl₂ ▸ hc)).trans (rotMin_isCyclicShift (b :: rest₂))
      have hhead : ∀ (z0 : Fin k) (xs : List (Fin k)),
          (rotMin (z0 :: xs)).head? = some (xs.foldl min z0) := by
        intro z0 xs
        simp only [rotMin]
        have hmem := (hfold_mem z0 xs).1
        have hlt : (z0 :: xs).idxOf (xs.foldl min z0) < (z0 :: xs).length := List.idxOf_lt_length_of_mem hmem
        have hget : ((z0 :: xs).rotate ((z0 :: xs).idxOf (xs.foldl min z0)))[0]? =
            some (xs.foldl min z0) := by
          rw [List.getElem?_rotate (by simpa using Nat.zero_lt_of_lt hlt)]
          simp only [zero_add, List.length_cons]
          have hlt' : (z0 :: xs).idxOf (xs.foldl min z0) < xs.length + 1 := hlt
          rw [Nat.mod_eq_of_lt hlt', List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
        simpa [List.head?_eq_getElem?] using hget
      -- Two Nodup cyclic shifts with the same head must be EQUAL!
      obtain ⟨u, v, huv1, huv2⟩ := isCyclicShift_exists_split hrot_shift
      have hnd_r1 : (rotMin (a :: rest)).Nodup :=
        (rotMin_isCyclicShift (a :: rest)).perm.nodup_iff.mp (hl₁ ▸ hnd)
      cases hu : u with
      | nil => simp [hu] at huv1 huv2; rw [huv1, huv2]
      | cons u0 us =>
        cases hv : v with
        | nil => simp [hv] at huv1 huv2; rw [huv1, huv2]
        | cons v0 vs =>
          have hu0 : u0 = m₁ := by
            have := hhead a rest; rw [huv1, hu] at this
            simp only [List.cons_append, List.head?_cons] at this
            exact Option.some.inj this
          have hv0 : v0 = m₂ := by
            have := hhead b rest₂; rw [huv2, hv] at this
            simp only [List.cons_append, List.head?_cons] at this
            exact Option.some.inj this
          rw [huv1, hu, hv, List.nodup_append] at hnd_r1
          exact False.elim (hnd_r1.2.2 u0 List.mem_cons_self v0 List.mem_cons_self
            (hu0.trans (hm_eq.trans hv0.symm)))

/-- Orientation bit of vertex `v` in a 4-vertex rotation system: `true` iff the normalized
3-element row `(min, x, y)` has `x > y`. -/
def bit4 (S : RotSys 4) (v : Fin 4) : Bool :=
  match rotMin (S v) with
  | [_, x, y] => decide (y < x)
  | _ => false

/-- Fast O(1) forbidden 4-vertex test: exact odd parity of the 4 orientation bits. -/
def isBad4Fast (S : RotSys 4) : Bool :=
  xor (xor (bit4 S 0) (bit4 S 1)) (xor (bit4 S 2) (bit4 S 3))

/-- Canonical 4-vertex system determined by 4 orientation bits. -/
def rot4OfBits (b0 b1 b2 b3 : Bool) : RotSys 4
  | 0 => if b0 then [1, 3, 2] else [1, 2, 3]
  | 1 => if b1 then [0, 3, 2] else [0, 2, 3]
  | 2 => if b2 then [0, 3, 1] else [0, 1, 3]
  | 3 => if b3 then [0, 2, 1] else [0, 1, 2]

/-- Every valid 4-vertex rotation system is cyclically equivalent to `rot4OfBits` of its bits. -/
lemma valid_rot4_equiv_rot4OfBits {S : RotSys 4} (hS : IsValidRotSys S) :
    RotEquiv S (rot4OfBits (bit4 S 0) (bit4 S 1) (bit4 S 2) (bit4 S 3)) := by
  intro v
  have hcyc := rotMin_isCyclicShift (S v)
  suffices h : rotMin (S v) = rot4OfBits (bit4 S 0) (bit4 S 1) (bit4 S 2) (bit4 S 3) v by
    rwa [← h]
  have hnd : (rotMin (S v)).Nodup := hcyc.perm.nodup_iff.mp (hS v).1
  have hmem : ∀ u : Fin 4, u ∈ rotMin (S v) ↔ u ≠ v := fun u => by
    rw [← hcyc.perm.mem_iff]; exact (hS v).2 u
  -- Note: rotMin (S v) has length 3 and its head is the minimum of {u | u ≠ v}!
  have hlen : (rotMin (S v)).length = 3 := by
    have hperm : (rotMin (S v)).Perm ((List.finRange 4).filter (· ≠ v)) := by
      refine List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange 4).filter _) |>.mpr fun u => ?_
      simp [hmem, List.mem_finRange]
    rw [hperm.length_eq]
    fin_cases v <;> decide
  -- Head of rotMin (S v) equals the minimum element
  have hhead_le : ∀ a rest, rotMin (S v) = a :: rest → ∀ x ∈ a :: rest, a ≤ x := by
    intro a rest heq x hx
    cases hSv : S v with
    | nil => rw [hSv] at heq; simp [rotMin] at heq
    | cons s0 ss =>
      -- Every element in rotMin (S v) is ≥ foldl min s0 = head!
      have hfold_le : ∀ (z0 : Fin 4) (zs : List (Fin 4)),
          zs.foldl min z0 ∈ z0 :: zs ∧ ∀ w ∈ z0 :: zs, zs.foldl min z0 ≤ w := by
        intro z0 zs
        induction zs generalizing z0 with
        | nil => simp
        | cons y ys ih =>
          simp only [List.foldl_cons]
          obtain ⟨hm, hle⟩ := ih (min z0 y)
          refine ⟨?_, ?_⟩
          · rcases List.mem_cons.mp hm with h1 | hys
            · rw [h1]; rcases min_choice z0 y with h | h <;> rw [h] <;> simp
            · exact List.mem_cons_of_mem z0 (List.mem_cons_of_mem y hys)
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact le_trans (hle _ List.mem_cons_self) (min_le_left _ _)
            · rcases List.mem_cons.mp hw' with rfl | hws
              · exact le_trans (hle _ List.mem_cons_self) (min_le_right _ _)
              · exact hle w (List.mem_cons_of_mem _ hws)
      have hhm := hfold_le s0 ss
      have hlt : (s0 :: ss).idxOf (ss.foldl min s0) < (s0 :: ss).length := List.idxOf_lt_length_of_mem hhm.1
      have ha_eq : a = ss.foldl min s0 := by
        have h1 : (rotMin (s0 :: ss))[0]? = some (ss.foldl min s0) := by
          simp only [rotMin]
          rw [List.getElem?_rotate (by omega)]
          simp only [zero_add, List.length_cons]
          have hlt' : (s0 :: ss).idxOf (ss.foldl min s0) < ss.length + 1 := hlt
          rw [Nat.mod_eq_of_lt hlt', List.getElem?_eq_getElem hlt, List.getElem_idxOf hlt]
        rw [← hSv, heq] at h1
        exact Option.some.inj h1
      rw [ha_eq]
      exact hhm.2 x (hSv ▸ hcyc.perm.mem_iff.mpr (heq ▸ hx))
  -- Destructure rotMin (S v) = [a, x, y] and case-split on v, a, x, y ∈ Fin 4!
  match hr : rotMin (S v) with
  | [a, x, y] =>
    have hle := hhead_le a [x, y] hr
    rw [hr] at hnd hmem
    have ha_ne : a ≠ v := (hmem a).mp (by simp)
    have hx_ne : x ≠ v := (hmem x).mp (by simp)
    have hy_ne : y ≠ v := (hmem y).mp (by simp)
    have hax : a ≠ x := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_self)
    have hay : a ≠ y := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hxy : x ≠ y := fun heq => (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (heq ▸ List.mem_singleton_self _)
    have hax_le : a ≤ x := hle x (by simp)
    have hay_le : a ≤ y := hle y (by simp)
    simp only [bit4, hr]
    fin_cases v <;> fin_cases a <;> fin_cases x <;> fin_cases y <;> simp_all [rot4OfBits]
  | [] => simp [hr] at hlen
  | [_] => simp [hr] at hlen
  | [_, _] => simp [hr] at hlen
  | _ :: _ :: _ :: _ :: _ => simp [hr] at hlen

/-- Structurally recursive insertion of `x` at every position of `l` (kernel-reducible for `decide`). -/
def insertAll {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

/-- Structurally recursive list of all permutations of `l` (kernel-reducible for `decide`). -/
def allPerms {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (allPerms xs).flatMap (insertAll x)

lemma mem_insertAll_iff {α : Type} {x : α} {l₁ l₂ : List α} :
    l₁ ∈ insertAll x l₂ ↔ ∃ a b : List α, l₂ = a ++ b ∧ l₁ = a ++ x :: b := by
  induction l₂ generalizing l₁ with
  | nil =>
    simp only [insertAll, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      rcases List.append_eq_nil_iff.mp hab.symm with ⟨rfl, rfl⟩; rfl
  | cons y ys ih =>
    simp only [insertAll, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨l', hl', rfl⟩)
      · exact ⟨[], y :: ys, rfl, rfl⟩
      · obtain ⟨a, b, rfl, rfl⟩ := ih.mp hl'
        exact ⟨y :: a, b, rfl, rfl⟩
    · rintro ⟨a, b, hab, rfl⟩
      cases a with
      | nil => left; simp at hab; rw [hab]; rfl
      | cons a0 as =>
        right
        simp only [List.cons_append, List.cons.injEq] at hab
        rcases hab with ⟨rfl, rfl⟩
        exact ⟨as ++ x :: b, ih.mpr ⟨as, b, rfl, rfl⟩, rfl⟩

lemma mem_allPerms_iff {α : Type} {l₁ l₂ : List α} :
    l₁ ∈ allPerms l₂ ↔ l₁.Perm l₂ := by
  induction l₂ generalizing l₁ with
  | nil => simp [allPerms]
  | cons x xs ih =>
    simp only [allPerms, List.mem_flatMap, mem_insertAll_iff, ih]
    constructor
    · rintro ⟨l', hl', a, b, rfl, rfl⟩
      exact (List.perm_middle (l₁ := a) (l₂ := b) (a := x)).trans (List.Perm.cons x hl')
    · intro hp
      have hx : x ∈ l₁ := hp.mem_iff.mpr List.mem_cons_self
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
      have hp' : (a ++ b).Perm xs :=
        (List.perm_cons x).mp (List.perm_middle.symm.trans hp)
      exact ⟨a ++ b, hp', a, b, rfl, rfl⟩

/-- Computable restriction along a plain function `f : Fin k → Fin n` (for kernel `decide`). -/
def restrictRotFn {n k : ℕ} (R : RotSys n) (f : Fin k → Fin n) : RotSys k :=
  fun i => (R (f i)).filterMap fun x => (List.finRange k).find? fun j => f j == x

/-- Decode a permutation list `l : List (Fin k)` as a function `Fin k → Fin k`. -/
def listToPermFn {k : ℕ} (l : List (Fin k)) (i : Fin k) : Fin k :=
  l.getD i.val i

lemma perm_to_list_mem_allPerms {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    (List.finRange k).map τ ∈ allPerms (List.finRange k) ∧
    listToPermFn ((List.finRange k).map τ) = τ := by
  constructor
  · rw [mem_allPerms_iff]
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map τ.injective) (List.nodup_finRange k)).mpr fun x => ?_
    simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨τ.symm x, τ.apply_symm_apply x⟩
  · funext i
    simp [listToPermFn, List.getD_eq_getElem?_getD, i.isLt]

lemma filterMap_eq_id_of_eq_some {α : Type} (l : List α) (f : α → Option α)
    (hf : ∀ x, f x = some x) : l.filterMap f = l := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [hf a, ih]

/-- Exact equivalence: a valid 4-vertex rotation system contains `badRot4` iff `isBad4Fast S = true`. -/
theorem subRotIso_badRot4_iff {S : RotSys 4} (hS : IsValidRotSys S) :
    SubRotIso S badRot4 ↔ isBad4Fast S = true := by
  have heq := valid_rot4_equiv_rot4OfBits hS
  have hsub_iff : SubRotIso S badRot4 ↔
      SubRotIso (rot4OfBits (bit4 S 0) (bit4 S 1) (bit4 S 2) (bit4 S 3)) badRot4 := by
    constructor <;> rintro ⟨f, rev, h⟩
    · refine ⟨f, rev, ?_⟩
      cases rev
      · exact (heq.symm.restrict f).trans h
      · exact (heq.symm.reverse.restrict f).trans h
    · refine ⟨f, rev, ?_⟩
      cases rev
      · exact (heq.restrict f).trans h
      · exact (heq.reverse.restrict f).trans h
  rw [hsub_iff]
  suffices h16 : ∀ b0 b1 b2 b3 : Bool,
      SubRotIso (rot4OfBits b0 b1 b2 b3) badRot4 ↔
      xor (xor b0 b1) (xor b2 b3) = true by
    exact h16 (bit4 S 0) (bit4 S 1) (bit4 S 2) (bit4 S 3)
  intro b0 b1 b2 b3
  have hv0 : IsValidRotSys (rot4OfBits b0 b1 b2 b3) := by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> intro v <;> fin_cases v <;> decide
  constructor
  · rintro ⟨f, rev, hrot⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
    have hback : RotEquiv (rot4OfBits b0 b1 b2 b3)
        (if rev then reverseRot (restrictRot badRot4 σ.symm.toEmbedding)
         else restrictRot badRot4 σ.symm.toEmbedding) := by
      have h1 : RotEquiv (if rev then reverseRot (rot4OfBits b0 b1 b2 b3) else rot4OfBits b0 b1 b2 b3)
          (restrictRot badRot4 σ.symm.toEmbedding) := by
        have hcomp : restrictRot (restrictRot (if rev then reverseRot (rot4OfBits b0 b1 b2 b3) else rot4OfBits b0 b1 b2 b3) f) σ.symm.toEmbedding =
            (if rev then reverseRot (rot4OfBits b0 b1 b2 b3) else rot4OfBits b0 b1 b2 b3) := by
          rw [restrictRot_comp]; funext i
          have hσi : (σ.symm.toEmbedding.trans f) i = i := σ.apply_symm_apply i
          simp only [restrictRot, hσi]
          exact filterMap_eq_id_of_eq_some _ _ fun x =>
            (find?_finRange_eq_some_iff (σ.symm.toEmbedding.trans f) x x).mpr (σ.apply_symm_apply x)
        rw [← hcomp]
        exact hrot.restrict σ.symm.toEmbedding
      cases rev
      · exact h1
      · have hrev := h1.reverse
        have hrr : reverseRot (reverseRot (rot4OfBits b0 b1 b2 b3)) = rot4OfBits b0 b1 b2 b3 := by
          funext v; simp [reverseRot]
        simpa [hrr] using hrev
    have hbits_eq : isBad4Fast (rot4OfBits b0 b1 b2 b3) =
        isBad4Fast (if rev then reverseRot (restrictRot badRot4 σ.symm.toEmbedding)
                    else restrictRot badRot4 σ.symm.toEmbedding) := by
      have hrm : ∀ v : Fin 4, rotMin (rot4OfBits b0 b1 b2 b3 v) =
          rotMin ((if rev then reverseRot (restrictRot badRot4 σ.symm.toEmbedding)
                   else restrictRot badRot4 σ.symm.toEmbedding) v) :=
        fun v => rotMin_eq_of_isCyclicShift (hv0 v).1 (hback v)
      simp only [isBad4Fast, bit4, hrm]
    have hlhs : isBad4Fast (rot4OfBits b0 b1 b2 b3) = xor (xor b0 b1) (xor b2 b3) := by
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
    have h48 : (allPerms (List.finRange 4)).all (fun l =>
        isBad4Fast (restrictRotFn badRot4 (listToPermFn l)) &&
        isBad4Fast (reverseRot (restrictRotFn badRot4 (listToPermFn l)))) = true := by
      decide
    rw [List.all_eq_true] at h48
    obtain ⟨hmem, hfn⟩ := perm_to_list_mem_allPerms σ.symm
    have hres := h48 _ hmem
    simp only [Bool.and_eq_true, hfn] at hres
    rw [← hlhs, hbits_eq]
    cases rev
    · exact hres.1
    · exact hres.2
  · intro hodd
    have h8 : ∀ (b0 b1 b2 b3 : Bool), xor (xor b0 b1) (xor b2 b3) = true →
        (allPerms (List.finRange 4)).any (fun l =>
          ([false, true] : List Bool).any fun rev =>
            (List.finRange 4).all fun v =>
              rotMin (restrictRotFn (if rev then reverseRot (rot4OfBits b0 b1 b2 b3) else rot4OfBits b0 b1 b2 b3) (listToPermFn l) v) ==
                badRot4 v) = true := by
      decide
    have h8b := h8 b0 b1 b2 b3 hodd
    rw [List.any_eq_true] at h8b
    obtain ⟨l, hlmem, hrev_b⟩ := h8b
    rw [List.any_eq_true] at hrev_b
    obtain ⟨rev, _, hv_b⟩ := hrev_b
    rw [List.all_eq_true] at hv_b
    have hl : ∀ v : Fin 4, rotMin (restrictRotFn (if rev then reverseRot (rot4OfBits b0 b1 b2 b3) else rot4OfBits b0 b1 b2 b3) (listToPermFn l) v) = badRot4 v :=
      fun v => beq_iff_eq.mp (hv_b v (List.mem_finRange v))
    have hperm : l.Perm (List.finRange 4) := mem_allPerms_iff.mp hlmem
    have hlen : l.length = 4 := hperm.length_eq.trans List.length_finRange
    have hnd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange 4)
    have hinj : Function.Injective (listToPermFn l) := by
      intro i j hij
      simp only [listToPermFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < l.length),
        List.getElem?_eq_getElem (by omega : j.val < l.length), Option.getD_some] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    exact ⟨⟨listToPermFn l, hinj⟩, rev, fun v => hl v ▸ rotMin_isCyclicShift _⟩

/-- Fast O(1) crossing pair of a valid 4-vertex rotation system (canonical ordered pair of edges). -/
def quadCross4Fast (S : RotSys 4) : Option ((Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :=
  match bit4 S 0, bit4 S 1, bit4 S 2, bit4 S 3 with
  | false, false, false, false => some ((0, 2), (1, 3))
  | true,  true,  true,  true  => some ((0, 2), (1, 3))
  | false, false, true,  true  => some ((0, 3), (1, 2))
  | true,  true,  false, false => some ((0, 3), (1, 2))
  | false, true,  true,  false => some ((0, 1), (2, 3))
  | true,  false, false, true  => some ((0, 1), (2, 3))
  | _, _, _, _ => none

/-- Exact equivalence for 4-vertex crossings: `rotCross S e₁ e₂` iff `quadCross4Fast S`
matches `{e₁, e₂}`. -/
theorem rotCross_four_iff {S : RotSys 4} (hS : IsValidRotSys S) (e₁ e₂ : Edge 4) :
    rotCross S e₁ e₂ ↔
      quadCross4Fast S = some (e₁.1, e₂.1) ∨ quadCross4Fast S = some (e₂.1, e₁.1) := by
  have heq := valid_rot4_equiv_rot4OfBits hS
  have hrc_iff : rotCross S e₁ e₂ ↔
      rotCross (rot4OfBits (bit4 S 0) (bit4 S 1) (bit4 S 2) (bit4 S 3)) e₁ e₂ := by
    constructor <;> rintro ⟨f, hf, h1, h2⟩
    · exact ⟨f, (heq.symm.restrict f).trans hf, h1, h2⟩
    · exact ⟨f, (heq.restrict f).trans hf, h1, h2⟩
  rw [hrc_iff]
  have hq_eq : ∀ b0 b1 b2 b3 : Bool,
      quadCross4Fast (rot4OfBits b0 b1 b2 b3) =
      match b0, b1, b2, b3 with
      | false, false, false, false => some ((0, 2), (1, 3))
      | true,  true,  true,  true  => some ((0, 2), (1, 3))
      | false, false, true,  true  => some ((0, 3), (1, 2))
      | true,  true,  false, false => some ((0, 3), (1, 2))
      | false, true,  true,  false => some ((0, 1), (2, 3))
      | true,  false, false, true  => some ((0, 1), (2, 3))
      | _, _, _, _ => none := by decide
  have hqS : quadCross4Fast S = quadCross4Fast (rot4OfBits (bit4 S 0) (bit4 S 1) (bit4 S 2) (bit4 S 3)) := by
    rw [hq_eq]; rfl
  rw [hqS]
  suffices h16 : ∀ (b0 b1 b2 b3 : Bool) (e₁ e₂ : Edge 4),
      rotCross (rot4OfBits b0 b1 b2 b3) e₁ e₂ ↔
      quadCross4Fast (rot4OfBits b0 b1 b2 b3) = some (e₁.1, e₂.1) ∨
      quadCross4Fast (rot4OfBits b0 b1 b2 b3) = some (e₂.1, e₁.1) by
    exact h16 (bit4 S 0) (bit4 S 1) (bit4 S 2) (bit4 S 3) e₁ e₂
  intro b0 b1 b2 b3 e₁ e₂
  have hv0 : IsValidRotSys (rot4OfBits b0 b1 b2 b3) := by
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> intro v <;> fin_cases v <;> decide
  constructor
  · rintro ⟨f, hf, h1, h2⟩
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
    have hback : RotEquiv (rot4OfBits b0 b1 b2 b3) (restrictRot quadRot σ.symm.toEmbedding) := by
      have hcomp : restrictRot (restrictRot (rot4OfBits b0 b1 b2 b3) f) σ.symm.toEmbedding =
          rot4OfBits b0 b1 b2 b3 := by
        rw [restrictRot_comp]; funext i
        have hσi : (σ.symm.toEmbedding.trans f) i = i := σ.apply_symm_apply i
        simp only [restrictRot, hσi]
        exact filterMap_eq_id_of_eq_some _ _ fun x =>
          (find?_finRange_eq_some_iff (σ.symm.toEmbedding.trans f) x x).mpr (σ.apply_symm_apply x)
      rw [← hcomp]
      exact hf.restrict σ.symm.toEmbedding
    have hrm : ∀ v : Fin 4, rotMin (rot4OfBits b0 b1 b2 b3 v) =
        rotMin (restrictRot quadRot σ.symm.toEmbedding v) :=
      fun v => rotMin_eq_of_isCyclicShift (hv0 v).1 (hback v)
    have hqf : quadCross4Fast (rot4OfBits b0 b1 b2 b3) =
        quadCross4Fast (restrictRot quadRot σ.symm.toEmbedding) := by
      simp only [quadCross4Fast, bit4, hrm]
    rw [hqf]
    -- Computable 24-perm check over allPerms (List.finRange 4)!
    let ordPair (x y : Fin 4) : Fin 4 × Fin 4 := if x ≤ y then (x, y) else (y, x)
    have h24 : (allPerms (List.finRange 4)).all (fun l =>
        let τ := listToPermFn l
        let inv (x : Fin 4) : Fin 4 := (List.finRange 4).find? (fun j => τ j == x) |>.getD 0
        let p1 := ordPair (τ 0) (τ 2)
        let p2 := ordPair (τ 1) (τ 3)
        decide (quadCross4Fast (restrictRotFn quadRot inv) = some (p1, p2) ∨
                quadCross4Fast (restrictRotFn quadRot inv) = some (p2, p1))) = true := by
      decide
    rw [List.all_eq_true] at h24
    obtain ⟨hmem, hfn⟩ := perm_to_list_mem_allPerms σ
    have hres := h24 _ hmem
    simp only [decide_eq_true_eq, hfn] at hres
    have hinv_eq : (fun x : Fin 4 => ((List.finRange 4).find? fun j => σ j == x).getD 0) = σ.symm := by
      funext x
      have hf' := (find?_finRange_fn_eq_some_iff σ.injective x (σ.symm x)).mpr (σ.apply_symm_apply x)
      rw [hf']; rfl
    rw [hinv_eq] at hres
    have hσf : ∀ i : Fin 4, σ i = f i := fun _ => rfl
    have hp1 : ordPair (σ 0) (σ 2) = e₁.1 := by
      rw [hσf 0, hσf 2]
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hle : f 0 ≤ f 2 := le_of_lt (by rw [← ha, ← hb]; exact e₁.2)
        simp only [ordPair, hle, ↓reduceIte]; exact Prod.ext ha.symm hb.symm
      · have hnot : ¬ f 0 ≤ f 2 := not_le.mpr (by rw [← ha, ← hb]; exact e₁.2)
        simp only [ordPair, hnot, ↓reduceIte]; exact Prod.ext ha.symm hb.symm
    have hp2 : ordPair (σ 1) (σ 3) = e₂.1 := by
      rw [hσf 1, hσf 3]
      rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · have hle : f 1 ≤ f 3 := le_of_lt (by rw [← hc, ← hd]; exact e₂.2)
        simp only [ordPair, hle, ↓reduceIte]; exact Prod.ext hc.symm hd.symm
      · have hnot : ¬ f 1 ≤ f 3 := not_le.mpr (by rw [← hc, ← hd]; exact e₂.2)
        simp only [ordPair, hnot, ↓reduceIte]; exact Prod.ext hc.symm hd.symm
    rw [hp1, hp2] at hres
    exact hres
  · intro hopt
    have hwit : ∀ (b0 b1 b2 b3 : Bool) (a1 a2 c1 c2 : Fin 4),
        (quadCross4Fast (rot4OfBits b0 b1 b2 b3) = some ((a1, a2), (c1, c2)) ∨
         quadCross4Fast (rot4OfBits b0 b1 b2 b3) = some ((c1, c2), (a1, a2))) →
        (allPerms (List.finRange 4)).any (fun l =>
          ((List.finRange 4).all fun v => rotMin (restrictRotFn (rot4OfBits b0 b1 b2 b3) (listToPermFn l) v) == quadRot v) &&
          ((a1 == listToPermFn l 0 && a2 == listToPermFn l 2) || (a1 == listToPermFn l 2 && a2 == listToPermFn l 0)) &&
          ((c1 == listToPermFn l 1 && c2 == listToPermFn l 3) || (c1 == listToPermFn l 3 && c2 == listToPermFn l 1))) = true := by
      decide
    have hwb := hwit b0 b1 b2 b3 e₁.1.1 e₁.1.2 e₂.1.1 e₂.1.2 hopt
    rw [List.any_eq_true] at hwb
    obtain ⟨l, hlmem, hok⟩ := hwb
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq] at hok
    have hτ : ∀ v : Fin 4, rotMin (restrictRotFn (rot4OfBits b0 b1 b2 b3) (listToPermFn l) v) = quadRot v :=
      fun v => hok.1.1 v (List.mem_finRange v)
    have h1 := hok.1.2
    have h2 := hok.2
    have hperm : l.Perm (List.finRange 4) := mem_allPerms_iff.mp hlmem
    have hlen : l.length = 4 := hperm.length_eq.trans List.length_finRange
    have hnd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange 4)
    have hinj : Function.Injective (listToPermFn l) := by
      intro i j hij
      simp only [listToPermFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < l.length),
        List.getElem?_eq_getElem (by omega : j.val < l.length), Option.getD_some] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    exact ⟨⟨listToPermFn l, hinj⟩, fun v => hτ v ▸ rotMin_isCyclicShift _, h1, h2⟩

/-! ### Fast O(1) 5-Vertex Forbidden Rotation System Test -/

/-- Exact 12 normalized 5-vertex forbidden systems with row 0 = `[1, 2, 3, 4]`. -/
def bad5RowsTable : List (List (Fin 5) × List (Fin 5) × List (Fin 5) × List (Fin 5)) :=
  [ ([0, 2, 3, 4], [0, 3, 1, 4], [0, 4, 2, 1], [0, 3, 1, 2]),
    ([0, 2, 3, 4], [0, 4, 1, 3], [0, 1, 4, 2], [0, 2, 1, 3]),
    ([0, 2, 4, 3], [0, 1, 3, 4], [0, 4, 1, 2], [0, 1, 3, 2]),
    ([0, 2, 4, 3], [0, 3, 1, 4], [0, 2, 4, 1], [0, 1, 2, 3]),
    ([0, 2, 4, 3], [0, 3, 1, 4], [0, 4, 2, 1], [0, 1, 3, 2]),
    ([0, 2, 4, 3], [0, 4, 3, 1], [0, 4, 2, 1], [0, 2, 1, 3]),
    ([0, 3, 2, 4], [0, 3, 1, 4], [0, 1, 4, 2], [0, 1, 3, 2]),
    ([0, 3, 2, 4], [0, 3, 4, 1], [0, 1, 2, 4], [0, 2, 1, 3]),
    ([0, 3, 2, 4], [0, 4, 3, 1], [0, 1, 4, 2], [0, 2, 1, 3]),
    ([0, 3, 2, 4], [0, 4, 3, 1], [0, 4, 1, 2], [0, 2, 3, 1]),
    ([0, 3, 4, 2], [0, 4, 3, 1], [0, 1, 4, 2], [0, 1, 2, 3]),
    ([0, 4, 2, 3], [0, 3, 4, 1], [0, 4, 2, 1], [0, 1, 3, 2]) ]

/-- Permutation fixing `0` that maps `[1, 2, 3, 4]` to `rotMin (S 0)` (when `S` is valid). -/
def normRow0Fn (S : RotSys 5) (i : Fin 5) : Fin 5 :=
  match i, rotMin (S 0) with
  | 0, _ => 0
  | 1, [a, _, _, _] => a
  | 2, [_, b, _, _] => b
  | 3, [_, _, c, _] => c
  | 4, [_, _, _, d] => d
  | _, _ => i

/-- Normalized 5-vertex rotation system (row 0 = `[1, 2, 3, 4]`, all rows rotated to min). -/
def normRow0Rot (S : RotSys 5) : RotSys 5 :=
  fun i => rotMin ((S (normRow0Fn S i)).filterMap fun x =>
    (List.finRange 5).find? fun j => normRow0Fn S j == x)

/-- Fast O(1) test for whether a valid 5-vertex rotation system is forbidden (`badRot5A` or `badRot5B`). -/
def isBad5Fast (S : RotSys 5) : Bool :=
  let N := normRow0Rot S
  (N 1, N 2, N 3, N 4) ∈ bad5RowsTable

/-- Helper: for any valid 5-vertex rotation system, `normRow0Fn S` is a bijection `Equiv.Perm (Fin 5)`
fixing `0` and sending `1, 2, 3, 4` to `rotMin (S 0)`. -/
lemma normRow0Fn_bijective {S : RotSys 5} (hS : IsValidRotSys S) :
    Function.Bijective (normRow0Fn S) := by
  have hcyc := rotMin_isCyclicShift (S 0)
  have hnd : (rotMin (S 0)).Nodup := hcyc.perm.nodup_iff.mp (hS 0).1
  have hmem : ∀ u : Fin 5, u ∈ rotMin (S 0) ↔ u ≠ 0 := fun u => by
    rw [← hcyc.perm.mem_iff]; exact (hS 0).2 u
  have hlen : (rotMin (S 0)).length = 4 := by
    have hperm : (rotMin (S 0)).Perm ((List.finRange 5).filter (· ≠ 0)) := by
      refine List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange 5).filter _) |>.mpr fun u => ?_
      simp [hmem, List.mem_finRange]
    rw [hperm.length_eq]; decide
  match hr : rotMin (S 0) with
  | [a, b, c, d] =>
    rw [hr] at hnd hmem
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    have h0a : a ≠ 0 := (hmem a).mp (by simp)
    have h0b : b ≠ 0 := (hmem b).mp (by simp)
    have h0c : c ≠ 0 := (hmem c).mp (by simp)
    have h0d : d ≠ 0 := (hmem d).mp (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.nodup_nil,
      and_true] at hnd
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [normRow0Fn, hr] at hij <;>
      first | rfl | exact False.elim (by simp_all)
  | [] => simp [hr] at hlen
  | [_] => simp [hr] at hlen
  | [_, _] => simp [hr] at hlen
  | [_, _, _] => simp [hr] at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => simp [hr] at hlen

lemma normRow0Rot_row0 {S : RotSys 5} (hS : IsValidRotSys S) :
    normRow0Rot S 0 = [1, 2, 3, 4] := by
  have hbij := normRow0Fn_bijective hS
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective (normRow0Fn S) hbij
  have hcyc := rotMin_isCyclicShift (S 0)
  have hnd : (rotMin (S 0)).Nodup := hcyc.perm.nodup_iff.mp (hS 0).1
  have hmem : ∀ u : Fin 5, u ∈ rotMin (S 0) ↔ u ≠ 0 := fun u => by
    rw [← hcyc.perm.mem_iff]; exact (hS 0).2 u
  have hlen : (rotMin (S 0)).length = 4 := by
    have hperm : (rotMin (S 0)).Perm ((List.finRange 5).filter (· ≠ 0)) := by
      refine List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange 5).filter _) |>.mpr fun u => ?_
      simp [hmem, List.mem_finRange]
    rw [hperm.length_eq]; decide
  have hrm0 : normRow0Rot S 0 = rotMin (restrictRot S σ.toEmbedding 0) := by
    simp [normRow0Rot, restrictRot, σ]
  rw [hrm0]
  have h0_eq : σ 0 = 0 := by simp [σ, normRow0Fn]
  have hshift : IsCyclicShift (restrictRot S σ.toEmbedding 0)
      ((rotMin (S 0)).filterMap fun x => (List.finRange 5).find? fun j => σ j == x) := by
    simpa [restrictRot, h0_eq] using hcyc.filterMap (fun x => (List.finRange 5).find? fun j => σ j == x)
  have hnd_r := (restrictRot_isValid hS σ.toEmbedding 0).1
  rw [rotMin_eq_of_isCyclicShift hnd_r hshift]
  match hr : rotMin (S 0) with
  | [a, b, c, d] =>
    have h1 : σ 1 = a := by simp [σ, normRow0Fn, hr]
    have h2 : σ 2 = b := by simp [σ, normRow0Fn, hr]
    have h3 : σ 3 = c := by simp [σ, normRow0Fn, hr]
    have h4 : σ 4 = d := by simp [σ, normRow0Fn, hr]
    have hf1 := (find?_finRange_fn_eq_some_iff σ.injective a 1).mpr h1
    have hf2 := (find?_finRange_fn_eq_some_iff σ.injective b 2).mpr h2
    have hf3 := (find?_finRange_fn_eq_some_iff σ.injective c 3).mpr h3
    have hf4 := (find?_finRange_fn_eq_some_iff σ.injective d 4).mpr h4
    simp only [List.filterMap_cons, hf1, hf2, hf3, hf4, List.filterMap_nil]
    decide
  | [] => simp [hr] at hlen
  | [_] => simp [hr] at hlen
  | [_, _] => simp [hr] at hlen
  | [_, _, _] => simp [hr] at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => simp [hr] at hlen

/-- Exact 12 forbidden 5-vertex witnesses `(r1, r2, r3, r4, perm, rev, which)` checked by `decide`. -/
def bad5Witnesses : List ((List (Fin 5) × List (Fin 5) × List (Fin 5) × List (Fin 5)) × List (Fin 5) × Bool × Bool) :=
  [ (([0, 2, 3, 4], [0, 3, 1, 4], [0, 4, 2, 1], [0, 3, 1, 2]), [0, 1, 2, 3, 4], false, false),
    (([0, 2, 3, 4], [0, 4, 1, 3], [0, 1, 4, 2], [0, 2, 1, 3]), [0, 1, 4, 3, 2], true,  false),
    (([0, 2, 4, 3], [0, 1, 3, 4], [0, 4, 1, 2], [0, 1, 3, 2]), [0, 3, 4, 1, 2], false, false),
    (([0, 2, 4, 3], [0, 3, 1, 4], [0, 2, 4, 1], [0, 1, 2, 3]), [0, 4, 1, 2, 3], false, false),
    (([0, 2, 4, 3], [0, 3, 1, 4], [0, 4, 2, 1], [0, 1, 3, 2]), [0, 1, 2, 3, 4], false, true),
    (([0, 2, 4, 3], [0, 4, 3, 1], [0, 4, 2, 1], [0, 2, 1, 3]), [1, 4, 3, 0, 2], false, false),
    (([0, 3, 2, 4], [0, 3, 1, 4], [0, 1, 4, 2], [0, 1, 3, 2]), [1, 2, 3, 0, 4], true,  false),
    (([0, 3, 2, 4], [0, 3, 4, 1], [0, 1, 2, 4], [0, 2, 1, 3]), [0, 2, 1, 4, 3], true,  false),
    (([0, 3, 2, 4], [0, 4, 3, 1], [0, 1, 4, 2], [0, 2, 1, 3]), [0, 1, 4, 3, 2], true,  true),
    (([0, 3, 2, 4], [0, 4, 3, 1], [0, 4, 1, 2], [0, 2, 3, 1]), [0, 3, 2, 1, 4], true,  false),
    (([0, 3, 4, 2], [0, 4, 3, 1], [0, 1, 4, 2], [0, 1, 2, 3]), [0, 4, 3, 2, 1], true,  false),
    (([0, 4, 2, 3], [0, 3, 4, 1], [0, 4, 2, 1], [0, 1, 3, 2]), [0, 2, 3, 4, 1], false, false) ]

/-- Exact equivalence for 5-vertex forbidden rotation systems (12 + 480 kernel checks!). -/
theorem subRotIso_badRot5_iff {S : RotSys 5} (hS : IsValidRotSys S) :
    (SubRotIso S badRot5A ∨ SubRotIso S badRot5B) ↔ isBad5Fast S = true := by
  have hbij := normRow0Fn_bijective hS
  let σ₀ : Equiv.Perm (Fin 5) := Equiv.ofBijective (normRow0Fn S) hbij
  let N : RotSys 5 := normRow0Rot S
  have hN_equiv : RotEquiv (restrictRot S σ₀.toEmbedding) N := fun i => rotMin_isCyclicShift _
  have hN_row0 : N 0 = [1, 2, 3, 4] := normRow0Rot_row0 hS
  have hN_valid : IsValidRotSys N := rotEquiv_isValid hN_equiv (restrictRot_isValid hS σ₀.toEmbedding)
  have hSN : ∀ B : RotSys 5, SubRotIso S B ↔ SubRotIso N B := by
    intro B
    constructor
    · rintro ⟨f, rev, hrot⟩
      refine ⟨f.trans σ₀.symm.toEmbedding, rev, ?_⟩
      have hcomp : (f.trans σ₀.symm.toEmbedding).trans σ₀.toEmbedding = f := by ext i; simp
      cases rev
      · have h1 := hN_equiv.symm.restrict (f.trans σ₀.symm.toEmbedding)
        rw [restrictRot_comp, hcomp] at h1
        exact h1.trans hrot
      · simp only [↓reduceIte] at hrot ⊢
        have h1 := (hN_equiv.symm.reverse).restrict (f.trans σ₀.symm.toEmbedding)
        rw [restrictRot_reverse, restrictRot_reverse, restrictRot_comp, hcomp] at h1
        rw [restrictRot_reverse] at hrot ⊢
        exact h1.trans hrot
    · rintro ⟨f, rev, hrot⟩
      refine ⟨f.trans σ₀.toEmbedding, rev, ?_⟩
      cases rev
      · have h1 := hN_equiv.restrict f
        rw [restrictRot_comp] at h1
        exact h1.trans hrot
      · simp only [↓reduceIte] at hrot ⊢
        have h1 := (hN_equiv.reverse).restrict f
        rw [restrictRot_reverse, restrictRot_reverse, restrictRot_comp] at h1
        rw [restrictRot_reverse] at hrot ⊢
        exact h1.trans hrot
  rw [hSN badRot5A, hSN badRot5B]
  constructor
  · intro hbad
    have hpull : ∀ (B : RotSys 5), SubRotIso N B →
        ∃ (τ : Equiv.Perm (Fin 5)) (rev : Bool),
          RotEquiv N (if rev then reverseRot (restrictRot B τ.toEmbedding)
                      else restrictRot B τ.toEmbedding) := by
      rintro B ⟨f, rev, hrot⟩
      let τ : Equiv.Perm (Fin 5) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
      refine ⟨τ.symm, rev, ?_⟩
      have hcomp : restrictRot (restrictRot (if rev then reverseRot N else N) f) τ.symm.toEmbedding =
          (if rev then reverseRot N else N) := by
        rw [restrictRot_comp]; funext i
        have hτi : (τ.symm.toEmbedding.trans f) i = i := τ.apply_symm_apply i
        simp only [restrictRot, hτi]
        exact filterMap_eq_id_of_eq_some _ _ fun x =>
          (find?_finRange_eq_some_iff (τ.symm.toEmbedding.trans f) x x).mpr (τ.apply_symm_apply x)
      have h1 : RotEquiv (if rev then reverseRot N else N) (restrictRot B τ.symm.toEmbedding) := by
        rw [← hcomp]; exact hrot.restrict τ.symm.toEmbedding
      cases rev
      · exact h1
      · have hr := h1.reverse
        have hrr : reverseRot (reverseRot N) = N := by funext v; simp [reverseRot]
        simpa [hrr] using hr
    have hisBad_equiv : ∀ {R₁ R₂ : RotSys 5}, IsValidRotSys R₁ → RotEquiv R₁ R₂ →
        isBad5Fast R₁ = isBad5Fast R₂ := by
      intro R₁ R₂ hR₁ h12
      have hrm0 : rotMin (R₁ 0) = rotMin (R₂ 0) := rotMin_eq_of_isCyclicShift (hR₁ 0).1 (h12 0)
      have hfn : normRow0Fn R₁ = normRow0Fn R₂ := by
        funext i; simp [normRow0Fn, hrm0]
      have hnr : normRow0Rot R₁ = normRow0Rot R₂ := by
        funext i
        simp only [normRow0Rot, hfn]
        have hcyc : IsCyclicShift
            ((R₁ (normRow0Fn R₂ i)).filterMap fun x => (List.finRange 5).find? fun j => normRow0Fn R₂ j == x)
            ((R₂ (normRow0Fn R₂ i)).filterMap fun x => (List.finRange 5).find? fun j => normRow0Fn R₂ j == x) :=
          (h12 (normRow0Fn R₂ i)).filterMap _
        have hbij2 := normRow0Fn_bijective (rotEquiv_isValid h12 hR₁)
        let σ₂ : Equiv.Perm (Fin 5) := Equiv.ofBijective (normRow0Fn R₂) hbij2
        have hnd := (restrictRot_isValid hR₁ σ₂.toEmbedding i).1
        exact rotMin_eq_of_isCyclicShift hnd hcyc
      simp [isBad5Fast, hnr]
    have hfast_SN : isBad5Fast S = isBad5Fast N := by
      have hN_idem : normRow0Rot N = N := by
        have hfn_id : ∀ i : Fin 5, normRow0Fn N i = i := by
          intro i
          have hrm0 : rotMin (N 0) = [1, 2, 3, 4] := by rw [hN_row0]; decide
          fin_cases i <;> simp [normRow0Fn, hrm0]
        funext i
        simp only [normRow0Rot, hfn_id]
        rw [filterMap_eq_id_of_eq_some (N i) (fun x => (List.finRange 5).find? fun j => j == x)
          fun x => (find?_finRange_fn_eq_some_iff Function.injective_id x x).mpr rfl]
        have hnd_src : ((S (normRow0Fn S i)).filterMap fun x =>
            (List.finRange 5).find? fun j => normRow0Fn S j == x).Nodup :=
          (restrictRot_isValid hS σ₀.toEmbedding i).1
        exact (rotMin_eq_of_isCyclicShift hnd_src (rotMin_isCyclicShift _)).symm
      simp [isBad5Fast, N, hN_idem]
    rw [hfast_SN]
    have h480 : (allPerms (List.finRange 5)).all (fun l =>
        let f := listToPermFn l
        isBad5Fast (restrictRotFn badRot5A f) &&
        isBad5Fast (reverseRot (restrictRotFn badRot5A f)) &&
        isBad5Fast (restrictRotFn badRot5B f) &&
        isBad5Fast (reverseRot (restrictRotFn badRot5B f))) = true := by
      decide
    rw [List.all_eq_true] at h480
    rcases hbad with hA | hB
    · obtain ⟨τ, rev, hEq⟩ := hpull badRot5A hA
      rw [hisBad_equiv hN_valid hEq]
      obtain ⟨hmem, hfn⟩ := perm_to_list_mem_allPerms τ
      have hres := h480 _ hmem
      simp only [Bool.and_eq_true, hfn] at hres
      cases rev
      · exact hres.1.1.1
      · exact hres.1.1.2
    · obtain ⟨τ, rev, hEq⟩ := hpull badRot5B hB
      rw [hisBad_equiv hN_valid hEq]
      obtain ⟨hmem, hfn⟩ := perm_to_list_mem_allPerms τ
      have hres := h480 _ hmem
      simp only [Bool.and_eq_true, hfn] at hres
      cases rev
      · exact hres.1.2
      · exact hres.2
  · intro hmem
    have h12_chk : bad5Witnesses.all (fun w =>
        let p := w.1; let l := w.2.1; let rev := w.2.2.1; let which := w.2.2.2
        let M : RotSys 5 := fun | 0 => [1, 2, 3, 4] | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2.1 | 4 => p.2.2.2
        decide (l ∈ allPerms (List.finRange 5)) &&
        (List.finRange 5).all fun v =>
          rotMin (restrictRotFn (if rev then reverseRot M else M) (listToPermFn l) v) ==
            (if which then badRot5B else badRot5A) v) = true := by
      decide
    have hmap_eq : bad5Witnesses.map Prod.fst = bad5RowsTable := by decide
    have hmem' : (N 1, N 2, N 3, N 4) ∈ bad5Witnesses.map Prod.fst := by
      rw [hmap_eq]; simpa [isBad5Fast, N] using hmem
    rcases List.mem_map.mp hmem' with ⟨⟨p, l, rev, which⟩, hw_mem, hp_eq⟩
    rw [List.all_eq_true] at h12_chk
    have hw_ok := h12_chk _ hw_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hw_ok
    have hperm : l.Perm (List.finRange 5) := mem_allPerms_iff.mp hw_ok.1
    have hlen : l.length = 5 := hperm.length_eq.trans List.length_finRange
    have hnd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange 5)
    have hinj : Function.Injective (listToPermFn l) := by
      intro i j hij
      simp only [listToPermFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i.val < l.length),
        List.getElem?_eq_getElem (by omega : j.val < l.length), Option.getD_some] at hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hij)
    have hMN : (fun | (0 : Fin 5) => [1, 2, 3, 4] | 1 => p.1 | 2 => p.2.1 | 3 => p.2.2.1 | 4 => p.2.2.2) = N := by
      funext v
      have h1 : p.1 = N 1 := congrArg Prod.fst hp_eq
      have h2 : p.2.1 = N 2 := congrArg (fun q => q.2.1) hp_eq
      have h3 : p.2.2.1 = N 3 := congrArg (fun q => q.2.2.1) hp_eq
      have h4 : p.2.2.2 = N 4 := congrArg (fun q => q.2.2.2) hp_eq
      fin_cases v <;> simp [hN_row0, h1, h2, h3, h4]
    have hrows : ∀ v : Fin 5, rotMin (restrictRot (if rev then reverseRot N else N) ⟨listToPermFn l, hinj⟩ v) =
        (if which then badRot5B else badRot5A) v := fun v => by
      have h := hw_ok.2 v (List.mem_finRange v)
      simpa [hMN, restrictRotFn, restrictRot] using h
    cases which
    · left; exact ⟨⟨listToPermFn l, hinj⟩, rev, fun v => by
        have h := hrows v; simp at h; rw [← h]; exact rotMin_isCyclicShift _⟩
    · right; exact ⟨⟨listToPermFn l, hinj⟩, rev, fun v => by
        have h := hrows v; simp at h; rw [← h]; exact rotMin_isCyclicShift _⟩

/-! ### Reduction of `IsKynclRealizable` and `rotCross` to Strictly Increasing Embeddings -/

/-- Every injection `f : Fin k ↪ Fin n` factors as `f = g ∘ σ` where `g : Fin k ↪o Fin n`
is strictly increasing and `σ : Equiv.Perm (Fin k)`. -/
lemma embedding_factor_orderEmb {n k : ℕ} (f : Fin k ↪ Fin n) :
    ∃ (g : Fin k ↪o Fin n) (σ : Equiv.Perm (Fin k)), f = σ.toEmbedding.trans g.toEmbedding := by
  let S : Finset (Fin n) := Finset.univ.image f
  have hcard : S.card = k := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  let g : Fin k ↪o Fin n := (S.orderEmbOfFin hcard)
  -- σ i := unique j with g j = f i!
  have hmem : ∀ i : Fin k, f i ∈ S := fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  let invS : S ≃ Fin k := (S.orderIsoOfFin hcard).symm
  let σFun : Fin k → Fin k := fun i => invS ⟨f i, hmem i⟩
  have hσ_bij : Function.Bijective σFun := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro i₁ i₂ h
    have heq := invS.injective h
    exact f.injective (congrArg Subtype.val heq)
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σFun hσ_bij
  refine ⟨g, σ, ?_⟩
  ext i
  exact congrArg Fin.val ((S.orderIsoOfFin hcard).apply_symm_apply ⟨f i, hmem i⟩ |> congrArg Subtype.val).symm

/-- Fast Kynčl realizability criterion on strictly increasing 4- and 5-tuples. -/
theorem isKynclRealizable_iff_fast {n : ℕ} {R : RotSys n} (hR : IsValidRotSys R) :
    IsKynclRealizable R ↔
      (∀ g : Fin 4 ↪o Fin n, isBad4Fast (restrictRot R g.toEmbedding) = false) ∧
      (∀ g : Fin 5 ↪o Fin n, isBad5Fast (restrictRot R g.toEmbedding) = false) := by
  have h4 : (¬ SubRotIso R badRot4) ↔
      ∀ g : Fin 4 ↪o Fin n, isBad4Fast (restrictRot R g.toEmbedding) = false := by
    constructor
    · intro hnot g
      rw [Bool.eq_false_iff]
      intro htrue
      obtain ⟨f, rev, hrot⟩ := (subRotIso_badRot4_iff (restrictRot_isValid hR g.toEmbedding)).mpr htrue
      apply hnot
      refine ⟨f.trans g.toEmbedding, rev, ?_⟩
      cases rev
      · simpa [restrictRot_comp] using hrot
      · simpa [restrictRot_reverse, restrictRot_comp] using hrot
    · rintro hall ⟨f, rev, hrot⟩
      obtain ⟨g, σ, rfl⟩ := embedding_factor_orderEmb f
      have hbad : SubRotIso (restrictRot R g.toEmbedding) badRot4 := by
        refine ⟨σ.toEmbedding, rev, ?_⟩
        cases rev
        · simpa [restrictRot_comp] using hrot
        · simpa [restrictRot_reverse, restrictRot_comp] using hrot
      have htrue := (subRotIso_badRot4_iff (restrictRot_isValid hR g.toEmbedding)).mp hbad
      rw [hall g] at htrue
      exact Bool.false_ne_true htrue
  have h5 : (¬ SubRotIso R badRot5A ∧ ¬ SubRotIso R badRot5B) ↔
      ∀ g : Fin 5 ↪o Fin n, isBad5Fast (restrictRot R g.toEmbedding) = false := by
    constructor
    · rintro ⟨hA, hB⟩ g
      rw [Bool.eq_false_iff]
      intro htrue
      rcases (subRotIso_badRot5_iff (restrictRot_isValid hR g.toEmbedding)).mpr htrue with ⟨f, rev, hrot⟩ | ⟨f, rev, hrot⟩
      · apply hA; refine ⟨f.trans g.toEmbedding, rev, ?_⟩
        cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot
      · apply hB; refine ⟨f.trans g.toEmbedding, rev, ?_⟩
        cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot
    · intro hall
      refine ⟨?_, ?_⟩ <;> rintro ⟨f, rev, hrot⟩
      · obtain ⟨g, σ, rfl⟩ := embedding_factor_orderEmb f
        have hbad : SubRotIso (restrictRot R g.toEmbedding) badRot5A := by
          refine ⟨σ.toEmbedding, rev, ?_⟩
          cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot
        have htrue := (subRotIso_badRot5_iff (restrictRot_isValid hR g.toEmbedding)).mp (Or.inl hbad)
        rw [hall g] at htrue; exact Bool.false_ne_true htrue
      · obtain ⟨g, σ, rfl⟩ := embedding_factor_orderEmb f
        have hbad : SubRotIso (restrictRot R g.toEmbedding) badRot5B := by
          refine ⟨σ.toEmbedding, rev, ?_⟩
          cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot
        have htrue := (subRotIso_badRot5_iff (restrictRot_isValid hR g.toEmbedding)).mp (Or.inr hbad)
        rw [hall g] at htrue; exact Bool.false_ne_true htrue
  simp only [IsKynclRealizable, and_assoc, h4, h5]

/-- Fast crossing criterion on any 4-vertex strictly increasing embedding `g : Fin 4 ↪o Fin n`
covering `{e₁, e₂}`: `rotCross R e₁ e₂` iff `rotCross (restrictRot R g)` on the preimage edges. -/
lemma rotCross_of_orderEmb {n : ℕ} {R : RotSys n} (hR : IsValidRotSys R)
    (g : Fin 4 ↪o Fin n) (u₁ u₂ : Edge 4) :
    rotCross R (mkEdge (g u₁.1.1) (g u₁.1.2) (fun h => ne_of_lt u₁.2 (g.injective h)))
               (mkEdge (g u₂.1.1) (g u₂.1.2) (fun h => ne_of_lt u₂.2 (g.injective h))) ↔
      quadCross4Fast (restrictRot R g.toEmbedding) = some (u₁.1, u₂.1) ∨
      quadCross4Fast (restrictRot R g.toEmbedding) = some (u₂.1, u₁.1) := by
  rw [← rotCross_four_iff (restrictRot_isValid hR g.toEmbedding) u₁ u₂]
  have hmk : ∀ u : Edge 4,
      mkEdge (g u.1.1) (g u.1.2) (fun h => ne_of_lt u.2 (g.injective h)) =
      ⟨(g u.1.1, g u.1.2), g.strictMono u.2⟩ := by
    intro u; simp [mkEdge, g.strictMono u.2]
  rw [hmk u₁, hmk u₂]
  constructor
  · rintro ⟨f, hf, h1, h2⟩
    -- Notice {f 0, f 1, f 2, f 3} = {g u₁.1.1, g u₁.1.2, g u₂.1.1, g u₂.1.2} ⊆ range g!
    -- Since both have cardinality 4, range f = range g, so f factors uniquely through g!
    have hfrange : ∀ i : Fin 4, ∃ j : Fin 4, g j = f i := by
      intro i
      fin_cases i
      · rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ⟨u₁.1.1, ha⟩
        · exact ⟨u₁.1.2, hb⟩
      · rcases h2 with ⟨hc, _⟩ | ⟨_, hd⟩
        · exact ⟨u₂.1.1, hc⟩
        · exact ⟨u₂.1.2, hd⟩
      · rcases h1 with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact ⟨u₁.1.2, hb⟩
        · exact ⟨u₁.1.1, ha⟩
      · rcases h2 with ⟨_, hd⟩ | ⟨hc, _⟩
        · exact ⟨u₂.1.2, hd⟩
        · exact ⟨u₂.1.1, hc⟩
    let hFun : Fin 4 → Fin 4 := fun i => (hfrange i).choose
    have hh_spec : ∀ i : Fin 4, g (hFun i) = f i := fun i => (hfrange i).choose_spec
    have hh_inj : Function.Injective hFun := fun a b hab =>
      f.injective ((hh_spec a).symm.trans ((congrArg g hab).trans (hh_spec b)))
    let hEmb : Fin 4 ↪ Fin 4 := ⟨hFun, hh_inj⟩
    have hcomp : hEmb.trans g.toEmbedding = f := by ext i; exact congrArg Fin.val (hh_spec i)
    refine ⟨hEmb, ?_, ?_, ?_⟩
    · rw [restrictRot_comp, hcomp]; exact hf
    · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; exact ⟨g.injective (ha.trans (hh_spec 0).symm), g.injective (hb.trans (hh_spec 2).symm)⟩
      · right; exact ⟨g.injective (ha.trans (hh_spec 2).symm), g.injective (hb.trans (hh_spec 0).symm)⟩
    · rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · left; exact ⟨g.injective (hc.trans (hh_spec 1).symm), g.injective (hd.trans (hh_spec 3).symm)⟩
      · right; exact ⟨g.injective (hc.trans (hh_spec 3).symm), g.injective (hd.trans (hh_spec 1).symm)⟩
  · rintro ⟨hEmb, hh, h1, h2⟩
    refine ⟨hEmb.trans g.toEmbedding, ?_, ?_, ?_⟩
    · rwa [← restrictRot_comp]
    · rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left; exact ⟨congrArg g ha, congrArg g hb⟩
      · right; exact ⟨congrArg g ha, congrArg g hb⟩
    · rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · left; exact ⟨congrArg g hc, congrArg g hd⟩
      · right; exact ⟨congrArg g hc, congrArg g hd⟩

/-! ### `convexRot` and `twistedRot`: Universal Realizability & Exact Crossings -/

/-- Alternating (convex polygon) crossing relation on `Fin n`: `{a, b}` crosses `{c, d}`
iff their endpoints alternate cyclically (`a < c < b < d` or `c < a < d < b`). -/
def convexCross {n : ℕ} (e₁ e₂ : Edge n) : Prop :=
  (e₁.1.1 < e₂.1.1 ∧ e₂.1.1 < e₁.1.2 ∧ e₁.1.2 < e₂.1.2) ∨
  (e₂.1.1 < e₁.1.1 ∧ e₁.1.1 < e₂.1.2 ∧ e₂.1.2 < e₁.1.2)

/-- Nested (twisted drawing) crossing relation on `Fin m`: `{a, b}` crosses `{c, d}`
iff one nests strictly inside the other (`a < c < d < b` or `c < a < b < d`). -/
def twistedCross {m : ℕ} (e₁ e₂ : Edge m) : Prop :=
  (e₁.1.1 < e₂.1.1 ∧ e₂.1.2 < e₁.1.2) ∨
  (e₂.1.1 < e₁.1.1 ∧ e₁.1.2 < e₂.1.2)

/-- Helper: `convexRot n` row at `i` is cyclically shifted to `[0, 1, ..., n-1].filter (· ≠ i)`. -/
lemma convexRot_row_isCyclicShift {n : ℕ} (i : Fin n) :
    IsCyclicShift (convexRot n i) ((List.finRange n).filter (· ≠ i)) := by
  -- Notice (List.finRange n).filter (· ≠ i) = (filter (< i)) ++ (filter (> i)),
  -- while convexRot n i = (filter (> i)) ++ (filter (< i))!
  have hconv_eq : convexRot n i =
      ((List.finRange n).filter fun x => i < x) ++ ((List.finRange n).filter fun x => x < i) := by
    apply List.ext_getElem
    · simp only [convexRot, List.length_map, List.length_finRange, List.length_append]
      -- Count elements > i and < i in finRange n
      have hpart : ((List.finRange n).filter fun x => i < x).length +
          ((List.finRange n).filter fun x => x < i).length =
          ((List.finRange n).filter fun x => x ≠ i).length := by
        have h1 : ∀ l : List (Fin n),
            (l.filter fun x => i < x).length + (l.filter fun x => x < i).length =
            (l.filter fun x => x ≠ i).length := by
          intro l; induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.filter_cons]
            rcases lt_trichotomy x i with hlt | rfl | hgt
            · have h1' : ¬ i < x := not_lt.mpr (le_of_lt hlt)
              have hne : x ≠ i := ne_of_lt hlt
              rw [decide_eq_false h1', decide_eq_true hlt, decide_eq_true hne,
                if_neg Bool.false_ne_true, if_pos rfl, if_pos rfl,
                List.length_cons, List.length_cons]
              omega
            · simp only [lt_irrefl, ne_eq, not_true_eq_false, decide_false]
              exact ih
            · have h1' : ¬ x < i := not_lt.mpr (le_of_lt hgt)
              have hne : x ≠ i := ne_of_gt hgt
              rw [decide_eq_true hgt, decide_eq_false h1', decide_eq_true hne,
                if_pos rfl, if_neg Bool.false_ne_true, if_pos rfl,
                List.length_cons, List.length_cons]
              omega
        exact h1 (List.finRange n)
      have hne_len : ((List.finRange n).filter fun x => x ≠ i).length = n - 1 := by
        have hnd := (List.nodup_finRange n).filter (· ≠ i)
        rw [← List.toFinset_card_of_nodup hnd]
        have hset : ((List.finRange n).filter (· ≠ i)).toFinset = Finset.univ.erase i := by
          ext x; simp [List.mem_finRange]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    · intro k hk1 hk2
      have hk_lt : k < n - 1 := by simpa [convexRot] using hk1
      have hgt_len : ((List.finRange n).filter fun x => i < x).length = n - 1 - i.val := by
        have hnd := (List.nodup_finRange n).filter (fun x => i < x)
        rw [← List.toFinset_card_of_nodup hnd]
        have hset : ((List.finRange n).filter fun x => i < x).toFinset =
            (Finset.univ : Finset (Fin n)).filter (fun x => i.val < x.val) := by
          ext x; simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ]; rfl
        rw [hset]
        have hbij : ((Finset.univ : Finset (Fin n)).filter fun x => i.val < x.val) =
            (Finset.Ico (i.val + 1) n).attach.image (fun x => (⟨x.1, (Finset.mem_Ico.mp x.2).2⟩ : Fin n)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
          exact ⟨fun h => ⟨x.val, ⟨by omega, x.isLt⟩, Fin.eta x x.isLt⟩, fun ⟨y, hy, heq⟩ => by rw [← heq]; exact hy.1⟩
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Fin.mk.inj h)),
          Finset.card_attach, Nat.card_Ico]; omega
      have hgt_get : ∀ j (hj : j < ((List.finRange n).filter fun x => i < x).length),
          ((List.finRange n).filter fun x => i < x)[j] = ⟨i.val + j + 1, by omega⟩ := by
        intro j hj
        have hlist : (List.finRange n).filter (fun x => i < x) =
            (List.finRange (n - 1 - i.val)).map (fun t => ⟨i.val + t.val + 1, by omega⟩) := by
          have hnd1 := (List.nodup_finRange n).filter (fun x => i < x)
          have hnd2 : ((List.finRange (n - 1 - i.val)).map (fun t => (⟨i.val + t.val + 1, by omega⟩ : Fin n))).Nodup :=
            (List.nodup_finRange _).map fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)
          have hsort1 : ((List.finRange n).filter fun x => i < x).Pairwise (· ≤ ·) :=
            ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
          have hsort2 : ((List.finRange (n - 1 - i.val)).map (fun t => (⟨i.val + t.val + 1, by omega⟩ : Fin n))).Pairwise (· ≤ ·) := by
            rw [List.pairwise_map]
            exact (List.pairwise_lt_finRange _).imp fun h => by
              change i.val + _ + 1 ≤ i.val + _ + 1
              have : _ < _ := h; omega
          have hperm : ((List.finRange n).filter fun x => i < x).Perm
              ((List.finRange (n - 1 - i.val)).map (fun t => (⟨i.val + t.val + 1, by omega⟩ : Fin n))) := by
            refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
            constructor
            · intro hix
              exact ⟨⟨x.val - i.val - 1, by omega⟩, by apply Fin.ext; dsimp; omega⟩
            · rintro ⟨t, rfl⟩; change i.val < i.val + t.val + 1; omega
          exact hperm.eq_of_pairwise' hsort1 hsort2
        simp [hlist]
      have hlt_get : ∀ j (hj : j < ((List.finRange n).filter fun x => x < i).length),
          ((List.finRange n).filter fun x => x < i)[j] = ⟨j, by
            have : ((List.finRange n).filter fun x => x < i).length ≤ n := by
              calc _ ≤ (List.finRange n).length := List.length_filter_le _ _
                _ = n := List.length_finRange
            omega⟩ := by
        intro j hj
        have hlist : (List.finRange n).filter (fun x => x < i) =
            (List.finRange i.val).map (fun t => ⟨t.val, by omega⟩) := by
          have hnd1 := (List.nodup_finRange n).filter (fun x => x < i)
          have hnd2 : ((List.finRange i.val).map (fun t => (⟨t.val, by omega⟩ : Fin n))).Nodup :=
            (List.nodup_finRange _).map fun a b h => Fin.ext (Fin.mk.inj h)
          have hsort1 : ((List.finRange n).filter fun x => x < i).Pairwise (· ≤ ·) :=
            ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
          have hsort2 : ((List.finRange i.val).map (fun t => (⟨t.val, by omega⟩ : Fin n))).Pairwise (· ≤ ·) := by
            rw [List.pairwise_map]
            exact (List.pairwise_lt_finRange _).imp fun h => le_of_lt h
          have hperm : ((List.finRange n).filter fun x => x < i).Perm
              ((List.finRange i.val).map (fun t => (⟨t.val, by omega⟩ : Fin n))) := by
            refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
            simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map]
            constructor
            · intro hxi; exact ⟨⟨x.val, hxi⟩, Fin.eta x x.isLt⟩
            · rintro ⟨t, rfl⟩; exact t.isLt
          exact hperm.eq_of_pairwise' hsort1 hsort2
        simp [hlist]
      simp only [convexRot, List.getElem_map, List.getElem_finRange]
      by_cases hkg : k < ((List.finRange n).filter fun x => i < x).length
      · rw [List.getElem_append_left hkg, hgt_get k hkg]
        apply Fin.ext; dsimp
        exact Nat.mod_eq_of_lt (by omega)
      · rw [List.getElem_append_right (not_lt.mp hkg), hlt_get _ _]
        apply Fin.ext; dsimp
        have hsub : i.val + k + 1 = n + (k - (n - 1 - i.val)) := by omega
        rw [hgt_len, hsub, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
  have hfilt_eq : (List.finRange n).filter (· ≠ i) =
      ((List.finRange n).filter fun x => x < i) ++ ((List.finRange n).filter fun x => i < x) := by
    have hnd1 := (List.nodup_finRange n).filter (· ≠ i)
    have hnd2 : (((List.finRange n).filter fun x => x < i) ++ ((List.finRange n).filter fun x => i < x)).Nodup := by
      rw [List.nodup_append]
      refine ⟨(List.nodup_finRange n).filter _, (List.nodup_finRange n).filter _, fun a ha b hb hab => ?_⟩
      subst hab
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
      exact lt_asymm ha hb
    have hsort1 : ((List.finRange n).filter (· ≠ i)).Pairwise (· ≤ ·) :=
      ((List.pairwise_lt_finRange n).filter _).imp le_of_lt
    have hsort2 : (((List.finRange n).filter fun x => x < i) ++ ((List.finRange n).filter fun x => i < x)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_append]
      refine ⟨((List.pairwise_lt_finRange n).filter _).imp le_of_lt,
        ((List.pairwise_lt_finRange n).filter _).imp le_of_lt, fun a ha b hb => ?_⟩
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
      exact le_of_lt (lt_trans ha hb)
    have hperm : ((List.finRange n).filter (· ≠ i)).Perm
        (((List.finRange n).filter fun x => x < i) ++ ((List.finRange n).filter fun x => i < x)) := by
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun x => ?_
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_append]
      exact ne_iff_lt_or_gt
    exact hperm.eq_of_pairwise' hsort1 hsort2
  rw [hconv_eq, hfilt_eq]
  exact isCyclicShift_iff_isRotated.mpr List.isRotated_append

lemma convexRot_isValid (n : ℕ) : IsValidRotSys (convexRot n) := by
  intro i
  have hp := (convexRot_row_isCyclicShift i).perm
  refine ⟨hp.nodup_iff.mpr ((List.nodup_finRange n).filter _), fun u => ?_⟩
  rw [hp.mem_iff]; simp [List.mem_finRange]

lemma restrictRot_convexRot_equiv {n k : ℕ} (g : Fin k ↪o Fin n) :
    RotEquiv (restrictRot (convexRot n) g.toEmbedding) (convexRot k) := by
  intro i
  have h1 := (convexRot_row_isCyclicShift (g i)).filterMap
    (fun x => (List.finRange k).find? fun j => g j == x)
  have h2 := (convexRot_row_isCyclicShift i).symm
  -- Show filterMap on ((finRange n).filter (· ≠ g i)) equals (finRange k).filter (· ≠ i)!
  have heq : (((List.finRange n).filter (· ≠ g i)).filterMap fun x =>
      (List.finRange k).find? fun j => g j == x) = (List.finRange k).filter (· ≠ i) := by
    have hnd1 : (((List.finRange n).filter (· ≠ g i)).filterMap fun x =>
        (List.finRange k).find? fun j => g j == x).Nodup :=
      ((List.nodup_finRange n).filter _).filterMap fun a b c ha hb => by
        rw [Option.mem_def, find?_finRange_fn_eq_some_iff g.injective] at ha hb; exact ha.symm.trans hb
    have hnd2 := (List.nodup_finRange k).filter (· ≠ i)
    have hsort1 : (((List.finRange n).filter (· ≠ g i)).filterMap fun x =>
        (List.finRange k).find? fun j => g j == x).Pairwise (· ≤ ·) := by
      have hp := ((List.pairwise_lt_finRange n).filter (· ≠ g i))
      have hgen : ∀ l : List (Fin n), l.Pairwise (· < ·) →
          (l.filterMap fun x => (List.finRange k).find? fun j => g j == x).Pairwise (· ≤ ·) := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          rcases List.pairwise_cons.mp hl with ⟨hx, hxs⟩
          simp only [List.filterMap_cons]
          cases hfx : (List.finRange k).find? fun j => g j == x with
          | none => exact ih hxs
          | some j =>
            have hj : g j = x := (find?_finRange_fn_eq_some_iff g.injective x j).mp hfx
            rw [List.pairwise_cons]
            refine ⟨fun j' hj' => ?_, ih hxs⟩
            rcases List.mem_filterMap.mp hj' with ⟨y, hy, hfy⟩
            have hy' : g j' = y := (find?_finRange_fn_eq_some_iff g.injective y j').mp hfy
            exact le_of_lt (g.lt_iff_lt.mp (hj.symm ▸ hy'.symm ▸ hx y hy))
      exact hgen _ hp
    have hsort2 : ((List.finRange k).filter (· ≠ i)).Pairwise (· ≤ ·) :=
      ((List.pairwise_lt_finRange k).filter _).imp le_of_lt
    have hperm : (((List.finRange n).filter (· ≠ g i)).filterMap fun x =>
        (List.finRange k).find? fun j => g j == x).Perm ((List.finRange k).filter (· ≠ i)) := by
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun j => ?_
      simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        find?_finRange_fn_eq_some_iff g.injective]
      constructor
      · rintro ⟨x, hne, rfl⟩; intro hji; exact hne (congrArg g hji)
      · intro hji; exact ⟨g j, fun h => hji (g.injective h), rfl⟩
    exact hperm.eq_of_pairwise' hsort1 hsort2
  exact h1.trans (heq ▸ h2)

theorem convexRot_isKynclRealizable (n : ℕ) : IsKynclRealizable (convexRot n) := by
  rw [isKynclRealizable_iff_fast (convexRot_isValid n)]
  constructor
  · intro g
    have hEq := restrictRot_convexRot_equiv g
    have hrm : ∀ v : Fin 4, rotMin (restrictRot (convexRot n) g.toEmbedding v) = rotMin (convexRot 4 v) :=
      fun v => rotMin_eq_of_isCyclicShift (restrictRot_isValid (convexRot_isValid n) g.toEmbedding v).1 (hEq v)
    simp only [isBad4Fast, bit4, hrm]; decide
  · intro g
    have hEq := restrictRot_convexRot_equiv g
    have hvalid := restrictRot_isValid (convexRot_isValid n) g.toEmbedding
    have hiff := subRotIso_badRot5_iff hvalid
    rw [Bool.eq_false_iff]; intro htrue
    rcases hiff.mpr htrue with ⟨f, rev, hrot⟩ | ⟨f, rev, hrot⟩
    · have h5 : SubRotIso (convexRot 5) badRot5A := by
        refine ⟨f, rev, ?_⟩
        cases rev
        · exact (hEq.symm.restrict f).trans hrot
        · exact (hEq.symm.reverse.restrict f).trans hrot
      have hb := (subRotIso_badRot5_iff (convexRot_isValid 5)).mp (Or.inl h5)
      exact Bool.false_ne_true ((by decide : isBad5Fast (convexRot 5) = false).symm.trans hb)
    · have h5 : SubRotIso (convexRot 5) badRot5B := by
        refine ⟨f, rev, ?_⟩
        cases rev
        · exact (hEq.symm.restrict f).trans hrot
        · exact (hEq.symm.reverse.restrict f).trans hrot
      have hb := (subRotIso_badRot5_iff (convexRot_isValid 5)).mp (Or.inr h5)
      exact Bool.false_ne_true ((by decide : isBad5Fast (convexRot 5) = false).symm.trans hb)

/-- Exact crossing characterization of `convexRot n`: `{a, b}` crosses `{c, d}` iff endpoints alternate. -/
theorem rotCross_convexRot_iff {n : ℕ} (e₁ e₂ : Edge n) :
    rotCross (convexRot n) e₁ e₂ ↔ convexCross e₁ e₂ := by
  by_cases hdisj : edgeDisjoint e₁ e₂
  · -- Build the unique strictly increasing 4-tuple g : Fin 4 ↪o Fin n on {e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2}
    let S : Finset (Fin n) := {e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2}
    have hcard : S.card = 4 := by
      have h12 : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2
      have h34 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2
      have ⟨h13, h14, h23, h24⟩ := hdisj
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_pair h34]
    let g : Fin 4 ↪o Fin n := S.orderEmbOfFin hcard
    let iso : Fin 4 ≃o S := S.orderIsoOfFin hcard
    let idx (x : Fin n) (hx : x ∈ S) : Fin 4 := iso.symm ⟨x, hx⟩
    have hg_idx : ∀ x hx, g (idx x hx) = x := fun x hx =>
      congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
    let i1 := idx e₁.1.1 (by simp [S])
    let i2 := idx e₁.1.2 (by simp [S])
    let j1 := idx e₂.1.1 (by simp [S])
    let j2 := idx e₂.1.2 (by simp [S])
    have hi : i1 < i2 := g.lt_iff_lt.mp (by rw [hg_idx, hg_idx]; exact e₁.2)
    have hj : j1 < j2 := g.lt_iff_lt.mp (by rw [hg_idx, hg_idx]; exact e₂.2)
    let u₁ : Edge 4 := ⟨(i1, i2), hi⟩
    let u₂ : Edge 4 := ⟨(j1, j2), hj⟩
    have he1 : mkEdge (g u₁.1.1) (g u₁.1.2) (fun h => ne_of_lt u₁.2 (g.injective h)) = e₁ := by
      apply Subtype.ext; simp only [mkEdge, u₁, g.strictMono u₁.2, ↓reduceDIte]
      exact Prod.ext (hg_idx _ _) (hg_idx _ _)
    have he2 : mkEdge (g u₂.1.1) (g u₂.1.2) (fun h => ne_of_lt u₂.2 (g.injective h)) = e₂ := by
      apply Subtype.ext; simp only [mkEdge, u₂, g.strictMono u₂.2, ↓reduceDIte]
      exact Prod.ext (hg_idx _ _) (hg_idx _ _)
    have hrc := rotCross_of_orderEmb (convexRot_isValid n) g u₁ u₂
    rw [he1, he2] at hrc
    have hEq := restrictRot_convexRot_equiv g
    have hrm : ∀ v : Fin 4, rotMin (restrictRot (convexRot n) g.toEmbedding v) = rotMin (convexRot 4 v) :=
      fun v => rotMin_eq_of_isCyclicShift (restrictRot_isValid (convexRot_isValid n) g.toEmbedding v).1 (hEq v)
    have hq4 : quadCross4Fast (restrictRot (convexRot n) g.toEmbedding) = some ((0, 2), (1, 3)) := by
      simp only [quadCross4Fast, bit4, hrm]; decide
    rw [hrc, hq4]
    have hcc : convexCross e₁ e₂ ↔ convexCross u₁ u₂ := by
      unfold convexCross
      have h1 : e₁.1.1 = g u₁.1.1 := (hg_idx e₁.1.1 (by simp [S])).symm
      have h2 : e₁.1.2 = g u₁.1.2 := (hg_idx e₁.1.2 (by simp [S])).symm
      have h3 : e₂.1.1 = g u₂.1.1 := (hg_idx e₂.1.1 (by simp [S])).symm
      have h4 : e₂.1.2 = g u₂.1.2 := (hg_idx e₂.1.2 (by simp [S])).symm
      rw [h1, h2, h3, h4]
      simp only [g.lt_iff_lt]
    rw [hcc]
    have hdisj_u : u₁.1.1 ≠ u₂.1.1 ∧ u₁.1.1 ≠ u₂.1.2 ∧ u₁.1.2 ≠ u₂.1.1 ∧ u₁.1.2 ≠ u₂.1.2 := by
      have ⟨h13, h14, h23, h24⟩ := hdisj
      have h1 : g u₁.1.1 = e₁.1.1 := hg_idx e₁.1.1 (by simp [S])
      have h2 : g u₁.1.2 = e₁.1.2 := hg_idx e₁.1.2 (by simp [S])
      have h3 : g u₂.1.1 = e₂.1.1 := hg_idx e₂.1.1 (by simp [S])
      have h4 : g u₂.1.2 = e₂.1.2 := hg_idx e₂.1.2 (by simp [S])
      exact ⟨fun h => h13 (h1.symm.trans ((congrArg g h).trans h3)),
             fun h => h14 (h1.symm.trans ((congrArg g h).trans h4)),
             fun h => h23 (h2.symm.trans ((congrArg g h).trans h3)),
             fun h => h24 (h2.symm.trans ((congrArg g h).trans h4))⟩
    have hfin : ∀ a1 a2 b1 b2 : Fin 4, a1 < a2 → b1 < b2 →
        a1 ≠ b1 ∧ a1 ≠ b2 ∧ a2 ≠ b1 ∧ a2 ≠ b2 →
        ((some ((0, 2), (1, 3)) = some ((a1, a2), (b1, b2)) ∨ some ((0, 2), (1, 3)) = some ((b1, b2), (a1, a2))) ↔
         ((a1 < b1 ∧ b1 < a2 ∧ a2 < b2) ∨ (b1 < a1 ∧ a1 < b2 ∧ b2 < a2))) := by
      decide
    exact hfin u₁.1.1 u₁.1.2 u₂.1.1 u₂.1.2 u₁.2 u₂.2 hdisj_u
  · constructor
    · intro hc; exact False.elim (hdisj ((rotCross_isSimpleCrossingRel _).2 e₁ e₂ hc))
    · intro hc; exfalso; apply hdisj
      rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨ne_of_lt h1, ne_of_lt (lt_trans h1 (lt_trans h2 h3)), ne_of_gt h2, ne_of_lt h3⟩
      · exact ⟨ne_of_gt h1, ne_of_lt h2, ne_of_gt (lt_trans h1 (lt_trans h2 h3)), ne_of_gt h3⟩

/-- Every strictly increasing restriction of `twistedRot m` is literally equal to `twistedRot k`! -/
lemma restrictRot_twistedRot_eq {m k : ℕ} (g : Fin k ↪o Fin m) :
    restrictRot (twistedRot m) g.toEmbedding = twistedRot k := by
  funext i
  simp only [restrictRot, twistedRot, List.filterMap_append, List.filterMap_reverse]
  -- Helper: filterMap of ((finRange m).filter P) along g equals (finRange k).filter (P ∘ g)!
  have hfm : ∀ (P : Fin m → Bool),
      (((List.finRange m).filter P).filterMap fun x =>
        (List.finRange k).find? fun j => g j == x) =
      (List.finRange k).filter fun j => P (g j) := by
    intro P
    have hnd1 : (((List.finRange m).filter P).filterMap fun x =>
        (List.finRange k).find? fun j => g j == x).Nodup :=
      ((List.nodup_finRange m).filter P).filterMap fun a b c ha hb => by
        rw [Option.mem_def, find?_finRange_fn_eq_some_iff g.injective] at ha hb; exact ha.symm.trans hb
    have hnd2 := (List.nodup_finRange k).filter (fun j => P (g j))
    have hsort1 : (((List.finRange m).filter P).filterMap fun x =>
        (List.finRange k).find? fun j => g j == x).Pairwise (· ≤ ·) := by
      have hp := (List.pairwise_lt_finRange m).filter P
      have hgen : ∀ l : List (Fin m), l.Pairwise (· < ·) →
          (l.filterMap fun x => (List.finRange k).find? fun j => g j == x).Pairwise (· ≤ ·) := by
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          rcases List.pairwise_cons.mp hl with ⟨hx, hxs⟩
          simp only [List.filterMap_cons]
          cases hfx : (List.finRange k).find? fun j => g j == x with
          | none => exact ih hxs
          | some j =>
            have hj : g j = x := (find?_finRange_fn_eq_some_iff g.injective x j).mp hfx
            rw [List.pairwise_cons]
            refine ⟨fun j' hj' => ?_, ih hxs⟩
            rcases List.mem_filterMap.mp hj' with ⟨y, hy, hfy⟩
            have hy' : g j' = y := (find?_finRange_fn_eq_some_iff g.injective y j').mp hfy
            exact le_of_lt (g.lt_iff_lt.mp (hj.symm ▸ hy'.symm ▸ hx y hy))
      exact hgen _ hp
    have hsort2 : ((List.finRange k).filter (fun j => P (g j))).Pairwise (· ≤ ·) :=
      ((List.pairwise_lt_finRange k).filter _).imp le_of_lt
    have hperm : (((List.finRange m).filter P).filterMap fun x =>
        (List.finRange k).find? fun j => g j == x).Perm ((List.finRange k).filter (fun j => P (g j))) := by
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun j => ?_
      simp only [List.mem_filterMap, List.mem_filter, List.mem_finRange, true_and,
        find?_finRange_fn_eq_some_iff g.injective]
      exact ⟨fun ⟨x, hPx, hgx⟩ => hgx ▸ hPx, fun hPg => ⟨g j, hPg, rfl⟩⟩
    exact hperm.eq_of_pairwise' hsort1 hsort2
  change ((List.filterMap (fun x => (List.finRange k).find? fun j => g j == x)
      ((List.finRange m).filter fun x => decide (g i < x))).reverse ++
      List.filterMap (fun x => (List.finRange k).find? fun j => g j == x)
      ((List.finRange m).filter fun x => decide (x < g i))) = _
  rw [hfm (fun x => decide (g i < x)), hfm (fun x => decide (x < g i))]
  congr 2 <;> congr 1 <;> funext j <;> simp [g.lt_iff_lt]

lemma twistedRot_isValid (m : ℕ) : IsValidRotSys (twistedRot m) := by
  intro i
  refine ⟨?_, ?_⟩
  · rw [twistedRot, List.nodup_append]
    refine ⟨List.nodup_reverse.mpr ((List.nodup_finRange m).filter _),
      (List.nodup_finRange m).filter _, fun a ha b hb hab => ?_⟩
    subst hab
    simp only [List.mem_reverse, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    exact lt_asymm ha hb
  · intro u
    simp only [twistedRot, List.mem_append, List.mem_reverse, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (ne_iff_lt_or_gt.mp h).symm⟩

theorem twistedRot_isKynclRealizable (m : ℕ) : IsKynclRealizable (twistedRot m) := by
  rw [isKynclRealizable_iff_fast (twistedRot_isValid m)]
  constructor
  · intro g; rw [restrictRot_twistedRot_eq g]; decide
  · intro g; rw [restrictRot_twistedRot_eq g]; decide

/-- Exact crossing characterization of `twistedRot m`: `{a, b}` crosses `{c, d}` iff nested. -/
theorem rotCross_twistedRot_iff {m : ℕ} (e₁ e₂ : Edge m) :
    rotCross (twistedRot m) e₁ e₂ ↔ twistedCross e₁ e₂ := by
  by_cases hdisj : edgeDisjoint e₁ e₂
  · let S : Finset (Fin m) := {e₁.1.1, e₁.1.2, e₂.1.1, e₂.1.2}
    have hcard : S.card = 4 := by
      have h12 : e₁.1.1 ≠ e₁.1.2 := ne_of_lt e₁.2
      have h34 : e₂.1.1 ≠ e₂.1.2 := ne_of_lt e₂.2
      have ⟨h13, h14, h23, h24⟩ := hdisj
      rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
          Finset.card_insert_of_notMem (by simp [h23, h24]),
          Finset.card_pair h34]
    let g : Fin 4 ↪o Fin m := S.orderEmbOfFin hcard
    let iso : Fin 4 ≃o S := S.orderIsoOfFin hcard
    let idx (x : Fin m) (hx : x ∈ S) : Fin 4 := iso.symm ⟨x, hx⟩
    have hg_idx : ∀ x hx, g (idx x hx) = x := fun x hx =>
      congrArg Subtype.val (iso.apply_symm_apply ⟨x, hx⟩)
    let u₁ : Edge 4 := ⟨(idx e₁.1.1 (by simp [S]), idx e₁.1.2 (by simp [S])),
      g.lt_iff_lt.mp (by rw [hg_idx, hg_idx]; exact e₁.2)⟩
    let u₂ : Edge 4 := ⟨(idx e₂.1.1 (by simp [S]), idx e₂.1.2 (by simp [S])),
      g.lt_iff_lt.mp (by rw [hg_idx, hg_idx]; exact e₂.2)⟩
    have he1 : mkEdge (g u₁.1.1) (g u₁.1.2) (fun h => ne_of_lt u₁.2 (g.injective h)) = e₁ := by
      apply Subtype.ext; simp only [mkEdge, u₁, g.strictMono u₁.2, ↓reduceDIte]
      exact Prod.ext (hg_idx _ _) (hg_idx _ _)
    have he2 : mkEdge (g u₂.1.1) (g u₂.1.2) (fun h => ne_of_lt u₂.2 (g.injective h)) = e₂ := by
      apply Subtype.ext; simp only [mkEdge, u₂, g.strictMono u₂.2, ↓reduceDIte]
      exact Prod.ext (hg_idx _ _) (hg_idx _ _)
    have hrc := rotCross_of_orderEmb (twistedRot_isValid m) g u₁ u₂
    rw [he1, he2, restrictRot_twistedRot_eq g] at hrc
    have hq4 : quadCross4Fast (twistedRot 4) = some ((0, 3), (1, 2)) := by decide
    rw [hrc, hq4]
    have htc : twistedCross e₁ e₂ ↔ twistedCross u₁ u₂ := by
      unfold twistedCross
      have h1 : e₁.1.1 = g u₁.1.1 := (hg_idx e₁.1.1 (by simp [S])).symm
      have h2 : e₁.1.2 = g u₁.1.2 := (hg_idx e₁.1.2 (by simp [S])).symm
      have h3 : e₂.1.1 = g u₂.1.1 := (hg_idx e₂.1.1 (by simp [S])).symm
      have h4 : e₂.1.2 = g u₂.1.2 := (hg_idx e₂.1.2 (by simp [S])).symm
      rw [h1, h2, h3, h4]
      simp only [g.lt_iff_lt]
    rw [htc]
    have hdisj_u : u₁.1.1 ≠ u₂.1.1 ∧ u₁.1.1 ≠ u₂.1.2 ∧ u₁.1.2 ≠ u₂.1.1 ∧ u₁.1.2 ≠ u₂.1.2 := by
      have ⟨h13, h14, h23, h24⟩ := hdisj
      have h1 : g u₁.1.1 = e₁.1.1 := hg_idx e₁.1.1 (by simp [S])
      have h2 : g u₁.1.2 = e₁.1.2 := hg_idx e₁.1.2 (by simp [S])
      have h3 : g u₂.1.1 = e₂.1.1 := hg_idx e₂.1.1 (by simp [S])
      have h4 : g u₂.1.2 = e₂.1.2 := hg_idx e₂.1.2 (by simp [S])
      exact ⟨fun h => h13 (h1.symm.trans ((congrArg g h).trans h3)),
             fun h => h14 (h1.symm.trans ((congrArg g h).trans h4)),
             fun h => h23 (h2.symm.trans ((congrArg g h).trans h3)),
             fun h => h24 (h2.symm.trans ((congrArg g h).trans h4))⟩
    have hfin : ∀ a1 a2 b1 b2 : Fin 4, a1 < a2 → b1 < b2 →
        a1 ≠ b1 ∧ a1 ≠ b2 ∧ a2 ≠ b1 ∧ a2 ≠ b2 →
        ((some (((0 : Fin 4), (3 : Fin 4)), ((1 : Fin 4), (2 : Fin 4))) = some ((a1, a2), (b1, b2)) ∨
          some (((0 : Fin 4), (3 : Fin 4)), ((1 : Fin 4), (2 : Fin 4))) = some ((b1, b2), (a1, a2))) ↔
         ((a1 < b1 ∧ b2 < a2) ∨ (b1 < a1 ∧ a2 < b2))) := by
      intro a1 a2 b1 b2; fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> decide
    exact hfin u₁.1.1 u₁.1.2 u₂.1.1 u₂.1.2 u₁.2 u₂.2 hdisj_u
  · constructor
    · intro hc; exact False.elim (hdisj ((rotCross_isSimpleCrossingRel _).2 e₁ e₂ hc))
    · intro hc; exfalso; apply hdisj
      rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨ne_of_lt h1, ne_of_lt (lt_trans h1 e₂.2), ne_of_gt (lt_trans e₂.2 h2), ne_of_gt h2⟩
      · exact ⟨ne_of_gt h1, ne_of_lt (lt_trans e₁.2 h2), ne_of_gt (lt_trans h1 e₁.2), ne_of_lt h2⟩

/-! ### Universal Realizability and Exact Crossings of `joinRot` (Section 4) -/

section JoinRotTheory

lemma predOfSuccAbove_eq_some_iff {m : ℕ} (p : Fin (m + 1)) (x : Fin (m + 1)) (i : Fin m) :
    predOfSuccAbove p x = some i ↔ p.succAbove i = x := by
  unfold predOfSuccAbove
  exact find?_finRange_eq_some_iff p.succAboveEmb x i

lemma predOfSuccAbove_self {m : ℕ} (p : Fin (m + 1)) : predOfSuccAbove p p = none := by
  unfold predOfSuccAbove
  rw [find?_finRange_fn_eq_none_iff]
  intro i; exact p.succAbove_ne i

lemma predOfSuccAbove_succAbove {m : ℕ} (p : Fin (m + 1)) (i : Fin m) :
    predOfSuccAbove p (p.succAbove i) = some i :=
  (predOfSuccAbove_eq_some_iff p _ i).mpr rfl

/-- Left vertices `Fin m₁` embedded in `Fin (m₁ + m₂)`. -/
def joinLeftEmb (m₁ m₂ : ℕ) : Fin m₁ ↪ Fin (m₁ + m₂) :=
  ⟨Fin.castAdd m₂, Fin.castAdd_injective m₁ m₂⟩

/-- Right vertices `Fin m₂` embedded in `Fin (m₁ + m₂)`. -/
def joinRightEmb (m₁ m₂ : ℕ) : Fin m₂ ↪ Fin (m₁ + m₂) :=
  ⟨Fin.natAdd m₁, Fin.natAdd_injective m₂ m₁⟩

/-- Swap bijection `Fin (m₁ + m₂) ≃ Fin (m₂ + m₁)` exchanging left and right halves. -/
def swapSumEquiv (m₁ m₂ : ℕ) : Fin (m₁ + m₂) ≃ Fin (m₂ + m₁) :=
  finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin m₁) (Fin m₂)).trans finSumFinEquiv)

lemma joinRot_isValid {m₁ m₂ : ℕ} {R₁ : RotSys (m₁ + 1)} {p : Fin (m₁ + 1)}
    {R₂ : RotSys (m₂ + 1)} {q : Fin (m₂ + 1)}
    (h₁ : IsValidRotSys R₁) (h₂ : IsValidRotSys R₂) :
    IsValidRotSys (joinRot R₁ p R₂ q) := by
  intro v
  have hrow_valid : ∀ {a b : ℕ} (Ra : RotSys (a + 1)) (pa : Fin (a + 1))
      (Rb : RotSys (b + 1)) (qb : Fin (b + 1)),
      IsValidRotSys Ra → IsValidRotSys Rb →
      ∀ (u : Fin a),
        let qbRow : List (Fin b) := (Rb qb).filterMap (predOfSuccAbove qb)
        qbRow.Nodup ∧ (∀ w : Fin b, w ∈ qbRow) := by
    intro a b _ _ Rb qb _ hRb _
    refine ⟨(hRb qb).1.filterMap fun x y c hx hy => by
      rw [Option.mem_def, predOfSuccAbove_eq_some_iff] at hx hy; exact hx.symm.trans hy, fun w => ?_⟩
    rw [List.mem_filterMap]
    exact ⟨qb.succAbove w, (hRb qb).2 _ |>.mpr (qb.succAbove_ne w), predOfSuccAbove_succAbove qb w⟩
  unfold joinRot
  by_cases hv : v.val < m₁
  · simp only [hv, ↓reduceDIte]
    let u : Fin m₁ := ⟨v.val, hv⟩
    let qRow : List (Fin (m₁ + m₂)) :=
      ((R₂ q).filterMap (predOfSuccAbove q)).map (Fin.natAdd m₁)
    have hqRow_nd : qRow.Nodup :=
      ((hrow_valid R₁ p R₂ q h₁ h₂ u).1).map (Fin.natAdd_injective m₂ m₁)
    have hqRow_mem : ∀ z : Fin (m₁ + m₂), z ∈ qRow ↔ ¬ z.val < m₁ := by
      intro z
      simp only [qRow, List.mem_map]
      constructor
      · rintro ⟨w, _, rfl⟩; simp
      · intro hnot
        refine ⟨⟨z.val - m₁, by omega⟩, (hrow_valid R₁ p R₂ q h₁ h₂ u).2 _, ?_⟩
        apply Fin.ext; simp; omega
    have hpieces_nd : ∀ x ∈ R₁ (p.succAbove u),
        (if x == p then qRow else ((predOfSuccAbove p x).map (Fin.castAdd m₂)).toList).Nodup := by
      intro x _
      split_ifs
      · exact hqRow_nd
      · cases predOfSuccAbove p x <;> simp
    have hdisj : (R₁ (p.succAbove u)).Pairwise fun x y =>
        List.Disjoint
          (if x == p then qRow else ((predOfSuccAbove p x).map (Fin.castAdd m₂)).toList)
          (if y == p then qRow else ((predOfSuccAbove p y).map (Fin.castAdd m₂)).toList) := by
      refine (h₁ (p.succAbove u)).1.imp ?_
      intro x y hxy z hz1 hz2
      by_cases hxp : x = p
      · have hyp : y ≠ p := fun h => hxy (hxp.trans h.symm)
        simp only [hxp, beq_self_eq_true, ↓reduceIte] at hz1
        simp only [beq_iff_eq, hyp, ↓reduceIte] at hz2
        have h1 : ¬ z.val < m₁ := (hqRow_mem z).mp hz1
        cases hpy : predOfSuccAbove p y with
        | none => simp [hpy] at hz2
        | some u' =>
          simp only [hpy, Option.map_some, Option.toList_some, List.mem_singleton] at hz2
          subst hz2; exact h1 u'.isLt
      · by_cases hyp : y = p
        · simp only [beq_iff_eq, hxp, ↓reduceIte] at hz1
          simp only [hyp, beq_self_eq_true, ↓reduceIte] at hz2
          have h2 : ¬ z.val < m₁ := (hqRow_mem z).mp hz2
          cases hpx : predOfSuccAbove p x with
          | none => simp [hpx] at hz1
          | some u' =>
            simp only [hpx, Option.map_some, Option.toList_some, List.mem_singleton] at hz1
            subst hz1; exact h2 u'.isLt
        · simp only [beq_iff_eq, hxp, hyp, ↓reduceIte] at hz1 hz2
          cases hpx : predOfSuccAbove p x with
          | none => simp [hpx] at hz1
          | some u₁ =>
            cases hpy : predOfSuccAbove p y with
            | none => simp [hpy] at hz2
            | some u₂ =>
              simp only [hpx, hpy, Option.map_some, Option.toList_some, List.mem_singleton] at hz1 hz2
              have hu12 : u₁ = u₂ := Fin.castAdd_injective m₁ m₂ (hz1.symm.trans hz2)
              have hx1 := (predOfSuccAbove_eq_some_iff p x u₁).mp hpx
              have hy2 := (predOfSuccAbove_eq_some_iff p y u₂).mp hpy
              exact hxy (hx1.symm.trans ((congrArg p.succAbove hu12).trans hy2))
    refine ⟨List.nodup_flatMap.mpr ⟨hpieces_nd, hdisj⟩, fun z => ?_⟩
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨x, hx, hzx⟩
      by_cases hxp : x = p
      · simp only [hxp, beq_self_eq_true, ↓reduceIte] at hzx
        intro hzv; exact (hqRow_mem z).mp hzx (hzv ▸ hv)
      · simp only [beq_iff_eq, hxp, ↓reduceIte] at hzx
        cases hpx : predOfSuccAbove p x with
        | none => simp [hpx] at hzx
        | some u' =>
          simp only [hpx, Option.map_some, Option.toList_some, List.mem_singleton] at hzx
          intro hzv
          have hu' : u' = u := Fin.ext (by have := congrArg Fin.val (hzx.symm.trans hzv); simpa [u] using this)
          have hxeq : x = p.succAbove u := ((predOfSuccAbove_eq_some_iff p x u').mp hpx).symm.trans (congrArg p.succAbove hu')
          exact ((h₁ (p.succAbove u)).2 x).mp hx hxeq
    · intro hzv
      by_cases hz : z.val < m₁
      · let u' : Fin m₁ := ⟨z.val, hz⟩
        have hu'ne : u' ≠ u := fun h => hzv (Fin.ext (by have := congrArg Fin.val h; simpa [u', u] using this))
        refine ⟨p.succAbove u', ((h₁ (p.succAbove u)).2 _).mpr (fun h => hu'ne (p.succAbove_right_injective h)), ?_⟩
        simp only [beq_iff_eq, p.succAbove_ne u', ↓reduceIte, predOfSuccAbove_succAbove,
          Option.map_some, Option.toList_some, List.mem_singleton]
        exact Fin.ext rfl
      · refine ⟨p, ((h₁ (p.succAbove u)).2 p).mpr (p.succAbove_ne u).symm, ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (hqRow_mem z).mpr hz
  · simp only [hv, ↓reduceDIte]
    let w : Fin m₂ := ⟨v.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hv) v.isLt⟩
    let pRow : List (Fin (m₁ + m₂)) :=
      ((R₁ p).filterMap (predOfSuccAbove p)).map (Fin.castAdd m₂)
    have hpRow_nd : pRow.Nodup :=
      ((hrow_valid R₂ q R₁ p h₂ h₁ w).1).map (Fin.castAdd_injective m₁ m₂)
    have hpRow_mem : ∀ z : Fin (m₁ + m₂), z ∈ pRow ↔ z.val < m₁ := by
      intro z
      simp only [pRow, List.mem_map]
      constructor
      · rintro ⟨u, _, rfl⟩; exact u.isLt
      · intro hlt
        refine ⟨⟨z.val, hlt⟩, (hrow_valid R₂ q R₁ p h₂ h₁ w).2 _, Fin.ext rfl⟩
    have hpieces_nd : ∀ y ∈ R₂ (q.succAbove w),
        (if y == q then pRow else ((predOfSuccAbove q y).map (Fin.natAdd m₁)).toList).Nodup := by
      intro y _
      split_ifs
      · exact hpRow_nd
      · cases predOfSuccAbove q y <;> simp
    have hdisj : (R₂ (q.succAbove w)).Pairwise fun x y =>
        List.Disjoint
          (if x == q then pRow else ((predOfSuccAbove q x).map (Fin.natAdd m₁)).toList)
          (if y == q then pRow else ((predOfSuccAbove q y).map (Fin.natAdd m₁)).toList) := by
      refine (h₂ (q.succAbove w)).1.imp ?_
      intro x y hxy z hz1 hz2
      by_cases hxq : x = q
      · have hyq : y ≠ q := fun h => hxy (hxq.trans h.symm)
        simp only [hxq, beq_self_eq_true, ↓reduceIte] at hz1
        simp only [beq_iff_eq, hyq, ↓reduceIte] at hz2
        have h1 : z.val < m₁ := (hpRow_mem z).mp hz1
        cases hqy : predOfSuccAbove q y with
        | none => simp [hqy] at hz2
        | some w' =>
          simp only [hqy, Option.map_some, Option.toList_some, List.mem_singleton] at hz2
          subst hz2; simp at h1
      · by_cases hyq : y = q
        · simp only [beq_iff_eq, hxq, ↓reduceIte] at hz1
          simp only [hyq, beq_self_eq_true, ↓reduceIte] at hz2
          have h2 : z.val < m₁ := (hpRow_mem z).mp hz2
          cases hqx : predOfSuccAbove q x with
          | none => simp [hqx] at hz1
          | some w' =>
            simp only [hqx, Option.map_some, Option.toList_some, List.mem_singleton] at hz1
            subst hz1; simp at h2
        · simp only [beq_iff_eq, hxq, hyq, ↓reduceIte] at hz1 hz2
          cases hqx : predOfSuccAbove q x with
          | none => simp [hqx] at hz1
          | some w₁ =>
            cases hqy : predOfSuccAbove q y with
            | none => simp [hqy] at hz2
            | some w₂ =>
              simp only [hqx, hqy, Option.map_some, Option.toList_some, List.mem_singleton] at hz1 hz2
              have hw12 : w₁ = w₂ := Fin.natAdd_injective m₂ m₁ (hz1.symm.trans hz2)
              have hx1 := (predOfSuccAbove_eq_some_iff q x w₁).mp hqx
              have hy2 := (predOfSuccAbove_eq_some_iff q y w₂).mp hqy
              exact hxy (hx1.symm.trans ((congrArg q.succAbove hw12).trans hy2))
    refine ⟨List.nodup_flatMap.mpr ⟨hpieces_nd, hdisj⟩, fun z => ?_⟩
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨y, hy, hzy⟩
      by_cases hyq : y = q
      · simp only [hyq, beq_self_eq_true, ↓reduceIte] at hzy
        intro hzv; exact hv (hzv ▸ (hpRow_mem z).mp hzy)
      · simp only [beq_iff_eq, hyq, ↓reduceIte] at hzy
        cases hqy : predOfSuccAbove q y with
        | none => simp [hqy] at hzy
        | some w' =>
          simp only [hqy, Option.map_some, Option.toList_some, List.mem_singleton] at hzy
          intro hzv
          have hw' : w' = w := Fin.ext (by have := congrArg Fin.val (hzy.symm.trans hzv); simp [w] at this ⊢; omega)
          have hyeq : y = q.succAbove w := ((predOfSuccAbove_eq_some_iff q y w').mp hqy).symm.trans (congrArg q.succAbove hw')
          exact ((h₂ (q.succAbove w)).2 y).mp hy hyeq
    · intro hzv
      by_cases hz : z.val < m₁
      · refine ⟨q, ((h₂ (q.succAbove w)).2 q).mpr (q.succAbove_ne w).symm, ?_⟩
        simp only [beq_self_eq_true, ↓reduceIte]
        exact (hpRow_mem z).mpr hz
      · let w' : Fin m₂ := ⟨z.val - m₁, by omega⟩
        have hw'ne : w' ≠ w := fun h => hzv (Fin.ext (by have := congrArg Fin.val h; dsimp [w', w] at this; omega))
        refine ⟨q.succAbove w', ((h₂ (q.succAbove w)).2 _).mpr (fun h => hw'ne (q.succAbove_right_injective h)), ?_⟩
        simp only [beq_iff_eq, q.succAbove_ne w', ↓reduceIte, predOfSuccAbove_succAbove,
          Option.map_some, Option.toList_some, List.mem_singleton]
        apply Fin.ext; simp [w']; omega

/-- Symmetry of `joinRot`: swapping `(R₁, p)` and `(R₂, q)` is literally `restrictRot` by `swapSumEquiv`. -/
lemma joinRot_swap {m₁ m₂ : ℕ} (R₁ : RotSys (m₁ + 1)) (p : Fin (m₁ + 1))
    (R₂ : RotSys (m₂ + 1)) (q : Fin (m₂ + 1)) :
    restrictRot (joinRot R₁ p R₂ q) (swapSumEquiv m₂ m₁).toEmbedding = joinRot R₂ q R₁ p := by
  have hswap_left : ∀ u : Fin m₂, swapSumEquiv m₂ m₁ (Fin.castAdd m₁ u) = Fin.natAdd m₁ u := by
    intro u; simp [swapSumEquiv, finSumFinEquiv]
  have hswap_right : ∀ w : Fin m₁, swapSumEquiv m₂ m₁ (Fin.natAdd m₂ w) = Fin.castAdd m₂ w := by
    intro w; simp [swapSumEquiv, finSumFinEquiv]
  have hfind_cast : ∀ w : Fin m₁,
      ((List.finRange (m₂ + m₁)).find? fun j => swapSumEquiv m₂ m₁ j == Fin.castAdd m₂ w) =
      some (Fin.natAdd m₂ w) := fun w =>
    (find?_finRange_eq_some_iff (swapSumEquiv m₂ m₁).toEmbedding _ _).mpr (hswap_right w)
  have hfind_nat : ∀ u : Fin m₂,
      ((List.finRange (m₂ + m₁)).find? fun j => swapSumEquiv m₂ m₁ j == Fin.natAdd m₁ u) =
      some (Fin.castAdd m₁ u) := fun u =>
    (find?_finRange_eq_some_iff (swapSumEquiv m₂ m₁).toEmbedding _ _).mpr (hswap_left u)
  have hmap_fm : ∀ {α β : Type} (l : List α) (f : α → Option β) (g : α → β),
      (∀ x, f x = some (g x)) → l.filterMap f = l.map g := fun l f g h => by
    induction l with | nil => rfl | cons a as ih => simp [h a, ih]
  funext v
  simp only [restrictRot, joinRot]
  by_cases hv : v.val < m₂
  · let u : Fin m₂ := ⟨v.val, hv⟩
    have hv_eq : v = Fin.castAdd m₁ u := Fin.ext rfl
    have hsw : swapSumEquiv m₂ m₁ v = Fin.natAdd m₁ u := by rw [hv_eq, hswap_left]
    have hnot : ¬ (swapSumEquiv m₂ m₁ v).val < m₁ := by rw [hsw]; simp
    have hu_eq : (⟨(swapSumEquiv m₂ m₁ v).val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (swapSumEquiv m₂ m₁ v).isLt⟩ : Fin m₂) = u := by
      apply Fin.ext; simp [hsw]
    simp only [Equiv.toEmbedding_apply, hv, hnot, ↓reduceDIte, hu_eq, List.filterMap_flatMap]
    congr 1; funext y
    by_cases hyq : y = q
    · simp only [hyq, beq_self_eq_true, ↓reduceIte, List.filterMap_map]
      exact hmap_fm _ _ (Fin.natAdd m₂) hfind_cast
    · simp only [beq_iff_eq, hyq, ↓reduceIte]
      cases predOfSuccAbove q y with
      | none => simp
      | some w' => simp [hfind_nat]
  · let w : Fin m₁ := ⟨v.val - m₂, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hv) v.isLt⟩
    have hv_eq : v = Fin.natAdd m₂ w := by apply Fin.ext; simp [w]; omega
    have hsw : swapSumEquiv m₂ m₁ v = Fin.castAdd m₂ w := by rw [hv_eq, hswap_right]
    have hlt : (swapSumEquiv m₂ m₁ v).val < m₁ := by rw [hsw]; exact w.isLt
    have hw_eq : (⟨(swapSumEquiv m₂ m₁ v).val, hlt⟩ : Fin m₁) = w := by apply Fin.ext; simp [hsw]
    simp only [Equiv.toEmbedding_apply, hv, hlt, ↓reduceDIte, hw_eq, List.filterMap_flatMap]
    congr 1; funext x
    by_cases hxp : x = p
    · simp only [hxp, beq_self_eq_true, ↓reduceIte, List.filterMap_map]
      exact hmap_fm _ _ (Fin.castAdd m₁) hfind_nat
    · simp only [beq_iff_eq, hxp, ↓reduceIte]
      cases predOfSuccAbove p x with
      | none => simp
      | some u' => simp [hfind_cast]

/-- Restriction of `joinRot R₁ p R₂ q` to vertices exclusively on the left side (`Fin m₁`)
equals the corresponding restriction of `R₁`! -/
lemma restrictRot_joinRot_left {m₁ m₂ k : ℕ} (R₁ : RotSys (m₁ + 1)) (p : Fin (m₁ + 1))
    (R₂ : RotSys (m₂ + 1)) (q : Fin (m₂ + 1)) (f : Fin k ↪ Fin m₁) :
    restrictRot (joinRot R₁ p R₂ q) (f.trans (joinLeftEmb m₁ m₂)) =
    restrictRot R₁ (f.trans p.succAboveEmb) := by
  funext i
  have hlt : (Fin.castAdd m₂ (f i)).val < m₁ := (f i).isLt
  have hfi : (⟨(Fin.castAdd m₂ (f i)).val, hlt⟩ : Fin m₁) = f i := Fin.ext rfl
  simp only [restrictRot, Function.Embedding.trans_apply, joinLeftEmb, Function.Embedding.coeFn_mk,
    joinRot, hlt, ↓reduceDIte, hfi, List.filterMap_flatMap]
  -- Simplify each piece inside flatMap: p gives qRow (all ≥ m₁, filtered to []), x ≠ p gives [castAdd u']!
  have hpiece : ∀ x : Fin (m₁ + 1),
      ((if x == p then ((R₂ q).filterMap (predOfSuccAbove q)).map (Fin.natAdd m₁)
        else ((predOfSuccAbove p x).map (Fin.castAdd m₂)).toList).filterMap fun z =>
          (List.finRange k).find? fun j => Fin.castAdd m₂ (f j) == z) =
      (((List.finRange k).find? fun j => p.succAbove (f j) == x)).toList := by
    intro x
    by_cases hxp : x = p
    · simp only [hxp, beq_self_eq_true, ↓reduceIte, List.filterMap_map]
      have hnone1 : ∀ w : Fin m₂,
          ((List.finRange k).find? fun j => Fin.castAdd m₂ (f j) == Fin.natAdd m₁ w) = none := fun w => by
        rw [find?_finRange_fn_eq_none_iff]
        intro j h; have hv := congrArg Fin.val h; simp at hv; omega
      have hnone2 : ((List.finRange k).find? fun j => p.succAbove (f j) == p) = none := by
        rw [find?_finRange_fn_eq_none_iff]
        intro j; exact p.succAbove_ne (f j)
      rw [hnone2]
      have hfilt_nil : ∀ l : List (Fin m₂),
          (l.filterMap fun w => (List.finRange k).find? fun j => Fin.castAdd m₂ (f j) == Fin.natAdd m₁ w) = [] := by
        intro l; induction l with | nil => rfl | cons w ws ih => simp [hnone1 w, ih]
      exact hfilt_nil _
    · simp only [beq_iff_eq, hxp, ↓reduceIte]
      have hpred : ∃ u' : Fin m₁, p.succAbove u' = x := by
        have hxne : x ≠ p := hxp
        cases h : predOfSuccAbove p x with
        | none =>
          exfalso
          -- Every x ≠ p is in the image of p.succAbove!
          obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq hxne
          exact (find?_finRange_eq_none_iff p.succAboveEmb x).mp h u' hu'
        | some u' => exact ⟨u', (predOfSuccAbove_eq_some_iff p x u').mp h⟩
      obtain ⟨u', rfl⟩ := hpred
      simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
        List.filterMap_cons, List.filterMap_nil]
      have heq_find : ((List.finRange k).find? fun j => Fin.castAdd m₂ (f j) == Fin.castAdd m₂ u') =
          ((List.finRange k).find? fun j => p.succAbove (f j) == p.succAbove u') := by
        congr 1; funext j; simp [Fin.castAdd_injective m₁ m₂ |>.eq_iff, p.succAbove_right_injective.eq_iff]
      rw [heq_find]
      cases ((List.finRange k).find? fun j => p.succAbove (f j) == p.succAbove u') <;> rfl
  have hflat : ∀ (l : List (Fin (m₁ + 1))) (g : Fin (m₁ + 1) → Option (Fin k)),
      l.flatMap (fun x => (g x).toList) = l.filterMap g := by
    intro l g; induction l with
    | nil => rfl
    | cons x xs ih => cases hgx : g x <;> simp [hgx, ih]
  rw [show (fun x => List.filterMap (fun z => (List.finRange k).find? fun j => Fin.castAdd m₂ (f j) == z)
        (if x == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
         else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p x)))) =
      (fun x => ((List.finRange k).find? fun j => p.succAbove (f j) == x).toList) from funext hpiece]
  exact hflat _ _

/-- For valid `R₁` and `R₂`, the restriction of `joinRot R₁ p R₂ q` to `k` left vertices + 1 right vertex `w`
equals the restriction of `R₁` to those `k` vertices + `p`! -/
lemma restrictRot_joinRot_left_plus_one {m₁ m₂ k : ℕ}
    {R₁ : RotSys (m₁ + 1)} {p : Fin (m₁ + 1)}
    {R₂ : RotSys (m₂ + 1)} {q : Fin (m₂ + 1)}
    (h₁ : IsValidRotSys R₁) (h₂ : IsValidRotSys R₂)
    (fL : Fin k ↪ Fin m₁) (w : Fin m₂) :
    let gJoin : Fin (k + 1) ↪ Fin (m₁ + m₂) :=
      ⟨fun i => if hi : i.val < k then Fin.castAdd m₂ (fL ⟨i.val, hi⟩) else Fin.natAdd m₁ w, by
        intro a b hab
        by_cases ha : a.val < k <;> by_cases hb : b.val < k
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact Fin.ext (by have := congrArg Fin.val (fL.injective (Fin.castAdd_injective m₁ m₂ hab)); simpa using this)
        · simp only [ha, hb, ↓reduceDIte] at hab
          have hv := congrArg Fin.val hab; simp at hv; omega
        · simp only [ha, hb, ↓reduceDIte] at hab
          have hv := congrArg Fin.val hab; simp at hv; omega
        · exact Fin.ext (by omega)⟩
    let gR1 : Fin (k + 1) ↪ Fin (m₁ + 1) :=
      ⟨fun i => if hi : i.val < k then p.succAbove (fL ⟨i.val, hi⟩) else p, by
        intro a b hab
        by_cases ha : a.val < k <;> by_cases hb : b.val < k
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact Fin.ext (by have := congrArg Fin.val (fL.injective (p.succAbove_right_injective hab)); simpa using this)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact False.elim (p.succAbove_ne _ hab)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact False.elim (p.succAbove_ne _ hab.symm)
        · exact Fin.ext (by omega)⟩
    restrictRot (joinRot R₁ p R₂ q) gJoin = restrictRot R₁ gR1 := by
  intro gJoin gR1
  have hflat : ∀ (l : List (Fin (m₁ + 1))) (g : Fin (m₁ + 1) → Option (Fin (k + 1))),
      l.flatMap (fun x => (g x).toList) = l.filterMap g := by
    intro l g; induction l with
    | nil => rfl
    | cons x xs ih => cases hgx : g x <;> simp [hgx, ih]
  funext i
  by_cases hi : i.val < k
  · -- Left vertex i < k: in R₁ (p.succAbove (fL i)), replacing p by qRow filters to [k] (via w ∈ qRow)!
    have hgi : gJoin i = Fin.castAdd m₂ (fL ⟨i.val, hi⟩) := by simp [gJoin, hi]
    have hlt : (gJoin i).val < m₁ := by rw [hgi]; exact (fL ⟨i.val, hi⟩).isLt
    have hsub : (⟨(gJoin i).val, hlt⟩ : Fin m₁) = fL ⟨i.val, hi⟩ := by apply Fin.ext; simp [hgi]
    have hgr : gR1 i = p.succAbove (fL ⟨i.val, hi⟩) := by simp [gR1, hi]
    simp only [restrictRot, joinRot, hlt, ↓reduceDIte, hsub, hgr, List.filterMap_flatMap]
    have hpiece : ∀ x : Fin (m₁ + 1),
        ((if x == p then ((R₂ q).filterMap (predOfSuccAbove q)).map (Fin.natAdd m₁)
          else ((predOfSuccAbove p x).map (Fin.castAdd m₂)).toList).filterMap fun z =>
            (List.finRange (k + 1)).find? fun j => gJoin j == z) =
        ((List.finRange (k + 1)).find? fun j => gR1 j == x).toList := by
      intro x
      by_cases hxp : x = p
      · simp only [hxp, beq_self_eq_true, ↓reduceIte, List.filterMap_map]
        have hk_find : ((List.finRange (k + 1)).find? fun j => gR1 j == p) = some ⟨k, by omega⟩ :=
          (find?_finRange_eq_some_iff gR1 p ⟨k, by omega⟩).mpr (by simp [gR1])
        rw [hk_find]
        -- In qRow, w appears EXACTLY ONCE (by Nodup + validity of R₂), mapping to some ⟨k, _⟩, all other w' ≠ w give none!
        have hw_find : ∀ w' : Fin m₂,
            ((List.finRange (k + 1)).find? fun j => gJoin j == Fin.natAdd m₁ w') =
            if w' = w then some ⟨k, by omega⟩ else none := by
          intro w'
          by_cases hww : w' = w
          · subst hww; rw [if_pos rfl]
            exact (find?_finRange_eq_some_iff gJoin _ ⟨k, by omega⟩).mpr (by simp [gJoin])
          · rw [if_neg hww, find?_finRange_eq_none_iff gJoin]
            intro j hj
            by_cases hjlt : j.val < k
            · simp only [gJoin, Function.Embedding.coeFn_mk, hjlt, ↓reduceDIte] at hj
              have hv := congrArg Fin.val hj; simp at hv; omega
            · simp only [gJoin, Function.Embedding.coeFn_mk, hjlt, ↓reduceDIte] at hj
              exact hww (Fin.natAdd_injective m₂ m₁ hj.symm)
        have hq_nd : ((R₂ q).filterMap (predOfSuccAbove q)).Nodup :=
          (h₂ q).1.filterMap fun a b c ha hb => by
            rw [Option.mem_def, predOfSuccAbove_eq_some_iff] at ha hb; exact ha.symm.trans hb
        have hq_mem : w ∈ (R₂ q).filterMap (predOfSuccAbove q) :=
          List.mem_filterMap.mpr ⟨q.succAbove w, ((h₂ q).2 _).mpr (q.succAbove_ne w), predOfSuccAbove_succAbove q w⟩
        have hfm_sing : ∀ (l : List (Fin m₂)), l.Nodup → w ∈ l →
            (l.filterMap fun w' => if w' = w then some (⟨k, by omega⟩ : Fin (k + 1)) else none) = [⟨k, by omega⟩] := by
          intro l hnd hm
          induction l with
          | nil => simp at hm
          | cons a as ih =>
            rcases List.nodup_cons.mp hnd with ⟨ha_not, has⟩
            simp only [List.filterMap_cons]
            by_cases haw : a = w
            · subst haw
              simp only [↓reduceIte, List.cons.injEq, true_and]
              have hnil : ∀ bs : List (Fin m₂), a ∉ bs →
                  (bs.filterMap fun w' => if w' = a then some (⟨k, by omega⟩ : Fin (k + 1)) else none) = [] := by
                intro bs hbs; induction bs with
                | nil => rfl
                | cons b bs' ihb =>
                  have hne : b ≠ a := fun h => hbs (h ▸ List.mem_cons_self ..)
                  simp [hne, ihb (fun h => hbs (List.mem_cons_of_mem _ h))]
              exact hnil as ha_not
            · simp only [haw, ↓reduceIte]
              exact ih has ((List.mem_cons.mp hm).resolve_left (Ne.symm haw))
        simp only [Function.comp_apply, hw_find]
        exact hfm_sing _ hq_nd hq_mem
      · simp only [beq_iff_eq, hxp, ↓reduceIte]
        obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hxp
        simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
          List.filterMap_cons, List.filterMap_nil]
        have heq_find : ((List.finRange (k + 1)).find? fun j => gJoin j == Fin.castAdd m₂ u') =
            ((List.finRange (k + 1)).find? fun j => gR1 j == p.succAbove u') := by
          congr 1; funext j
          by_cases hj : j.val < k
          · simp only [gJoin, gR1, Function.Embedding.coeFn_mk, hj, ↓reduceDIte]
            exact Bool.eq_iff_iff.mpr (by simp [(Fin.castAdd_injective m₁ m₂).eq_iff, p.succAbove_right_injective.eq_iff])
          · simp only [gJoin, gR1, Function.Embedding.coeFn_mk, hj, ↓reduceDIte]
            rw [beq_eq_false_iff_ne.mpr (fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega),
                beq_eq_false_iff_ne.mpr (Ne.symm (p.succAbove_ne u'))]
        rw [heq_find]
        cases ((List.finRange (k + 1)).find? fun j => gR1 j == p.succAbove u') <;> rfl
    rw [show (fun x => List.filterMap (fun z => (List.finRange (k + 1)).find? fun j => gJoin j == z)
          (if x == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
           else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p x)))) =
        (fun x => ((List.finRange (k + 1)).find? fun j => gR1 j == x).toList) from funext hpiece]
    exact hflat _ _
  · -- Right vertex i = k: in R₂ (q.succAbove w), only q produces elements in gJoin (all other y ≠ q map to w' ≠ w)!
    have hgi : gJoin i = Fin.natAdd m₁ w := by simp [gJoin, hi]
    have hnot : ¬ (gJoin i).val < m₁ := by rw [hgi]; simp
    have hw_eq : (⟨(gJoin i).val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (gJoin i).isLt⟩ : Fin m₂) = w := by
      apply Fin.ext; simp [hgi]
    have hgr : gR1 i = p := by simp [gR1, hi]
    simp only [restrictRot, joinRot, hnot, ↓reduceDIte, hw_eq, hgr, List.filterMap_flatMap]
    -- Every y ≠ q in R₂ (q.succAbove w) has y ≠ q.succAbove w too, so its predOfSuccAbove is w' ≠ w -> filtered to []!
    have hnonq : ∀ y ∈ R₂ (q.succAbove w), y ≠ q →
        (((predOfSuccAbove q y).map (Fin.natAdd m₁)).toList.filterMap fun z =>
          (List.finRange (k + 1)).find? fun j => gJoin j == z) = [] := by
      intro y hy hyq
      obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hyq
      have hw'ne : w' ≠ w := fun h => ((h₂ (q.succAbove w)).2 _).mp hy (congrArg q.succAbove h)
      simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
        List.filterMap_cons, List.filterMap_nil]
      have hnone : ((List.finRange (k + 1)).find? fun j => gJoin j == Fin.natAdd m₁ w') = none := by
        rw [find?_finRange_eq_none_iff gJoin]
        intro j hj
        by_cases hjlt : j.val < k
        · simp only [gJoin, Function.Embedding.coeFn_mk, hjlt, ↓reduceDIte] at hj
          have hv := congrArg Fin.val hj; simp at hv; omega
        · simp only [gJoin, Function.Embedding.coeFn_mk, hjlt, ↓reduceDIte] at hj
          exact hw'ne (Fin.natAdd_injective m₂ m₁ hj.symm)
      rw [hnone]
    -- Since q appears ONCE in R₂ (q.succAbove w), flatMap picks out ONLY the pRow piece!
    have hq_in : q ∈ R₂ (q.succAbove w) := ((h₂ (q.succAbove w)).2 q).mpr (q.succAbove_ne w).symm
    have hpiece_p :
        ((((R₁ p).filterMap (predOfSuccAbove p)).map (Fin.castAdd m₂)).filterMap fun z =>
          (List.finRange (k + 1)).find? fun j => gJoin j == z) =
        ((R₁ p).filterMap fun x => (List.finRange (k + 1)).find? fun j => gR1 j == x) := by
      rw [List.filterMap_map, List.filterMap_filterMap]
      have hcongr : ∀ x ∈ R₁ p,
          (Option.bind (predOfSuccAbove p x) fun a =>
            (List.finRange (k + 1)).find? fun j => gJoin j == Fin.castAdd m₂ a) =
          ((List.finRange (k + 1)).find? fun j => gR1 j == x) := by
        intro x hx
        have hxp : x ≠ p := ((h₁ p).2 x).mp hx
        obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hxp
        simp only [predOfSuccAbove_succAbove, Option.bind_some]
        congr 1; funext j
        by_cases hj : j.val < k
        · simp only [gJoin, gR1, Function.Embedding.coeFn_mk, hj, ↓reduceDIte]
          exact Bool.eq_iff_iff.mpr (by simp [(Fin.castAdd_injective m₁ m₂).eq_iff, p.succAbove_right_injective.eq_iff])
        · simp only [gJoin, gR1, Function.Embedding.coeFn_mk, hj, ↓reduceDIte]
          rw [beq_eq_false_iff_ne.mpr (fun heq => by have hv := congrArg Fin.val heq; simp at hv; omega),
              beq_eq_false_iff_ne.mpr (Ne.symm (p.succAbove_ne u'))]
      have hfm_congr : ∀ (l : List (Fin (m₁ + 1))) (f₁ f₂ : Fin (m₁ + 1) → Option (Fin (k + 1))),
          (∀ x ∈ l, f₁ x = f₂ x) → l.filterMap f₁ = l.filterMap f₂ := by
        intro l f₁ f₂ h; induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
            ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      exact hfm_congr (R₁ p) _ _ hcongr
    have hflat_one : ∀ (l : List (Fin (m₂ + 1))) (F : Fin (m₂ + 1) → List (Fin (k + 1))),
        l.Nodup → q ∈ l → (∀ y ∈ l, y ≠ q → F y = []) → l.flatMap F = F q := by
      intro l F hnd hm hzero
      induction l with
      | nil => simp at hm
      | cons a as ih =>
        rcases List.nodup_cons.mp hnd with ⟨ha_not, has⟩
        simp only [List.flatMap_cons]
        by_cases haq : a = q
        · subst haq
          have htail : as.flatMap F = [] := by
            rw [List.flatMap_eq_nil_iff]
            intro y hy; exact hzero y (List.mem_cons_of_mem _ hy) (fun h => ha_not (h ▸ hy))
          rw [htail, List.append_nil]
        · rw [hzero a (List.mem_cons_self ..) haq, List.nil_append]
          exact ih has ((List.mem_cons.mp hm).resolve_left (Ne.symm haq))
            (fun y hy => hzero y (List.mem_cons_of_mem _ hy))
    rw [hflat_one (R₂ (q.succAbove w)) _ (h₂ (q.succAbove w)).1 hq_in (fun y hy hyq => by
      simp only [beq_iff_eq, hyq, ↓reduceIte]; exact hnonq y hy hyq)]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact hpiece_p

/-- Helper: ordering index of `u : Fin m` inside `R p` (`p : Fin (m + 1)`). -/
def rowRank {m : ℕ} (R : RotSys (m + 1)) (p : Fin (m + 1)) (u : Fin m) : ℕ :=
  ((R p).filterMap (predOfSuccAbove p)).idxOf u

lemma rowRank_injective {m : ℕ} {R : RotSys (m + 1)} {p : Fin (m + 1)} (hR : IsValidRotSys R) :
    Function.Injective (rowRank R p) := by
  intro u₁ u₂ h
  let L := (R p).filterMap (predOfSuccAbove p)
  have hmem : ∀ u : Fin m, u ∈ L := fun u =>
    List.mem_filterMap.mpr ⟨p.succAbove u, ((hR p).2 _).mpr (p.succAbove_ne u), predOfSuccAbove_succAbove p u⟩
  have hlt1 : L.idxOf u₁ < L.length := List.idxOf_lt_length_of_mem (hmem u₁)
  have hlt2 : L.idxOf u₂ < L.length := List.idxOf_lt_length_of_mem (hmem u₂)
  have h1 := List.getElem_idxOf hlt1
  have h2 := List.getElem_idxOf hlt2
  have hidx : L.idxOf u₁ = L.idxOf u₂ := h
  rw [← h1, ← h2]
  congr 1

lemma filterMap_pair_order {α β : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : l.idxOf a < l.idxOf b)
    (f : α → Option β) (x y : β) (hfa : f a = some x) (hfb : f b = some y)
    (hother : ∀ z ∈ l, z ≠ a → z ≠ b → f z = none) :
    l.filterMap f = [x, y] := by
  induction l with
  | nil => simp at ha
  | cons c cs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hc_not, hcs⟩
    simp only [List.filterMap_cons]
    by_cases hca : c = a
    · subst hca
      rw [hfa]
      have hne : b ≠ c := fun h => by subst h; exact lt_irrefl _ hab
      have hbc : b ∈ cs := (List.mem_cons.mp hb).resolve_left hne
      congr 1
      -- Remaining list cs contains b once and maps all other elements to none!
      have hsing : ∀ (bs : List α), bs.Nodup → b ∈ bs → (∀ z ∈ bs, z ≠ b → f z = none) →
          bs.filterMap f = [y] := by
        intro bs hndb hmb hz
        induction bs with
        | nil => simp at hmb
        | cons d ds ihd =>
          rcases List.nodup_cons.mp hndb with ⟨hd_not, hds⟩
          simp only [List.filterMap_cons]
          by_cases hdb : d = b
          · subst hdb; rw [hfb]; dsimp only; congr 1
            rw [List.filterMap_eq_nil_iff]
            intro z hzd; exact hz z (List.mem_cons_of_mem _ hzd) (fun h => hd_not (h ▸ hzd))
          · rw [hz d (List.mem_cons_self ..) hdb]
            exact ihd hds ((List.mem_cons.mp hmb).resolve_left (Ne.symm hdb))
              (fun z hzd => hz z (List.mem_cons_of_mem _ hzd))
      dsimp only; congr 1
      exact hsing cs hcs hbc (fun z hzc hzb => hother z (List.mem_cons_of_mem _ hzc) (fun h => hc_not (h ▸ hzc)) hzb)
    · by_cases hcb : c = b
      · subst hcb
        -- Impossible: idxOf b = 0, cannot have idxOf a < 0!
        simp [List.idxOf_cons_self] at hab
      · rw [hother c (List.mem_cons_self ..) hca hcb]
        have ha' : a ∈ cs := (List.mem_cons.mp ha).resolve_left (Ne.symm hca)
        have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left (Ne.symm hcb)
        have hab' : cs.idxOf a < cs.idxOf b := by
          simp only [List.idxOf_cons, beq_iff_eq, hca, hcb, ↓reduceIte] at hab
          omega
        exact ih hcs ha' hb' hab' (fun z hzc => hother z (List.mem_cons_of_mem _ hzc))

lemma filterMap_triple_order {α β : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    {a b c : α} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l)
    (hab : l.idxOf a < l.idxOf b) (hbc : l.idxOf b < l.idxOf c)
    (f : α → Option β) (x y z : β) (hfa : f a = some x) (hfb : f b = some y) (hfc : f c = some z)
    (hother : ∀ u ∈ l, u ≠ a → u ≠ b → u ≠ c → f u = none) :
    l.filterMap f = [x, y, z] := by
  induction l with
  | nil => simp at ha
  | cons d ds ih =>
    rcases List.nodup_cons.mp hnd with ⟨hd_not, hds⟩
    simp only [List.filterMap_cons]
    by_cases hda : d = a
    · subst hda
      rw [hfa]; dsimp only
      have hbd : b ≠ d := fun h => by subst h; exact lt_irrefl _ hab
      have hcd : c ≠ d := fun h => by subst h; exact lt_irrefl _ (lt_trans hab hbc)
      have hb' : b ∈ ds := (List.mem_cons.mp hb).resolve_left hbd
      have hc' : c ∈ ds := (List.mem_cons.mp hc).resolve_left hcd
      have hbc' : ds.idxOf b < ds.idxOf c := by
        simp only [List.idxOf_cons, beq_iff_eq, hbd.symm, hcd.symm, ↓reduceIte] at hbc
        omega
      congr 1
      exact filterMap_pair_order hds hb' hc' hbc' f y z hfb hfc
        (fun u hu hub huc => hother u (List.mem_cons_of_mem _ hu) (fun h => hd_not (h ▸ hu)) hub huc)
    · by_cases hdb : d = b
      · subst hdb; simp [List.idxOf_cons_self] at hab
      · by_cases hdc : d = c
        · subst hdc; simp [List.idxOf_cons_self] at hbc
        · rw [hother d (List.mem_cons_self ..) hda hdb hdc]
          have ha' : a ∈ ds := (List.mem_cons.mp ha).resolve_left (Ne.symm hda)
          have hb' : b ∈ ds := (List.mem_cons.mp hb).resolve_left (Ne.symm hdb)
          have hc' : c ∈ ds := (List.mem_cons.mp hc).resolve_left (Ne.symm hdc)
          have hab' : ds.idxOf a < ds.idxOf b := by
            simp only [List.idxOf_cons, beq_iff_eq, hda, hdb, ↓reduceIte] at hab; omega
          have hbc' : ds.idxOf b < ds.idxOf c := by
            simp only [List.idxOf_cons, beq_iff_eq, hdb, hdc, ↓reduceIte] at hbc; omega
          exact ih hds ha' hb' hc' hab' hbc' (fun u hu => hother u (List.mem_cons_of_mem _ hu))

/-- Exact `(2, 2)` restriction of `joinRot` for valid `R₁` and `R₂`: for `u₀, u₁` ordered in `R₁ p` and `w₀, w₁` ordered
in `R₂ q`, the induced 4-vertex system is cyclically equivalent to `![[1,2,3], [0,2,3], [3,0,1], [2,0,1]]`! -/
lemma restrictRot_joinRot_two_two {m₁ m₂ : ℕ}
    {R₁ : RotSys (m₁ + 1)} {p : Fin (m₁ + 1)}
    {R₂ : RotSys (m₂ + 1)} {q : Fin (m₂ + 1)}
    (h₁ : IsValidRotSys R₁) (h₂ : IsValidRotSys R₂)
    {u₀ u₁ : Fin m₁} (hu : rowRank R₁ p u₀ < rowRank R₁ p u₁)
    {w₀ w₁ : Fin m₂} (hw : rowRank R₂ q w₀ < rowRank R₂ q w₁) :
    let f : Fin 4 ↪ Fin (m₁ + m₂) :=
      ⟨![Fin.castAdd m₂ u₀, Fin.castAdd m₂ u₁, Fin.natAdd m₁ w₀, Fin.natAdd m₁ w₁], by
        have hu_ne : u₀ ≠ u₁ := fun h => by rw [h] at hu; exact lt_irrefl _ hu
        have hw_ne : w₀ ≠ w₁ := fun h => by rw [h] at hw; exact lt_irrefl _ hw
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hab <;>
          first
          | rfl
          | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab))
          | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab.symm))
          | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab))
          | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab.symm))
          | (exfalso; have hv := congrArg Fin.val hab; simp at hv; omega)⟩
    RotEquiv (restrictRot (joinRot R₁ p R₂ q) f)
      (fun | 0 => [1, 2, 3] | 1 => [0, 2, 3] | 2 => [3, 0, 1] | 3 => [2, 0, 1]) := by
  intro f
  have hu_ne : u₀ ≠ u₁ := fun h => by rw [h] at hu; exact lt_irrefl _ hu
  have hw_ne : w₀ ≠ w₁ := fun h => by rw [h] at hw; exact lt_irrefl _ hw
  -- Compute qRow filtered along f -> [2, 3], and pRow filtered along f -> [0, 1]!
  have hqRow_filt :
      ((((R₂ q).filterMap (predOfSuccAbove q)).map (Fin.natAdd m₁)).filterMap fun z =>
        (List.finRange 4).find? fun j => f j == z) = [2, 3] := by
    rw [List.filterMap_map]
    let L := (R₂ q).filterMap (predOfSuccAbove q)
    have hnd : L.Nodup := (h₂ q).1.filterMap fun a b c ha hb => by
      rw [Option.mem_def, predOfSuccAbove_eq_some_iff] at ha hb; exact ha.symm.trans hb
    have hm : ∀ w : Fin m₂, w ∈ L := fun w =>
      List.mem_filterMap.mpr ⟨q.succAbove w, ((h₂ q).2 _).mpr (q.succAbove_ne w), predOfSuccAbove_succAbove q w⟩
    refine filterMap_pair_order hnd (hm w₀) (hm w₁) hw _ 2 3 ?_ ?_ ?_
    · exact (find?_finRange_eq_some_iff f _ 2).mpr rfl
    · exact (find?_finRange_eq_some_iff f _ 3).mpr rfl
    · intro w _ h0 h1
      dsimp only [Function.comp_apply]
      rw [find?_finRange_eq_none_iff f]
      intro j hj
      fin_cases j
      · have hv := congrArg Fin.val hj; simp [f] at hv; omega
      · have hv := congrArg Fin.val hj; simp [f] at hv; omega
      · exact h0 (Fin.natAdd_injective m₂ m₁ hj.symm)
      · exact h1 (Fin.natAdd_injective m₂ m₁ hj.symm)
  have hpRow_filt :
      ((((R₁ p).filterMap (predOfSuccAbove p)).map (Fin.castAdd m₂)).filterMap fun z =>
        (List.finRange 4).find? fun j => f j == z) = [0, 1] := by
    rw [List.filterMap_map]
    let L := (R₁ p).filterMap (predOfSuccAbove p)
    have hnd : L.Nodup := (h₁ p).1.filterMap fun a b c ha hb => by
      rw [Option.mem_def, predOfSuccAbove_eq_some_iff] at ha hb; exact ha.symm.trans hb
    have hm : ∀ u : Fin m₁, u ∈ L := fun u =>
      List.mem_filterMap.mpr ⟨p.succAbove u, ((h₁ p).2 _).mpr (p.succAbove_ne u), predOfSuccAbove_succAbove p u⟩
    refine filterMap_pair_order hnd (hm u₀) (hm u₁) hu _ 0 1 ?_ ?_ ?_
    · exact (find?_finRange_eq_some_iff f _ 0).mpr rfl
    · exact (find?_finRange_eq_some_iff f _ 1).mpr rfl
    · intro u _ h0 h1
      dsimp only [Function.comp_apply]
      rw [find?_finRange_eq_none_iff f]
      intro j hj
      fin_cases j
      · exact h0 (Fin.castAdd_injective m₁ m₂ hj.symm)
      · exact h1 (Fin.castAdd_injective m₁ m₂ hj.symm)
      · have hv := congrArg Fin.val hj; simp [f] at hv; omega
      · have hv := congrArg Fin.val hj; simp [f] at hv; omega
  -- Helper: flatMap on a Nodup list containing two distinct elements a, b with F z = [] elsewhere
  -- equals either F a ++ F b or F b ++ F a, which are cyclic shifts of each other!
  have hflat_two : ∀ {α β : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
      {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (F : α → List β)
      (hzero : ∀ z ∈ l, z ≠ a → z ≠ b → F z = []),
      IsCyclicShift (l.flatMap F) (F a ++ F b) := by
    intro α β _ l hnd a b ha hb hab F hzero
    have hcase : l.flatMap F = F a ++ F b ∨ l.flatMap F = F b ++ F a := by
      have haux : ∀ {l : List α}, l.Nodup → a ∈ l → b ∈ l → (∀ z ∈ l, z ≠ a → z ≠ b → F z = []) →
          l.flatMap F = F a ++ F b ∨ l.flatMap F = F b ++ F a := by
        intro l hnd ha hb hz
        induction l with
        | nil => simp at ha
        | cons c cs ih =>
          rcases List.nodup_cons.mp hnd with ⟨hc_not, hcs⟩
          simp only [List.flatMap_cons]
          by_cases hca : c = a
          · subst hca; left
            have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left hab.symm
            congr 1
            -- Only b contributes in cs
            have h1 : ∀ bs : List α, bs.Nodup → b ∈ bs → (∀ z ∈ bs, z ≠ b → F z = []) → bs.flatMap F = F b := by
              intro bs hnb hmb hzb; induction bs with
              | nil => simp at hmb
              | cons d ds ihd =>
                rcases List.nodup_cons.mp hnb with ⟨hdn, hds⟩
                simp only [List.flatMap_cons]
                by_cases hdb : d = b
                · subst hdb; rw [List.flatMap_eq_nil_iff.mpr fun z hzd => hzb z (List.mem_cons_of_mem _ hzd) (fun h => hdn (h ▸ hzd)), List.append_nil]
                · rw [hzb d (List.mem_cons_self ..) hdb, List.nil_append]
                  exact ihd hds ((List.mem_cons.mp hmb).resolve_left (Ne.symm hdb)) (fun z hzd => hzb z (List.mem_cons_of_mem _ hzd))
            exact h1 cs hcs hb' (fun z hzc hzb => hz z (List.mem_cons_of_mem _ hzc) (fun h => hc_not (h ▸ hzc)) hzb)
          · by_cases hcb : c = b
            · subst hcb; right
              have ha' : a ∈ cs := (List.mem_cons.mp ha).resolve_left hab
              congr 1
              have h1 : ∀ bs : List α, bs.Nodup → a ∈ bs → (∀ z ∈ bs, z ≠ a → F z = []) → bs.flatMap F = F a := by
                intro bs hna hma hza; induction bs with
                | nil => simp at hma
                | cons d ds ihd =>
                  rcases List.nodup_cons.mp hna with ⟨hdn, hds⟩
                  simp only [List.flatMap_cons]
                  by_cases hda : d = a
                  · subst hda; rw [List.flatMap_eq_nil_iff.mpr fun z hzd => hza z (List.mem_cons_of_mem _ hzd) (fun h => hdn (h ▸ hzd)), List.append_nil]
                  · rw [hza d (List.mem_cons_self ..) hda, List.nil_append]
                    exact ihd hds ((List.mem_cons.mp hma).resolve_left (Ne.symm hda)) (fun z hzd => hza z (List.mem_cons_of_mem _ hzd))
              exact h1 cs hcs ha' (fun z hzc hza => hz z (List.mem_cons_of_mem _ hzc) hza (fun h => hc_not (h ▸ hzc)))
            · rw [hz c (List.mem_cons_self ..) hca hcb, List.nil_append]
              exact ih hcs ((List.mem_cons.mp ha).resolve_left (Ne.symm hca))
                ((List.mem_cons.mp hb).resolve_left (Ne.symm hcb))
                (fun z hzc => hz z (List.mem_cons_of_mem _ hzc))
      exact haux hnd ha hb hzero
    rcases hcase with h | h
    · rw [h]; exact IsCyclicShift.refl _
    · rw [h]; exact isCyclicShift_iff_isRotated.mpr List.isRotated_append
  intro v
  fin_cases v
  · -- v = 0 (u₀): in R₁ (p.succAbove u₀), only p.succAbove u₁ -> [1] and p -> [2, 3]!
    have hf0 : f 0 = Fin.castAdd m₂ u₀ := rfl
    change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f 0) _
    simp only [restrictRot]; rw [hf0]
    simp only [joinRot, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta, List.filterMap_flatMap]
    have hsh := hflat_two (h₁ (p.succAbove u₀)).1
      (((h₁ (p.succAbove u₀)).2 (p.succAbove u₁)).mpr (fun h => hu_ne (p.succAbove_right_injective h).symm))
      (((h₁ (p.succAbove u₀)).2 p).mpr (p.succAbove_ne u₀).symm)
      (p.succAbove_ne u₁)
      (fun x => List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if x == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
         else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p x))))
      (fun x hx hx1 hxp => by
        simp only [beq_iff_eq, hxp, ↓reduceIte]
        obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hxp
        have hu'0 : u' ≠ u₀ := fun h => ((h₁ (p.succAbove u₀)).2 _).mp hx (congrArg p.succAbove h)
        have hu'1 : u' ≠ u₁ := fun h => hx1 (congrArg p.succAbove h)
        simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
          List.filterMap_cons, List.filterMap_nil]
        have hnone : ((List.finRange 4).find? fun j => f j == Fin.castAdd m₂ u') = none := by
          rw [find?_finRange_eq_none_iff f]; intro j hj
          fin_cases j
          · exact hu'0 (Fin.castAdd_injective m₁ m₂ hj.symm)
          · exact hu'1 (Fin.castAdd_injective m₁ m₂ hj.symm)
          · have hv := congrArg Fin.val hj; simp [f] at hv; omega
          · have hv := congrArg Fin.val hj; simp [f] at hv; omega
        rw [hnone])
    have hF1 : List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if p.succAbove u₁ == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
         else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p (p.succAbove u₁)))) = [1] := by
      simp only [beq_iff_eq, p.succAbove_ne u₁, ↓reduceIte, predOfSuccAbove_succAbove,
        Option.map_some, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
      rw [(find?_finRange_eq_some_iff f (Fin.castAdd m₂ u₁) 1).mpr rfl]
    have hFp : List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if p == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
         else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p p))) = [2, 3] := by
      simp only [beq_self_eq_true, ↓reduceIte]; exact hqRow_filt
    rw [hF1, hFp] at hsh; exact hsh
  · -- v = 1 (u₁)
    have hf1 : f 1 = Fin.castAdd m₂ u₁ := rfl
    change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f 1) _
    simp only [restrictRot]; rw [hf1]
    simp only [joinRot, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta, List.filterMap_flatMap]
    have hsh := hflat_two (h₁ (p.succAbove u₁)).1
      (((h₁ (p.succAbove u₁)).2 (p.succAbove u₀)).mpr (fun h => hu_ne (p.succAbove_right_injective h)))
      (((h₁ (p.succAbove u₁)).2 p).mpr (p.succAbove_ne u₁).symm)
      (p.succAbove_ne u₀)
      (fun x => List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if x == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
         else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p x))))
      (fun x hx hx0 hxp => by
        simp only [beq_iff_eq, hxp, ↓reduceIte]
        obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hxp
        have hu'1 : u' ≠ u₁ := fun h => ((h₁ (p.succAbove u₁)).2 _).mp hx (congrArg p.succAbove h)
        have hu'0 : u' ≠ u₀ := fun h => hx0 (congrArg p.succAbove h)
        simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
          List.filterMap_cons, List.filterMap_nil]
        have hnone : ((List.finRange 4).find? fun j => f j == Fin.castAdd m₂ u') = none := by
          rw [find?_finRange_eq_none_iff f]; intro j hj
          fin_cases j
          · exact hu'0 (Fin.castAdd_injective m₁ m₂ hj.symm)
          · exact hu'1 (Fin.castAdd_injective m₁ m₂ hj.symm)
          · have hv := congrArg Fin.val hj; simp [f] at hv; omega
          · have hv := congrArg Fin.val hj; simp [f] at hv; omega
        rw [hnone])
    have hF0 : List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if p.succAbove u₀ == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
         else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p (p.succAbove u₀)))) = [0] := by
      simp only [beq_iff_eq, p.succAbove_ne u₀, ↓reduceIte, predOfSuccAbove_succAbove,
        Option.map_some, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
      rw [(find?_finRange_eq_some_iff f (Fin.castAdd m₂ u₀) 0).mpr rfl]
    have hFp : List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if p == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
         else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p p))) = [2, 3] := by
      simp only [beq_self_eq_true, ↓reduceIte]; exact hqRow_filt
    rw [hF0, hFp] at hsh; exact hsh
  · -- v = 2 (w₀)
    have hf2 : f 2 = Fin.natAdd m₁ w₀ := rfl
    have hnot : ¬ (Fin.natAdd m₁ w₀).val < m₁ := by simp
    have hw_eq : (⟨(Fin.natAdd m₁ w₀).val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Fin.natAdd m₁ w₀).isLt⟩ : Fin m₂) = w₀ := by
      apply Fin.ext; simp
    change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f 2) _
    simp only [restrictRot]; rw [hf2]
    simp only [joinRot, hnot, ↓reduceDIte, hw_eq, List.filterMap_flatMap]
    have hsh := hflat_two (h₂ (q.succAbove w₀)).1
      (((h₂ (q.succAbove w₀)).2 (q.succAbove w₁)).mpr (fun h => hw_ne (q.succAbove_right_injective h).symm))
      (((h₂ (q.succAbove w₀)).2 q).mpr (q.succAbove_ne w₀).symm)
      (q.succAbove_ne w₁)
      (fun y => List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if y == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
         else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q y))))
      (fun y hy hy1 hyq => by
        simp only [beq_iff_eq, hyq, ↓reduceIte]
        obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hyq
        have hw'0 : w' ≠ w₀ := fun h => ((h₂ (q.succAbove w₀)).2 _).mp hy (congrArg q.succAbove h)
        have hw'1 : w' ≠ w₁ := fun h => hy1 (congrArg q.succAbove h)
        simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
          List.filterMap_cons, List.filterMap_nil]
        have hnone : ((List.finRange 4).find? fun j => f j == Fin.natAdd m₁ w') = none := by
          rw [find?_finRange_eq_none_iff f]; intro j hj
          fin_cases j
          · have hv := congrArg Fin.val hj; simp [f] at hv; omega
          · have hv := congrArg Fin.val hj; simp [f] at hv; omega
          · exact hw'0 (Fin.natAdd_injective m₂ m₁ hj.symm)
          · exact hw'1 (Fin.natAdd_injective m₂ m₁ hj.symm)
        rw [hnone])
    have hF3 : List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if q.succAbove w₁ == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
         else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q (q.succAbove w₁)))) = [3] := by
      simp only [beq_iff_eq, q.succAbove_ne w₁, ↓reduceIte, predOfSuccAbove_succAbove,
        Option.map_some, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
      rw [(find?_finRange_eq_some_iff f (Fin.natAdd m₁ w₁) 3).mpr rfl]
    have hFq : List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if q == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
         else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q q))) = [0, 1] := by
      simp only [beq_self_eq_true, ↓reduceIte]; exact hpRow_filt
    rw [hF3, hFq] at hsh; exact hsh
  · -- v = 3 (w₁)
    have hf3 : f 3 = Fin.natAdd m₁ w₁ := rfl
    have hnot : ¬ (Fin.natAdd m₁ w₁).val < m₁ := by simp
    have hw_eq : (⟨(Fin.natAdd m₁ w₁).val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Fin.natAdd m₁ w₁).isLt⟩ : Fin m₂) = w₁ := by
      apply Fin.ext; simp
    change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f 3) _
    simp only [restrictRot]; rw [hf3]
    simp only [joinRot, hnot, ↓reduceDIte, hw_eq, List.filterMap_flatMap]
    have hsh := hflat_two (h₂ (q.succAbove w₁)).1
      (((h₂ (q.succAbove w₁)).2 (q.succAbove w₀)).mpr (fun h => hw_ne (q.succAbove_right_injective h)))
      (((h₂ (q.succAbove w₁)).2 q).mpr (q.succAbove_ne w₁).symm)
      (q.succAbove_ne w₀)
      (fun y => List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if y == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
         else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q y))))
      (fun y hy hy0 hyq => by
        simp only [beq_iff_eq, hyq, ↓reduceIte]
        obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hyq
        have hw'1 : w' ≠ w₁ := fun h => ((h₂ (q.succAbove w₁)).2 _).mp hy (congrArg q.succAbove h)
        have hw'0 : w' ≠ w₀ := fun h => hy0 (congrArg q.succAbove h)
        simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
          List.filterMap_cons, List.filterMap_nil]
        have hnone : ((List.finRange 4).find? fun j => f j == Fin.natAdd m₁ w') = none := by
          rw [find?_finRange_eq_none_iff f]; intro j hj
          fin_cases j
          · have hv := congrArg Fin.val hj; simp [f] at hv; omega
          · have hv := congrArg Fin.val hj; simp [f] at hv; omega
          · exact hw'0 (Fin.natAdd_injective m₂ m₁ hj.symm)
          · exact hw'1 (Fin.natAdd_injective m₂ m₁ hj.symm)
        rw [hnone])
    have hF2 : List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if q.succAbove w₀ == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
         else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q (q.succAbove w₀)))) = [2] := by
      simp only [beq_iff_eq, q.succAbove_ne w₀, ↓reduceIte, predOfSuccAbove_succAbove,
        Option.map_some, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
      rw [(find?_finRange_eq_some_iff f (Fin.natAdd m₁ w₀) 2).mpr rfl]
    have hFq : List.filterMap (fun z => (List.finRange 4).find? fun j => f j == z)
        (if q == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
         else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q q))) = [0, 1] := by
      simp only [beq_self_eq_true, ↓reduceIte]; exact hpRow_filt
    rw [hF2, hFq] at hsh; exact hsh

/-- Template for the rotation system induced by `joinRot` on three vertices of the first side and
two of the second, indexed by three orientation bits. `join32Template_not_bad5` shows that it is
not a forbidden 5-vertex rotation system when the exclusive or of the three bits is `false`. -/
def join32Template (b0 b1 b2 : Bool) : RotSys 5
  | 0 => if b0 then [3, 4, 2, 1] else [3, 4, 1, 2]
  | 1 => if b1 then [3, 4, 2, 0] else [3, 4, 0, 2]
  | 2 => if b2 then [3, 4, 1, 0] else [3, 4, 0, 1]
  | 3 => [0, 1, 2, 4]
  | 4 => [0, 1, 2, 3]

lemma join32Template_not_bad5 (b0 b1 b2 : Bool) (heven : xor (xor b0 b1) b2 = false) :
    isBad5Fast (join32Template b0 b1 b2) = false := by
  revert b0 b1 b2 heven; decide

/-- Let `R₁` and `R₂` be valid rotation systems with `R₁` Kynčl-realizable. Take `u₀, u₁, u₂` in
increasing `rowRank R₁ p` and `w₀, w₁` in increasing `rowRank R₂ q`. Then the restriction of
`joinRot R₁ p R₂ q` to these five vertices contains neither `badRot5A` nor `badRot5B`, up to
simultaneous reflection. -/
lemma restrictRot_joinRot_three_two {m₁ m₂ : ℕ}
    {R₁ : RotSys (m₁ + 1)} {p : Fin (m₁ + 1)}
    {R₂ : RotSys (m₂ + 1)} {q : Fin (m₂ + 1)}
    (h₁ : IsValidRotSys R₁) (h₂ : IsValidRotSys R₂) (hK₁ : IsKynclRealizable R₁)
    {u₀ u₁ u₂ : Fin m₁}
    (hu01 : rowRank R₁ p u₀ < rowRank R₁ p u₁) (hu12 : rowRank R₁ p u₁ < rowRank R₁ p u₂)
    {w₀ w₁ : Fin m₂} (hw : rowRank R₂ q w₀ < rowRank R₂ q w₁) :
    let f : Fin 5 ↪ Fin (m₁ + m₂) :=
      ⟨![Fin.castAdd m₂ u₀, Fin.castAdd m₂ u₁, Fin.castAdd m₂ u₂, Fin.natAdd m₁ w₀, Fin.natAdd m₁ w₁], by
        have h01 : u₀ ≠ u₁ := fun h => by rw [h] at hu01; exact lt_irrefl _ hu01
        have h12 : u₁ ≠ u₂ := fun h => by rw [h] at hu12; exact lt_irrefl _ hu12
        have h02 : u₀ ≠ u₂ := fun h => by rw [h] at hu01; exact lt_irrefl _ (lt_trans hu01 hu12)
        have hwne : w₀ ≠ w₁ := fun h => by rw [h] at hw; exact lt_irrefl _ hw
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] at hab <;>
          first
          | rfl
          | exact False.elim (h01 (Fin.castAdd_injective m₁ m₂ hab))
          | exact False.elim (h01 (Fin.castAdd_injective m₁ m₂ hab.symm))
          | exact False.elim (h12 (Fin.castAdd_injective m₁ m₂ hab))
          | exact False.elim (h12 (Fin.castAdd_injective m₁ m₂ hab.symm))
          | exact False.elim (h02 (Fin.castAdd_injective m₁ m₂ hab))
          | exact False.elim (h02 (Fin.castAdd_injective m₁ m₂ hab.symm))
          | exact False.elim (hwne (Fin.natAdd_injective m₂ m₁ hab))
          | exact False.elim (hwne (Fin.natAdd_injective m₂ m₁ hab.symm))
          | (exfalso; have hv := congrArg Fin.val hab; simp at hv; omega)⟩
    ¬ SubRotIso (restrictRot (joinRot R₁ p R₂ q) f) badRot5A ∧
    ¬ SubRotIso (restrictRot (joinRot R₁ p R₂ q) f) badRot5B := by
  intro f
  have h01 : u₀ ≠ u₁ := fun h => by rw [h] at hu01; exact lt_irrefl _ hu01
  have h12 : u₁ ≠ u₂ := fun h => by rw [h] at hu12; exact lt_irrefl _ hu12
  have h02 : u₀ ≠ u₂ := fun h => by rw [h] at hu01; exact lt_irrefl _ (lt_trans hu01 hu12)
  have hwne : w₀ ≠ w₁ := fun h => by rw [h] at hw; exact lt_irrefl _ hw
  -- Construct the 4-vertex restriction of R₁ on (u₀, u₁, u₂, p)!
  let g4 : Fin 4 ↪ Fin (m₁ + 1) :=
    ⟨![p.succAbove u₀, p.succAbove u₁, p.succAbove u₂, p], by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hab <;>
        first
        | rfl
        | exact False.elim (h01 (p.succAbove_right_injective hab))
        | exact False.elim (h01 (p.succAbove_right_injective hab.symm))
        | exact False.elim (h12 (p.succAbove_right_injective hab))
        | exact False.elim (h12 (p.succAbove_right_injective hab.symm))
        | exact False.elim (h02 (p.succAbove_right_injective hab))
        | exact False.elim (h02 (p.succAbove_right_injective hab.symm))
        | exact False.elim (p.succAbove_ne _ hab)
        | exact False.elim (p.succAbove_ne _ hab.symm)⟩
  let S4 := restrictRot R₁ g4
  have hS4_valid : IsValidRotSys S4 := restrictRot_isValid h₁ g4
  have hS4_notbad : isBad4Fast S4 = false := by
    rw [Bool.eq_false_iff]; intro htrue
    obtain ⟨h, rev, hrot⟩ := (subRotIso_badRot4_iff hS4_valid).mpr htrue
    apply hK₁.1
    refine ⟨h.trans g4, rev, ?_⟩
    cases rev <;> simpa [S4, restrictRot_reverse, restrictRot_comp] using hrot
  -- Row 3 (at p) of S4 is literally [0, 1, 2], so bit4 S4 3 = false!
  have hS4_row3 : S4 3 = [0, 1, 2] := by
    have hg4_3 : g4 3 = p := rfl
    simp only [S4, restrictRot, hg4_3]
    have hL : (R₁ p).filterMap (predOfSuccAbove p) = (R₁ p).filterMap (predOfSuccAbove p) := rfl
    have hnd : ((R₁ p).filterMap (predOfSuccAbove p)).Nodup := (h₁ p).1.filterMap fun a b c ha hb => by
      rw [Option.mem_def, predOfSuccAbove_eq_some_iff] at ha hb; exact ha.symm.trans hb
    have hm : ∀ u : Fin m₁, u ∈ (R₁ p).filterMap (predOfSuccAbove p) := fun u =>
      List.mem_filterMap.mpr ⟨p.succAbove u, ((h₁ p).2 _).mpr (p.succAbove_ne u), predOfSuccAbove_succAbove p u⟩
    have hfm : ((R₁ p).filterMap fun x => (List.finRange 4).find? fun j => g4 j == x) =
        (((R₁ p).filterMap (predOfSuccAbove p)).filterMap fun u =>
          (List.finRange 4).find? fun j => g4 j == p.succAbove u) := by
      rw [List.filterMap_filterMap]
      have hcongr : ∀ x ∈ R₁ p,
          ((List.finRange 4).find? fun j => g4 j == x) =
          (Option.bind (predOfSuccAbove p x) fun u => (List.finRange 4).find? fun j => g4 j == p.succAbove u) := by
        intro x hx
        obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq (((h₁ p).2 x).mp hx)
        simp [predOfSuccAbove_succAbove]
      have haux : ∀ (l : List (Fin (m₁ + 1))) (f₁ f₂ : Fin (m₁ + 1) → Option (Fin 4)),
          (∀ x ∈ l, f₁ x = f₂ x) → l.filterMap f₁ = l.filterMap f₂ := by
        intro l f₁ f₂ h; induction l with
        | nil => rfl
        | cons a as ih =>
          simp only [List.filterMap_cons, h a (List.mem_cons_self ..),
            ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      exact haux (R₁ p) _ _ hcongr
    rw [hfm]
    refine filterMap_triple_order hnd (hm u₀) (hm u₁) (hm u₂) hu01 hu12 _ 0 1 2 ?_ ?_ ?_ ?_
    · exact (find?_finRange_eq_some_iff g4 _ 0).mpr rfl
    · exact (find?_finRange_eq_some_iff g4 _ 1).mpr rfl
    · exact (find?_finRange_eq_some_iff g4 _ 2).mpr rfl
    · intro u _ h0 h1 h2
      rw [find?_finRange_eq_none_iff g4]; intro j hj
      fin_cases j
      · exact h0 (p.succAbove_right_injective hj.symm)
      · exact h1 (p.succAbove_right_injective hj.symm)
      · exact h2 (p.succAbove_right_injective hj.symm)
      · exact (p.succAbove_ne u) hj.symm
  have hbit3 : bit4 S4 3 = false := by simp [bit4, hS4_row3]; decide
  have heven : xor (xor (bit4 S4 0) (bit4 S4 1)) (bit4 S4 2) = false := by
    simp only [isBad4Fast, hbit3, Bool.xor_false] at hS4_notbad
    exact hS4_notbad
  -- Now show restrictRot (joinRot R₁ p R₂ q) f is RotEquiv to join32Template (bit4 S4 0) (bit4 S4 1) (bit4 S4 2)!
  have heq_tpl : RotEquiv (restrictRot (joinRot R₁ p R₂ q) f)
      (join32Template (bit4 S4 0) (bit4 S4 1) (bit4 S4 2)) := by
    have hqRow_filt :
        ((((R₂ q).filterMap (predOfSuccAbove q)).map (Fin.natAdd m₁)).filterMap fun z =>
          (List.finRange 5).find? fun j => f j == z) = [3, 4] := by
      rw [List.filterMap_map]
      let L := (R₂ q).filterMap (predOfSuccAbove q)
      have hnd : L.Nodup := (h₂ q).1.filterMap fun a b c ha hb => by
        rw [Option.mem_def, predOfSuccAbove_eq_some_iff] at ha hb; exact ha.symm.trans hb
      have hm : ∀ w : Fin m₂, w ∈ L := fun w =>
        List.mem_filterMap.mpr ⟨q.succAbove w, ((h₂ q).2 _).mpr (q.succAbove_ne w), predOfSuccAbove_succAbove q w⟩
      refine filterMap_pair_order hnd (hm w₀) (hm w₁) hw _ 3 4 ?_ ?_ ?_
      · exact (find?_finRange_eq_some_iff f _ 3).mpr rfl
      · exact (find?_finRange_eq_some_iff f _ 4).mpr rfl
      · intro w _ h0 h1
        dsimp only [Function.comp_apply]
        rw [find?_finRange_eq_none_iff f]; intro j hj
        fin_cases j
        · have hv := congrArg Fin.val hj; simp [f] at hv; omega
        · have hv := congrArg Fin.val hj; simp [f] at hv; omega
        · have hv := congrArg Fin.val hj; simp [f] at hv; omega
        · exact h0 (Fin.natAdd_injective m₂ m₁ hj.symm)
        · exact h1 (Fin.natAdd_injective m₂ m₁ hj.symm)
    have hpRow_filt :
        ((((R₁ p).filterMap (predOfSuccAbove p)).map (Fin.castAdd m₂)).filterMap fun z =>
          (List.finRange 5).find? fun j => f j == z) = [0, 1, 2] := by
      rw [List.filterMap_map]
      let L := (R₁ p).filterMap (predOfSuccAbove p)
      have hnd : L.Nodup := (h₁ p).1.filterMap fun a b c ha hb => by
        rw [Option.mem_def, predOfSuccAbove_eq_some_iff] at ha hb; exact ha.symm.trans hb
      have hm : ∀ u : Fin m₁, u ∈ L := fun u =>
        List.mem_filterMap.mpr ⟨p.succAbove u, ((h₁ p).2 _).mpr (p.succAbove_ne u), predOfSuccAbove_succAbove p u⟩
      refine filterMap_triple_order hnd (hm u₀) (hm u₁) (hm u₂) hu01 hu12 _ 0 1 2 ?_ ?_ ?_ ?_
      · exact (find?_finRange_eq_some_iff f _ 0).mpr rfl
      · exact (find?_finRange_eq_some_iff f _ 1).mpr rfl
      · exact (find?_finRange_eq_some_iff f _ 2).mpr rfl
      · intro u _ h0 h1 h2
        dsimp only [Function.comp_apply]
        rw [find?_finRange_eq_none_iff f]; intro j hj
        fin_cases j
        · exact h0 (Fin.castAdd_injective m₁ m₂ hj.symm)
        · exact h1 (Fin.castAdd_injective m₁ m₂ hj.symm)
        · exact h2 (Fin.castAdd_injective m₁ m₂ hj.symm)
        · have hv := congrArg Fin.val hj; simp [f] at hv; omega
        · have hv := congrArg Fin.val hj; simp [f] at hv; omega
    -- Key: for each left vertex i ∈ {0, 1, 2}, the row of joinRot restricted to f is literally
    -- S4 i with 3 replaced by [3, 4]!
    have hleft_row : ∀ i : Fin 3,
        restrictRot (joinRot R₁ p R₂ q) f ⟨i.val, by omega⟩ =
        (S4 ⟨i.val, by omega⟩).flatMap fun t =>
          if t == 3 then [(3 : Fin 5), 4] else [t.castSucc] := by
      intro i
      -- Rewrite RHS using List.flatMap_filterMap!
      have hS4_row : S4 ⟨i.val, by omega⟩ =
          (R₁ (g4 ⟨i.val, by omega⟩)).filterMap fun x => (List.finRange 4).find? fun j => g4 j == x := rfl
      have hLHS_g : f ⟨i.val, by omega⟩ = Fin.castAdd m₂ (![u₀, u₁, u₂] i) := by
        fin_cases i <;> rfl
      have hg4_g : g4 ⟨i.val, by omega⟩ = p.succAbove (![u₀, u₁, u₂] i) := by
        fin_cases i <;> rfl
      have hlt : (f ⟨i.val, by omega⟩).val < m₁ := by rw [hLHS_g]; exact (![u₀, u₁, u₂] i).isLt
      have hsub : (⟨(f ⟨i.val, by omega⟩).val, hlt⟩ : Fin m₁) = ![u₀, u₁, u₂] i := by
        apply Fin.ext; simp [hLHS_g]
      simp only [restrictRot, joinRot, hlt, ↓reduceDIte, hsub, ← hg4_g, List.filterMap_flatMap, hS4_row]
      -- Show l.flatMap F = (l.filterMap G).flatMap H via direct induction on l = R₁ (g4 i)!
      have haux : ∀ (l : List (Fin (m₁ + 1))),
          l.flatMap (fun x => List.filterMap (fun z => (List.finRange 5).find? fun j => f j == z)
            (if x == p then List.map (Fin.natAdd m₁) (List.filterMap (predOfSuccAbove q) (R₂ q))
             else Option.toList (Option.map (Fin.castAdd m₂) (predOfSuccAbove p x)))) =
          (l.filterMap fun x => (List.finRange 4).find? fun j => g4 j == x).flatMap
            (fun t => if t == 3 then [(3 : Fin 5), 4] else [t.castSucc]) := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.flatMap_cons, List.filterMap_cons, ih]
          congr 1
          by_cases hxp : x = p
          · rw [hxp]
            have hf3 : ((List.finRange 4).find? fun j => g4 j == p) = some 3 :=
              (find?_finRange_eq_some_iff g4 p 3).mpr rfl
            simp only [beq_self_eq_true, ↓reduceIte, hf3, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, hqRow_filt]
          · simp only [beq_iff_eq, hxp, ↓reduceIte]
            obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hxp
            simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
              List.filterMap_cons, List.filterMap_nil]
            by_cases h0 : u' = u₀
            · rw [h0]
              have hf0 : ((List.finRange 5).find? fun j => f j == Fin.castAdd m₂ u₀) = some 0 :=
                (find?_finRange_eq_some_iff f _ 0).mpr rfl
              have hg0 : ((List.finRange 4).find? fun j => g4 j == p.succAbove u₀) = some 0 :=
                (find?_finRange_eq_some_iff g4 _ 0).mpr rfl
              simp [hf0, hg0]
            · by_cases h1' : u' = u₁
              · rw [h1']
                have hf1 : ((List.finRange 5).find? fun j => f j == Fin.castAdd m₂ u₁) = some 1 :=
                  (find?_finRange_eq_some_iff f _ 1).mpr rfl
                have hg1 : ((List.finRange 4).find? fun j => g4 j == p.succAbove u₁) = some 1 :=
                  (find?_finRange_eq_some_iff g4 _ 1).mpr rfl
                simp [hf1, hg1]
              · by_cases h2' : u' = u₂
                · rw [h2']
                  have hf2 : ((List.finRange 5).find? fun j => f j == Fin.castAdd m₂ u₂) = some 2 :=
                    (find?_finRange_eq_some_iff f _ 2).mpr rfl
                  have hg2 : ((List.finRange 4).find? fun j => g4 j == p.succAbove u₂) = some 2 :=
                    (find?_finRange_eq_some_iff g4 _ 2).mpr rfl
                  simp [hf2, hg2]
                · have hfn : ((List.finRange 5).find? fun j => f j == Fin.castAdd m₂ u') = none := by
                    rw [find?_finRange_eq_none_iff f]; intro j hj
                    fin_cases j
                    · exact h0 (Fin.castAdd_injective m₁ m₂ hj.symm)
                    · exact h1' (Fin.castAdd_injective m₁ m₂ hj.symm)
                    · exact h2' (Fin.castAdd_injective m₁ m₂ hj.symm)
                    · have hv := congrArg Fin.val hj; simp [f] at hv; omega
                    · have hv := congrArg Fin.val hj; simp [f] at hv; omega
                  have hgn : ((List.finRange 4).find? fun j => g4 j == p.succAbove u') = none := by
                    rw [find?_finRange_eq_none_iff g4]; intro j hj
                    fin_cases j
                    · exact h0 (p.succAbove_right_injective hj.symm)
                    · exact h1' (p.succAbove_right_injective hj.symm)
                    · exact h2' (p.succAbove_right_injective hj.symm)
                    · exact (p.succAbove_ne u') hj.symm
                  simp [hfn, hgn]
      exact haux (R₁ (g4 ⟨i.val, by omega⟩))
    have hS4_eq := valid_rot4_equiv_rot4OfBits hS4_valid
    -- Helper for rows 3, 4 (same 2-piece flatMap as in two_two!)
    have hflat_two : ∀ {α β : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
        {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (F : α → List β)
        (hzero : ∀ z ∈ l, z ≠ a → z ≠ b → F z = []),
        IsCyclicShift (l.flatMap F) (F a ++ F b) := by
      intro α β _ l hnd a b ha hb hab F hzero
      have haux : ∀ {l : List α}, l.Nodup → a ∈ l → b ∈ l → (∀ z ∈ l, z ≠ a → z ≠ b → F z = []) →
          l.flatMap F = F a ++ F b ∨ l.flatMap F = F b ++ F a := by
        intro l hnd ha hb hz
        induction l with
        | nil => simp at ha
        | cons c cs ih =>
          rcases List.nodup_cons.mp hnd with ⟨hc_not, hcs⟩
          simp only [List.flatMap_cons]
          by_cases hca : c = a
          · subst hca; left
            have hb' : b ∈ cs := (List.mem_cons.mp hb).resolve_left hab.symm
            congr 1
            have h1 : ∀ bs : List α, bs.Nodup → b ∈ bs → (∀ z ∈ bs, z ≠ b → F z = []) → bs.flatMap F = F b := by
              intro bs hnb hmb hzb; induction bs with
              | nil => simp at hmb
              | cons d ds ihd =>
                rcases List.nodup_cons.mp hnb with ⟨hdn, hds⟩
                simp only [List.flatMap_cons]
                by_cases hdb : d = b
                · subst hdb; rw [List.flatMap_eq_nil_iff.mpr fun z hzd => hzb z (List.mem_cons_of_mem _ hzd) (fun h => hdn (h ▸ hzd)), List.append_nil]
                · rw [hzb d (List.mem_cons_self ..) hdb, List.nil_append]
                  exact ihd hds ((List.mem_cons.mp hmb).resolve_left (Ne.symm hdb)) (fun z hzd => hzb z (List.mem_cons_of_mem _ hzd))
            exact h1 cs hcs hb' (fun z hzc hzb => hz z (List.mem_cons_of_mem _ hzc) (fun h => hc_not (h ▸ hzc)) hzb)
          · by_cases hcb : c = b
            · subst hcb; right
              have ha' : a ∈ cs := (List.mem_cons.mp ha).resolve_left hab
              congr 1
              have h1 : ∀ bs : List α, bs.Nodup → a ∈ bs → (∀ z ∈ bs, z ≠ a → F z = []) → bs.flatMap F = F a := by
                intro bs hna hma hza; induction bs with
                | nil => simp at hma
                | cons d ds ihd =>
                  rcases List.nodup_cons.mp hna with ⟨hdn, hds⟩
                  simp only [List.flatMap_cons]
                  by_cases hda : d = a
                  · subst hda; rw [List.flatMap_eq_nil_iff.mpr fun z hzd => hza z (List.mem_cons_of_mem _ hzd) (fun h => hdn (h ▸ hzd)), List.append_nil]
                  · rw [hza d (List.mem_cons_self ..) hda, List.nil_append]
                    exact ihd hds ((List.mem_cons.mp hma).resolve_left (Ne.symm hda)) (fun z hzd => hza z (List.mem_cons_of_mem _ hzd))
              exact h1 cs hcs ha' (fun z hzc hza => hz z (List.mem_cons_of_mem _ hzc) hza (fun h => hc_not (h ▸ hzc)))
            · rw [hz c (List.mem_cons_self ..) hca hcb, List.nil_append]
              exact ih hcs ((List.mem_cons.mp ha).resolve_left (Ne.symm hca))
                ((List.mem_cons.mp hb).resolve_left (Ne.symm hcb))
                (fun z hzc => hz z (List.mem_cons_of_mem _ hzc))
      rcases haux hnd ha hb hzero with h | h
      · rw [h]; exact IsCyclicShift.refl _
      · rw [h]; exact isCyclicShift_iff_isRotated.mpr List.isRotated_append
    intro v
    fin_cases v
    · -- v = 0
      change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f ⟨(0 : Fin 3).val, by omega⟩) _
      rw [hleft_row 0]
      have hsh := (hS4_eq 0).flatMap (fun t => if t == 3 then [(3 : Fin 5), 4] else [t.castSucc])
      refine hsh.trans ?_
      simp only [rot4OfBits, join32Template]
      cases bit4 S4 0
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    · -- v = 1
      change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f ⟨(1 : Fin 3).val, by omega⟩) _
      rw [hleft_row 1]
      have hsh := (hS4_eq 1).flatMap (fun t => if t == 3 then [(3 : Fin 5), 4] else [t.castSucc])
      refine hsh.trans ?_
      simp only [rot4OfBits, join32Template]
      cases bit4 S4 1
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    · -- v = 2
      change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f ⟨(2 : Fin 3).val, by omega⟩) _
      rw [hleft_row 2]
      have hsh := (hS4_eq 2).flatMap (fun t => if t == 3 then [(3 : Fin 5), 4] else [t.castSucc])
      refine hsh.trans ?_
      simp only [rot4OfBits, join32Template]
      cases bit4 S4 2
      · exact ⟨2, by decide⟩
      · exact ⟨1, by decide⟩
    · -- v = 3 (w₀): [0, 1, 2, 4]
      have hf3 : f 3 = Fin.natAdd m₁ w₀ := rfl
      have hnot : ¬ (Fin.natAdd m₁ w₀).val < m₁ := by simp
      have hw_eq : (⟨(Fin.natAdd m₁ w₀).val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Fin.natAdd m₁ w₀).isLt⟩ : Fin m₂) = w₀ := by
        apply Fin.ext; simp
      change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f 3) _
      simp only [restrictRot]; rw [hf3]
      simp only [joinRot, hnot, ↓reduceDIte, hw_eq, List.filterMap_flatMap, join32Template]
      have hsh := hflat_two (h₂ (q.succAbove w₀)).1
        (((h₂ (q.succAbove w₀)).2 q).mpr (q.succAbove_ne w₀).symm)
        (((h₂ (q.succAbove w₀)).2 (q.succAbove w₁)).mpr (fun h => hwne (q.succAbove_right_injective h).symm))
        (q.succAbove_ne w₁).symm
        (fun y => List.filterMap (fun z => (List.finRange 5).find? fun j => f j == z)
          (if y == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
           else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q y))))
        (fun y hy hyq hy1 => by
          simp only [beq_iff_eq, hyq, ↓reduceIte]
          obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hyq
          have hw'0 : w' ≠ w₀ := fun h => ((h₂ (q.succAbove w₀)).2 _).mp hy (congrArg q.succAbove h)
          have hw'1 : w' ≠ w₁ := fun h => hy1 (congrArg q.succAbove h)
          simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
            List.filterMap_cons, List.filterMap_nil]
          have hnone : ((List.finRange 5).find? fun j => f j == Fin.natAdd m₁ w') = none := by
            rw [find?_finRange_eq_none_iff f]; intro j hj
            fin_cases j
            · have hv := congrArg Fin.val hj; simp [f] at hv; omega
            · have hv := congrArg Fin.val hj; simp [f] at hv; omega
            · have hv := congrArg Fin.val hj; simp [f] at hv; omega
            · exact hw'0 (Fin.natAdd_injective m₂ m₁ hj.symm)
            · exact hw'1 (Fin.natAdd_injective m₂ m₁ hj.symm)
          rw [hnone])
      have hFq : List.filterMap (fun z => (List.finRange 5).find? fun j => f j == z)
          (if q == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
           else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q q))) = [0, 1, 2] := by
        simp only [beq_self_eq_true, ↓reduceIte]; exact hpRow_filt
      have hF4 : List.filterMap (fun z => (List.finRange 5).find? fun j => f j == z)
          (if q.succAbove w₁ == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
           else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q (q.succAbove w₁)))) = [4] := by
        simp only [beq_iff_eq, q.succAbove_ne w₁, ↓reduceIte, predOfSuccAbove_succAbove,
          Option.map_some, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
        rw [(find?_finRange_eq_some_iff f (Fin.natAdd m₁ w₁) 4).mpr rfl]
      rw [hFq, hF4] at hsh; exact hsh
    · -- v = 4 (w₁): [0, 1, 2, 3]
      have hf4 : f 4 = Fin.natAdd m₁ w₁ := rfl
      have hnot : ¬ (Fin.natAdd m₁ w₁).val < m₁ := by simp
      have hw_eq : (⟨(Fin.natAdd m₁ w₁).val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hnot) (Fin.natAdd m₁ w₁).isLt⟩ : Fin m₂) = w₁ := by
        apply Fin.ext; simp
      change IsCyclicShift (restrictRot (joinRot R₁ p R₂ q) f 4) _
      simp only [restrictRot]; rw [hf4]
      simp only [joinRot, hnot, ↓reduceDIte, hw_eq, List.filterMap_flatMap, join32Template]
      have hsh := hflat_two (h₂ (q.succAbove w₁)).1
        (((h₂ (q.succAbove w₁)).2 q).mpr (q.succAbove_ne w₁).symm)
        (((h₂ (q.succAbove w₁)).2 (q.succAbove w₀)).mpr (fun h => hwne (q.succAbove_right_injective h)))
        (q.succAbove_ne w₀).symm
        (fun y => List.filterMap (fun z => (List.finRange 5).find? fun j => f j == z)
          (if y == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
           else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q y))))
        (fun y hy hyq hy0 => by
          simp only [beq_iff_eq, hyq, ↓reduceIte]
          obtain ⟨w', rfl⟩ := Fin.exists_succAbove_eq hyq
          have hw'1 : w' ≠ w₁ := fun h => ((h₂ (q.succAbove w₁)).2 _).mp hy (congrArg q.succAbove h)
          have hw'0 : w' ≠ w₀ := fun h => hy0 (congrArg q.succAbove h)
          simp only [predOfSuccAbove_succAbove, Option.map_some, Option.toList_some,
            List.filterMap_cons, List.filterMap_nil]
          have hnone : ((List.finRange 5).find? fun j => f j == Fin.natAdd m₁ w') = none := by
            rw [find?_finRange_eq_none_iff f]; intro j hj
            fin_cases j
            · have hv := congrArg Fin.val hj; simp [f] at hv; omega
            · have hv := congrArg Fin.val hj; simp [f] at hv; omega
            · have hv := congrArg Fin.val hj; simp [f] at hv; omega
            · exact hw'0 (Fin.natAdd_injective m₂ m₁ hj.symm)
            · exact hw'1 (Fin.natAdd_injective m₂ m₁ hj.symm)
          rw [hnone])
      have hFq : List.filterMap (fun z => (List.finRange 5).find? fun j => f j == z)
          (if q == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
           else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q q))) = [0, 1, 2] := by
        simp only [beq_self_eq_true, ↓reduceIte]; exact hpRow_filt
      have hF3 : List.filterMap (fun z => (List.finRange 5).find? fun j => f j == z)
          (if q.succAbove w₀ == q then List.map (Fin.castAdd m₂) (List.filterMap (predOfSuccAbove p) (R₁ p))
           else Option.toList (Option.map (Fin.natAdd m₁) (predOfSuccAbove q (q.succAbove w₀)))) = [3] := by
        simp only [beq_iff_eq, q.succAbove_ne w₀, ↓reduceIte, predOfSuccAbove_succAbove,
          Option.map_some, Option.toList_some, List.filterMap_cons, List.filterMap_nil]
        rw [(find?_finRange_eq_some_iff f (Fin.natAdd m₁ w₀) 3).mpr rfl]
      rw [hFq, hF3] at hsh; exact hsh
  -- Apply our 4-case lemma `join32Template_not_bad5`!
  have hvalid5 : IsValidRotSys (join32Template (bit4 S4 0) (bit4 S4 1) (bit4 S4 2)) :=
    rotEquiv_isValid heq_tpl (restrictRot_isValid (joinRot_isValid h₁ h₂) f)
  have hnb := join32Template_not_bad5 (bit4 S4 0) (bit4 S4 1) (bit4 S4 2) heven
  have hnot_tpl : ¬ (SubRotIso (join32Template (bit4 S4 0) (bit4 S4 1) (bit4 S4 2)) badRot5A ∨
                     SubRotIso (join32Template (bit4 S4 0) (bit4 S4 1) (bit4 S4 2)) badRot5B) := by
    rw [subRotIso_badRot5_iff hvalid5, hnb]; exact Bool.false_ne_true
  have htrans : ∀ B : RotSys 5, SubRotIso (restrictRot (joinRot R₁ p R₂ q) f) B →
      SubRotIso (join32Template (bit4 S4 0) (bit4 S4 1) (bit4 S4 2)) B := by
    rintro B ⟨h, rev, hrot⟩
    refine ⟨h, rev, ?_⟩
    cases rev
    · exact (heq_tpl.symm.restrict h).trans hrot
    · exact (heq_tpl.symm.reverse.restrict h).trans hrot
  exact ⟨fun h => hnot_tpl (Or.inl (htrans _ h)), fun h => hnot_tpl (Or.inr (htrans _ h))⟩

/-- **Universal Kynčl Realizability of `joinRot` (Section 4):**
Joining any two valid Kynčl-realizable rotation systems yields a Kynčl-realizable rotation system. -/
theorem joinRot_isKynclRealizable {m₁ m₂ : ℕ}
    {R₁ : RotSys (m₁ + 1)} {p : Fin (m₁ + 1)}
    {R₂ : RotSys (m₂ + 1)} {q : Fin (m₂ + 1)}
    (h₁ : IsValidRotSys R₁) (h₂ : IsValidRotSys R₂)
    (hK₁ : IsKynclRealizable R₁) (hK₂ : IsKynclRealizable R₂) :
    IsKynclRealizable (joinRot R₁ p R₂ q) := by
  -- Helper: sort a Finset of Fin m₁ by rowRank R₁ p!
  have hsort : ∀ {m : ℕ} (R : RotSys (m + 1)) (r : Fin (m + 1)) (hR : IsValidRotSys R)
      (S : Finset (Fin m)) (k : ℕ) (hcard : S.card = k),
      ∃ e : Fin k ↪ Fin m, (∀ i, e i ∈ S) ∧ ∀ i j : Fin k, i < j → rowRank R r (e i) < rowRank R r (e j) := by
    intro m R r hR S k hcard
    let img : Finset ℕ := S.image (rowRank R r)
    have hcard_img : img.card = k := by
      rw [Finset.card_image_of_injective _ (rowRank_injective hR), hcard]
    let g := img.orderEmbOfFin hcard_img
    have hmem : ∀ i : Fin k, ∃ u ∈ S, rowRank R r u = g i := fun i =>
      Finset.mem_image.mp (Finset.orderEmbOfFin_mem img hcard_img i)
    let eFun : Fin k → Fin m := fun i => (hmem i).choose
    have he_mem : ∀ i, eFun i ∈ S := fun i => (hmem i).choose_spec.1
    have he_rk : ∀ i, rowRank R r (eFun i) = g i := fun i => (hmem i).choose_spec.2
    have he_inj : Function.Injective eFun := fun a b h =>
      g.injective ((he_rk a).symm.trans ((congrArg (rowRank R r) h).trans (he_rk b)))
    exact ⟨⟨eFun, he_inj⟩, he_mem, fun i j hij => by
      change rowRank R r (eFun i) < rowRank R r (eFun j)
      rw [he_rk i, he_rk j]; exact g.strictMono hij⟩
  -- Helper: if SubRotIso (restrictRot R f) B holds for an injection f and range f = range f', then SubRotIso (restrictRot R f') B!
  have hreperm : ∀ {n k : ℕ} (R : RotSys n) (B : RotSys k) (f f' : Fin k ↪ Fin n),
      (∀ i, ∃ j, f' j = f i) → SubRotIso (restrictRot R f) B → SubRotIso (restrictRot R f') B := by
    intro n k R B f f' hcov ⟨h, rev, hrot⟩
    let τFun : Fin k → Fin k := fun i => (hcov i).choose
    have hτ_spec : ∀ i, f' (τFun i) = f i := fun i => (hcov i).choose_spec
    have hτ_inj : Function.Injective τFun := fun a b hab =>
      f.injective ((hτ_spec a).symm.trans ((congrArg f' hab).trans (hτ_spec b)))
    let τ : Fin k ↪ Fin k := ⟨τFun, hτ_inj⟩
    have hcomp : τ.trans f' = f := Function.Embedding.ext fun i => hτ_spec i
    refine ⟨h.trans τ, rev, ?_⟩
    cases rev <;> simpa [restrictRot_reverse, restrictRot_comp, Function.Embedding.trans_assoc, hcomp] using hrot
  -- Helper for splitting range f into left (Fin m₁) and right (Fin m₂) Finsets
  have hsplit_finset : ∀ {k : ℕ} (f : Fin k ↪ Fin (m₁ + m₂)),
      let L : Finset (Fin m₁) := (Finset.univ.filter fun u : Fin m₁ => ∃ i, f i = Fin.castAdd m₂ u)
      let R : Finset (Fin m₂) := (Finset.univ.filter fun w : Fin m₂ => ∃ i, f i = Fin.natAdd m₁ w)
      L.card + R.card = k ∧
      (∀ i : Fin k, (∃ u ∈ L, f i = Fin.castAdd m₂ u) ∨ (∃ w ∈ R, f i = Fin.natAdd m₁ w)) := by
    intro k f
    let L : Finset (Fin m₁) := Finset.univ.filter fun u : Fin m₁ => ∃ i, f i = Fin.castAdd m₂ u
    let R : Finset (Fin m₂) := Finset.univ.filter fun w : Fin m₂ => ∃ i, f i = Fin.natAdd m₁ w
    let S := Finset.univ.image f
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
    have hSu : S = L.image (Fin.castAdd m₂) ∪ R.image (Fin.natAdd m₁) := by
      ext z
      simp only [S, L, R, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hlt : (f i).val < m₁
        · left; refine ⟨⟨(f i).val, hlt⟩, ⟨i, Fin.ext rfl⟩, Fin.ext rfl⟩
        · right; refine ⟨⟨(f i).val - m₁, by omega⟩, ⟨i, Fin.ext (by simp; omega)⟩, Fin.ext (by simp; omega)⟩
      · rintro (⟨u, ⟨i, hi⟩, rfl⟩ | ⟨w, ⟨i, hi⟩, rfl⟩)
        · exact ⟨i, hi⟩
        · exact ⟨i, hi⟩
    have hdisj : Disjoint (L.image (Fin.castAdd m₂)) (R.image (Fin.natAdd m₁)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨w, _, h⟩
      have hv := congrArg Fin.val h; simp at hv; omega
    have hcard_eq : L.card + R.card = k := by
      rw [← hScard, hSu, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castAdd_injective m₁ m₂),
        Finset.card_image_of_injective _ (Fin.natAdd_injective m₂ m₁)]
    refine ⟨hcard_eq, fun i => ?_⟩
    by_cases hlt : (f i).val < m₁
    · left; exact ⟨⟨(f i).val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext rfl⟩, Fin.ext rfl⟩
    · right; exact ⟨⟨(f i).val - m₁, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext (by simp; omega)⟩, Fin.ext (by simp; omega)⟩
  -- Now rule out badRot4, badRot5A, badRot5B!
  have hno4 : ∀ {a b : ℕ} (Ra : RotSys (a + 1)) (pa : Fin (a + 1))
      (Rb : RotSys (b + 1)) (qb : Fin (b + 1)),
      IsValidRotSys Ra → IsValidRotSys Rb → IsKynclRealizable Ra → IsKynclRealizable Rb →
      ∀ f : Fin 4 ↪ Fin (a + b),
        let L := Finset.univ.filter fun u : Fin a => ∃ i, f i = Fin.castAdd b u
        2 ≤ L.card → ¬ SubRotIso (restrictRot (joinRot Ra pa Rb qb) f) badRot4 := by
    intro a b Ra pa Rb qb ha hb hKa _ f L hL2 hbad
    let R := Finset.univ.filter fun w : Fin b => ∃ i, f i = Fin.natAdd a w
    have hcard_LR : L.card + R.card = 4 := by
      -- Re-derive quickly
      let S := Finset.univ.image f
      have hScard : S.card = 4 := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have hSu : S = L.image (Fin.castAdd b) ∪ R.image (Fin.natAdd a) := by
        ext z; simp only [S, L, R, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hlt : (f i).val < a
          · left; exact ⟨⟨(f i).val, hlt⟩, ⟨i, Fin.ext rfl⟩, Fin.ext rfl⟩
          · right; exact ⟨⟨(f i).val - a, by omega⟩, ⟨i, Fin.ext (by simp; omega)⟩, Fin.ext (by simp; omega)⟩
        · rintro (⟨u, ⟨i, hi⟩, rfl⟩ | ⟨w, ⟨i, hi⟩, rfl⟩)
          · exact ⟨i, hi⟩
          · exact ⟨i, hi⟩
      have hdisj : Disjoint (L.image (Fin.castAdd b)) (R.image (Fin.natAdd a)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨w, _, h⟩
        have hv := congrArg Fin.val h; simp at hv; omega
      rw [← hScard, hSu, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castAdd_injective a b),
        Finset.card_image_of_injective _ (Fin.natAdd_injective b a)]
    have hL_cases : L.card = 4 ∨ L.card = 3 ∨ L.card = 2 := by omega
    rcases hL_cases with h4 | h3 | h2
    · -- (4, 0): reduces to Ra via restrictRot_joinRot_left!
      obtain ⟨eL, heL_mem, _⟩ := hsort Ra pa ha L 4 h4
      have hcov : ∀ i : Fin 4, ∃ j : Fin 4, (eL.trans (joinLeftEmb a b)) j = f i := by
        intro i
        have hlt : (f i).val < a := by
          by_contra hnot
          have hw : (⟨(f i).val - a, by omega⟩ : Fin b) ∈ R :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext (by simp; omega)⟩
          have : 0 < R.card := Finset.card_pos.mpr ⟨_, hw⟩
          omega
        let u : Fin a := ⟨(f i).val, hlt⟩
        have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext rfl⟩
        have hsurj : Finset.univ.image eL = L :=
          Finset.eq_of_subset_of_card_le (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact heL_mem j)
            (by rw [Finset.card_image_of_injective _ eL.injective, Finset.card_univ, Fintype.card_fin, h4])
        rcases Finset.mem_image.mp (hsurj.symm ▸ huL) with ⟨j, _, hj⟩
        exact ⟨j, Fin.ext (by simp [joinLeftEmb, hj, u])⟩
      have hbad' := hreperm (joinRot Ra pa Rb qb) badRot4 f (eL.trans (joinLeftEmb a b)) hcov hbad
      rw [restrictRot_joinRot_left] at hbad'
      rcases hbad' with ⟨h, rev, hrot⟩
      apply hKa.1
      refine ⟨h.trans (eL.trans pa.succAboveEmb), rev, ?_⟩
      cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot
    · -- (3, 1): reduces to Ra via restrictRot_joinRot_left_plus_one!
      have hR1 : R.card = 1 := by omega
      obtain ⟨eL, heL_mem, _⟩ := hsort Ra pa ha L 3 h3
      obtain ⟨w, hwR⟩ := Finset.card_eq_one.mp hR1
      let gJoin : Fin 4 ↪ Fin (a + b) :=
        ⟨fun i => if hi : i.val < 3 then Fin.castAdd b (eL ⟨i.val, hi⟩) else Fin.natAdd a w, by
          intro x y hxy
          by_cases hx : x.val < 3 <;> by_cases hy : y.val < 3
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Fin.ext (by have := congrArg Fin.val (eL.injective (Fin.castAdd_injective a b hxy)); simpa using this)
          · simp only [hx, hy, ↓reduceDIte] at hxy; have hv := congrArg Fin.val hxy; simp at hv; omega
          · simp only [hx, hy, ↓reduceDIte] at hxy; have hv := congrArg Fin.val hxy; simp at hv; omega
          · exact Fin.ext (by omega)⟩
      have hcov : ∀ i : Fin 4, ∃ j : Fin 4, gJoin j = f i := by
        intro i
        by_cases hlt : (f i).val < a
        · let u : Fin a := ⟨(f i).val, hlt⟩
          have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext rfl⟩
          have hsurj : Finset.univ.image eL = L :=
            Finset.eq_of_subset_of_card_le (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact heL_mem j)
              (by rw [Finset.card_image_of_injective _ eL.injective, Finset.card_univ, Fintype.card_fin, h3])
          rcases Finset.mem_image.mp (hsurj.symm ▸ huL) with ⟨j, _, hj⟩
          exact ⟨⟨j.val, by omega⟩, Fin.ext (by
            change (if hi : j.val < 3 then Fin.castAdd b (eL ⟨j.val, hi⟩) else Fin.natAdd a w).val = (f i).val
            simp [j.isLt, hj, u])⟩
        · let w' : Fin b := ⟨(f i).val - a, by omega⟩
          have hw'R : w' ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext (by simp [w']; omega)⟩
          have hweq : w' = w := Finset.mem_singleton.mp (hwR ▸ hw'R)
          exact ⟨3, Fin.ext (by
            change (Fin.natAdd a w).val = (f i).val
            rw [← hweq]; simp [w']; omega)⟩
      have hbad' := hreperm (joinRot Ra pa Rb qb) badRot4 f gJoin hcov hbad
      let gR1 : Fin 4 ↪ Fin (a + 1) :=
        ⟨fun i => if hi : i.val < 3 then pa.succAbove (eL ⟨i.val, hi⟩) else pa, by
          intro x y hxy
          by_cases hx : x.val < 3 <;> by_cases hy : y.val < 3
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Fin.ext (by have := congrArg Fin.val (eL.injective (pa.succAbove_right_injective hxy)); simpa using this)
          · simp only [hx, hy, ↓reduceDIte] at hxy; exact False.elim (pa.succAbove_ne _ hxy)
          · simp only [hx, hy, ↓reduceDIte] at hxy; exact False.elim (pa.succAbove_ne _ hxy.symm)
          · exact Fin.ext (by omega)⟩
      have hlp1 := restrictRot_joinRot_left_plus_one (p := pa) (q := qb) ha hb eL w
      rw [hlp1] at hbad'
      rcases hbad' with ⟨h, rev, hrot⟩
      apply hKa.1
      refine ⟨h.trans gR1, rev, ?_⟩
      cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot
    · -- (2, 2): reduces to fixed 4-vertex system ![123, 023, 301, 201], which has isBad4Fast = false!
      have hR2 : R.card = 2 := by omega
      obtain ⟨eL, heL_mem, heL_ord⟩ := hsort Ra pa ha L 2 h2
      obtain ⟨eR, heR_mem, heR_ord⟩ := hsort Rb qb hb R 2 hR2
      have hu : rowRank Ra pa (eL 0) < rowRank Ra pa (eL 1) := heL_ord 0 1 (by decide)
      have hw : rowRank Rb qb (eR 0) < rowRank Rb qb (eR 1) := heR_ord 0 1 (by decide)
      let f22 : Fin 4 ↪ Fin (a + b) :=
        ⟨![Fin.castAdd b (eL 0), Fin.castAdd b (eL 1), Fin.natAdd a (eR 0), Fin.natAdd a (eR 1)], by
          have hu_ne : eL 0 ≠ eL 1 := fun h => by rw [h] at hu; exact lt_irrefl _ hu
          have hw_ne : eR 0 ≠ eR 1 := fun h => by rw [h] at hw; exact lt_irrefl _ hw
          intro x y hxy
          fin_cases x <;> fin_cases y <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hxy <;>
            first
            | rfl
            | exact False.elim (hu_ne (Fin.castAdd_injective a b hxy))
            | exact False.elim (hu_ne (Fin.castAdd_injective a b hxy.symm))
            | exact False.elim (hw_ne (Fin.natAdd_injective b a hxy))
            | exact False.elim (hw_ne (Fin.natAdd_injective b a hxy.symm))
            | (exfalso; have hv := congrArg Fin.val hxy; simp at hv; omega)⟩
      have hcov : ∀ i : Fin 4, ∃ j : Fin 4, f22 j = f i := by
        intro i
        by_cases hlt : (f i).val < a
        · let u : Fin a := ⟨(f i).val, hlt⟩
          have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext rfl⟩
          have hsurj : Finset.univ.image eL = L :=
            Finset.eq_of_subset_of_card_le (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact heL_mem j)
              (by rw [Finset.card_image_of_injective _ eL.injective, Finset.card_univ, Fintype.card_fin, h2])
          rcases Finset.mem_image.mp (hsurj.symm ▸ huL) with ⟨j, _, hj⟩
          fin_cases j
          · change eL 0 = u at hj
            exact ⟨0, Fin.ext (by change (Fin.castAdd b (eL 0)).val = (f i).val; simp [hj, u])⟩
          · change eL 1 = u at hj
            exact ⟨1, Fin.ext (by change (Fin.castAdd b (eL 1)).val = (f i).val; simp [hj, u])⟩
        · let w : Fin b := ⟨(f i).val - a, by omega⟩
          have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext (by simp [w]; omega)⟩
          have hsurj : Finset.univ.image eR = R :=
            Finset.eq_of_subset_of_card_le (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact heR_mem j)
              (by rw [Finset.card_image_of_injective _ eR.injective, Finset.card_univ, Fintype.card_fin, hR2])
          rcases Finset.mem_image.mp (hsurj.symm ▸ hwR) with ⟨j, _, hj⟩
          fin_cases j
          · change eR 0 = w at hj
            exact ⟨2, Fin.ext (by change (Fin.natAdd a (eR 0)).val = (f i).val; simp [hj, w]; omega)⟩
          · change eR 1 = w at hj
            exact ⟨3, Fin.ext (by change (Fin.natAdd a (eR 1)).val = (f i).val; simp [hj, w]; omega)⟩
      have hbad' := hreperm (joinRot Ra pa Rb qb) badRot4 f f22 hcov hbad
      have h22_eq := restrictRot_joinRot_two_two ha hb hu hw
      let M22 : RotSys 4 := fun | 0 => [1, 2, 3] | 1 => [0, 2, 3] | 2 => [3, 0, 1] | 3 => [2, 0, 1]
      have hbadM : SubRotIso M22 badRot4 := by
        rcases hbad' with ⟨h, rev, hrot⟩
        refine ⟨h, rev, ?_⟩
        cases rev
        · exact (h22_eq.symm.restrict h).trans hrot
        · exact (h22_eq.symm.reverse.restrict h).trans hrot
      have hM_valid : IsValidRotSys M22 := by intro v; fin_cases v <;> decide
      have htrue := (subRotIso_badRot4_iff hM_valid).mp hbadM
      exact Bool.false_ne_true ((by decide : isBad4Fast M22 = false).symm.trans htrue)
  -- Same half-split helper for 5-vertex forbidden systems (L.card ≥ 3: cases (5,0), (4,1), (3,2)!)
  have hno5 : ∀ {a b : ℕ} (Ra : RotSys (a + 1)) (pa : Fin (a + 1))
      (Rb : RotSys (b + 1)) (qb : Fin (b + 1)),
      IsValidRotSys Ra → IsValidRotSys Rb → IsKynclRealizable Ra → IsKynclRealizable Rb →
      ∀ (f : Fin 5 ↪ Fin (a + b)) (B : RotSys 5),
        (B = badRot5A ∨ B = badRot5B) →
        let L := Finset.univ.filter fun u : Fin a => ∃ i, f i = Fin.castAdd b u
        3 ≤ L.card → ¬ SubRotIso (restrictRot (joinRot Ra pa Rb qb) f) B := by
    intro a b Ra pa Rb qb ha hb hKa _ f B hB L hL3 hbad
    let R := Finset.univ.filter fun w : Fin b => ∃ i, f i = Fin.natAdd a w
    have hcard_LR : L.card + R.card = 5 := by
      let S := Finset.univ.image f
      have hScard : S.card = 5 := by
        rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
      have hSu : S = L.image (Fin.castAdd b) ∪ R.image (Fin.natAdd a) := by
        ext z; simp only [S, L, R, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨i, rfl⟩
          by_cases hlt : (f i).val < a
          · left; exact ⟨⟨(f i).val, hlt⟩, ⟨i, Fin.ext rfl⟩, Fin.ext rfl⟩
          · right; exact ⟨⟨(f i).val - a, by omega⟩, ⟨i, Fin.ext (by simp; omega)⟩, Fin.ext (by simp; omega)⟩
        · rintro (⟨u, ⟨i, hi⟩, rfl⟩ | ⟨w, ⟨i, hi⟩, rfl⟩)
          · exact ⟨i, hi⟩
          · exact ⟨i, hi⟩
      have hdisj : Disjoint (L.image (Fin.castAdd b)) (R.image (Fin.natAdd a)) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨w, _, h⟩
        have hv := congrArg Fin.val h; simp at hv; omega
      rw [← hScard, hSu, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castAdd_injective a b),
        Finset.card_image_of_injective _ (Fin.natAdd_injective b a)]
    have hL_cases : L.card = 5 ∨ L.card = 4 ∨ L.card = 3 := by omega
    rcases hL_cases with h5 | h4 | h3
    · -- (5, 0)
      obtain ⟨eL, heL_mem, _⟩ := hsort Ra pa ha L 5 h5
      have hcov : ∀ i : Fin 5, ∃ j : Fin 5, (eL.trans (joinLeftEmb a b)) j = f i := by
        intro i
        have hlt : (f i).val < a := by
          by_contra hnot
          have hw : (⟨(f i).val - a, by omega⟩ : Fin b) ∈ R :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext (by simp; omega)⟩
          have : 0 < R.card := Finset.card_pos.mpr ⟨_, hw⟩; omega
        let u : Fin a := ⟨(f i).val, hlt⟩
        have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext rfl⟩
        have hsurj : Finset.univ.image eL = L :=
          Finset.eq_of_subset_of_card_le (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact heL_mem j)
            (by rw [Finset.card_image_of_injective _ eL.injective, Finset.card_univ, Fintype.card_fin, h5])
        rcases Finset.mem_image.mp (hsurj.symm ▸ huL) with ⟨j, _, hj⟩
        exact ⟨j, Fin.ext (by simp [joinLeftEmb, hj, u])⟩
      have hbad' := hreperm (joinRot Ra pa Rb qb) B f (eL.trans (joinLeftEmb a b)) hcov hbad
      rw [restrictRot_joinRot_left] at hbad'
      rcases hbad' with ⟨h, rev, hrot⟩
      have hsub : SubRotIso Ra B := ⟨h.trans (eL.trans pa.succAboveEmb), rev, by
        cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot⟩
      rcases hB with rfl | rfl
      · exact hKa.2.1 hsub
      · exact hKa.2.2 hsub
    · -- (4, 1)
      have hR1 : R.card = 1 := by omega
      obtain ⟨eL, heL_mem, _⟩ := hsort Ra pa ha L 4 h4
      obtain ⟨w, hwR⟩ := Finset.card_eq_one.mp hR1
      let gJoin : Fin 5 ↪ Fin (a + b) :=
        ⟨fun i => if hi : i.val < 4 then Fin.castAdd b (eL ⟨i.val, hi⟩) else Fin.natAdd a w, by
          intro x y hxy
          by_cases hx : x.val < 4 <;> by_cases hy : y.val < 4
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Fin.ext (by have := congrArg Fin.val (eL.injective (Fin.castAdd_injective a b hxy)); simpa using this)
          · simp only [hx, hy, ↓reduceDIte] at hxy; have hv := congrArg Fin.val hxy; simp at hv; omega
          · simp only [hx, hy, ↓reduceDIte] at hxy; have hv := congrArg Fin.val hxy; simp at hv; omega
          · exact Fin.ext (by omega)⟩
      have hcov : ∀ i : Fin 5, ∃ j : Fin 5, gJoin j = f i := by
        intro i
        by_cases hlt : (f i).val < a
        · let u : Fin a := ⟨(f i).val, hlt⟩
          have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext rfl⟩
          have hsurj : Finset.univ.image eL = L :=
            Finset.eq_of_subset_of_card_le (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact heL_mem j)
              (by rw [Finset.card_image_of_injective _ eL.injective, Finset.card_univ, Fintype.card_fin, h4])
          rcases Finset.mem_image.mp (hsurj.symm ▸ huL) with ⟨j, _, hj⟩
          exact ⟨⟨j.val, by omega⟩, Fin.ext (by
            change (if hi : j.val < 4 then Fin.castAdd b (eL ⟨j.val, hi⟩) else Fin.natAdd a w).val = (f i).val
            simp [j.isLt, hj, u])⟩
        · let w' : Fin b := ⟨(f i).val - a, by omega⟩
          have hw'R : w' ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext (by simp [w']; omega)⟩
          have hweq : w' = w := Finset.mem_singleton.mp (hwR ▸ hw'R)
          exact ⟨4, Fin.ext (by
            change (Fin.natAdd a w).val = (f i).val
            rw [← hweq]; simp [w']; omega)⟩
      have hbad' := hreperm (joinRot Ra pa Rb qb) B f gJoin hcov hbad
      rw [restrictRot_joinRot_left_plus_one ha hb eL w] at hbad'
      rcases hbad' with ⟨h, rev, hrot⟩
      have hsub : SubRotIso Ra B := ⟨h.trans _, rev, by
        cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot⟩
      rcases hB with rfl | rfl
      · exact hKa.2.1 hsub
      · exact hKa.2.2 hsub
    · -- (3, 2): our 4-case theorem!
      have hR2 : R.card = 2 := by omega
      obtain ⟨eL, heL_mem, heL_ord⟩ := hsort Ra pa ha L 3 h3
      obtain ⟨eR, heR_mem, heR_ord⟩ := hsort Rb qb hb R 2 hR2
      have hu01 : rowRank Ra pa (eL 0) < rowRank Ra pa (eL 1) := heL_ord 0 1 (by decide)
      have hu12 : rowRank Ra pa (eL 1) < rowRank Ra pa (eL 2) := heL_ord 1 2 (by decide)
      have hw : rowRank Rb qb (eR 0) < rowRank Rb qb (eR 1) := heR_ord 0 1 (by decide)
      let f32 : Fin 5 ↪ Fin (a + b) :=
        ⟨![Fin.castAdd b (eL 0), Fin.castAdd b (eL 1), Fin.castAdd b (eL 2), Fin.natAdd a (eR 0), Fin.natAdd a (eR 1)], by
          have h01 : eL 0 ≠ eL 1 := fun h => by rw [h] at hu01; exact lt_irrefl _ hu01
          have h12 : eL 1 ≠ eL 2 := fun h => by rw [h] at hu12; exact lt_irrefl _ hu12
          have h02 : eL 0 ≠ eL 2 := fun h => by rw [h] at hu01; exact lt_irrefl _ (lt_trans hu01 hu12)
          have hwne : eR 0 ≠ eR 1 := fun h => by rw [h] at hw; exact lt_irrefl _ hw
          intro x y hxy
          fin_cases x <;> fin_cases y <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hxy <;>
            first
            | rfl
            | exact False.elim (h01 (Fin.castAdd_injective a b hxy))
            | exact False.elim (h01 (Fin.castAdd_injective a b hxy.symm))
            | exact False.elim (h12 (Fin.castAdd_injective a b hxy))
            | exact False.elim (h12 (Fin.castAdd_injective a b hxy.symm))
            | exact False.elim (h02 (Fin.castAdd_injective a b hxy))
            | exact False.elim (h02 (Fin.castAdd_injective a b hxy.symm))
            | exact False.elim (hwne (Fin.natAdd_injective b a hxy))
            | exact False.elim (hwne (Fin.natAdd_injective b a hxy.symm))
            | (exfalso; have hv := congrArg Fin.val hxy; simp at hv; omega)⟩
      have hcov : ∀ i : Fin 5, ∃ j : Fin 5, f32 j = f i := by
        intro i
        by_cases hlt : (f i).val < a
        · let u : Fin a := ⟨(f i).val, hlt⟩
          have huL : u ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext rfl⟩
          have hsurj : Finset.univ.image eL = L :=
            Finset.eq_of_subset_of_card_le (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact heL_mem j)
              (by rw [Finset.card_image_of_injective _ eL.injective, Finset.card_univ, Fintype.card_fin, h3])
          rcases Finset.mem_image.mp (hsurj.symm ▸ huL) with ⟨j, _, hj⟩
          fin_cases j
          · change eL 0 = u at hj
            exact ⟨0, Fin.ext (by change (Fin.castAdd b (eL 0)).val = (f i).val; simp [hj, u])⟩
          · change eL 1 = u at hj
            exact ⟨1, Fin.ext (by change (Fin.castAdd b (eL 1)).val = (f i).val; simp [hj, u])⟩
          · change eL 2 = u at hj
            exact ⟨2, Fin.ext (by change (Fin.castAdd b (eL 2)).val = (f i).val; simp [hj, u])⟩
        · let w : Fin b := ⟨(f i).val - a, by omega⟩
          have hwR : w ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, Fin.ext (by simp [w]; omega)⟩
          have hsurj : Finset.univ.image eR = R :=
            Finset.eq_of_subset_of_card_le (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact heR_mem j)
              (by rw [Finset.card_image_of_injective _ eR.injective, Finset.card_univ, Fintype.card_fin, hR2])
          rcases Finset.mem_image.mp (hsurj.symm ▸ hwR) with ⟨j, _, hj⟩
          fin_cases j
          · change eR 0 = w at hj
            exact ⟨3, Fin.ext (by change (Fin.natAdd a (eR 0)).val = (f i).val; simp [hj, w]; omega)⟩
          · change eR 1 = w at hj
            exact ⟨4, Fin.ext (by change (Fin.natAdd a (eR 1)).val = (f i).val; simp [hj, w]; omega)⟩
      have hbad' := hreperm (joinRot Ra pa Rb qb) B f f32 hcov hbad
      have ⟨hnoA, hnoB⟩ := restrictRot_joinRot_three_two ha hb hKa hu01 hu12 hw
      rcases hB with rfl | rfl
      · exact hnoA hbad'
      · exact hnoB hbad'
  -- Assemble all 3 conjuncts of IsKynclRealizable (joinRot R₁ p R₂ q) by symmetry!
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, rev, hrot⟩
    have hsp := hsplit_finset f
    let L := Finset.univ.filter fun u : Fin m₁ => ∃ i, f i = Fin.castAdd m₂ u
    let R := Finset.univ.filter fun w : Fin m₂ => ∃ i, f i = Fin.natAdd m₁ w
    by_cases hL2 : 2 ≤ L.card
    · exact hno4 R₁ p R₂ q h₁ h₂ hK₁ hK₂ f hL2 ⟨Function.Embedding.refl _, rev, by
        cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot⟩
    · have hR2 : 2 ≤ R.card := by have hcard : L.card + R.card = 4 := hsp.1; omega
      have hrot_sw : RotEquiv (restrictRot (if rev then reverseRot (joinRot R₂ q R₁ p) else joinRot R₂ q R₁ p)
          (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding)) badRot4 := by
        rw [← joinRot_swap R₁ p R₂ q]
        have hcomp : (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding).trans (swapSumEquiv m₂ m₁).toEmbedding = f := by ext i; simp
        cases rev <;> simpa [restrictRot_reverse, restrictRot_comp, hcomp] using hrot
      exact hno4 R₂ q R₁ p h₂ h₁ hK₂ hK₁ (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding)
        (by
          refine le_trans hR2 (Finset.card_le_card fun w hw => ?_)
          rcases (Finset.mem_filter.mp hw).2 with ⟨i, hi⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_⟩
          simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hi]
          apply (swapSumEquiv m₂ m₁).injective; simp [swapSumEquiv, finSumFinEquiv])
        ⟨Function.Embedding.refl _, rev, by
          cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot_sw⟩
  · -- ¬ SubRotIso ... badRot5A
    rintro ⟨f, rev, hrot⟩
    have hsp := hsplit_finset f
    let L := Finset.univ.filter fun u : Fin m₁ => ∃ i, f i = Fin.castAdd m₂ u
    let R := Finset.univ.filter fun w : Fin m₂ => ∃ i, f i = Fin.natAdd m₁ w
    by_cases hL3 : 3 ≤ L.card
    · exact hno5 R₁ p R₂ q h₁ h₂ hK₁ hK₂ f badRot5A (Or.inl rfl) hL3
        ⟨Function.Embedding.refl _, rev, by cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot⟩
    · have hR3 : 3 ≤ R.card := by have hcard : L.card + R.card = 5 := hsp.1; omega
      have hrot_sw : RotEquiv (restrictRot (if rev then reverseRot (joinRot R₂ q R₁ p) else joinRot R₂ q R₁ p)
          (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding)) badRot5A := by
        rw [← joinRot_swap R₁ p R₂ q]
        have hcomp : (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding).trans (swapSumEquiv m₂ m₁).toEmbedding = f := by ext i; simp
        cases rev <;> simpa [restrictRot_reverse, restrictRot_comp, hcomp] using hrot
      exact hno5 R₂ q R₁ p h₂ h₁ hK₂ hK₁ (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding) badRot5A (Or.inl rfl)
        (by
          refine le_trans hR3 (Finset.card_le_card fun w hw => ?_)
          rcases (Finset.mem_filter.mp hw).2 with ⟨i, hi⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_⟩
          simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hi]
          apply (swapSumEquiv m₂ m₁).injective; simp [swapSumEquiv, finSumFinEquiv])
        ⟨Function.Embedding.refl _, rev, by cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot_sw⟩
  · -- ¬ SubRotIso ... badRot5B
    rintro ⟨f, rev, hrot⟩
    have hsp := hsplit_finset f
    let L := Finset.univ.filter fun u : Fin m₁ => ∃ i, f i = Fin.castAdd m₂ u
    let R := Finset.univ.filter fun w : Fin m₂ => ∃ i, f i = Fin.natAdd m₁ w
    by_cases hL3 : 3 ≤ L.card
    · exact hno5 R₁ p R₂ q h₁ h₂ hK₁ hK₂ f badRot5B (Or.inr rfl) hL3
        ⟨Function.Embedding.refl _, rev, by cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot⟩
    · have hR3 : 3 ≤ R.card := by have hcard : L.card + R.card = 5 := hsp.1; omega
      have hrot_sw : RotEquiv (restrictRot (if rev then reverseRot (joinRot R₂ q R₁ p) else joinRot R₂ q R₁ p)
          (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding)) badRot5B := by
        rw [← joinRot_swap R₁ p R₂ q]
        have hcomp : (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding).trans (swapSumEquiv m₂ m₁).toEmbedding = f := by ext i; simp
        cases rev <;> simpa [restrictRot_reverse, restrictRot_comp, hcomp] using hrot
      exact hno5 R₂ q R₁ p h₂ h₁ hK₂ hK₁ (f.trans (swapSumEquiv m₂ m₁).symm.toEmbedding) badRot5B (Or.inr rfl)
        (by
          refine le_trans hR3 (Finset.card_le_card fun w hw => ?_)
          rcases (Finset.mem_filter.mp hw).2 with ⟨i, hi⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ?_⟩
          simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, hi]
          apply (swapSumEquiv m₂ m₁).injective; simp [swapSumEquiv, finSumFinEquiv])
        ⟨Function.Embedding.refl _, rev, by cases rev <;> simpa [restrictRot_reverse, restrictRot_comp] using hrot_sw⟩

set_option maxHeartbeats 600000 in
/-- Exact crossing characterization of `joinRot R₁ p R₂ q`, for valid `R₁` and `R₂`, across all 6 endpoint patterns:
(1) left-left vs left-left inherited from `R₁`,
(2) right-right vs right-right inherited from `R₂`,
(3) left-left vs cross-edge inherited from `R₁` spoke to `p`,
(4) right-right vs cross-edge inherited from `R₂` spoke to `q`,
(5) cross-edge `(u₀, w₀)` vs cross-edge `(u₁, w₁)` iff `u₀ ≠ u₁`, `w₀ ≠ w₁`, and
`(rowRank R₁ p u₀ < rowRank R₁ p u₁) ↔ (rowRank R₂ q w₀ < rowRank R₂ q w₁)`,
(6) a left-left edge never crosses a right-right edge. -/
theorem joinRot_rotCross_cases {m₁ m₂ : ℕ}
    {R₁ : RotSys (m₁ + 1)} {p : Fin (m₁ + 1)}
    {R₂ : RotSys (m₂ + 1)} {q : Fin (m₂ + 1)}
    (h₁ : IsValidRotSys R₁) (h₂ : IsValidRotSys R₂) :
    -- (1) Left-left vs left-left
    (∀ (u₁ u₂ u₃ u₄ : Fin m₁) (h12 : u₁ ≠ u₂) (h34 : u₃ ≠ u₄),
      rotCross (joinRot R₁ p R₂ q)
        (mkEdge (Fin.castAdd m₂ u₁) (Fin.castAdd m₂ u₂) (fun h => h12 (Fin.castAdd_injective m₁ m₂ h)))
        (mkEdge (Fin.castAdd m₂ u₃) (Fin.castAdd m₂ u₄) (fun h => h34 (Fin.castAdd_injective m₁ m₂ h))) ↔
      rotCross R₁
        (mkEdge (p.succAbove u₁) (p.succAbove u₂) (fun h => h12 (p.succAbove_right_injective h)))
        (mkEdge (p.succAbove u₃) (p.succAbove u₄) (fun h => h34 (p.succAbove_right_injective h)))) ∧
    -- (2) Right-right vs right-right
    (∀ (w₁ w₂ w₃ w₄ : Fin m₂) (h12 : w₁ ≠ w₂) (h34 : w₃ ≠ w₄),
      rotCross (joinRot R₁ p R₂ q)
        (mkEdge (Fin.natAdd m₁ w₁) (Fin.natAdd m₁ w₂) (fun h => h12 (Fin.natAdd_injective m₂ m₁ h)))
        (mkEdge (Fin.natAdd m₁ w₃) (Fin.natAdd m₁ w₄) (fun h => h34 (Fin.natAdd_injective m₂ m₁ h))) ↔
      rotCross R₂
        (mkEdge (q.succAbove w₁) (q.succAbove w₂) (fun h => h12 (q.succAbove_right_injective h)))
        (mkEdge (q.succAbove w₃) (q.succAbove w₄) (fun h => h34 (q.succAbove_right_injective h)))) ∧
    -- (3) Left-left vs cross-edge (u₃, w)
    (∀ (u₁ u₂ u₃ : Fin m₁) (w : Fin m₂) (h12 : u₁ ≠ u₂),
      rotCross (joinRot R₁ p R₂ q)
        (mkEdge (Fin.castAdd m₂ u₁) (Fin.castAdd m₂ u₂) (fun h => h12 (Fin.castAdd_injective m₁ m₂ h)))
        (mkEdge (Fin.castAdd m₂ u₃) (Fin.natAdd m₁ w) (fun h => by have := congrArg Fin.val h; simp at this; omega)) ↔
      rotCross R₁
        (mkEdge (p.succAbove u₁) (p.succAbove u₂) (fun h => h12 (p.succAbove_right_injective h)))
        (mkEdge (p.succAbove u₃) p (p.succAbove_ne u₃))) ∧
    -- (4) Right-right vs cross-edge (u, w₃)
    (∀ (w₁ w₂ w₃ : Fin m₂) (u : Fin m₁) (h12 : w₁ ≠ w₂),
      rotCross (joinRot R₁ p R₂ q)
        (mkEdge (Fin.natAdd m₁ w₁) (Fin.natAdd m₁ w₂) (fun h => h12 (Fin.natAdd_injective m₂ m₁ h)))
        (mkEdge (Fin.castAdd m₂ u) (Fin.natAdd m₁ w₃) (fun h => by have := congrArg Fin.val h; simp at this; omega)) ↔
      rotCross R₂
        (mkEdge (q.succAbove w₁) (q.succAbove w₂) (fun h => h12 (q.succAbove_right_injective h)))
        (mkEdge (q.succAbove w₃) q (q.succAbove_ne w₃))) ∧
    -- (5) Cross-edge (u₀, w₀) vs cross-edge (u₁, w₁)
    (∀ (u₀ u₁ : Fin m₁) (w₀ w₁ : Fin m₂),
      rotCross (joinRot R₁ p R₂ q)
        (mkEdge (Fin.castAdd m₂ u₀) (Fin.natAdd m₁ w₀) (fun h => by have := congrArg Fin.val h; simp at this; omega))
        (mkEdge (Fin.castAdd m₂ u₁) (Fin.natAdd m₁ w₁) (fun h => by have := congrArg Fin.val h; simp at this; omega)) ↔
      (u₀ ≠ u₁ ∧ w₀ ≠ w₁ ∧ (rowRank R₁ p u₀ < rowRank R₁ p u₁ ↔ rowRank R₂ q w₀ < rowRank R₂ q w₁))) ∧
    -- (6) Left-left vs right-right NEVER cross!
    (∀ (u₁ u₂ : Fin m₁) (w₁ w₂ : Fin m₂) (hu : u₁ ≠ u₂) (hw : w₁ ≠ w₂),
      ¬ rotCross (joinRot R₁ p R₂ q)
        (mkEdge (Fin.castAdd m₂ u₁) (Fin.castAdd m₂ u₂) (fun h => hu (Fin.castAdd_injective m₁ m₂ h)))
        (mkEdge (Fin.natAdd m₁ w₁) (Fin.natAdd m₁ w₂) (fun h => hw (Fin.natAdd_injective m₂ m₁ h)))) := by
  -- Helper: given a 4-vertex injection g : Fin 4 ↪ Fin n covering disjoint edges e₁, e₂,
  -- rotCross R e₁ e₂ ↔ rotCross (restrictRot R g) on preimage edges!
  have hrc_pull : ∀ {n : ℕ} (R : RotSys n) (g : Fin 4 ↪ Fin n) (a b c d : Fin 4)
      (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d),
      rotCross R
        (mkEdge (g a) (g b) (fun h => hab (g.injective h)))
        (mkEdge (g c) (g d) (fun h => hcd (g.injective h))) ↔
      rotCross (restrictRot R g) (mkEdge a b hab) (mkEdge c d hcd) := by
    intro n R g a b c d hab hcd hac had hbc hbd
    have hmk_ep : ∀ {N : ℕ} (x y : Fin N) (h : x ≠ y),
        ((mkEdge x y h).1.1 = x ∧ (mkEdge x y h).1.2 = y) ∨
        ((mkEdge x y h).1.1 = y ∧ (mkEdge x y h).1.2 = x) := fun x y h => by
      unfold mkEdge; split_ifs <;> simp
    constructor
    · rintro ⟨f, hf, h1, h2⟩
      have hcov : ∀ i : Fin 4, ∃ j : Fin 4, g j = f i := by
        intro i
        have hp1 := hmk_ep (g a) (g b) (fun h => hab (g.injective h))
        have hp2 := hmk_ep (g c) (g d) (fun h => hcd (g.injective h))
        fin_cases i
        · rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> rcases hp1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨a, e1.symm.trans h⟩
          · exact ⟨b, e1.symm.trans h⟩
          · exact ⟨b, e2.symm.trans h⟩
          · exact ⟨a, e2.symm.trans h⟩
        · rcases h2 with ⟨h, _⟩ | ⟨_, h⟩ <;> rcases hp2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨c, e1.symm.trans h⟩
          · exact ⟨d, e1.symm.trans h⟩
          · exact ⟨d, e2.symm.trans h⟩
          · exact ⟨c, e2.symm.trans h⟩
        · rcases h1 with ⟨_, h⟩ | ⟨h, _⟩ <;> rcases hp1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨b, e2.symm.trans h⟩
          · exact ⟨a, e2.symm.trans h⟩
          · exact ⟨a, e1.symm.trans h⟩
          · exact ⟨b, e1.symm.trans h⟩
        · rcases h2 with ⟨_, h⟩ | ⟨h, _⟩ <;> rcases hp2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact ⟨d, e2.symm.trans h⟩
          · exact ⟨c, e2.symm.trans h⟩
          · exact ⟨c, e1.symm.trans h⟩
          · exact ⟨d, e1.symm.trans h⟩
      let hEmb : Fin 4 ↪ Fin 4 := ⟨fun i => (hcov i).choose, fun x y hxy =>
        f.injective ((hcov x).choose_spec.symm.trans ((congrArg g hxy).trans (hcov y).choose_spec))⟩
      have hcomp : hEmb.trans g = f := Function.Embedding.ext fun i => (hcov i).choose_spec
      refine ⟨hEmb, by rwa [restrictRot_comp, hcomp], ?_, ?_⟩
      · have hp1 := hmk_ep (g a) (g b) (fun h => hab (g.injective h))
        have hq1 := hmk_ep a b hab
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hp1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
        rcases hq1 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · left; exact ⟨q1.trans (g.injective (p1.symm.trans (ha1.trans (hcov 0).choose_spec.symm))),
                       q2.trans (g.injective (p2.symm.trans (hb1.trans (hcov 2).choose_spec.symm)))⟩
        · right; exact ⟨q1.trans (g.injective (p2.symm.trans (hb1.trans (hcov 2).choose_spec.symm))),
                        q2.trans (g.injective (p1.symm.trans (ha1.trans (hcov 0).choose_spec.symm)))⟩
        · right; exact ⟨q1.trans (g.injective (p2.symm.trans (hb1.trans (hcov 2).choose_spec.symm))),
                        q2.trans (g.injective (p1.symm.trans (ha1.trans (hcov 0).choose_spec.symm)))⟩
        · left; exact ⟨q1.trans (g.injective (p1.symm.trans (ha1.trans (hcov 0).choose_spec.symm))),
                       q2.trans (g.injective (p2.symm.trans (hb1.trans (hcov 2).choose_spec.symm)))⟩
        · right; exact ⟨q1.trans (g.injective (p1.symm.trans (ha1.trans (hcov 2).choose_spec.symm))),
                        q2.trans (g.injective (p2.symm.trans (hb1.trans (hcov 0).choose_spec.symm)))⟩
        · left; exact ⟨q1.trans (g.injective (p2.symm.trans (hb1.trans (hcov 0).choose_spec.symm))),
                       q2.trans (g.injective (p1.symm.trans (ha1.trans (hcov 2).choose_spec.symm)))⟩
        · left; exact ⟨q1.trans (g.injective (p2.symm.trans (hb1.trans (hcov 0).choose_spec.symm))),
                       q2.trans (g.injective (p1.symm.trans (ha1.trans (hcov 2).choose_spec.symm)))⟩
        · right; exact ⟨q1.trans (g.injective (p1.symm.trans (ha1.trans (hcov 2).choose_spec.symm))),
                        q2.trans (g.injective (p2.symm.trans (hb1.trans (hcov 0).choose_spec.symm)))⟩
      · have hp2 := hmk_ep (g c) (g d) (fun h => hcd (g.injective h))
        have hq2 := hmk_ep c d hcd
        rcases h2 with ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩ <;> rcases hp2 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
        rcases hq2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · left; exact ⟨q1.trans (g.injective (p1.symm.trans (hc1.trans (hcov 1).choose_spec.symm))),
                       q2.trans (g.injective (p2.symm.trans (hd1.trans (hcov 3).choose_spec.symm)))⟩
        · right; exact ⟨q1.trans (g.injective (p2.symm.trans (hd1.trans (hcov 3).choose_spec.symm))),
                        q2.trans (g.injective (p1.symm.trans (hc1.trans (hcov 1).choose_spec.symm)))⟩
        · right; exact ⟨q1.trans (g.injective (p2.symm.trans (hd1.trans (hcov 3).choose_spec.symm))),
                        q2.trans (g.injective (p1.symm.trans (hc1.trans (hcov 1).choose_spec.symm)))⟩
        · left; exact ⟨q1.trans (g.injective (p1.symm.trans (hc1.trans (hcov 1).choose_spec.symm))),
                       q2.trans (g.injective (p2.symm.trans (hd1.trans (hcov 3).choose_spec.symm)))⟩
        · right; exact ⟨q1.trans (g.injective (p1.symm.trans (hc1.trans (hcov 3).choose_spec.symm))),
                        q2.trans (g.injective (p2.symm.trans (hd1.trans (hcov 1).choose_spec.symm)))⟩
        · left; exact ⟨q1.trans (g.injective (p2.symm.trans (hd1.trans (hcov 1).choose_spec.symm))),
                       q2.trans (g.injective (p1.symm.trans (hc1.trans (hcov 3).choose_spec.symm)))⟩
        · left; exact ⟨q1.trans (g.injective (p2.symm.trans (hd1.trans (hcov 1).choose_spec.symm))),
                       q2.trans (g.injective (p1.symm.trans (hc1.trans (hcov 3).choose_spec.symm)))⟩
        · right; exact ⟨q1.trans (g.injective (p1.symm.trans (hc1.trans (hcov 3).choose_spec.symm))),
                        q2.trans (g.injective (p2.symm.trans (hd1.trans (hcov 1).choose_spec.symm)))⟩
    · rintro ⟨hEmb, hh, h1, h2⟩
      refine ⟨hEmb.trans g, by rwa [← restrictRot_comp], ?_, ?_⟩
      · have hp1 := hmk_ep (g a) (g b) (fun h => hab (g.injective h))
        have hq1 := hmk_ep a b hab
        rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hp1 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
        rcases hq1 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · left; exact ⟨p1.trans (congrArg g (q1.symm.trans ha1)), p2.trans (congrArg g (q2.symm.trans hb1))⟩
        · right; exact ⟨p1.trans (congrArg g (q2.symm.trans hb1)), p2.trans (congrArg g (q1.symm.trans ha1))⟩
        · right; exact ⟨p1.trans (congrArg g (q2.symm.trans hb1)), p2.trans (congrArg g (q1.symm.trans ha1))⟩
        · left; exact ⟨p1.trans (congrArg g (q1.symm.trans ha1)), p2.trans (congrArg g (q2.symm.trans hb1))⟩
        · right; exact ⟨p1.trans (congrArg g (q1.symm.trans ha1)), p2.trans (congrArg g (q2.symm.trans hb1))⟩
        · left; exact ⟨p1.trans (congrArg g (q2.symm.trans hb1)), p2.trans (congrArg g (q1.symm.trans ha1))⟩
        · left; exact ⟨p1.trans (congrArg g (q2.symm.trans hb1)), p2.trans (congrArg g (q1.symm.trans ha1))⟩
        · right; exact ⟨p1.trans (congrArg g (q1.symm.trans ha1)), p2.trans (congrArg g (q2.symm.trans hb1))⟩
      · have hp2 := hmk_ep (g c) (g d) (fun h => hcd (g.injective h))
        have hq2 := hmk_ep c d hcd
        rcases h2 with ⟨hc1, hd1⟩ | ⟨hc1, hd1⟩ <;> rcases hp2 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
        rcases hq2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · left; exact ⟨p1.trans (congrArg g (q1.symm.trans hc1)), p2.trans (congrArg g (q2.symm.trans hd1))⟩
        · right; exact ⟨p1.trans (congrArg g (q2.symm.trans hd1)), p2.trans (congrArg g (q1.symm.trans hc1))⟩
        · right; exact ⟨p1.trans (congrArg g (q2.symm.trans hd1)), p2.trans (congrArg g (q1.symm.trans hc1))⟩
        · left; exact ⟨p1.trans (congrArg g (q1.symm.trans hc1)), p2.trans (congrArg g (q2.symm.trans hd1))⟩
        · right; exact ⟨p1.trans (congrArg g (q1.symm.trans hc1)), p2.trans (congrArg g (q2.symm.trans hd1))⟩
        · left; exact ⟨p1.trans (congrArg g (q2.symm.trans hd1)), p2.trans (congrArg g (q1.symm.trans hc1))⟩
        · left; exact ⟨p1.trans (congrArg g (q2.symm.trans hd1)), p2.trans (congrArg g (q1.symm.trans hc1))⟩
        · right; exact ⟨p1.trans (congrArg g (q1.symm.trans hc1)), p2.trans (congrArg g (q2.symm.trans hd1))⟩
  -- Helper: (1) and (3) directly, (2) and (4) by swapSumEquiv, (5) and (6) from restrictRot_joinRot_two_two!
  have h1_thm : ∀ {a b : ℕ} (Ra : RotSys (a + 1)) (pa : Fin (a + 1))
      (Rb : RotSys (b + 1)) (qb : Fin (b + 1))
      (u₁ u₂ u₃ u₄ : Fin a) (h12 : u₁ ≠ u₂) (h34 : u₃ ≠ u₄),
      rotCross (joinRot Ra pa Rb qb)
        (mkEdge (Fin.castAdd b u₁) (Fin.castAdd b u₂) (fun h => h12 (Fin.castAdd_injective a b h)))
        (mkEdge (Fin.castAdd b u₃) (Fin.castAdd b u₄) (fun h => h34 (Fin.castAdd_injective a b h))) ↔
      rotCross Ra
        (mkEdge (pa.succAbove u₁) (pa.succAbove u₂) (fun h => h12 (pa.succAbove_right_injective h)))
        (mkEdge (pa.succAbove u₃) (pa.succAbove u₄) (fun h => h34 (pa.succAbove_right_injective h))) := by
    intro a b Ra pa Rb qb u₁ u₂ u₃ u₄ h12 h34
    by_cases hd : u₁ ≠ u₃ ∧ u₁ ≠ u₄ ∧ u₂ ≠ u₃ ∧ u₂ ≠ u₄
    · rcases hd with ⟨h13, h14, h23, h24⟩
      let f : Fin 4 ↪ Fin a := ⟨![u₁, u₂, u₃, u₄], by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all⟩
      have hL := hrc_pull (joinRot Ra pa Rb qb) (f.trans (joinLeftEmb a b)) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hR := hrc_pull Ra (f.trans pa.succAboveEmb) 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [restrictRot_joinRot_left] at hL
      exact hL.trans hR.symm
    · constructor <;> intro hc <;> exfalso
      · have hdisj := (rotCross_isSimpleCrossingRel _).2 _ _ hc
        apply hd
        have hmk : ∀ (x y : Fin a) (h : x ≠ y),
            ({(mkEdge (Fin.castAdd b x) (Fin.castAdd b y) (fun hh => h (Fin.castAdd_injective a b hh))).1.1,
              (mkEdge (Fin.castAdd b x) (Fin.castAdd b y) (fun hh => h (Fin.castAdd_injective a b hh))).1.2} : Finset _) =
            {Fin.castAdd b x, Fin.castAdd b y} := fun x y h => by unfold mkEdge; split_ifs <;> simp [Finset.pair_comm]
        have hne : ∀ x y : Fin a, x ∈ ({u₁, u₂} : Finset (Fin a)) → y ∈ ({u₃, u₄} : Finset (Fin a)) → x ≠ y := by
          intro x y hx hy heq
          subst heq
          have hx' : Fin.castAdd b x ∈ ({(mkEdge (Fin.castAdd b u₁) (Fin.castAdd b u₂) (fun h => h12 (Fin.castAdd_injective a b h))).1.1, (mkEdge (Fin.castAdd b u₁) (Fin.castAdd b u₂) (fun h => h12 (Fin.castAdd_injective a b h))).1.2} : Finset _) := by
            rw [hmk]; simp at hx ⊢; exact hx
          have hy' : Fin.castAdd b x ∈ ({(mkEdge (Fin.castAdd b u₃) (Fin.castAdd b u₄) (fun h => h34 (Fin.castAdd_injective a b h))).1.1, (mkEdge (Fin.castAdd b u₃) (Fin.castAdd b u₄) (fun h => h34 (Fin.castAdd_injective a b h))).1.2} : Finset _) := by
            rw [hmk]; simp at hy ⊢; exact hy
          rcases hdisj with ⟨d1, d2, d3, d4⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
          · exact d1 (hx'.symm.trans hy')
          · exact d2 (hx'.symm.trans hy')
          · exact d3 (hx'.symm.trans hy')
          · exact d4 (hx'.symm.trans hy')
        exact ⟨hne u₁ u₃ (by simp) (by simp), hne u₁ u₄ (by simp) (by simp),
               hne u₂ u₃ (by simp) (by simp), hne u₂ u₄ (by simp) (by simp)⟩
      · have hdisj := (rotCross_isSimpleCrossingRel _).2 _ _ hc
        apply hd
        have hmk : ∀ (x y : Fin a) (h : x ≠ y),
            ({(mkEdge (pa.succAbove x) (pa.succAbove y) (fun hh => h (pa.succAbove_right_injective hh))).1.1,
              (mkEdge (pa.succAbove x) (pa.succAbove y) (fun hh => h (pa.succAbove_right_injective hh))).1.2} : Finset _) =
            {pa.succAbove x, pa.succAbove y} := fun x y h => by unfold mkEdge; split_ifs <;> simp [Finset.pair_comm]
        have hne : ∀ x y : Fin a, x ∈ ({u₁, u₂} : Finset (Fin a)) → y ∈ ({u₃, u₄} : Finset (Fin a)) → x ≠ y := by
          intro x y hx hy heq
          subst heq
          have hx' : pa.succAbove x ∈ ({(mkEdge (pa.succAbove u₁) (pa.succAbove u₂) (fun h => h12 (pa.succAbove_right_injective h))).1.1, (mkEdge (pa.succAbove u₁) (pa.succAbove u₂) (fun h => h12 (pa.succAbove_right_injective h))).1.2} : Finset _) := by
            rw [hmk]; simp at hx ⊢; exact hx
          have hy' : pa.succAbove x ∈ ({(mkEdge (pa.succAbove u₃) (pa.succAbove u₄) (fun h => h34 (pa.succAbove_right_injective h))).1.1, (mkEdge (pa.succAbove u₃) (pa.succAbove u₄) (fun h => h34 (pa.succAbove_right_injective h))).1.2} : Finset _) := by
            rw [hmk]; simp at hy ⊢; exact hy
          rcases hdisj with ⟨d1, d2, d3, d4⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
          · exact d1 (hx'.symm.trans hy')
          · exact d2 (hx'.symm.trans hy')
          · exact d3 (hx'.symm.trans hy')
          · exact d4 (hx'.symm.trans hy')
        exact ⟨hne u₁ u₃ (by simp) (by simp), hne u₁ u₄ (by simp) (by simp),
               hne u₂ u₃ (by simp) (by simp), hne u₂ u₄ (by simp) (by simp)⟩
  have h3_thm : ∀ {a b : ℕ} (Ra : RotSys (a + 1)) (pa : Fin (a + 1))
      (Rb : RotSys (b + 1)) (qb : Fin (b + 1)),
      IsValidRotSys Ra → IsValidRotSys Rb →
      ∀ (u₁ u₂ u₃ : Fin a) (w : Fin b) (h12 : u₁ ≠ u₂),
      rotCross (joinRot Ra pa Rb qb)
        (mkEdge (Fin.castAdd b u₁) (Fin.castAdd b u₂) (fun h => h12 (Fin.castAdd_injective a b h)))
        (mkEdge (Fin.castAdd b u₃) (Fin.natAdd a w) (fun h => by have := congrArg Fin.val h; simp at this; omega)) ↔
      rotCross Ra
        (mkEdge (pa.succAbove u₁) (pa.succAbove u₂) (fun h => h12 (pa.succAbove_right_injective h)))
        (mkEdge (pa.succAbove u₃) pa (pa.succAbove_ne u₃)) := by
    intro a b Ra pa Rb qb ha hb u₁ u₂ u₃ w h12
    by_cases hd : u₁ ≠ u₃ ∧ u₂ ≠ u₃
    · rcases hd with ⟨h13, h23⟩
      let fL : Fin 3 ↪ Fin a := ⟨![u₁, u₂, u₃], by
        intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all⟩
      let gJoin : Fin 4 ↪ Fin (a + b) :=
        ⟨fun i => if hi : i.val < 3 then Fin.castAdd b (fL ⟨i.val, hi⟩) else Fin.natAdd a w, by
          intro x y hxy
          by_cases hx : x.val < 3 <;> by_cases hy : y.val < 3
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Fin.ext (by have := congrArg Fin.val (fL.injective (Fin.castAdd_injective a b hxy)); simpa using this)
          · simp only [hx, hy, ↓reduceDIte] at hxy; have hv := congrArg Fin.val hxy; simp at hv; omega
          · simp only [hx, hy, ↓reduceDIte] at hxy; have hv := congrArg Fin.val hxy; simp at hv; omega
          · exact Fin.ext (by omega)⟩
      let gR1 : Fin 4 ↪ Fin (a + 1) :=
        ⟨fun i => if hi : i.val < 3 then pa.succAbove (fL ⟨i.val, hi⟩) else pa, by
          intro x y hxy
          by_cases hx : x.val < 3 <;> by_cases hy : y.val < 3
          · simp only [hx, hy, ↓reduceDIte] at hxy
            exact Fin.ext (by have := congrArg Fin.val (fL.injective (pa.succAbove_right_injective hxy)); simpa using this)
          · simp only [hx, hy, ↓reduceDIte] at hxy; exact False.elim (pa.succAbove_ne _ hxy)
          · simp only [hx, hy, ↓reduceDIte] at hxy; exact False.elim (pa.succAbove_ne _ hxy.symm)
          · exact Fin.ext (by omega)⟩
      have hL := hrc_pull (joinRot Ra pa Rb qb) gJoin 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hR := hrc_pull Ra gR1 0 1 2 3
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [restrictRot_joinRot_left_plus_one ha hb fL w] at hL
      exact hL.trans hR.symm
    · constructor <;> intro hc <;> exfalso
      · have hdisj := (rotCross_isSimpleCrossingRel _).2 _ _ hc
        apply hd
        have h1 : ∀ x : Fin a, x ∈ ({u₁, u₂} : Finset (Fin a)) → x ≠ u₃ := by
          intro x hx rfl
          have hx' : Fin.castAdd b x ∈ ({(mkEdge (Fin.castAdd b u₁) (Fin.castAdd b u₂) (fun h => h12 (Fin.castAdd_injective a b h))).1.1, (mkEdge (Fin.castAdd b u₁) (Fin.castAdd b u₂) (fun h => h12 (Fin.castAdd_injective a b h))).1.2} : Finset _) := by
            unfold mkEdge; split_ifs <;> simp at hx ⊢ <;> tauto
          have hy' : Fin.castAdd b x ∈ ({(mkEdge (Fin.castAdd b x) (Fin.natAdd a w) (fun h => by have := congrArg Fin.val h; simp at this; omega)).1.1, (mkEdge (Fin.castAdd b x) (Fin.natAdd a w) (fun h => by have := congrArg Fin.val h; simp at this; omega)).1.2} : Finset _) := by
            unfold mkEdge; split_ifs <;> simp
          rcases hdisj with ⟨d1, d2, d3, d4⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
          · exact d1 (hx'.symm.trans hy')
          · exact d2 (hx'.symm.trans hy')
          · exact d3 (hx'.symm.trans hy')
          · exact d4 (hx'.symm.trans hy')
        exact ⟨h1 u₁ (by simp), h1 u₂ (by simp)⟩
      · have hdisj := (rotCross_isSimpleCrossingRel _).2 _ _ hc
        apply hd
        have h1 : ∀ x : Fin a, x ∈ ({u₁, u₂} : Finset (Fin a)) → x ≠ u₃ := by
          intro x hx rfl
          have hx' : pa.succAbove x ∈ ({(mkEdge (pa.succAbove u₁) (pa.succAbove u₂) (fun h => h12 (pa.succAbove_right_injective h))).1.1, (mkEdge (pa.succAbove u₁) (pa.succAbove u₂) (fun h => h12 (pa.succAbove_right_injective h))).1.2} : Finset _) := by
            unfold mkEdge; split_ifs <;> simp at hx ⊢ <;> tauto
          have hy' : pa.succAbove x ∈ ({(mkEdge (pa.succAbove x) pa (pa.succAbove_ne x)).1.1, (mkEdge (pa.succAbove x) pa (pa.succAbove_ne x)).1.2} : Finset _) := by
            unfold mkEdge; split_ifs <;> simp
          rcases hdisj with ⟨d1, d2, d3, d4⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
          rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
          · exact d1 (hx'.symm.trans hy')
          · exact d2 (hx'.symm.trans hy')
          · exact d3 (hx'.symm.trans hy')
          · exact d4 (hx'.symm.trans hy')
        exact ⟨h1 u₁ (by simp), h1 u₂ (by simp)⟩
  -- Helper for (5) and (6) from restrictRot_joinRot_two_two!
  have h22_cross : ∀ (u₀ u₁ : Fin m₁) (w₀ w₁ : Fin m₂)
      (hu : rowRank R₁ p u₀ < rowRank R₁ p u₁) (hw : rowRank R₂ q w₀ < rowRank R₂ q w₁),
      let f : Fin 4 ↪ Fin (m₁ + m₂) :=
        ⟨![Fin.castAdd m₂ u₀, Fin.castAdd m₂ u₁, Fin.natAdd m₁ w₀, Fin.natAdd m₁ w₁], by
          intro a b hab
          have hu_ne : u₀ ≠ u₁ := fun h => by rw [h] at hu; exact lt_irrefl _ hu
          have hw_ne : w₀ ≠ w₁ := fun h => by rw [h] at hw; exact lt_irrefl _ hw
          fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val] at hab <;>
            first
            | rfl
            | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab))
            | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab.symm))
            | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab))
            | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab.symm))
            | (exfalso; have hv := congrArg Fin.val hab; simp at hv; omega)⟩
      ∀ e₁ e₂ : Edge 4,
        rotCross (restrictRot (joinRot R₁ p R₂ q) f) e₁ e₂ ↔
        ((e₁.1 = (0, 2) ∧ e₂.1 = (1, 3)) ∨ (e₁.1 = (1, 3) ∧ e₂.1 = (0, 2))) := by
    intro u₀ u₁ w₀ w₁ hu hw f e₁ e₂
    have heq := restrictRot_joinRot_two_two h₁ h₂ hu hw
    let M22 : RotSys 4 := fun | 0 => [1, 2, 3] | 1 => [0, 2, 3] | 2 => [3, 0, 1] | 3 => [2, 0, 1]
    have hiff : rotCross (restrictRot (joinRot R₁ p R₂ q) f) e₁ e₂ ↔ rotCross M22 e₁ e₂ := by
      constructor <;> rintro ⟨g, hg, h1', h2'⟩
      · exact ⟨g, (heq.symm.restrict g).trans hg, h1', h2'⟩
      · exact ⟨g, (heq.restrict g).trans hg, h1', h2'⟩
    rw [hiff, rotCross_four_iff (by intro v; fin_cases v <;> decide : IsValidRotSys M22)]
    have hqM : quadCross4Fast M22 = some ((0, 2), (1, 3)) := by decide
    rw [hqM]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exact Or.inr ⟨h2.symm, h1.symm⟩
  -- Helper for (2) and (4): rotCross invariance under arbitrary Fin-equivalences (here swapSumEquiv m₂ m₁)
  have hrotCross_equiv : ∀ {n₁ n₂ : ℕ} (R : RotSys n₂) (σ : Fin n₁ ≃ Fin n₂) (e₁ e₂ : Edge n₁),
      rotCross (restrictRot R σ.toEmbedding) e₁ e₂ ↔
      rotCross R
        (mkEdge (σ e₁.1.1) (σ e₁.1.2) (fun h => ne_of_lt e₁.2 (σ.injective h)))
        (mkEdge (σ e₂.1.1) (σ e₂.1.2) (fun h => ne_of_lt e₂.2 (σ.injective h))) := by
    intro n₁ n₂ R σ e₁ e₂
    have hmk_ep : ∀ (e : Edge n₁),
        ((mkEdge (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h))).1.1 = σ e.1.1 ∧
         (mkEdge (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h))).1.2 = σ e.1.2) ∨
        ((mkEdge (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h))).1.1 = σ e.1.2 ∧
         (mkEdge (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h))).1.2 = σ e.1.1) := fun e => by
      unfold mkEdge; split_ifs <;> simp
    constructor
    · rintro ⟨f, heq, h1, h2⟩
      refine ⟨f.trans σ.toEmbedding, by rwa [← restrictRot_comp], ?_, ?_⟩
      · rcases hmk_ep e₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
          · rw [ha, hb, h1a, h1b]; simp
      · rcases hmk_ep e₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
          · rw [ha, hb, h2a, h2b]; simp
    · rintro ⟨f, heq, h1, h2⟩
      refine ⟨f.trans σ.symm.toEmbedding, ?_, ?_, ?_⟩
      · rw [restrictRot_comp]
        have hcomp : (f.trans σ.symm.toEmbedding).trans σ.toEmbedding = f :=
          Function.Embedding.ext fun i => by simp
        rwa [hcomp]
      · rcases hmk_ep e₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
        · left; exact ⟨by rw [← σ.symm_apply_apply e₁.1.1, ← ha, h1a]; rfl,
                       by rw [← σ.symm_apply_apply e₁.1.2, ← hb, h1b]; rfl⟩
        · right; exact ⟨by rw [← σ.symm_apply_apply e₁.1.1, ← ha, h1a]; rfl,
                        by rw [← σ.symm_apply_apply e₁.1.2, ← hb, h1b]; rfl⟩
        · right; exact ⟨by rw [← σ.symm_apply_apply e₁.1.1, ← hb, h1b]; rfl,
                        by rw [← σ.symm_apply_apply e₁.1.2, ← ha, h1a]; rfl⟩
        · left; exact ⟨by rw [← σ.symm_apply_apply e₁.1.1, ← hb, h1b]; rfl,
                       by rw [← σ.symm_apply_apply e₁.1.2, ← ha, h1a]; rfl⟩
      · rcases hmk_ep e₂ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
        · left; exact ⟨by rw [← σ.symm_apply_apply e₂.1.1, ← ha, h2a]; rfl,
                       by rw [← σ.symm_apply_apply e₂.1.2, ← hb, h2b]; rfl⟩
        · right; exact ⟨by rw [← σ.symm_apply_apply e₂.1.1, ← ha, h2a]; rfl,
                        by rw [← σ.symm_apply_apply e₂.1.2, ← hb, h2b]; rfl⟩
        · right; exact ⟨by rw [← σ.symm_apply_apply e₂.1.1, ← hb, h2b]; rfl,
                        by rw [← σ.symm_apply_apply e₂.1.2, ← ha, h2a]; rfl⟩
        · left; exact ⟨by rw [← σ.symm_apply_apply e₂.1.1, ← hb, h2b]; rfl,
                       by rw [← σ.symm_apply_apply e₂.1.2, ← ha, h2a]; rfl⟩
  refine ⟨h1_thm R₁ p R₂ q, ?_, h3_thm R₁ p R₂ q h₁ h₂, ?_, ?_, ?_⟩
  · -- (2): swap R₁, R₂ via joinRot_swap + hrotCross_equiv!
    intro w₁ w₂ w₃ w₄ h12 h34
    have hsw := h1_thm R₂ q R₁ p w₁ w₂ w₃ w₄ h12 h34
    rw [← joinRot_swap R₁ p R₂ q, hrotCross_equiv] at hsw
    have hpe : ∀ (a b : Fin m₂) (hab : a ≠ b),
        let e := mkEdge (Fin.castAdd m₁ a) (Fin.castAdd m₁ b) (fun h => hab (Fin.castAdd_injective m₂ m₁ h))
        mkEdge (swapSumEquiv m₂ m₁ e.1.1) (swapSumEquiv m₂ m₁ e.1.2)
          (fun h => ne_of_lt e.2 ((swapSumEquiv m₂ m₁).injective h)) =
        mkEdge (Fin.natAdd m₁ a) (Fin.natAdd m₁ b) (fun h => hab (Fin.natAdd_injective m₂ m₁ h)) := by
      intro a b hab
      have hs : ∀ x : Fin m₂, swapSumEquiv m₂ m₁ (Fin.castAdd m₁ x) = Fin.natAdd m₁ x := fun x => by
        simp [swapSumEquiv, finSumFinEquiv]
      dsimp only
      unfold mkEdge
      by_cases hlt : a < b
      · have h1 : Fin.castAdd m₁ a < Fin.castAdd m₁ b := hlt
        have h2 : Fin.natAdd m₁ a < Fin.natAdd m₁ b := Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; simp; omega)
        simp [h1, hs, h2]
      · have h1 : ¬ Fin.castAdd m₁ a < Fin.castAdd m₁ b := hlt
        have h2 : ¬ Fin.natAdd m₁ a < Fin.natAdd m₁ b := fun h => hlt (Fin.lt_def.mpr (by have := Fin.lt_def.mp h; simp at this; omega))
        have h3 : Fin.natAdd m₁ b < Fin.natAdd m₁ a := lt_of_le_of_ne (not_lt.mp h2) (fun h => hab (Fin.natAdd_injective m₂ m₁ h.symm))
        simp [h1, hs, h2, h3]
    rwa [hpe w₁ w₂ h12, hpe w₃ w₄ h34] at hsw
  · -- (4): swap R₁, R₂ via joinRot_swap + hrotCross_equiv!
    intro w₁ w₂ w₃ u h12
    have hsw := h3_thm R₂ q R₁ p h₂ h₁ w₁ w₂ w₃ u h12
    rw [← joinRot_swap R₁ p R₂ q, hrotCross_equiv] at hsw
    have hpe1 :
        let e := mkEdge (Fin.castAdd m₁ w₁) (Fin.castAdd m₁ w₂) (fun h => h12 (Fin.castAdd_injective m₂ m₁ h))
        mkEdge (swapSumEquiv m₂ m₁ e.1.1) (swapSumEquiv m₂ m₁ e.1.2)
          (fun h => ne_of_lt e.2 ((swapSumEquiv m₂ m₁).injective h)) =
        mkEdge (Fin.natAdd m₁ w₁) (Fin.natAdd m₁ w₂) (fun h => h12 (Fin.natAdd_injective m₂ m₁ h)) := by
      have hs : ∀ x : Fin m₂, swapSumEquiv m₂ m₁ (Fin.castAdd m₁ x) = Fin.natAdd m₁ x := fun x => by
        simp [swapSumEquiv, finSumFinEquiv]
      dsimp only; unfold mkEdge
      by_cases hlt : w₁ < w₂
      · have h1 : Fin.castAdd m₁ w₁ < Fin.castAdd m₁ w₂ := hlt
        have h2 : Fin.natAdd m₁ w₁ < Fin.natAdd m₁ w₂ := Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; simp; omega)
        simp [h1, hs, h2]
      · have h1 : ¬ Fin.castAdd m₁ w₁ < Fin.castAdd m₁ w₂ := hlt
        have h2 : ¬ Fin.natAdd m₁ w₁ < Fin.natAdd m₁ w₂ := fun h => hlt (Fin.lt_def.mpr (by have := Fin.lt_def.mp h; simp at this; omega))
        have h3 : Fin.natAdd m₁ w₂ < Fin.natAdd m₁ w₁ := lt_of_le_of_ne (not_lt.mp h2) (fun h => h12 (Fin.natAdd_injective m₂ m₁ h.symm))
        simp [h1, hs, h2, h3]
    have hpe2 :
        let e := mkEdge (Fin.castAdd m₁ w₃) (Fin.natAdd m₂ u) (fun h => by have := congrArg Fin.val h; simp at this; omega)
        mkEdge (swapSumEquiv m₂ m₁ e.1.1) (swapSumEquiv m₂ m₁ e.1.2)
          (fun h => ne_of_lt e.2 ((swapSumEquiv m₂ m₁).injective h)) =
        mkEdge (Fin.castAdd m₂ u) (Fin.natAdd m₁ w₃) (fun h => by have := congrArg Fin.val h; simp at this; omega) := by
      have hsL : swapSumEquiv m₂ m₁ (Fin.castAdd m₁ w₃) = Fin.natAdd m₁ w₃ := by simp [swapSumEquiv, finSumFinEquiv]
      have hsR : swapSumEquiv m₂ m₁ (Fin.natAdd m₂ u) = Fin.castAdd m₂ u := by simp [swapSumEquiv, finSumFinEquiv]
      have hlt1 : Fin.castAdd m₁ w₃ < Fin.natAdd m₂ u := Fin.lt_def.mpr (by simp; omega)
      have hlt2 : Fin.castAdd m₂ u < Fin.natAdd m₁ w₃ := Fin.lt_def.mpr (by simp; omega)
      have hnot : ¬ Fin.natAdd m₁ w₃ < Fin.castAdd m₂ u := not_lt.mpr (le_of_lt hlt2)
      dsimp only; simp [mkEdge, hlt1, hsL, hsR, hnot, hlt2]
    rwa [hpe1, hpe2] at hsw
  · -- (5): Cross-edge (u₀, w₀) vs cross-edge (u₁, w₁)!
    intro u₀ u₁ w₀ w₁
    by_cases hne : u₀ ≠ u₁ ∧ w₀ ≠ w₁
    · rcases hne with ⟨hu_ne, hw_ne⟩
      have hu_lt_or : rowRank R₁ p u₀ < rowRank R₁ p u₁ ∨ rowRank R₁ p u₁ < rowRank R₁ p u₀ :=
        lt_or_gt_of_ne fun h => hu_ne (rowRank_injective h₁ h)
      have hw_lt_or : rowRank R₂ q w₀ < rowRank R₂ q w₁ ∨ rowRank R₂ q w₁ < rowRank R₂ q w₀ :=
        lt_or_gt_of_ne fun h => hw_ne (rowRank_injective h₂ h)
      rcases hu_lt_or with hu | hu <;> rcases hw_lt_or with hw | hw
      · -- u₀ < u₁, w₀ < w₁ -> (0, 2) vs (1, 3): TRUE!
        let f : Fin 4 ↪ Fin (m₁ + m₂) :=
          ⟨![Fin.castAdd m₂ u₀, Fin.castAdd m₂ u₁, Fin.natAdd m₁ w₀, Fin.natAdd m₁ w₁], by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val] at hab <;>
              first | rfl | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab))
                    | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab.symm))
                    | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab))
                    | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab.symm))
                    | (exfalso; have hv := congrArg Fin.val hab; simp at hv; omega)⟩
        have hpull : rotCross (joinRot R₁ p R₂ q)
            (mkEdge (Fin.castAdd m₂ u₀) (Fin.natAdd m₁ w₀) (fun h => by have := congrArg Fin.val h; simp at this; omega))
            (mkEdge (Fin.castAdd m₂ u₁) (Fin.natAdd m₁ w₁) (fun h => by have := congrArg Fin.val h; simp at this; omega)) ↔
            rotCross (restrictRot (joinRot R₁ p R₂ q) f) (mkEdge 0 2 (by decide)) (mkEdge 1 3 (by decide)) :=
          hrc_pull (joinRot R₁ p R₂ q) f 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [h22_cross u₀ u₁ w₀ w₁ hu hw] at hpull
        rw [hpull]
        have hval : ((mkEdge (0 : Fin 4) 2 (by decide)).1 = (0, 2) ∧ (mkEdge (1 : Fin 4) 3 (by decide)).1 = (1, 3)) ∨
            ((mkEdge (0 : Fin 4) 2 (by decide)).1 = (1, 3) ∧ (mkEdge (1 : Fin 4) 3 (by decide)).1 = (0, 2)) := by decide
        exact ⟨fun _ => ⟨hu_ne, hw_ne, ⟨fun _ => hw, fun _ => hu⟩⟩, fun _ => hval⟩
      · -- u₀ < u₁, w₁ < w₀ -> (0, 3) vs (1, 2): FALSE!
        let f : Fin 4 ↪ Fin (m₁ + m₂) :=
          ⟨![Fin.castAdd m₂ u₀, Fin.castAdd m₂ u₁, Fin.natAdd m₁ w₁, Fin.natAdd m₁ w₀], by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val] at hab <;>
              first | rfl | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab))
                    | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab.symm))
                    | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab))
                    | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab.symm))
                    | (exfalso; have hv := congrArg Fin.val hab; simp at hv; omega)⟩
        have hpull : rotCross (joinRot R₁ p R₂ q)
            (mkEdge (Fin.castAdd m₂ u₀) (Fin.natAdd m₁ w₀) (fun h => by have := congrArg Fin.val h; simp at this; omega))
            (mkEdge (Fin.castAdd m₂ u₁) (Fin.natAdd m₁ w₁) (fun h => by have := congrArg Fin.val h; simp at this; omega)) ↔
            rotCross (restrictRot (joinRot R₁ p R₂ q) f) (mkEdge 0 3 (by decide)) (mkEdge 1 2 (by decide)) :=
          hrc_pull (joinRot R₁ p R₂ q) f 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [h22_cross u₀ u₁ w₁ w₀ hu hw] at hpull
        rw [hpull]
        have hno : ¬ (((mkEdge (0 : Fin 4) 3 (by decide)).1 = (0, 2) ∧ (mkEdge (1 : Fin 4) 2 (by decide)).1 = (1, 3)) ∨
            ((mkEdge (0 : Fin 4) 3 (by decide)).1 = (1, 3) ∧ (mkEdge (1 : Fin 4) 2 (by decide)).1 = (0, 2))) := by decide
        exact ⟨fun h => False.elim (hno h), fun ⟨_, _, hiff⟩ => False.elim (lt_asymm hw (hiff.mp hu))⟩
      · -- u₁ < u₀, w₀ < w₁ -> (1, 2) vs (0, 3): FALSE!
        let f : Fin 4 ↪ Fin (m₁ + m₂) :=
          ⟨![Fin.castAdd m₂ u₁, Fin.castAdd m₂ u₀, Fin.natAdd m₁ w₀, Fin.natAdd m₁ w₁], by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val] at hab <;>
              first | rfl | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab))
                    | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab.symm))
                    | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab))
                    | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab.symm))
                    | (exfalso; have hv := congrArg Fin.val hab; simp at hv; omega)⟩
        have hpull : rotCross (joinRot R₁ p R₂ q)
            (mkEdge (Fin.castAdd m₂ u₀) (Fin.natAdd m₁ w₀) (fun h => by have := congrArg Fin.val h; simp at this; omega))
            (mkEdge (Fin.castAdd m₂ u₁) (Fin.natAdd m₁ w₁) (fun h => by have := congrArg Fin.val h; simp at this; omega)) ↔
            rotCross (restrictRot (joinRot R₁ p R₂ q) f) (mkEdge 1 2 (by decide)) (mkEdge 0 3 (by decide)) :=
          hrc_pull (joinRot R₁ p R₂ q) f 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [h22_cross u₁ u₀ w₀ w₁ hu hw] at hpull
        rw [hpull]
        have hno : ¬ (((mkEdge (1 : Fin 4) 2 (by decide)).1 = (0, 2) ∧ (mkEdge (0 : Fin 4) 3 (by decide)).1 = (1, 3)) ∨
            ((mkEdge (1 : Fin 4) 2 (by decide)).1 = (1, 3) ∧ (mkEdge (0 : Fin 4) 3 (by decide)).1 = (0, 2))) := by decide
        exact ⟨fun h => False.elim (hno h), fun ⟨_, _, hiff⟩ => False.elim (lt_asymm hu (hiff.mpr hw))⟩
      · -- u₁ < u₀, w₁ < w₀ -> (1, 3) vs (0, 2): TRUE!
        let f : Fin 4 ↪ Fin (m₁ + m₂) :=
          ⟨![Fin.castAdd m₂ u₁, Fin.castAdd m₂ u₀, Fin.natAdd m₁ w₁, Fin.natAdd m₁ w₀], by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp only [Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val] at hab <;>
              first | rfl | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab))
                    | exact False.elim (hu_ne (Fin.castAdd_injective m₁ m₂ hab.symm))
                    | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab))
                    | exact False.elim (hw_ne (Fin.natAdd_injective m₂ m₁ hab.symm))
                    | (exfalso; have hv := congrArg Fin.val hab; simp at hv; omega)⟩
        have hpull : rotCross (joinRot R₁ p R₂ q)
            (mkEdge (Fin.castAdd m₂ u₀) (Fin.natAdd m₁ w₀) (fun h => by have := congrArg Fin.val h; simp at this; omega))
            (mkEdge (Fin.castAdd m₂ u₁) (Fin.natAdd m₁ w₁) (fun h => by have := congrArg Fin.val h; simp at this; omega)) ↔
            rotCross (restrictRot (joinRot R₁ p R₂ q) f) (mkEdge 1 3 (by decide)) (mkEdge 0 2 (by decide)) :=
          hrc_pull (joinRot R₁ p R₂ q) f 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        rw [h22_cross u₁ u₀ w₁ w₀ hu hw] at hpull
        rw [hpull]
        have hval : ((mkEdge (1 : Fin 4) 3 (by decide)).1 = (0, 2) ∧ (mkEdge (0 : Fin 4) 2 (by decide)).1 = (1, 3)) ∨
            ((mkEdge (1 : Fin 4) 3 (by decide)).1 = (1, 3) ∧ (mkEdge (0 : Fin 4) 2 (by decide)).1 = (0, 2)) := by decide
        exact ⟨fun _ => ⟨hu_ne, hw_ne, ⟨fun h => False.elim (lt_asymm hu h), fun h => False.elim (lt_asymm hw h)⟩⟩,
               fun _ => hval⟩
    · constructor
      · intro hc; exfalso; apply hne
        have hdisj := (rotCross_isSimpleCrossingRel _).2 _ _ hc
        have hlt1 : Fin.castAdd m₂ u₀ < Fin.natAdd m₁ w₀ := Fin.lt_def.mpr (by simp; omega)
        have hlt2 : Fin.castAdd m₂ u₁ < Fin.natAdd m₁ w₁ := Fin.lt_def.mpr (by simp; omega)
        simp only [mkEdge, hlt1, hlt2, ↓reduceDIte, edgeDisjoint] at hdisj
        exact ⟨fun h => hdisj.1 (congrArg (Fin.castAdd m₂) h), fun h => hdisj.2.2.2 (congrArg (Fin.natAdd m₁) h)⟩
      · rintro ⟨h1, h2, _⟩; exact False.elim (hne ⟨h1, h2⟩)
  · -- (6): Left-left vs right-right NEVER cross!
    intro u₁ u₂ w₁ w₂ hu hw hc
    have hu_lt_or : rowRank R₁ p u₁ < rowRank R₁ p u₂ ∨ rowRank R₁ p u₂ < rowRank R₁ p u₁ :=
      lt_or_gt_of_ne fun h => hu (rowRank_injective h₁ h)
    have hw_lt_or : rowRank R₂ q w₁ < rowRank R₂ q w₂ ∨ rowRank R₂ q w₂ < rowRank R₂ q w₁ :=
      lt_or_gt_of_ne fun h => hw (rowRank_injective h₂ h)
    have hcase : ∀ (a b : Fin m₁) (c d : Fin m₂),
        rowRank R₁ p a < rowRank R₁ p b → rowRank R₂ q c < rowRank R₂ q d →
        ∀ (hab : a ≠ b) (hcd : c ≠ d),
        ¬ rotCross (joinRot R₁ p R₂ q)
          (mkEdge (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) (fun h => hab (Fin.castAdd_injective m₁ m₂ h)))
          (mkEdge (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) (fun h => hcd (Fin.natAdd_injective m₂ m₁ h))) := by
      intro a b c d hab' hcd' hab hcd hcr
      let f : Fin 4 ↪ Fin (m₁ + m₂) :=
        ⟨![Fin.castAdd m₂ a, Fin.castAdd m₂ b, Fin.natAdd m₁ c, Fin.natAdd m₁ d], by
          intro x y hxy; fin_cases x <;> fin_cases y <;> simp only [Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at hxy <;>
            first | rfl | exact False.elim (hab (Fin.castAdd_injective m₁ m₂ hxy))
                  | exact False.elim (hab (Fin.castAdd_injective m₁ m₂ hxy.symm))
                  | exact False.elim (hcd (Fin.natAdd_injective m₂ m₁ hxy))
                  | exact False.elim (hcd (Fin.natAdd_injective m₂ m₁ hxy.symm))
                  | (exfalso; have hv := congrArg Fin.val hxy; simp at hv; omega)⟩
      have hpull : rotCross (joinRot R₁ p R₂ q)
          (mkEdge (Fin.castAdd m₂ a) (Fin.castAdd m₂ b) (fun h => hab (Fin.castAdd_injective m₁ m₂ h)))
          (mkEdge (Fin.natAdd m₁ c) (Fin.natAdd m₁ d) (fun h => hcd (Fin.natAdd_injective m₂ m₁ h))) ↔
          rotCross (restrictRot (joinRot R₁ p R₂ q) f) (mkEdge 0 1 (by decide)) (mkEdge 2 3 (by decide)) :=
        hrc_pull (joinRot R₁ p R₂ q) f 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [h22_cross a b c d hab' hcd'] at hpull
      have hres := hpull.mp hcr
      exact (by decide : ¬ (((mkEdge (0 : Fin 4) 1 (by decide)).1 = (0, 2) ∧ (mkEdge (2 : Fin 4) 3 (by decide)).1 = (1, 3)) ∨
          ((mkEdge (0 : Fin 4) 1 (by decide)).1 = (1, 3) ∧ (mkEdge (2 : Fin 4) 3 (by decide)).1 = (0, 2)))) hres
    have hsym_e : ∀ {N : ℕ} (x y : Fin N) (h : x ≠ y), mkEdge x y h = mkEdge y x h.symm := fun x y h => by
      unfold mkEdge; by_cases h1 : x < y
      · simp [h1, not_lt.mpr (le_of_lt h1)]
      · simp [h1, lt_of_le_of_ne (not_lt.mp h1) h.symm]
    rcases hu_lt_or with hu' | hu' <;> rcases hw_lt_or with hw' | hw'
    · exact hcase u₁ u₂ w₁ w₂ hu' hw' hu hw hc
    · rw [hsym_e (Fin.natAdd m₁ w₁) (Fin.natAdd m₁ w₂)] at hc
      exact hcase u₁ u₂ w₂ w₁ hu' hw' hu hw.symm hc
    · rw [hsym_e (Fin.castAdd m₂ u₁) (Fin.castAdd m₂ u₂)] at hc
      exact hcase u₂ u₁ w₁ w₂ hu' hw' hu.symm hw hc
    · rw [hsym_e (Fin.castAdd m₂ u₁) (Fin.castAdd m₂ u₂), hsym_e (Fin.natAdd m₁ w₁) (Fin.natAdd m₁ w₂)] at hc
      exact hcase u₂ u₁ w₂ w₁ hu' hw' hu.symm hw.symm hc

end JoinRotTheory

end PlaneLamanTour
