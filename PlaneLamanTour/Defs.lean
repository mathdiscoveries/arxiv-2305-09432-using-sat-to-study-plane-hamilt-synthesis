/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

set_option autoImplicit false

@[expose] public section

namespace PlaneLamanTour

/-! ### Edges, Crossing Relations, Tours, and Laman Graphs -/

/-- Canonical unordered edge on `Fin n`, stored as `(a, b)` with `a < b`. -/
abbrev Edge (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

/-- Canonical edge connecting distinct vertices `a` and `b`. -/
def mkEdge {n : ℕ} (a b : Fin n) (h : a ≠ b) : Edge n :=
  if hab : a < b then ⟨(a, b), hab⟩
  else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hab) h.symm⟩

/-- Two edges are endpoint-disjoint (no shared vertex). -/
def edgeDisjoint {n : ℕ} (e₁ e₂ : Edge n) : Prop :=
  e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2

/-- Symmetric lookup of edge costs on unordered pairs; `0` on equal endpoints. -/
def edgeCost {n : ℕ} (w : Edge n → ℝ) (a b : Fin n) : ℝ :=
  if h : a ≠ b then w (mkEdge a b h) else 0

/-- A simple crossing relation is symmetric and relates only endpoint-disjoint edges. -/
def IsSimpleCrossingRel {n : ℕ} (cross : Edge n → Edge n → Prop) : Prop :=
  (∀ e₁ e₂, cross e₁ e₂ → cross e₂ e₁) ∧
  (∀ e₁ e₂, cross e₁ e₂ → edgeDisjoint e₁ e₂)

/-- An edge set is plane if it contains no crossing pair of edges. -/
def IsPlane {n : ℕ} (cross : Edge n → Edge n → Prop) (H : Finset (Edge n)) : Prop :=
  ∀ e₁ ∈ H, ∀ e₂ ∈ H, ¬ cross e₁ e₂

/-- Strict uncrossing: for every crossing pair `ab, cd`, `w_{ab} + w_{cd}` strictly
exceeds both alternative pairings `w_{ac} + w_{bd}` and `w_{ad} + w_{bc}`. -/
def StrictUncrossing {n : ℕ} (cross : Edge n → Edge n → Prop) (w : Edge n → ℝ) : Prop :=
  ∀ e₁ e₂ : Edge n, cross e₁ e₂ →
    edgeCost w e₁.1.1 e₂.1.1 + edgeCost w e₁.1.2 e₂.1.2 < w e₁ + w e₂ ∧
    edgeCost w e₁.1.1 e₂.1.2 + edgeCost w e₁.1.2 e₂.1.1 < w e₁ + w e₂

/-- Cyclic successor on `Fin n` when `0 < n`. -/
def nextFin {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Edge set of the Hamiltonian cycle visiting `σ 0, σ 1, ..., σ (n - 1)` cyclically. -/
def tourEdges {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e =>
    ∃ i : Fin n,
      (e.1.1 = σ i ∧ e.1.2 = σ (nextFin hn i)) ∨
      (e.1.1 = σ (nextFin hn i) ∧ e.1.2 = σ i)

/-- A Hamiltonian cycle (tour) on `Fin n` for `n ≥ 3`. -/
def IsTour {n : ℕ} (hn : 3 ≤ n) (C : Finset (Edge n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n),
    C = tourEdges (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) σ

/-- Minimum-cost tour with respect to edge costs `w`. -/
def IsMinCostTour {n : ℕ} (hn : 3 ≤ n) (w : Edge n → ℝ) (C : Finset (Edge n)) : Prop :=
  IsTour hn C ∧ ∀ C' : Finset (Edge n), IsTour hn C' → ∑ e ∈ C, w e ≤ ∑ e ∈ C', w e

/-- Full star of edges incident to vertex `v`. -/
def starEdges {n : ℕ} (v : Fin n) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1.1 = v ∨ e.1.2 = v

/-- Edges of `H` with both endpoints in vertex subset `S`. -/
def inducedEdges {n : ℕ} (H : Finset (Edge n)) (S : Finset (Fin n)) : Finset (Edge n) :=
  H.filter fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S

/-- A Laman graph on `Fin n` has `2n - 3` edges and induces at most `2k - 3` edges
on every subset of `k ≥ 2` vertices. -/
def IsLamanGraph {n : ℕ} (H : Finset (Edge n)) : Prop :=
  H.card = 2 * n - 3 ∧
  ∀ S : Finset (Fin n), 2 ≤ S.card → (inducedEdges H S).card ≤ 2 * S.card - 3

/-! ### Cuts and the Subtour Elimination Relaxation -/

/-- Cut `δ S`: edges with exactly one endpoint in `S`. -/
def cutEdges {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter fun e => (e.1.1 ∈ S) ≠ (e.1.2 ∈ S)

/-- Indicator vector `b_S ∈ ℝ^E` of the cut `δ S`. -/
def cutVec {n : ℕ} (S : Finset (Fin n)) (e : Edge n) : ℝ :=
  if (e.1.1 ∈ S) ≠ (e.1.2 ∈ S) then 1 else 0

/-- Feasibility in the subtour elimination LP: `x ≥ 0`, `x(δ{i}) = 2`, and `x(δS) ≥ 2`
for every nonempty proper subset `S ⊂ Fin n`. -/
def IsSubtourFeasible {n : ℕ} (x : Edge n → ℝ) : Prop :=
  (∀ e : Edge n, 0 ≤ x e) ∧
  (∀ i : Fin n, ∑ e ∈ cutEdges {i}, x e = 2) ∧
  (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → 2 ≤ ∑ e ∈ cutEdges S, x e)

/-- Exactness of the subtour relaxation: some tour attains the minimum LP objective. -/
def IsSubtourExact {n : ℕ} (hn : 3 ≤ n) (w : Edge n → ℝ) : Prop :=
  ∃ C₀ : Finset (Edge n), IsTour hn C₀ ∧
    ∀ x : Edge n → ℝ, IsSubtourFeasible x → ∑ e ∈ C₀, w e ≤ ∑ e : Edge n, w e * x e

/-! ### Tree Path Incidence and Distances on `SimpleGraph.IsTree` -/

/-- Path incidence vector in `ℝ^{E(G)}` for the unique path between `leaf e.1.1` and
`leaf e.1.2` in a tree `G`. -/
noncomputable def treePathVec {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hTree : G.IsTree) (leaf : Fin n ↪ W) (e : Edge n) (te : G.edgeFinset) : ℝ :=
  if te.1 ∈ (hTree.existsUnique_path (leaf e.1.1) (leaf e.1.2)).choose.edges then 1 else 0

/-- Sum of edge lengths along the unique path between `leaf e.1.1` and `leaf e.1.2`. -/
noncomputable def treePathDist {n : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj]
    (hTree : G.IsTree) (leaf : Fin n ↪ W) (len : G.edgeFinset → ℝ) (e : Edge n) : ℝ :=
  ∑ te : G.edgeFinset, treePathVec hTree leaf e te * len te

/-! ### Rotation Systems, Kynčl Realizability, and Induced Crossings -/

/-- A rotation system on `Fin n`: for each vertex, a cyclic ordering of its neighbors. -/
abbrev RotSys (n : ℕ) := Fin n → List (Fin n)

/-- Every row is duplicate-free and contains exactly all vertices other than itself. -/
def IsValidRotSys {n : ℕ} (R : RotSys n) : Prop :=
  ∀ v : Fin n, (R v).Nodup ∧ ∀ u : Fin n, u ∈ R v ↔ u ≠ v

/-- Cyclic equivalence of two lists. -/
def IsCyclicShift {α : Type} (l₁ l₂ : List α) : Prop :=
  ∃ k : ℕ, l₂ = l₁.rotate k

/-- Two rotation systems are equivalent up to cyclic rotation of each vertex row. -/
def RotEquiv {n : ℕ} (R₁ R₂ : RotSys n) : Prop :=
  ∀ v : Fin n, IsCyclicShift (R₁ v) (R₂ v)

/-- Induced sub-rotation-system along an injection `f : Fin k ↪ Fin n`. -/
def restrictRot {n k : ℕ} (R : RotSys n) (f : Fin k ↪ Fin n) : RotSys k :=
  fun i => (R (f i)).filterMap fun x =>
    (List.finRange k).find? fun j => f j == x

/-- Simultaneous reflection: reverse the cyclic neighbor order at every vertex. -/
def reverseRot {n : ℕ} (R : RotSys n) : RotSys n :=
  fun v => (R v).reverse

/-- `S` appears as an induced sub-rotation-system of `R` (allowing simultaneous reflection). -/
def SubRotIso {n k : ℕ} (R : RotSys n) (S : RotSys k) : Prop :=
  ∃ (f : Fin k ↪ Fin n) (rev : Bool),
    RotEquiv (restrictRot (if rev then reverseRot R else R) f) S

/-- Forbidden 4-vertex rotation system of Bergold et al., Theorem 2.3 (Fig. 2). -/
def badRot4 : RotSys 4
  | 0 => [1, 2, 3]
  | 1 => [0, 2, 3]
  | 2 => [0, 3, 1]
  | 3 => [0, 1, 2]

/-- First forbidden 5-vertex rotation system of Bergold et al., Theorem 2.3 (Fig. 3). -/
def badRot5A : RotSys 5
  | 0 => [1, 2, 3, 4]
  | 1 => [0, 2, 3, 4]
  | 2 => [0, 3, 1, 4]
  | 3 => [0, 4, 2, 1]
  | 4 => [0, 3, 1, 2]

/-- Second forbidden 5-vertex rotation system of Bergold et al., Theorem 2.3 (Fig. 3). -/
def badRot5B : RotSys 5
  | 0 => [1, 2, 3, 4]
  | 1 => [0, 2, 4, 3]
  | 2 => [0, 3, 1, 4]
  | 3 => [0, 4, 2, 1]
  | 4 => [0, 1, 3, 2]

/-- Realizability condition from the forbidden rotations of Bergold et al., Theorem 2.3
(arXiv:2305.09432v1), which combines a finite obstruction classification with the
six-vertex prescribed-crossing criterion of Kynčl, Theorem 1 (arXiv:1608.05867v2):
no 4- or 5-vertex restriction is isomorphic (up to simultaneous reflection) to `badRot4`,
`badRot5A`, or `badRot5B`. -/
def IsKynclRealizable {n : ℕ} (R : RotSys n) : Prop :=
  ¬ SubRotIso R badRot4 ∧ ¬ SubRotIso R badRot5A ∧ ¬ SubRotIso R badRot5B

/-- Canonical crossed 4-vertex quadrilateral `(0, 1, 2, 3)` with diagonals `{0, 2}` and `{1, 3}`. -/
def quadRot : RotSys 4
  | 0 => [1, 2, 3]
  | 1 => [0, 2, 3]
  | 2 => [0, 1, 3]
  | 3 => [0, 1, 2]

/-- Crossing relation induced by a rotation system: `e₁` and `e₂` cross iff some 4-vertex
labeling sends `{0, 2}` and `{1, 3}` to `e₁, e₂` with induced rotation `quadRot`. -/
def rotCross {n : ℕ} (R : RotSys n) (e₁ e₂ : Edge n) : Prop :=
  ∃ f : Fin 4 ↪ Fin n,
    RotEquiv (restrictRot R f) quadRot ∧
    ((e₁.1.1 = f 0 ∧ e₁.1.2 = f 2) ∨ (e₁.1.1 = f 2 ∧ e₁.1.2 = f 0)) ∧
    ((e₂.1.1 = f 1 ∧ e₂.1.2 = f 3) ∨ (e₂.1.1 = f 3 ∧ e₂.1.2 = f 1))

/-! ### Explicit Rotation Systems and Join Operation -/

/-- Convex (regular `n`-gon) rotation system on `Fin n`. -/
def convexRot (n : ℕ) : RotSys n :=
  fun i => (List.finRange (n - 1)).map fun k =>
    ⟨(i.val + k.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Twisted rotation system on `Fin m`: at vertex `i`, `(m - 1, ..., i + 1, 0, ..., i - 1)`. -/
def twistedRot (m : ℕ) : RotSys m :=
  fun i =>
    ((List.finRange m).filter fun x => i < x).reverse ++
    ((List.finRange m).filter fun x => x < i)

/-- The 6-vertex simple drawing `D6` admitting no strict uncrossing costs. -/
def d6Rot : RotSys 6
  | 0 => [1, 2, 3, 4, 5]
  | 1 => [0, 5, 2, 4, 3]
  | 2 => [0, 3, 5, 4, 1]
  | 3 => [0, 2, 5, 4, 1]
  | 4 => [0, 5, 2, 1, 3]
  | 5 => [0, 1, 2, 3, 4]

/-- The 8-vertex simple drawing `A8` with all 28 edges crossed and exact strict uncrossing costs. -/
def a8Rot : RotSys 8
  | 0 => [1, 2, 3, 4, 5, 6, 7]
  | 1 => [0, 6, 5, 7, 4, 2, 3]
  | 2 => [0, 5, 7, 4, 6, 3, 1]
  | 3 => [0, 2, 6, 7, 1, 4, 5]
  | 4 => [0, 7, 6, 3, 1, 2, 5]
  | 5 => [0, 3, 4, 6, 1, 7, 2]
  | 6 => [0, 1, 5, 3, 4, 2, 7]
  | 7 => [0, 1, 5, 3, 6, 2, 4]

/-- Pull back a vertex `x ≠ p` along `p.succAbove : Fin m ↪ Fin (m + 1)`. -/
def predOfSuccAbove {m : ℕ} (p x : Fin (m + 1)) : Option (Fin m) :=
  (List.finRange m).find? fun i => p.succAbove i == x

/-- Combinatorial join of `R₁` on `Fin (m₁ + 1)` at `p` and `R₂` on `Fin (m₂ + 1)` at `q`,
producing a rotation system on `Fin (m₁ + m₂)` by replacing `p` with the `q`-row of `R₂`
and `q` with the `p`-row of `R₁`. -/
def joinRot {m₁ m₂ : ℕ} (R₁ : RotSys (m₁ + 1)) (p : Fin (m₁ + 1))
    (R₂ : RotSys (m₂ + 1)) (q : Fin (m₂ + 1)) : RotSys (m₁ + m₂) :=
  fun v =>
    if hv : v.val < m₁ then
      let u : Fin m₁ := ⟨v.val, hv⟩
      let qRow : List (Fin (m₁ + m₂)) :=
        ((R₂ q).filterMap (predOfSuccAbove q)).map (Fin.natAdd m₁)
      (R₁ (p.succAbove u)).flatMap fun x =>
        if x == p then qRow
        else ((predOfSuccAbove p x).map (Fin.castAdd m₂)).toList
    else
      let w : Fin m₂ := ⟨v.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hv) v.isLt⟩
      let pRow : List (Fin (m₁ + m₂)) :=
        ((R₁ p).filterMap (predOfSuccAbove p)).map (Fin.castAdd m₂)
      (R₂ (q.succAbove w)).flatMap fun y =>
        if y == q then pRow
        else ((predOfSuccAbove q y).map (Fin.natAdd m₁)).toList

end PlaneLamanTour
