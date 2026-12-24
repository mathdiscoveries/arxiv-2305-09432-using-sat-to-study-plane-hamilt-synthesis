# Formalization Scope and Representation Boundary

This standalone Lean 4 package (`PlaneLamanTour`, Lean `v4.35.0` + Mathlib `v4.35.0`)
proves 10 compared theorems (6 core and 4 supporting). The proofs in the library use zero
`sorry`, zero `native_decide`, and only the three standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Representation Boundary (Published Topological-to-Combinatorial Equivalence)

- **Sections 1–2 (`tightPath_laman_completion` and `subtourExact_minTour_extends_to_plane_laman`):**
  Proved for *any* symmetric endpoint-disjoint crossing relation
  `IsSimpleCrossingRel cross` on `Edge n` (`n ≥ 3`). Because every topological simple
  drawing of `K_n` on the plane or sphere induces a symmetric endpoint-disjoint pair
  crossing relation (`rotCross_isSimpleCrossingRel` verifies this for rotation systems),
  these two core theorems apply to topological simple drawings without any combinatorial
  reduction, under their stated hypotheses. Both need real costs `w` with strict uncrossing.
  The tree theorem also needs a trivalent tree with real pendant and nonnegative internal
  lengths, path lengths at most `w`, and a tight edge set with linearly independent path
  vectors. The tour theorem also needs an exact subtour relaxation and a minimum-cost tour.
  Moreover, `tightPath_laman_completion` is formulated directly on
  Mathlib's `SimpleGraph.IsTree` with explicit degree-1 leaves and degree-3 internal
  vertices.
- **Sections 2–5 (`convex_sharpness_2n_minus_3`, `d6_no_strict_uncrossing`,
  `small_orders_3_4_5_admit_exact_strict_uncrossing`,
  `order_ge_32_all_crossed_no_plane_star_tour`, `a8_exists_all_edges_crossed_exact_strict_uncrossing`,
  `join_preserves_realizable_strict_uncrossing_and_subtour_exact`,
  `twistedRot_realizable_and_exact_strict_uncrossing`):**
  Simple drawings of `K_n` are represented combinatorially by valid rotation systems
  `IsValidRotSys R` satisfying the forbidden-rotation criterion
  `IsKynclRealizable R` (no 4-vertex restriction isomorphic up to simultaneous reflection
  to `badRot4`, and no 5-vertex restriction isomorphic up to simultaneous reflection to
  `badRot5A` or `badRot5B`), with crossings defined by `rotCross R`.

  The interpretation by Jordan arcs uses [Bergold, Felsner, Reddy
  and Scheucher, Theorem 2.3](https://arxiv.org/abs/2305.09432v1).
  It combines a finite obstruction classification with the local
  realizability criterion for prescribed crossings in complete abstract
  topological graphs in [Kynčl, Theorem 1](https://arxiv.org/abs/1608.05867v2).
  This topological equivalence is external to the ten compared statements.
  The finite predicates and their applications are kernel-checked.
- **Open problem boundary:**
  Unrestricted Conjecture 1 of Bergold, Felsner, Reddy, and Scheucher (arXiv:2305.09432v1)
  remains open. This formalization covers the strict-uncrossing / exact-subtour class and
  its exact range and limitation theorems.

## Related sparsity bounds

[Bernstein, Sections 3 and 4](https://arxiv.org/abs/1612.06797v2) discusses the leaf-path vectors and the Laman bounds for bases. [Boyd and Elliott-Magwood, Theorem 2.1](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B23/pdf/B23_002.pdf) records a support bound on extreme subtour solutions. The extension proof gives its own rank argument and enforces the prescribed crossing inequalities. Neither comparison supplies an external Lean hypothesis.

[García, Pilz and Tejel, Corollary 6](https://arxiv.org/abs/2209.03072v1) gives a spanning tree compatible with a prescribed star. [Bergold, Orthaber, Scheucher and Schröder, proof of Theorem 10](https://doi.org/10.7155/jgaa.v29i3.2999) uses this star and tree together to obtain an empty quadrilateral. A tour compatible with the entire star requires a spanning path on the remaining vertices.

[Figure 9, left, of Aichholzer et al.](https://arxiv.org/abs/2203.06143v1)
depicts the six-vertex system after the relabeling (1,3,4,5,6,2).
The finite obstruction proof compares costs on this rotation.
The identification with the printed drawing is a source attribution.
[Theorem 10 for separable drawings](https://arxiv.org/abs/2410.09922v2)
and the [twisted paths of Figure 11(b)](https://arxiv.org/abs/2303.15610v2)
provide context for the extension and tour results.

The six-vertex comparison identifies cyclic rotations and crossing pairs.
The [discussion after Figure 1(b)](https://arxiv.org/pdf/2308.10735v1#page=3)
explains why one cannot infer the order of crossings along each edge at
this size. The cost obstruction makes no assertion about that order.
