# PlaneLamanTour

Standalone pure-kernel Lean 4 (`v4.35.0` + Mathlib `v4.35.0`) formalization of partial progress on Bergold, Felsner, Reddy, and Scheucher's Conjecture 1 ([arXiv:2305.09432v1](https://arxiv.org/abs/2305.09432), p. 3):

> Every simple drawing of $K_n$ with $n \ge 3$ contains a plane Hamiltonian subdrawing on $2n - 3$ edges.

Unrestricted Conjecture 1 remains open. This archive formalizes the full results of [Extending minimum tours to plane Laman graphs under strict uncrossing and subtour exactness](https://mathdiscoveries.org/results/arxiv-2305-09432-using-sat-to-study-plane-hamilt-synthesis) (`10` compared theorems: `6` core and `4` supporting), each proved in the library with `0 sorry`, `0 native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

> Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Compared Theorems (`Challenge.lean` / `comparator.json`)

### Core Theorems (`6`)

1. `PlaneLamanTour.tightPath_laman_completion` — For any $n \ge 3$, simple crossing relation `cross`, strict uncrossing edge costs `w`, unrooted trivalent tree over Mathlib `SimpleGraph.IsTree` with leaf set `Fin n`, arbitrary real pendant lengths and nonnegative internal lengths whose leaf-to-leaf path distance array satisfies $d \le w$, and edge subset $F$ tight ($d = w$ on $F$) with linearly independent path incidence vectors, there exists a plane Laman graph $H \supseteq F$.
2. `PlaneLamanTour.subtourExact_minTour_extends_to_plane_laman` — For any $n \ge 3$, simple crossing relation `cross`, and strict uncrossing edge costs `w` whose subtour elimination LP relaxation is exact, every minimum-cost Hamiltonian tour extends to a plane Laman graph (and hence yields a plane Hamiltonian subdrawing on $2n - 3$ edges).
3. `PlaneLamanTour.convex_sharpness_2n_minus_3` — For every $n \ge 3$, there exist a valid Kynčl-realizable rotation system `R` on `Fin n` and a strict uncrossing cost vector `w` with an exact subtour elimination LP relaxation such that every plane edge set of `rotCross R` has at most $2n - 3$ edges. The compared statement asserts existence only. The proof (`PlaneLamanTour/ConvexSharpness.lean`) constructs the witness as the regular convex $n$-gon rotation system `convexRot n` with chord-length costs `ngonCost n`; Comparator does not check that witness.
4. `PlaneLamanTour.d6_no_strict_uncrossing` — The explicit 6-vertex rotation system `d6Rot` is valid and Kynčl-realizable, yet admits no strict uncrossing edge cost vector whatsoever.
5. `PlaneLamanTour.small_orders_3_4_5_admit_exact_strict_uncrossing` — Every valid Kynčl-realizable rotation system on $n \in \{3, 4, 5\}$ vertices admits strict uncrossing costs with an exact subtour elimination LP relaxation (establishing $6$ as the sharp least order of an obstruction).
6. `PlaneLamanTour.order_ge_32_all_crossed_no_plane_star_tour` — For every $n \ge 32$, there exists a valid Kynčl-realizable rotation system admitting exact strict uncrossing costs in which every edge is crossed and for no vertex is the union of its full incident star with any tour plane.

### Supporting Theorems (`4`)

7. `PlaneLamanTour.rotCross_isSimpleCrossingRel` — The 4-vertex crossing relation `rotCross R` of any rotation system is symmetric and endpoint-disjoint.
8. `PlaneLamanTour.a8_exists_all_edges_crossed_exact_strict_uncrossing` — The explicit 8-vertex rotation system `a8Rot` is valid and Kynčl-realizable, every one of its 28 edges is crossed, and there exists a strict uncrossing cost vector with an exact subtour elimination LP relaxation.
9. `PlaneLamanTour.join_preserves_realizable_strict_uncrossing_and_subtour_exact` — If valid Kynčl-realizable rotation systems `R₁` on $m_1 + 1$ and `R₂` on $m_2 + 1$ vertices ($m_1, m_2 \ge 2$) each admit strict uncrossing costs with an exact subtour elimination LP relaxation, then the vertex-deletion join `joinRot R₁ p R₂ q` is valid and Kynčl-realizable, and there exists a strict uncrossing cost vector for it with an exact subtour elimination LP relaxation.
10. `PlaneLamanTour.twistedRot_realizable_and_exact_strict_uncrossing` — For every $m \ge 3$, the twisted rotation system `twistedRot m` is valid and Kynčl-realizable, and there exists a strict uncrossing cost vector with an exact subtour elimination LP relaxation. The compared statement asserts existence of the costs only. The proof (`PlaneLamanTour/JoinAndOrder32.lean`) supplies them as `twistedCost`, the square of the difference of the endpoint labels; Comparator does not check that witness.

## Modeling Boundary

Sections 1–2 (`tightPath_laman_completion` and `subtourExact_minTour_extends_to_plane_laman`) hold for any abstract simple crossing relation (`IsSimpleCrossingRel`), strictly generalizing topological simple drawings; trees are modeled directly over Mathlib `SimpleGraph.IsTree`. The rotation-system results of Sections 2–5 (`convex_sharpness_2n_minus_3` onward) represent simple drawings combinatorially by rotation systems avoiding the forbidden 4- and 5-vertex rotations of [Bergold et al., Theorem 2.3](https://arxiv.org/abs/2305.09432v1), which combines a finite obstruction classification with the six-vertex criterion for prescribed crossings in [Kynčl, Theorem 1](https://arxiv.org/abs/1608.05867v2) ([Kynčl 2020](https://doi.org/10.1007/s00454-020-00204-0)). See [`PlaneLamanTour/BARRIERS.md`](PlaneLamanTour/BARRIERS.md) for details.

## Building & Checking

```bash
lake build PlaneLamanTour Solution PlaneLamanTour.Sanity PlaneLamanTour.Verify Challenge
```

`Challenge.lean` contains 10 intentional `sorry` placeholders for Palomar Comparator comparison against `Solution.lean`. All proof modules (`PlaneLamanTour/*`), `Solution.lean`, `PlaneLamanTour/Sanity.lean`, and `PlaneLamanTour/Verify.lean` contain zero `sorry` and zero `native_decide`.

## Prior Work and Antecedents

- **Helena Bergold, Stefan Felsner, Meghana M. Reddy, and Manfred Scheucher** (2023), *"Using SAT to study plane Hamiltonian substructures in simple drawings"* (`https://arxiv.org/abs/2305.09432`) — arXiv:2305.09432v1 (2023); originating posing paper stating Conjecture 1, Observation 2.1, Figures 2-3, and Theorem 2.3 (forbidden rotation systems).
- **Jan Kynčl** (2020), *"Simple realizability of complete abstract topological graphs simplified"* (`https://doi.org/10.1007/s00454-020-00204-0`) — Discrete Comput. Geom. 64 (2020), 1-27. Theorem 1 in arXiv:1608.05867v2 gives the six-vertex test for complete abstract topological graphs. Bergold et al. give the forbidden rotations in Theorem 2.3.
- **Helena Bergold, Stefan Felsner, Meghana M. Reddy, Joachim Orthaber, and Manfred Scheucher** (2025), *"Plane Hamiltonian Cycles in Convex Drawings"* (`https://doi.org/10.1007/s00454-025-00752-3`) — Discrete Comput. Geom. (2025), arXiv:2403.12898v2; convex drawing results related to Conjecture 1.
- **Oswin Aichholzer, Joachim Orthaber, and Birgit Vogtenhuber** (2025), *"Separable Drawings: Extendability and Crossing-Free Hamiltonian Cycles"* (`https://doi.org/10.7155/jgaa.v29i3.3004`) — J. Graph Algorithms Appl. 29 (2025), arXiv:2410.09922v2; Theorem 10 on p. 11 constructs a plane Hamiltonian subdrawing with at least 2n−3 edges for separable drawings.
- **Helena Bergold and Manfred Scheucher** (2025), *"Investigating Simple Drawings of K_n using SAT"* (`https://arxiv.org/abs/2504.02650`) — arXiv:2504.02650v1 (2025); Theorem 5.6 verifies the Hamiltonian subdrawing claim through order nine.
- **Oswin Aichholzer, Joachim Orthaber, and Birgit Vogtenhuber** (2023), *"Towards Crossing-Free Hamiltonian Cycles in Simple Drawings of Complete Graphs"* (`https://arxiv.org/abs/2303.15610`) — arXiv:2303.15610v2, p. 15, Figure 11(b) and the paragraph following Corollary 3.14 discuss plane paths with label steps at most two in the twisted drawing.
- **Oswin Aichholzer, Alfredo Garcia, Javier Tejel, Birgit Vogtenhuber, and Alexandra Weinberger** (2023), *"Twisted Ways to Find Plane Structures in Simple Drawings of Complete Graphs"* (`https://doi.org/10.1007/s00454-023-00610-0`) — The nested crossing rule appears in arXiv:2203.06143v1, p. 2, footnote 1. Figure 9 (left), p. 11 gives the D6 rotation after sending labels 0 through 5 to 1,3,4,5,6,2 in order. The strict cost obstruction follows from cancellation in the present proof.
- **Oswin Aichholzer, Alfredo Garcia, Javier Tejel, Birgit Vogtenhuber, and Alexandra Weinberger** (2025), *"Characterizing and Recognizing Twistedness"* (`https://arxiv.org/abs/2508.16178`) — arXiv:2508.16178v1 (2025); Theorem 1, p. 3 requires n at least seven for the five-vertex test of generalized twistedness. Figure 2 illustrates the six-vertex exception.
- **Alfredo Garcia, Javier Tejel, Birgit Vogtenhuber, and Alexandra Weinberger** (2022), *"Empty Triangles in Generalized Twisted Drawings of K_n"* (`https://arxiv.org/abs/2208.05819`) — arXiv:2208.05819v1 (2022); Theorem 1, p. 2 counts 2n−4 empty triangles for n at least four in generalized twisted drawings.
- **Helena Bergold, Joachim Orthaber, Manfred Scheucher and Felix Schröder** (2024), *"Holes in Convex and Simple Drawings"* (`https://arxiv.org/abs/2409.01723`) — arXiv:2409.01723 (2024); the proof of Theorem 3.3 uses a compatible spanning tree and a star.
- **Sylvia Boyd and Paul Elliott-Magwood** (2010), *"Structure of the extreme points of the subtour elimination polytope of the STSP"* (`https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B23/pdf/B23_002.pdf`) — RIMS Kôkyûroku Bessatsu B23 (2010), 33-47. Theorem 2.1 records the Boyd and Pulleyblank bound on the support of an extreme subtour solution.
- Aichholzer, Garcia, "Twisted Ways to Find Plane Structures in Simple Drawings of (arxiv:2203.06143)" ([arXiv:2203.06143](https://arxiv.org/abs/2203.06143)).
- Garcia, Tejel, "Empty Triangles in Generalized Twisted Drawings of K_n (arxiv:2208.05819)" ([arXiv:2208.05819](https://arxiv.org/abs/2208.05819)).
- Aichholzer, Orthaber, "Towards crossing-free Hamiltonian cycles in simple drawings (arxiv:2303.15610)" ([arXiv:2303.15610](https://arxiv.org/abs/2303.15610)).
- Bergold, Felsner, "Using SAT to study plane Hamiltonian substructures in simple (arxiv:2305.09432)" ([arXiv:2305.09432](https://arxiv.org/abs/2305.09432)).
- Bergold, Felsner, "Plane Hamiltonian Cycles in Convex Drawings (arxiv:2403.12898)" ([arXiv:2403.12898](https://arxiv.org/abs/2403.12898)).
- Bergold, Orthaber, Scheucher and Schröder, "Holes in Convex and Simple Drawings (arxiv:2409.01723)" ([arXiv:2409.01723](https://arxiv.org/abs/2409.01723)).
- Aichholzer, Orthaber, "Separable Drawings: Extendability and Crossing-Free Hamilton (arxiv:2410.09922)" ([arXiv:2410.09922](https://arxiv.org/abs/2410.09922)).
- Bergold, Scheucher, "Investigating Simple Drawings of K_n using SAT (arxiv:2504.02650)" ([arXiv:2504.02650](https://arxiv.org/abs/2504.02650)).
- Aichholzer, Garcia, "Characterizing and Recognizing Twistedness (arxiv:2508.16178)" ([arXiv:2508.16178](https://arxiv.org/abs/2508.16178)).
- Aichholzer, Garcia, "Twisted Ways to Find Plane Structures in Simple Drawings of (doi:10.1007/s00454-023-00610-0)" ([doi:10.1007/s00454-023-00610-0](https://doi.org/10.1007/s00454-023-00610-0)).
- Bergold, Felsner, "Plane Hamiltonian Cycles in Convex Drawings (doi:10.1007/s00454-025-00752-3)" ([doi:10.1007/s00454-025-00752-3](https://doi.org/10.1007/s00454-025-00752-3)).
- Aichholzer, Orthaber, "Separable Drawings: Extendability and Crossing-Free Hamilton (doi:10.7155/jgaa.v29i3.3004)" ([doi:10.7155/jgaa.v29i3.3004](https://doi.org/10.7155/jgaa.v29i3.3004)).

**Related sparsity bounds**

Daniel Irving Bernstein (2017), [Completion of tree metrics and rank-2 matrices](https://arxiv.org/abs/1612.06797), Sections 3 and 4, discusses the leaf-path vectors and the Laman bounds for bases. `tightPath_laman_completion` needs such a bound, at most `2k-3` tight pairs among any `k` leaves. The library proves it by its own rank argument, as `finrank_restrict_laminarSpace_le` in `LaminarTree.lean`. [Boyd and Elliott-Magwood, Theorem 2.1](https://www.kurims.kyoto-u.ac.jp/~kenkyubu/bessatsu/open/B23/pdf/B23_002.pdf) records a support bound on extreme subtour solutions. The extension proof gives its own rank argument and enforces the prescribed crossing inequalities. Neither comparison supplies an external Lean hypothesis.

Alfredo García, Alexander Pilz and Javier Tejel (2022), [On Plane Subgraphs of Complete Topological Drawings](https://arxiv.org/abs/2209.03072), Corollary 6, give a spanning tree compatible with a prescribed star. [Bergold, Orthaber, Scheucher and Schröder, proof of Theorem 10](https://doi.org/10.7155/jgaa.v29i3.2999) uses this star and tree together to obtain an empty quadrilateral. A tour compatible with the entire star requires a spanning path on the remaining vertices.

**Rotation data**

Oswin Aichholzer, Birgit Vogtenhuber and Alexandra Weinberger,
[Different Types of Isomorphisms of Drawings of Complete Multipartite Graphs](https://doi.org/10.1007/978-3-031-49275-4_3),
[preprint, page 3](https://arxiv.org/pdf/2308.10735v1#page=3),
distinguish the crossing pairs of a complete drawing from the order of
crossings on each individual edge. The six-vertex cost obstruction uses
only the pairs.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
