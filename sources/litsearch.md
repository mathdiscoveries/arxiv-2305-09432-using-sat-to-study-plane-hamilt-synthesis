# Search log

> This package omits the external script described here.

Claim: Bergold et al.’s Conjecture 1 holds for strict uncrossing costs with an exact subtour relaxation
Pod: arxiv-2305-09432-using-sat-to-study-plane-hamilt-synthesis; role: novelty.
Written with the external script (the literature-search skill).

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-20T09:09:01Z | arxiv |  |  | simple drawings plane Hamiltonian 2n-3 | 1 | 1 | records/20261220T090901Z-arxiv-simple-drawings-plane-hamiltonian-2n-3.json |
| 2026-12-20T09:09:02Z | hexagon |  |  | simple drawings plane Hamiltonian cycle Rafla 2n-3 Laman subtour | 0 | 0 | records/20261220T090902Z-hexagon-simple-drawings-plane-hamiltonian-cycle.json |
| 2026-12-20T09:09:04Z | datacite |  |  | simple drawings plane Hamiltonian cycle Rafla | 5 | 5 | records/20261220T090904Z-datacite-simple-drawings-plane-hamiltonian-cycle.json |
| 2026-12-20T09:09:07Z | oeis |  |  | simple drawings complete graph plane Hamiltonian | 2 | 2 | records/20261220T090907Z-oeis-simple-drawings-complete-graph-plane-ham.json |
| 2026-12-20T09:09:10Z | scholar | arxiv-2305-09432-using-sat-to-study-plane-hamilt-synthesis | novelty | Using SAT to study plane Hamiltonian substructures in simple drawings |  | 1 | records/20261220T090910Z-scholar-using-sat-to-study-plane-hamiltonian-sub.json |
| 2026-12-20T09:09:13Z | core | arxiv-2305-09432-using-sat-to-study-plane-hamilt-synthesis | novelty | simple drawings plane Hamiltonian cycle Rafla | 6944227 | 10 | records/20261220T090913Z-core-simple-drawings-plane-hamiltonian-cycle.json |
| 2026-12-20T09:09:25Z | arxiv |  |  | Bergold simple drawings Hamiltonian | 4 | 4 | records/20261220T090925Z-arxiv-bergold-simple-drawings-hamiltonian.json |
| 2026-12-20T09:09:28Z | arxiv |  |  | plane Hamiltonian simple drawings complete graph | 4 | 4 | records/20261220T090928Z-arxiv-plane-hamiltonian-simple-drawings-comple.json |
| 2026-12-20T09:09:33Z | arxiv |  |  | subtour relaxation Laman plane Hamiltonian | 0 | 0 | records/20261220T090933Z-arxiv-subtour-relaxation-laman-plane-hamiltoni.json |
| 2026-12-20T09:09:40Z | scholar | arxiv-2305-09432-using-sat-to-study-plane-hamilt-synthesis | novelty | "Bergold" "2n-3" "simple drawings" Hamiltonian |  | 7 | records/20261220T090940Z-scholar-bergold-2n-3-simple-drawings-hamiltonian.json |
| 2026-12-20T09:09:42Z | scholar | arxiv-2305-09432-using-sat-to-study-plane-hamilt-synthesis | novelty | "subtour" "Laman" "plane" "Hamiltonian" |  | 2 | records/20261220T090942Z-scholar-subtour-laman-plane-hamiltonian.json |
| 2026-12-20T09:09:44Z | datacite |  |  | plane Hamiltonian Laman subtour uncrossing | 0 | 0 | records/20261220T090944Z-datacite-plane-hamiltonian-laman-subtour-uncrossi.json |
| 2026-12-20T09:10:31Z | zbmath |  |  | simple drawings plane Hamiltonian 2n-3 | 1 | 1 | records/20261220T091031Z-zbmath-simple-drawings-plane-hamiltonian-2n-3.json |
| 2026-12-20T09:10:34Z | scholar | arxiv-2305-09432-using-sat-to-study-plane-hamilt-synthesis | novelty | "subtour" "2n-3" "Hamiltonian" OR "Laman" |  | 10 | records/20261220T091034Z-scholar-subtour-2n-3-hamiltonian-or-laman.json |
| 2026-12-20T09:10:49Z | arxiv |  |  | Twisted Ways to Find Plane Structures in Simple Drawings | 0 | 0 | records/20261220T091049Z-arxiv-twisted-ways-to-find-plane-structures-in.json |
| 2026-12-20T09:10:51Z | arxiv |  |  | Towards crossing-free Hamiltonian cycles in simple drawings | 0 | 0 | records/20261220T091051Z-arxiv-towards-crossing-free-hamiltonian-cycles.json |
| 2026-12-20T09:10:57Z | arxiv |  |  | Characterizing and Recognizing Twistedness | 1 | 1 | records/20261220T091057Z-arxiv-characterizing-and-recognizing-twistedne.json |
| 2026-12-20T09:11:03Z | arxiv |  |  | Empty Triangles in Generalized Twisted Drawings | 0 | 0 | records/20261220T091103Z-arxiv-empty-triangles-in-generalized-twisted-d.json |

## Candidates

| id | engine | source | title | verdict | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2305.09432v1 | Using SAT to study plane Hamiltonian substructures in simple drawings | relative | Originating paper posing Conjecture 1 (every simple drawing of K_n contains a plane Hamiltonian subgraph with 2n-3 edges) and proving it for convex drawings; does not use strict uncrossing costs, subtour LP exactness, or Laman graph extensions. |
| C2 | arxiv | arXiv:2403.12898v2 / doi:10.1007/s00454-025-00752-3 | Plane Hamiltonian Cycles in Convex Drawings | relative | Proves Rafla's conjecture, Hamiltonian connectivity, pancyclicity, and star-based 2n-3 plane Hamiltonian subdrawings for convex drawings; does not cover strict uncrossing costs, subtour LP exactness, or the n>=32 class with no plane tour-plus-star. |
| C3 | arxiv | arXiv:2410.09922v2 / doi:10.7155/jgaa.v29i3.3004 | Separable Drawings: Extendability and Crossing-Free Hamiltonian Cycles | relative | Introduces separable drawings (extending generalized convex and 2-page book drawings) and proves crossing-free Hamiltonian cycles and plane Hamiltonian connectivity; does not prove Conjecture 1 via strict uncrossing costs, exact subtour LP, or plane Laman extensions. |
| C4 | arxiv | arXiv:2504.02650v1 | Investigating Simple Drawings of K_n using SAT | relative | Uses a SAT framework to test Rafla's conjecture, Bergold et al.'s 2n-3 conjecture, and Harborth's conjecture on small n and subclasses; does not prove the subtour-LP strict-uncrossing Laman theorem. |
| C5 | core | arXiv:2303.15610 | Towards crossing-free Hamiltonian cycles in simple drawings of complete graphs | relative | Studies crossing-free Hamiltonian cycles and paths in subclasses of simple drawings; does not address Bergold et al.'s 2n-3 conjecture, strict uncrossing costs, subtour LP exactness, or plane Laman graphs. |
| C6 | web | arXiv:2203.06143v1 / doi:10.1007/s00454-023-00610-0 | Twisted Ways to Find Plane Structures in Simple Drawings of Complete Graphs | relative | Introduces generalized twisted drawings and proves lower bounds on plane paths and disjoint edges in simple drawings of K_n; does not address Bergold et al.'s Conjecture 1, subtour LP, or plane Laman extensions. |
| C7 | arxiv | arXiv:2508.16178v1 | Characterizing and Recognizing Twistedness | relative | Gives combinatorial characterization and recognition algorithms for generalized twisted drawings via abstract rotation systems; does not prove Conjecture 1 or use strict uncrossing costs or subtour LP. |
| C8 | web | arXiv:2208.05819v1 | Empty Triangles in Generalized Twisted Drawings of K_n | relative | Proves generalized twisted simple drawings of K_n have exactly 2n-4 empty triangles; does not address Bergold et al.'s Conjecture 1, plane Hamiltonian subgraphs, or subtour LP. |
| C9 | scholar | arXiv:2409.01723 | Holes in convex and simple drawings | relative | Studies empty cycles and holes in convex and simple drawings, using star-based plane subdrawings with 2n-3 edges; does not consider strict uncrossing costs, subtour LP exactness, or Laman graphs. |
| C10 | scholar | Boyd & Elliott-Magwood (2010) | Structure of the extreme points of the subtour elimination polytope of the STSP | relative | Studies the <=2n-3 edge sparsity of extreme points of the symmetric TSP subtour elimination polytope in combinatorial optimization; does not connect this to simple drawings of K_n, strict uncrossing costs, or plane Laman extensions of minimum-cost tours. |

## Unavailable

## Not searched

- OpenAlex API was in HTTP 429 cooldown at the time of this audit (per the brief's pre-computed 1-hop walk) and was intentionally skipped in favor of DataCite, zbMATH, arXiv, Semantic Scholar, CORE, Hexagon, and OEIS.
- Paywalled print monographs, unindexed workshop/seminar notes, and private unpublished manuscripts not indexed by arXiv, DataCite, zbMATH, Semantic Scholar, CORE, or GitHub.
