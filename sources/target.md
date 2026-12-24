# Bergold et al.’s Conjecture 1 for drawings with strict uncrossing costs and an exact subtour relaxation

Bergold, Felsner, Reddy and Scheucher, [*Using SAT to study plane
Hamiltonian substructures in simple drawings*, arXiv:2305.09432v1,
Conjecture 1, p. 3](https://arxiv.org/pdf/2305.09432v1#page=3), state

> Every simple drawing of \(K_n\) with \(n\ge 3\) contains a plane Hamiltonian subdrawing on \(2n-3\) edges.

Let \(V\) have \(n\ge3\) elements and \(E=\binom V2\). A simple drawing
of the complete graph places the vertices at distinct points in the plane
or on the sphere and represents each edge by a Jordan arc between its ends
avoiding other vertices. Two edges meet at most once, at a shared endpoint
or a proper interior crossing, with no triple crossing. A plane set consists
of original drawn edges with no crossing pair. A tour is a cycle through
all vertices exactly once. A set is Hamiltonian if it contains a tour.
A Laman graph here has \(2n-3\) edges on \(V\) and induces at most
\(2k-3\) edges on every subset of \(k\ge2\) vertices.

Write \(\delta S\) for the edges with exactly one end in \(S\), and
\(x(B)=\sum_{e\in B}x_e\). Real edge costs \(w\) satisfy **strict
uncrossing** if for every crossing of \(ab\) with \(cd\),
\[
 w_{ab}+w_{cd}>\max(w_{ac}+w_{bd},w_{ad}+w_{bc}).
\]
The subtour relaxation minimizes \(w\cdot x\) subject to
\[
 x\ge0,\quad x(\delta\{i\})=2\ (i\in V),\qquad
 x(\delta S)\ge2\quad(\varnothing\ne S\subsetneq V).
\]
It is exact if its minimum equals the least tour cost. This allows
fractional optima alongside a tour.

## Theorem

For every such drawing and every strict uncrossing cost vector with
exact subtour relaxation, **each minimum-cost tour extends to a plane
Laman graph**. In particular Conjecture 1 holds for every drawing
admitting such costs. The extensions may depend on the tour. For every
\(n\ge3\) some drawing in this class has no plane set larger than
\(2n-3\).

More generally, take any strict uncrossing costs, without assuming
exactness. Let a tree have leaf set \(V\), all nonleaves of degree three,
real lengths on pendant edges and nonnegative lengths on internal edges.
Let \(d_{ij}\) be the sum of lengths on the unique leaf-to-leaf path
from \(i\) to \(j\), and assume \(d\le w\) coordinatewise.
For every \(F\subseteq E\) with \(d_e=w_e\) on \(F\) whose path
incidence vectors in \(\mathbb R^{E(\mathrm{tree})}\) are linearly
independent, there is a plane Laman graph containing \(F\). Path incidence
means one on the path edges and zero elsewhere.

## Range and limitation

* For every \(n\ge32\) there exists a simple drawing admitting strict
  uncrossing costs with exact subtour relaxation, in which every edge
  is crossed and for no vertex is the union of its full incident star
  with any tour plane.
* Six is the least order of a simple drawing admitting no strict
  uncrossing costs whatsoever. Every drawing of order three through
  five admits strict uncrossing costs with exact subtour relaxation.

The unrestricted conjecture is left open.
