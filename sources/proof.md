# Extending tours by tight paths in trees

We address [Bergold, Felsner, Reddy and Scheucher, arXiv:2305.09432v1,
Conjecture 1](https://arxiv.org/pdf/2305.09432v1#page=3). Throughout,
an edge set in a fixed simple drawing is plane when it contains no
crossing pair. The goal is to retain a spanning cycle while reaching
\(2n-3\) original edges. Write \(V\) for the \(n\ge3\) vertices,
\(E=\binom V2\), and \(b_S\in\mathbb R^E\) for the indicator of the
cut of \(S\). A tour visits all vertices once cyclically. Costs \(w\)
satisfy strict uncrossing when the sum on each crossing pair strictly
exceeds the sum on **each** alternative pairing of its endpoints.

## 1. Completing independent tight paths

Use unrooted trees with leaves labeled by \(V\), no degree-two vertices,
arbitrary real pendant lengths and nonnegative internal lengths. Each
tree edge contributes its length times the cut vector of its leaf split
to the array \(d\) of path lengths. We call a pair tight if \(d_{ij}=w_{ij}\)
when \(d\le w\).

**Tight pairs are plane.** On four leaves the induced tree, suppressing
degree-two vertices, has either one branch point or two. Among the three
pair sums of distances the maximum occurs at least twice. Indeed each
pendant contribution occurs once in each sum, and an internal segment of
nonnegative length contributes twice in two sums and zero in the third.
If two tight edges crossed, their sum in \(d\) would strictly exceed
both other sums by
strict uncrossing and \(d\le w\). This is impossible.

**Linear spaces of trees.** For each tree topology \(T\) let \(L_T\)
be the span of its edge cut vectors. These vectors are independent.
For a pendant edge at \(i\), choose leaves \(j,k\) in two other branches
at its neighbor. Its length is \((d_{ij}+d_{ik}-d_{jk})/2\).
For an internal edge choose \(i,j\) in distinct other branches at one
end and \(k,l\) in distinct other branches at the other end. Its length
is \((d_{ik}+d_{jl}-d_{ij}-d_{kl})/2\). These formulas work even on
the whole linear span. A trivalent tree has \(2n-3\) edges by degree
counting. Resolving any higher degree vertex by a trivalent tree of
zero-length connections preserves distances. There are finitely many
topologies, each giving a closed cone since the internal length
inequalities are closed in its span.

Suppose \(F\) is tight at a trivalent tree as in the general assertion
and its path rows are independent. We may perturb the costs for this
proof. First make all internal lengths strictly positive by arbitrarily
small changes, then vary all lengths in a small open box. The resulting
coordinates \(d_F\) range over an open set by row independence. Set
\(w'_F=d_F\). For every other pair choose \(w'_{ij}\) independently in
a small open interval strictly above the new distance and near its old
cost. This is possible even for originally tight pairs by choosing
the changes sufficiently small and the intervals slightly above the
old costs. Thus an open set of cost arrays is available, still satisfying
all strict crossing inequalities and admitting a tree tight on \(F\).

Choose \(w'\) there so that for every topology \(T\) and pair set \(I\)
for which the coordinate projection \(L_T\to\mathbb R^I\) is not onto,
\(w'_I\) lies outside its image. The exclusions are finitely many proper
linear subspaces in cost space. Consequently, at *every* feasible tree
for \(w'\), the rows of all tight pairs are independent in that topology.

Consider all tree arrays \(d\le w'\) tight on \(F\). Maximize
\(c\cdot d\) for a generic strictly positive vector \(c\).
A maximum exists. The feasible set is nonempty and closed, and in the
upper level set of any feasible point each coordinate is bounded below
by positivity of \(c\) and the upper bounds on all other coordinates.
Here are the precise genericity requirements. For every topology and
set of coordinates, if their common kernel in its span is nonzero,
choose \(c\) nonorthogonal to that kernel. Also avoid orthogonality to
the finitely many nonzero directions described in the next paragraph,
one per topology, full-rank tight coordinate basis and possible split.
All these exclusions are proper subspaces.

Contract all zero internal edges of an optimizing tree, obtaining \(T\).
Let \(I\) be all its tight pairs. Projection on \(I\) is injective on
\(L_T\), since otherwise a small motion of either sign in the kernel
preserves tightness, positive internal lengths and all slack bounds,
and one such motion improves the objective. By the choice of \(w'\)
the projection is also onto. Write \(P\) for the linear map sending an
array to the unique element of \(L_T\) agreeing on \(I\).

If a vertex has degree \(r\ge4\), write \(B_1,\ldots,B_r\) for the leaf
sets of its branches. For each \(i<j\) split off these two branches by a
new edge. Put \(u_{ij}=b_{B_i\cup B_j}\). The direction
\(h_{ij}=u_{ij}-P u_{ij}\) is nonzero by independence in the refined
tree and vanishes on \(I\). A small positive step is feasible, giving
the new edge positive length and adjusting the old lengths by the
second term. But
\[
 \sum_{i<j}u_{ij}=(r-2)\sum_i b_{B_i}\in L_T.
\]
A pair in distinct branches contributes \(2(r-2)\) on each side,
and one within a branch contributes zero. Thus the \(h_{ij}\) sum to
zero. Their objective changes are all nonzero by genericity, so some
step improves the maximum. This contradiction proves trivalence.

Hence \(|I|=2n-3\), \(I\supseteq F\), and \(I\) is plane by strict
uncrossing for \(w'\). For any \(k\ge2\) leaves their path lengths factor
linearly through the edge lengths of the minimal subtree on them after
suppressing degree-two vertices by summing lengths. This uses at most
\(2k-3\) parameters, including one for \(k=2\). Independence of the
tight rows therefore bounds the number induced by these leaves by
\(2k-3\). This proves the Laman assertion. The perturbation selected
edges of the original drawing and retained every prescribed edge.

## 2. Why the subtour condition supplies the tree

The relaxation is \(x\ge0\), \(b_{\{i\}}\cdot x=2\) for all vertices,
and \(b_S\cdot x\ge2\) for all nonempty proper sets. Fix a root leaf
\(o\). Use only nonsingleton splits with both parts of size at least
two, represented by the side \(S\) excluding \(o\), in the inequalities.
The omitted constraints are repetitions or follow from degrees. By
finite-dimensional linear programming duality there is an optimal dual
\[
 d=\sum_i p_i b_{\{i\}}+\sum_S z_S b_S\le w,\qquad
 z_S\ge0,\qquad \text{value }2\sum_i p_i+2\sum_S z_S
\]
with unrestricted \(p_i\). The primal is feasible and bounded since
tours are feasible and degrees bound every variable.

Choose an optimum minimizing \(\sum_S z_S |S|(n-|S|)\). This linear
minimum is attained on the optimal face since it is bounded below.
If two positive sets \(A,B\) overlap without containment, subtract
\(t=\min(z_A,z_B)\) from both and add it on their intersection and
union, using the corresponding pendant variable for a singleton side.
Both new cuts are proper since the union omits \(o\).
The array cannot increase since
\(b_A+b_B-b_{A\cap B}-b_{A\cup B}\) is twice the indicator of edges
between the two differences. The dual value stays fixed, and the
secondary objective decreases by at least
\(2t|A\setminus B||B\setminus A|>0\), including when new pendant
terms are omitted from that objective. Thus the positive sets are
laminar, meaning nested or disjoint.

They give a tree. Use \(V\setminus\{o\}\) as top node, include the
positive sets and all nonroot singletons, and connect each proper
node to its minimal strict superset with the corresponding length
\(z_S\) or \(p_i\). Attach \(o\) at the top by length \(p_o\).
The children partition each nonsingleton node into at least two parts.
This tree represents the displayed array.

If the relaxation is exact, take **any** cheapest tour \(C\). Its
indicator is optimal. In the duality gap all edge slacks used by the
tour and all products of positive cut weights with excess cut counts
are nonnegative and sum to zero. Thus all tour edges are tight and
every positive split is traversed exactly twice. Each such set is an
interval in the tour order cut at \(o\). Resolve high degrees by grouping
successive child intervals into binary groups with new lengths zero.
The result is trivalent with every split circularly consecutive in \(C\).

In any linear dependence of the tour path rows, each pendant column
forces the two incident coefficients to sum to zero. Odd tours thus
have only the zero dependence. For even \(n\ge4\) the coefficients
alternate. Some two leaves share a neighbor, since there are only
\(n-2\) internal vertices. These two are consecutive on the tour by
the split separating them from the rest. The corresponding column
uses exactly the two flanking tour edges, whose coefficients are
equal. Their sum vanishes, proving independence over the reals.
Section 1 now applies to \(F=C\).

For sharpness use points in strictly convex position with generic
straight chords. Assign costs equal to the chord lengths of a regular
polygon in the same cyclic order. Crossings correspond to alternating
endpoints in both configurations. The two diagonals of any quadrilateral
in the regular polygon have larger total length than either reconnection
by strict triangle inequalities at the crossing.
Every boundary edge has minimum cost and every feasible vector
has total mass \(n\), so the perimeter is optimal. Every plane set
extends by polygon sides and diagonals to a triangulation with
\(2n-3\) edges, by subdivision of convex faces and Euler's formula.

## 3. Small certificates and the threshold

We use [Observation 2.1, Figure 2, Figure 3 and Theorem 2.3 of the
source](https://arxiv.org/pdf/2305.09432v1#page=5). A row lists the
neighbors cyclically, in increasing row-index order starting at vertex
zero. A rotation system is realizable precisely when no restriction is
isomorphic, allowing simultaneous reflection, to one of the following
three systems in zero-based notation.

```text
123 023 031 012
1234 0234 0314 0421 0312
1234 0243 0314 0421 0132
```

On four vertices the crossed rotations are exactly the four restrictions
of a single oriented quadrilateral order, omitting each vertex in turn.
The crossing is between the diagonals. The other drawable case is plane.
This provides a finite test needing no choices of crossing order along
the arcs.

Here are the two rotation systems used below.

```text
D6    12345 05243 03541 02541 05213 01234
A8    1234567 0657423 0574631 0267145 0763125 0346172 0153427 0153624
```

For each size four and five, restrict to each subset and label in
increasing order. Normalize each row by cyclically moving its smallest
entry to the front. Compare with all relabelings of the corresponding
forbidden systems and their reflections normalized the same way.
There are zero hits for both drawings. The four-set test gives 15
crossings in D6 and 42 in A8, involving all 28 edges in A8.
The offline checker implements these finite comparisons.

In D6, writing \(ij\) for the cost on that pair, the crossing constraints
include
\[
\begin{array}{lll}
04+12>01+24,&01+35>03+15,&03+24>02+34,\\
02+45>04+25,&13+25>12+35,&15+34>13+45.
\end{array}
\]
Both sides together use the same multiset of edges. Summing is a
contradiction. This obstructs the cost hypothesis only.

For minimality, three vertices have no crossing. At four give one
crossing diagonal cost one if there is a crossing and all other edges
zero. There is a zero-cost tour. At five, write each crossing as its
two edges in lexicographic order, sort the list and minimize the list
over vertex permutations. The following table gives all resulting lists
with a nonnegative cost vector in edge order
\(01,02,03,04,12,13,14,23,24,34\) and a zero-cost tour.

```text
crossings                       costs       tour
01/23                           0000000100  01243
01/23 01/24 03/14               0010000210  02134
01/23 01/24 03/24               1000000010  02134
01/23 01/24 01/34 02/34 13/24   3100010000  03214
01/23 01/24 03/14 03/24 14/23   1010001110  02134
```

For exhaustion, fix the row at zero to 1234 by relabeling, then put
zero first in the other rows. Independently permute each remaining
triple, giving \(6^4=1296\) assignments. Apply the restriction test above
and minimize each surviving list. The checker verifies equality to the
five displayed lists and checks both strict comparisons at every
crossing. Zero-cost tours meet the lower bound zero of the relaxation.

For A8 take costs, grouped by smaller endpoint in lexicographic order,
as follows.

```text
17 0 15 7 5 13 0
5 0 0 0 0 15
1 9 7 3 0
6 10 0 17
0 10 11
12 1
7
```

Both strict inequalities hold at every crossing. The cut vector of
\(\{0,2,7\}\) is coordinatewise at most the cost vector. The tour
\(0,2,3,6,1,4,5,7,0\) costs two, attaining this dual lower bound.

## 4. Joining two instances

This construction explains how to use examples without any uncrossed
edge at unbounded orders. Let two simple drawings on \(U\cup\{p\}\)
and \(W\cup\{q\}\) have disjoint labels and at least three vertices each.
Assume each has strict uncrossing costs with an optimal tour meeting
its subtour bound. Delete the two designated vertices and join the
drawings as follows.

Cut out a small open disk around each designated vertex on its sphere.
Connect the boundary circles by a cylinder, leaving a sphere. In the
first disk complement replace each old spoke \(ip\) by a narrow bundle
of copies from \(i\), one per \(j\in W\), and similarly replace \(qj\)
on the second side. Keep internal edges. Copies follow disjoint tracks
in strips, fanning out at their common end. At any old crossing of a
spoke and an internal edge every copy crosses that internal edge once.
Distinct old spokes on one side do not cross. Such strips and vertex
disks can be taken in the finite planarization, or in a polygonal
realization of its spherical embedding.

Open the cylinder along a seam through gaps between bundles and view it
as a rectangle. Write the two orders of bundles left to right on its
opposite horizontal sides. Within the bundle for \(i\), order the tracks
by the opposite list of \(j\)'s, and conversely within each bundle for
\(j\). Join corresponding ends straight across, with generic distinct
positions respecting these orders to avoid triple intersections.
The resulting edges \(ij\) cross one another exactly for strict inversions
of their two bundle indices. In particular edges sharing an endpoint
never cross. The inherited crossings are only internal with internal or
internal with joining edge. Each pair thus meets at most once, proving
simplicity. A cyclic shift of either list is available by choosing its
gap, and reflection of a whole input drawing is also allowed.

Write \(a,b\) for the two input cost arrays. Order the two neighbors
of \(p\) on its chosen tour by their bundle order and do the same at
\(q\). Give the first list strictly increasing real coordinates \(s_i\)
and the second strictly increasing coordinates \(t_j\), assigning the
two distinguished entries in each list coordinates zero and one in
that order. Keep internal costs and use
\[
 w_{ij}=a_{ip}+b_{qj}+M+\epsilon(s_i-t_j)^2,
 \qquad i\in U,\ j\in W.
\]
Take \(M>0\) sufficiently large, then \(\epsilon>0\) sufficiently small.
For an inherited crossing with a joining edge, the comparison at
\(\epsilon=0\) cancels the opposite spoke cost and \(M\) and reduces
to the old strict comparison. Finitely many strict inequalities persist.
For an inversion with \(s_i<s_k\), \(t_j<t_l\), the excess of
\(il,kj\) over \(ij,kl\) is \(2\epsilon(s_k-s_i)(t_l-t_j)>0\).
The other comparison, with \(ik,jl\), is strict by taking \(M\) large
over the finite list. Internal crossings are unchanged.

Removing the designated vertices from their tours leaves two paths.
Connecting their ends in matched order gives a tour of cost equal to
the sum of the old optima plus \(2M\). To certify this cost, use the
two dual trees of Section 2, removing the designated leaves and
joining their former neighbors by one edge of length
\(p^{(1)}_p+p^{(2)}_q+M\), using the old pendant lengths. Choose \(M\)
also large enough that this is nonnegative. Internal distances are
unchanged and each joining distance is the sum of the old spoke
distances plus \(M\), hence bounded by the new costs. Twice the sum
of lengths is the old combined bound plus \(2M\). This is a valid
subtour lower bound since every internal cut is traversed to weight at
least two and pendant cuts have weight exactly two. Thus exactness
and strict uncrossing both persist.

## 5. All edges crossed and no compatible star

Use as middle drawing the twisted order \(1,\ldots,m\), in which
the crossing on \(a<b<c<d\) is \(ad\) with \(bc\). For a direct realization,
begin with a triangle, and repeatedly split the first vertex into the
new first two. Maintain descending cyclic order of the neighbors at
the first vertex. Cut that row into the descending list. In a local
disk place the two copies left and right along the bottom and the old
exits in the listed order from right to left along the top. Draw straight
connections to the exits, separating the two ports at each exit in
the order avoiding a crossing between the two tracks to that exit.
Add the bottom edge. Use narrow parallel copies outside as in Section 4.
General position preserves all strict inversions and avoids triple
crossings. The new first row starts with the second vertex followed
counterclockwise by the descending list, cyclically descending again.
On \(1,2,i,j\) with \(i<j\) the inversion is \(1j,2i\), and every other
four-set inherits the rule. This proves existence by induction.

Use costs \((j-i)^2\). For consecutive gaps \(x,y,z>0\) in a four-set,
the nested sum exceeds the alternating sum by \(2xz\), and the alternating
sum exceeds the separated sum since both lengths increase. A dual array
is \(3|i-j|-2\), obtained by giving each prefix cut weight three
(including the two end singleton splits) and each pendant a further
weight minus one. It is dominated by the costs since
\(l^2-3l+2=(l-1)(l-2)\ge0\) for positive integer \(l\).
Take all length-two edges and the two end length-one edges. The two
parity paths are joined into a tour. Each prefix cut is used twice
and every tour edge is tight, proving exactness.

Join a fresh A8 at each of the two extremes by Section 4, using vertex
zero of each A8 and deleting the corresponding extreme. Write \(L,R\)
for the two seven-vertex groups and \(J=\{2,\ldots,m-1\}\) for the
remaining middle vertices. The order is \(n=m+12\).
Every internal edge of either end group retains a crossing, since any
crossing with a deleted spoke survives with every copy. Every edge
leaving a group follows a spoke of its A8 which was crossed by an
internal edge. This remains true after both joins, including edges
between the groups. Every edge within \(J\) is crossed by copies of
the old extreme-to-extreme edge. More generally, each old crossing
persists between every pair of its representatives by the bundle
construction.

For a star centered in \(L\) or \(R\), its edge to the opposite group
excludes every tour edge within \(J\). For a center \(s\in J\), an edge
within \(J\) strictly to the left of \(s\) crosses a star edge to \(L\),
and similarly on the right. An edge strictly straddling \(s\) encloses
a star edge to an intervening vertex distinct from \(s\) unless its
ends are \(s-1,s+1\). Thus a compatible tour can have at most three
edges within \(J\), including the two possible incidences at \(s\).
Yet the number within \(J\) is at least \(n-28\), since only fourteen
vertices are outside and each has degree two. For \(n\ge32\) this
is impossible. This completes all claims.

## Check scope

The standalone verifier enumerates the small rotations and checks the
finite certificates by integer arithmetic. Up to reversal and starting
point the displayed tour of A8 is the only minimizer. A direct search
extends it by \(03,04,05,13,15\) and tests sparsity on every vertex
subset. At order 32 the checker uses only the inherited crossings of
the two joins to verify edge coverage and the obstruction at all centers.
The general extension and infinite construction follow from the
arguments above.
