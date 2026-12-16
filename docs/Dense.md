# The dense multigraph argument

[Scale.theorem_A](../ListEFL/MixedPreparation.lean#L12) proves
`ListEFL.Scale.Designs → ListEFL.Scale.TheoremA`. The input follows from
[Repair.designs](../ListEFL/RepairComplete.lean#L932). The conclusion is expanded
in the expanded statement `dense_case` in [Supporting.lean](../ListEFL/Supporting.lean).
The threshold is uniform even for arbitrarily fast growth of the multiplicity.

## The design input

Write $m=|V|$. A physical edge is a two-element set of vertices. In this
input, distinct physical edges have distinct endpoint sets. At each vertex
$v$ there is a set $D(v)$ of prescribed colours. The support of a colour
$c$ is $D_c=\{v:c\in D(v)\}$. A triangle $(xy,c)$ is permitted when the
list on $xy$ contains $c$ and both endpoints belong to $D_c$.

For each fixed positive integer $t$, the input asks for an integer $R>0$
such that the following holds for $m\ge R$ and $Re\le m$.

* The palette size differs from $tm$ by at most $e$.
* Each vertex omits at most $e$ colours and each colour omits at most $e$
  vertices.
* On each edge at most $e$ colours fail to give permitted triangles.
* For each $x\in D_c$ at most $e$ vertices $y$ fail to give a permitted
  triangle $(xy,c)$. This count includes $x$ itself.
* A signed integer matrix supported on the permitted triangles has row
  sums $t$ and incidence sums $\mathbf 1_{x\in D_c}$.

The required conclusion is the existence of a nonnegative integer matrix
with the same targets, supported on the lists. The zero incidence sums
outside $D_c$ then force its support to consist of permitted triangles.
The two matrices may be entirely different. The last bullet is proved in
the applications by [Signed](../ListEFL/SignedDesigns.lean#L666) and
[DesignInput](../ListEFL/SignedDesigns.lean#L906). The quotient-group proof
yields actual signed coefficients by induction on membership in the
generated subgroup. This does not establish nonnegativity.

## Pruning and fixed multiplicity

For a multigraph with individually labelled copies, let $N$ be its actual
palette size, $w$ the omission bound on colours at each vertex and on each
copy, and $u$ the number of vertices each colour may omit. At a demanded
incidence $xc$, at most $w$ incident copies may omit $c$. Assume exact
degree balance and even supports. Write $tm\le N+z$.

Delete every copy on pairs of multiplicity $\mu$ with $\mu+d\le t$.
For each vertex $x$, the sum of $t-\mu(x,y)$ over all $y$, including
the diagonal, is at most $w+z$. Every deleted copy lies on a pair with
$d\mu\le t(t-\mu)$. Thus a bound $dB\ge t(w+z)$ makes the maximum
deleted degree at most $B$. The greedy proof requires
$mB\le 2qS$, $q>0$ and $3w+2B+S<N$. There are at most $S$ colours already
used $q$ times. The edge list and the two endpoint demands exclude at
most $3w$ more, and previously assigned colours at most $2B$ more.

A colour used $j$ times loses exactly $2j$ vertices from its support.
Hence the new tolerances are $u+2q$ and $w+B$. Parity and the balance
identities survive, and every solution of the remaining instance extends.
See [Prune](../ListEFL/RandomTransfers.lean#L1859), [Pruned](../ListEFL/SignedDesigns.lean#L15) and
[Cutoff](../ListEFL/SignedDesigns.lean#L162).

For fixed $t$ take $d=1$. Every surviving physical pair now has exactly
$t$ copies. Intersect their lists. This multiplies the list error by at
most $t$, while the number of incident pairs omitting any demanded colour
is bounded by the original number of offending copies. The proof
[collapses the support](../ListEFL/SignedDesigns.lean#L562), bounds both kinds of
[triangle extensions](../ListEFL/SignedDesigns.lean#L777) and assigns the resulting
$t$ colours to the copies bijectively.

## A partition for arbitrarily many groups

For $k$ groups and $\ell=\lfloor N/k\rfloor$, place the first $k\ell$
colours in $\ell$ rows of length $k$ and use a permutation in each row.
A test for a vertex and a group looks at one position in every row. The
sum of its unwanted proportions is at most the number of omitted colours
at that vertex divided by $k$. At a fixed position at most $m$ tests
are active. The permutation lemma therefore gives at most $r$ misses
for each test provided $12(w+B)\le rk$ and $16m\le 2^r$. Deal the fewer
than $k$ leftover colours to distinct groups. Every group has size
$\ell$ or $\ell+1$, and each vertex demands at least $\ell-r$ of them.
Each group's total prescribed degree is even by summing the even supports
of its colours. See [Partition](../ListEFL/SignedDesigns.lean#L1039).

Call a copy bad for a group when it omits more than $s$ colours of that
group. A pair is unsuitable for a group when more than one sixteenth of
its copies are bad. The [two counts](../ListEFL/SignedDesigns.lean#L1262) bound
unsuitable groups per pair and unsuitable pairs at each vertex for each
group. These supply the exclusions for the next step.

## Exact degrees by a deterministic construction

The unconditional theorem `prescribed_groups` states all the finite
inequalities. [Allocate](../ListEFL/UniformDense.lean#L632) proves the result.
The following are adaptations of the proof in Section 8.5.

**Labels.** Divide the groups into $K\ge3$ classes, each of size $L$.
Partition the vertices into $K^2$ cells with sizes differing by at most
one, indexed by $(a,b)$ in the product of two cyclic groups of order $K$.
Give a pair with cells $(a,b),(a',b')$ label

$$
a+a'+\begin{cases}b& b=b',\\0& b\ne b'.\end{cases}
$$

For a fixed endpoint and label, each second coordinate of the other cell
determines a unique first coordinate. Consequently the number of vertices
giving this label is between $K\lfloor m/K^2\rfloor$ and
$K(\lfloor m/K^2\rfloor+1)$. Initially omit the class of the edge label.
Discard unsuitable groups, then restore the prescribed number of groups
on every edge, avoiding voluntary changes at a group already at quota
at either endpoint. [Initial](../ListEFL/UniformDense.lean#L387) proves the quota
bound. [Fresh](../ListEFL/UniformDense.lean#L510) bounds the resulting degree error
and the number of unavailable neighbours.

**Paired requests.** Let $\Delta_g(v)$ be target minus current degree.
For every $v$ its sum over $g$ vanishes. For each $g$ its sum over $v$ is
even. Order the vertices cyclically with successor $p$. For each $v$,
take the vector of sums strictly before $v$ in the linear order. Give
half its odd coordinates value $1$, the other half $-1$, and the even
coordinates value zero. The resulting vector $c_v$ has sum zero. The
even row totals guarantee the parity relation across the last step too.
Both vectors

$$
A_v=(\Delta(v)-c_v+c_{p(v)})/2,\qquad
B_v=(\Delta(v)-c_v-c_{p(v)})/2
$$

are integral and have zero sum. Their entries have absolute value at
most $d+1$ if $|\Delta_g(v)|\le d$. Transfers for $A_v$ have the same
direction at $v,p(v)$, while those for $B_v$ have opposite directions.
Indeed $A_v+B_v+A_{p^{-1}(v)}-B_{p^{-1}(v)}=\Delta(v)$.

Pair the positive and negative units of each vector bijectively. Route
each transfer through a middle group whose class differs from both ends.
The shifts by one and two classes give two possible middle groups, at
least one of which works. Both shifts are permutations, bounding the
number of requests involving a given group at a given vertex by
$24(d+1)$. This replaces the cycle decomposition and triangulation.
See [Prefix](../ListEFL/RandomTransfers.lean#L1454), [Flows](../ListEFL/RandomTransfers.lean#L1592) and
[Requests](../ListEFL/RandomTransfers.lean#L1747).

**Paths.** Any five labels in order can be realised between specified
endpoints. Use second coordinates $0,h,h,0$ internally. The first two
and last two labels determine all four internal first coordinates,
independently of $h$. The middle label then determines $h$. For six
labels prepend one edge ending at a cell of second coordinate zero.
The [cell calculation](../ListEFL/RandomTransfers.lean#L17) and
[path selection](../ListEFL/RandomTransfers.lean#L107) allow each interior vertex to
avoid the endpoints, all previously selected vertices on that path,
overloaded vertices and unavailable neighbours. Alternating the transfers
cancels the interior changes. Five edges give equal endpoint transfers,
six give opposite endpoint transfers.

Pack the paths greedily. Exclude previously used edges for the two groups
involved. Exclude overloaded vertices from path interiors by counting
their used incidences. Unrelated groups can share a physical pair.
[Scheduling](../ListEFL/RandomTransfers.lean#L293) and [Routing](../ListEFL/RandomTransfers.lean#L449)
establish the simultaneous bounds. The proof that the resulting
memberships stay binary, have the correct row sizes and change each
degree by exactly $\Delta_g(v)$ is in [Switches](../ListEFL/RandomTransfers.lean#L1238),
[Correction](../ListEFL/RandomTransfers.lean#L1374) and [Repair](../ListEFL/UniformDense.lean#L315).

## Completing the reduction

Once the groups are chosen, the [copy assignment](Integral.md) gives
one labelled copy per included group, simultaneously controlling the row
and incidence omissions. [AssignGroups](../ListEFL/UniformDense.lean#L12) and
[Allocation](../ListEFL/UniformDense.lean#L129) prove the bookkeeping back to the
original rows. Only unit physical targets are used in the design hypothesis
for this range of multiplicities.

[DenseReduction](../ListEFL/UniformDense.lean#L777) lists all the inequalities
needed at once. [LargeScale](../ListEFL/UniformDense.lean#L1087) proves they have a
simultaneous solution. With $K$ fixed sufficiently large relative to the
design tolerance at target one, take $T=10^6K^2$, $X=\lfloor m/T^8\rfloor$
and $Y=\lfloor t/T^8\rfloor$. The proof uses $K\le X,Y$,
$128T^8\le X$, $u\le X$ and $w+z\le XY$, where $|N-tm|\le z$.
It takes $L=\lfloor t/(K-1)\rfloor+1$, even when $K-1$ divides $t$.
The resulting design error is $\lfloor m/K\rfloor+10T^7X$.

[UniformDense](../ListEFL/UniformDense.lean#L1152) combines this argument with
the finitely many smaller multiplicities. The final conversion allows
the vertex and palette sizes to differ from their reference values.
The [complete graph proof](Complete.md) supplies `Designs`.

## Exact palette reduction

[BalanceSize](../ListEFL/BalancedDesign.lean#L450) defines `Balance.Normalized`. For
each fixed positive $t$ it asks for a constant $K>0$. For every multiple
of four $n\ge K$ and all $u,w$ with $K(u+w)\le n$, the question is
whether every `Demands.Near` instance of order $n$ on exactly $t(n-1)$
colours has an exact colouring. These instances allow repeated edges,
with at most $t$ copies per pair. At a vertex the degree equals the
number of demanded colours. Each colour has even support and omits at
most $u$ vertices. Each vertex and list omits at most $w$ colours.
At any vertex demanding a colour, at most $w$ incident lists omit it.

[BalanceDesign](../ListEFL/BalancedDesign.lean#L605) proves

```lean
Balance.Normalized → Scale.Designs
```

The signed equations give vertex balance and parity by summation.
Replacing each physical edge by $t$ copies gives a `Near` instance
with errors $e,te$. For $R=100(K+1)(t+1)$, suppose $n\ge R$ and
$Re\le n$. Set $d=e+((n-e)\bmod 4)$. Remove $d$ vertices by
[Hall's theorem on the incident edges](../ListEFL/BalancedDesign.lean#L11).
The errors become $e+2d,te+dt$. The remaining order $a=n-d$ is a multiple
of four, and the palette still has at least $t(a-1)$ colours.
[Remove each surplus colour](../ListEFL/BalancedDesign.lean#L279) by a perfect
matching on its support. This does not increase either error. After an
exact colouring, the two restoration lemmas return the removed edges.
Counting each colour on the labelled copies gives the nonnegative
matrix with the required row and incidence sums.

## Making two residual demand systems equal

[Weave.agreement](../ListEFL/Weaving.lean#L849) is an unconditional lemma
for two systems of lists and demands on the same graph. Each colour
has even support in each system, and the two demand sets at a vertex
have equal sizes. For any pair of colours demanded at $x$, one per
system, all but at most $w$ plus the number of omissions at $x$ must
offer a neighbour with a common edge on which both choices are listed.
Here the bound counts vertices for which there is no such edge.
The lemma finds two legal partial colourings of exactly the same
edges such that the remaining demand sets agree at every vertex.
At most $k$ edges at a vertex are used, and each colour is used on
at most $k$ edges in either colouring.

The numerical assumptions are $100\le k$, $12k+2w<|V|$,
$26m,26r\le k$ and $26m|V|\le k^2$, where a vertex omits at most
$m$ colours and a colour omits at most $r$ vertices in each system.

A discrepancy is a vertex and colour where exactly one system demands
the colour. At each vertex the discrepancies can be paired across
systems. Each discrepant colour occurs at another vertex by parity.
[WeavePair](../ListEFL/Weaving.lean#L296) gives both choices. When the two
vertices demand the colour in opposite systems, a
[two-edge path](../ListEFL/Weaving.lean#L533) through a fresh intermediate
vertex removes the two pairs and leaves at most one new pair. In the
other case [one initial edge](../ListEFL/Weaving.lean#L462) reverses the
orientation of a pair.

The charge at a vertex and colour is zero if both systems demand it,
two if neither does and thirteen at a discrepancy. Each completed path
decreases total charge by at least twelve. The next path starts with
the newly created pair when one exists. This order permits an excess
of eight at the next colour to be resolved and four at the following
colour. [WeaveLedger](../ListEFL/Weaving.lean#L584) verifies these bounds.
[WeaveFinish](../ListEFL/Weaving.lean#L681) proves termination and
[WeaveExtract](../ListEFL/Weaving.lean#L736) constructs actual partial
colourings from the sequence of choices.

The lemma establishes equality of residual demands. The proof of `Balance.Normalized`
uses this equality together with the following extension result.

## Reduction to precolouring extension

[LayerConclusion](../ListEFL/DesignConclusion.lean) proves the implications

```lean
Layer.Extension → Balance.Normalized
Layer.Extension → Scale.Designs
Layer.Extension → CommonCompletion
Layer.Extension → FractionalCompletion → BoundedCodegree
```

[Layer.Extension](../ListEFL/LayerConstruction.lean#L11) concerns a simple complete
graph of order $n$ divisible by four with $n-1$ colours. A partial proper
edge colouring uses at most $k$ incident edges at any vertex and at most
$k$ edges of any one colour. A separate family of forbidden lists forbids
at most $k$ colours per edge and excludes each colour at most $k$ times
at any vertex. Only uncoloured edges must obey these lists. The statement
asks for a constant $T>0$ so that $T\le n$ and $Tk\le n$ suffice for a
proper extension. This is the even-half case of
[Casselgren and Pham, Theorem 1.1](https://arxiv.org/pdf/1912.07393).
For this identification, erase the prohibitions on precoloured edges
and choose $T$ large enough to account for the use of $n-1$ in the
published sparsity conditions. [Repair.extension](../ListEFL/RepairComplete.lean#L932)
proves this proposition directly. See [the proof guide](Complete.md).

The reduction uses $t$ layers, each a copy of the complete graph.
[LayerGrid](../ListEFL/LayerConstruction.lean#L622) partitions the palette into $t$
sets of $n-1$ colours and [LayerMap](../ListEFL/LayerConstruction.lean#L704) puts edge
copies in distinct layers. At a vertex the number of vacant positions
equals the number of omitted colours. [LayerHoles](../ListEFL/LayerConstruction.lean#L77)
precolours the vacant positions using the corresponding layer palettes
with at most $a$ uses per colour.

The real demands and the demands left by this precolouring give the two
systems for `Weave.agreement`. A missing choice of neighbour is
accounted for by the vertex itself, a vacant position, or an incident
list omission. [LayerReady](../ListEFL/LayerConstruction.lean#L180) proves the bound
$2w+1$ and checks the parity conditions. The aligned partial colourings
use at most $100a$ edges per colour and at each vertex.
[LayerFill](../ListEFL/LayerConstruction.lean#L405) shows that after the auxiliary
colouring extends, the unassigned edges obey the original lists and
the original remaining demands. It suffices to forbid a colour missing
from a list when both endpoints demand that colour. This convention
ensures that the incidence bounds for forbidden lists hold even at a
vertex omitting a colour entirely.

[LayerParallel](../ListEFL/LayerConstruction.lean#L573) proves the extension step
for all layers from the simple complete graph statement.
[LayerNumbers](../ListEFL/LayerConstruction.lean#L785) takes $d=2000(T+1)$,
$K=4d^2$ and $a=\lfloor n/d\rfloor$.

## Simultaneous relabelling

[RelabelTail](../ListEFL/LatinPreparation.lean#L462) proves a separate counting lemma.
Let $B_j(i)$ be sets of at most $r$ elements in a finite set $X$,
indexed by $i\in X$ and fewer than $2^d$ tests $j$. A single permutation
$\sigma$ of $X$ has fewer than $2r+2d$ hits $\sigma(i)\in B_j(i)$ for
each test. Swapping one hit with an arbitrary image loses at most two
hits. [RelabelSwap](../ListEFL/LatinPreparation.lean#L376) gives an injection proving
$(k+2)N_{k+2}\le rN_k$, where $N_k$ counts permutations with at least
$k$ hits in one test. Iteration and a union bound prove the assertion.
