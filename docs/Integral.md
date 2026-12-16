# From lists to integral colourings

Write $N=tn$. All counts of edges include the individual copies. A proper
assignment gives different colours to intersecting copies. The [proof
status](../STATUS.md) explains how the asymptotic conclusions follow.

## A graph case with actual list colourings

Let $G$ be a loopless $n$-vertex multigraph of multiplicity at most $t$, with
$n,t>0$. Suppose $T$ is a set of $N-k$ colours, with $0\le k\le N$, and

$$
\sum_{e\in E(G)} |T\setminus L(e)| < N.
$$

For each copy $e$ suppose there is a set $P_e\subseteq L(e)\setminus T$ of size
at least $k$. For each colour $c$, require that the copies with $c\in P_e$ are
pairwise intersecting. Then there is a proper list edge-colouring.
See [mixed_graph](../ListEFL/BalancedDesign.lean#L734). For $k=0$ only the displayed
bound is needed, as proved by `common_graph`. Both results permit arbitrary
missing graph edges and different lists on parallel copies.

**Proof.** Number the vertices modulo $n$. Label the copies on each pair
injectively by elements of $\{1,\ldots,t\}$. Give a copy on $xy$ the pair
consisting of its label and $x+y\bmod n$. The pairs are distinct at each vertex.
Identify the $N$ possible pairs with residues modulo $N$. This is
[cyclic_slots](../ListEFL/BalancedDesign.lean#L675).

Identify the residues bijectively with the colours of $T$ and $k$ additional
symbols. Translate every residue by the same amount before applying this
bijection. Each omitted common colour at a copy excludes exactly one translation.
The displayed inequality leaves a translation that works on every copy
assigned a colour of $T$. The proof of `Slots.translate` counts the union of
all forbidden translations.

Consider the remaining copies. For each $c$ the copies with $c\in P_e$ pairwise
intersect, so their symbols are distinct. Consequently $c$ occurs among the
candidates of at most $k$ remaining copies. If $k>0$, any set of $m$ remaining
copies has at least $km$ candidate incidences and hence at least $m$ distinct
candidates. Hall's theorem supplies different private colours on all these
copies. For $k=0$ no copy remains. The two sets of colours are disjoint.
This proves the assertion. The Hall and assembly steps are
`Slots.representatives` and `Slots.transfer` in [Transfer](../ListEFL/BalancedDesign.lean#L734).

**Application to the structural alternatives.** In a reduced instance the
ordered common cost counts both orientations and charges $N$ for every vacant
position. Cost below $2N$ precludes even one missing pair position. The pair
bound then precludes every edge of size at least three. The total number of
missing common entries is less than $N$, so the result above applies. For the
mixed alternative at zero tolerance there are no vacancies and the cost forces
every list on $xy$ to equal $A\cup V_x\cup V_y$, with $V_x\cap V_y=\varnothing$
for distinct vertices. A colour outside $A$ belongs to at most one private set.
All copies listing it therefore share a vertex. Take $T=A$ and
$P_e=L(e)\setminus A$. See [ExactCases](../ListEFL/BalancedDesign.lean#L854).

The general alternatives allow a total error $o(nN^2)$ along a sequence.
This need not be smaller than $N$. They also allow larger edges and private
colours with several owners.

## Simultaneous exclusions and parity in Section 6

* [Exclusions](../ListEFL/PrivateColouring.lean#L1120) proves Lemma 6.1 by weighting each
  suffix estimate by its blocked fraction. If a colour is blocked on at most
  $K$ rows and the unnormalised test is at most $u^2$, the sum of shortfalls is
  at most $(q-|B|)(2K+2u)$ simultaneously for every $B$ of size less than $q$.
  The paper uses $K\le sN$ and $u=N\sqrt A$. A quotient with empty denominator
  contributes zero, as its numerator is then zero.
* [Parity](../ListEFL/PrivateColouring.lean#L768) proves a finite form of Lemma 6.2.
  Here $A_v$ is the set of colours initially present at $v$,
  $Y_c=\{v:c\in A_v\}$, $o$ counts odd columns and $B=\sum_v b_v$.
  Choose $M$ bounding $b_v$ and $k$ bounding $|C\setminus A_v|$. In addition
  to the lower bounds, total and parity conditions, the finite assumptions
  include $2M\le t|V|$, $k+2M\le t|Y_c|$ on odd columns and $L+2k+2M\le|C|$.
  Choose $q$ so that $B-o\le2Lq$.
  [OddColumns](../ListEFL/PrivateColouring.lean#L164) uses Hall with capacities for
  one omission on each odd column. [PairOmissions](../ListEFL/PrivateColouring.lean#L24)
  repeatedly pairs two vertices of greatest remaining demand. At most $2q+1$
  incidences are deleted in a column. In the paper's range one can take
  $L=\lfloor N/2\rfloor$ and $q=\lceil(B-o)/(2L)\rceil=o(n)$ for large $n$.
  This last asymptotic specialisation is explained here in prose.
* [Truncation](../ListEFL/HigherEdges.lean#L915) proves the ordered pair count in
  Section 6.3.1. For disjoint $A,H$ with $|A|+|H|\le s+t$, it keeps the exact
  term $\sum_{i\in H}|W\cap E_i|(|W\cap E_i|-1)$ on every vertex subset $W$.

## The integer span in Section 8

A triangle chooses a listed colour $c$ on a physical edge $i=xy$ with
$x,y\in D_c$. It covers $i$ and the two incidences $(x,c),(y,c)$.
The following proof uses the quotient by the subgroup generated by these
triangles. The paper gives a signed path argument.

Write $a_i$ and $b_{x,c}$ for the images of physical edges and incidences in
the quotient. For any allowed triangle,

$$
a_i+b_{x,c}+b_{y,c}=0.
$$

For two colours $c,d$ the difference $b_{x,c}-b_{x,d}$ changes sign along
an edge allowing both colours. Any two vertices of $D_c\cap D_d$ have a common
neighbour along such edges. Thus this difference is constant there and equals
its own negative. Fix a reference colour $e$ and let $q_c$ be the constant
difference for $c,e$. A common vertex of $D_c,D_d,D_e$ shows that the
difference for $c,d$ is $q_c-q_d$. Consequently $b_{x,c}=r_x+q_c$ on the required
incidences, with $2q_c=0$. Every physical edge has at least one allowed colour,
so $a_i=-r_x-r_y$.

For multiplicities $m_i$, the target has image
$\sum_i m_i a_i+\sum_c\sum_{x\in D_c} b_{x,c}$. The vertex terms cancel by the
degree equations. The colour terms vanish by evenness of $|D_c|$. The target
belongs to the integer span since its image in the quotient is zero.
[Lattice](../ListEFL/SignedDesigns.lean#L259) proves this in an arbitrary abelian group.
[Density](../ListEFL/SignedDesigns.lean#L408) checks the needed intersections in a simple
graph by bounding the union of four exceptional sets. The bound for a prescribed
incidence includes the vertex itself, non-neighbours, vertices outside the
prescribed support and neighbours on whose edge the colour is absent.

A nonnegative integral decomposition is stronger. When one is given, the unit
incidence targets imply that each coefficient is zero or one. The selected
colours on a physical edge can be assigned bijectively to its labelled copies.
[Decomposition](../ListEFL/SignedDesigns.lean#L473) proves the resulting colouring
is proper and has exactly the prescribed supports. [Repair.designs](../ListEFL/RepairComplete.lean#L932)
supplies the existence result.

## Avoiding forbidden assignments in Sections 8 and 10

[LocalLemma](../ListEFL/PrivateColouring.lean#L1304) proves the finite lopsided local lemma
by induction, counting outcomes that avoid a set of bad events. If an event $i$
specifies one image in each permutation indexed by $S_i$, its probability is
$\prod_{a\in S_i}|X_a|^{-1}$. Two events are joined whenever they specify a common
position or a common image in one coordinate. Larger neighbourhoods are allowed.

[Permutation](../ListEFL/PrivateColouring.lean#L1396) proves the conditional bound.
Given an outcome satisfying event $i$ and avoiding a collection of non-neighbours,
swap each specified position with an arbitrary position in its permutation.
The resulting outcome still avoids the collection. A newly satisfied event
would need to use a specified position or image. The new position of each
specified image recovers the swap, so this operation is injective on the outcome
and all the choices of positions. Counting proves the conditional probability
bound even when the permutations have different sizes. Applying the local
lemma gives `permutation_avoidance`. For the private colours in Section 10 the
[weight inequalities and their application](Mixed.md) are now proved.

## Assigning the copies in Section 8.6

The following finite statement is [`copy_bijections`](../ListEFL/Supporting.lean).
At coordinate $a$ let $X_a$ be the group positions and $Y_a$ be the
distinguishable copies. Both sets have the same positive size $\mu_a$.
Position $x$ has a forbidden set $F_a(x)\subseteq Y_a$. Both the number
of forbidden copies at a position and the number of positions forbidding
a copy are at most $\mu_a/16$.

A test $t$ specifies a position $p_t(a)$ and a set of unwanted copies
$B_t(a)$ at each coordinate. An empty set ignores that coordinate.
Suppose $r$ is a positive integer and

$$
12\sum_a \frac{|B_t(a)|}{\mu_a}\le r,\qquad
16\,|\{t:p_t(a)=x,\ B_t(a)\ne\varnothing\}|\le 2^r
$$

for every test and every position, respectively. Then there are bijections
$\sigma_a:X_a\to Y_a$ avoiding every forbidden assignment, with at most $r$
unwanted images in each test. This compares with the manuscript's
threshold of $h$ misses by taking $r=h-1$.

**Proof.** Prescribe $k+1$ unwanted images at distinct coordinates, with
$k=r$ for the tests. Include each forbidden single image as a test with
$k=0$. Give an event with support $S$ weight $\prod_{a\in S}2/\mu_a$.
[LongEvents](../ListEFL/RandomTransfers.lean#L547) shows that weight at most $1/4$
per position and $1/4$ per image suffices. For each coordinate of the
event, the product of one minus the neighbouring weights is at least
$1/2$. Multiplying those bounds can count a neighbour more than once.
This can only decrease the product, so the actual product is at least
$2^{-|S|}$.

Fix an assignment in an event of a test. Delete that coordinate.
[Tests](../ListEFL/RandomTransfers.lean#L703) bounds the number of events on the remaining
support by the product of the numbers of unwanted copies there.
[SymmetricSum](../ListEFL/RandomTransfers.lean#L635) proves the resulting
elementary symmetric sum is at most $x^k/k!$, for
$x=2\sum_a |B_t(a)|/\mu_a$. For $k=r$, the hypothesis gives $6x\le r$.
The exponential series yields $x^r/r!\le 2^{-r}$, as proved in
[Rare](../ListEFL/RandomTransfers.lean#L881).

Each position receives at most $1/8$ of weight from single forbidden
images and $1/8$ from the other tests. At a fixed copy one sums over all
$\mu_a$ positions with the same factor $2/\mu_a$, giving the same bound.
[Copies](../ListEFL/RandomTransfers.lean#L1021) permits different types of group
positions and physical copies.

**From tests to group graphs.** [Groups](../ListEFL/RandomTransfers.lean#L1135) uses one
test per demanded vertex and colour. At a position for group $g$ in a
physical pair, only its two endpoints and the colours in that group
contribute tests. Thus $32|C_g|\le 2^r$ suffices for the local test count.
A forbidden image is a copy missing more than the tolerance from its
group list. The resulting lists satisfy both the row and incidence
bounds.

[Combine](../ListEFL/SignedDesigns.lean#L1164) proves that exact colourings of
these group graphs combine to give an exact colouring of all copies.
It identifies each physical copy with a unique group and a row in that
group. `Groups.grouped_of_simple` uses the simple demand theorem for
each group as a hypothesis. The [full group construction](Dense.md)
now supplies the required memberships, degrees and estimates. The
[fixed-target nonnegative design theorem](Complete.md) is proved.
