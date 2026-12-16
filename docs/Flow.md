# Fractional colouring with a gap in the loads

[`fractional_finish`](../ListEFL/Supporting.lean) proves a bounded-rank form of the last
colouring step in Section 7.8. The order threshold is uniform in $N\ge n$.
The proof uses a finite matching construction, with one possible assignment
selected at a time. All of the estimates below are proved within the project.

## What the result assumes

An instance has at most $n$ vertices, $nN$ rows and $nN$ colours. Each row has
at most $r$ vertices. At most $N$ rows contain a given vertex and at most
$N/n$ contain a given pair. A row may be repeated. Let $W(i,c)$ be nonnegative,
at most $K/N$, and zero outside the lists. For $0<\varepsilon\le1/20$ assume

$$
 1-\varepsilon\le\sum_c W(i,c)\le1,\qquad
 \sum_{i:v\in H(i)} W(i,c)\le 1-20\varepsilon.
$$

For fixed $r,K,\varepsilon$, [`Matrix.complete`](../ListEFL/FractionalRows.lean#L662)
finds a proper list assignment whenever $n$ is sufficiently large.
[`Instance.residual_complete`](../ListEFL/FractionalRows.lean#L747) combines this
with a proper assignment on the other rows, assuming the residual lists
exclude all the permanent conflicts. The same file proves
`bounded_rank_high_variation` directly from the weights of (5.3) when
every vertex has a fixed positive variation lower bound and the ranks
are bounded. These hypotheses need not hold throughout the fractional case.

## Matching counts

[`Flow.matching_counts`](../ListEFL/WeightedMatching.lean#L1483) concerns a hypergraph
of nonempty edges of rank at most $r$. It has at most $Nn^z$ vertices.
The weights are nonnegative, with load at most $1-2d$ at each vertex and
at most $M/n$ at every pair of distinct vertices. For $0<d\le1/4$ we can
specify up to $N^z$ sets of edges, each covered by at most $N$ vertices.
A single matching $T$ of positive-weight edges satisfies, for every such set $S$,

$$
 |S\cap T|\ \ge\ \sum_{e\in S} w_e-11dN.
$$

The order threshold depends on $r,d,M,z$. This result suffices for the
final graph. Some earlier stages of Section 7 require joint estimates
involving several assignments or unused colours.

### One step

The [state](../ListEFL/WeightedMatching.lean#L528) has chosen indicators $m_e$, live
weights $x_e$ and total weights $y_e$. The quantity $y_e-m_e-x_e$ is
nonnegative and records weight set aside during the construction. Initially
$m=0$ and $x=y=w$. At every stage $m$ is a matching and each positive
live weight is on an edge disjoint from that matching.

For each edge $e$ write $C_e$ for the live weight on all edges meeting
$e$, including $e$. With a sufficiently small step size $p$, choose a
single edge $f$ with probability $p x_f$, or choose nothing with the
remaining probability. If an edge is chosen, add it to the matching and
remove all edges meeting it from the live family. Give every surviving
edge the new live weight

$$
 x'_e=\frac{(1-p)x_e}{1-pC_e}.
$$

The [one-step calculation](../ListEFL/WeightedMatching.lean#L215) gives
$\mathbb E x'_e=(1-p)x_e$. The expected change in $y_e$ is zero.
The live weight on any edge increases by a factor of at most $1+2pr$.
The [finite exponential estimate](../ListEFL/WeightedMatching.lean#L23) bounds the
expected change of an exponential from a bound on the jumps and two
first-moment estimates.

### Keeping loads small

Write $L_v$ for the total live weight at a vertex. Put
$a_i=(1+dp/2)^i$ after $i$ steps. Keep $a_iL_v\le1-d$ by
[setting aside](../ListEFL/WeightedMatching.lean#L655) all entries touching vertices
that exceed this threshold. At a chosen vertex the new live load is
zero. For the estimate only, replace its rescaled load by the previous
value. The [score calculation](../ListEFL/WeightedMatching.lean#L349) then gives
a negative expected increment of at least $dpL_v/2$ in magnitude before
the common factor $a_i$. At a vertex missed by the choice, the loss
from deleting conflicts is bounded using the pair loads. Consequently
the sum of $\exp(\lambda a_i L_v)$ over vertices does not increase in
expectation before setting aside entries, for a suitable $\lambda$
proportional to $n$. Each vertex exceeding the threshold pays for the
weight set aside there through the decrease in this sum.

### Simultaneous estimates and extraction

[`Run.iterate`](../ListEFL/WeightedMatching.lean#L879) selects an outcome at each
step with potential no larger than its previous value. The potential
includes a term for the discarded weight and arbitrary additional
[tests](../ListEFL/WeightedMatching.lean#L948) satisfying the one-step estimate.
For [linear statistics](../ListEFL/WeightedMatching.lean#L1058), zero expected
increment and the conflict bounds suffice. The [time parameters](../ListEFL/WeightedMatching.lean#L1248)
make every final live load at most $d$. The [combined bound](../ListEFL/WeightedMatching.lean#L1324)
gives at most $8dN$ total discarded weight and at most $2dN$ shortfall
in each tested total. In [extracting the matching](../ListEFL/WeightedMatching.lean#L1407)
the covering vertices account for at most another $dN$ live weight.

## Applying the counts to lists

[`Bernoulli.reserve`](../ListEFL/FractionalRows.lean#L76) chooses a single set of
colours, leaving reserved mass between $\varepsilon$ and $5\varepsilon$
in every row. The [remaining weights](../ListEFL/FractionalRows.lean#L606) are
scaled to row sum $1-2d$. An [auxiliary edge](../ListEFL/FractionalRows.lean#L143)
consists of a row tag and all incident vertex-colour pairs for one entry.
A matching gives a proper partial assignment. Testing all entries of
the rows through each physical vertex leaves at most $13dN$ missed rows
there. Choose $d$ so that $13Krd<\varepsilon$. The [greedy extension](../ListEFL/FractionalRows.lean#L402)
uses the reserved colours, of which every row has at least $\varepsilon N/K$.
