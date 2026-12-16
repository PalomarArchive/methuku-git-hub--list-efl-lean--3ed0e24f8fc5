# Joint estimates for partial list assignments

[`Matrix.round_weights`](../ListEFL/TestFamilies.lean#L619) proves a simultaneous
matching theorem for the assignment hypergraph. The project uses it as
a route to the estimates needed in Sections 7.4 and 7.6. The underlying
[sequential matching construction](Flow.md) also supplies the last-graph
colouring theorem.

## Statistics

For a partial assignment $T$ write $x_e=1$ if entry $e$ is chosen and
$x_e=0$ otherwise. At one auxiliary vertex let $A$ be any subset of
the entries containing that vertex. Then $1-\sum_{e\in A}x_e$ is the
indicator that none of these entries is used. A [term](../ListEFL/JointEstimates.lean#L207)
is a product

$$
 x_f\left(1-\sum_{e\in A}x_e\right)
     \left(1-\sum_{e\in B}x_e\right).
$$

The first factor may be replaced by one. The two auxiliary vertices
must be distinct, and a specified entry $f$ must avoid them both.
Either set may be empty. A [statistic](../ListEFL/JointEstimates.lean#L511) is a
finite signed sum of such terms. Its target is its value at the input
weights. These are the statistics used in the joint estimates here.
The theorem does not claim the full polynomial matching result of
Section 7.3 for arbitrary degree.

Each [query](../ListEFL/TestFamilies.lean#L11) has a scale $S$ and a cap $K>0$.
For any nonnegative vector of loads at most $D\ge1$ at each auxiliary
vertex, the [regularity conditions](../ListEFL/JointEstimates.lean#L686) require

* The sum of absolute coefficients times the first factors is at most $DS$.
* Each entry has total [influence](../ListEFL/JointEstimates.lean#L431) at most $DK$.
  A specified first factor charges its full absolute coefficient to
  that entry. Each nonuse factor charges its absolute coefficient times
  the first factor to every entry in its defining set.

## One matching for all the tests

Use the vertex and row bounds of [`Geometry`](../ListEFL/FractionalRows.lean#L249)
and suppose the rows are nonempty. Each input weight lies in $[0,K_0/N]$
and every row and vertex-colour load is at most one. The tests have two
types. Fix $u\ge3$, $k\ge0$ and $0<d\le1/4$. Write $R=S/K$ for the ratio
of a test's scale to its cap.

* Up to $N^u$ global tests may be used, each with $R\ge n$, $R^u\ge N$
  and $n^uR\ge N$.
* Up to $Nn^u$ local tests may be used, each with $R\ge n$. Their
  influence is confined to entries of one prescribed colour per test.

For sufficiently large $n$ there is a matching on positive entries
and a set of at most $N/n^k$ colours avoided by the matching. All global
errors are at most $32dS$. Outside that colour set, all local errors are
at most $30dS$. These bounds compare directly to the input weights.
The threshold is independent of $N\ge n$.

## Proof

The [flux estimates](../ListEFL/JointEstimates.lean#L10) bound the total absolute change
at a resource. If the choice misses that resource, its change is bounded by
the pair load times the rank, plus the small rescaling error. The
[product estimates](../ListEFL/JointEstimates.lean#L107) also bound the effect on two
distinct resources and on an entry together with a resource outside it.
A simultaneous hit is charged to the pair load.

[Expanding the product](../ListEFL/JointEstimates.lean#L287) removes the terms of
first order from the expectation. The [remaining terms](../ListEFL/JointEstimates.lean#L352)
have two increments and a bounded factor. Summing gives a bound on the
expected change. The influence estimate supplies the
[absolute increment bound](../ListEFL/JointEstimates.lean#L607). Together they
give the [exponential estimate](../ListEFL/JointEstimates.lean#L686) needed to track
both signs of each statistic through the matching construction.

[`Series.uniform`](../ListEFL/JointEstimates.lean#L1216) allows a different positive
cost for failure of each test. For any fixed $z$, if the sum of the
failure costs divided by $R^z$ is at most $N$, both the total charged
cost and a common residual error vector are bounded using $N/n^z$.
The [extraction estimate](../ListEFL/JointEstimates.lean#L771) separates the
remaining live weight from the weight set aside. The former contributes
at most $12dS$ and the latter is charged by influence.

[`Query.joint`](../ListEFL/TestFamilies.lean#L174) charges $N$ to each failed global
test and one to each failed local test. The exponent can be chosen large
enough to preclude any failed global test. The [exceptional colours](../ListEFL/TestFamilies.lean#L266)
include those of failed local tests and colours with too much residual
error. [Erasing their entries](../ListEFL/TestFamilies.lean#L348) has small global
cost since a matching uses each colour at most $n$ times. It leaves the
other local values unchanged. Finally [`Query.restore`](../ListEFL/TestFamilies.lean#L536)
bounds the effect of shrinking the input weights before running the construction.
