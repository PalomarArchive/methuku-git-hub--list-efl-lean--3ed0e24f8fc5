# From a matching at the centres to a colouring of the remaining graph

[`StarGraph.round_centres`](../ListEFL/StarResidual.lean#L419) proves a finite
version of Section 7.6 and the subsequent implication from bounded changes
to a colouring in Section 7.8. The inputs are
[the graph hypotheses](../ListEFL/StarResidual.lean#L89) and
[the bounds on the remaining graph](../ListEFL/StarResidual.lean#L350).
They must still be derived from the fractional alternative. The theorem
allows any sparse assignment $M$ for the purpose of counting conflicts.
[The graph completion](Crossing.md) includes the final correction.

The matching tests use the same matching for the [error estimates](../ListEFL/StarResidual.lean#L291),
[available names](../ListEFL/StarResidual.lean#L237), [switching witnesses](../ListEFL/StarResidual.lean#L170)
and [residual weights](../ListEFL/StarSupply.lean#L1020). For fixed $\kappa,d,\varepsilon$
the order threshold is independent of the multiplicity. The [earlier estimates](Centres.md)
explain the first three tests.

## Transferring the weights

Let $H$ be the family being rounded, $W$ its fractional assignment, and
$D$ the graph to be coloured later with original weights $p$. Write
$f(v,c)=1-\sum_{i\in H(v)} W(i,c)$, and let $I(v,c)$ be the indicator of
nonuse by the matching at $v$. At the endpoints of $D$ assume $m\le f\le1$
with $m>0$, and $0\le p(i,c)\le Km^2/N$. In the application
$m=\kappa/4$ and $K=128/\kappa^2$.

For a row $i=vw$ the [transferred weight](../ListEFL/StarSupply.lean#L158) is
$p(i,c)I(v,c)I(w,c)/(f(v,c)f(w,c))$ except on the exceptional colours $Z$.
The matching avoids all of $Z$, and we keep the original weights there.
[`test_transfer`](../ListEFL/StarSupply.lean#L741) gives the following simultaneous estimates.

* The entries belong to $[0,K/N]$. Positive entries are listed and both
  endpoints are free. On free entries the weight is at least $p(i,c)$.
* Each [row sum](../ListEFL/StarSupply.lean#L377) changes by at most
  $64dK+|Z|K/N$. The second term bounds the cost of retaining the original
  weights on $Z$.
* Each new [column sum](../ListEFL/StarSupply.lean#L686), multiplied by $f(v,c)$,
  is at most the old sum plus $30drK$. The same bound holds on any
  prescribed subfamily at each vertex. The proof drops $I(v,c)$ and
  [groups the coefficients](../ListEFL/StarSupply.lean#L446) by opposite endpoint.
  Each group has at most $N/n$ rows, which gives the required scale
  for a local test. For $c\in Z$ the inequality follows from $f(v,c)\le1$.

## Changes permitted after rounding

If a later assignment occupies at most $\eta N$ additional colours at
each endpoint of $D$, [deletion](../ListEFL/StarSupply.lean#L812) of its conflicts
loses at most $2\eta K$ per row. Previously removed weights stay zero.
[Rescaling](../ListEFL/StarSupply.lean#L950) gives row sums in
$[1-\varepsilon,1]$ and column sums at most $1-20\varepsilon$ under the
explicit input inequalities. [`stable_finish`](../ListEFL/StarSupply.lean#L1020)
then applies the [bounded-rank completion theorem](Flow.md).

The order of the quantifiers matters. First we obtain the matching.
Then every later set of occupied names satisfying the change bound
admits a colouring of the remaining graph. This permits the choice of
the correction to depend on the matching.
