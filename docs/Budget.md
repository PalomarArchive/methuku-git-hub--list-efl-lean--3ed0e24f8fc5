# Centre tests on the preliminary colouring

The two theorems below reduce the proof to conditions that can be
checked before colouring any of the bounded higher rows. Both use the
fractional alternative, the degree and variation bounds in `Variation`,
the numerical hypotheses and the preliminary colouring `Early` from
[Division](Division.md). The order threshold is uniform in $t$.

Write $N=tn$. Start from the colours occurring at a centre on at least
$N-t-\theta N$ graph rows, and remove the excluded set $J$. Denote
the resulting set by $F$. Write $q=\max(0,N-|F|)$. The cost of a
candidate colour on the copy from $x$ to $w$ is charged when the
preliminary colouring uses this colour at $w$. The sum over all such
offers at $x$ is divided by $t$.

* [Division.full](../ListEFL/TestBudgets.lean#L518) uses [Offers and
  Affordable](../ListEFL/TestBudgets.lean#L439). On each copy offer at
  most $q$ listed colours outside $F$. The cost at an outside endpoint
  is discounted by a factor of $3/4$. When $q>t$, one can use either
  [test](../ListEFL/FibreEstimates.lean#L425). The first uses almost $q$
  candidates outside the initial frequent set. The second uses $q$
  candidates on each copy between centres and none on the other copies.
  Each option has its own tolerance for cost and size.
* [Division.few](../ListEFL/TestBudgets.lean#L764) uses candidates outside
  both the initial frequent set and $J$. [Division.select](../ListEFL/TestBudgets.lean#L593)
  supplies the prescribed truncation. The cost uses no discount.
  [Division.Tiny](../ListEFL/TestBudgets.lean#L668) specifies the size
  of the set of centres, the condition on excluded colours and the
  available pair volume. The cost condition is `Cheap`.

The [local bounds](../ListEFL/TestBudgets.lean#L11) and
[scale estimates](../ListEFL/TestBudgets.lean#L243) control the total and
individual deficits. [FlowDivisionDense](../ListEFL/TestBudgets.lean#L375)
supplies the density estimates. [The preliminary colouring](Fractional.md)
constructs both kinds of input.
