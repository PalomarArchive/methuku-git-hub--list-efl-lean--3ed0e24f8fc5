# The fractional case

[Division.fractional_threshold](../ListEFL/FlowAlternative.lean#L814) proves the
order-threshold form of Theorem 7.1 for the reduced instances. For fixed
$0<\kappa<1/10$ and $0<\tau\le1$, every such instance satisfying
[FractionalCase](../ListEFL/StructuralAlternative.lean#L103) has a proper list colouring
once $n$ is large enough. The threshold works for every $t\ge1$.

Here $N=tn$. A row is one labelled edge copy, and its rank is its number of
vertices. Each row has $N$ listed colours. A centre is a vertex whose
[variation](../ListEFL/PriceEstimates.lean#L11) is at most a parameter $b$. Write
$Y_b$ for the set of centres. The fractional hypothesis supplies nearly
uniform weights on each list, with total weight one, and an upper bound on
the weight using a given colour at a given vertex. Away from the centres
the gap below one is at least $\kappa\tau b/100$.

## From preliminary colourings to a solution

[Division](Division.md) separates the rows into ranks above a fixed cutoff,
ranks from three to the cutoff, and two-vertex rows. The last family is a
multigraph. The proof needs the first colouring to preserve many choices
on the second family and enough usable colours for the graph. The
[early conditions](../ListEFL/FractionalDivision.lean#L260) control surviving lists
and bound the number of vertices using any colour outside an exceptional
set $J$.

A test is a nonnegative array on vertex–colour pairs whose sum over the
colours at each vertex is at most one. The cost of a colouring is the sum
of the entries on the vertices of each row for the assigned colour. A
centre test measures how many candidate colours for graph edges will
become unavailable. The [candidate lists](Budget.md) and
[normalization](../ListEFL/PreliminaryColouring.lean#L11) turn the required
inequalities into test bounds.

* With a nonempty initial family in the [ordering](Order.md), choose the
  tests before any colouring. [ExactOffers](../ListEFL/PreliminaryColouring.lean#L70)
  chooses candidates outside the frequent colours. Removing $J$ increases
  the needed list size by at most $|J|$. The [price per entry](../ListEFL/PreliminaryColouring.lean#L142)
  is at most $1/t$. The [critical family](Prefix.md) or the
  [two sampled groups](Band.md) and the suffix provide the required costs.
  [prefix_input](../ListEFL/PreliminaryColouring.lean#L206) absorbs this increase.
* If the order alone suffices at the larger cutoff, first give all rows
  of rank at least $\delta n$ distinct colours. Their image is $J$.
  Give rows between $dn$ and $\delta n$ distinct colours outside $J$,
  where $0<d\le\delta$. The rest of the preliminary colouring avoids
  these two sets. [Free.run](../ListEFL/PreliminaryColouring.lean#L413) verifies the
  extension, including the exact vertices on which each early name occurs.
  The two cases below use different choices of $d$.

When $|Y_b|\ge\nu n$, [Menu](../ListEFL/PreliminaryColouring.lean#L708) distinguishes
centres according to the size of the required candidate lists. For wide
lists the coefficient bound pays for the first rows, and
[medium](../ListEFL/PreliminaryColouring.lean#L625) controls the next rows. For narrow
lists only the other centres contribute to the test.
[count_at](../ListEFL/PreliminaryColouring.lean#L486) bounds the number of large rows
through such a vertex using its variation. [inner_cost](../ListEFL/PreliminaryColouring.lean#L561)
then controls the total cost. [many_input](../ListEFL/PreliminaryColouring.lean#L868)
combines the two estimates.

When $|Y_b|\le\nu n$, [simultaneous_huge](../ListEFL/FewCopies.lean#L746)
chooses the first colours while protecting all centres. Now candidates
avoid $J$, so those rows have zero test cost. [few_choice](../ListEFL/PreliminaryColouring.lean#L938)
averages the total cost over the remaining choices for each intermediate
row. [Locked.volume](../ListEFL/PreliminaryColouring.lean#L1086) transfers the size
and codegree bounds to the sets of vertices using the excluded colours.
[small_input](../ListEFL/PreliminaryColouring.lean#L1135) gives the second set of
graph hypotheses.

[ColourReady.either](../ListEFL/FlowAlternative.lean#L301) handles the two cutoffs
$r$ and $40r$. The same survival parameter works for both.
[Window.solve](../ListEFL/FlowAlternative.lean#L661) applies the appropriate
[full](../ListEFL/TestBudgets.lean#L518) or [few-centre](../ListEFL/TestBudgets.lean#L764)
completion. The proof includes the [higher rows](Mend.md),
[weighted matching](Flow.md), [joint estimates](Joint.md),
[transfer of weights](Transfer.md), [trial counts](Trials.md) and
[graph corrections](Crossing.md).

## Uniformity in the multiplicity

[ColourScales](../ListEFL/FlowAlternative.lean#L126) fixes the two test
tolerances and the two intermediate rank thresholds before $b$ is chosen.
[GlobalRates](../ListEFL/FlowAlternative.lean#L358) fixes positive $B$ and $g$,
including the allowance for the sum of variations. For fixed $0<b\le B$,
[matching](../ListEFL/FlowAlternative.lean#L425) and [deletion](../ListEFL/FlowAlternative.lean#L505)
bounds allow a fixed rank cutoff. [ColourReady](../ListEFL/FlowAlternative.lean#L235)
and the [graph inequalities](../ListEFL/FlowAlternative.lean#L566) then hold
for all sufficiently large $n$ and every $t\ge1$. Consequently, at that
threshold a solution exists if

$$
\sum_{v\in Y_b} R(v) \le g b n,
$$

where $R(v)$ denotes the variation of $v$.

To remove this last hypothesis put $a=\min(b,gb/2)$. If the inequality
fails, the contribution from $Y_a$ is at most $gbn/2$ and every term
from $Y_b\setminus Y_a$ is at most $b$. Hence at least $gn/2$ vertices
are lost when the threshold is lowered from $b$ to $a$.
[layer_count](../ListEFL/FlowAlternative.lean#L751) iterates the bound, taking the maximum
of finitely many order thresholds. More than $2/g$ such losses are
impossible. This supplies the uniform threshold and proves
[FractionalCompletion](../ListEFL/FlowAlternative.lean#L814). The final application
of [Repair.reduce](../ListEFL/RepairComplete.lean#L932) is in
[MainResult](../ListEFL/MainResult.lean).
