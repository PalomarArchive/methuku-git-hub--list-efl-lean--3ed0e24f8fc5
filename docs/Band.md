# The nonempty prefix

[Hard.finish](../ListEFL/PrefixSampling.lean#L1111) constructs `Prepared` for a
prescribed array of tests in the nonempty-prefix alternative of
[full_order](../ListEFL/EdgeOrder.lean#L414). The hypotheses include the
bounds of `Budget`, the entry bound $tA(x,v,c)\le 2$ and explicit
inequalities on the parameters. The sampling and tracking conditions
in `Samples` hold for sufficiently large $N=tn$, by
[samples](../ListEFL/PrefixSampling.lean#L990).

The [critical case](Prefix.md) and the [common suffix](Order.md)
were established separately. The proof below handles the other
possibility for the prefix.

## Separating the largest rows

Let $m$ be the minimum rank bound and $d=10^{-50}$. Rows larger than
$(1+d)m$ have small total pair volume. [Packed.outer_peel](../ListEFL/PrefixSampling.lean#L990)
uses this to order those rows with at most $dN/8$ relevant neighbours
at each step. A single set of reserved colours meets every list in
between $dN/4$ and $dN$ entries. The largest rows use reserved colours
and the remaining rows in the prefix avoid them. [Budget.band_run](../ListEFL/PrefixSampling.lean#L1065)
combines the two assignments and their costs.

## The rows in the narrow interval

Write $A_i$ for the closed neighbourhood of row $i$ in this family.
By [Band.loose](../ListEFL/PrefixAssignments.lean#L88) it has size at most $(1+3d)N$.
When $|A_i|\ge (1-3d)N$, call the row dense. It has at least $N/2$
neighbours $j$ with $|A_i\setminus A_j|\ge N/10^6$.

1. Choose disjoint groups [X](../ListEFL/PrefixSampling.lean#L88) and
   [Y](../ListEFL/PrefixSampling.lean#L164) meeting all the required neighbourhoods
   and differences in controlled numbers. In [X](../ListEFL/PrefixSampling.lean#L454)
   the colouring provides many distinct colours on the differences
   that are unused on the corresponding neighbourhoods of $j$.
2. The gain at $i$ is the number of coloured neighbours less the number
   of distinct colours from the original list of $i$ used there.
   If its gain is low, a suitable neighbour $j$ in $Y$ has many
   [choices](../ListEFL/PrefixSampling.lean#L590) that increase the gain at $i$.
   [second_choices](../ListEFL/PrefixSampling.lean#L737) controls the cumulative
   shortfall from the target for every row at once. The proof tracks
   the actual choices after excluding overused colours.
3. [saved](../ListEFL/PrefixSampling.lean#L832) proves a gain of at least $10dN$
   on all dense rows. The other rows already have few enough neighbours.
   [loose_run](../ListEFL/PrefixSampling.lean#L912) completes the colouring with
   the required simultaneous bounds on costs and colour usage.
