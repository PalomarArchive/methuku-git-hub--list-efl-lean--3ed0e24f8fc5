# Ordering and completion after the prefix

Write $N=tn$ and let $r$ be a fixed rank cutoff. All families are
sets of labelled copies. A row meets itself. The proofs below count
that meeting as well, which only strengthens the bounds used in a
greedy step.

## The order

[Prefix.full_order](../ListEFL/EdgeOrder.lean#L414) gives either a removal
order for all rows larger than $40r$ or a family $J$ of minimum size
$m\ge20r$ followed by a removal order on the remaining rows larger
than $r$. At each removal at most $(1-u)N$ rows meet the removed
row, counting $J$ in the second case. Reversing the removals gives the
order in which to assign colours. [Prefix.peel](../ListEFL/EdgeOrder.lean#L11)
and the subsequent induction use subsets directly.

The proof uses vertex degrees $g_v$ within a family in which each row
meets at least $(1-u)N$ rows. [Counting from a vertex](../ListEFL/EdgeOrder.lean#L81)
bounds the sum of these neighbourhood sizes over rows through $v$
by $g_v^2+t\sum_x g_x$. Sum this inequality over the vertices of a
shortest row and use $g_v\le N/(m-1)$. [The resulting bound](../ListEFL/EdgeOrder.lean#L213)
is
\[
  (1-4u)nN \le (m-1)\sum_{e\in J}|e|.
\]
[PrefixConcentration](../ListEFL/EdgeOrder.lean#L282) gives
$m^2\le4n$ and bounds the ordered pair volume of all rows of size
at least $(1+d)m$ by $8unN/d$ for $0<d\le1$. This also
[controls the number of very large rows](../ListEFL/EdgeOrder.lean#L344)
throughout the instance and compares the minimum sizes for two cutoffs.

For large orders [Prefix.band_or_close](../ListEFL/PrefixAssignments.lean#L88) gives
either the hypotheses of the [critical case](Prefix.md) or, after setting
aside the larger rows, a family in the size interval $[m,(1+d)m]$
with $(1+d)^2m^2\le(1-10^{-5})n$. [The neighbourhood calculation](../ListEFL/PrefixAssignments.lean#L10)
in the latter case proves `Loose`. Every row with at least $(1-3d)N$
neighbours has at least $N/2$ neighbours each missing at least
$10^{-6}N$ rows of the original neighbourhood.

## Costs and list survival

[Prefix.track](../ListEFL/PrefixAssignments.lean#L258) combines the exponential
cost estimates with additional quantities that change by at most
two on each relevant assignment, have nonpositive mean change and
do not increase on other assignments. The step estimates are in
[PrefixSignal](../ListEFL/PrefixAssignments.lean#L144). The proof is a finite
induction choosing a single colour at each step.

[PrefixSupport](../ListEFL/PrefixAssignments.lean#L324) controls the number of
colours that have already reached a given usage bound. [PrefixRun](../ListEFL/PrefixAssignments.lean#L401)
forbids these colours and all earlier conflicting choices.
[PrefixBudget](../ListEFL/PrefixAssignments.lean#L631) applies the simultaneous
estimate when the available lists meet the specified margin.

If at least $qN$ choices remain at each step, write
$s=q\exp(-4/q)$. For a bounded row with $X$ surviving entries
after $j$ relevant steps the proof tracks the decrease from the
initial value of
\[
  s(1+2/(qN))^j X.
\]
[PrefixRemain](../ListEFL/PrefixAssignments.lean#L835) verifies the step conditions
and $j\le2N$. [Budget.save](../ListEFL/PrefixAssignments.lean#L913) proves that
initial lists of size at least $N/2$ leave at least $3sN/10$
entries simultaneously. [Hard.append](../ListEFL/PrefixAssignments.lean#L1033)
uses this to extend a prefix colouring.

[Hard.critical](../ListEFL/PrefixAssignments.lean#L1161) proves `Prepared` for
the critical case under explicit numerical hypotheses. It gives
`Division.Early`, a bound on the number of excluded colours and
the cost at every vertex for a prescribed set of normalized tests.
The alternative prefix colouring and the construction of the tests
are separate tasks.
 See [the second prefix case](Band.md)
and [the test construction](Fractional.md) for the continuation.
