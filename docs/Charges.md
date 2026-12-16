# From the earlier charges to a list colouring

The expanded statement `mixed_from_charges` in [Supporting.lean](../ListEFL/Supporting.lean)
expands the input of [Mass.finish](../ListEFL/WorkingLists.lean#L598). This is a
finite theorem about the remaining graph at the start of Section 10.4.
The [mixed-case construction](Mixed.md) gives the previous colouring
and estimates on the resulting lists.

## The matching estimate

Consider a graph on at most $n$ vertices with $e$ labelled edges, each
pair having at most $t$ copies. For a largest matching of size $x$ and
every $0\le j\le\min(x,n-2x)$, [Matching.gap](../ListEFL/MixedAccounting.lean#L623)
proves
\[
  2e + tj^2 \le 2tnx + 4tx.
\]
Here $j$ measures the distance from the two ends of the range of matching
sizes. It is a local parameter unrelated to the number of large edges
removed earlier in the manuscript.

Write $A$ for the covered vertices. Among them, let $a$ count the vertices
incident with more than $t$ edges to the uncovered vertices. Each has
at least two different uncovered neighbours. Replacing a matched edge by
one to an uncovered neighbour frees its other endpoint. Two such
replacements can be made with distinct new endpoints. Maximality of the
size then implies that at most one end of each matched edge was counted
and that the $a$ partners span no edges. The two replacements are verified
in [MaxMatching](../ListEFL/MixedAccounting.lean#L397) and
[RichEnds](../ListEFL/MixedAccounting.lean#L500).

The number of ordered edges in $A$ is at most $t((2x)^2-a^2)$, with
the missing diagonal only improving the bound. At most $ta(n-2x)+2tx$
edges cross from $A$ to its complement. Since the complement is independent,
\[
  2e+t\big(a^2+2(x-a)(n-2x)\big)\le2tnx+4tx .
\]
The expression in parentheses is at least $j^2$, by $x\ge a$, $x\ge j$
and $(a-j)^2\ge0$. This suffices for the gap needed in (M11).

For a colour to be retired, write $E$ for its candidate count, $D$ for
the upper bound on losses to earlier uses and earlier matchings, and $G$
for the required gain including its private ownership cost. With $N=tn$,
[Retirement](../ListEFL/MixedAccounting.lean#L736) takes
\[
  2Nj+D\le E,\qquad 2(E+G)+Nj\le Nn,\qquad 2(D+G)+2N\le tj^2 .
\]
The first inequality guarantees $j\le x$ in the cleaned graph. The second
handles $2x+j>n$. Otherwise the matching bound and the third inequality
give $E+G\le Nx$. Induction packs the matchings without reusing a row.
The two ends of every assigned row avoid all previous uses of that colour.

## Prescribing the common colours

[MixedParity](../ListEFL/MixedAccounting.lean#L855) starts with the available
common colours after deletion of previous uses and inactive incidences.
The slot matching removes one incidence in each odd column, at most $t$
per vertex. The total price for parity is at most the common palette size.
Private deletions are charged to previous uses and owners of retired
colours. The proof works with doubled charges throughout.

[MixedAccounting](../ListEFL/MixedAccounting.lean#L956) uses $p_v-z_v$ for
twice the signed deviation of the original private reference size. If
the surplus is already nonnegative no selection is necessary. Otherwise
the proof chooses the number of rows to assign as
\[
  m=\sum_v (p_v-z_v+|Z_v|)+2R_Q-2X_Q,
\]
where $Z_v$ is the set of inactive common colours and $R_Q,X_Q$ count
private owners and assigned rows for retired colours. The charge
inequality guarantees that $m$ is positive and covers the earlier
error allowance. [AfterRetirement](../ListEFL/MixedAccounting.lean#L1343)
checks the change in degrees, available lists, deviation sum and costs
on passage to the graph with the matched rows deleted.

## Counting candidates

For each row and each omitted common colour, credit an endpoint only
when it is the unique inactive endpoint for that colour.
[Inactive](../ListEFL/MixedAccounting.lean#L8) proves that no omission is counted
twice. For each inactive incidence we exclude all rows listing that
colour and all rows going to another inactive vertex for that colour.
The numerical bound on these two sets leaves at least $N/2$ rows.

[CappedMass](../ListEFL/MixedAccounting.lean#L93) combines the credits with the
signed deviations. The inequality survives truncation to $K$ choices on
a row if $p_v+2|Z_v|\le K$ for each vertex. [LostNames](../ListEFL/MixedAccounting.lean#L161)
bounds the losses from the retired colours and previous assignments.
[MassBound](../ListEFL/MixedAccounting.lean#L243) proves that the remaining
candidate count is at least $Nm/4$ and [CountCandidates](../ListEFL/DeficitRepair.lean#L1079)
constructs the actual labelled occurrences.

The [selection theorem](Deficit.md) and the [aggregate estimates](Totals.md)
then give the colouring. [ChargeStage](../ListEFL/WorkingLists.lean#L639)
restores the earlier assignments. The [parameter proof](Sizing.md)
gives uniform choices for the mixed case.
