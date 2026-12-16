# Colouring the bounded higher rows

[FlowBoundedHigher](../ListEFL/HigherCompletion.lean#L580) proves
`ListEFL.Flow.Mend.bounded_higher`. This is the finite matching and
repair step of Section 7.4. The order threshold depends on the fixed
real parameters. All the estimates allow unbounded multiplicity.

## Input

[FlowMendData](../ListEFL/HigherCompletion.lean#L422) specifies the hypotheses.
Here $H$ consists of the bounded higher rows, $D$ consists of graph
rows, $O$ records the colours used in the preliminary colouring, and
$Y$ is the set of centres. An orientation of $D$ specifies a first
endpoint on each graph row. The conclusion about lists applies when
this endpoint is a centre.

* The higher weights are supported on the surviving lists. They retain
  mass at least $\sigma$ per row, and the sum of deficits at each vertex
  is at most $\varepsilon N$.
* The graph weights have already lost the entries blocked by $O$.
  [GraphInput](../ListEFL/HigherCompletion.lean#L69) specifies row bounds and
  bounds for the combined loads, including the restriction to rows
  with their other endpoint in $Y$.
* The test array has the [bounds](../ListEFL/CentreTests.lean#L589) used for
  (B13). Its targets fit in the available column margins.
  `Initial` also records quantitative bounds on preliminary uses.

## Proof

1. [Reserve colours](../ListEFL/HigherRepairs.lean#L537) globally for the
   repair, together with the colours excluded from the matching by
   the test array. This replaces the test of simultaneous nonuse at
   all vertices of a higher row. The reserve has at least
   $3\varepsilon\sigma N/32$ entries in each surviving list.
   [Normalisation](../ListEFL/HigherRepairs.lean#L453) increases each column
   by at most $8\varepsilon/\sigma$.
2. [Run the matching](../ListEFL/HigherRepairs.lean#L676) with all the tests
   [at once](../ListEFL/HigherCompletion.lean#L69). The tests control missed rows,
   the receiver array, nonuse at pairs of vertices, the vertices still
   available for each colour and the transfer of graph weights.
3. [Repair the missed rows](../ListEFL/HigherRepairs.lean#L218) by a greedy
   colouring using the simultaneous weighted selection argument.
   The colours available for repair were excluded from the matching.
   [Join the two assignments](../ListEFL/HigherRepairs.lean#L264) and
   [deduct the repair costs](../ListEFL/HigherCompletion.lean#L378) from the
   receiver tests. The resulting array avoids all colours used by
   the bounded higher rows. The costs of $O$ are still to be deducted.
4. [Supply for graph rows](../ListEFL/HigherRepairs.lean#L864) gives $N/12$
   outside colours in the exceptional case and $N/20$ common colours
   surviving the third vertex otherwise. [Vacancy](../ListEFL/HigherCompletion.lean#L10)
   gives $\kappa n/3$ available receivers per nonexcluded colour.
5. [Rescale graph weights](../ListEFL/HigherCompletion.lean#L223) after deleting
   all repair conflicts. The new weights have row mass in $[1-\alpha,1]$,
   values in $[4/(5N),8/N]$ on available entries, and zero elsewhere.
   [Column bounds](../ListEFL/HigherCompletion.lean#L146) give a gap of $\chi/2$
   away from the centres and $\kappa/3$ on rows pointing into the centres.

[FlowMendResult](../ListEFL/HigherCompletion.lean#L504) combines these estimates.
[Division](Division.md) obtains `Initial` from the fractional weights
and preliminary colouring. [Fractional](Fractional.md) explains the
preliminary colouring and the graph parameters.
