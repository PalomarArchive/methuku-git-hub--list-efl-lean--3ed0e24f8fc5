# From the fractional alternative to the two graph colourings

[Division.complete](../ListEFL/FractionalDivision.lean#L999) works with the
original row labels and lists of an `Instance`. It gives a colouring
for all sufficiently large orders, uniformly in the multiplicity,
under the following hypotheses.

* The fractional alternative, the fixed parameter inequalities
  `Division.Sizes` and `Split.Fixed`, and the finite inequalities
  `Split.Numerical` hold.
* [Early](../ListEFL/FractionalDivision.lean#L260) supplies the preliminary
  colouring on rows above the rank cutoff, its large-colour exclusions,
  the number of surviving entries on bounded higher rows and the support
  bound for each nonexcluded colour.
* A test array is available before choosing the bounded higher colouring.
  For every resulting `Next` satisfying the simultaneous estimates, the
  corresponding graph at the centres has `Tested`, which consists of
  `StarGraph.Scales` and `StarGraph.SupplyTests`.

[The full argument](Fractional.md) supplies these hypotheses and proves
`FractionalCompletion`.

## Passing to bounded higher rows

[Division](../ListEFL/FractionalDivision.lean#L11) separates graph rows, bounded
higher rows and preliminary rows without identifying parallel copies.
[Geometry](../ListEFL/FractionalDivision.lean#L72) controls the sum of incident
ranks. [Local degree bounds](../ListEFL/FractionalDivision.lean#L124) follow
from codegrees and the variation at a centre.

[The joint load](../ListEFL/FractionalDivision.lean#L186) is at most one,
with a gap of $\kappa\tau b/100$ outside the centres.
[Preliminary deletions](../ListEFL/HigherCompletion.lean#L746) cost at most
$6\beta N$ in total at any vertex. The [inward load](../ListEFL/HigherCompletion.lean#L841)
uses the degree bound together with the codegree bound into $Y$.
[FlowMendMargins](../ListEFL/HigherCompletion.lean#L984) derives the input to
the [bounded higher theorem](Mend.md). The combined implication is
[Division.next_stage](../ListEFL/FractionalDivision.lean#L313).

## Passing to the graph rows

Orient each graph edge meeting the centres with a centre first.
[Split.graph_stage](../ListEFL/FractionalDivision.lean#L795) applies the existing
graph theorem to the rows incident with the centres and those disjoint
from the centres. [The column identity](../ListEFL/FractionalDivision.lean#L524)
preserves the combined load exactly. The [restricted estimates](../ListEFL/FractionalDivision.lean#L657)
give the margin for the internal rows and the rows seen by an outside
vertex. [FlowFrontSystem](../ListEFL/FractionalDivision.lean#L726) obtains the
remaining graph input bounds from the available-colour estimates and
the definition of frequent colours.

[Division.finish](../ListEFL/FractionalDivision.lean#L392) extends the resulting
graph colouring through both earlier assignments, checking conflicts
between the three families.
