# The mixed branch from the structural hypothesis

[Earlier.finite](../ListEFL/TailEstimates.lean#L1588) proves that for every
positive integer $D_0$ there is a positive integer $Q$ such that an
instance satisfying `Instance.Mixed ε η` is colourable whenever the
numerical data `Scheme n t D₀ Q ε η` exist. The scheme contains only
numbers and inequalities. In particular there are no assumptions of
colourability, of an auxiliary matching theorem, or of a design theorem.
The [parameter proof](Sizing.md) now supplies the numerical scheme.
Together the two arguments prove `MixedCompletion`.

## Large edges and working lists

Write $N=tn$, $D=D_{\rm miss}$. The [pair count](../ListEFL/WorkingLists.lean#L12)
bounds the sum of squares of all edge sizes above two by $3D$.
For the higher edges and the internal graph rows of $X$ the bound is
$3D+2t\sigma^2$ when $|X|\le\sigma$. If $3D<(j+1)(b+1)^2$, at most
$j$ rows have size greater than $b$. This also covers $j=0$.

[EarlierRelease](../ListEFL/WorkingLists.lean#L181) selects distinct listed
colours for these oversized rows and retires their set $W$.
On every row choose a working list of size $M=N-j$ avoiding $W$.
[EarlierBalance](../ListEFL/WorkingLists.lean#L92) enforces at most $2nj+1$
truncation losses for any one colour outside $W$. Protect a colour
once its count reaches this threshold. At most $M$ colours can be
protected because the number of losses is bounded by $j$ times the
number of labelled rows and $2M\ge N$. This ensures that truncation
preserves the omission bound needed for the common colours.

## Combining the assignments

[EarlierSelect](../ListEFL/WorkingLists.lean#L410) applies the [reference-set
construction](Reference.md) to these working lists. All receivers
outside $A$ are eligible because their graph deficits are small.
A centre in $A$ with deficit at most $d$ is eligible for the
classification. The remaining centres have total count at most $2D/d$.
[EarlierApply](../ListEFL/WorkingLists.lean#L338) establishes the hypotheses of
the [earlier colouring](Earlier.md) for every admissible palette update.

On the remaining graph, [TailGeometry](../ListEFL/TailEstimates.lean#L10) and
[TailErrors](../ListEFL/TailEstimates.lean#L110) identify degrees, codegrees,
list occurrences and the incident errors, keeping parallel copies.
[TailPromote](../ListEFL/TailEstimates.lean#L270) puts colours in the common
palette when twice their outside occurrence count exceeds $nN-K$.
Each such colour misses fewer than $K/2$ remaining rows.
The promoted colours are deleted from the original private sets.
[TailRevision](../ListEFL/TailEstimates.lean#L439) adds private colours
using the classification of [WorkingLists.md](WorkingLists.md).
Away from the promoted and added colours the updated cost on a
receiver is bounded by its original cost. This justifies the palette
change before the earlier assignment is chosen.

[TailCharge](../ListEFL/TailEstimates.lean#L535) equates the remaining graph's
charge to the sum over colours previously used at each vertex.
[TailSurplus](../ListEFL/TailEstimates.lean#L598) proves the weighted inequalities
for the prior costs and the missing degrees. [TailDeviation](../ListEFL/TailEstimates.lean#L1106)
bounds the positive deviations after revision. The two scales in this
step correspond to original and reconstructed vertices.
[TailSetup](../ListEFL/TailEstimates.lean#L1415) verifies all the hypotheses of
`Working.finish`. [TailFinite](../ListEFL/TailEstimates.lean#L1506) and
[EarlierTail](../ListEFL/WorkingLists.lean#L503) combine the resulting colouring
with both earlier assignments. Oversized rows need no entry in the
previous-use set, since their colours are absent from every working list.

The numerical conditions are grouped in [Scales and Savings](../ListEFL/WorkingLists.lean#L254),
[reference margins](../ListEFL/ReferenceSets.lean#L1528), [matching limits](../ListEFL/TailEstimates.lean#L711)
and [final limits](../ListEFL/TailEstimates.lean#L891).
