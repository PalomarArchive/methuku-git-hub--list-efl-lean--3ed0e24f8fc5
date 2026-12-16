# Sparse assignment and graph completion

[StarGraph.solve](../ListEFL/CentreCompletion.lean#L439) colours all graph rows
under the finite hypotheses in Sections 7.6 to 7.8. The conclusion
includes the lists, preservation of the permanent assignment, properness
on both parts and compatibility between them. [Division](Division.md) and
the [parameter selection](Fractional.md) give the inputs.

## Section 7.5

The [plan](../ListEFL/SmallReserves.lean#L10) restricts each row to available
colours and protects the reserved vertices for each colour. At a centre
$v$ its deficit is the positive part of the degree minus the number of
unblocked frequent colours. A useful assignment uses a colour outside
the frequent set.

[Surplus](../ListEFL/CentreCompletion.lean#L605) is a finite version of the count
(B19) after the source blocks have been removed. For every active
source and every admissible set of additional forbidden colours it asks
for $t|Y|K+2taq_v$ offers, with at most $4q_v$ offers on a row. Here
$a$ is an integer gain parameter. The proof uses the actual edges,
allowed lists and parallel row bound. [Room](../ListEFL/CentreCompletion.lean#L605)
records numerical assumptions on the gain, demand and load limit.

The proof starts with an [optimum](../ListEFL/ExchangePaths.lean#L31) and uses
the [routes](../ListEFL/ExchangePaths.lean#L1159) of Section 9.4. We count all
initial deficits. [Trial counting](../ListEFL/CentreCompletion.lean#L483) charges
assigned rows at a source separately from receivers. A common witness
covers initially absent colours and a witness for each reachable colour
covers that colour. [The resulting records](../ListEFL/CentreCompletion.lean#L548)
use the original partner to bound multiplicities.

Write $f(k)$ for the sum of initial deficits and the number of records
at depth at most $k$. [The growth estimate](../ListEFL/CentreCompletion.lean#L677)
gives $(n+a)f(k)\le nf(k+1)$. A positive deficit implies $f(1)\ge t$.
With $n^3\le(ha)^2$, [six blocks](../ListEFL/CentreCompletion.lean#L795) of $h$
steps would give $f(1+6h)\ge n^3t$, contradicting $f(k)\le n^2t$.
This argument is uniform in $t$. The [sparse assignment](../ListEFL/SmallReserves.lean#L90)
then follows with the specified reservation and size bounds.

## Sections 7.6 to 7.8

Apply the [simultaneous matching](Transfer.md) and the [initial correction](Adjustment.md).
There are two ways to fill a remaining hole.

* An [exceptional row](../ListEFL/CentreRepairs.lean#L699) receives a free
  colour outside its reference set.
* On a normal row the [capacity bound](../ListEFL/CentreRepairs.lean#L901)
  supplies an unused frequent colour. The [helper selection](../ListEFL/CentreRepairs.lean#L1038)
  finds an original assignment on another row at the same centre.
  [The exchange](../ListEFL/CentreRepairs.lean#L1097) moves the original colour to
  the hole and gives the helper the free colour.

[The induction](../ListEFL/CentreCompletion.lean#L81) maintains the permanent assignments
and the colours already used at each centre. [Finite bounds](../ListEFL/CentreCompletion.lean#L306)
control the changes at receivers. [The final combination](../ListEFL/CentreCompletion.lean#L378)
then uses the colouring guarantee for the remaining graph.
