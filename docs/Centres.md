# Matching tests at the centres

These results formalise estimates from Section 7.6. Their inputs include
a fractional assignment on the graph rows meeting a centre, slack at
the receivers, and information about earlier uses. Deriving those
inputs for a general instance and correcting the partial assignment are
separate obligations.

## Choosing one matching

A [task](../ListEFL/TestFamilies.lean#L1381) consists of finite collections of the
[global and local tests](Joint.md) and a proof of what their estimates
imply. [Combining tasks](../ListEFL/TestFamilies.lean#L1456) takes unions, preserving
the bound on their number with a larger fixed exponent.
[Execution](../ListEFL/TestFamilies.lean#L1522) produces one matching of positive
entries meeting all the requirements. For fixed rank, weight bound,
error and exponents the order threshold is independent of $t$.

[Linear tests](../ListEFL/StarTransfers.lean#L10) bound missed rows and counts
in a prescribed set of entries. [Outside colours](../ListEFL/StarSupply.lean#L10)
are charged to the sum of the local list differences. [Conflicts](../ListEFL/StarSupply.lean#L73)
with a given sparse partial assignment $M$ at the opposite endpoint
cost at most $16|M|/n+32dN$ at each vertex when the rank is two and
all entry weights are at most $8/N$. Here $d$ is the rounding error parameter.

[Spare colours](../ListEFL/StarTransfers.lean#L1018) are unused in prescribed row
families at the two specified vertices. [Availability](../ListEFL/StarTransfers.lean#L1078)
gives the three lower bounds in item 2, with explicit size and slack
conditions. A colour excluded from the matching is unused everywhere
and satisfies the [receiver count](../ListEFL/StarTransfers.lean#L216) directly.

## Switching a crossing row

[Crossing](../ListEFL/StarTransfers.lean#L798) states the precise hypotheses.
For a hole $xw$ and a free colour $c$ at $x$ consider rows $xz$ listing
$c$ and colours $a\ne c$ listed on both rows and available after the
higher assignments. The receiver $z$ must differ from $w$.
The [degree count](../ListEFL/StarTransfers.lean#L604) and the [list loss estimate](../ListEFL/StarTransfers.lean#L742)
give at least $\kappa N^2/100$ choices overall and at least
$\kappa^2 N^2/2000$ towards any eligible set of $\kappa^2n/20$ receivers.

* For $N\le n^{17}$ a [single test](../ListEFL/StarTransfers.lean#L451) per request
  counts an assigned entry and two unused colours. Its value at the
  fractional assignment uses the two corresponding nonuse factors.
* For larger $N$ the [separate tests](../ListEFL/StarTransfers.lean#L364) per
  receiver count an assigned entry and nonuse at $w$. Each costs at most
  $64dN/n$ in absolute error. [Summing](../ListEFL/StarTransfers.lean#L290) over
  the receivers where $c$ is unused costs at most $64dN$, even though
  the set depends on the matching. No independence assumption on the
  availability of $a$ and $c$ is needed.

[The combined estimate](../ListEFL/StarTransfers.lean#L521) and the
[matching property](../ListEFL/StarTransfers.lean#L890) prove
[`test_crossings`](../ListEFL/StarTransfers.lean#L971). Every prescribed request
has at least $\kappa^3N/10^5$ different helper rows at the same time.
They carry distinct colours and any particular receiver occurs at most
$N/n=t$ times. This is the witness count before subsequent edits to the matching.
