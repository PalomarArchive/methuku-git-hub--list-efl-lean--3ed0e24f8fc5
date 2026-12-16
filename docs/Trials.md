# Weighted trial counts

## Few centres

[The simultaneous choice](../ListEFL/FewCopies.lean#L746) assigns
different listed colours to the huge rows. The price of a colour is
the sum of the two blocked fractions in (S5) for that singleton,
over all rows at all centres. [The price identity](../ListEFL/FewCopies.lean#L626)
shows that prices add exactly on a set of distinct colours and their
sum is at most $2N|Y|$. Each step has at least $N/2$ candidates, so
there is one with price at most $4|Y|$. With $k$ huge rows this costs
at most $4k|Y|$ in each test. This handles arbitrary multiplicity.

[Few.count](../ListEFL/FewCopies.lean#L528) is a finite version of Section
6.3.2. Its assumptions are [Star and Tests](../ListEFL/FewCopies.lean#L223).
It holds for every forbidden set $B$ of size at most $P$. Write $F^0$
for the frequent names before removing the huge colours $J$,
$H=F^0\cap J\cap B$, $A=(F^0\cap J)\setminus B$, and
$\ell=|B\setminus F^0|$. Then $|H|+\ell\le P$. We do not need to
enlarge $B$.

The [truncated pair count](../ListEFL/FewCopies.lean#L11) keeps the pair
volume of $H$. [Missing positions](../ListEFL/FewCopies.lean#L63) and the
[list exclusions](../ListEFL/FewCopies.lean#L113) are charged at scale $s$.
The ordinary choices and [additional choices](../ListEFL/FewCopies.lean#L342)
are disjoint. With $\beta$ a common lower bound on pair density and
the saving in (S7), take $100d\le\beta\le1$. The [gain](../ListEFL/FewCopies.lean#L405)
pays for the errors, leaving at least $2dNs$ trials and at most $5s$
on any one row. The exchange proof uses width $2s$ and tolerance $d/2$.

## Nonuse estimates for the matching

[The array definition](../ListEFL/CentreTests.lean#L589) divides the raw
coefficients by $t$. The normalised entries for a test of width
$m_x$ are then obtained by dividing by $m_x$. The number of colours
with any normalised entry exceeding $n^4/N$ is at most $N/n^2$.
The input weights must vanish on those colours.

[The matching test](../ListEFL/CentreTests.lean#L927) controls all columns
and totals in (B13) at once. It can be combined with the other matching
tests using `Task.join`. An exceptional colour omitted by the matching
uses the target directly. Its [aggregate error](../ListEFL/CentreTests.lean#L772)
is charged via the bound on the normalised entries. The [debit bound](../ListEFL/CentreTests.lean#L994)
permits further deletions at the receivers.

## Application to all three cases

[The coefficient table](../ListEFL/FibreEstimates.lean#L11) counts parallel
copies with the same receiver and colour. The [conversion](../ListEFL/FibreEstimates.lean#L167)
accounts for the reservation factor $3/4$ off the centres. For all
rows, the missing positions provide an individual saving. For tests
between centres, the charge is at most the width minus $t$.
[FlowFullControl](../ListEFL/FibreEstimates.lean#L548) deduces the input to
[the exchange proof](Reservations.md) from the weighted test, the
list conditions and bounds on the receiver costs.

For few centres the coefficient is $2/5$ at every receiver.
[FlowFibreFew](../ListEFL/FibreEstimates.lean#L305) obtains (S7), and
[FlowFewControl](../ListEFL/FibreEstimates.lean#L599) connects the count to
the same graph procedure. See [Mend](Mend.md) for the higher
colouring and [Fractional](Fractional.md) for the numerical bounds.
