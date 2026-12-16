# Reservations and the two exchange regimes

[StarGraph.graphs](../ListEFL/SmallReserves.lean#L1327) instantiates the
[graph completion](Crossing.md). It requires the graph weights, numerical
bounds, and one of two explicit counts. The graph rows include distinct
indices for all parallel copies. Its threshold is independent of the
multiplicity and palette size.

## Simultaneous reservations

For a finite family of test functions $g_i(c,v)$ in $[0,1/n]$, let
$X_i(c,S)$ be the sum over vertices in $S$. Each colour has a set
$R_c$ of possible receivers. The full column sums are at most one.
A multiplier $m_i$ in $[0,1]$ makes each aggregate
$m_i\sum_c X_i(c,V)$ at most one. There are at most $n$ tests.

[Bernoulli.sized](../ListEFL/SmallReserves.lean#L410) gives subsets $P_c$
of $R_c$ simultaneously approximating a quarter of every individual
and aggregate sum. Errors are at most $3d$ and $5d$ respectively.
The additional test $1/n$ has aggregate multiplier zero. It guarantees
$|P_c|\ge\kappa n/20$ when $|R_c|\ge\kappa n/3$ and $100d\le\kappa$.

The proof uses [two bisections](../ListEFL/SmallReserves.lean#L345). First,
[split each colour](../ListEFL/SmallReserves.lean#L218) separately to within
$2d/n^{1/4}$ of half of each local sum. Replacing either half by its
complement within the current set reverses all discrepancies. The
sum of absolute multiplied discrepancies is at most $1/2$.
[One further choice](../ListEFL/SmallReserves.lean#L281) of which colours to
reverse controls every aggregate. The exponential estimate therefore
counts tests, independently of the number of colours.

## From weighted tests to legal trials

The [candidate lists](../ListEFL/SmallReserves.lean#L472) have already avoided
the receiver blocks. Their scores are normalised by $N$. Deduct a
quarter of the score on reservable receivers to get `ticket`. Let
$u$ be the centre deficit plus the number of source blocks outside
the frequent set. [The rate condition](../ListEFL/SmallReserves.lean#L743)
uses a common upper bound $r$ for individual tickets at this centre,
where $Nr\ge t|Y|$. If the total is at least $ru+10dq$ and $u\le q$,
[the count](../ListEFL/SmallReserves.lean#L803) survives reservation and
all forbidden sets of the sizes required by the exchange proof.
[Integer rounding](../ListEFL/SmallReserves.lean#L917) supplies the
gain, block length and load limit.

## Few centres

The [alternative count](../ListEFL/SmallReserves.lean#L1195) allows a
different set of candidates for each forbidden set. The gain need
not be proportional to $t$. The [reached set](../ListEFL/CentreCompletion.lean#L737)
stabilises at a step no later than $|Y|$. Take a reached centre
maximising the local candidate bound $q$. At the next step the
total is at most $|Y|q$, while the local growth bound gives at least
$aq$ with $a>|Y|$. This rules out a deficient centre.

[The reservation bound](../ListEFL/SmallReserves.lean#L1124) holds even when
no positions are reserved in advance. Each use of a given colour
requires a different centre. Thus at most $2|Y|$ vertices can be
affected for that colour. [FlowFewSurplus](../ListEFL/SmallReserves.lean#L1257)
supplies the exchange hypothesis in this regime.
