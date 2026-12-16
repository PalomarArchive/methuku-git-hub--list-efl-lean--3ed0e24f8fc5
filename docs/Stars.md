# The exceptional stars in Sections 10.2 and 10.3

The row type $I$ indexes edges with multiplicity. A private reference set
$R_i$ at a receiver may occur many times. The common palette is $G$.
All lists and the colour type are finite. In this part $m$ denotes the
number of rows. The Lean files use `Fintype.card I` for $m$.

## Prices for a fractional assignment

[StarOptimum](../ListEFL/StarClassification.lean#L13) scales each entry by $q$. A feasible
matrix $X$ has entries between zero and one, vanishes outside the list of
each row, has row sums $q$ and column sums at most $q$. The feasible set is
compact. Uniform row weights prove nonemptiness for list lengths at least
$m+q$. For doubled charges $w$ between zero and two, the scaled objective
$V=\sum_{i,c} X_{ic}w_{ic}$ is $2q$ times the cost of the original assignment.

The price proof is direct. A [direction](../ListEFL/StarClassification.lean#L93)
preserves the row sums and respects the active bounds on entries.
At an optimum, any such direction with nonpositive sums on saturated
columns has nonnegative objective. This follows by taking a sufficiently
small positive step simultaneously at all entries and columns.

For each colour $c$ allow this direction to add up to one unit in column
$c$. Call a natural number $p$ attainable there if the objective can drop
by at least $p$ per unit step. Zero is always attainable. At a column with
spare capacity only zero is possible. [Moving a unit](../ListEFL/StarClassification.lean#L571)
from a positive entry $ic$ to a listed entry $id$ below the cap transports
an attainable $p$ at $c$ to $\max(0,p+w_{ic}-w_{id})$ at $d$.

When each row has more than $m+q$ listed entries, it contains one with
both entry and column slack. Summing column loads and $q$ times that row
proves this directly. Consequently every attainable $p$ is at most two.
[StarPrices](../ListEFL/StarClassification.lean#L655) takes $b_c$ to be the greatest
attainable price and $a_i$ the greatest $b_c+w_{ic}$ used on row $i$.
Both lie in $\{0,1,2\}$. A positive $b_c$ forces column saturation.
The penalty $d_{ic}=(a_i-b_c-w_{ic})_+$ on a listed entry vanishes
unless the entry is at its cap. Set it to zero elsewhere.
[Summing the exact identities](../ListEFL/StarClassification.lean#L743) yields

$$
V + q\sum_c b_c+\sum_{i,c} d_{ic}=q\sum_i a_i .
$$

If all row prices are at most one then $V\le qm$. If one has price two,
its total penalty is at most $2q$. With list lengths at least $M'$ and
total doubled charges on each list at most $M$, its constraints imply
$\sum b_c\ge 2M'-M-2q$. This gives [equation (M6)](../ListEFL/StarClassification.lean#L835).

## Recovering the private set

Use length $M$ throughout. Give price one to $G$, two to $R_i\setminus G$
and zero to other colours. Take a nonnegative integer $r$ as the tolerance.
The assumptions of [StarReference](../ListEFL/StarClassification.lean#L898) are

$$
|G|+2|R_i|\le M,\quad |G|+4q\le M,\quad
M+|G|+4r+2q<2m,\quad 3q+2r\le m,\quad 0<q,\quad m+q<M.
$$

If $V\ge q(2m-M-2r)$ then there is a row of price two. Write $Z$ for
the colours of price two, $T$ for the rows of price two and $G_1$ for
the colours of $G$ of price one. [StarTop](../ListEFL/StarClassification.lean#L1002)
proves that every colour in $Z$ lies outside $G$ and occurs on at least
$q$ lists. All its mass is in $T$. Hence $|T|\ge |Z|$. Every listed entry
outside $Z\cup G_1\cup R_i$ on a row $i\in T$ incurs at least one unit
of penalty and has unit mass. In particular $|T|\ge q$.

Write $B=\sum b_c$ and $D=\sum d_{ic}$. Let $d$ be the least total
penalty of a row in $T$. The bounds $M\le B+d$ and $|T|d\le D$ together
with the cost identity give

$$
qm+|T|d\le q|T|+qd+2qr .
$$

Thus $m-|T|\le 2r$, so $|T|\ge3q$ and $d\le r$.
[StarBalance](../ListEFL/StarClassification.lean#L1092) also gives $B\le M+2r$
and $D\le 3qr$. Counting the listed entries on a row attaining $d$ gives
$M\le |G|+2|Z|+2r$ and $|G|+2|Z|\le M+6r$.
[StarError](../ListEFL/StarClassification.lean#L1190) proves

$$
\sum_i |L_i\triangle(G\cup Z\cup R_i)|\le 9rM .
$$

[Trimming](../ListEFL/StarClassification.lean#L1267) removes at most $3r+1$ colours
from $Z$. The resulting $P$ satisfies $0\le M-|G|-2|P|\le 2r+1$
and the discrepancy is at most $(12r+1)M$. Each retained colour still
occurs on at least $q$ lists. This estimate concerns the rows in the
cost calculation. Transfer to a larger receiver set is another step.

## Distinct colours after deletions

For unit row sums, [StarSupport](../ListEFL/StarClassification.lean#L179) appends a
block of rows and columns, with the transpose of the rectangular assignment
opposite the original block and the unused column capacities on a diagonal.
The resulting square matrix has all row and column sums one. Hall's
theorem on positive entries gives an injection on the original rows which
covers every saturated column. At a minimum the direction away from this
injection respects every active bound. [StarIntegral](../ListEFL/StarClassification.lean#L265)
deduces an injection costing at most the fractional value, for arbitrary
finite lists and nonnegative integer charges.

Suppose now that each list has length $M'>m+q$. After an assignment
is chosen, up to $k+h_i$ entries may be forbidden at row $i$.
Assume $k<q$ and $2(k+h_i)\le q$. Mix the assignment with the uniform
one in proportion $z\in[0,1]$. The sufficient condition for restoring
unit row sums is

$$
M'(qk+2\sum_i h_i)\le zq^2(M'-m).
$$

Indeed, after deletion, each rescaled entry $Y_{ic}$ obeys $qY_{ic}\le2$.
If $\ell_i$ was the deleted mass before rescaling then
$qY_{ic}=X^{\rm kept}_{ic}+\ell_iY_{ic}$. Retaining $k\sum_i Y_{ic}$ on
the left of the column estimate gives the displayed condition. The cost
increase in the scaled objective is at most $2z m q+2(mk+\sum_i h_i)$.
See [StarNormalize](../ListEFL/StarClassification.lean#L331),
[StarDeletion](../ListEFL/StarClassification.lean#L425), [StarMix](../ListEFL/StarClassification.lean#L496)
and [StarInjection](../ListEFL/StarClassification.lean#L1338).

The theorem `star_classification` proves the alternative with
recovery of $P$ or a cheap integral assignment for **every** permitted
later deletion. The [combined result](Reference.md) also
constructs the initial sets, selects the held receivers and returns the
reconstructed vertices. The [joint theorem](Held.md) colours higher edges
and held stars under explicit numerical conditions. The [earlier colouring](Earlier.md)
applies these results in the mixed case under numerical and palette
hypotheses. The [parameter proof](Sizing.md) gives uniform choices.
