# Earlier colouring in Section 10.3

The theorem [Earlier.finish](../ListEFL/EarlyAssignment.lean#L1061) works on the
original labelled instance. Its inputs are the working lists $L$ of
length $M$, the sets $Y\subseteq X\subseteq A$ of vertices, the held
receivers, and the original and revised palettes. It assumes three sets
of bounds, [Split](../ListEFL/EarlyAssignment.lean#L189), [Budget](../ListEFL/EarlyAssignment.lean#L427)
and [Costs](../ListEFL/EarlyAssignment.lean#L366), and two inequalities for
absorbing the error terms. It supplies a proper partial colouring,
controls every previous use and proves a total charge inequality.
This is an intermediate result in the mixed case.

Here $U$ is the complement of $X$, $U_0$ the complement of $A$, and
$H=A\setminus X$. Write $F=X\setminus Y$. Let $b\ge2$ be the cutoff
for the first removal. Among the edges of size at most $b$, the only
[remaining rows](../ListEFL/EarlyAssignment.lean#L726) are pairs contained
in $U$. There are $m_G$ such rows, counted with multiplicity.

## Higher edges and the saving in (M9)

For a colour $c$ used at a vertex of $U$ the doubled charge is one
on the revised common set $G'$, two on $R'_v\setminus G'$ and zero
otherwise. Let $J$ contain the higher edges up to the cutoff and the
internal pairs of $X$. Apply the [ordering theorem](Held.md) to $J$.
For a triple entirely outside $X$, [HigherCharge](../ListEFL/HigherEdges.lean#L648)
forbids the common intersection of the three private sets. For a
triple with one vertex $x$ in $X$, forbid the common private intersection
of its two other vertices while at most $N/4$ earlier rows of $J$
contain $x$. The size bound $100|R'_v|\le51N$ suffices.

For $i\in J$ put $x_i=|i\cap X|$, $y_i=|i\setminus X|$, let $z_i$ be
the sum of its doubled charges and write $p_i=|i|(|i|-1)$,
$u_i=y_i(|i|-1)$. Call a row late if $x_i=1$, $y_i=2$ and $z_i>2$.
All other rows with $x_i=1$ form the early class. The names describe
accounting classes. A low-cost triple may occur anywhere in the order.
The [single-row bound](../ListEFL/HigherEdges.lean#L729) is

$$
p_i+20z_i+24\,\mathbf 1_{\rm early}
\le20u_i+10 x_i(x_i-1)+6\,\mathbf 1_{\rm late}.
$$

At a vertex of $X$ with a late triple, [the first such triple](../ListEFL/HigherEdges.lean#L816)
must have more than $N/4$ predecessors there. At most $t|X|$ meet
another exceptional vertex. Thus more than $N/5$ early rows occur
there. Pair capacity bounds the number of late triples at that vertex
by $N/2$. Counting over $X$ gives at most four late rows per early
row, since each belongs to just one exceptional vertex. Only
predecessors in $J$ enter this argument.

Summing the inequality and [adding all other rows](../ListEFL/HigherEdges.lean#L1099)
accounts for arbitrarily large removed edges at zero cost.
Use $2u_i+x_i(x_i-1)=p_i+y_i(y_i-1)$, together with the pair
capacities on $U$, on $X$ and from $U$ to all other vertices.
If $D$ is the number of missing two-edge copies and $s=|X|$,
[Higher.missing_bound](../ListEFL/HigherEdges.lean#L1170) gives

$$
20\sum_{i\in J}z_i+20\sum_{\text{graph rows }i} y_i +2D
\le20|U|t(n-1)+11s(s-1)t.
$$

The expanded statement `higher_charge_saving` also constructs
the assignment of $J$ and bounds the support of each colour.

## Crossing stars and (M10)

First [extend the assignment](../ListEFL/EarlyAssignment.lean#L189) greedily
on the pairs from $X$ to $H$. This does not affect any held receiver.
On the stars from $Y$ to $U_0$ use [the cheap alternative](Stars.md)
on the nonheld rows. The loss bound includes the already used colours
and the palette changes. The held assignments follow from the tests
prescribed before these choices. The [splice](../ListEFL/ReferenceSets.lean#L292)
preserves properness because the two receiver sets are disjoint and
the held assignment avoids the nonheld colours at the centre.

Next process the stars from $F$ to $U_0$, avoiding all earlier uses.
For these stars the proof uses a simpler consequence of (M6).
The construction of $A$ bounds the degree deficit at every receiver
in $U_0$ by $a$. If there are $m$ rows and at most $k$ forbidden
colours per row, apply (M6) with unit entry cap directly to the lists
after deletion. Under $m+k+1<M$ this gives an injection with doubled
cost at most $\max(m,2m-M+2k+2)$. [Cross.ordinary](../ListEFL/ReferenceSets.lean#L78)
proves the estimate. [Cross.together](../ListEFL/ReferenceSets.lean#L380)
combines the assignments. With $e$ the excess allowed at each
centre of $F$ and $r$ the saving parameter at each centre of $Y$,
the cost is at most $m+e$ on a star of $F$ and strictly less than
$2m-M-r$ on a star of $Y$, here counting all its rows to $U_0$.

## Combining the charges

Let $T_v$ be the set of colours used on already coloured rows at
$v\in U$, excluding the oversized rows. The [combined assignment](../ListEFL/EarlyAssignment.lean#L628)
counts each member of $T_v$ once. If $h$ is the higher-edge support
threshold then [the support bound](../ListEFL/EarlyAssignment.lean#L1061) is
$|\{v\in U:c\in T_v\}|\le h+b+s$. Also $|T_v|$ is at most the number
of higher edges at $v$ plus $st$.

Let $w_v(c)$ denote the doubled charge. Under the explicit margins
$2(31|A|t+20e)\le d$ and $31|A|t\le10r$, where $d$ is the graph
deficit threshold, [Earlier.total](../ListEFL/EarlyAssignment.lean#L869) yields

$$
20\sum_{v\in U}\sum_{c\in T_v}w_v(c)+40m_G+D+10|Y|r
\le20|U|t(n-1).
$$

This uses $d|F|\le2D$ from the sum of the local deficits. The
[combined theorem](Mixed.md) supplies these hypotheses and completes
the colouring under numerical conditions.
