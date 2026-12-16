# Higher edges and the held stars

[Higher.with_held](../ListEFL/HigherEdges.lean#L577) and the expanded statement
`higher_and_held` give a finite theorem for Sections 9.2.1 and 9.2.2.
The higher rows are coloured first. The same colouring works for every
later permitted choice of the sets of colours already used at the centres.
The conclusion assigns all held rows, respecting parallel copies, the lists,
those centre uses and the higher colours at their receivers. The two types
of rows and their incidences are explicit. In an application the centre
uses must include the higher colours at the centres themselves.

## One order for higher edges and exceptional pairs

Let $J$ consist of edges of size at least three and graph edges within
the exceptional set $X$. Write $N\ge nt$ and suppose
$100t|X|\le N$. At every vertex outside $X$ assume that the sum of
$|B|-1$ over the incident rows of $J$ is at most $d$, with $1000d\le N$.
For $x=|B\cap X|$ and $y=|B\setminus X|$ give the row $B$ rank

$$
x+y-1+20\max(x-1,0).
$$

Process in nonincreasing rank. At a vertex in $X$ the sum of ranks is
at most $N+20t|X|$ by pair counting. At another vertex it is at most
$21d$. The sum of these bounds on $B$ is at most $3N/4$ times its rank.
Thus there are at most $3N/4$ earlier neighbours. See
[HigherOrder](../ListEFL/HeldStars.lean#L17) and
[HigherCount](../ListEFL/HeldStars.lean#L90).

An additional prohibition may depend on the set of earlier rows.
It may exclude up to $N/20$ colours on an arbitrary row. On a triple
meeting $X$ at most once it may exclude up to $51N/100$ if the exceptional
vertex, when present, has at most $N/4$ earlier incidences.
[HigherBudget](../ListEFL/HeldStars.lean#L164) bounds the combined losses by
$4N/5$. Stop using a colour once the sum of sizes of rows assigned
that colour reaches $h>0$. If $\sum_{B\in J}|B|\le gh$, there are at
most $g$ such colours at any step. For list length at least $m$ and
$5(q+g)+4N\le5m$, at least $q$ choices remain. The final size sum
per colour is at most $h+b$, where $b$ bounds the size of a row.
[HigherChoices](../ListEFL/HeldStars.lean#L440) also retains a witness for
the first selection in any nonempty subfamily, for use in counting
the triples which were subject to a prohibition.

## Simultaneous weighted tests

For test $j$, let $w_{jic}\ge0$ be the charge of assigning colour $c$
to row $i$. Assume $\sum_c w_{jic}\le r_i$. Given a partial assignment $f$,
put $D_j=\sum_i(qw_{ji,f(i)}-r_i)$ over the assigned rows.
[WeightStep](../ListEFL/HeldStars.lean#L290) bounds the change in
$\sum_j\max(D_j,0)^2$ by averaging over any $q$ admissible choices.
One choice increases this sum by at most $2q k r_i^2$, where $k$ is the
number of tests. [WeightGreedy](../ListEFL/HeldStars.lean#L353) gives total
cost at most $a$ simultaneously on every test whenever

$$
2\sum_i r_i\le qa,\qquad 8k\sum_i r_i^2\le qa^2 .
$$

This argument is deterministic. It uses only the sum of squares of
the size bounds, and it allows the admissible sets to change with every
earlier assignment.

## Reserving colours on the held stars

At a centre $x$ let $K_x$ be the held rows, $d_x=|K_x|$, with lists of
size $m$. The set $Z_x$ of previous centre uses satisfies
$|Z_x|+d_x\le m$. Let $F_x$ consist of colours absent from fewer than
$D$ lists there. Write $q_x=(m-|F_x|)_+$ and
$p_x=(d_x-|F_x\setminus Z_x|)_+$. On each row choose a set $P_i$ of
$q_x$ listed colours outside $F_x$. These tests precede the choice of
the earlier colouring.

For each receiver and colour count the number of rows at $x$ going to
that receiver which include the colour in $P_i$. Divide by $tq_x$,
taking zero if $tq_x=0$. The coefficients at a receiver sum to at most
one. [HeldWeights](../ListEFL/HigherEdges.lean#L334) and
[HeldTestSum](../ListEFL/HigherEdges.lean#L409) show that the preceding tests
with $r_i$ the number of receivers in a higher row give an upper bound
$t a q_x$ in (C5). This includes every centre and arbitrary multiplicity.

For centres with $q_x\le r$ reserve $p_x$ distinct rare colours on
distinct rows. Other centres receive no initial reservations. The order
of centres is **increasing** in $q_x$. When a reservation is needed,
$p_x+|Z_x\setminus F_x|\le q_x$. Each rare colour is listed at most
$d_x-D$ times. Every earlier centre reserved at most $q_x$ rows.
Consequently all earlier reservations together block at most
$t|Y|q_x$ trials, where $Y$ is the centre set. The lost rows cost at most
$r q_x$. With (C5) bounded by $u q_x$ it suffices that $r+u+t|Y|<D$.
See [HeldDemand](../ListEFL/HeldStars.lean#L518), [HeldTrial](../ListEFL/HeldStars.lean#L665),
[HeldReserve](../ListEFL/HeldStars.lean#L731) and [HeldFirst](../ListEFL/HigherEdges.lean#L82).

## Completion by Hall's theorem

Let $l$ bound the forbidden receiver set size, allowing $2t|Y|$ extra
entries. Let $w$ bound the number of affected rows at a centre for each
colour, allowing $2|Y|$ additional receivers per colour. Assume

$$
D+w+l+r\le d_x,\qquad 2ml+lD\le rD .
$$

A violating family of remaining rows would have to see all high
colours outside $Z_x$, since at most $l$ choices per row were lost at
receivers. For $q_x\le r$ there are enough high colours by the preceding
reservations. Otherwise no reservations were made. The union of the
available colours and $Z_x$ has size between $m-l$ and $m-1$. Its total
omissions over the original held lists are at most $2ml$. Thus at most
$2ml/D$ of its colours can fail the high occurrence test, which implies
$q_x\le r$, a contradiction. [HeldHall](../ListEFL/HeldStars.lean#L825) proves
Hall's condition. [HeldExtend](../ListEFL/HigherEdges.lean#L198) protects every
other star's reservations and earlier completed stars. The result
[HeldTogether](../ListEFL/HigherEdges.lean#L485) combines the two choices.

The estimates here have explicit hypotheses. The [earlier colouring](Earlier.md)
applies these results in the mixed case under numerical and palette
hypotheses. The [parameter proof](Sizing.md) gives uniform choices.
