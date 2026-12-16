# From aggregate discrepancies to the last colouring

[`mixed_star_colouring`](../ListEFL/Supporting.lean) proves a finite statement from the
second part of Section 10.6. It begins **after** the private additions have
been handled. [`Trim.from_stars`](../ListEFL/MixedTotals.lean#L1052) is its proof. The
statement is unconditional under its graph hypotheses. It still takes
information about each vertex and colour that is absent from the single
global sum in Theorem 5.1.

## What is required

Use the [notation of Lemma 10.2](PrivateGap.md), with common index set
$B$, private sets $P_v$, demands $D(v)$ and common-colour embedding $e$.
Here $N$ is the reference size and $F$ an error in units of colours.
Fix a positive integer $d$. The theorem gives $Q>0$ independent of the
multiplicity. We require $QF\le N$.

[`Trim.Initial`](../ListEFL/MixedTotals.lean#L232) retains the size, degree,
ownership, disjointness, parity and surplus conditions. In particular
$N\le dk$. For a row $i=uv$ let
$T_i=e(B)\cup P_u\cup P_v$ be its reference palette. Write $L_i$ for
the actual list available after earlier choices. The additional hypotheses are

$$
|L_i|\ge N-F,\qquad
\sum_{i\ni v}|T_i\setminus L_i|\le FN,\qquad
2t|\{i:e(c)\notin L_i\}|\le FN
$$

for every row, every vertex and every common colour respectively.
Each colour of $P_v\cup e(D(v))$ must occur on at least $N/d$ lists through
$v$. A single row may omit many reference colours and its endpoints may
share many private colours. The conclusion gives a proper assignment from
the actual lists. The stated conclusion only requires list membership and properness.
The proof uses the exact-demand conclusion of Lemma 10.2 on the last graph.

## Counting the requests and marked rows

For each row count

$$
w_i=|B|+|P_u|+|P_v|-|L_i\cap T_i|
    =|T_i\setminus L_i|+|P_u\cap P_v|.
$$

[Shared](../ListEFL/MixedTotals.lean#L1052) proves the identity and sums the second
term over a star. For a fixed private colour at $v$ the other endpoint
has at most $F/t$ choices, each supporting at most $t$ copies. Thus the
sum of overlaps is at most $F|P_v|$. Increasing the error to $2F$ pays
for both terms.

Use a larger threshold $w$. Request the colours from $P_v\cup e(D(v))$
missing on more than $w$ lists through $v$. Mark the rows with $w_i>w$.
The sum of the $w_i$ through $v$ bounds $w+1$ times each of the two
counts. For a common colour, twice the number of lists omitting it bounds
$w+1$ times its number of requests. For a private colour, use its owner
bound. See [ClaimCounts](../ListEFL/MixedTotals.lean#L535) and
[MarkWeight](../ListEFL/MixedTotals.lean#L607).

## Colouring and accounting

[Claim](../ListEFL/MixedTotals.lean#L336) uses one greedy procedure for both kinds
of request. A common colour is allowed only at demanded vertices. For
private colours the row filter forbids using a name private at both
ends. This filter costs at most $F$ copies per name at the source by
the owner bound. [Serve](../ListEFL/MixedPreparation.lean#L132) tracks the number of
assignments, the load at each vertex and the number of uses of each name.

For each still unassigned marked row use the identity
$|L_i|+w_i=|B|+|P_u|+|P_v|+|L_i\setminus T_i|$. The row has enough
choices outside its reference palette after occupied and saturated
colours are excluded. [Mark](../ListEFL/MixedTotals.lean#L429) preserves all
requests already served.

Let $R$ be the preliminary assignments, and delete the colours used at
a vertex from its private set and common demands. [Surplus](../ListEFL/MixedTotals.lean#L76)
shows that twice the number of deleted private incidences plus the number
of deleted common incidences is at most $2|R|$. Hence the surplus cannot
decrease. Every use of a common colour deletes exactly two of its
incidences. In particular, each residual support stays even.

For every remaining row, [TrimLists](../ListEFL/MixedTotals.lean#L151) removes
only entries in conflict with earlier assignments. An incidence still
demanded loses at most $2t$ times the number of assignments of that
colour. [TrimConditions](../ListEFL/MixedTotals.lean#L232) verifies every
hypothesis for the [private-gap colouring](PrivateGap.md). The original
and residual assignments are joined in [FromTotals](../ListEFL/MixedTotals.lean#L856).

[TrimScale](../ListEFL/MixedTotals.lean#L790) and [Aggregate](../ListEFL/MixedTotals.lean#L716)
give explicit tolerances. For the reciprocal tolerance $r$ of the
private-gap theorem one can take $p=32+6d+3r$ and $Q=32p^6$. With $m$
vertices, put $X=\lfloor m/p^5\rfloor$, $Y=tX$ and $w=p^4Y$.
All comparisons are proved with integer arithmetic.

## Application to the mixed case

[TotalsStage](../ListEFL/MixedTotals.lean#L995) reduces mixed completion
to the earlier assignment, availability and aggregate discrepancies.
[The mixed construction](Mixed.md) and [parameter proof](Sizing.md)
complete the argument from the mixed hypothesis.
