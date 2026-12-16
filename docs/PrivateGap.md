# Common and private colours with a fixed private gap

The auxiliary theorem [`private_gap_colouring`](../ListEFL/Supporting.lean) gives a finite
form of Lemma 10.2. For every positive integer $d$ there is an integer $R>0$
that works for all multiplicities. The private palette size is within $F$ of
$k$, where $N\le dk$ and $RF\le N$. The proof below uses a cyclic colouring,
short alternating paths and the [private colouring argument](Mixed.md).
It is independent of the nonnegative triangle decomposition needed for
Theorem 8.2. The [earlier steps](Earlier.md) are treated separately.

## Hypotheses

The $m$ vertices form a set $V$. Each labelled row $i$ is a pair $H_i$,
and each pair has at most $t$ copies. The list $L_i$ may depend on the copy.
There are $g$ common colours, indexed by a set $B$ and embedded into the
actual colours by an injection. The demand set $D(v)\subseteq B$ specifies
which common colours should occur at $v$. Write $D_c=\{v:c\in D(v)\}$.
The private set $P_v$ is disjoint from the common colours.

[`LastGraph.Conditions`](../ListEFL/PrivateGap.lean#L68) requires $1\le t\le F$,
$tm\le N\le tm+F$, $g+2k\le N\le g+2k+F$ and the following local bounds.

* Each degree is at least $t(m-1)-F$. Each $D_c$ has even size and omits at
  most $F/t$ vertices. Each vertex lacks at most $F$ common demands.
* Each private colour has at most $F/t$ owners. Two endpoints of a row
  share at most $F$ private colours. Pairs without rows need no such bound.
* At most $F$ common colours and at most $F$ private colours from either
  endpoint are missing on a row. Each demanded common colour and each
  private colour at a vertex is missing on at most $F$ incident lists.
* Twice the number of rows is at most $\sum_v(|D(v)|+2|P_v|)$.

In the notation of the manuscript $M=g+2k$. Rounding an error bound up
to at least $t$ costs a fraction at most $1/n$ of $N=tn$. One can take
$d$ to be any positive integer with $1/d\le\kappa$. The proof supplies
its own tolerance for each $d$.

## Slots and reserved rows

Choose $r=16d$, $l=\lfloor m/r^2\rfloor+1$ and inject $V$ into the group
$G=\mathbb Z_r\times\mathbb Z_r\times\mathbb Z_l$. Write $\pi$ for the
injection. For each pair, number its copies distinctly from $1$ to $t$.
A slot is a copy number and a group element. Give the row $xy$ the slot
containing its number and $\pi(x)+\pi(y)$. Incident rows have distinct slots
by cancellation. Reserve every slot whose first or second group coordinate
is zero. There are at most $2rlt$ reserved slots.

Each cell specified by the first two coordinates contains at least
$l-(r^2l-m)$ actual vertices. This gives the two properties proved in
[SlotFrame](../ListEFL/BalancedSlots.lean#L383).

1. For any $x,y$, choose the cell with coordinates $-\pi_1(x),-\pi_2(y)$.
   Every copy of $xz$ and $yz$ is reserved for each $z$ in this cell.
2. For a slot with group sum $s$, use the cell with coordinates
   $-\pi_1(x),s_2+\pi_2(y)$. If $zu$ has sum $s$, then all copies of $xz$
   and $yu$ are reserved. The middle row $zu$ can therefore be replaced by
   the two outer rows, provided both are available.

These statements only specify where existing copies lie. The degree and
list hypotheses will pay for the unavailable pairs.

## Assigning common colours to slots

For colour $c$ and slot $y$, take all rows of $y$ listing $c$ with both
endpoints in $D_c$. They form a matching. Let $U(c,y)$ consist of the
vertices of $D_c$ it misses. For each fixed $v,c$, the number of slots
with $v\in U(c,y)$ is at most $E=tr^2+5F$. Indeed, the difference between
the number of slots and the degree is at most $tr^2+3F$, at most $F$ rows
miss $c$, and at most $F$ lead outside $D_c$. Counting over $v$ bounds the
number of slots with more than $j$ holes by $mE/(j+1)$. See
[OpenSlots](../ListEFL/BalancedSlots.lean#L184).

Let $A_c$ be the nonreserved slots with at most $j$ holes for $c$.
The parameters give $|A_c|\ge g+k$. Hall's theorem gives an injection
$f$ assigning to each $c$ a slot in $A_c$. For each vertex $v$ let
$n_v$ count the assigned matchings that miss $v$ despite demanding it.
Choose the injection minimizing $\sum_v q_v^2$, where
$q_v=\max(n_v-K,0)$. Each colour has at least $k$ unused alternatives.
Replacing its slot by one of them decreases the cost by at least
$\sum_{v\in U(c,f(c))} q_v-\sum_{v\in U(c,y)}(2q_v+1)$.
Summing the inequalities from minimality gives

$$
kK\sum_v q_v\ \le\ k\sum_v n_v q_v
\ \le\ gE\left(2\sum_v q_v+m\right).
$$

If $4gE\le kK$ and $2gEm\le kK^2$, this gives $\sum_v q_v\le K$,
so every $n_v\le2K$. This deterministic estimate
[`slot_injection`](../ListEFL/BalancedSlots.lean#L128) works even if the number of
colours is arbitrarily large compared with the order.

## Repair and extension

For each colour the number of holes is even. Take two holes $x,y$ of the
same colour $c$. Look in the second cell described above for an original
middle row $zu$ still assigned to $c$. Use fresh reserved rows $xz,yu$
both listing $c$ and release $zu$. Require the current degree in spent
reserved rows to be at most $b$ at each helper $z,u$.

Each repair fills two holes, spends two reserved rows and preserves the
matching conditions. The cumulative number of spent rows is at most $2mK$.
At most $a$ vertices exceed degree $b$ when $4mK\le (b+1)a$. At every
vertex, the degree spent plus the remaining number of holes is at most
$b+1+2K$. For each colour the number of spent rows plus the number of
holes is at most $j$. See [SlotState](../ListEFL/BalancedSlots.lean#L461) and
[SlotStep](../ListEFL/BalancedSlots.lean#L623).

In units of $t$ copies per excluded vertex, at most
$B_0=ta+3F+(b+1+2K)+F$ positions are excluded at a hole by the helper
quota, missing rows, used rows and missing list entries. For the other
hole discard both ends of every matched row meeting its excluded set.
Excluding vertices outside $D_c$, holes and ends of already inserted rows
costs at most $F+2tj$ more. A cell of size $X$ suffices if
$3B_0+F+2tj<tX$. [SlotPath](../ListEFL/BalancedSlots.lean#L815) proves this
estimate and terminates the recursion by the sum of the numbers of holes.

The first cell still supplies enough common neighbours in the unused
reserve. [SlotEnd](../ListEFL/BalancedSlots.lean#L901) proves every cut has at
least $24F$ times the size of the smaller side in remaining copies. With
the given surplus, the [orientation and private colouring](Mixed.md)
now finish the entire graph.

[SlotColour](../ListEFL/PrivateGap.lean#L180) states the simultaneous
inequalities. [SlotBounds](../ListEFL/PrivateGap.lean#L260) and
[PrivateGap](../ListEFL/PrivateGap.lean#L366) prove them with
$A=128r^2$, $Q=16A^2$, $x=\lfloor m/Q\rfloor$,
$j=a=16Ax$, $K=tx$, $b=tj$, $X=64j$ and
$R=16Q^2d(r^2+5)+64d+2Q+2$.
The constants serve only to make all the inequalities simultaneous.
The auxiliary statement in [Supporting.lean](../ListEFL/Supporting.lean) explicitly
lists the graph and palette hypotheses without any auxiliary costs.
