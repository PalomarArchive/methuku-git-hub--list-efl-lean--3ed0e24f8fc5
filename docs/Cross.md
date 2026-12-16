# Colouring the two parts of a complete graph

## Residual bipartite graphs

[Grid.complete](../ListEFL/BipartiteExtension.lean#L933) is unconditional.
The underlying graph is a complete bipartite graph with two parts of
even size $n$. The palette has $n$ colours. We want to colour only a
subset $E$ of the edges. At a vertex $v$ the required set $D(v)$ has
size equal to its degree in $E$, and each colour is required equally
often on the two sides. At most $u$ vertices omit any fixed colour.
At most $w$ colours are missing from any demand or list. For every
vertex and every colour it requires, at most $w$ incident edges in
$E$ forbid that colour. Put $d=2000(T+1)$ where $T$ is the threshold
from [Latin.extension](Latin.md), and $K=4d^2$. If $K\le n$ and
$K(u+2w)\le n$, a proper colouring exists from the given lists meeting
all demands.

First, the edges outside $E$ receive temporary colours with bounded
multiplicities. The unused colours give an auxiliary system of demands.
[Weave.Twin.agreement](../ListEFL/LatinPreparation.lean#L296) reconciles the
two systems by partial colourings of the same set of edges.
Two discrepancies of the same sign for a colour can be paired across
the parts. Two of opposite signs can be paired in the same part.
[WeaveTwin](../ListEFL/LatinPreparation.lean#L102) proves that an appropriate partner
always exists. Paths of length three and two respectively implement
these choices. The proof uses the potential and termination argument
of [Weave](Dense.md).

[Grid.extend](../ListEFL/BipartiteExtension.lean#L583) translates the auxiliary
precolouring and the forbidden lists into a Latin square problem and
translates the solution back. [Grid.fill](../ListEFL/BipartiteExtension.lean#L839)
recovers the required assignment on $E$.

## Internal matchings

[Round.arrange](../ListEFL/RoundRobin.lean#L370) chooses an initial
one-factorisation of an even complete graph. Its construction uses
a cyclic group of odd order and an extra vertex. Each vertex has a
different partner for each colour. Relabelling the vertices and colours
keeps potential conflicts sparse both per vertex and per colour.
[Relabel.pair_count](../ListEFL/RoundRobin.lean#L68) is the switching
inequality for a random relabelling of a fixed perfect matching.
One transposition changes the status of at most four vertices.

[Repair.repair](../ListEFL/CompleteMatchings.lean#L300) repairs one matching at a time,
given the bounds in [Supplies](../ListEFL/CompleteMatchings.lean#L11). If two exposed
vertices are in the same part, one matching edge in the other part is
replaced by two edges between the parts. If they are in different parts,
a preliminary replacement moves one exposed vertex to the other part.
Every new edge belongs to the allowed set. Its endpoints are either
among the initially exposed vertices or outside a prescribed set of
heavily used vertices. The conclusion includes upper bounds on the
numbers of edges removed and inserted.

The [complete graph proof](Complete.md) combines these results.
