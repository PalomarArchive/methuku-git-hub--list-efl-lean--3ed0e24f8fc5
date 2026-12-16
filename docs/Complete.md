# Sparse extension on the complete graph

[Repair.extension](../ListEFL/RepairComplete.lean#L932) proves
[Layer.Extension](../ListEFL/LayerConstruction.lean#L11). Let $G=K_{2n}$ with $n$ even
and palette size $2n-1$. Give a partial proper edge colouring and forbid
colours on the uncoloured edges. At most $k$ prescribed edges meet any
one vertex, and at most $k$ use any one colour. At most $k$ colours are
forbidden on an edge, and each colour is forbidden on at most $k$ edges
through any one vertex. The proof gives an extension when
$2n\ge 10^{802}\max(1,k)$. This is a sufficient bound chosen to simplify
the estimates. No optimisation of the exponent is intended.

## Balancing the prescribed colours

Partition the vertices into two equal parts. For each prescribed edge
$xy$ of colour $c$, add a fresh edge $x'y'$ of colour $c$ with $x'$ in
the opposite part from $x$ and $y'$ in the opposite part from $y$.
[RepairAvailable](../ListEFL/RepairComplete.lean#L11) excludes vertices that
have already seen $c$ and those with too many assigned edges. After
choosing $x'$, the previously assigned edges and the edges forbidding
$c$ there exclude few choices for $y'$.
[Repair.balance](../ListEFL/RepairComplete.lean#L97) proves that after this
process each colour appears at the same number of vertices on both sides.
Every added edge respects its list.

## Completing the first palette

Split the palette into sets of $n-1$ and $n$ colours. For each part,
[RepairRoster](../ListEFL/CompleteHoles.lean#L571) supplies a decomposition of
the internal complete graph into perfect matchings indexed by the first
palette. It uses [the simultaneous bounds](Cross.md) on the number of
conflicts. Remove positions that are already prescribed, have a forbidden
colour, or would repeat a prescribed colour at an endpoint. The remaining
matchings are disjoint as sets of edges. [RepairBase](../ListEFL/CompleteHoles.lean#L725)
bounds the number of missing positions per colour and vertex.

For each colour in turn, its remaining internal matching together with
its prescribed edges leaves an even number of exposed vertices.
[Repair.repair](../ListEFL/CompleteMatchings.lean#L300) covers them. An edge between
parts used in a repair has to be fresh and allowed. A vertex with a high
current degree between parts can only be used if it is exposed for the
current colour. [RepairCharge](../ListEFL/CompleteHoles.lean#L298) bounds the
additional uses by the number of initial gaps at that vertex.
[Repair.start_and_repair](../ListEFL/CompleteHoles.lean#L725) completes every
colour in the first palette.

## Filling the remaining positions

Each colour in the first palette is now a perfect matching. Each colour
in the second still meets equally many vertices on the two sides.
Counting incidences in each part shows that the numbers of blank
internal edges agree. [RepairHoles](../ListEFL/RepairComplete.lean#L237) proves
this identity. Choose one such edge in each part and give both the same
permitted colour from the second palette. The choice excludes colours
used at any of the four endpoints and colours used too frequently.
[Interior.finish](../ListEFL/RepairComplete.lean#L555) repeats this operation until
every uncoloured edge lies between the two parts.

[RepairPhysical](../ListEFL/RepairComplete.lean#L737) restricts to the edges
between parts and the second palette. Unused colours at each vertex are
its exact demands. [Grid.complete](../ListEFL/BipartiteExtension.lean#L933)
fills this residual graph, and the colouring is transferred to the
original edge indices. [RepairAssemble](../ListEFL/RepairComplete.lean#L832)
combines the stages. [RepairSizes](../ListEFL/RepairComplete.lean#L884) checks
their numerical hypotheses.

## Consequences for the main theorem

[Repair.designs](../ListEFL/RepairComplete.lean#L932) applies the
[reduction to sparse extension](Dense.md#reduction-to-precolouring-extension).
The auxiliary statements `dense_case` and `common_case` in
[Supporting.lean](../ListEFL/Supporting.lean) contain no design hypothesis.
The theorem `Repair.final_iff` proves

```lean
BoundedCodegree ↔ FractionalCompletion
```

The implication from fractional completion to the main bound uses both
structured cases. The converse follows because the main bound would
colour all sufficiently late terms of a sequence of fractional instances.
[Division.fractional](../ListEFL/FlowAlternative.lean#L814) proves the fractional case.
