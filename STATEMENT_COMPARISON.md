# Comparison of the main theorem with the manuscript

OpenAI Codex prepared this comparison for the authors. It covers the three
statements compared by [Comparator](comparator.json). The comparison with the
mathematical text has not received independent human review.

The mathematical source is *List Erdős–Faber–Lovász conjecture and its generalizations for bounded codegree*,
by Dong-yeap Kang, Abhishek Methuku, Aaditya Raghavan and Minh-Quan Vo.
The source file `main_list.tex` is distributed separately and has SHA-256
`4a3583b081413f4ccf7984b716edf214fef638a68827a6f6f21186a1e6490138`. The definitions occur in lines 40–42, Theorem 1.1
(`thm:main`) in lines 49–54, the reduction in lines 56–61 and Corollary 1.2
(`cor:linear`) in lines 63–65.

### Theorem 1.1

[Challenge.lean, lines 21–29](Challenge.lean#L21-L29) and
[Solution.lean, lines 20–28](Solution.lean#L20-L28) state `ListEFL.list_efl`.
The existential quantifier for `n₀` precedes the universal quantifiers for
`n` and `t`. In particular the choice of `t` can vary with `n`.
Both parameters are natural numbers, and the hypothesis `1 ≤ t` makes the
codegree bound positive.

| Manuscript | Lean representation |
| --- | --- |
| $n$ vertices | `Fin n`. A labelling of any $n$-element vertex set identifies it with this type. |
| A finite family of edges, counted with multiplicity | `s : Finset I` selects copies. The function `H : I → Finset (Fin n)` may have the same value at different indices. |
| $\Delta(\mathcal H)\le tn$ | For every vertex `x`, at most `t * n` selected indices have `x ∈ H i`. |
| $\Delta_2(\mathcal H)\le t$ | For all distinct `x` and `y`, at most `t` copies contain both. |
| Lists of size at least $tn$ | Each selected `i` satisfies `t * n ≤ (L i).card`. There is no restriction on the size of the union of the lists. |
| A proper list edge-colouring | `f : ↥s → C` picks one listed colour for each copy. Distinct indices with a common vertex must receive distinct colours. |

The first statement has no minimum edge size. Two copies of the empty edge
can share a colour. Two copies of the same nonempty edge must receive
different colours. Both index and colour types are in the first type
universe. The finite set of selected copies and the finite union of their
lists suffice to encode any finite instance. The proof establishes an
existence result without giving a numerical value of $n_0$.

[Exact.lean](verification/Exact.lean) separately states the uniform goal and
checks its definitional equality with
[`ListEFL.BoundedCodegree`](ListEFL/Statement.lean#L60-L61). It also checks
that the expanded solution supplies this goal.

### Reduction to edges of size at least two

[`ListEFL.list_efl_minimum_two`](Solution.lean#L31-L39) assumes that each
selected edge contains at least two vertices. The [degree estimate](ListEFL/Reduction.lean#L225)
then follows by summing codegrees. Conversely, after colouring the larger
edges, each singleton has at most $tn-1$ previously coloured neighbours.
An empty edge causes no conflict. The
[equivalence of the uniform assertions](ListEFL/Reduction.lean#L341)
uses a positive order threshold when extending the colouring.

### Corollary 1.2

[`ListEFL.list_efl_linear`](Solution.lean#L42-L50) assumes all edge sizes
are at least two and all intersections of distinct copies have size at
most one. The latter is [equivalent to codegree at most one](ListEFL/Reduction.lean#L279).
The [specialization](ListEFL/Reduction.lean#L357) uses $t=1$ and gives
lists of size at least $n$. The intersection condition already rules out
repeated copies of these edges.

The [proof guide](STATUS.md) explains how the proof obtains the three
conclusions, including the use of direct matching estimates and sparse
extension arguments. The original manuscript contains additional arguments
and citations whose full generality is outside this comparison.
