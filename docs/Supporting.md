# Supporting results

[ListEFL/Supporting.lean](../ListEFL/Supporting.lean) gives expanded statements
of 51 auxiliary theorems. Several record intermediate implications and make
their input assumptions explicit. All are included in the declaration audit.
The [main comparison](../Challenge.lean) covers the three final theorems.

All declaration names in the table are in the namespace `ListEFL`.

| Declaration | Statement |
| --- | --- |
| `equivalent_forms` | The abstract and the minimum-edge-size formulation are equivalent, including the uniform order threshold. |
| `linear_corollary` | Theorem 1.1 implies Faber's conjecture for sufficiently large orders. The bounded-codegree assertion is a hypothesis in this implication. |
| `bounded_degree_case` | For positive $n,t$ the list bound $tn$ holds if $\Delta(\Delta-1)\le t^2n$. This criterion needs no codegree hypothesis. |
| `large_edges_case` | Under the codegree bound the list bound holds when the minimum edge size is at least $r\ge2$ and $r(r-1)\ge n-1$. |
| `finite_case_reduction` | At each positive $n,t$ it suffices to handle exact lists with fewer colours than copies, more than $tn$ and at most $t\binom n2$ copies, all edges of size at least two, and a short edge violating the preceding size criterion. |
| `fractional_finish` | [List colouring with slack](Flow.md) in every vertex-colour load, for bounded rank and arbitrary multiplicity. |
| `fractional_alternative` | For finite exact lists, either near-uniform weights satisfy the prescribed load bounds or nonnegative vertex-colour prices and real row prices give a strict dual certificate. |
| `pair_sum_rounding` | For $m\ge4$ nonnegative coordinates, one binary or constant half-vector is within $6E/m$ in total absolute error, where $E$ sums the distances of unordered pair sums to $\{0,1\}$. This rounding multiplies the discrepancy against any binary position array by at most seven. |
| `future_exclusions` | The bound in Lemma 6.1 holds for all later exclusion sets from a single weighted test. |
| `parity_adjustment` | Finite conditions ensuring the exact vertex demands, even column sizes and at most $2q+1$ deletions per colour in Lemma 6.2. |
| `truncated_count` | The ordered pair count of Section 6.3.1 with the full contribution from the second family of edges. |
| `sharpness` | When every edge has at least two vertices, more than $k\lfloor n/2\rfloor$ copies preclude list chromatic index at most $k$. |
| `triangle_lattice` | Under local density, the degree equations and even supports give membership in the integer span of allowed triangles, for arbitrary multiplicities. |
| `colour_parallel` | Given a nonnegative integral decomposition, the labelled copies can be assigned colours with exactly the prescribed supports. |
| `permutation_avoidance` | The lopsided local lemma for a product of permutations, including the conditional probability estimate by transpositions. |
| `almost_common_graph` | A multigraph of multiplicity at most $t$ is colourable if an $N$-set has fewer than $N=tn$ omissions in total. |
| `mixed_candidates_graph` | A common set of $N-k$ colours with fewer than $N$ omissions suffices if each copy also has $k$ private candidates and the copies for each private candidate pairwise intersect. |
| `endpoint_quotas` | The Hall cut inequalities and equality of total capacity give the specified number of rows at each endpoint. |
| `reserved_cuts` | A balanced grid gives a reserved graph with simultaneous lower bounds on every cut. |
| `matching_on_support` | A perfect matching on a prescribed even support when every demanded vertex has enough available neighbours, counting lost copies. |
| `private_graph` | A proper list colouring from possibly overlapping endpoint palettes under the Hall inequalities and the permutation estimate in Lemma 10.2. |
| `mixed_local_graph` | The common supports are realised exactly and all remaining rows are coloured privately under a quantitative bound on the number of common colours. |
| `mixed_reduction` | The finite last graph of Lemma 10.2 reduces to a specified dense colouring hypothesis, written in full in the expanded statement. |
| `copy_bijections` | Bijections of groups to copies avoiding forbidden assignments and meeting all the specified incidence tolerances in Section 8.6. |
| `balanced_groups` | Simultaneous bounds on every group size and every vertex demand, without a cap on the number of groups. |
| `paired_transfers` | Pairing degree changes with explicit bounds per group and per vertex. |
| `prescribed_groups` | Selecting suitable groups on all pairs with the prescribed degrees under explicit numerical bounds. |
| `signed_triangles` | An integer coefficient matrix on permitted triangles with all the target sums. Negative entries are allowed. |
| `dense_case` | Uniform dense colouring for all positive multiplicities with the prescribed colour supports. |
| `immediate_requests` | Serving all requested incidences under explicit quotas per vertex and per colour. |
| `common_last_graph` | A colouring from the aggregate and local bounds after the exchanges, conditional on a specified dense colouring input. |
| `slot_injection` | Simultaneous omission bounds from an injection minimizing a sum of squares. |
| `private_gap_colouring` | An unconditional list colouring with the exact common incidences at every positive private gap, uniformly in the multiplicity. |
| `mixed_surplus` | The common and private capacity inequality survives the preliminary assignments. |
| `mixed_star_colouring` | Uniform actual list colouring from sums of omissions at each vertex and common colour, the supply and capacity hypotheses and the remaining size bounds. No pairwise bound on overlap is assumed. |
| `two_scale_selection` | Select exactly the required number of compatible items. The two families of tests affecting any one item can have different thresholds and sizes. |
| `mixed_from_candidates` | Colour the graph from a sufficient number of sparse candidates and the numerical hypotheses before the deficit is eliminated. The proof constructs both the deficit assignment and the private additions. |
| `matching_gap` | A matching of size $x$ on $n$ vertices with $e$ labelled rows of multiplicity at most $t$ satisfies $2e+tj^2\le 2tnx+4tx$ for all $j\le\min(x,n-2x)$. |
| `retired_colours` | Simultaneous matchings use disjoint sets of rows, avoid all previous uses and pay the prescribed cost for each colour. |
| `mixed_from_charges` | Construct the full colouring from the earlier lists, reference sets and numerical bounds. The proof chooses the matchings, makes the common supports even and derives the candidate count. |
| `mixed_original_lists` | Starting with the original graph lists and the sets of colours used earlier, choose the retired colours, private additions and inactive incidences and construct an actual list colouring that avoids every earlier use at either endpoint. |
| `star_cost_bound` | A fractional assignment obeying the entry cap and the cost bound (M6). |
| `star_assignment` | A distinct assignment at no greater cost than a fractional injection on the same lists. |
| `star_after_deletions` | Bounded cost assignment after the removal of previously used colours, with a separate loss allowance at each row. |
| `star_classification` | Either a private set with size, support and discrepancy bounds or an integral assignment of bounded cost for every permitted later deletion. |
| `off_diagonal_sums` | The sum of absolute size deviations is bounded by the sum of absolute pair errors on distinct endpoints. |
| `held_receivers` | Choose the prescribed number of receivers while controlling the cost on every exceptional centre and every eligible private set. |
| `higher_and_held` | An assignment of the higher edges and internal exceptional pairs that preserves completion on every held star for all permitted later centre uses. |
| `higher_charge_saving` | The higher-edge assignment with a support bound and a saving proportional to the number of missing graph copies. |
| `mixed_case` | Every reduced instance satisfying the mixed hypothesis is colourable, with one positive tolerance and order threshold for all multiplicities at each fixed private gap. |
| `common_case` | The common-palette case at all positive multiplicities for the reduced instances. |
