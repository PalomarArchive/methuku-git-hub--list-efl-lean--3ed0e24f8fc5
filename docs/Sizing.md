# Uniform parameters for the mixed case

[`mixed_uniform`](../ListEFL/MixedCompletion.lean#L879) gives this finite conclusion.
For every real $\varepsilon>0$ choose an integer $k$.
Let $n\ge k+1$, $t\ge1$, $N=tn$ and $\eta=1/(k+1)$.
Suppose a [reduced instance](../ListEFL/FiniteInstances.lean#L634) has at most $\eta nN$
missing graph copies. Let $A$ be a palette with $|A|\le(1-\varepsilon)N$.
Let each vertex $x$ have a set $V_x$ disjoint from $A$. For each
ordered pair $x\ne y$, put $U_{xy}=A\cup V_x\cup V_y$. Write $J_{xy}$
for the set of labelled graph copies joining $x$ and $y$. The remaining
hypothesis is

$$
\sum_{x\ne y}\left(
\sum_{i\in J_{xy}} |L_i\mathbin{\triangle}U_{xy}|
+ (t-|J_{xy}|)|U_{xy}| + t|V_x\cap V_y|
\right) \le \eta nN^2.
$$

Here $\triangle$ denotes symmetric difference. The conclusion is a proper
colouring from the given lists, including all higher edges. The [expanded
statement](../ListEFL/Supporting.lean) `mixed_case` spells out the reduction hypotheses
and the displayed cost. It quantifies over arbitrary finite types of rows
and colours. This proves the mixed alternative required for the sequence
argument, in which one can take the member at index $k$.

## Order of choice

1. Choose an integer $B\ge10^6$ with $\varepsilon B\ge1$. Use $D_0=B^6$
   for the [finite mixed theorem](Mixed.md). This only uses the private gap.
2. Given the positive accuracy parameter $Q$ from that theorem, take
   $K=10+Q$. Then $Q\le B^K$. Set
   $k=B^{500K}+32(12B^{20K})^3$. The second summand is the threshold in
   the [sampling estimate](../ListEFL/DeficitRepair.lean#L248).
3. For each $n\ge k+1$ and $t\ge1$, the [integer choices](../ListEFL/MixedCompletion.lean#L168)
   have the form $\lfloor t^a n^b/B^v\rfloor$. The common palette ceiling
   is $N-\lfloor N/B\rfloor$. The working lists have length
   $N-\lfloor t/B^{110K}\rfloor$.

The [comparison](../ListEFL/MixedCompletion.lean#L10) and [floor](../ListEFL/MixedCompletion.lean#L111)
lemmas control the products and sums after clearing denominators. A factor
of $B$ absorbs the numerical constants. For a lower bound on a rounded
quantity, the proof checks the unrounded quantity is at least one. For
a lower bound on its successor this check is unnecessary. In particular
the number of deletions can vanish at small multiplicity.

[Scales](../ListEFL/MixedCompletion.lean#L500) supplies the higher-edge and exceptional
star inequalities, including the real-valued savings bound.
[Limits](../ListEFL/MixedCompletion.lean#L776) checks the parameters for the last graph.
[Margins](../ListEFL/MixedCompletion.lean#L818) uses $k\ge B^{500K}$ to handle
missing edges and the initial sets and combines the numerical estimates.
[`mixed_parameters`](../ListEFL/MixedCompletion.lean#L879) discharges the full
quantified arithmetic hypothesis. The proof uses no dense design theorem.
