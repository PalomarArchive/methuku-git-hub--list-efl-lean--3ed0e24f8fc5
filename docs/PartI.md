# Quantitative form of Theorem 5.1 for the reduced instances

This note follows the [Lean proof](../ListEFL/StructuralAlternative.lean#L166). It explains
how to obtain the three structural alternatives after the finite
reduction. The integral colouring step is separate. Section 5 of the paper gives the original structural argument.

## Statement and conventions

Let $n\ge4$, $t\ge1$ and $N=tn$. Work with a reduced
[instance](../ListEFL/FiniteInstances.lean#L634). Every edge has at least two vertices,
pair codegrees are at most $t$, and every copy has its own list of
exactly $N$ colours from a finite palette. The finite reduction also
gives a bound on the numbers of copies and colours and a short edge.
The only use of the lower bound on the number of copies in choosing
a reference palette is that an $N$-set exists.

For each pair of distinct vertices place the copies of that two-edge
in $t$ positions. Fill unused positions with empty lists. Write $L_{xyj}$
for the resulting lists, with $L_{xyj}=L_{yxj}$. The sums below are over
**ordered** pairs $x\ne y$ and all $t$ positions, including vacancies.
Let $R_x$ be the minimum sum of symmetric differences from an $N$-set on
the positions at $x$, divided by $N^2$. Then $0\le R_x\le2$.

Fix $0<\kappa<1/10$ and positive $\tau,\varepsilon,\eta$ with
$9\kappa\le\eta$ and $5600\tau+2\varepsilon\le\eta$.
The [finite alternative](../ListEFL/StructuralAlternative.lean#L103) gives at least one of
the following outcomes.

1. **Common.** Some $N$-set $T$ satisfies
   $\sum_{x\ne y,j}|L_{xyj}\triangle T|\le\eta nN^2$.
2. **Mixed.** There are at most $2800\tau nN$ missing unordered positions.
   There is a set $A$ of at most $(1-\varepsilon)N$ common colours
   and sets $V_x$ disjoint from $A$ such that
   $\sum_{x\ne y,j}(|L_{xyj}\triangle(A\cup V_x\cup V_y)|+|V_x\cap V_y|)
   \le2800\tau nN^2$.
3. **Fractional.** At least $\kappa n$ vertices have $R_x\ge\kappa$,
   and the weights in (5.3) exist with $\delta_0=\kappa/100$ and
   $\gamma=\delta_0\tau$.

The common cost is exactly twice the sum on real graph copies plus
$2N D_{\rm miss}$. In the mixed cost, the overlap on each unordered pair
is counted $2t$ times, even if some positions are vacant. Discarding
the vacant-list distances and dividing by two recovers the error
required in the paper. See [commonCost_split](../ListEFL/PairRounding.lean#L759) and
[templateCost_split](../ListEFL/StructuralAlternative.lean#L246).

## Low variation

If fewer than $\kappa n$ vertices have $R_x\ge\kappa$, then
$\sum_xR_x<3\kappa n$. Choose an optimal palette $C_x$ at each vertex.
Going through the list on each position and using the triangle inequality gives

$$
t\sum_{x,y}|C_x\triangle C_y|\le 2N^2\sum_xR_x.
$$

Choose $w$ minimizing the sum of distances to all other palettes.
Switching all centres to $C_w$ costs at most
$N\sum_x |C_w\triangle C_x|\le 2N^2\sum_xR_x$ in addition to the
original cost. Hence the common cost is at most $3N^2\sum_xR_x$,
as proved in [LowVariation](../ListEFL/StructuralAlternative.lean#L11).

## Dual prices and averaging

Otherwise the high-variation condition holds. Separate the load bounds
and the zero-sum constraints for deviations from uniform weights together.
The dual row multipliers serve as real row centres. If the fractional
outcome fails, [Certificate](../ListEFL/PriceEstimates.lean#L106) gives normalized
prices $z_{xc}\ge0$. Put $b_{xc}=N^2z_{xc}$ and $q_x=N\sum_c z_{xc}$.
Then $\sum_x q_xR_x=n$. Define

$$
E_{xyj}=\sum_c|b_{xc}+b_{yc}-(q_x+q_y)\mathbf 1_{c\in L_{xyj}}|,
\quad E_x=\sum_{y\ne x,j}E_{xyj},\quad S=\sum_x E_x.
$$

The [total error estimate](../ListEFL/PriceEstimates.lean#L753) gives $S<8\tau nN^2$.
For $g(x,y)=\min(q_x,|q_x-q_y|)$, [the comparison](../ListEFL/PriceEstimates.lean#L645)
gives the following form of (5.4) for every position.

$$
g(x,y)N^2R_x\le2(E_x+E_y+NE_{xyj}).
$$

For a real reference list $T=L_{xyj}$, consider lists $B$ and $B'$
at the same third vertex, on the $x$ and $y$ sides respectively.
For $c\in B\setminus T$, the two target prices differ in absolute value
by at least $g(x,y)$, whether or not $c\in B'$. The third vertex's price
cancels. The reference error controls $b_{xc}+b_{yc}$. Sum over these
colours and use $|B\triangle T|=2|B\setminus T|$ for a real $B$.
A vacant $B$ already pays its endpoint prices. Parallel positions compare
directly with the reference. Minimizing gives the displayed inequality.
For a vacant reference its error $N(q_x+q_y)$ suffices since $R_x\le2$.

Average over the $t$ positions and sum over $y$. This gives

$$
N^2R_x\sum_y g(x,y)\le4nE_x+2S,
\qquad \sum_x R_x\sum_y g(x,y)<48\tau n^2.
$$

Since $\sum_x(q_xR_x-1/2)=n/2$, some $w$ satisfies
$R_w\sum_y g(w,y)<96n\tau(q_wR_w-1/2)$. Thus $Q=q_w\ge1/4$
and $\sum_y g(w,y)<96n\tau Q$. This is the
[anchor selection](../ListEFL/PairRounding.lean#L15).

Let $h_y$ count the vacancies at $y$. Since $h_y\le N$ and
$Q\le q_y+g(w,y)$, we have $NQh_y\le E_y+N^2g(w,y)$.
Sum this inequality using $\sum_y h_y=2D_{\rm miss}$ to get
[$D_{\rm miss}<64\tau nN$](../ListEFL/PairRounding.lean#L110).

## Keeping all vertices

Set $X_{xc}=b_{xc}/(2Q)$ for $q_x\le2Q$ and set $X_{xc}=0$ otherwise.
Each vector has mass at most $N$. Write $d_{xyj}$ for the sum over
colours of $|X_{xc}+X_{yc}-\mathbf 1_{c\in L_{xyj}}|$.
Then

$$
2Qd_{xyj}\le E_{xyj}+4N(g(w,x)+g(w,y)).
$$

When neither vector is discarded, use $g(w,x)=|Q-q_x|$ and the
analogous identity at $y$. Otherwise the remaining vector and the
list each have mass at most $N$, and one gap equals $Q$. Summation
gives $2Q\sum d_{xyj}\le S+8N^2\sum_x g(w,x)$, so
$\sum d_{xyj}<400\tau nN^2$. See [Clipping](../ListEFL/PairRounding.lean#L489).

Apply the [pair-sum rounding lemma](Rounding.md) to each colour column.
The error increases by a factor of at most seven. Put the constant
half-columns in $A$ and the ones of binary columns in $V_x$. Each position
now contributes exactly the symmetric difference and private overlap in
the mixed outcome. If $|A|\ge(1-\varepsilon)N$, choose an $N$-set
$T$ with $|T\setminus A|\le\varepsilon N$. For any list $L$ of size
at most $N$,

$$
|L\triangle T|\le2|T\setminus L|
\le2|L\triangle(A\cup V_x\cup V_y)|+2\varepsilon N.
$$

The resulting common cost is at most $(5600\tau+2\varepsilon)nN^2$.
This proves the finite alternative.

## The fixed parameters on a subsequence

Select successively later common instances at tolerances $1/(j+1)$ if
possible. Otherwise some fixed $\eta>0$ excludes the common case on a tail.
Take $\varepsilon=\eta/4$ and $\kappa=\min(\eta/9,1/20)$. Try the same
selection for mixed instances with this fixed $\varepsilon$. If that
also fails, a fixed tolerance $a>0$ excludes the mixed case on a tail.
Take $\tau=\min(\eta/11200,a/2800,1)$. The fractional case holds on the
remaining tail with fixed parameters. The Lean file
[TheoremF](../ListEFL/StructuralAlternative.lean#L166) performs both selections explicitly.

The proof ends with [the reduction to three integral tasks](../ListEFL/StructuralAlternative.lean#L246).
The [three completion proofs](../STATUS.md#logical-structure) supply the colourings.
