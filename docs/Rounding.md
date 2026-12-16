# Rounding the pair sums in Theorem 5.1

This is an alternative argument for the rounding step of Section 5. The manuscript uses the original rounding proof. The corresponding Lean statements are
[`Rounding.gap_bound`](../ListEFL/PairRounding.lean#L272),
[`Rounding.round_positions`](../ListEFL/PairRounding.lean#L387) and
[`pair_sum_rounding`](../ListEFL/Supporting.lean).

Let $U$ have order $m\ge4$ and let $x_i\ge0$ for $i\in U$. Put
$B(u)=\min\{|u|,|u-1|\}$, $e_{ij}=B(x_i+x_j)$ for distinct indices and $e_{ii}=0$.
Write $d_i=\sum_{j\in U}e_{ij}$ and
$E=\sum_{\{i,j\}\subseteq U} e_{ij}$, where each unordered pair is counted once.

**Claim.** There is a binary vector or a constant half-vector $y$ such that

$$
\sum_{i\in U}|x_i-y_i|\le \frac{6E}{m}.
$$

The same $y$ works for every number of positions per pair and every choice
of the observed bits. The total absolute discrepancy after rounding is at
most seven times the initial discrepancy.

## Inverting three pair sums

Put $g_i=\min\{B(x_i),|x_i-1/2|\}$. For distinct $i,j,k$, round the sums
$x_i+x_j,x_i+x_k,x_j+x_k$ to nearest bits $a,b,c$, respectively. Then

$$
|2x_i-(a+b-c)|\le e_{ij}+e_{ik}+e_{jk}.
$$

The integer $a+b-c$ belongs to $\{-1,0,1,2\}$. Replacing $-1$ by $0$ can
only decrease its distance from $2x_i$. Thus
$2g_i\le e_{ij}+e_{ik}+e_{jk}$. Summing over ordered triples gives

$$
2(m-1)(m-2)\sum_i g_i \le 6(m-2)E,
\qquad
\sum_i g_i \le \frac{3E}{m-1}.
$$

## Using one coordinate

Let $K$ be the smaller of $\sum_j B(x_j)$ and $\sum_j |x_j-1/2|$.
For each $i$ we have $K\le m g_i+d_i$. Indeed, if a nearest value to
$x_i$ in $\{0,1/2,1\}$ is a bit, then for $j\ne i$ we have
$B(x_j)\le e_{ij}+g_i$. Subtract the bit at $i$ from a nearest bit to the
pair sum and replace a possible $-1$ by $0$. If a nearest value is $1/2$,
the analogous subtraction gives $1/2$ or $-1/2$. Nonnegativity of $x_j$
gives $|x_j-1/2|\le e_{ij}+g_i$. In each case the chosen rounding costs
$g_i$ at the anchor itself. Averaging the bound on $K$ gives

$$
mK\le m\sum_i g_i +2E\le \left(\frac{3m}{m-1}+2\right)E\le6E.
$$

Choose whichever of the two roundings attains $K$.

## Application to the list entries

Fix one name. For each pair and each of its $t$ positions let the observed
bit record whether the name is present. An empty position contributes a zero
bit. If the initial sum of absolute errors is $D$, then $tE\le D$.
The triangle inequality gives

$$
D'\le D+t(m-1)K\le D+6tE\le 7D.
$$

The Lean proof counts ordered pairs in both $D$ and $D'$ and even permits
the observed bits in opposite directions to differ. The factors 6 and 7
replace 18 and 19 in this step alone. No optimality or novelty is claimed.
The [price estimates](PartI.md) lead to the three alternatives.
The [completion proofs](../STATUS.md#logical-structure) then give the colourings.
