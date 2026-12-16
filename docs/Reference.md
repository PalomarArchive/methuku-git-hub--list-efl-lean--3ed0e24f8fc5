# Initial reference sets and exceptional stars

The proof [Reference.from_mixed](../ListEFL/ReferenceSets.lean#L1528) starts at the
`Instance.Mixed` hypothesis of the structural theorem. It includes the
estimates (M4) through (M7) with explicit integral tolerances and a different
proof of (M5). The [numerical assumptions](../ListEFL/ReferenceSets.lean#L1528) are
in `Margins`. The estimates hold for arbitrary multiplicity $t$.
Here $N=tn$, $M$ is the working list length and $j$ bounds the number of
removed entries on a row.

## Size deviations and initial exclusions

Let $G$ and $U_x$ be the common and private sets supplied by the mixed
alternative, and put $y_x=|G|+2|U_x|-N$. For $n\ge4$,
[RefMean](../ListEFL/ReferenceSets.lean#L467) proves

$$
n\sum_x |y_x| \le 4\sum_x\sum_{z\ne x}|y_x+y_z|.
$$

Indeed the signed sum at $x$ is $(n-2)y_x+\sum_z y_z$.
Summing this identity gives a bound on the total signed deviation, then
the individual identities bound the sum of absolute deviations.
For every pair position the term $|y_x+y_z|$ is at most twice the sum
of the template error, the private intersection size and the number
of missing list entries relative to $N$. On a vacant position the
last quantity is $N$. [RefPair](../ListEFL/ReferenceSets.lean#L521) and
[RefGlobal](../ListEFL/ReferenceSets.lean#L588) deduce
$\sum_x |y_x|\le24\eta n N$ from the original two mixed inequalities
with tolerance $\eta$.

[RefBad](../ListEFL/ReferenceSets.lean#L650) defines the exceptional set $A$ by
adding the incident template error, including intersections, to $N$
times the sum of the number of vacancies and $|y_x|$. This quantity
exceeds $aN$ on $A$. Its total is at most $27\eta n N^2$.
Thus $|A|\le\sigma$ when $27\eta nN\le\sigma a$ and $a>0$.
Here $\sigma$ is a **number of vertices**.

For a common colour count all missing entries on ordered positions.
Remove from $G$ colours with more than $s$ such misses, and remove
private colours with more than $o$ owners. A colour at $k$ vertices
contributes $tk(k-1)$ to the ordered intersection sum.
[RefColumns](../ListEFL/ReferenceSets.lean#L712) and [RefPrune](../ListEFL/ReferenceSets.lean#L787)
give a joint bound of $p$ on the number of these removals if

$$
\eta n N^2\le p\min(s+1,t(o+1)o).
$$

Also remove every retired colour in a given set $W$ of size at most $j$.
On a vertex outside $A$, every private colour appearing on fewer than
$l$ remaining graph rows costs at least $N/2$ omissions under the
hypothesis $2(t+a+\sigma t+l)\le N$. There are at most $2(a+j)$ such
colours. [RefSupport](../ListEFL/ReferenceSets.lean#L854) proves the count.
[RefTrim](../ListEFL/ReferenceSets.lean#L949) and [RefLocal](../ListEFL/ReferenceSets.lean#L1001)
trim the surviving sets against $M$ and control both size and error.
The result [Prepared](../ListEFL/ReferenceSets.lean#L1059) is a finite version of (M4).
The set $A$ is chosen before $W$ and the working lists are specified.

## Selecting the held receivers

Write $S$ for the eligible receiver set and $b$ for the prescribed size
of $B\subseteq S$. Let $m=|S|>0$. Given tests $0\le f_x(v)\le K$,
choose a $b$-set minimizing the sum of squares of

$$
D_x=m\sum_{v\in B} f_x(v) - b\sum_{v\in S} f_x(v).
$$

[HoldSwap](../ListEFL/HigherEdges.lean#L1219) compares this value after exchanging
one receiver with an unused one. [HoldEnergy](../ListEFL/HigherEdges.lean#L1276)
sums the inequalities over all exchanges. For $h$ tests this gives
$2\sum_x D_x^2\le b m^2 h K^2$. In particular, if $16b\le m$ and
$b h K^2\le e^2$, then each test sum on $B$ is at most a sixteenth
of its total on $S$ plus $e$.

One test suffices per exceptional centre $x$. Write $J$ for its rows
to all nonexceptional receivers and $E(Z)$ for the sum over those rows
of the distances to $G\cup Z\cup R_v$. Choose a minimizing set $P$,
disjoint from $G$ and of size at most $M$. The test at $v$ is the
contribution to $E(P)$ from its at most $t$ rows. Thus $K=3tM$ suffices.
If each private colour has at most $o$ receiver owners, then for every
eligible $Z$ the [distance inequality](../ListEFL/HigherEdges.lean#L1356) gives

$$
(|J|-ot)|P\triangle Z|\le E(P)+E(Z)\le2E(Z).
$$

A change from $P$ to $Z$ can add at most $bt|P\triangle Z|$ to the
held cost. Consequently $32bt+3ot\le3|J|$ suffices for the estimate
$3E(Z)\le4(E_{J\setminus J_B}(Z)+e)$, where $J_B$ denotes the rows
going to $B$. [HoldChange](../ListEFL/HigherEdges.lean#L1433) and
[HoldAll](../ListEFL/HigherEdges.lean#L1503) prove this simultaneously at all centres.
No hypothesis bounds the cardinality of the finite colour type.

## Returning reconstructed vertices

[HoldStars](../ListEFL/ReferenceSets.lean#L13) and [HoldClassify](../ListEFL/ReferenceSets.lean#L1132)
apply the [cost theorem](Stars.md) on the rows outside $B$.
For the reconstructed centres the estimate
$4((12r+1)M+e)\le51rM$ suffices for total error at most $17rM$.
For each remaining centre the proof gives an injection on the rows
outside $B$ for every later forbidden family satisfying the column
and cost bounds. This assignment avoids all those forbidden colours.

[RefReceivers](../ListEFL/ReferenceSets.lean#L1181) and [RefFrame](../ListEFL/ReferenceSets.lean#L1253)
specialize to the labelled instance. [RefJoin](../ListEFL/ReferenceSets.lean#L1329)
identifies the recovered cost with the incident sum on the original
graph rows. [RefReturn](../ListEFL/ReferenceSets.lean#L1398) and
[RefRecovered](../ListEFL/ReferenceSets.lean#L1459) give (M7), allowing an increase
of $2\sigma tM$ in incident error and $\sigma$ in the number of owners.

The conclusion `Organized` contains a *choice* of held set and the
partition of the eligible centres. The [proof for the held rows](Held.md)
constructs weighted tests and the earlier assignment under explicit
conditions. The [earlier colouring](Earlier.md)
applies these results in the mixed case under numerical and palette
hypotheses. The [parameter proof](Sizing.md) gives uniform choices.
