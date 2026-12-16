# Colouring the critical prefix

[Prefix.critical_stage](../ListEFL/CriticalPrefix.lean#L821) is a finite version of
the critical prefix argument of Section 7.2. Put $N=tn$. For a prescribed
positive $\varepsilon$ and a positive $\delta\le \varepsilon/32$, the
order threshold is uniform over $t$. The hypotheses are the size window
in [Close](../ListEFL/CriticalPrefix.lean#L11), a minimum size at least
$400/\varepsilon$ and at most $\varepsilon t$ rows of size at least
$\delta n$. For each vertex there is one nonnegative test on vertex
and colour pairs, of total weight at most one at each vertex and
coefficient at most $2/t$. The resulting proper colouring uses each
colour at most twice and costs at most $13\varepsilon n$ on every test.

## Finding the disjoint pairs

The matching argument follows the size split in
[Kang, Kelly, Kühn, Methuku and Osthus, Section 5](https://arxiv.org/pdf/2110.06181).
The proof uses the following alternative to their case analysis.

Suppose the prefix has $N+p$ rows with $p>0$. Let $k$ satisfy
$k^2-k+2\le n\le k^2+k+1$, and let $A$ consist of the rows of size
at most $k$. [Two maximal matchings](../ListEFL/ShortPrefix.lean#L1010)
give the following consequence if there is no matching of $p$ pairs
of disjoint rows. Some intersecting $C\subseteq A$ misses at most
$4p$ rows of $A$ and every member of $C$ meets every row in the same
family of more than $N$ rows.

[Counting pairs](../ListEFL/CriticalPrefix.lean#L87) bounds $kp$ by four
times the sum of $(k+1-|e|)_+$ and shows that $C$ is large.
[Counting common neighbours](../ListEFL/CriticalPrefix.lean#L224) proves that
two rows of $C$ intersecting in at most $k/4$ vertices must both
have size $k$. Their intersection has a single vertex incident with
at least $10000t$ rows of size less than $k$. For each row at least
half of $C$ satisfies the intersection bound. Hence all rows of $C$
have size $k$. The number of shorter rows is then at most $4p$.
[Counting the incidences](../ListEFL/CriticalPrefix.lean#L341) with these shorter
rows gives a contradiction. [Close.matching](../ListEFL/CriticalPrefix.lean#L421)
supplies the required matching.

## Colouring the rows

[Prefix.assign](../ListEFL/ShortPrefix.lean#L936) handles the matched pairs.
A pair sharing at least $N/4$ listed colours receives a common colour.
Give $\lfloor N/2\rfloor$ singleton rows distinct unused colours in
the case with surplus rows. Write $B$ for the colours used so far.
From each remaining pair, the combined number of deletions is at most
$|B|+N/4$. Thus [one row](../ListEFL/ShortPrefix.lean#L632) of the pair
retains at least $N-|B|+N/10$ entries. [Defer](../ListEFL/ShortPrefix.lean#L727)
one such row per pair until the other rows have received distinct names.
The extra $N/10$ covers all deferred rows and leaves room for the tests.

[Prefix.walk](../ListEFL/ShortPrefix.lean#L104) controls exponential sums over
the tests. With a fixed fraction of the palette still available, the
[allowance](../ListEFL/CriticalPrefix.lean#L696) follows from the sums of sizes
and squared sizes. For the tight assignment, first handle rows whose
counted size exceeds $10\sqrt n$. With $j$ rows left, use both the
$j$ available names and the bound $2/t$ on each coefficient. The
[logarithmic estimate](../ListEFL/ShortPrefix.lean#L253) uses the difference
between successive values of $\log(t+j)$. The total logarithmic factor
is at most $\log(1+n)$, independently of $t$.

[PrefixRate](../ListEFL/CriticalPrefix.lean#L544) gives the choices in the
exponential estimate. [PrefixCover](../ListEFL/CriticalPrefix.lean#L821) restores
the costs of rows of size at least $\delta n$ using the bound on their
number. The proof of this prefix result does not require the additional
representative theorem in Section 6.4.
