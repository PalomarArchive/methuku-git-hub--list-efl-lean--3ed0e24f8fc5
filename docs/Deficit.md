# From the candidate count to a colouring

[BeforeSelection](../ListEFL/DeficitRepair.lean#L957) proves the finite
implication `Deficit.finish`. The expanded statement
`mixed_from_candidates` spells out its hypotheses in [Supporting.lean](../ListEFL/Supporting.lean).
We write $N=tn$, $F$ for an error allowance and $m$ for the required
number of rows to assign. In the paper this number is either zero or
$2\Theta$. The input inequality is
\[
  2|I| \le \sum_v (|D_v|+2|P_v\cup A_v|)+2m.
\]
The common demands are $D_v$, the old private sets are $P_v$ and the
unused additions are $A_v$. The candidate occurrences form a finite
type $X$. Each occurrence specifies a row and a listed colour outside
the common set and both enlarged private sets. It suffices to have
$Nm\le 4|X|$. Each row and each vertex-colour incidence can be specified
by at most $F/128$ occurrences.

## The selection

[Sampling](../ListEFL/DeficitRepair.lean#L13) expands a finite product over
subsets of $X$. Select occurrences independently with probability $p=8/N$.
We allow two selections of the same row in the initial sample. Such
selections conflict. Two occurrences also conflict if they prescribe the
same colour on intersecting rows.

For each occurrence $x$ fix the tests in which it may have positive
weight. For a test with weights $0\le w_y\le1$, threshold $a$ and
$p\sum_y w_y\le a/4$, the expected charge to $x$ is at most
$2p\exp(-a/4)$. Indeed the charge is zero unless $x$ was selected. If
it was, the charge is
\[
  \exp(-a/2)\prod_{y\text{ selected}}\exp(w_y/2).
\]
It is at least one if the threshold was exceeded. The factor belonging
to $x$ is at most two. Each other factor contributes at most
$1+pw_y\le\exp(pw_y)$ in expectation.

[Alteration](../ListEFL/DeficitRepair.lean#L129) removes every selected occurrence
with a selected neighbour or a failed test involving it. For each $x$ the
expected conflict loss is at most $p/4$. The expected test loss is at
most $p/4$ if $\sum \exp(-a/4)\le1/8$ over its own tests. Some outcome
therefore retains at least $p|X|/2$ occurrences. Trimming preserves all
upper bounds. The local sum avoids any restriction on the number of
colours as $t$ increases.

[IntegerTests](../ListEFL/DeficitRepair.lean#L248) divides the integer weights
and the bound of each test by an upper bound on one weight. At either
scale $z=n,N$ an occurrence participates in at most $2z^2$ tests of
normalized threshold at least $z/q$. The elementary cubic lower bound
on the exponential suffices when $n\ge32(12q)^3$. The parameter $q$ can
depend on the earlier fixed constants. The theorem compares both scales
using the same order threshold.

## Preserving eligibility

[CandidateTests](../ListEFL/DeficitRepair.lean#L542) uses four kinds of tests.
For an addition $a$ at $v$, let $U$ denote the eligible labelled rows
and $m_y$ their multiplicity between $v$ and $y$, with $m_v=0$.

| Test | Weight of a selected pair $(i,c)$ | Bound | Scale |
| --- | --- | --- | --- |
| Degree at $u$ | One if $u\in i$ | $F$ | $N$ |
| Rows used in $U$ | Four if $i\in U$ | $|U|$ | $N$ |
| Size of colour class $a$ | $t$ if $c=a$ | $F$ | $n$ |
| Rows lost through the other endpoint | $4\sum_{y\in i}m_y$ if $c=a$ | $|U|$ | $n$ |

All other weights are zero. The multiplicity cap bounds the last
weight by $8t$. Only tests for the candidate's own name occur on the
smaller scale. The relevant hypotheses are $N\le qF$ and $8N\le q|U|$.

[CandidateRows](../ListEFL/DeficitRepair.lean#L670) passes from occurrences
to a proper colouring of exactly $m$ rows. At most $|U|/4$ rows of $U$
are assigned directly. The owner cannot receive $a$ from this selection.
At most another $|U|/4$ rows can lose $a$ at the other endpoint.
[DeficitLists](../ListEFL/DeficitRepair.lean#L776) checks availability in
the actual lists after deletion. [DeficitBudget](../ListEFL/DeficitRepair.lean#L844)
checks the surplus and all local estimates.

## Adding the private colours

[Additions](../ListEFL/MixedTotals.lean#L1201) assigns a row for each new
private colour at its owner. A receiver must be outside both old and
new ownership sets for this colour. Receiver quotas control the total
number of rows used at any vertex. [AddedLists](../ListEFL/MixedTotals.lean#L1292)
shows that exactly the old private sets and the original common demands
remain. [BeforeAdditions](../ListEFL/DeficitRepair.lean#L353) applies the
[aggregate estimates](Totals.md) and restores every assigned row.

The uniform reduction [DeficitStage](../ListEFL/DeficitRepair.lean#L1005)
requires construction of the earlier assignment, the estimates
for the lists and capacities, and sufficiently many sparse candidates.
The expanded statements check the implications with these hypotheses.

[The proof from the earlier charges](Charges.md) now constructs the
sparse candidates and their count from the estimates before the
matching assignments.
