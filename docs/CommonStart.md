# Initial assignments in the common case

[`Near.prepare_common`](../ListEFL/CommonReserve.lean#L776) starts from the
common case of Theorem 5.1. It produces the working lists, earlier
colouring and both estimates of (C6). The two test families are chosen
before the colouring. The bounds hold for every later excluded set.
The rows left to colour are precisely the graph copies outside the
exceptional set, in the sense that both their vertices are outside it.

## Lists and exceptional vertices

Write $N=tn$. For a fixed $B\ge10^6$ and $K\ge10$ put $z=B^K$.
The proof takes the common hypothesis with tolerance $1/(i+1)$ at
$i\ge z^{500}$ and $n\ge i+1$. This threshold works at every positive
multiplicity. The powers used in the proof are deliberately generous.

* [NearInitial](../ListEFL/CommonPreparation.lean#L572) assigns distinct colours to all
  edges larger than $\lfloor n/z^{100}\rfloor$. If there are $j$ such
  edges, every working list has size $N-j$. [NearPayment](../ListEFL/CommonPreparation.lean#L413)
  allocates exactly $j$ units per remaining vertex in total, each
  vertex contributing at most a tenth of its slack.
* [NearPalette](../ListEFL/CommonPreparation.lean#L166) selects the common colours
  by their total number of occurrences on working graph lists. This
  moves the selection past the list truncation in the manuscript.
  [NearCost](../ListEFL/CommonPreparation.lean#L84) charges the loss at each stage,
  including missing copies and the diagonal.
* For the exceptional set $X$, [NearExceptional](../ListEFL/CommonPreparation.lean#L244)
  uses the full graph deficit and the number of outside entries at
  a vertex. [NearInactive](../ListEFL/CommonPreparation.lean#L307) proves pointwise
  and total bounds on inactive colours. The auxiliary set $A$ uses
  a smaller threshold on the same two counts, so $X\subseteq A$.
  Graph copies from $X$ to $A\setminus X$ are coloured before the
  stars from $X$ to the complement of $A$.

## Simultaneous choices

[NearSelection](../ListEFL/CommonPreparation.lean#L1293) chooses a set of receivers
of a prescribed size by minimising a sum of squared deviations. It
bounds the missing copies from every centre of small deficit to this set.
[HigherTests](../ListEFL/CommonPreparation.lean#L803) combines the tests for the
reserved stars with any additional family of normalised tests.

For each centre of small deficit, [NearPriority](../ListEFL/CommonReserve.lean#L62)
selects rows with many outside choices. [CrossStages](../ListEFL/CommonPreparation.lean#L1202)
gives these rows priority and avoids the outside colours that occur
frequently at their receivers. After completing the reserved rows, it
colours the remaining stars under the same tests.
[NearPermanent](../ListEFL/CommonReserve.lean#L422) joins the assignments
and controls the total weight, the earlier uses and their supports.

## Loss after later exclusions

[NearWeight](../ListEFL/CommonReserve.lean#L474) expresses the test of Lemma 6.1
as a sum over receiver-colour incidences. [NearProtected](../ListEFL/CommonReserve.lean#L734)
bounds the loss on the tested rows and accounts separately for all
other rows. At each vertex let $F$ consist of the common colours listed
on more than $N/1000$ graph copies there. For any prescribed integer
$r\ge0$, take the rows missing at least $r$ colours of $F$ and set
$q=\max(0,N-j+r-|F|)$. The theorem proves (C6) for this family and
for the family with $r=0$. The factor multiplying $q-|B'|$ is at
most $\lfloor N/z^{11}\rfloor$ for every later excluded set $B'$
of fewer than $q$ colours.
