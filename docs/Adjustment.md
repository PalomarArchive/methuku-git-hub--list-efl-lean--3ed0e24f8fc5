# Special colours and the internal graph

[`close_inside`](../ListEFL/CentreRepairs.lean#L438) starts with the
[simultaneous matching](Transfer.md), a permanent sparse assignment $M$,
and explicit size, list and reservation hypotheses. It proves the first
part of Section 7.7. It constructs a proper partial assignment covering
every row internal to the centres. It also bounds how many entries have
changed, how many rows are still missing and how many centres still need
any given colour.

## Permanent assignments

Keep $M$ and those entries of the original matching $T$ that do not
conflict with $M$. At a vertex $v$, a [removed entry](../ListEFL/StarResidual.lean#L633)
either shares a row with $M$, conflicts there in its colour, or conflicts
at the opposite endpoint. The first two counts are each at most the
number of entries of $M$ at $v$.

For threshold $\beta$ a [special colour](../ListEFL/StarResidual.lean#L853) is needed
but absent at no fewer than $\beta$ centres after this step, or used by $M$ at
no fewer than $\beta$ receivers. The two counts summed over the palette bound
$\beta$ times the size of the special set.

## Pairing

For each special colour, the [requests](../ListEFL/CentreRequests.lean#L289) come
from the centres still needing that colour after the permanent uses.
When at least $\kappa n/40$ requests remain, [pair two centres](../ListEFL/StarResidual.lean#L928).
Otherwise use distinct reserved receivers, of which there were at least
$\kappa n/20$ at the outset. The availability calculation deducts the
rows already fixed and those holding [colours at their displacement limit](../ListEFL/CentreRequests.lean#L154).

[The induction](../ListEFL/CentreRequests.lean#L10) updates the permitted rows
after **each** insertion. A colour already displaced $\beta$ times
cannot be displaced again. The [resulting matchings](../ListEFL/CentreRequests.lean#L418)
serve every special colour and displace each original colour at most
$\beta+1$ times. Each displacement affects at most two endpoints. Thus
[at most](../ListEFL/CentreRequests.lean#L556) $3\beta+2\le4\beta$ centres can still
need any particular ordinary colour when $\beta\ge2$.

## Internal holes

Each internal hole has the [spare colours](../ListEFL/StarTransfers.lean#L1078)
from the initial matching. [Greedy filling](../ListEFL/CentreRepairs.lean#L86)
avoids conflicts with permanent and new assignments. Erasing a conflicting
original crossing entry at a centre leaves its colour in use there.
[Capacity limits](../ListEFL/CentreRequests.lean#L865) on these erasures prevent
one receiver from bearing too much of the cost. Each new internal row
can erase at most one assignment at a given receiver by properness.

The [updated bounds](../ListEFL/CentreRepairs.lean#L300) include an aggregate
budget at most six times the initial one. The [invariants](../ListEFL/CentreRepairs.lean#L366)
retain all special demands and the bounds on missing colours at centres
and new uses at receivers. Only crossing holes may remain.
