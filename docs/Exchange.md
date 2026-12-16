# Extra assignments and exchange routes

This part of Section 9 starts with the [earlier colouring](CommonStart.md).
Throughout, a row is one labelled edge. Parallel rows can have different lists.

## The requirements in (C7)

[Near.requirements](../ListEFL/Requests.lean#L703) takes a reduced instance
with small common cost and the size assumptions in [Sizing.md](Sizing.md).
It supplies the common palette, the earlier colouring, the two families
of exclusion inequalities and all the data of (C7).

* [NearMarked](../ListEFL/Requests.lean#L313) counts colours already used on the
  priority rows. These are infrequent outside colours at the receiving
  endpoint. Using this subset of the eligible colours suffices.
* [NearCapacity](../ListEFL/Requests.lean#L454) and
  [NearExtras](../ListEFL/Requests.lean#L527) distribute the excess above
  $t|U|$, where $U$ is the complement of the exceptional set. The payment
  for retiring colours is accounted for separately. When there are no
  exceptional vertices, the second row family was fixed before the
  earlier colouring.
* [NearRequest](../ListEFL/Requests.lean#L613) defines the demand at every
  vertex, including zero at the exceptional vertices.
  `Required.peak` and `Required.total` bound its maximum and sum.

## Partial assignments and (C8)

[Exchange.Data](../ListEFL/ExchangePaths.lean#L31) specifies the vertices of each
row, the colours allowed on it, the useful colours at each vertex, its
demand and a common load limit. An assignment is a finite set of pairs
$(i,c)$ of a row and a colour. Legality requires a two-element row,
membership in its list, at most one colour on a row and properness at
both endpoints. Write $s_x$ for the smaller of the demand and the number
of useful colours used at $x$. The load at $x$ is its degree minus $s_x$.

We maximise $\sum_x s_x$ subject to the load limits and then minimise the
number of assigned rows. [ExchangeMinimal](../ListEFL/ExchangePaths.lean#L215)
shows that each assigned row contributes at some endpoint. Summing
gives the bound on assigned rows. Counting both ends bounds the number of
vertices attaining the load limit.

## Moves and first visits

[ExchangeMove](../ListEFL/ExchangePaths.lean#L503) proves that replacing $wu$ by
$vw$ under the trial conditions gives another optimum with exactly the
same load at every vertex. [ExchangeRecord](../ListEFL/ExchangePaths.lean#L582)
proves that the released colour is useful and vacant at $u$, which
becomes deficient. [ExchangeFull](../ListEFL/ExchangePaths.lean#L742) gives an
explicit lower bound on the number of releases at a full receiver.

A [route](../ListEFL/ExchangePaths.lean#L821) carries two upper bounds, one on
its length and one on the number of colour changes. A relation specifies
the permitted ordered source and receiver pairs. The first visit to a
source preserves every initially vacant useful colour there. The proof
works even when receivers recur. [ExchangeReserve](../ListEFL/ExchangePaths.lean#L985)
proves preservation of reserved rows and extracts the prefix needed for
a reverse trial. [ExchangeSupport](../ListEFL/ExchangePaths.lean#L1081) bounds
the increase in the number of vertices using any given colour by twice
the number of changes of colour.

## First expansion

[ExchangeOptions](../ListEFL/ExchangePaths.lean#L1244) takes the ranked maximum
over all optima and deficient sources. Options at one receiver are
distinct colours in a union over all its physical rows. The first-visit
lemma bounds the number of receivers above the benchmark.
[ExchangePool](../ListEFL/ExchangePaths.lean#L1417) bounds the total number of
different colours used in the expansion.

[Exchange.first_expansion](../ListEFL/ExchangePaths.lean#L1754) assumes the
row estimates `Supply`. It allows all deficient vertices as roots.
The initial sum of deficits is positive, so this proof also works
when the benchmark is zero. The argument uses integer arithmetic.
If $K_v$ is the current mass at a reached vertex, $L$ is the next
total mass, $N=tn$ and $d_v$ is the number of lost positions including
route costs, then

$$
NK_v\le tL+d_vK_v.
$$

The inequality $2d_v\le N$ gives $nK_v\le 2L$. Summing over reached
vertices $A$ and using $\sum d_v\le aN$ gives
$n\sum K_v\le (|A|+2a)L$. Thus the total mass grows by a factor at
least $1+a/n$ while $|A|+3a\le n$. Two blocks of $h$ steps give a
factor of at least $n$ when $(ha)^2\ge n^3$. Five such pairs of blocks
contradict the bound from the pool of colours. The proof imposes no
upper bound on $t$.

## Applying the expansion to the common lists

[NearMarket](../ListEFL/SpecialRequests.lean#L64) uses just the working lists,
excluding the exceptional vertices and every colour already used on
an incident row. At a vertex a colour is useful if it is outside its
active set. The number required is precisely the demand in (C7).

[NearAvailable](../ListEFL/SpecialRequests.lean#L137) proves (C9).
[NearFamiliesChosen](../ListEFL/SpecialRequests.lean#L301) obtains enough
physical rows on which to apply (C6). For the case using the saved
colours $Z$, keep rows $i$ with $3|Z\cap L_i|\le |Z|$. The total
occurrence bound shows that this costs at most $3N/10$ positions.
If $j=|Z\cap L_i|$, the integer inequality
$2j+\lceil |Z|/10\rceil\le |Z|$ holds on these rows, even for small
nonempty $Z$. Thus the same scaling proof works for every size of $Z$.
The resulting minimum row count suffices for the integral growth estimate.

[NearAllowance](../ListEFL/SpecialRequests.lean#L480) charges all further
exclusions to a local and a global budget. It proves the supply
hypothesis of the expansion. [Near.expansion](../ListEFL/SpecialRequests.lean#L596)
proves the resulting reachability bound. Its order of quantifiers
allows the first receiver to be chosen before the additional set of
forbidden receivers at one source.

## Exceptional pairs and the upper estimate

[NearSpecialRoute](../ListEFL/SpecialRequests.lean#L1051) constructs a short
route to every pair in (C13), avoiding the prescribed receivers in its
initial part. [NearRecorded](../ListEFL/SpecialRequests.lean#L830) proves (C14)
for a route of any length with a bounded number of changes of colour.
The reverse of an exceptional pair cannot be exceptional.

[ExchangeBackward](../ListEFL/ExchangeCosts.lean#L183) handles a trial
at a source supporting an exceptional pair. If the receiver gained the
colour, the proof locates a prefix on which the reverse trial is legal.
[NearStartCounts](../ListEFL/ExchangeCosts.lean#L448) collects these charges
and proves the initial bound on the number of activated full vertices.

[ExchangeColumns](../ListEFL/ExchangeCosts.lean#L545) proves that, for each
colour, the partner map on its recorded vertices is one-to-one.
[ExchangeSavings](../ListEFL/ExchangeCosts.lean#L629) gives the three
estimates for an outside colour used at many vertices. For a small
column the bound comes from the number of possible sources. For a
column covering almost all vertices it comes from the total number of
occurrences. In the intermediate case at least half the partners are
recorded, so the bound from (C14) applies there.

[Near.trial_upper](../ListEFL/ExchangeCosts.lean#L1142) combines (C15) and (C16).
For a family of selected trials satisfying the charge conditions, let
$H$ and $L$ be the numbers of exceptional and ordinary records, and let
$d$ bound the number of physical rows entering each receiver. The
number of trials is at most

$$
dH + (N-\mathrm{gain})L + \mathrm{touchError}\,L.
$$

The coefficient of $H$ is exact.

## Regular rows and the lower count

For Section 9.6, [Factor.select](../ListEFL/RegularFactors.lean#L122) uses
[the endpoint quota theorem](../ListEFL/PrivateColouring.lean#L279) on the disjoint
union of the two vertex classes. For degree $d$, a left vertex of degree
$r$ gets a quota of $r-d$ and a right vertex gets a quota of $d$.
Keeping the rows assigned to the right gives the required regular
subgraph. [FactorCut](../ListEFL/RegularFactors.lean#L67) verifies the Hall
inequalities. [NearSelected](../ListEFL/RegularFactors.lean#L448) transfers this
choice to the available rows between reached vertices. Every copy is
still indexed by the original physical row.

The knowledge needed about earlier colours is built into the earlier
colouring proof. [Cross.staged](../ListEFL/CommonPreparation.lean#L1202) records that
all rows at unreserved receivers avoid frequent outside colours.
For the lower estimate, $Z_x$ consists of all infrequent outside
colours already used at $x$. It contains the priority colours counted
when choosing the extra demand. The proof uses the smaller cap from
the second family for the term denoted by $j_e$ in the manuscript.

* [NearTrialLower](../ListEFL/RegularFactors.lean#L701) proves the estimate
  (C17) for each physical row.
* [NearGains](../ListEFL/RegularFactors.lean#L798) sums the missing saved colours
  and any contribution from the second family.
* [NearPenalty](../ListEFL/RegularFactors.lean#L1259) bounds earlier conflicts,
  using the triple restriction, local slack, and the limit on occurrences
  of a given colour on rows incident with exceptional centres.
* [NearResources](../ListEFL/RegularFactors.lean#L1403) bounds the slack and
  saved colours lost on vertices outside the reached set. The proof of
  the first expansion now uses the sum of the actual graph deficits
  to obtain the required small complement.

[Near.surplus](../ListEFL/RegularFactors.lean#L1564) proves (C19). In the same file,
`lower_base` sums the candidate counts, capped separately on each row,
before the route restrictions. The surplus is at least $N/10$ times
the sum of the local slack, the saved-colour counts and the second
family contributions at reached vertices.

## Termination of the exchanges

[Near.fill_requests](../ListEFL/CommonCompletion.lean#L10) proves that there is
an optimum assignment $M$ with at least the required count at **every**
vertex. Its only hypothesis is the data in `Near.Required`, constructed
by [Near.requirements](../ListEFL/Requests.lean#L703) from the common-case
hypothesis at the specified scale.

The formal proof of Section 9.7 uses a quadratic estimate to account for
long routes. A record for $(x,c)$ stores a route ending at $x$ on which
$c$ is vacant there. Let $L$ be the number of ordinary records, $D$ the
total deficit and $F$ the full receivers already activated. The bound on
the number of changes of colour on a route is $|F|+1$.

* [NearPhase](../ListEFL/ExchangeProgress.lean#L296) and
  [NearPrefixes](../ListEFL/ExchangeProgress.lean#L492) track a set $B$ of marked
  colours. At depth $k$ its size is at most $8nk^2$. The construction
  marks colours changed on a chosen first route to each reached vertex
  and a chosen route for each new activation. Unmarked colours can
  change at only four further vertices per step.
* [ExchangeAges](../ListEFL/ExchangeProgress.lean#L161) increases the age $a_c$ by
  four for each colour appearing in the next ordinary records, and sets
  all other ages to zero. With $q$ denoting `s.test`, the inequality
  $(q+64)L\le qL'$ preserves $\sum_c a_c^2\le q^2 L$. This bounds the
  sum of ages over ordinary records by $2hL$ for $h=$ `s.routeBlock`.
* [NearServing](../ListEFL/ExchangeProgress.lean#L811) shows that the number of
  activated receivers plus the number of processed sources increases
  whenever a new ordinary colour can enter the records. The former
  number counts vertices, and the entire sum is at most $2n$.
* [NearRejected](../ListEFL/ExchangeIteration.lean#L211) separates rejections of
  previously absent names from those of ordinary records. The
  [short-route estimate](../ListEFL/ExchangeIteration.lean#L349) counts the vertices
  touched by a route. The [long-route estimate](../ListEFL/ExchangeIteration.lean#L471)
  counts changed rows and changed vertex-colour pairs using the ages.
  It applies once $t>n^{12}$ and $L\ge n^{15}$.
* [NearBalanceStep](../ListEFL/ExchangeIteration.lean#L740) combines both counts
  with the rejection bound. The exceptional terms cancel exactly.
  [NearViable](../ListEFL/ExchangeIteration.lean#L895) proves that, if $D>0$, each
  step increases $L$ strictly and gives both growth inequalities needed
  for the age estimate and the iteration.
* [NearIteration](../ListEFL/ExchangeIteration.lean#L1004) proves that each block of
  $2h$ steps multiplies $L$ by at least $n$. After the first step and
  fifteen blocks, $L\ge n^{15}$. Since $L\le tn^2$, only the long-route
  case remains. Every two further blocks force an increase of the
  progress count. Otherwise the ordinary colours would be confined to
  the previous palette, allowing growth by at most $n$. The bound $2n$
  on progress gives the contradiction within the permitted depth.

## Completion of the common preparation

[CommonCompletion](../ListEFL/CommonCompletion.lean#L1461) proves
`common_stage_uniform` and `common_preparation`. For every positive
precision parameter $\rho$ the proof supplies an order threshold and a
cost tolerance that work for every positive multiplicity. With the
[fixed-target design theorem](Dense.md) proved, `common_uniform`
gives the list colouring. The statement `common_case` in
[Supporting.lean](../ListEFL/Supporting.lean) expands the costs
on graph copies and vacancies.

[NearRemainder](../ListEFL/CommonCompletion.lean#L300) sets aside the unassigned
graph rows missing more than $\lfloor tn/(4\rho)\rfloor$ common colours.
[NearClean](../ListEFL/CommonCompletion.lean#L1225) colours them greedily outside the
common palette, respecting both the permanent colours and the assignments
in $M$. On the remaining rows we prescribe at each vertex the active
common colours unused by both earlier assignments.

[NearPrescribed](../ListEFL/CommonCompletion.lean#L513) proves the surplus bound
directly by counting disjoint sets of rows. With $j$ oversized deletions,
the available colours at a vertex outside the centres exceed the
remaining degree by at least $t-j$ plus its allocated bonus. The total
bonus pays $j$ per such vertex plus the excess of the common palette
over $t$ times the number of such vertices, when positive.
[NearAvailability](../ListEFL/CommonCompletion.lean#L846) sums the inequalities.
[NearColumnRoom](../ListEFL/CommonCompletion.lean#L623) bounds the vertices lost
by each colour using the inactive endpoint of each use in $M$.

[NearListed](../ListEFL/CommonCompletion.lean#L936) proves that each requested
incidence has at least $t|U|/2000$ remaining copies listing its colour,
where $U$ is the set of vertices outside the centres. All hypotheses
for the parity and immediate request argument are assembled in
[NearFinalBounds](../ListEFL/CommonCompletion.lean#L1039).
[NearFront](../ListEFL/CommonCompletion.lean#L1348) restores the oversized rows and
checks compatibility on every intersection. This proves the preparation
without any design or matching hypothesis. Converting the resulting
dense demands into an exact colouring uses [Repair.designs](../ListEFL/RepairComplete.lean#L932).
