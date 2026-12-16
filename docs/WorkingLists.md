# Classification and completion on the original graph lists

The statement `mixed_original_lists` in [Supporting.lean](../ListEFL/Supporting.lean)
gives all numerical hypotheses for [Working.finish](../ListEFL/WorkingLists.lean#L1402).
There are $n$ ambient vertices, multiplicity at most $t$ and scale $N=tn$.
On the remaining vertex set we are given the labelled graph rows, the
working lists $L_i$, an embedding of a common palette, the original private
sets $P_v$ and the colours $T_v$ used at each vertex by earlier assignments.
The common palette here includes the colours promoted to it. The theorem
returns a proper colouring from $L_i$ avoiding $T_v$ at both endpoints.

## Frequent colours

Remove the common palette and both private sets from each list to form
$O_i$. A colour is frequent at $v$ if it occurs in more than $a_v$ sets
$O_i$ incident to $v$. The threshold may vary with $v$.
[HeavyNames](../ListEFL/WorkingLists.lean#L1296) retires a colour if it is
frequent at more than $h$ vertices. Every such colour costs at least
$(h+1)\min_v(a_v+1)$ incidences. This proves the bound on the number
retired from the total number of outside entries. The matching margins
are derived at the same time.

Every other frequent colour is added to the private reference set at
each vertex where it is frequent. It cannot already belong to the old
private set at such a vertex. The new ownership sets have size at most
$h$. [WorkingAdditions](../ListEFL/WorkingLists.lean#L945) also bounds the
number of additions at a vertex by the total outside count there divided
by $a_v+1$. After enlargement, every remaining outside colour occurs on
at most $a_v$ rows at that vertex.

## Inactive incidences

Mark a common colour inactive at $v$ when it appears on fewer than $y$
incident rows. By the minimum degree assumption, each marked incidence
contributes at least $N/2$ omissions. Summing by vertices and by colours
gives the two bounds in [LowSupport](../ListEFL/WorkingLists.lean#L867).
The available common incidences exclude both earlier uses and inactive
colours. [SupportBounds](../ListEFL/WorkingLists.lean#L1019) proves that
these sets have enough capacity to make each support even.

## Remaining lists

[WorkingLists](../ListEFL/WorkingLists.lean#L704) deletes earlier uses and
retired colours. This costs at most the number of retired colours plus
twice the largest previous degree on any row. The estimate for a
prescribed incidence is different. If the colour was unused at its
owner, only previous uses at the opposite endpoint can block it. At
most $t$ labelled rows go to each such endpoint. For a private addition
one must also avoid other owners. [WorkingSupply](../ListEFL/WorkingLists.lean#L778)
proves both bounds and the total omission estimate for each common colour.

The [combined estimates](../ListEFL/WorkingLists.lean#L1207) are the inputs of
the [matching and counting proof](Charges.md). All these steps are
uniform in the multiplicity. The auxiliary statement gives the explicit
requirements on the parameters.

## Application

The [mixed-case construction](Mixed.md) now supplies the hypotheses of
`Working.Setup` under explicit numerical conditions and restores both
earlier assignments. The [parameter proof](Sizing.md) gives uniform choices.
