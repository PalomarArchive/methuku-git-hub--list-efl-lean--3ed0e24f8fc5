# Completing sparse Latin squares

Here a cell is described by its row $x$, column $y$ and symbol $z$.
A Latin square $L$ contains the triples $(x,y,L(x,y))$ and covers
each possible pair of coordinates exactly once.

The following finite results are proved without any extension hypothesis.
They are preparatory steps towards [the extension problem](Dense.md#reduction-to-precolouring-extension).
The row and column swaps considered in this part of the project are
motivated by the Latin square arguments in
[Andrén, Casselgren and Markström](https://arxiv.org/abs/1608.07383).

## Choosing labels

Let $A$ be a family of forbidden triples with at most $r$ choices for any
one coordinate when the other two are fixed. Let $B,F,G$ be sets of
row–column, row–symbol and column–symbol pairs. In each set, each
coordinate occurs at most $r$ times. For the intended application these
are the three projections of the prescribed triples.

[Latin.choose](../ListEFL/LatinPreparation.lean#L754) relabels columns and symbols
of these constraints. If the square has order $n\le d^2$ and $d\ge10$,
at most $7r+8d$ entries in any row, column or symbol class are affected.
An entry is affected if it is forbidden or covers a pair in $B,F,G$.
The same numerical bound controls forbidden new symbols at the opposite
corner of the four-cell swaps used below. The proof uses the
[permutation bound](Dense.md#simultaneous-relabelling).

## The initial swaps

The [cyclic square](../ListEFL/LatinPreparation.lean#L824) has order $2m$.
Rows, columns and symbols are labelled by a bit and an element
of the cyclic group of order $m$. In row $(a,i)$ and column $(b,j)$
the symbol has bit $a+b$ modulo two. Its second coordinate is $i-j$
when $a=0$ and $j-i$ otherwise. For any two rows in opposite halves,
every position in one row belongs to a rectangle with these two rows
and two alternating symbols. Exchanging the two symbols within this
rectangle gives another Latin square.

[Latin.pack_all](../ListEFL/LatinTrades.lean#L525) chooses pairwise disjoint
rectangles for every affected position. The other three positions in
each rectangle are unaffected. The proof counts which choices can
introduce a forbidden symbol and bounds the additional uses of each
row, column and symbol.

[Latin.separate](../ListEFL/LatinTrades.lean#L878) performs the swaps. Write $h$
for the simultaneous bound on affected positions and opposite corners.
The theorem assumes $k>0$, $4nh\le jk$ and
$m+3(h+2h+k+2)+3r+h+3j<n$. The new square avoids $A$. Each of its
entries contains at most one of the marked pairs. The changed cells
are contained in a set with at most $2h+k+2$ members per row, column
or original symbol. [Latin.Trade.replace](../ListEFL/LatinTrades.lean#L664)
verifies the replacement by checking the three pair projections with
multiplicity.

## Completing the square

[Latin.extension](../ListEFL/BipartiteExtension.lean#L238) proves the following result.
Let the finite sets of rows, columns and symbols each have even size $n$.
Write $T=(2\cdot 10^{20})^2$. Suppose $n\ge T$ and $Tr\le n$.
Prescribe triples such that no pair of coordinates occurs twice.
Assume all prescribed triples are allowed, each of the three pair
projections has maximum degree at most $r$, and for each fixed pair
at most $r$ choices of the remaining coordinate are forbidden.
Then there is a Latin square which includes all the prescribed triples
and avoids every forbidden triple. See [Input](../ListEFL/BipartiteExtension.lean#L69)
and [Solution](../ListEFL/LatinRepairs.lean#L1282) for the exact hypotheses and
conclusion. The threshold is only a sufficient one.

To handle the central cell in the construction below, [choose](../ListEFL/LatinPreparation.lean#L754)
also bounds the number of cells bearing a given original symbol where
a specified new symbol is forbidden. This holds for every ordered pair of
symbols at once.

Fix a prescription $(x,y,z)$. In the square after separation, write
$w$ for the entry at $(x,y)$, and let $(x,b)$ and $(a,y)$ be the
positions of $z$ in row $x$ and column $y$. The [three positions](../ListEFL/LatinRepairs.lean#L1045)
are distinct. Different prescriptions have disjoint sets of these positions
because the three pairs in a single entry cannot include two prescribed pairs.

[Latin.patch](../ListEFL/LatinRepairs.lean#L978) uses at most 43 additional
cells of the original square. It takes a fresh cell $(u,v)$ containing
$w$ and the two cells $(u,c),(p,v)$ containing $z$.
[Four placements](../ListEFL/LatinRepairs.lean#L890) put one common symbol
in $(x,v),(p,b)$ and another in $(a,c),(u,y)$. These are achieved
by [disjoint row and column exchanges](../ListEFL/LatinRepairs.lean#L638).
[Latin.prescription](../ListEFL/LatinRepairs.lean#L725) gives the final trade
producing $(x,y,z)$ with the required pair multiplicities.

The [load bound](../ListEFL/LatinRepairs.lean#L1157) applies to each row, column
and symbol. If $f$ reserved positions for previously processed
prescriptions have that coordinate, at most $43f+d+43$ additional
positions can have it. A coordinate already used at least $d$ times is
excluded unless one of the three reserved positions for the current
prescription uses it. Here the symbols on additional positions are
read in the original square, and those on reserved positions in the
square after separation. The two squares agree off the separation set.

[Latin.complete_stage](../ListEFL/BipartiteExtension.lean#L11) combines the trades.
[Latin.sizes](../ListEFL/BipartiteExtension.lean#L178) verifies all inequalities with
$a=\lfloor n/10^{20}\rfloor$, $k=10^{12}a$ and $d=10^{17}a$.
[Latin.forward](../ListEFL/BipartiteExtension.lean#L69) transports the completed square
back to the original labels.

[Cross.md](Cross.md) and [Complete.md](Complete.md) describe the applications to bipartite and complete graphs.
