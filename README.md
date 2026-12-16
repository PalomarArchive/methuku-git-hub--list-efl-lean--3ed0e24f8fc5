# List Erdős–Faber–Lovász in Lean

This repository contains a Lean 4 and Mathlib formalization of Theorem 1.1
and Corollary 1.2 of *List Erdős–Faber–Lovász conjecture and its generalizations for bounded codegree*, by
Dong-yeap Kang, Abhishek Methuku, Aaditya Raghavan and Minh-Quan Vo.
The main assertion is `ListEFL.BoundedCodegree`. The proof is
`ListEFL.bounded_codegree`, and `ListEFL.list_efl` states the result
with the hypotheses and conclusion written out in full.

**Paper abstract**

We prove that for all sufficiently large integers $n$ and all integers $t\ge 1$, every $n$-vertex multihypergraph with maximum degree at most $tn$ and maximum codegree at most $t$ has list chromatic index at most $tn$. In particular, taking $t=1$ answers a longstanding question of Faber for all sufficiently large $n$.

## The mathematical statement

A multihypergraph consists of a vertex set and a family of subsets called
edges. Different copies of an edge are distinguished. The degree of a vertex
counts the copies containing it. The codegree of two distinct vertices counts
the copies containing both. A list edge-colouring chooses a colour from each
edge's list so that intersecting edges receive different colours. The list
chromatic index is the least integer $k$ for which such a colouring exists
whenever every edge has a list of at least $k$ colours.

**Theorem 1.1.** There is an integer $n_0$ such that for all integers
$n\ge n_0$ and $t\ge 1$, every $n$-vertex multihypergraph $\mathcal H$ with
maximum degree at most $tn$ and maximum codegree at most $t$ satisfies

$$\chi'_{\ell}(\mathcal H)\le tn.$$

The choice of $n_0$ is uniform in $t$. The theorem allows empty edges,
singleton edges and parallel copies.

If every edge has size at least two, summing codegrees at a vertex gives
$d(v)\le\sum_{w\ne v}d(v,w)\le t(n-1)$. The
[minimum-size formulation](Solution.lean#L31-L39) therefore needs only the
codegree hypothesis. A hypergraph is *linear* if two distinct edges
intersect in at most one vertex.

**Corollary 1.2.** Every sufficiently large linear hypergraph on $n$ vertices
with all edges of size at least two has list chromatic index at most $n$.
This is the [case $t=1$](Solution.lean#L42-L50).

### Exact Lean statement

The declarations below belong to the namespace `ListEFL`. The
[formal target](ListEFL/Statement.lean#L60-L61) chooses `n₀` before `t`.

```lean
def BoundedCodegree : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℕ, 1 ≤ t → AbstractAt n t
```

The [fixed-order statement](ListEFL/Statement.lean#L41-L43) is

```lean
def AbstractAt (n t : ℕ) : Prop :=
  ∀ (ι : Type) (H : ι → Finset (Fin n)) (s : Finset ι),
    DegreeLE H s (t * n) → CodegreeLE H s t → Choosable H s (t * n)
```

Here `Fin n` labels the vertices. The finite set `s` selects the edge
copies. Two indices may have the same image under `H`. The
[degree and codegree bounds](ListEFL/Statement.lean#L22-L27)
count indices. The [colouring predicates](ListEFL/Statement.lean#L31-L37)
quantify over arbitrary finite lists of distinct colours.

```lean
def Colourable (H : ι → Finset (Fin n)) (s : Finset ι) (L : ι → Finset C) : Prop :=
  ∃ f : ↥s → C, (∀ i, f i ∈ L i.val) ∧
    ∀ i j : ↥s, i ≠ j → (H i.val ∩ H j.val).Nonempty → f i ≠ f j

def Choosable (H : ι → Finset (Fin n)) (s : Finset ι) (k : ℕ) : Prop :=
  ∀ (C : Type) (L : ι → Finset C), (∀ e ∈ s, k ≤ (L e).card) → Colourable H s L
```

The subtype `↥s` is the domain of the colouring. When the family is empty
there is no obligation to supply a colour for an unselected index.
The index and colour types may be infinite.

### Proof entry point

[Challenge.lean](Challenge.lean) gives three statements independently, using
only finite sets and arithmetic. Its three `sorry` placeholders are for
comparison. [Solution.lean](Solution.lean) imports the proofs and gives
the same three statements. The main proof in
[MainResult.lean](ListEFL/MainResult.lean#L13-L14) is

```lean
theorem bounded_codegree : BoundedCodegree :=
  Repair.reduce Flow.Division.fractional
```

The [structural theorem](ListEFL/StructuralAlternative.lean) reduces a
hypothetical sequence of counterexamples to three cases. The proof of
[`Repair.reduce`](ListEFL/RepairComplete.lean) handles the common and mixed
cases. [`Flow.Division.fractional`](ListEFL/FlowAlternative.lean) supplies
the fractional case. The [proof guide](STATUS.md) follows the argument and
explains where it differs from the manuscript.

### Context

For a fixed proportional saving in the maximum degree, a result of
[Kang, Kelly, Kühn, Methuku and Osthus](https://arxiv.org/abs/2110.06181)
gives the list bound $tn$. Theorem 1.1 permits the full degree $tn$.
The linear case answers [Faber's Conjecture C1](https://arxiv.org/abs/1701.03774)
for sufficiently large orders.

For odd $n\ge3$, take $t$ copies of every pair of vertices. There are
$tn(n-1)/2$ edges and each colour can be used on at most $(n-1)/2$ of
them. Even with identical lists, at least $tn$ colours are needed.

## Building

The [toolchain](lean-toolchain) pins Lean `v4.35.0` and the
[manifest](lake-manifest.json) pins Mathlib and its dependencies.
With [Elan](https://github.com/leanprover/elan) and Git installed, run

```bash
git clone https://github.com/methuku-git-hub/list-efl-lean.git
cd list-efl-lean
lake exe cache get
lake build
lake build Challenge Solution
```

The cache command downloads available Mathlib artifacts. The default
target is `Solution`. Building `Challenge` alone checks only the statements.

## Verification

[Comparator](comparator.json) compares all three results in separate
environments. The [local checks](verification/README.md) include a source
build, kernel replay and a check of all project theorems for axiom dependencies.
Only `propext`, `Classical.choice` and `Quot.sound` are used. The proof
assumes no further mathematical results as axioms.

The [Palomar preflight](https://github.com/methuku-git-hub/list-efl-lean/actions/workflows/palomar-preflight.yml)
uses the full mechanical verification workflow. Each run identifies the
commit tested. Preflight is separate from registration and from independent
human review of the paper.

## Sources and attribution

The mathematical source is the manuscript *List Erdős–Faber–Lovász conjecture and its generalizations for bounded codegree*,
by Dong-yeap Kang, Abhishek Methuku, Aaditya Raghavan and Minh-Quan Vo.
The [statement comparison](STATEMENT_COMPARISON.md) identifies the source
version and describes the correspondence with the Lean statements. The
manuscript is distributed separately.

Abhishek Methuku supplied the mathematics, directed the formalization and
maintains the project. OpenAI Codex was used extensively for the Lean
development, the alternative arguments described in the proof guide,
verification and statement comparison. The
[metadata](formalization.yaml) records the authors, sources and roles.
No independent human review of the correspondence is claimed.

## License and further reading

The Lean project is licensed under [Apache 2.0](LICENSE). See the
[proof guide](STATUS.md), [supporting results](docs/Supporting.md),
[verification instructions](verification/README.md) and
[project metadata](formalization.yaml) for further details.
