# Verification

The three public theorems are `ListEFL.list_efl`,
`ListEFL.list_efl_minimum_two` and `ListEFL.list_efl_linear`.
[Challenge.lean](../Challenge.lean) states them using only finite sets
and arithmetic. It contains three intentional `sorry` declarations.
[Solution.lean](../Solution.lean) proves the same statements in a separate
environment. Its imports do not include the Challenge.

### Building

Use the pinned Lean toolchain and start at the root of a fresh checkout.
The project builds from source with the pinned Mathlib cache.

```bash
lake exe cache get
lake build +Challenge:olean
lake build +Solution:olean
```

The two targets create the compiled Lean modules used by the checks below.
The three warnings about placeholders belong to the Challenge.

### Exact Lean statement

[Exact.lean](Exact.lean) restates Theorem 1.1 independently of the proof
definitions. It checks that the uniform goal agrees with
`ListEFL.BoundedCodegree` by definitional equality. It also applies each
solution theorem to its intended goal. The
[statement comparison](../STATEMENT_COMPARISON.md) relates the definitions
to the mathematical terminology.

```bash
lake env lean verification/Exact.lean
lake env lean verification/Audit.lean
lake env lean verification/Inventory.lean
LEAN_NUM_THREADS=2 lake env leanchecker --verbose ListEFL Solution
```

[Audit.lean](Audit.lean) prints the axiom dependencies of 3,494 named
theorems. [Inventory.lean](Inventory.lean) imports all the project proof
modules, including private declarations, and fails if any theorem uses an
axiom outside `propext`, `Classical.choice` and `Quot.sound`.
`leanchecker` replays the declarations in every proof module against its
imports.

### Independent checks

On Linux with bubblewrap installed, run

```bash
lake comparator --config comparator.json
```

The [root configuration](../comparator.json) compares all three public
results. The optional [additional configuration](additional.json) uses
con-ron and con-leche alongside Lean and NanoDa. For the following checks,
put the corresponding `con-ron`, `con-leche` and `nanoda_bin` executables on
`PATH`. The [export script](replay.py) also requires Python 3 and the Lean
exporter. It checks the results in the named audit and their transitive
dependencies.

```bash
lake comparator --config verification/additional.json
lake env python3 verification/replay.py --external
```

Omit `--external` for a Lean-only export replay. Run these commands on
trusted source. The recorded local comparisons on macOS used
`--inadvisably-no-sandbox`. The hosted workflow runs its own sandboxed
comparison.

### Palomar preflight

The [workflow](../.github/workflows/palomar-preflight.yml) invokes the
[Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission)
at a fixed commit, with `mode` set to `full` and the standard GitHub-hosted
runner profile. It selects the triggering commit, the repository root and
`comparator.json`. [GitHub Actions](https://github.com/methuku-git-hub/list-efl-lean/actions/workflows/palomar-preflight.yml)
lists the mechanical reports for completed runs.

The preflight evaluates one specific commit. It excludes the rendering of
the Challenge, editorial review and registration. See the
[Palomar submission guide](https://palomar-registry.org/how-to-submit).
