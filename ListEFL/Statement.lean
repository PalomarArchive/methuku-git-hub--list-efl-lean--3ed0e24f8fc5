module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# List Erdős–Faber–Lovász for bounded codegree

The vertices are `Fin n`. A finite set `s` of indices selects the edge copies,
and `H` gives their vertex sets. Indices need not have distinct images under
`H`. The colour type is arbitrary, and a list is a finite set of distinct
colours. The predicates below state the goals of the formalisation.
-/

namespace ListEFL

variable {n : ℕ} {ι C : Type}

/-- Every vertex belongs to at most `d` selected edge copies. -/
def DegreeLE (H : ι → Finset (Fin n)) (s : Finset ι) (d : ℕ) : Prop :=
  ∀ x : Fin n, (s.filter fun e => x ∈ H e).card ≤ d

/-- Every pair of distinct vertices belongs to at most `t` selected copies. -/
def CodegreeLE (H : ι → Finset (Fin n)) (s : Finset ι) (t : ℕ) : Prop :=
  ∀ x y : Fin n, x ≠ y → (s.filter fun e => x ∈ H e ∧ y ∈ H e).card ≤ t

/-- Each copy gets a colour from its own list. Distinct copies sharing
a vertex get different colours. No choice is required outside `s`. -/
def Colourable (H : ι → Finset (Fin n)) (s : Finset ι) (L : ι → Finset C) : Prop :=
  ∃ f : ↥s → C, (∀ i, f i ∈ L i.val) ∧
    ∀ i j : ↥s, i ≠ j → (H i.val ∩ H j.val).Nonempty → f i ≠ f j

/-- List chromatic index at most `k`, with no restriction on the palette. -/
def Choosable (H : ι → Finset (Fin n)) (s : Finset ι) (k : ℕ) : Prop :=
  ∀ (C : Type) (L : ι → Finset C), (∀ e ∈ s, k ≤ (L e).card) → Colourable H s L

/-- The assertion of the abstract at fixed order and codegree bound.
This version allows edges of size zero or one. -/
def AbstractAt (n t : ℕ) : Prop :=
  ∀ (ι : Type) (H : ι → Finset (Fin n)) (s : Finset ι),
    DegreeLE H s (t * n) → CodegreeLE H s t → Choosable H s (t * n)

/-- The minimum-size form of Theorem 1.1 at fixed order and codegree bound. -/
def CoreAt (n t : ℕ) : Prop :=
  ∀ (ι : Type) (H : ι → Finset (Fin n)) (s : Finset ι),
    (∀ e ∈ s, 2 ≤ (H e).card) → CodegreeLE H s t → Choosable H s (t * n)

/-- Linear means that two distinct edge copies share at most one vertex. -/
def Linear (H : ι → Finset (Fin n)) (s : Finset ι) : Prop :=
  ∀ e ∈ s, ∀ f ∈ s, e ≠ f → (H e ∩ H f).card ≤ 1

/-- Faber's list-EFL assertion with edges of size at least two. -/
def FaberAt (n : ℕ) : Prop :=
  ∀ (ι : Type) (H : ι → Finset (Fin n)) (s : Finset ι),
    (∀ e ∈ s, 2 ≤ (H e).card) → Linear H s → Choosable H s n

/-- The uniform theorem. The threshold is independent of `t`. -/
def BoundedCodegree : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℕ, 1 ≤ t → AbstractAt n t

/-- The uniform minimum-size form of Theorem 1.1. -/
def UniformCore : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℕ, 1 ≤ t → CoreAt n t

/-- The large-order list conjecture for linear hypergraphs. -/
def LargeFaber : Prop := ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → FaberAt n

end ListEFL
