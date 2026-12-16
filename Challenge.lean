module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

public section

/-!
# List Erdős–Faber–Lovász and bounded codegree

The vertices are `Fin n`. Each index in `s` denotes one edge copy with
vertex set `H i`. Distinct indices can have identical vertex sets.
Each list is a finite set of distinct colours in an arbitrary type.
The colouring chooses a listed colour for every copy, with different
colours on intersecting copies. No choice is required outside `s`.
-/

namespace ListEFL

/-- Theorem 1.1. One order threshold suffices for every positive codegree bound. -/
theorem list_efl :
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℕ, 1 ≤ t →
    ∀ (I : Type) (H : I → Finset (Fin n)) (s : Finset I),
      (∀ x, (s.filter fun i => x ∈ H i).card ≤ t * n) →
      (∀ x y, x ≠ y → (s.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
      ∀ (C : Type) (L : I → Finset C), (∀ i ∈ s, t * n ≤ (L i).card) →
        ∃ f : ↥s → C, (∀ i, f i ∈ L i.val) ∧
          ∀ i j : ↥s, i ≠ j → (H i.val ∩ H j.val).Nonempty → f i ≠ f j := by
  sorry

/-- When all edges have size at least two, the codegree condition suffices. -/
theorem list_efl_minimum_two :
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℕ, 1 ≤ t →
    ∀ (I : Type) (H : I → Finset (Fin n)) (s : Finset I),
      (∀ i ∈ s, 2 ≤ (H i).card) →
      (∀ x y, x ≠ y → (s.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
      ∀ (C : Type) (L : I → Finset C), (∀ i ∈ s, t * n ≤ (L i).card) →
        ∃ f : ↥s → C, (∀ i, f i ∈ L i.val) ∧
          ∀ i j : ↥s, i ≠ j → (H i.val ∩ H j.val).Nonempty → f i ≠ f j := by
  sorry

/-- Corollary 1.2. Taking t = 1 answers a longstanding question of Faber for all sufficiently large n. -/
theorem list_efl_linear :
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (I : Type) (H : I → Finset (Fin n)) (s : Finset I),
      (∀ i ∈ s, 2 ≤ (H i).card) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (H i ∩ H j).card ≤ 1) →
      ∀ (C : Type) (L : I → Finset C), (∀ i ∈ s, n ≤ (L i).card) →
        ∃ f : ↥s → C, (∀ i, f i ∈ L i.val) ∧
          ∀ i j : ↥s, i ≠ j → (H i.val ∩ H j.val).Nonempty → f i ≠ f j := by
  sorry

end ListEFL
