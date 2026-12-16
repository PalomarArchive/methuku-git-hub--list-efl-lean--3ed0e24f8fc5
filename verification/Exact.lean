module

import Solution
open Finset
def UniformGoal : Prop :=
  ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∀ t : ℕ, 1 ≤ t →
    ∀ (I : Type) (H : I → Finset (Fin n)) (s : Finset I),
      (∀ x, (s.filter fun i => x ∈ H i).card ≤ t * n) →
      (∀ x y, x ≠ y → (s.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
      ∀ (C : Type) (L : I → Finset C), (∀ i ∈ s, t * n ≤ (L i).card) →
      ∃ f : ↥s → C, (∀ i, f i ∈ L i.val) ∧
        ∀ i j : ↥s, i ≠ j → (H i.val ∩ H j.val).Nonempty → f i ≠ f j

theorem exactGoal : UniformGoal ↔ ListEFL.BoundedCodegree := Iff.rfl
theorem exactProof : UniformGoal := ListEFL.list_efl
#print axioms exactProof
#print axioms ListEFL.Flow.Division.fractional
#print axioms ListEFL.bounded_codegree
#print axioms ListEFL.uniform_core
#print axioms ListEFL.large_faber
theorem equivalentToCore : ListEFL.UniformCore := ListEFL.list_efl_minimum_two
theorem faberConclusion : ListEFL.LargeFaber := ListEFL.list_efl_linear
#print axioms equivalentToCore
#print axioms faberConclusion
