module

public import ListEFL.FiniteInstances
public import ListEFL.SmallPalettes

@[expose] public section

/-! # Returning to the finite instances of Theorem 5.1 -/

namespace ListEFL.Instance
open Finset Orientation Parity Demands
variable {n t : ℕ} (J : Instance n t)

/-- The earlier part of an instance may contain larger edges. The last
graph may be on a smaller vertex set. A remaining list only needs to
exclude the colours already used on rows meeting that particular row. -/
theorem extend_plain {V : Type} [DecidableEq V] [DecidableEq J.Row]
    (R : Finset J.Row) (g : ∀ i, i ∉ R → J.Colour)
    (hg : ∀ i hi, g i hi ∈ J.lists i)
    (hg' : ∀ i hi j hj, i ≠ j → (J.edges i ∩ J.edges j).Nonempty → g i hi ≠ g j hj)
    {H : ↥R → Finset V}
    {L : ↥R → Finset J.Colour}
    (hH : ∀ i j : ↥R, (J.edges i.val ∩ J.edges j.val).Nonempty → (H i ∩ H j).Nonempty)
    (hL : ∀ i : ↥R, L i ⊆ J.lists i.val)
    (havoid : ∀ i : ↥R, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty → g j hj ∉ L i)
    (p : ↥R → J.Colour) (hp : ∀ i, p i ∈ L i)
    (hp' : ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → p i ≠ p j) : J.Solved := by
  let f (j) := if hj : j ∈ R then p ⟨j,hj⟩ else g j hj
  have h1 (i : ↥R) : f i.val = p i := dite_eq_left i.property
  have h2 (j) (hj : j ∉ R) : f j = g j hj := dite_eq_right hj
  have hmix (i : ↥R) (j) (hj : j ∉ R) (h : (J.edges i.val ∩ J.edges j).Nonempty) :
      f i.val ≠ f j := by
    rw [h1,h2 _ hj]
    exact fun he => havoid i j hj h (he ▸ hp i)
  have good (i j) (hne : i ≠ j) (h : (J.edges i ∩ J.edges j).Nonempty) : f i ≠ f j := by
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ R
      · rw [h1 ⟨i,hi⟩,h1 ⟨j,hj⟩]
        exact hp' _ _ (fun he => hne (congrArg Subtype.val he)) (hH _ _ h)
      · exact hmix ⟨i,hi⟩ j hj h
    · by_cases hj : j ∈ R
      · exact (hmix ⟨j,hj⟩ i hi (by rw [inter_comm]; exact h)).symm
      · rw [h2 _ hi,h2 _ hj]
        exact hg' _ _ _ _ hne h
  refine ⟨fun i => f i.val,?_,fun i j h => good _ _ (fun he => h (Subtype.ext he))⟩
  intro i
  change f i.val ∈ J.lists i.val
  by_cases hi : i.val ∈ R
  · rw [h1 ⟨i.val,hi⟩]
    exact hL _ (hp _)
  · rw [h2 _ hi]
    exact hg _ _

theorem extend_result {V B : Type} [DecidableEq V] [DecidableEq J.Row]
    (R : Finset J.Row) (g : ∀ i, i ∉ R → J.Colour)
    (hg : ∀ i hi, g i hi ∈ J.lists i)
    (hg' : ∀ i hi j hj, i ≠ j → (J.edges i ∩ J.edges j).Nonempty → g i hi ≠ g j hj)
    {H : ↥R → Finset V} {D : V → Finset B} {P : V → Finset J.Colour}
    {L : ↥R → Finset J.Colour} {e : B ↪ J.Colour}
    (hH : ∀ i j : ↥R, (J.edges i.val ∩ J.edges j.val).Nonempty → (H i ∩ H j).Nonempty)
    (hL : ∀ i : ↥R, L i ⊆ J.lists i.val)
    (havoid : ∀ i : ↥R, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty → g j hj ∉ L i)
    (hR : Result H D P L e) : J.Solved := by
  obtain ⟨p,hp,hp',_⟩ := hR
  exact J.extend_plain R g hg hg' hH hL havoid p hp hp'

/-- A subcase of the target on the reduced instance itself, with
nonzero list errors and overlap. The available common entries are
read directly from the original lists. -/
theorem solve_local {B : Type} [Fintype B] [DecidableEq B]
    {E K h a b l w : ℕ} (e : B ↪ J.Colour)
    (D : Fin n → Finset B) (P : Fin n → Finset J.Colour)
    (ht : 0 < t)
    (hP : Private.Bounds J.edges P J.lists t h a b l K)
    (hdis : ∀ v c, e c ∉ P v)
    (hE : E ≤ K) (hD : ∀ v, t*n ≤ deg J.edges v + E)
    (hb : ∀ v, deg J.edges v ≤ (D v).card + 2 * (P v).card + E ∧
      (D v).card + 2 * (P v).card ≤ deg J.edges v + E)
    (hs : 2 * Fintype.card J.Row ≤ ∑ v, ((D v).card + 2 * (P v).card))
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ J.edges i ∧ e c ∉ J.lists i).card ≤ w)
    (he : ∀ c, (column D c).card % 2 = 0 ∧
      2 * (E + Fintype.card B + w) ≤ t * (column D c).card)
    (hcut : 8 * E + 2 * Fintype.card B ≤ t*n) : J.Solved := by
  classical
  let W (i) := univ.filter fun c => e c ∈ J.lists i
  have hl (i) (c) (hc : c ∈ W i) : e c ∈ J.lists i := (mem_filter.mp hc).2
  have hw (v) (c) (hc : c ∈ D v) :
      (univ.filter fun i => v ∈ J.edges i ∧ c ∉ W i).card ≤ w := by
    simpa [W] using hx v c hc
  obtain ⟨f,hf,hf',_⟩ := mixed_small_common J.edges D W P J.lists e ht hP hl hdis hE
    (by simpa using hD) hb hs hw he (by simpa using hcut)
  exact ⟨fun i => f i.val,fun i => hf i.val,fun i j h => hf' _ _ (fun he => h (Subtype.ext he))⟩

end ListEFL.Instance
