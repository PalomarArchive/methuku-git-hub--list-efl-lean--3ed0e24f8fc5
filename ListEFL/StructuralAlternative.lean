module

public import ListEFL.PairRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

@[expose] public section

section LowVariation
/-! # Averaging the minimizing palettes at small variation -/
namespace ListEFL.Instance
open Finset
variable {n t : ℕ} (P : Instance n t)

/-- Cost of taking the palette at x as the common centre, measured
against all the minimizing palettes. -/
noncomputable def centerGap (x : Fin n) : ℝ :=
  ∑ y, (t : ℝ) * distance (P.center x) (P.center y)

noncomputable def localCost (x : Fin n) : ℝ := P.starCost x (P.center x)

theorem localCost_eq (hn : 0 < n) (ht : 0 < t) (x : Fin n) :
    P.localCost x = P.variation x * ((t*n : ℕ) : ℝ)^2 := by
  rw [variation, div_mul_cancel₀ _ (by positivity)]
  rfl

theorem centerGap_total : (∑ x, P.centerGap x) ≤ 2 * ∑ x, P.localCost x := by
  let f := fun x y => ∑ j, (distance (P.position x y j) (P.center x) : ℝ)
  have hf (x) : P.localCost x = ∑ y ∈ univ.erase x, f x y := by
    rw [localCost, P.starCost_eq x (P.center_card _)]
    simp only [f,Nat.cast_sum]
  have h (x) : P.centerGap x ≤ ∑ y ∈ univ.erase x, (f x y + f y x) := by
    unfold centerGap
    rw [← sum_erase_add _ (fun y => (t : ℝ) * distance (P.center x) (P.center y))
      (mem_univ x), show (t : ℝ) * distance (P.center x) (P.center x) = 0 by simp [distance], add_zero]
    refine sum_le_sum fun y _ => ?_
    unfold f
    rw [P.position_symm y x, ← sum_add_distrib]
    have he : (t : ℝ) * distance (P.center x) (P.center y) =
        ∑ _j : Fin t, (distance (P.center x) (P.center y) : ℝ) := by simp
    rw [he]
    refine sum_le_sum fun j _ => ?_
    have ht := distance_triangle (P.center x) (P.position x y j) (P.center y)
    rwa [show distance (P.center x) (P.position x y j) =
      distance (P.position x y j) (P.center x) by unfold distance; rw [add_comm]] at ht
  refine (sum_le_sum (s := univ) fun x _ => h x).trans_eq ?_
  simp only [sum_add_distrib, hf]
  rw [← swap_sum f, two_mul]

theorem common_from_center (w : Fin n) :
    P.commonCost (P.center w) ≤ (∑ x, P.localCost x) + n * P.centerGap w := by
  unfold commonCost centerGap
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [localCost, P.starCost_eq x (P.center_card _), P.starCost_eq x (P.center_card _)]
  simp only [Nat.cast_sum]
  have h := sum_le_sum (s := univ.erase x) fun y _ => sum_le_sum (s := univ) fun j _ =>
    distance_triangle (P.position x y j) (P.center x) (P.center w)
  rw [show distance (P.center w) (P.center x) =
      distance (P.center x) (P.center w) by unfold distance; rw [add_comm]]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at h
  refine h.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) _)
  exact_mod_cast (card_le_card (erase_subset x univ)).trans_eq (by simp)

/-- The total ordered cost of one N-set is at most three times the total
cost of the independent minimizers. -/
theorem low_variation (hn : 0 < n) (ht : 0 < t) :
    ∃ A : Finset P.Colour, A.card = t*n ∧
      P.commonCost A ≤ 3 * (∑ x, P.variation x) * ((t*n : ℕ) : ℝ)^2 := by
  have hu : (univ : Finset (Fin n)).Nonempty := ⟨⟨0,hn⟩, mem_univ _⟩
  obtain ⟨w,_,hw⟩ := exists_min_image univ P.centerGap hu
  have h := sum_le_sum hw
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  refine ⟨P.center w,P.center_card w,?_⟩
  have hcost : (∑ x, P.localCost x) = (∑ x, P.variation x) * ((t*n : ℕ) : ℝ)^2 := by
    simp_rw [P.localCost_eq hn ht, ← sum_mul]
  linarith only [P.common_from_center w,hcost,h,P.centerGap_total]

noncomputable def high (r : ℝ) := univ.filter fun x => r ≤ P.variation x

/-- If the high-variation vertices are scarce, the total variation is small. -/
theorem sparse_high (hn : 0 < n) (ht : 0 < t) {r : ℝ}
    (h : ((P.high r).card : ℝ) < r * n) : (∑ x, P.variation x) < 3 * r * n := by
  have hs : ∀ x ∈ univ, P.variation x ≤ r + if r ≤ P.variation x then (2:ℝ) else 0 := by
    intro x _
    have hr : 0 ≤ r := (pos_of_mul_pos_left
      ((Nat.cast_nonneg _).trans_lt h) (by positivity : (0:ℝ) ≤ n)).le
    split
    · linarith only [hr,(P.variation_bounds hn ht x).2]
    · rename_i h'
      linarith
  have hu := sum_le_sum hs
  rw [sum_add_distrib, ← sum_filter, sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      card_univ,Fintype.card_fin] at hu
  unfold high at h
  linarith only [h,hu]

end ListEFL.Instance
end LowVariation

section Alternatives
/-! # The finite alternatives in Section 5 -/
namespace ListEFL.Instance
open Finset
variable {n t : ℕ} (P : Instance n t)

/-- Ordered positions include both orientations and all vacancies.
By commonCost_split this controls both terms of the common-palette case. -/
def Common (η : ℝ) : Prop :=
  ∃ T : Finset P.Colour, T.card = t*n ∧
    P.commonCost T ≤ η * n * ((t*n : ℕ) : ℝ)^2

/-- The common set has size at most (1−ε)N. The second error counts
both the symmetric differences and the private intersections. -/
def Mixed (ε η : ℝ) : Prop :=
  (missing P.edges univ t : ℝ) ≤ η * n * (t*n : ℕ) ∧
    ∃ A V, (∀ x, Disjoint A (V x)) ∧ (A.card : ℝ) ≤ (1-ε) * (t*n : ℕ) ∧
      P.templateCost A V ≤ η * n * ((t*n : ℕ) : ℝ)^2

/-- The parameters in (5.3) are r = κ, δ₀ = κ/100 and γ = δ₀ τ. -/
def FractionalCase (κ τ : ℝ) : Prop :=
  κ * n ≤ ((P.high κ).card : ℝ) ∧ P.HasWeights (κ/100) τ

theorem common_of_sparse (hn : 0 < n) (ht : 0 < t) {κ η : ℝ} (hκ : 9 * κ ≤ η)
    (h : ((P.high κ).card : ℝ) < κ * n) : P.Common η := by
  obtain ⟨T,ht',hc⟩ := P.low_variation hn ht
  refine ⟨T,ht',hc.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))⟩
  linarith only [P.sparse_high hn ht h, mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg (α := ℝ) n)]

/-- A quantitative trichotomy. The tolerance η controls the common case,
whereas τ can be much smaller and controls the mixed case. -/
theorem alternatives (hn : 4 ≤ n) (ht : 0 < t) {κ τ ε η : ℝ}
    (hκ : 0 < κ) (hκ' : κ < 1/10) (hτ : 0 < τ) (hε : 0 < ε)
    (hs : 9 * κ ≤ η) (ha : 5600 * τ + 2 * ε ≤ η) :
    P.Common η ∨ P.Mixed ε (2800 * τ) ∨ P.FractionalCase κ τ := by
  have hn' : 0 < n := by omega
  by_cases hh : κ * n ≤ ((P.high κ).card : ℝ)
  · rcases P.fractional_or_prices hn' ht (δ := κ/100) (by positivity) (by linarith only [hκ']) hτ
      with hw | hD
    · exact Or.inr (Or.inr ⟨hh,hw⟩)
    obtain ⟨D⟩ := hD
    obtain ⟨hm,A,V,hd,hc⟩ := D.mixed_approximation hn ht hτ
    rcases le_total ((1-ε) * (t*n : ℕ) : ℝ) (A.card : ℝ) with hA | hA
    · obtain ⟨T,ht',he⟩ := P.collapse hn' V hε.le hA
      refine Or.inl ⟨T,ht',?_⟩
      have h₁ := mul_le_mul_of_nonneg_right ha
        (show 0 ≤ (n : ℝ) * ((t*n : ℕ) : ℝ)^2 by positivity)
      linarith only [h₁,hc,he]
    · refine Or.inr (Or.inl ⟨?_,A,V,hd,hA,?_⟩)
      · have h₁ : 0 ≤ (n : ℝ) * τ * (t*n : ℕ) := by positivity
        linarith only [h₁,hm]
      · linarith only [hc]
  · exact Or.inl (P.common_of_sparse hn' ht hs (lt_of_not_ge hh))

theorem mixed_mono {ε a b : ℝ} (h : a ≤ b) (hm : P.Mixed ε a) : P.Mixed ε b := by
  obtain ⟨h₀,A,V,hd,hA,h₁⟩ := hm
  have hs := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)
  exact ⟨h₀.trans (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)),
    A,V,hd,hA,h₁.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))⟩

end ListEFL.Instance
end Alternatives

section TheoremF
/-! # Theorem 5.1 on sequences of the reduced instances

The common and mixed costs are measured on all directed positions,
including vacancies. The shrinking tolerance is fixed as 1/(j+1).
In the third alternative the same two positive parameters work at
every index of the chosen subsequence.
-/
namespace ListEFL

noncomputable def tolerance (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem tolerance_pos (j : ℕ) : 0 < tolerance j := by unfold tolerance; positivity

/-- Given arbitrarily late witnesses at every scale, choose them in order. -/
private theorem diagonal {T : ℕ → ℕ → Prop} (h : ∀ j k, ∃ i, k ≤ i ∧ T i j) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, T (f j) j := by
  choose g hg using h
  let f : ℕ → ℕ := Nat.rec (g 0 0) (fun j i => g (j+1) (i+1))
  refine ⟨f, strictMono_nat_of_lt_succ (fun j => (hg (j+1) (f j + 1)).1), ?_⟩
  intro j
  cases j with
  | zero => exact (hg 0 0).2
  | succ j => exact (hg (j+1) (f j + 1)).2

variable {m b : ℕ → ℕ}

/-- The three alternatives of Section 5, in the precise setting obtained
from a counterexample sequence. The order only needs to be eventually
at least four, and there is no upper bound on b (the multiplicity). -/
theorem theorem_F (P : ∀ j, Instance (m j) (b j))
    (hn : ∃ k, ∀ i, k ≤ i → 4 ≤ m i ∧ 0 < b i) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ((∀ j, (P (f j)).Common (tolerance j)) ∨
      (∃ ε : ℝ, 0 < ε ∧ ∀ j, (P (f j)).Mixed ε (tolerance j)) ∨
      (∃ κ τ : ℝ, 0 < κ ∧ κ < 1/10 ∧ 0 < τ ∧ τ ≤ 1 ∧
        ∀ j, (P (f j)).FractionalCase κ τ)) := by
  by_cases hC : ∀ j k : ℕ, ∃ i, k ≤ i ∧ (P i).Common (tolerance j)
  · obtain ⟨f,hf,h⟩ := diagonal (T := fun i j => (P i).Common (tolerance j)) hC
    exact ⟨f,hf,Or.inl h⟩
  push Not at hC
  obtain ⟨j₀,k₀,hC⟩ := hC
  let η := tolerance j₀
  have hη : 0 < η := tolerance_pos _
  let ε := η/4
  have hε : 0 < ε := by unfold ε; positivity
  by_cases hM : ∀ j k : ℕ, ∃ i, k ≤ i ∧ (P i).Mixed ε (tolerance j)
  · obtain ⟨f,hf,h⟩ := diagonal (T := fun i j => (P i).Mixed ε (tolerance j)) hM
    exact ⟨f,hf,Or.inr (Or.inl ⟨ε,hε,h⟩)⟩
  push Not at hM
  obtain ⟨j₁,k₁,hM⟩ := hM
  obtain ⟨k₂,hn⟩ := hn
  let κ := min (η/9) (1/20)
  let τ := min (min (η/11200) (tolerance j₁ / 2800)) 1
  have hκ : 0 < κ := by unfold κ; positivity
  have hκ' : κ < 1/10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hs : 9 * κ ≤ η := by
    linarith only [show κ ≤ η/9 from min_le_left _ _]
  have hτ : 0 < τ := by
    have := tolerance_pos j₁
    unfold τ
    positivity
  have ha : 5600 * τ + 2 * ε ≤ η := by
    unfold ε
    linarith only [show τ ≤ η/11200 from (min_le_left _ _).trans (min_le_left _ _)]
  have hb : 2800 * τ ≤ tolerance j₁ := by
    linarith only [show τ ≤ tolerance j₁ / 2800 from (min_le_left _ _).trans (min_le_right _ _)]
  let f := fun i => k₀ + k₁ + k₂ + i
  refine ⟨f,fun _ _ h => Nat.add_lt_add_left h _, Or.inr
    (Or.inr ⟨κ,τ,hκ,hκ',hτ,min_le_right _ _,?_⟩)⟩
  intro j
  obtain ⟨hm,ht⟩ := hn (f j) (by unfold f; omega)
  rcases (P (f j)).alternatives hm ht hκ hκ' hτ hε hs ha with hc | hm' | hw
  · exact (hC (f j) (by unfold f; omega) hc).elim
  · exact (hM (f j) (by unfold f; omega) ((P (f j)).mixed_mono hb hm')).elim
  · exact hw

end ListEFL
end TheoremF

section Completion
/-! # The three integral tasks left after Theorem 5.1

Each task asks for one colourable instance on every sequence of the
specified kind. No integral task is assumed by the structural theorem.
-/
namespace ListEFL
open Finset
namespace Instance
variable {n t : ℕ} (P : Instance n t)

/-- Splitting the directed cost into actual copies, vacant lists and the
private intersections shows explicitly how it controls the hypothesis of M. -/
theorem templateCost_split (A : Finset P.Colour) (V : Fin n → Finset P.Colour) :
    P.templateCost A V =
      ∑ x, ∑ y ∈ univ.erase x,
       ((∑ i ∈ P.pairRows x y, (distance (P.lists i) (A ∪ V x ∪ V y) : ℝ)) +
        (↑(t - (P.pairRows x y).card : ℕ) : ℝ) * (A ∪ V x ∪ V y).card +
        (t : ℝ) * (V x ∩ V y).card) := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_add_distrib, P.sum_position x y (fun L => (distance L (A ∪ V x ∪ V y) : ℝ)),
    sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ, Fintype.card_fin]
  simp only [distance, empty_sdiff, card_empty, sdiff_empty, zero_add]

end Instance

/-- The sequence form needed from Theorem 9.1. -/
def CommonCompletion : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    (∀ j, (P j).Common (tolerance j)) → ∃ j, (P j).Solved

/-- The sequence form needed from Theorem 10.1. -/
def MixedCompletion : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    ∀ ε : ℝ, 0 < ε → (∀ j, (P j).Mixed ε (tolerance j)) → ∃ j, (P j).Solved

/-- The sequence form needed from Theorem 7.1. -/
def FractionalCompletion : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    ∀ κ τ : ℝ, 0 < κ → κ < 1/10 → 0 < τ → τ ≤ 1 →
    (∀ j, (P j).FractionalCase κ τ) → ∃ j, (P j).Solved

/-- A proof of the main theorem is equivalent to the three remaining
integral tasks. Neither side of the equivalence is proved in isolation. -/
theorem bounded_iff_completions :
    BoundedCodegree ↔ CommonCompletion ∧ MixedCompletion ∧ FractionalCompletion := by
  constructor
  · rintro ⟨N,hN⟩
    have aux (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j))
        (h : ∀ j, j+1 ≤ m j ∧ 1 ≤ b j) : ∃ j, (P j).Solved := by
      obtain ⟨hm,hb⟩ := h N
      exact ⟨N, (abstract_iff_finite (by omega : 0 < m N) hb).mp
        (hN (m N) (by omega) _ hb) (P N)⟩
    exact ⟨fun m b P h _ => aux m b P h, fun m b P h _ _ _ => aux m b P h,
      fun m b P h _ _ _ _ _ _ _ => aux m b P h⟩
  · rintro ⟨hC,hM,hB⟩
    by_contra h
    obtain ⟨m,b,P,hp⟩ := obstruction_sequence_iff.mp h
    have hh : ∃ k, ∀ j, k ≤ j → 4 ≤ m j ∧ 0 < b j := by
      refine ⟨3,fun j hj => ?_⟩
      obtain ⟨hm,hb,_⟩ := hp j
      exact ⟨by omega,hb⟩
    obtain ⟨f,hf,hf'⟩ := theorem_F P hh
    have hs (j : ℕ) : j+1 ≤ m (f j) ∧ 1 ≤ b (f j) :=
      ⟨(Nat.succ_le_succ (hf.id_le j)).trans (hp (f j)).1,(hp (f j)).2.1⟩
    have sol : ∃ j, (P (f j)).Solved := by
      rcases hf' with hc | ⟨ε,hε,hm⟩ | ⟨κ,τ,hκ,hκ',hτ,hτ',hw⟩
      · exact hC (m ∘ f) (b ∘ f) (fun j => P (f j)) hs hc
      · exact hM (m ∘ f) (b ∘ f) (fun j => P (f j)) hs ε hε hm
      · exact hB (m ∘ f) (b ∘ f) (fun j => P (f j)) hs κ τ hκ hκ' hτ hτ' hw
    obtain ⟨j,hj⟩ := sol
    exact (hp (f j)).2.2 hj

end ListEFL
end Completion
