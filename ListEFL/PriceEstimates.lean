module

public import ListEFL.FiniteInstances
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section Variation
/-! # Vertex variation and the missing positions in (5.1) and (5.2) -/

namespace ListEFL
open Finset

/-- Cardinality of the symmetric difference. -/
def distance {C : Type} [DecidableEq C] (A B : Finset C) : ℕ :=
  (A \ B).card + (B \ A).card

theorem distance_self_size {C : Type} [DecidableEq C] {A B : Finset C}
    (h : A.card = B.card) : distance A B = 2 * (A \ B).card := by
  unfold distance
  have hh := card_sdiff_eq_card_sdiff_iff.mpr h
  omega

namespace Instance
variable {n t : ℕ} (P : Instance n t)

/-- Actual graph rows at a vertex. -/
def graphStar (x : Fin n) : Finset P.Row :=
  star P.edges (graphRows P.edges univ) x

/-- Each of the t(n−1) pair positions has one list, empty on missing rows.
The second summand accounts for all empty positions without choosing labels. -/
def starCost (x : Fin n) (A : Finset P.Colour) : ℕ :=
  (∑ i ∈ P.graphStar x, distance (P.lists i) A) +
    (t * (n - 1) - (P.graphStar x).card) * (t * n)

theorem exists_center (x : Fin n) : ∃ A : Finset P.Colour, A.card = t * n ∧
    ∀ B : Finset P.Colour, B.card = t * n → P.starCost x A ≤ P.starCost x B := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) P.many)
  have hset : ((univ : Finset P.Colour).powersetCard (t * n)).Nonempty :=
    ⟨P.lists i, mem_powersetCard.mpr ⟨subset_univ _, P.exactLists i⟩⟩
  obtain ⟨A, ha, hmin⟩ := exists_min_image _ (P.starCost x) hset
  exact ⟨A, (mem_powersetCard.mp ha).2, fun B hB =>
    hmin B (mem_powersetCard.mpr ⟨subset_univ _, hB⟩)⟩

/-- One minimizing reference palette at each vertex. -/
noncomputable def center (x : Fin n) := (P.exists_center x).choose

theorem center_card (x : Fin n) : (P.center x).card = t * n := (P.exists_center x).choose_spec.1

theorem center_min (x : Fin n) (A : Finset P.Colour) (hA : A.card = t * n) :
    P.starCost x (P.center x) ≤ P.starCost x A := (P.exists_center x).choose_spec.2 A hA

/-- R(v) from Section 5. -/
noncomputable def variation (x : Fin n) : ℝ :=
  (P.starCost x (P.center x) : ℝ) / ((t * n : ℕ) : ℝ)^2

theorem graphStar_bound (x : Fin n) : (P.graphStar x).card ≤ t * (n - 1) := by
  exact ((P.codeg.mono (show graphRows P.edges univ ⊆ univ from filter_subset _ _)).degree
    (fun i _ => P.size i)) x

theorem starCost_bounds (x : Fin n) :
    (t * (n - 1) - (P.graphStar x).card) * (t * n) ≤ P.starCost x (P.center x) ∧
    P.starCost x (P.center x) ≤ 2 * (t * n)^2 := by
  have hbound := P.graphStar_bound x
  have h' := Nat.mul_le_mul_left t (Nat.sub_le n 1)
  have hsum : (∑ i ∈ P.graphStar x, distance (P.lists i) (P.center x)) ≤
      (P.graphStar x).card * (2 * (t * n)) := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun i _ => ?_
    rw [distance_self_size ((P.exactLists i).trans (P.center_card x).symm)]
    exact Nat.mul_le_mul_left _ ((card_le_card sdiff_subset).trans (P.exactLists i).le)
  have hall := Nat.mul_le_mul_right (t * n) h'
  have hlocal := Nat.mul_le_mul_right (t * n) hbound
  unfold starCost
  rw [Nat.sub_mul]
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at hsum
  rw [← Nat.mul_assoc, Nat.mul_comm 2] at hsum
  constructor
  · omega
  · rw [sq]
    nlinarith only [hsum, hall, hlocal, Nat.sub_add_cancel hlocal]

theorem variation_bounds (hn : 0 < n) (ht : 0 < t) (x : Fin n) :
    0 ≤ P.variation x ∧ P.variation x ≤ 2 := by
  have hp : 0 < ((t * n : ℕ) : ℝ)^2 := by positivity
  unfold variation
  refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  exact_mod_cast (P.starCost_bounds x).2

/-- The local chain of inequalities in (5.2), in integral units. -/
theorem local_variation (x : Fin n) :
    largeDegree P.edges univ x ≤ slack P.edges univ t x ∧
    (slack P.edges univ t x + largeDegree P.edges univ x) * (t * n) ≤
      P.starCost x (P.center x) := by
  have ⟨h, he⟩ := local_slack P.codeg (fun i _ => P.size i) x
  exact ⟨h, he ▸ (P.starCost_bounds x).1⟩

end Instance
end ListEFL
end Variation

section Certificate
/-! # Normalized prices for the fractional alternative -/

namespace ListEFL
open Finset Fractional

namespace Fractional
variable {n N : ℕ} {I C : Type} [Fintype I] [Fintype C] [DecidableEq C]
  {H : I → Finset (Fin n)} {L : I → Finset C}

/-- Omission prices and absolute deviations are both nonnegative. -/
theorem costs_nonneg (hd : DegreeLE H univ N) (L : I → Finset C)
    {z : Fin n × C → ℝ} (hz : ∀ p, 0 ≤ z p) (y : I → ℝ) :
    0 ≤ omitted H L N z ∧ 0 ≤ deviation H L z y := by
  refine ⟨sum_nonneg fun p _ => mul_nonneg (sub_nonneg.mpr ?_) (hz p),
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _⟩
  exact_mod_cast frequency_le hd L p

theorem rescale_costs (H : I → Finset (Fin n)) (L : I → Finset C)
    (N : ℕ) (z : Fin n × C → ℝ) (y : I → ℝ) {a : ℝ} (ha : 0 < a) :
    omitted H L N (fun p => a * z p) + deviation H L (fun p => a * z p) (fun i => a * y i) =
      a * (omitted H L N z + deviation H L z y) := by
  rw [mul_add]
  congr 1
  · unfold omitted
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · unfold deviation
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [← mul_sum, ← mul_sub, abs_mul, abs_of_pos ha]

end Fractional

namespace Instance
variable {n t : ℕ} (P : Instance n t)

/-- Fractional list weights with the small slack proportional to R(v). -/
def HasWeights (δ τ : ℝ) : Prop :=
  ∃ f, Weights P.edges P.lists (t*n) δ (δ*τ) P.variation f

/-- The prices of Theorem 5.1, normalized by t P_R = 1. -/
structure Certificate (τ : ℝ) where
  z : Fin n × P.Colour → ℝ
  y : P.Row → ℝ
  nonneg : ∀ p, 0 ≤ z p
  normalized : (t : ℝ) * (∑ p, P.variation p.1 * z p) = 1
  cost : omitted P.edges P.lists (t*n) z + deviation P.edges P.lists z y < n * τ

/-- The finite dichotomy is valid for every positive τ. In the price
alternative both error terms are individually less than nτ. -/
theorem fractional_or_prices (hn : 0 < n) (ht : 0 < t) {δ τ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hτ : 0 < τ) :
    P.HasWeights δ τ ∨ Nonempty (P.Certificate τ) := by
  rcases weights_or_certificate (Nat.mul_pos ht hn) P.degree P.exactLists hδ hδ' τ P.variation
    with h | ⟨z, y, hz, hlt⟩
  · exact Or.inl h
  obtain ⟨hf, hd⟩ := costs_nonneg P.degree P.lists hz y
  let S := ∑ p, P.variation p.1 * z p
  have hpos : 0 < ((t * n : ℕ) : ℝ) * τ * S := lt_of_le_of_lt (add_nonneg hf hd) hlt
  have hS : 0 < S := pos_of_mul_pos_right hpos (by positivity)
  let a := ((t : ℝ) * S)⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hnrm : (t : ℝ) * (a * S) = 1 := by
    rw [mul_left_comm]
    exact inv_mul_cancel₀ (by positivity : (t : ℝ) * S ≠ 0)
  refine Or.inr ⟨⟨fun p => a * z p, fun i => a * y i, fun p => mul_nonneg ha.le (hz p), ?_, ?_⟩⟩
  · have he : (∑ p, P.variation p.1 * (a * z p)) = a * S := by
      unfold S
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he, hnrm]
  · rw [rescale_costs _ _ _ _ _ ha]
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left hlt ha) ?_
    change a * (((t * n : ℕ) : ℝ) * τ * S) = n * τ
    rw [Nat.cast_mul]
    calc
      _ = ((t : ℝ) * (a * S)) * (n * τ) := by ring
      _ = _ := by rw [hnrm, one_mul]

namespace Certificate
variable {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)

/-- Vertex price q_v in Section 5. -/
noncomputable def q (v : Fin n) : ℝ := (t * n : ℕ) * ∑ c, D.z (v,c)

theorem q_nonneg (v : Fin n) : 0 ≤ D.q v :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => D.nonneg _)

theorem q_mass : (∑ v, D.q v * P.variation v) = n := by
  have h := D.normalized
  rw [Fintype.sum_prod_type] at h
  calc
    _ = (n : ℝ) * (t * ∑ v, ∑ c, P.variation v * D.z (v,c)) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      unfold q
      rw [Nat.cast_mul, ← mul_sum]
      ring
    _ = _ := by rw [h, mul_one]

theorem costs_lt :
    omitted P.edges P.lists (t*n) D.z < n * τ ∧
      deviation P.edges P.lists D.z D.y < n * τ := by
  obtain ⟨hf, hd⟩ := costs_nonneg P.degree P.lists D.nonneg D.y
  constructor <;> linarith only [hf, hd, D.cost]

end Certificate
end Instance
end ListEFL
end Certificate

section PriceError
/-! # From separation to the total error of graph positions -/

namespace ListEFL
open Finset
variable {C : Type} [Fintype C] [DecidableEq C]

/-- Distance of the nonnegative entry prices to the vector which charges
the full price uniformly to the given list. Scaled by the list length. -/
noncomputable def entryError (N : ℕ) (u : C → ℝ) (A : Finset C) : ℝ :=
  ∑ c, |N * u c - if c ∈ A then (∑ d, u d) else 0|

/-- The row centre cancels at a cost of at most a factor of two. -/
theorem entry_error_bound {N : ℕ} {u : C → ℝ} (hu : ∀ c, 0 ≤ u c)
    {A : Finset C} (ha : A.card = N) (y : ℝ) :
    entryError N u A ≤ 2 * N *
      ((∑ c ∈ A, |u c - y|) + ∑ c ∈ univ \ A, u c) := by
  let v := fun c => if c ∈ A then y else 0
  let p := ∑ c, u c
  have hv : (∑ c, v c) = (N : ℝ) * y := by simp [v, sum_ite_mem, ha]
  have he : (∑ c, |u c - v c|) = (∑ c ∈ A, |u c - y|) + ∑ c ∈ univ \ A, u c := by
    rw [← sum_sdiff (subset_univ A), add_comm]
    congr 1
    · exact sum_congr rfl fun c hc => by rw [show v c = y from ite_eq_left hc]
    · refine sum_congr rfl fun c hc => ?_
      rw [show v c = 0 from ite_eq_right (mem_sdiff.mp hc).2, sub_zero, abs_of_nonneg (hu c)]
  have hd : |(N : ℝ) * y - p| ≤ ∑ c, |u c - v c| := by
    unfold p
    rw [abs_sub_comm, ← hv, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hpoint (c : C) : |(N : ℝ) * u c - if c ∈ A then p else 0| ≤
      (N : ℝ) * |u c - v c| + if c ∈ A then |(N : ℝ) * y - p| else 0 := by
    by_cases hc : c ∈ A
    · simp only [v, ite_eq_left hc]
      have := abs_sub_le ((N : ℝ) * u c) ((N : ℝ) * y) p
      rwa [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at this
    · simp [hc, v, abs_mul]
  refine (sum_le_sum (s := univ) fun c _ => hpoint c).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ha, ← he]
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) N)]

namespace Instance.Certificate
variable {n t : ℕ} {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)
open Fractional

/-- Z_e(c) in the proof of Theorem 5.1. -/
noncomputable def price (i : P.Row) (c : P.Colour) :=
  ∑ x ∈ P.edges i, D.z (x,c)

theorem price_nonneg (i : P.Row) (c : P.Colour) : 0 ≤ D.price i c :=
  sum_nonneg fun _ _ => D.nonneg _

/-- Omission prices on the graph rows only. -/
noncomputable def graphOmissions : ℝ :=
  ∑ i ∈ graphRows P.edges univ, ∑ c ∈ univ \ P.lists i, D.price i c

/-- Total price of the empty graph positions, counted at both endpoints. -/
noncomputable def emptyPrice : ℝ :=
  ∑ p : Fin n × P.Colour,
    ((t * (n - 1) : ℕ) - (P.graphStar p.1).card : ℝ) * D.z p

theorem empty_nonneg : 0 ≤ D.emptyPrice := by
  refine sum_nonneg fun p _ => mul_nonneg (sub_nonneg.mpr ?_) (D.nonneg _)
  exact_mod_cast P.graphStar_bound p.1

private theorem omissions_count (x : Fin n) (c : P.Colour) :
    (∑ i ∈ graphRows P.edges univ, if c ∈ univ \ P.lists i then
      (if x ∈ P.edges i then D.z (x,c) else 0) else 0) =
        (((P.graphStar x).card : ℝ) - ((P.graphStar x).filter fun i => c ∈ P.lists i).card) *
          D.z (x,c) := by
  classical
  let S := (P.graphStar x).filter fun i => c ∈ P.lists i
  have hp : S ⊆ P.graphStar x := filter_subset _ _
  calc
    _ = ∑ _i ∈ P.graphStar x \ S, D.z (x,c) := by
      rw [← sum_filter, ← sum_filter]
      have hs : ((graphRows P.edges univ).filter fun i => c ∈ univ \ P.lists i).filter
          (fun i => x ∈ P.edges i) = P.graphStar x \ S := by
        ext i
        simp [S, graphStar]
        tauto
      rw [hs]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hp, Nat.cast_sub (card_le_card hp)]

theorem graph_omissions_eq :
    D.graphOmissions = ∑ p : Fin n × P.Colour,
      (((P.graphStar p.1).card : ℝ) - ((P.graphStar p.1).filter
        fun i => p.2 ∈ P.lists i).card) * D.z p := by
  unfold graphOmissions price
  rw [Fintype.sum_prod_type]
  have hsum (i : P.Row) :
      (∑ c ∈ univ \ P.lists i, ∑ x ∈ P.edges i, D.z (x,c)) =
        ∑ x : Fin n, ∑ c : P.Colour, if c ∈ univ \ P.lists i then
          (if x ∈ P.edges i then D.z (x,c) else 0) else 0 := by
    rw [sum_comm (s := univ)]
    have he (c : P.Colour) : (∑ x : Fin n, if c ∈ univ \ P.lists i then
        (if x ∈ P.edges i then D.z (x,c) else 0) else 0) =
        if c ∈ univ \ P.lists i then ∑ x ∈ P.edges i, D.z (x,c) else 0 := by
      by_cases hc : c ∈ univ \ P.lists i
      · simp only [ite_eq_left hc, sum_ite_mem, univ_inter]
      · simp only [ite_eq_right hc, sum_const_zero]
    simp_rw [he]
    rw [sum_ite_mem, univ_inter]
  simp_rw [hsum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun c _ => D.omissions_count x c

theorem omissions_bound :
    D.graphOmissions + D.emptyPrice ≤ 2 * omitted P.edges P.lists (t*n) D.z := by
  rw [D.graph_omissions_eq, emptyPrice, omitted, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun p _ => ?_
  obtain ⟨x, c⟩ := p
  have hle := listed_deficit P.codeg (fun i _ => P.size i) P.lists x c
  have hg := (card_filter_le (P.graphStar x) (fun i => c ∈ P.lists i)).trans (P.graphStar_bound x)
  have hf := frequency_le P.degree P.lists (x,c)
  have hcast := (Nat.cast_le (α := ℝ)).mpr hle
  change ((↑(t * (n-1) - ((P.graphStar x).filter fun i => c ∈ P.lists i).card) : ℝ)) ≤
    (↑(2 * (t * n - frequency P.edges P.lists (x,c))) : ℝ) at hcast
  rw [Nat.cast_sub hg, Nat.cast_mul (m := 2), Nat.cast_ofNat, Nat.cast_sub hf] at hcast
  dsimp only
  linarith only [mul_le_mul_of_nonneg_right hcast (D.nonneg (x,c))]

end Instance.Certificate
end ListEFL
end PriceError

section TotalError
/-! # Total error over all pair positions, with the normalization of Section 5 -/

namespace ListEFL.Instance.Certificate
open Finset Fractional
variable {n t : ℕ} {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)

/-- Total of E over all unordered pair positions. The outer N converts the
per-row estimate to the scale of b and q, and the empty rows cost N² times
their endpoint prices. -/
noncomputable def totalError : ℝ :=
  ((t*n : ℕ) : ℝ) * ((∑ i ∈ graphRows P.edges univ, entryError (t*n) (D.price i) (P.lists i))
    + ((t*n : ℕ) : ℝ) * D.emptyPrice)

theorem totalError_bound :
    D.totalError ≤ 2 * ((t*n : ℕ) : ℝ)^2 *
      (deviation P.edges P.lists D.z D.y + 2 * omitted P.edges P.lists (t*n) D.z) := by
  let N : ℝ := (t*n : ℕ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have he := sum_le_sum (s := graphRows P.edges univ) fun i _ =>
    entry_error_bound (D.price_nonneg i) (P.exactLists i) (D.y i)
  rw [← mul_sum, sum_add_distrib] at he
  have hd : (∑ i ∈ graphRows P.edges univ, ∑ c ∈ P.lists i, |D.price i c - D.y i|) ≤
      deviation P.edges P.lists D.z D.y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  have he' : (∑ i ∈ graphRows P.edges univ, entryError (t*n) (D.price i) (P.lists i)) +
      N * D.emptyPrice ≤ 2 * N *
        (deviation P.edges P.lists D.z D.y + 2 * omitted P.edges P.lists (t*n) D.z) := by
    have hs := mul_le_mul_of_nonneg_left (add_le_add hd D.omissions_bound) (show 0 ≤ 2 * N by positivity)
    have h₀ := mul_nonneg hN D.empty_nonneg
    unfold graphOmissions at hs
    unfold N at *
    linarith only [he, hs, h₀]
  exact (mul_le_mul_of_nonneg_left he' hN).trans_eq (by unfold N; ring)

/-- Quantitative version of the little-oh estimate before (5.4). -/
theorem totalError_lt (hn : 0 < n) (ht : 0 < t) :
    D.totalError < 4 * ((t*n : ℕ) : ℝ)^2 * (n * τ) := by
  have h := costs_nonneg P.degree P.lists D.nonneg D.y
  have h' : deviation P.edges P.lists D.z D.y + 2 * omitted P.edges P.lists (t*n) D.z <
      2 * (n * τ) := by linarith only [h.2, D.cost]
  have hm := mul_lt_mul_of_pos_left h' (show 0 < 2 * ((t*n : ℕ) : ℝ)^2 by positivity)
  exact D.totalError_bound.trans_lt (hm.trans_eq (by ring))

end ListEFL.Instance.Certificate
end TotalError

section Anchor
/-! # The pair comparison underlying (5.4)

Fix a real row on wx as the reference palette. For a name outside the
reference palette, compare the targets for wy and xy. The y contribution
cancels. The argument works for either ordering of the two prices.
-/

namespace ListEFL.Anchor
open Finset
variable {C : Type} [Fintype C] [DecidableEq C]

/-- Error of one pair position, also defined for an empty list. -/
noncomputable def error (u v : C → ℝ) (a b : ℝ) (L : Finset C) : ℝ :=
  ∑ c, |u c + v c - if c ∈ L then a + b else 0|

theorem error_nonneg (u v : C → ℝ) (a b : ℝ) (L : Finset C) :
    0 ≤ error u v a b L := sum_nonneg fun _ _ => abs_nonneg _

private theorem scalar {a b d p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (β : ℝ) (hβ : β = b + d ∨ β = 0) :
    min a |a - b| ≤ |p + r - (a + d)| + |q + r - β| + |p + q - 0| := by
  have h : min a |a - b| ≤ |a + d - β| := by
    rcases hβ with rfl | rfl
    · rw [add_sub_add_right_eq_sub]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans ((by linarith : a ≤ a + d - 0).trans (le_abs_self _))
  refine h.trans (abs_le.mpr ?_)
  have h₁ := le_abs_self (p + r - (a + d))
  have h₂ := neg_le_abs (p + r - (a + d))
  have h₃ := le_abs_self (q + r - β)
  have h₄ := neg_le_abs (q + r - β)
  have h₅ := le_abs_self (p + q - 0)
  constructor <;> linarith

/-- Compare one pair of positions wy and xy to a real anchor on wx.
Each colour of A outside the reference set is charged directly, regardless
of whether it is also in B. -/
theorem outside {a b d : ℝ} {u v : C → ℝ} (w : C → ℝ)
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hd : 0 ≤ d)
    (A B T : Finset C) :
    min a |a - b| * ((A \ T).card : ℝ) ≤
      error u w a d A + error v w b d B + error u v a b T := by
  unfold error
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
  refine le_trans (b := ∑ c ∈ A \ T,
      (|u c + w c - if c ∈ A then a+d else 0| +
       |v c + w c - if c ∈ B then b+d else 0| +
       |u c + v c - if c ∈ T then a+b else 0|)) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity))
  refine sum_le_sum fun c hc => ?_
  obtain ⟨ha, ht⟩ := mem_sdiff.mp hc
  rw [ite_eq_left ha, ite_eq_right ht]
  apply scalar (hu c) (hv c) hd
  split <;> simp

/-- Empty positions have full error. A real position has symmetric
difference twice its outside count. This yields 2 in place of 4 locally. -/
theorem compare {a b d : ℝ} {u v w : C → ℝ}
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hw : ∀ c, 0 ≤ w c) (hd : 0 ≤ d)
    (A B T : Finset C) (hsize : A.card = T.card ∨ A = ∅)
    (hmass : ∑ c, u c = (T.card : ℝ) * a) :
    min a |a - b| * (distance A T : ℝ) ≤
      2 * (error u w a d A + error v w b d B + error u v a b T) := by
  rcases hsize with hs | rfl
  · rw [distance_self_size hs, Nat.cast_mul, Nat.cast_ofNat, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (outside w hu hv hd A B T) (by norm_num)
  · have he : error u w a d ∅ = T.card * a + ∑ c, w c := by
      unfold error
      simp only [notMem_empty, ite_false, sub_zero]
      rw [← hmass, ← sum_add_distrib]
      exact sum_congr rfl fun c _ => abs_of_nonneg (add_nonneg (hu c) (hw c))
    have hl := mul_le_mul_of_nonneg_right (min_le_left a |a-b|) (Nat.cast_nonneg (α := ℝ) T.card)
    have hw' : 0 ≤ ∑ c, w c := sum_nonneg fun c _ => hw c
    have h₁ := error_nonneg u w a d ∅
    have h₂ := error_nonneg v w b d B
    have h₃ := error_nonneg u v a b T
    simp only [distance, empty_sdiff, card_empty, sdiff_empty, zero_add]
    linarith only [hl, hw', h₁, h₂, h₃, he]

/-- A parallel row is compared directly with the anchor. -/
theorem parallel {a b : ℝ} (hb : 0 ≤ b)
    (u v : C → ℝ) (A T : Finset C) :
    min a |a - b| * (distance A T : ℝ) ≤ error u v a b A + error u v a b T := by
  have h : min a |a - b| ≤ a + b := (min_le_left _ _).trans (by linarith)
  refine (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans ?_
  have he (S : Finset C) : (a+b) * (S.card : ℝ) =
      ∑ c : C, if c ∈ S then a+b else 0 := by
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]
  unfold distance error
  rw [Nat.cast_add, mul_add, he, he, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  by_cases hA : c ∈ A <;> by_cases hT : c ∈ T <;> simp [hA, hT] <;>
    linarith [le_abs_self (u c + v c), neg_le_abs (u c + v c - (a+b)),
      abs_nonneg (u c + v c - (a+b)), abs_nonneg (u c + v c)]

/-- Summed version of (5.4) before minimizing over palettes. K indexes
matched positions at third vertices. J indexes the positions parallel to
the anchor. The last coefficient is |K|+|J| = t(n−1) in the application. -/
theorem sum_positions {K J : Type} (s : Finset K) (r : Finset J)
    {a b : ℝ} {d : K → ℝ} {u v : C → ℝ} {w : K → C → ℝ}
    (hb : 0 ≤ b) (hd : ∀ i ∈ s, 0 ≤ d i)
    (hu : ∀ c, 0 ≤ u c) (hv : ∀ c, 0 ≤ v c) (hw : ∀ i ∈ s, ∀ c, 0 ≤ w i c)
    (A B : K → Finset C) (D : J → Finset C) (T : Finset C)
    (hsize : ∀ i ∈ s, (A i).card = T.card ∨ A i = ∅)
    (hmass : ∑ c, u c = (T.card : ℝ) * a) :
    min a |a - b| * ((∑ i ∈ s, (distance (A i) T : ℝ)) + (∑ j ∈ r, (distance (D j) T : ℝ))) ≤
      2 * ((∑ i ∈ s, error u (w i) a (d i) (A i)) +
        (∑ j ∈ r, error u v a b (D j)) + (∑ i ∈ s, error v (w i) b (d i) (B i)) +
        ((s.card : ℝ) + r.card) * error u v a b T) := by
  have hs := sum_le_sum fun i hi =>
    compare (a := a) (b := b) hu hv (hw i hi) (hd i hi) (A i) (B i) T (hsize i hi) hmass
  have hr := sum_le_sum (s := r) fun j _ => parallel (a := a) hb u v (D j) T
  have h₀ := sum_nonneg (s := r) fun j _ => error_nonneg u v a b (D j)
  have h₁ := mul_nonneg (Nat.cast_nonneg (α := ℝ) r.card) (error_nonneg u v a b T)
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hs hr
  linarith only [hs, hr, h₀, h₁]

end ListEFL.Anchor
end Anchor

section Positions
/-! # Realising all pair positions on the labelled multihypergraph -/

namespace ListEFL.Instance
open Finset
variable {n t : ℕ} (P : Instance n t)

/-- Graph rows on the given unordered pair. There are no positions on a loop. -/
def pairRows (x y : Fin n) : Finset P.Row :=
  if x = y then ∅ else (P.graphStar x).filter fun i => y ∈ P.edges i

theorem pairRows_symm (x y : Fin n) : P.pairRows x y = P.pairRows y x := by
  by_cases h : x = y
  · subst y; rfl
  ext i
  simp [pairRows, graphStar, h, Ne.symm h, and_assoc, and_comm, and_left_comm]

theorem pairRows_card (x y : Fin n) : (P.pairRows x y).card ≤ t := by
  by_cases h : x = y
  · simp [pairRows, h]
  refine le_trans (card_le_card ?_) (P.codeg x y h)
  intro i hi
  simp only [pairRows, ite_eq_right h, mem_filter, graphStar, mem_star] at hi
  exact mem_filter.mpr ⟨mem_univ i, hi.1.2, hi.2⟩

theorem edge_eq_pair {x y : Fin n} {i : P.Row} (hi : i ∈ P.pairRows x y) :
    P.edges i = {x,y} := by
  by_cases h : x = y
  · simp [pairRows, h] at hi
  simp only [pairRows, ite_eq_right h, graphStar, mem_filter, mem_star, graphRows] at hi
  exact (eq_of_subset_of_card_le (show ({x,y} : Finset (Fin n)) ⊆ P.edges i from insert_subset hi.1.2 (singleton_subset_iff.mpr hi.2))
    (by rw [hi.1.1.2, card_pair h])).symm

noncomputable def indexPair (s : Finset P.Row) (h : s.card ≤ t) : ↥s ↪ Fin t :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using h))

noncomputable def slots (s : Finset P.Row) (h : s.card ≤ t) : Fin t → Finset P.Colour :=
  Function.extend (P.indexPair s h) (fun i => P.lists i.val) (fun _ => ∅)

private theorem slots_congr {s u : Finset P.Row} (h : s = u) (hs : s.card ≤ t) (hu : u.card ≤ t) :
    P.slots s hs = P.slots u hu := by subst u; rfl

/-- An empty list marks a vacant position. The enumeration is chosen using
the family itself, so exchanging the endpoints preserves all slot labels. -/
noncomputable def position (x y : Fin n) : Fin t → Finset P.Colour :=
  P.slots (P.pairRows x y) (P.pairRows_card x y)

theorem position_symm (x y : Fin n) : P.position x y = P.position y x := by
  exact slots_congr P (P.pairRows_symm x y) _ _

theorem position_size (x y : Fin n) (j : Fin t) :
    (P.position x y j).card = t * n ∨ P.position x y j = ∅ := by
  let g := P.indexPair (P.pairRows x y) (P.pairRows_card x y)
  by_cases h : ∃ i, g i = j
  · obtain ⟨i, rfl⟩ := h
    unfold position slots
    rw [g.injective.extend_apply]
    exact Or.inl (P.exactLists _)
  · exact Or.inr (Function.extend_apply' (f := ⇑g) (fun i : ↥(P.pairRows x y) => P.lists i.val) (fun _ => ∅) _ h)

theorem sum_position {M : Type} [AddCommMonoid M] (x y : Fin n)
    (f : Finset P.Colour → M) :
    (∑ j, f (P.position x y j)) = (∑ i ∈ P.pairRows x y, f (P.lists i)) +
      (t - (P.pairRows x y).card) • f ∅ := by
  let s := P.pairRows x y
  let g := P.indexPair s (P.pairRows_card x y)
  let a := s.attach.image g
  have he : a.card = s.card := (card_image_of_injective _ g.injective).trans card_attach
  rw [← sum_sdiff (subset_univ a), add_comm]
  congr 1
  · unfold a
    rw [sum_image g.injective.injOn, ← sum_attach s (fun i => f (P.lists i))]
    refine sum_congr rfl fun i _ => ?_
    unfold position slots
    rw [g.injective.extend_apply]
  · have h : ∀ j ∈ univ \ a, f (P.position x y j) = f ∅ := by
      intro j hj
      have hn : ¬∃ i, g i = j := fun ⟨i, hi⟩ => (mem_sdiff.mp hj).2
        (mem_image.mpr ⟨i, mem_attach _ _, hi⟩)
      exact congrArg f (Function.extend_apply' (f := ⇑g) (fun i : ↥(P.pairRows x y) => P.lists i.val) (fun _ => ∅) _ hn)
    rw [sum_congr rfl h, sum_const, card_sdiff_of_subset (subset_univ a), he, card_univ,
      Fintype.card_fin]

/-- Each graph edge incident with x has a unique other endpoint. -/
theorem star_partition {M : Type} [AddCommMonoid M] (x : Fin n) (f : P.Row → M) :
    (∑ y ∈ univ.erase x, ∑ i ∈ P.pairRows x y, f i) = ∑ i ∈ P.graphStar x, f i := by
  calc
    _ = ∑ y ∈ univ.erase x, ∑ i ∈ P.graphStar x, if y ∈ P.edges i then f i else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [pairRows, ite_eq_right (Ne.symm (mem_erase.mp hy).1), sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_star.mp hi
      have hx := hi'.2
      have hcard := (mem_filter.mp hi'.1).2
      have he : (univ.erase x) ∩ P.edges i = (P.edges i).erase x := by
        ext y; simp
      rw [sum_ite_mem, he, sum_const, card_erase_of_mem hx, hcard]
      simp

theorem vacancies (x : Fin n) :
    (∑ y ∈ univ.erase x, (t - (P.pairRows x y).card)) =
      t * (n - 1) - (P.graphStar x).card := by
  have hc := P.star_partition x (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at hc
  have h : (∑ y ∈ univ.erase x, (t - (P.pairRows x y).card)) +
      (∑ y ∈ univ.erase x, (P.pairRows x y).card) = t * (n - 1) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ univ.erase x, t :=
        sum_congr rfl fun y _ => Nat.sub_add_cancel (P.pairRows_card x y)
      _ = _ := by rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; simp [mul_comm]
  omega

/-- The omission term in R(x) is exactly the cost of the vacant positions. -/
theorem starCost_eq (x : Fin n) {A : Finset P.Colour} (hA : A.card = t*n) :
    P.starCost x A = ∑ y ∈ univ.erase x, ∑ j, distance (P.position x y j) A := by
  have he : distance (∅ : Finset P.Colour) A = t*n := by simp [distance, hA]
  have hp (y : Fin n) := P.sum_position x y (fun B => distance B A)
  simp only [he, smul_eq_mul] at hp
  simp_rw [hp]
  rw [sum_add_distrib, P.star_partition, ← sum_mul, P.vacancies]
  rfl

end ListEFL.Instance
end Positions

section AnchorEstimate
/-! # The comparison (5.4) on the actual instance -/
namespace ListEFL.Instance.Certificate
open Finset
variable {n t : ℕ} {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)

/-- Endpoint prices, on the scale of (5.4). -/
noncomputable def b (x : Fin n) (c : P.Colour) : ℝ :=
  ((t * n : ℕ) : ℝ)^2 * D.z (x,c)

theorem b_nonneg (x : Fin n) (c : P.Colour) : 0 ≤ D.b x c :=
  mul_nonneg (sq_nonneg _) (D.nonneg _)

theorem sum_b (x : Fin n) : (∑ c, D.b x c) = (t * n : ℕ) * D.q x := by
  unfold b q
  rw [← mul_sum, sq, mul_assoc]

noncomputable def err (x y : Fin n) : Finset P.Colour → ℝ :=
  Anchor.error (D.b x) (D.b y) (D.q x) (D.q y)

noncomputable def pairError (x y : Fin n) : ℝ :=
  ∑ j, D.err x y (P.position x y j)

noncomputable def vertexError (x : Fin n) : ℝ :=
  ∑ y ∈ univ.erase x, D.pairError x y

theorem err_nonneg (x y : Fin n) (T : Finset P.Colour) : 0 ≤ D.err x y T :=
  Anchor.error_nonneg _ _ _ _ _

theorem pair_nonneg (x y : Fin n) : 0 ≤ D.pairError x y :=
  sum_nonneg fun _ _ => D.err_nonneg _ _ _

theorem vertex_nonneg (x : Fin n) : 0 ≤ D.vertexError x :=
  sum_nonneg fun _ _ => D.pair_nonneg _ _

theorem empty_error (x y : Fin n) : D.err x y ∅ = (t * n : ℕ) * (D.q x + D.q y) := by
  unfold err Anchor.error
  simp only [notMem_empty, ite_false, sub_zero]
  rw [mul_add, ← D.sum_b, ← D.sum_b, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => abs_of_nonneg (add_nonneg (D.b_nonneg _ _) (D.b_nonneg _ _))

/-- The fixed-reference estimate with the t positions on each pair.
The reference may be any palette of the right size. -/
theorem compare_star {x y : Fin n} (hxy : x ≠ y)
    {T : Finset P.Colour} (hT : T.card = t*n) :
    min (D.q x) |D.q x - D.q y| * (P.starCost x (P.center x) : ℝ) ≤
     2 * (D.vertexError x + D.vertexError y + (t * n : ℕ) * D.err x y T) := by
  let U := (univ.erase x).erase y
  let J := (univ : Finset (Fin t))
  have hy : y ∈ univ.erase x := mem_erase.mpr ⟨hxy.symm, mem_univ y⟩
  have hsub : U ⊆ univ.erase y := by
    intro a ha
    exact mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_univ _⟩
  have hsize : (↑(U ×ˢ J).card : ℝ) + J.card ≤ ↑(t * n : ℕ) := by
    have h : (U ×ˢ J).card + J.card ≤ t * n := by
      rw [card_product, show J.card = t by simp [J], ← Nat.succ_mul, Nat.mul_comm]
      apply Nat.mul_le_mul_left
      unfold U
      rw [card_erase_of_mem hy, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have := x.isLt
      omega
    exact_mod_cast h
  have h := Anchor.sum_positions (U ×ˢ J) J (a := D.q x) (b := D.q y)
    (d := fun p => D.q p.1) (u := D.b x) (v := D.b y) (w := fun p => D.b p.1)
    (D.q_nonneg y) (fun _ _ => D.q_nonneg _) (D.b_nonneg x) (D.b_nonneg y)
    (fun _ _ => D.b_nonneg _) (fun p => P.position x p.1 p.2)
    (fun p => P.position y p.1 p.2) (P.position x y) T
    (fun p _ => by rw [hT]; exact P.position_size _ _ _) (by rw [hT, D.sum_b])
  have he (f : Fin n → ℝ) : (∑ z ∈ U, f z) + f y = ∑ z ∈ univ.erase x, f z :=
    sum_erase_add _ f hy
  have hcost : (P.starCost x T : ℝ) =
      (∑ z ∈ U, ∑ j, (distance (P.position x z j) T : ℝ)) +
      ∑ j, (distance (P.position x y j) T : ℝ) := by
    rw [P.starCost_eq x hT]
    simp only [Nat.cast_sum]
    exact (he _).symm
  have hmin := mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr (P.center_min x T hT))
    (le_min (D.q_nonneg x) (abs_nonneg (D.q x - D.q y)))
  rw [hcost] at hmin
  simp only [sum_product] at h
  refine hmin.trans (h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact add_le_add (add_le_add (he (D.pairError x)).le
    (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => D.pair_nonneg y i)))
    (mul_le_mul_of_nonneg_right hsize (D.err_nonneg x y T))

/-- (5.4), with 2 instead of 4. An empty position also works, as
its error already controls the entire left hand side. -/
theorem anchor_estimate (hn : 0 < n) (ht : 0 < t) {x y : Fin n}
    (hxy : x ≠ y) (j : Fin t) :
    min (D.q x) |D.q x - D.q y| * ((t*n : ℕ) : ℝ)^2 * P.variation x ≤
     2 * (D.vertexError x + D.vertexError y + (t * n : ℕ) * D.err x y (P.position x y j)) := by
  rcases P.position_size x y j with hs | he
  · have hp : ((t * n : ℕ) : ℝ)^2 ≠ 0 := by positivity
    rw [variation, mul_assoc, mul_div_cancel₀ _ hp]
    exact D.compare_star hxy hs
  · rw [he, D.empty_error]
    have h := mul_le_mul_of_nonneg_right
      ((min_le_left (D.q x) |D.q x - D.q y|).trans (le_add_of_nonneg_right (D.q_nonneg y)))
      (sq_nonneg ((t*n : ℕ) : ℝ))
    have hr := mul_le_mul h (P.variation_bounds hn ht x).2
      (P.variation_bounds hn ht x).1
      (mul_nonneg (add_nonneg (D.q_nonneg x) (D.q_nonneg y)) (sq_nonneg _))
    linarith only [hr, D.vertex_nonneg x, D.vertex_nonneg y]

end ListEFL.Instance.Certificate
end AnchorEstimate

section ErrorSum
/-! # The exact error sum over the padded array -/
namespace ListEFL.Instance
open Finset
variable {n t : ℕ} (P : Instance n t)

theorem double_star (f : P.Row → ℝ) :
    (∑ x, ∑ i ∈ P.graphStar x, f i) = 2 * ∑ i ∈ graphRows P.edges univ, f i := by
  simp only [graphStar, star, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, (mem_filter.mp hi).2, Nat.cast_ofNat]

/-- Interchange endpoints in an ordered off-diagonal sum. -/
theorem swap_sum (f : Fin n → Fin n → ℝ) :
    (∑ x, ∑ y ∈ univ.erase x, f x y) = ∑ x, ∑ y ∈ univ.erase x, f y x := by
  have h (x : Fin n) : univ.erase x = univ.filter (fun y => y ≠ x) := by ext; simp
  simp_rw [h, sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [eq_comm]

namespace Certificate
variable {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)

theorem real_error {x y : Fin n} {i : P.Row} (hxy : x ≠ y) (hi : i ∈ P.pairRows x y) :
    D.err x y (P.lists i) = (t*n : ℕ) * entryError (t*n) (D.price i) (P.lists i) := by
  unfold err Anchor.error entryError price
  rw [P.edge_eq_pair hi, mul_sum]
  simp only [sum_pair hxy, sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  rw (occs := .pos [1]) [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (t*n))]
  rw [← abs_mul]
  congr 1
  unfold b q
  by_cases hc : c ∈ P.lists i <;> simp only [hc, ite_true, ite_false] <;> ring

noncomputable def vacancyCost (x y : Fin n) : ℝ :=
  ((t - (P.pairRows x y).card : ℕ) : ℝ) * ((t*n : ℕ) * D.q x)

theorem sum_vacancyCost :
    (∑ x, ∑ y ∈ univ.erase x, D.vacancyCost x y) =
      ((t*n : ℕ) : ℝ)^2 * D.emptyPrice := by
  unfold emptyPrice
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  unfold vacancyCost q
  dsimp only
  rw [← sum_mul, ← Nat.cast_sum, P.vacancies, Nat.cast_sub (P.graphStar_bound x),
    ← mul_sum]
  ring

theorem pair_accounting {x y : Fin n} (hxy : x ≠ y) :
    D.pairError x y = (∑ i ∈ P.pairRows x y,
      (t*n : ℕ) * entryError (t*n) (D.price i) (P.lists i)) +
        (D.vacancyCost x y + D.vacancyCost y x) := by
  unfold pairError
  rw [P.sum_position x y (D.err x y), D.empty_error, nsmul_eq_mul]
  congr 1
  · exact sum_congr rfl fun _ hi => D.real_error hxy hi
  · unfold vacancyCost
    rw [P.pairRows_symm y x]
    ring

/-- The sum over stars counts each real row twice. Vacancies at x
contribute the endpoint price at x once in each orientation as well. -/
theorem sum_vertexError : (∑ x, D.vertexError x) = 2 * D.totalError := by
  have h (x : Fin n) : D.vertexError x =
      (∑ i ∈ P.graphStar x, (t*n : ℕ) * entryError (t*n) (D.price i) (P.lists i)) +
        ((∑ y ∈ univ.erase x, D.vacancyCost x y) +
        (∑ y ∈ univ.erase x, D.vacancyCost y x)) := by
    unfold vertexError
    rw [← P.star_partition x, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y hy => D.pair_accounting (mem_erase.mp hy).1.symm
  simp_rw [h]
  rw [sum_add_distrib, sum_add_distrib, P.double_star, ← swap_sum D.vacancyCost,
    D.sum_vacancyCost, ← mul_sum]
  unfold totalError
  ring

theorem sum_vertexError_lt (hn : 0 < n) (ht : 0 < t) :
    (∑ x, D.vertexError x) < 8 * ((t*n : ℕ) : ℝ)^2 * (n * τ) := by
  rw [D.sum_vertexError]
  linarith only [D.totalError_lt hn ht]

end Certificate
end ListEFL.Instance
end ErrorSum
