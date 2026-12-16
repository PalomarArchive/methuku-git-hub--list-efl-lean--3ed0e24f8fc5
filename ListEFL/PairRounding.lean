module

public import ListEFL.PriceEstimates
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section Concentration
/-! # An averaged form of the comparison after (5.4)

Averaging over *all* positions bypasses any choice of a least-error
nonempty position. The resulting finite estimate is uniform in t.
-/
namespace ListEFL.Instance.Certificate
open Finset
variable {n t : ℕ} {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)

noncomputable def gap (x y : Fin n) : ℝ := min (D.q x) |D.q x - D.q y|

theorem gap_nonneg (x y : Fin n) : 0 ≤ D.gap x y :=
  le_min (D.q_nonneg x) (abs_nonneg _)

theorem gap_self (x : Fin n) : D.gap x x = 0 := by
  simp [gap, min_eq_right (D.q_nonneg x)]

/-- Average (5.4) over the positions on a given pair. -/
theorem pair_gap (hn : 0 < n) (ht : 0 < t) {x y : Fin n} (hxy : x ≠ y) :
    D.gap x y * ((t*n : ℕ) : ℝ)^2 * P.variation x ≤
      2 * (D.vertexError x + D.vertexError y + n * D.pairError x y) := by
  have h := sum_le_sum (s := univ) fun j _ => D.anchor_estimate hn ht hxy j
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul] at h
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < t by positivity)
  unfold gap pairError
  rw [Nat.cast_mul]
  linarith only [h]

/-- Sum over all neighbours of one vertex. -/
theorem star_gap (hn : 0 < n) (ht : 0 < t) (x : Fin n) :
    (∑ y, D.gap x y) * P.variation x * ((t*n : ℕ) : ℝ)^2 ≤
      4 * n * D.vertexError x + 2 * ∑ y, D.vertexError y := by
  have h := sum_le_sum (s := univ.erase x) fun y hy =>
    D.pair_gap hn ht (mem_erase.mp hy).1.symm
  simp only [← mul_sum, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at h
  rw [sum_erase_eq_sub (mem_univ _), D.gap_self, sub_zero] at h
  have hv := sum_le_sum_of_subset_of_nonneg (erase_subset x univ)
    (fun y _ _ => D.vertex_nonneg y)
  have hc : ((univ.erase x).card : ℝ) ≤ n := by
    exact_mod_cast (card_le_card (erase_subset x univ)).trans_eq (by simp)
  have hb := mul_le_mul_of_nonneg_right hc (D.vertex_nonneg x)
  change _ ≤ 2 * (_ + _ + (n : ℝ) * D.vertexError x) at h
  linarith only [hb, hv, h]

theorem total_gap (hn : 0 < n) (ht : 0 < t) :
    (∑ x, (∑ y, D.gap x y) * P.variation x) < 48 * n * (n * τ) := by
  have h := sum_le_sum (s := univ) fun x _ => D.star_gap hn ht x
  rw [← sum_mul, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h
  have h' := mul_lt_mul_of_pos_left (D.sum_vertexError_lt hn ht) (show (0:ℝ) < n by positivity)
  apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ ((t*n : ℕ) : ℝ)^2 by positivity)
  linarith only [h,h']

/-- There is an anchor of price Q ≥ 1/4 for which the total truncated
relative deviation from Q is less than 96 n τ. -/
theorem exists_anchor (hn : 0 < n) (ht : 0 < t) (hτ : 0 < τ) :
    ∃ x, 1/4 ≤ D.q x ∧ 1/2 < D.q x * P.variation x ∧
      (∑ y, D.gap x y) < 96 * n * τ * D.q x := by
  have h : ∃ x, (∑ y, D.gap x y) * P.variation x <
      96 * n * τ * (D.q x * P.variation x - 1/2) := by
    by_contra! h
    have hs := sum_le_sum (s := univ) fun x _ => h x
    rw [← mul_sum, sum_sub_distrib, D.q_mass, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    linarith only [hs, D.total_gap hn ht]
  obtain ⟨x, hx⟩ := h
  have ⟨hr,hr'⟩ := P.variation_bounds hn ht x
  have hpos : 0 < (96 : ℝ) * n * τ := by positivity
  have hq : 1/2 < D.q x * P.variation x :=
    sub_pos.mp (pos_of_mul_pos_right (lt_of_le_of_lt
      (mul_nonneg (sum_nonneg (fun y _ => D.gap_nonneg x y)) hr) hx) hpos.le)
  refine ⟨x, ?_, hq, lt_of_mul_lt_mul_right ?_ hr⟩
  · linarith only [hq, mul_le_mul_of_nonneg_left hr' (D.q_nonneg x)]
  · linarith only [hx, hpos]

/-- For 0 < ε ≤ 1 the exceptional fraction is at most 96τ/ε. -/
theorem exceptional_bound (hn : 0 < n) (ht : 0 < t) (hτ : 0 < τ) :
    ∃ x, 1/4 ≤ D.q x ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ((univ.filter fun y => ε * D.q x ≤ |D.q x - D.q y|).card : ℝ) * ε < 96 * n * τ := by
  obtain ⟨x,hq,_,hx⟩ := D.exists_anchor hn ht hτ
  refine ⟨x,hq,?_⟩
  intro ε _ hε
  let U := univ.filter fun y => ε * D.q x ≤ |D.q x - D.q y|
  have h (y : Fin n) (hy : y ∈ U) : ε * D.q x ≤ D.gap x y :=
    le_min (mul_le_of_le_one_left (D.q_nonneg x) hε) (mem_filter.mp hy).2
  have hs := (sum_le_sum h).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun y _ _ => D.gap_nonneg x y))
  rw [sum_const, nsmul_eq_mul, ← mul_assoc] at hs
  exact lt_of_mul_lt_mul_right (hs.trans_lt hx) (D.q_nonneg _)

end ListEFL.Instance.Certificate
end Concentration

section Missing
/-! # A uniform bound on the missing graph positions -/
namespace ListEFL.Instance
open Finset
variable {n t : ℕ} (P : Instance n t)

noncomputable def holes (x : Fin n) : ℝ :=
  (↑(t * (n - 1) - (P.graphStar x).card : ℕ) : ℝ)

theorem holes_le (x : Fin n) : P.holes x ≤ ↑(t * n : ℕ) := by
  exact Nat.cast_le.mpr ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

theorem sum_holes (hn : 0 < n) :
    (∑ x, P.holes x) = 2 * missing P.edges univ t := by
  have hc : (graphRows P.edges univ).card ≤ t * n.choose 2 :=
    (card_le_card (filter_subset _ _)).trans (by simpa using P.few)
  have hg := P.double_star (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at hg
  have he (x : Fin n) : P.holes x =
      ↑(t * (n - 1) : ℕ) - ((P.graphStar x).card : ℝ) :=
    Nat.cast_sub (P.graphStar_bound _)
  simp_rw [he]
  rw [sum_sub_distrib, hg, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    missing, Nat.cast_sub hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn,
    Nat.cast_one, Nat.cast_choose_two]
  ring

namespace Certificate
variable {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)

theorem vacancy_le_error (x : Fin n) :
    P.holes x * ((t*n : ℕ) * D.q x) ≤ D.vertexError x := by
  have hs : (∑ y ∈ univ.erase x, D.vacancyCost x y) = P.holes x * ((t*n : ℕ) * D.q x) := by
    unfold vacancyCost holes
    rw [← sum_mul, ← Nat.cast_sum, P.vacancies]
  rw [← hs]
  refine sum_le_sum fun y hy => ?_
  rw [D.pair_accounting (mem_erase.mp hy).1.symm]
  refine le_add_of_nonneg_of_le (sum_nonneg fun i _ => ?_) (le_add_of_nonneg_right ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun c _ => abs_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (D.q_nonneg y))

/-- A vacancy may be charged at the anchor price by paying the price gap.
The truncation at Q is valid even when q(y) is much larger than Q. -/
theorem vacancy_at_anchor (x y : Fin n) :
    P.holes y * ((t*n : ℕ) * D.q x) ≤
      D.vertexError y + ((t*n : ℕ) : ℝ)^2 * D.gap x y := by
  have h : D.q x ≤ D.q y + D.gap x y := by
    rw [← sub_le_iff_le_add', gap]
    exact le_min (sub_le_self _ (D.q_nonneg y)) (le_abs_self _)
  have h₁ := mul_le_mul_of_nonneg_left h
    (show 0 ≤ P.holes y * (t*n : ℕ) by unfold holes; positivity)
  have h₂ := mul_le_mul_of_nonneg_right (P.holes_le y)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (t*n)) (D.gap_nonneg x y))
  linarith only [h₁, h₂, D.vacancy_le_error y]

include D in
/-- Quantitative version of D_miss = o(nN) in the price branch. -/
theorem missing_bound (hn : 0 < n) (ht : 0 < t) (hτ : 0 < τ) :
    (missing P.edges univ t : ℝ) < 64 * n * τ * (t*n : ℕ) := by
  obtain ⟨x,hq,_,hx⟩ := D.exists_anchor hn ht hτ
  have hp : 0 < D.q x := by linarith
  have h := sum_le_sum (s := univ) fun y _ => D.vacancy_at_anchor x y
  rw [← sum_mul, P.sum_holes hn, sum_add_distrib, ← mul_sum] at h
  have e := D.sum_vertexError_lt hn ht
  have h₁ := mul_le_mul_of_nonneg_left hq
    (show 0 ≤ 32 * ((t*n : ℕ) : ℝ)^2 * (n * τ) by positivity)
  have h₂ := mul_lt_mul_of_pos_left hx (show 0 < ((t*n : ℕ) : ℝ)^2 by positivity)
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (t*n : ℕ) * D.q x by positivity)
  linarith only [h, e, h₁, h₂]

end Certificate
end ListEFL.Instance
end Missing

section Rounding
/-!
# Rounding the pair sums in Section 5

For a nonnegative vector, the pair errors control the distance to
a binary vector or to the constant half-vector. We count ordered pairs.
The proof averages over all triples, then uses a single coordinate as
an anchor for the whole vector.
-/

namespace ListEFL.Rounding
open Finset

/-- Distance from a real number to the nearer of 0 and 1. -/
noncomputable def binary (x : ℝ) : ℝ := min |x| |x - 1|

/-- Distance to the three possibilities 0, 1/2, 1. -/
noncomputable def gap (x : ℝ) : ℝ := min (binary x) |x - 1/2|

theorem binary_nonneg (x : ℝ) : 0 ≤ binary x := le_min (abs_nonneg _) (abs_nonneg _)

theorem nearest_bit (x : ℝ) :
    ∃ a : ℝ, (a = 0 ∨ a = 1) ∧ |x - a| = binary x := by
  rcases le_total |x| |x - 1| with h | h
  · exact ⟨0, Or.inl rfl, by rw [sub_zero, binary, min_eq_left h]⟩
  · exact ⟨1, Or.inr rfl, by rw [binary, min_eq_right h]⟩

private theorem inverse_bound {x a b c : ℝ} (hx : 0 ≤ x)
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    2 * gap x ≤ |2 * x - (a + b - c)| := by
  have hz : gap x ≤ x := (min_le_left _ _).trans
    ((min_le_left |x| |x - 1|).trans_eq (abs_of_nonneg hx))
  have ho : gap x ≤ |x - 1| := (min_le_left _ _).trans (min_le_right _ _)
  have hh : gap x ≤ |x - 1/2| := min_le_right _ _
  have hz' : 2 * gap x ≤ |2 * x - 0| := by
    linarith [le_abs_self (2 * x - 0)]
  have ho' : 2 * gap x ≤ |2 * x - 2| := by
    rw [show 2 * x - 2 = 2 * (x - 1) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hh' : 2 * gap x ≤ |2 * x - 1| := by
    rw [show 2 * x - 1 = 2 * (x - 1/2) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith
  have hn : 2 * gap x ≤ |2 * x - (-1)| := by
    linarith [le_abs_self (2 * x - (-1))]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
    norm_num at hz' ho' hh' hn ⊢ <;> assumption

/-- Invert three pair sums and use the nonnegativity of the first coordinate. -/
theorem triple {x : ℝ} (hx : 0 ≤ x) (y z : ℝ) :
    2 * gap x ≤ binary (x + y) + binary (x + z) + binary (y + z) := by
  obtain ⟨a, ha, ea⟩ := nearest_bit (x + y)
  obtain ⟨b, hb, eb⟩ := nearest_bit (x + z)
  obtain ⟨c, hc, ec⟩ := nearest_bit (y + z)
  refine (inverse_bound hx ha hb hc).trans ?_
  rw [← ea, ← eb, ← ec]
  have h := abs_sub ((x + y - a) + (x + z - b)) (y + z - c)
  rw [show 2 * x - (a + b - c) = (x + y - a) + (x + z - b) - (y + z - c) by ring]
  exact h.trans (add_le_add_left (abs_add_le _ _) _)

theorem binary_anchor (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    binary y ≤ binary (x + y) + binary x := by
  obtain ⟨a, ha, ea⟩ := nearest_bit (x + y)
  obtain ⟨b, hb, eb⟩ := nearest_bit x
  rw [← ea, ← eb]
  have h := abs_sub (x + y - a) (x - b)
  rw [show x + y - a - (x - b) = y - (a - b) by ring] at h
  refine le_trans ?_ h
  have hz : binary y ≤ y := (min_le_left _ _).trans_eq (abs_of_nonneg hy)
  have ho : binary y ≤ |y - 1| := min_le_right _ _
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num <;> first | exact ho | linarith [le_abs_self y, le_abs_self (y + 1)]

theorem half_anchor (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |y - 1/2| ≤ binary (x + y) + |x - 1/2| := by
  obtain ⟨a, ha, ea⟩ := nearest_bit (x + y)
  rw [← ea]
  have h := abs_sub (x + y - a) (x - 1/2)
  refine le_trans ?_ h
  rcases ha with rfl | rfl
  · rw [show x + y - 0 - (x - 1/2) = y + 1/2 by ring]
    apply abs_le.mpr
    constructor <;> linarith [le_abs_self (y + 1/2)]
  · rw [show x + y - 1 - (x - 1/2) = y - 1/2 by ring]

end ListEFL.Rounding
end Rounding

section Averaging
/-! # Averaging the three-coordinate inverse estimate -/

namespace ListEFL.Rounding
open Finset
variable {α : Type} [DecidableEq α] {U : Finset α} {x : α → ℝ}

/-- Diagonal terms are zero because positions correspond to distinct endpoints. -/
noncomputable def err (x : α → ℝ) (i j : α) : ℝ :=
  if i = j then 0 else binary (x i + x j)

/-- Error on ordered pairs with prescribed first endpoint. -/
noncomputable def row (U : Finset α) (x : α → ℝ) (i : α) : ℝ :=
  ∑ j ∈ U, err x i j

/-- Sum over ordered pairs, twice the error on unordered pairs. -/
noncomputable def total (U : Finset α) (x : α → ℝ) : ℝ :=
  ∑ i ∈ U, row U x i

@[simp] theorem err_self (x : α → ℝ) (i : α) : err x i i = 0 := ite_eq_left rfl

theorem err_symm (x : α → ℝ) (i j : α) : err x i j = err x j i := by
  simp [err, eq_comm, add_comm]

theorem total_nonneg (U : Finset α) (x : α → ℝ) : 0 ≤ total U x := by
  refine sum_nonneg (fun i _ => sum_nonneg fun j _ => ?_)
  unfold err
  split
  · exact le_rfl
  · exact binary_nonneg _

private theorem pair_bound (hx : ∀ i ∈ U, 0 ≤ x i) {i j : α} (hi : i ∈ U) (hj : j ∈ U.erase i) :
    ((U.card : ℝ) - 2) * (2 * gap (x i)) ≤
      ((U.card : ℝ) - 4) * err x i j + row U x i + row U x j := by
  obtain ⟨hne, hj'⟩ := mem_erase.mp hj
  have h : ∀ k ∈ (U.erase i).erase j, 2 * gap (x i) ≤
      err x i j + err x i k + err x j k := by
    intro k hk
    obtain ⟨hkj, hki⟩ := mem_erase.mp hk
    simpa [err, Ne.symm hne, Ne.symm (mem_erase.mp hki).1, Ne.symm hkj] using
      triple (hx i hi) (x j) (x k)
  have ha := sum_le_sum h
  have hcard : (((U.erase i).erase j).card : ℝ) = (U.card : ℝ) - 2 := by
    rw [card_erase_of_mem hj, Nat.cast_sub (card_pos.mpr ⟨j, hj⟩),
      card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩)]
    push_cast
    ring
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hcard] at ha
  rw [sum_erase_eq_sub hj, sum_erase_eq_sub hi, sum_erase_eq_sub hj,
    sum_erase_eq_sub hi, err_self, err_self, err_symm x j i] at ha
  unfold row
  linarith only [ha]

private theorem row_bound (hx : ∀ i ∈ U, 0 ≤ x i) {i : α} (hi : i ∈ U) :
    ((U.card : ℝ) - 1) * ((U.card : ℝ) - 2) * (2 * gap (x i)) ≤
    (2 * U.card - 6 : ℝ) * row U x i + total U x := by
  have ha := sum_le_sum (fun j hj => pair_bound hx hi (j := j) hj)
  have hcard : ((U.erase i).card : ℝ) = (U.card : ℝ) - 1 := by
    rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, ← mul_sum] at ha
  rw [sum_erase _ (err_self x i), sum_erase_eq_sub hi] at ha
  unfold total
  unfold row at *
  linarith only [ha]

/-- For m vertices the sum of the distances to {0, 1/2, 1} is at most
3E/(m−1), with E the discrepancy on unordered pairs. -/
theorem gap_bound (hm : 3 ≤ U.card) (hx : ∀ i ∈ U, 0 ≤ x i) :
    2 * ((U.card : ℝ) - 1) * (∑ i ∈ U, gap (x i)) ≤ 3 * total U x := by
  have ha := sum_le_sum (fun i hi => row_bound hx (i := i) hi)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at ha
  have hp : 0 < (U.card : ℝ) - 2 := by
    have : (3 : ℝ) ≤ U.card := by exact_mod_cast hm
    linarith
  apply le_of_mul_le_mul_left _ hp
  unfold total at *
  linarith only [ha]

/-- Best of rounding all coordinates to 1/2 or rounding every coordinate
independently to its nearer binary value. -/
noncomputable def best (U : Finset α) (x : α → ℝ) : ℝ :=
  min (∑ i ∈ U, binary (x i)) (∑ i ∈ U, |x i - 1/2|)

private theorem anchor_bound (hx : ∀ i ∈ U, 0 ≤ x i) (i : α) :
    best U x ≤ U.card * gap (x i) + row U x i := by
  rw [row, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  unfold gap best
  rcases le_total (binary (x i)) |x i - 1/2| with h | h
  · rw [min_eq_left h]
    refine le_trans (min_le_left _ _) (sum_le_sum fun j hj => ?_)
    by_cases he : i = j
    · subst j; simp
    simpa only [err, ite_eq_right he, add_comm] using binary_anchor (x i) (hx j hj)
  · rw [min_eq_right h]
    refine le_trans (min_le_right _ _) (sum_le_sum fun j hj => ?_)
    by_cases he : i = j
    · subst j; simp
    simpa only [err, ite_eq_right he, add_comm] using half_anchor (x i) (hx j hj)

/-- The bound is 6E/m with E counted on unordered pairs and m ≥ 4. -/
theorem best_bound (hm : 4 ≤ U.card) (hx : ∀ i ∈ U, 0 ≤ x i) :
    U.card * best U x ≤ 3 * total U x := by
  have hm' : (4 : ℝ) ≤ U.card := by exact_mod_cast hm
  have ha := sum_le_sum (s := U) fun i _ => anchor_bound hx i
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at ha
  have hb := gap_bound (by omega : 3 ≤ U.card) hx
  have hs : 0 ≤ ∑ i ∈ U, gap (x i) :=
    sum_nonneg fun i _ => le_min (binary_nonneg _) (abs_nonneg _)
  have hc := mul_le_mul_of_nonneg_right hm' hs
  unfold total at *
  linarith only [ha, hb, hc]

end ListEFL.Rounding
end Averaging

section PairSums
/-! # Rounding against the actual list entries, including empty positions -/

namespace ListEFL.Rounding
open Finset
variable {α σ : Type} [DecidableEq α] {U : Finset α} {x y : α → ℝ}

theorem total_eq (U : Finset α) (x : α → ℝ) :
    total U x = ∑ i ∈ U, ∑ j ∈ U.erase i, binary (x i + x j) := by
  refine sum_congr rfl ?_
  intro i _
  unfold row
  rw [← sum_erase _ (err_self x i)]
  exact sum_congr rfl fun j hj => ite_eq_right (Ne.symm (mem_erase.mp hj).1)

/-- Each name will either be common or be assigned independently to a set
of vertices. This disjunction applies to a whole vector at once. -/
def Pattern (U : Finset α) (y : α → ℝ) : Prop :=
  (∀ i ∈ U, y i = 1/2) ∨ (∀ i ∈ U, y i = 0 ∨ y i = 1)

/-- Rounding in Theorem 5.1. The directed sum on the right equals 2E.
No constant depends on the number of copies or on the size of the palette. -/
theorem round_vector (hm : 4 ≤ U.card) (hx : ∀ i ∈ U, 0 ≤ x i) :
    ∃ y : α → ℝ, Pattern U y ∧ U.card * (∑ i ∈ U, |x i - y i|) ≤ 3 * total U x := by
  have h := best_bound hm hx
  unfold best at h
  rcases le_total (∑ i ∈ U, binary (x i)) (∑ i ∈ U, |x i - 1/2|) with hle | hle
  · rw [min_eq_left hle] at h
    choose b hb he using fun i => nearest_bit (x i)
    refine ⟨b, Or.inr (fun i _ => hb i), ?_⟩
    simpa only [he] using h
  · rw [min_eq_right hle] at h
    exact ⟨fun _ => 1/2, Or.inl (fun _ _ => rfl), h⟩

/-- The array B records whether one particular name is present at a position.
All its values on distinct endpoints are 0 or 1. -/
noncomputable def discrepancy (U : Finset α) (S : Finset σ)
    (B : α → α → σ → ℝ) (x : α → ℝ) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ a ∈ S, |x i + x j - B i j a|

theorem lower_discrepancy {S : Finset σ} {B : α → α → σ → ℝ}
    (hb : ∀ i ∈ U, ∀ j ∈ U.erase i, ∀ a ∈ S, B i j a = 0 ∨ B i j a = 1) :
    S.card * total U x ≤ discrepancy U S B x := by
  rw [total_eq, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => ?_
  rcases hb i hi j hj a ha with h | h
  · rw [h, sub_zero]
    exact min_le_left _ _
  · rw [h]
    exact min_le_right _ _

private theorem sum_pair_cost (U : Finset α) (z : α → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∑ i ∈ U, ∑ j ∈ U.erase i, (z i + z j)) ≤ 2 * U.card * ∑ i ∈ U, z i := by
  calc
    _ ≤ ∑ i ∈ U, ∑ j ∈ U, (z i + z j) := by
      refine sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (erase_subset i U) ?_
      exact fun j _ _ => add_nonneg (hz i) (hz j)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      ring

theorem discrepancy_change (U : Finset α) (S : Finset σ)
    (B : α → α → σ → ℝ) (x y : α → ℝ) :
    discrepancy U S B y ≤ discrepancy U S B x +
      S.card * (2 * U.card * ∑ i ∈ U, |x i - y i|) := by
  let z := fun i => |x i - y i|
  have h := mul_le_mul_of_nonneg_left (sum_pair_cost U z (fun _ => abs_nonneg _))
    (Nat.cast_nonneg (α := ℝ) S.card)
  refine le_trans ?_ (add_le_add_right h _)
  unfold discrepancy
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  unfold z
  rw [show y i + y j - B i j a = (x i + x j - B i j a) -
    ((x i - y i) + (x j - y j)) by ring]
  exact (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)

/-- The same rounding gives discrepancy at most 7 times the original
for every binary array of positions, including any multiplicity and missing rows. -/
theorem round_positions (hm : 4 ≤ U.card) (hx : ∀ i ∈ U, 0 ≤ x i) :
    ∃ y : α → ℝ, Pattern U y ∧ U.card * (∑ i ∈ U, |x i - y i|) ≤ 3 * total U x ∧
      ∀ (S : Finset σ) (B : α → α → σ → ℝ),
      (∀ i ∈ U, ∀ j ∈ U.erase i, ∀ a ∈ S, B i j a = 0 ∨ B i j a = 1) →
      discrepancy U S B y ≤ 7 * discrepancy U S B x := by
  obtain ⟨y, hp, h⟩ := round_vector hm hx
  refine ⟨y, hp, h, ?_⟩
  intro S B hb
  have ha := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) S.card)
  have hb' := lower_discrepancy (x := x) hb
  linarith only [ha, hb', discrepancy_change U S B x y]

end ListEFL.Rounding
end PairSums

section Clipping
/-! # Clipping high prices, without deleting any vertices -/
namespace ListEFL
open Finset
variable {C : Type} [Fintype C] [DecidableEq C]

noncomputable def bit (L : Finset C) (c : C) : ℝ := if c ∈ L then 1 else 0

omit [Fintype C] in
theorem bit_nonneg (L : Finset C) (c : C) : 0 ≤ bit L c := by
  unfold bit
  split <;> norm_num

theorem sum_bit (L : Finset C) : ∑ c, bit L c = L.card := by
  simp [bit, sum_ite_mem]

/-- One position's discrepancy for two colour vectors. -/
noncomputable def mismatch (u v : C → ℝ) (L : Finset C) : ℝ :=
  ∑ c, |u c + v c - bit L c|

namespace Instance
variable {n t : ℕ} (P : Instance n t)

/-- Discrepancy over all ordered pairs of distinct vertices and all slots. -/
noncomputable def arrayCost (X : Fin n → P.Colour → ℝ) : ℝ :=
  ∑ x, ∑ y ∈ univ.erase x, ∑ j, mismatch (X x) (X y) (P.position x y j)

namespace Certificate
variable {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)

/-- Discard prices above twice the reference price, then rescale.
The whole array still uses the same set of vertices. -/
noncomputable def clipped (w x : Fin n) (c : P.Colour) : ℝ :=
  if D.q x ≤ 2 * D.q w then D.b x c / (2 * D.q w) else 0

theorem clipped_nonneg (w x : Fin n) (c : P.Colour) : 0 ≤ D.clipped w x c := by
  unfold clipped
  split
  · exact div_nonneg (D.b_nonneg _ _) (mul_nonneg (by norm_num) (D.q_nonneg _))
  · exact le_rfl

theorem clipped_sum {w : Fin n} (hw : 0 < D.q w) (x : Fin n) :
    ∑ c, D.clipped w x c ≤ ↑(t*n : ℕ) := by
  by_cases hx : D.q x ≤ 2 * D.q w
  · simp only [clipped, ite_eq_left hx, ← sum_div, D.sum_b]
    exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  · simp [clipped,hx]; positivity

theorem small_gap {w x : Fin n} (h : D.q x ≤ 2 * D.q w) :
    D.gap w x = |D.q w - D.q x| :=
  min_eq_right (abs_le.mpr ⟨by linarith, sub_le_self _ (D.q_nonneg x)⟩)

theorem large_gap {w x : Fin n} (h : ¬ D.q x ≤ 2 * D.q w) :
    D.gap w x = D.q w :=
  min_eq_left (by linarith [neg_le_abs (D.q w - D.q x)])

private theorem clipped_small {w x y : Fin n} (hw : 0 < D.q w)
    (hx : D.q x ≤ 2 * D.q w) (hy : D.q y ≤ 2 * D.q w) (L : Finset P.Colour) :
    2 * D.q w * mismatch (D.clipped w x) (D.clipped w y) L ≤
      D.err x y L + L.card * (D.gap w x + D.gap w y) := by
  rw [D.small_gap hx, D.small_gap hy, ← sum_bit L, sum_mul]
  unfold mismatch err Anchor.error
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have hp : 0 < 2 * D.q w := by positivity
  simp only [clipped, ite_eq_left hx, ite_eq_left hy]
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_add, mul_div_cancel₀ _ hp.ne',
    mul_div_cancel₀ _ hp.ne']
  by_cases hc : c ∈ L
  · simp only [bit, ite_eq_left hc, mul_one, one_mul]
    have h := abs_sub_le (D.b x c + D.b y c) (D.q x + D.q y) (2 * D.q w)
    refine h.trans (add_le_add_right ?_ _)
    rw [abs_sub_comm, show 2 * D.q w - (D.q x + D.q y) =
      (D.q w - D.q x) + (D.q w - D.q y) by ring]
    exact abs_add_le _ _
  · simp [bit,hc]

/-- If either endpoint is discarded then the remaining vector and the
list each have mass at most N. This costs at most 4N times one gap. -/
theorem clipped_position {w : Fin n} (hw : 0 < D.q w) (x y : Fin n)
    {L : Finset P.Colour} (hl : L.card ≤ t*n) :
    2 * D.q w * mismatch (D.clipped w x) (D.clipped w y) L ≤
      D.err x y L + 4 * (t*n : ℕ) * (D.gap w x + D.gap w y) := by
  have hL : (L.card : ℝ) ≤ (t*n : ℕ) := Nat.cast_le.mpr hl
  by_cases h : D.q x ≤ 2 * D.q w ∧ D.q y ≤ 2 * D.q w
  · refine (D.clipped_small hw h.1 h.2 L).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right ?_ (add_nonneg (D.gap_nonneg _ _) (D.gap_nonneg _ _))) _)
    linarith [Nat.cast_nonneg (α := ℝ) (t*n)]
  have hzero (z : Fin n) (hz : ¬ D.q z ≤ 2 * D.q w) : ∑ c, D.clipped w z c = 0 := by
    simp [clipped,hz]
  have hh : (∑ c, D.clipped w x c) + (∑ c, D.clipped w y c) ≤ ↑(t*n : ℕ) ∧
      D.q w ≤ D.gap w x + D.gap w y := by
    by_cases hx : D.q x ≤ 2 * D.q w
    · have hy := fun h' => h ⟨hx,h'⟩
      rw [D.large_gap hy,hzero y hy,add_zero]
      exact ⟨D.clipped_sum hw x, le_add_of_nonneg_left (D.gap_nonneg _ _)⟩
    · rw [D.large_gap hx,hzero x hx,zero_add]
      exact ⟨D.clipped_sum hw y, le_add_of_nonneg_right (D.gap_nonneg _ _)⟩
  have hm : mismatch (D.clipped w x) (D.clipped w y) L ≤
      (∑ c, D.clipped w x c) + (∑ c, D.clipped w y c) + L.card := by
    rw [← sum_bit, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (bit_nonneg _ _), abs_of_nonneg
        (add_nonneg (D.clipped_nonneg _ _ _) (D.clipped_nonneg _ _ _))])
  have hm' : mismatch (D.clipped w x) (D.clipped w y) L ≤ 2 * (t*n : ℕ) := by
    linarith only [hm, hh.1, hL]
  have h₁ := mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2 * D.q w by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hh.2 (Nat.cast_nonneg (α := ℝ) (t*n))
  linarith only [h₁,h₂,D.err_nonneg x y L]

theorem clipped_cost {w : Fin n} (hw : 0 < D.q w) :
    2 * D.q w * P.arrayCost (D.clipped w) ≤
      (∑ x, D.vertexError x) + 8 * ((t*n : ℕ) : ℝ)^2 * ∑ x, D.gap w x := by
  let f := D.gap w
  have h (x y : Fin n) :
      2 * D.q w * (∑ j, mismatch (D.clipped w x) (D.clipped w y) (P.position x y j)) ≤
        D.pairError x y + (t : ℝ) * (4 * (t*n : ℕ) * (f x + f y)) := by
    have hl (j : Fin t) : (P.position x y j).card ≤ t*n := by
      rcases P.position_size x y j with hs | he
      · exact hs.le
      · simp [he]
    have hp := sum_le_sum (s := univ) fun j _ => D.clipped_position hw x y (hl j)
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin] at hp
    exact hp
  have hg : (∑ x, ∑ y ∈ univ.erase x, (t : ℝ) * (4 * (t*n : ℕ) * (f x + f y))) ≤
      8 * ((t*n : ℕ) : ℝ)^2 * ∑ x, D.gap w x := by
    refine le_trans (b := ∑ x, ∑ y, (t : ℝ) * (4 * (t*n : ℕ) * (f x + f y))) ?_ ?_
    · refine sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun y _ _ => ?_
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
        (add_nonneg (D.gap_nonneg _ _) (D.gap_nonneg _ _)))
    · simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_mul, f]
      exact le_of_eq (by ring)
  refine le_trans ?_ (add_le_add_right hg _)
  unfold arrayCost vertexError
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun y _ => h x y

include D in
/-- A fractional pair representation on all n vertices, with total
discrepancy less than 400 τ n N² over ordered pairs including vacancies. -/
theorem exists_array (hn : 0 < n) (ht : 0 < t) (hτ : 0 < τ) :
    ∃ X : Fin n → P.Colour → ℝ, (∀ x c, 0 ≤ X x c) ∧
      P.arrayCost X < 400 * n * τ * ((t*n : ℕ) : ℝ)^2 := by
  obtain ⟨w,hw,_,hg⟩ := D.exists_anchor hn ht hτ
  have hp : 0 < D.q w := by linarith only [hw]
  refine ⟨D.clipped w, D.clipped_nonneg w, ?_⟩
  have h₁ := mul_lt_mul_of_pos_left hg (show 0 < 8 * ((t*n : ℕ) : ℝ)^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hw (show 0 ≤ 32 * n * τ * ((t*n : ℕ) : ℝ)^2 by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * D.q w by positivity)
  linarith only [D.clipped_cost hp, D.sum_vertexError_lt hn ht, h₁,h₂]

end Certificate
end Instance
end ListEFL
end Clipping

section Patterns
/-! # From independent roundings to common and private sets -/
namespace ListEFL
open Finset
variable {C : Type} [Fintype C] [DecidableEq C]

theorem distance_bits (A B : Finset C) :
    (distance A B : ℝ) = ∑ c, |bit A c - bit B c| := by
  rw [distance, Nat.cast_add, ← sum_bit, ← sum_bit, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases ha : c ∈ A <;> by_cases hb : c ∈ B <;> simp [bit,ha,hb]

theorem distance_triangle (A B T : Finset C) :
    (distance A T : ℝ) ≤ (distance A B : ℝ) + distance B T := by
  rw [distance_bits, distance_bits, distance_bits, ← sum_add_distrib]
  exact sum_le_sum fun c _ => abs_sub_le _ _ _

namespace Instance
variable {n t : ℕ} (P : Instance n t)

/-- The data for one column (colour) of the binary array. -/
noncomputable def listed (c : P.Colour) (x y : Fin n) (j : Fin t) : ℝ :=
  bit (P.position x y j) c

theorem array_columns (X : Fin n → P.Colour → ℝ) :
    P.arrayCost X = ∑ c, Rounding.discrepancy univ univ (P.listed c) (fun x => X x c) := by
  unfold arrayCost mismatch Rounding.discrepancy listed
  rw [sum_comm (s := (univ : Finset P.Colour))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := (univ : Finset P.Colour))]
  exact sum_congr rfl fun y _ => sum_comm

theorem round_array (hn : 4 ≤ n) {X : Fin n → P.Colour → ℝ} (hx : ∀ x c, 0 ≤ X x c) :
    ∃ Y : Fin n → P.Colour → ℝ, (∀ c, Rounding.Pattern univ (fun x => Y x c)) ∧
      P.arrayCost Y ≤ 7 * P.arrayCost X := by
  have h (c : P.Colour) : ∃ y : Fin n → ℝ, Rounding.Pattern univ y ∧
      Rounding.discrepancy univ univ (P.listed c) y ≤
      7 * Rounding.discrepancy univ univ (P.listed c) (fun x => X x c) := by
    obtain ⟨y,hp,_,hb⟩ := Rounding.round_positions (σ := Fin t) (U := univ)
      (x := fun x => X x c) (by simpa using hn) (fun x _ => hx x c)
    refine ⟨y,hp,hb univ (P.listed c) ?_⟩
    intro x _ z _ j _
    unfold listed bit
    split <;> simp
  choose Y hy hc using h
  refine ⟨fun x c => Y c x,hy,?_⟩
  rw [P.array_columns, P.array_columns, mul_sum]
  exact sum_le_sum fun c _ => hc c

/-- The mixed-palette error, over ordered pairs. Overlap is charged even
on vacant positions. The distance term there is also retained. -/
noncomputable def templateCost (A : Finset P.Colour) (V : Fin n → Finset P.Colour) : ℝ :=
  ∑ x, ∑ y ∈ univ.erase x, ∑ j,
    ((distance (P.position x y j) (A ∪ V x ∪ V y) : ℝ) + (V x ∩ V y).card)

private theorem mismatch_sets {Y : Fin n → P.Colour → ℝ}
    {A : Finset P.Colour} {V : Fin n → Finset P.Colour}
    (hA : ∀ c, c ∈ A ↔ ∀ x, Y x c = 1/2)
    (hV : ∀ c x, c ∈ V x ↔ Y x c = 1)
    (hp : ∀ c, Rounding.Pattern univ (fun x => Y x c)) (x y : Fin n) (L : Finset P.Colour) :
    mismatch (Y x) (Y y) L =
      (distance L (A ∪ V x ∪ V y) : ℝ) + (V x ∩ V y).card := by
  rw [distance_bits, ← sum_bit (V x ∩ V y), ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ A
  · have h := (hA c).mp hc
    by_cases hL : c ∈ L <;> norm_num [bit, hc, hV, hL, h]
  · have hb : ∀ i, Y i c = 0 ∨ Y i c = 1 := by
      rcases hp c with ha | hb
      · exact (hc ((hA c).mpr (fun i => ha i (mem_univ _)))).elim
      · exact fun i => hb i (mem_univ i)
    rcases hb x with h₁ | h₁ <;> rcases hb y with h₂ | h₂ <;>
      by_cases hL : c ∈ L <;> norm_num [bit, hc,hV,h₁,h₂,hL]

theorem patterns_to_sets {Y : Fin n → P.Colour → ℝ}
    (hp : ∀ c, Rounding.Pattern univ (fun x => Y x c)) :
    ∃ A V, (∀ x, Disjoint A (V x)) ∧ P.templateCost A V = P.arrayCost Y := by
  classical
  let A := univ.filter fun c => ∀ x, Y x c = 1/2
  let V := fun x => univ.filter fun c => Y x c = 1
  have hA (c) : c ∈ A ↔ ∀ x, Y x c = 1/2 := by simp [A]
  have hV (c x) : c ∈ V x ↔ Y x c = 1 := by simp [V]
  refine ⟨A,V,fun x => disjoint_left.mpr ?_,?_⟩
  · intro c hc hd
    linarith only [(hA c).mp hc x, (hV c x).mp hd]
  · unfold templateCost arrayCost
    simp_rw [P.mismatch_sets hA hV hp]

namespace Certificate
variable {P : Instance n t} {τ : ℝ} (D : P.Certificate τ)
include D in
/-- One common set and private sets cover every pair position with a
small aggregate error. All constants are independent of n and t. -/
theorem mixed_approximation (hn : 4 ≤ n) (ht : 0 < t) (hτ : 0 < τ) :
    (missing P.edges univ t : ℝ) < 64 * n * τ * (t*n : ℕ) ∧
    ∃ A V, (∀ x, Disjoint A (V x)) ∧
      P.templateCost A V < 2800 * n * τ * ((t*n : ℕ) : ℝ)^2 := by
  have hn' : 0 < n := by omega
  obtain ⟨X,hx,hc⟩ := D.exists_array hn' ht hτ
  obtain ⟨Y,hp,hy⟩ := P.round_array hn hx
  obtain ⟨A,V,hd,he⟩ := P.patterns_to_sets hp
  refine ⟨D.missing_bound hn' ht hτ, A,V,hd,?_⟩
  rw [he]
  linarith only [hy,hc]

end Certificate
end Instance
end ListEFL
end Patterns

section Common
/-! # The two routes to a common palette -/
namespace ListEFL.Instance
open Finset
variable {n t : ℕ} (P : Instance n t)

/-- Total symmetric difference from one reference palette on the ordered
positions, including all empty positions. -/
noncomputable def commonCost (A : Finset P.Colour) : ℝ :=
  ∑ x, (P.starCost x A : ℝ)

theorem commonCost_eq {A : Finset P.Colour} (hA : A.card = t*n) :
    P.commonCost A = ∑ x, ∑ y ∈ univ.erase x, ∑ j, (distance (P.position x y j) A : ℝ) := by
  unfold commonCost
  simp only [fun x => P.starCost_eq x hA, Nat.cast_sum]

/-- Each missing position costs N. Every real row appears in two stars. -/
theorem commonCost_split (hn : 0 < n) (A : Finset P.Colour) :
    P.commonCost A = 2 * (∑ i ∈ graphRows P.edges univ, (distance (P.lists i) A : ℝ)) +
      2 * missing P.edges univ t * (t*n : ℕ) := by
  unfold commonCost starCost
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul (t * (n-1) - _) (t*n)]
  rw [sum_add_distrib, P.double_star, ← sum_mul]
  exact congrArg (fun r : ℝ => _ + r * (t*n : ℕ)) (P.sum_holes hn)

private theorem big_subset (hn : 0 < n) {A : Finset P.Colour} {ε : ℝ}
    (hε : 0 ≤ ε) (hA : (1 - ε) * (t*n : ℕ) ≤ (A.card : ℝ)) :
    ∃ T : Finset P.Colour, T.card = t*n ∧ ((T \ A).card : ℝ) ≤ ε * (t*n : ℕ) := by
  rcases le_total (t*n) A.card with h | h
  · obtain ⟨T,hs,ht⟩ := exists_subset_card_eq h
    exact ⟨T,ht,by rw [sdiff_eq_empty_iff_subset.mpr hs, card_empty, Nat.cast_zero]; positivity⟩
  · have hm : t*n ≤ (univ : Finset P.Colour).card :=
      (P.center_card ⟨0,hn⟩).symm.le.trans (card_le_card (subset_univ _))
    obtain ⟨T,hs,_,ht⟩ := exists_subsuperset_card_eq (subset_univ A) h hm
    refine ⟨T,ht,?_⟩
    rw [card_sdiff_of_subset hs, ht, Nat.cast_sub h]
    linarith only [hA]

private theorem compare_large {A T : Finset P.Colour} (V : Fin n → Finset P.Colour)
    {ε : ℝ} (hT : T.card = t*n) (hA : ((T \ A).card : ℝ) ≤ ε * (t*n : ℕ))
    (x y : Fin n) (j : Fin t) :
    (distance (P.position x y j) T : ℝ) ≤
      2 * ((distance (P.position x y j) (A ∪ V x ∪ V y) : ℝ) + (V x ∩ V y).card) +
        2 * ε * (t*n : ℕ) := by
  let L := P.position x y j
  let B := A ∪ V x ∪ V y
  have hs : L.card ≤ T.card := by
    rw [hT]
    rcases P.position_size x y j with hs | he
    · exact hs.le
    · simp [L,he]
  have hsub : T \ L ⊆ (T \ A) ∪ (B \ L) := by
    intro c hc
    obtain ⟨ht,hl⟩ := mem_sdiff.mp hc
    by_cases ha : c ∈ A
    · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_union.mpr
        (Or.inl (mem_union.mpr (Or.inl ha))),hl⟩))
    · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ht,ha⟩))
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  have hd : distance L T ≤ 2 * (distance L B + (V x ∩ V y).card) + 2 * (T \ A).card := by
    have h₀ := card_sdiff_add_card_inter L T
    have h₁ := card_sdiff_add_card_inter T L
    rw [inter_comm T L] at h₁
    unfold distance
    omega
  have h' := Nat.cast_le (α := ℝ) |>.mpr hd
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
  exact h'.trans (add_le_add_right (by linarith only [hA]) _)

/-- If the common part is large, trim it or extend it to exactly N colours.
This bound also covers positions where a list is empty. -/
theorem collapse (hn : 0 < n) {A : Finset P.Colour} (V : Fin n → Finset P.Colour)
    {ε : ℝ} (hε : 0 ≤ ε) (hA : (1 - ε) * (t*n : ℕ) ≤ (A.card : ℝ)) :
    ∃ T : Finset P.Colour, T.card = t*n ∧
      P.commonCost T ≤ 2 * P.templateCost A V + 2 * ε * n * ((t*n : ℕ) : ℝ)^2 := by
  obtain ⟨T,ht,hs⟩ := P.big_subset hn hε hA
  have h := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ.erase x) fun y _ =>
    sum_le_sum (s := univ) fun j _ => P.compare_large V ht hs x y j
  simp only [sum_add_distrib, ← mul_sum] at h
  refine ⟨T,ht,?_⟩
  rw [P.commonCost_eq ht]
  unfold templateCost
  simp only [sum_add_distrib]
  refine h.trans (add_le_add_right ?_ _)
  refine le_trans (b := (2 : ℝ) * ε * ∑ _x : Fin n, ∑ _y : Fin n, ∑ _j : Fin t,
    (↑(t*n : ℕ) : ℝ)) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      (fun _ _ _ => sum_nonneg fun _ _ => by positivity)
  · simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_mul]
    exact le_of_eq (by ring)

end ListEFL.Instance
end Common
