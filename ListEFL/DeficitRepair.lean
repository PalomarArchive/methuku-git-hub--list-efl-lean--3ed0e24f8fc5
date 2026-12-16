module

public import ListEFL.MixedTotals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section Sampling
/-! # Finite product sampling with prescribed successes -/
namespace ListEFL.Sampling
open Finset Real
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {p : ℝ}

def mass (p : ℝ) (S : Finset X) := (∏ _x ∈ S, p) * ∏ _x ∈ Sᶜ, (1-p)

theorem mass_nonneg (hp : 0 ≤ p) (hp' : p ≤ 1) (S : Finset X) : 0 ≤ mass p S :=
  mul_nonneg (prod_nonneg fun _ _ => hp) (prod_nonneg fun _ _ => sub_nonneg.mpr hp')

theorem generator (p : ℝ) (K : Finset X) (f : X → ℝ) :
    (∑ S : Finset X, mass p S * (if K ⊆ S then ∏ x ∈ S, f x else 0)) =
    (∏ x ∈ K, p*f x) * ∏ x ∈ Kᶜ, (p*f x + (1-p)) := by
  let g x := if x ∉ K then 1-p else 0
  have h (S : Finset X) : (∏ x ∈ Sᶜ, g x) =
      if K ⊆ S then ∏ _x ∈ Sᶜ, (1-p) else 0 := by
    unfold g
    rw [prod_ite_zero]
    have h' : (∀ x ∈ Sᶜ, x ∉ K) ↔ K ⊆ S := by
      simp only [mem_compl,subset_iff]
      exact ⟨fun hs x hx => by_contra fun hn => hs _ hn hx,fun hs x hx hk => hx (hs hk)⟩
    simp only [h']
  calc
    _ = ∑ S : Finset X, (∏ x ∈ S, p*f x) * ∏ x ∈ Sᶜ, g x := by
      apply sum_congr rfl
      intro S _
      rw [h,prod_mul_distrib]
      unfold mass
      split <;> ring
    _ = _ := by
      rw [← Fintype.prod_add (fun x => p*f x) g,← prod_mul_prod_compl K]
      congr 1
      · exact prod_congr rfl (fun x hx => by simp [g,hx])
      · exact prod_congr rfl (fun x hx => by simp [g,mem_compl.mp hx])

theorem event (p : ℝ) (K : Finset X) :
    (∑ S : Finset X, mass p S * (if K ⊆ S then 1 else 0)) = p^K.card := by
  simpa [show p + (1-p) = 1 by ring] using generator p K (fun _ => 1)

theorem total (X : Type) [Fintype X] [DecidableEq X] (p : ℝ) :
    (∑ S : Finset X, mass p S) = 1 := by
  simpa using event p (∅ : Finset X)

theorem singleton (p : ℝ) (x : X) :
    (∑ S : Finset X, mass p S * (if x ∈ S then 1 else 0)) = p := by
  simpa using event p ({x} : Finset X)

theorem pair (p : ℝ) (x y : X) (h : y ≠ x) :
    (∑ S : Finset X, mass p S * (if x ∈ S ∧ y ∈ S then 1 else 0)) = p*p := by
  simpa [insert_subset_iff,h.symm,pow_two] using event p ({x,y} : Finset X)

theorem small_exp {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1) : exp (x/2) ≤ 1+x := by
  apply (exp_bound_div_one_sub_of_interval (by linarith : 0 ≤ x/2) (by linarith)).trans
  apply (div_le_iff₀ (by linarith : 0 < 1-x/2)).mpr
  nlinarith


def fee (x : X) (w : X → ℝ) (a : ℝ) (S : Finset X) :=
  exp (-a/2) * (if x ∈ S then ∏ y ∈ S, exp (w y/2) else 0)

omit [Fintype X] in
theorem fee_nonneg (x : X) (w : X → ℝ) (a : ℝ) (S : Finset X) :
    0 ≤ fee x w a S := by
  unfold fee
  split
  · exact mul_nonneg (exp_pos _).le (prod_nonneg fun _ _ => (exp_pos _).le)
  · simp

omit [Fintype X] in
theorem fee_ge (x : X) (w : X → ℝ) (a : ℝ) (S : Finset X) (hx : x ∈ S)
    (h : a ≤ ∑ y ∈ S, w y) : 1 ≤ fee x w a S := by
  rw [fee,ite_eq_left hx,← exp_sum,← exp_add,Real.one_le_exp_iff]
  simp only [div_eq_mul_inv,← sum_mul]
  linarith

theorem moment (hp : 0 ≤ p) (hp' : p ≤ 1) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ 1) (x : X) :
    (∑ S : Finset X, mass p S * (if x ∈ S then ∏ y ∈ S, exp (w y/2) else 0)) ≤
    p*2*exp (p*∑ y, w y) := by
  have h := generator p {x} (fun y => exp (w y/2))
  simp only [singleton_subset_iff,prod_singleton] at h
  rw [h]
  have hu : exp (w x/2) ≤ 2 := (small_exp (hw x) (hw' x)).trans (by linarith [hw' x])
  have hl (y : X) : 0 ≤ p * exp (w y / 2) + (1-p) :=
    add_nonneg (mul_nonneg hp (exp_pos _).le) (sub_nonneg.mpr hp')
  refine mul_le_mul (mul_le_mul_of_nonneg_left hu hp) ?_ (prod_nonneg fun y _ => hl y)
    (by positivity)
  let A := ({x} : Finset X)ᶜ
  calc
    _ ≤ ∏ y ∈ A, exp (p*w y) := by
      refine prod_le_prod₀ (fun y _ => hl y) ?_
      intro y _
      apply le_trans _ (add_one_le_exp _)
      linarith only [mul_le_mul_of_nonneg_left (small_exp (hw y) (hw' y)) hp]
    _ ≤ _ := by
      rw [← exp_sum,← mul_sum,exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hw i) hp

theorem cost (hp : 0 ≤ p) (hp' : p ≤ 1) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hw' : ∀ x, w x ≤ 1) (a : ℝ) (ha : p*(∑ y, w y) ≤ a/4) (x : X) :
    (∑ S : Finset X, mass p S * fee x w a S) ≤ p*2*exp (-a/4) := by
  unfold fee
  simp only [mul_left_comm (mass p _) (exp _) _,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (moment hp hp' w hw hw' x) (exp_pos _).le).trans
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith

end
end ListEFL.Sampling
end Sampling

section Alteration
/-! # Alterations with a local family of weighted tests -/
namespace ListEFL.Sampling
open Finset Real
noncomputable section
variable {X J : Type} [Fintype X] [DecidableEq X] (bad : X → Finset X)
  (tests : X → Finset J) (w : J → X → ℝ) (a : J → ℝ) {p : ℝ}

def retain (S : Finset X) : Finset X := by
  classical
  exact S.filter fun x => (∀ y ∈ bad x, y ∉ S) ∧ ∀ j ∈ tests x, (∑ y ∈ S, w j y) ≤ a j

theorem safe (S : Finset X) (T : Finset X) (hT : T ⊆ retain bad tests w a S)
    (hw : ∀ j x, 0 ≤ w j x) (ha : ∀ j, 0 ≤ a j)
    (ht : ∀ x j, 0 < w j x → j ∈ tests x) :
    (∀ x ∈ T, ∀ y ∈ bad x, y ∉ T) ∧ ∀ j, (∑ y ∈ T, w j y) ≤ a j := by
  classical
  have hs : T ⊆ S := hT.trans (filter_subset _ _)
  refine ⟨fun _ hx y hy hz => (mem_filter.mp (hT hx)).2.1 y hy (hs hz),?_⟩
  intro j
  by_cases h : ∃ x ∈ T, 0 < w j x
  · obtain ⟨x,hx,hj⟩ := h
    exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hw j i)).trans
      ((mem_filter.mp (hT hx)).2.2 j (ht x j hj))
  · rw [sum_eq_zero fun x hx => le_antisymm (not_lt.mp fun hj => h ⟨x,hx,hj⟩) (hw j x)]
    exact ha j

theorem charge (S : Finset X) (x : X) :
    (if x ∈ S then (1:ℝ) else 0) ≤
      (if x ∈ retain bad tests w a S then 1 else 0) +
      (∑ y ∈ bad x, if x ∈ S ∧ y ∈ S then (1:ℝ) else 0) +
      ∑ j ∈ tests x, fee x (w j) (a j) S := by
  classical
  have hf (j : J) (_ : j ∈ tests x) := fee_nonneg x (w j) (a j) S
  have hb (y : X) (_ : y ∈ bad x) : (0:ℝ) ≤ (if x ∈ S ∧ y ∈ S then 1 else 0) := by
    split <;> norm_num
  have hl := sum_nonneg hf
  have hu := sum_nonneg hb
  have hh : (0:ℝ) ≤ (if x ∈ retain bad tests w a S then 1 else 0) := by split <;> norm_num
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    by_cases he : ∃ y ∈ bad x, y ∈ S
    · obtain ⟨y,hy,hy'⟩ := he
      have hh' := single_le_sum hb hy
      rw [ite_eq_left (And.intro hx hy')] at hh'
      linarith
    by_cases ht : ∃ j ∈ tests x, a j < ∑ y ∈ S, w j y
    · obtain ⟨j,hj,hj'⟩ := ht
      have h := (fee_ge x (w j) (a j) S hx hj'.le).trans (single_le_sum hf hj)
      linarith
    have h : x ∈ retain bad tests w a S := mem_filter.mpr
      ⟨hx,fun y hy hy' => he ⟨y,hy,hy'⟩,fun j hj => not_lt.mp fun hj' => ht ⟨j,hj,hj'⟩⟩
    rw [ite_eq_left h]
    linarith
  · rw [ite_eq_right hx]
    linarith

theorem survival (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : ∀ j x, 0 ≤ w j x)
    (hw' : ∀ j x, w j x ≤ 1) (mean : ∀ j, p*(∑ y, w j y) ≤ a j/4)
    (x : X) (hne : x ∉ bad x) (hb : p*(bad x).card ≤ 1/4)
    (ht : (∑ j ∈ tests x, exp (-a j/4)) ≤ 1/8) :
    p/2 ≤ ∑ S : Finset X, mass p S * (if x ∈ retain bad tests w a S then 1 else 0) := by
  have hh := sum_le_sum (s := univ) fun (S : Finset X) _ =>
    mul_le_mul_of_nonneg_left (charge bad tests w a S x) (mass_nonneg hp hp' S)
  rw [singleton] at hh
  simp only [mul_add,sum_add_distrib,mul_sum] at hh
  have h₁ : (∑ S : Finset X, ∑ y ∈ bad x, mass p S *
      (if x ∈ S ∧ y ∈ S then 1 else 0)) ≤ p/4 := by
    rw [sum_comm]
    have he := sum_congr (s₁ := bad x) rfl (fun y hy =>
      pair p x y (show y ≠ x from fun h => hne (h ▸ hy)))
    rw [he,sum_const,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hb hp]
  have h₂ : (∑ S : Finset X, ∑ j ∈ tests x, mass p S * fee x (w j) (a j) S) ≤ p/4 := by
    rw [sum_comm]
    apply (sum_le_sum (s := tests x) fun j _ =>
      cost hp hp' (w j) (hw j) (hw' j) (a j) (mean j) x).trans
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left ht hp]
  linarith only [hh,h₁,h₂]


/-- One family of tests for each candidate. The total tail bound only
involves tests in which this candidate can have a positive weight. -/
theorem sample (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : ∀ j x, 0 ≤ w j x)
    (hw' : ∀ j x, w j x ≤ 1) (ha : ∀ j, 0 ≤ a j)
    (mean : ∀ j, p*(∑ y, w j y) ≤ a j/4)
    (hne : ∀ x, x ∉ bad x) (hb : ∀ x, p*(bad x).card ≤ 1/4)
    (ht : ∀ x j, 0 < w j x → j ∈ tests x)
    (tail : ∀ x, (∑ j ∈ tests x, exp (-a j/4)) ≤ 1/8)
    (m : ℕ) (hm : (m:ℝ) ≤ Fintype.card X * (p/2)) :
    ∃ T : Finset X, T.card = m ∧ (∀ x ∈ T, ∀ y ∈ bad x, y ∉ T) ∧
      ∀ j, (∑ y ∈ T, w j y) ≤ a j := by
  classical
  let R := retain bad tests w a
  have hs := sum_le_sum (s := univ) fun x _ =>
    survival bad tests w a hp hp' hw hw' mean x (hne x) (hb x) (tail x)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_comm] at hs
  have hh (S : Finset X) : (∑ x : X, if x ∈ R S then (1:ℝ) else 0) = (R S).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    simp
  have h : ∃ S : Finset X, m ≤ (R S).card := by
    by_contra! hn
    have hi (S : Finset X) : ((R S).card:ℝ) ≤ (m:ℝ) - 1 := by
      rw [le_sub_iff_add_le]
      exact_mod_cast hn S
    have hg := sum_le_sum (s := univ) fun S _ =>
      mul_le_mul_of_nonneg_left (hi S) (mass_nonneg hp hp' S)
    rw [← sum_mul,total,one_mul] at hg
    simp only [← mul_sum,show retain bad tests w a = R from rfl,hh] at hs
    linarith only [hs,hm,hg]
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq hS
  exact ⟨T,hc,safe bad tests w a S T hT hw ha ht⟩

end
end ListEFL.Sampling
end Alteration

section IntegerTests
/-! # Integer bounds for local alteration at two different scales -/
namespace ListEFL.Sampling
open Finset Real
variable {X J : Type} [Fintype X] [DecidableEq X] {N n q m : ℕ}

/-- The polynomial estimate only has to hold above a fixed threshold. -/
def threshold (q : ℕ) := 32*(12*q)^3

theorem cubic (hq : 0 < q) (hn : threshold q ≤ n) :
    (32:ℝ)*n^2 ≤ exp ((n:ℝ)/(4*q)) := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hn' : (32:ℝ)*(12*q)^3 ≤ n := by exact_mod_cast hn
  let u : ℝ := n/(12*q)
  have hu : u^3 ≤ exp ((n:ℝ)/(4*q)) := by
    have h : (n:ℝ)/(4*q) = (↑(3:ℕ):ℝ)*u := by
      unfold u
      push_cast
      ring
    rw [h,exp_nat_mul]
    exact pow_le_pow_left₀ (by unfold u; positivity) ((le_add_of_nonneg_right
      zero_le_one).trans (add_one_le_exp _)) _
  apply le_trans _ hu
  unfold u
  rw [div_pow,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hn' (sq_nonneg (n:ℝ))]

theorem tail_bound (a B : J → ℕ) (K : Finset J) (hq : 0 < q) (hn : threshold q ≤ n)
    (hb : ∀ j ∈ K, 0 < B j) (hc : K.card ≤ 2*n^2) (hl : ∀ j ∈ K, n*B j ≤ q*a j) :
    (∑ j ∈ K, exp (-((a j:ℝ) / B j) / 4)) ≤ 1/16 := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let z : ℝ := n/(4*q)
  have ht (j) (hj : j ∈ K) : exp (-((a j:ℝ)/B j)/4) ≤ exp (-z) := by
    have h : (n:ℝ)*B j ≤ (q:ℝ)*a j := by exact_mod_cast hl j hj
    have b : (0:ℝ) < B j := by exact_mod_cast hb j hj
    apply exp_le_exp.mpr
    unfold z
    field_simp
    linarith only [h]
  apply (sum_le_sum ht).trans
  rw [sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have hh : (K.card:ℝ) ≤ 2*(n:ℝ)^2 := by exact_mod_cast hc
  unfold z
  linarith only [hh,cubic hq hn]

/-- At most two families of tests per item, at scales N and n.
The number of tests in either family may depend on the item. -/
theorem two_scales [DecidableEq J] (bad : X → Finset X) (L R : X → Finset J)
    (w : J → X → ℕ) (a B : J → ℕ) (hq : 0 < q) (hn : threshold q ≤ n) (hn' : n ≤ N)
    (hN : 8 ≤ N) (hm : N*m ≤ 4*Fintype.card X)
    (hne : ∀ x, x ∉ bad x) (hc : ∀ x, 32*(bad x).card ≤ N)
    (hb : ∀ j, 0 < B j) (hw : ∀ j x, w j x ≤ B j)
    (hmean : ∀ j, 32*(∑ x, w j x) ≤ N*a j)
    (ht : ∀ x j, 0 < w j x → j ∈ L x ∪ R x)
    (hl : ∀ x, (L x).card ≤ 2*N^2) (hr : ∀ x, (R x).card ≤ 2*n^2)
    (hL : ∀ x, ∀ j ∈ L x, N*B j ≤ q*a j) (hR : ∀ x, ∀ j ∈ R x, n*B j ≤ q*a j) :
    ∃ T : Finset X, T.card = m ∧ (∀ x ∈ T, ∀ y ∈ bad x, y ∉ T) ∧
      ∀ j, (∑ y ∈ T, w j y) ≤ a j := by
  have hp : (8:ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (0:ℝ) < N := by linarith
  have hb' (j) : (0:ℝ) < B j := by exact_mod_cast hb j
  let W (j) (x) := (w j x:ℝ)/B j
  let U (j) := (a j:ℝ)/B j
  have hμ (j) : 8/(N:ℝ)*(∑ x, W j x) ≤ U j/4 := by
    have h : (32:ℝ)*∑ x, (w j x:ℝ) ≤ (N:ℝ)*a j := by exact_mod_cast hmean j
    have b := hb' j
    unfold U W
    simp only [div_eq_mul_inv,← sum_mul]
    field_simp
    linarith only [h]
  have hδ (x) : 8/(N:ℝ)*(bad x).card ≤ 1/4 := by
    have h : (32:ℝ)*(bad x).card ≤ N := by exact_mod_cast hc x
    field_simp
    linarith only [h]
  have hT (x) (j) (h : 0 < W j x) : j ∈ L x ∪ R x := by
    apply ht
    by_contra! he
    simp [W,Nat.eq_zero_of_le_zero he] at h
  have hB (x) : (∑ j ∈ L x ∪ R x, exp (-U j/4)) ≤ 1/8 := by
    have h₁ := tail_bound a B (L x) hq (hn.trans hn') (fun j _ => hb j) (hl x) (hL x)
    have h₂ := tail_bound a B (R x) hq hn (fun j _ => hb j) (hr x) (hR x)
    have h : (∑ j ∈ L x ∪ R x, exp (-U j/4)) + (∑ j ∈ L x ∩ R x, exp (-U j/4)) =
        (∑ j ∈ L x, exp (-U j/4)) + (∑ j ∈ R x, exp (-U j/4)) := sum_union_inter
    have hh : 0 ≤ ∑ j ∈ L x ∩ R x, exp (-U j/4) :=
      sum_nonneg fun _ _ => (exp_pos _).le
    unfold U at *
    linarith only [h,h₁,h₂,hh]
  have hsize : (m:ℝ) ≤ Fintype.card X * (8/(N:ℝ)/2) := by
    have h : (N:ℝ)*m ≤ 4*(Fintype.card X:ℝ) := by exact_mod_cast hm
    field_simp
    linarith only [h]
  obtain ⟨T,hc',hs,hg⟩ := sample bad (fun x => L x ∪ R x) W U
    (by positivity) ((div_le_one h0).mpr hp) (fun j x => by unfold W; positivity)
    (fun j x => (div_le_one (hb' j)).mpr (by exact_mod_cast hw j x))
    (fun j => by unfold U; positivity) hμ hne hδ hT hB m hsize
  refine ⟨T,hc',hs,fun j => ?_⟩
  have h := hg j
  unfold W U at h
  simp only [div_eq_mul_inv,← sum_mul] at h
  have hh := le_of_mul_le_mul_right h (inv_pos.mpr (hb' j))
  exact_mod_cast hh

end ListEFL.Sampling
end IntegerTests

section BeforeAdditions
/-! # From the state before the private additions to a full colouring -/
namespace ListEFL.Extras
open Finset Orientation Parity Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b l h : ℕ}

theorem after (h : Selected H D P A L e R f t F)
    (hi : Trim.Initial H D (enlarged P A) e t N d k F) :
    Trim.Initial (fun i : ↥Rᶜ => H i.val) D P e t N d k (3*F) := by
  obtain ⟨hd,hp⟩ := same_sets H D P A L e R f h
  have hs := Trim.surplus H D (enlarged P A) L e R f hi.pairs h.valid hi.disjoint hi.surplus
  rw [hd,hp] at hs
  refine ⟨fun i => hi.pairs _,?_,hi.order,hi.order'.trans (by omega),hi.small.trans (by omega),
    hi.size,hi.size'.trans (by omega),hi.gap,?_,?_,?_,?_,
    fun c => ⟨(hi.column c).1,(hi.column c).2.trans (by omega)⟩,
    fun v => (hi.vertex v).trans (by omega),hs⟩
  · intro x y hxy
    rw [restricted_card Rᶜ (fun i => x ∈ H i ∧ y ∈ H i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hi.cap x y hxy)
  · intro v
    rw [restricted_degree]
    have := degree_split H R v
    have := hi.degree v
    have := h.load v
    omega
  · intro c
    have hsub : univ.filter (fun v => c ∈ P v) ⊆ univ.filter fun v => c ∈ enlarged P A v :=
      fun v hv => mem_filter.mpr ⟨mem_univ _,mem_union_left _ (mem_filter.mp hv).2⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans ((hi.owners _).trans (by omega))
  · intro v
    obtain ⟨h₁,h₂⟩ := hi.privateSize v
    have hx := Trim.private_size H (enlarged P A) R f v
    rw [hp] at hx
    have hy : (P v).card ≤ (enlarged P A v).card := card_le_card subset_union_left
    have := h.load v
    constructor <;> omega
  · intro v c hc
    exact hi.disjoint v c (mem_union_left _ hc)

structure Ready (t N d k F b l h : ℕ) : Prop where
  initial : Trim.Initial H D (enlarged P A) e t N d k F
  additions : ∀ v, b+1+(A v).card ≤ F
  owners : ∀ c, (column A c).card ≤ h
  quota : t*h ≤ F
  receivers : 2*(∑ v, (A v).card) ≤ (b+1)*l
  support : ∀ v, ∀ c ∈ A v, b+1+(A v).card + t*(2*h+l) <
    (Immediate.listed H (eligible H P A L e) v c).card
  length : ∀ i, N ≤ (L i).card+F
  stars : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (Trim.template H P e i \ L i).card) ≤ F*N
  names : ∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N
  supply : ∀ v, ∀ c ∈ Trim.target D P e v, N ≤ d*(Immediate.listed H L v c).card

set_option maxHeartbeats 800000 in
/-- The common and old private colours have a fixed availability
lower bound. The supply for an addition may vary with its owner. -/
theorem finish (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (t N k F b l h : ℕ), 0 < t → Q*F ≤ N →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] [Nonempty C]
      (H : I → Finset V) (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C),
      Ready H D P A L e t N d k F b l h →
      ∃ g : I → C, (∀ i, g i ∈ L i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → g i ≠ g j := by
  classical
  obtain ⟨Q,hQ,hgap⟩ := Trim.from_stars (2*d) (by omega)
  refine ⟨3*Q+6*d,by omega,?_⟩
  intro t N k F b l h ht hF I V B C _ _ _ _ _ _ _ _ H D P A L e h₀
  have hi := h₀.initial
  obtain ⟨R,f,hf⟩ := select H D P A L e hi.pairs hi.cap h₀.additions h₀.owners
    h₀.quota h₀.receivers h₀.support
  have ha := after H D P A L e R f hf hi
  have hgap' : N ≤ 2*d*k := hi.gap.trans (Nat.mul_le_mul_right _ (by omega))
  have ha' : Trim.Initial (fun i : ↥Rᶜ => H i.val) D P e t N (2*d) k (3*F) :=
    {ha with gap := hgap'}
  have hdeg (v) : deg H v ≤ N := by
    have hh := sum_le_sum (s := univ) fun y _ => cap H hi.cap univ v y
    rw [degree_sum H univ hi.pairs,sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm] at hh
    exact hh.trans hi.order
  rw [Nat.add_mul] at hF
  have hR : Q*(3*F) ≤ N := by linarith only [hF,Nat.zero_le (d*F)]
  have hsup (v) (c) (hc : c ∈ Trim.target D P e v) :
      N ≤ 2*d*(Immediate.listed (fun i : ↥Rᶜ => H i.val)
        (fun i => Trim.lists H L R f i.val) v c).card := by
    have hh := supply H D P A L e R f hf hi.pairs hi.cap v c hc
    linarith only [Nat.mul_le_mul_left d hh,h₀.supply v c hc,hF,Nat.zero_le (Q*F)]
  obtain ⟨g,hg,hg'⟩ := hgap t N k (3*F) ht hR (↥Rᶜ) V B C (fun i => H i.val) D P (fun i => Trim.lists H L R f i.val)
    e ha' (fun i => row_bound H L R f hi.pairs hf.load _ (h₀.length i.val))
    (fun v => star_bound H P L e R f hi.pairs hf.load v (hdeg v) (h₀.stars v))
    (fun x => name_bound H D P A L e R f hf x (h₀.names x)) hsup
  exact Trim.restore_plain H D (enlarged P A) L e R f hf.valid g hg hg'

end ListEFL.Extras
end BeforeAdditions

section CandidateMass
namespace ListEFL.Candidates
open Finset Reserve Demands Orientation
variable {I V C X J : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  (H : I → Finset V) (r : X → I) (f : X → C) (U : J → Finset I) (v : J → V) (c : J → C)
  {t n N q m F : ℕ}

def row (i : I) := univ.filter fun x => r x = i
def byName (a : C) := univ.filter fun x => f x = a
def atName (u : V) (a : C) := (byName f a).filter fun x => u ∈ H (r x)

structure Sparse (F : ℕ) : Prop where
  onRow : ∀ i, 128*(row r i).card ≤ F
  onName : ∀ u a, 128*(atName H r f u a).card ≤ F

def clash (x : X) :=
  (row r (r x) ∪ (H (r x)).biUnion (fun u => atName H r f u (f x))).erase x

def loss (W : Finset I) (u : V) (i : I) := ∑ y ∈ H i, mult H W u y

omit [Fintype I] [Fintype V] [Fintype C] in
theorem conflicts (hp : ∀ i, (H i).card = 2) (hs : Sparse H r f F)
    (hF : F ≤ N) (x : X) : 32*(clash H r f x).card ≤ N := by
  have h := sum_le_sum (s := H (r x)) fun u _ => hs.onName u (f x)
  rw [← mul_sum,sum_const,Nat.nsmul_eq_mul,hp] at h
  have hu : (clash H r f x).card ≤ (row r (r x)).card +
      ∑ u ∈ H (r x), (atName H r f u (f x)).card := card_erase_le.trans ((card_union_le (row r (r x))
    ((H (r x)).biUnion (fun u => atName H r f u (f x)))).trans
      (Nat.add_le_add_left card_biUnion_le _))
  have := hs.onRow (r x)
  omega

omit [Fintype I] [Fintype V] [Fintype C] [DecidableEq X] in
theorem on_set (hs : Sparse H r f F) (W : Finset I) :
    128*(univ.filter fun x => r x ∈ W).card ≤ F*W.card := by
  have h := sum_le_sum (s := W) fun i _ => hs.onRow i
  unfold row at h
  rw [← mul_sum,sum_card_fiberwise_eq_card_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm W.card] at h
  exact h

omit [Fintype V] [Fintype C] [DecidableEq X] in
theorem at_vertex (hs : Sparse H r f F) (u : V) (hd : deg H u ≤ N) :
    32*(univ.filter fun x => u ∈ H (r x)).card ≤ N*F := by
  have hh := (on_set H r f hs (univ.filter fun i => u ∈ H i)).trans
    (Nat.mul_le_mul_left F hd)
  simp only [mem_filter,mem_univ,true_and] at hh
  rw [Nat.mul_comm N]
  omega

omit [Fintype I] [Fintype C] [DecidableEq X] in
theorem class_size (hp : ∀ i, (H i).card = 2) (hs : Sparse H r f F)
    (ho : t*Fintype.card V ≤ N) (a : C) : 32*((byName f a).card*t) ≤ N*F := by
  have h := sum_le_sum (s := univ) fun u _ => hs.onName u a
  unfold atName at h
  rw [← mul_sum,sum_const,card_univ,Nat.nsmul_eq_mul] at h
  have he := handshake (fun x : ↥(byName f a) => H (r x.val)) (fun _ => hp _)
  have he' (u : V) := restricted_card (byName f a) (fun x => u ∈ H (r x))
  simp only [deg,he',Fintype.card_coe] at he
  rw [he] at h
  linarith only [Nat.mul_le_mul_left t h,Nat.mul_le_mul_right F ho,
    Nat.zero_le ((byName f a).card*t)]

omit [Fintype V] [DecidableEq I] in
theorem bounded (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (W : Finset I) (u : V) (i : I) : loss H W u i ≤ 2*t := by
  have h := sum_le_sum (s := H i) fun y _ => cap H ht W u y
  rwa [sum_const,hp,Nat.nsmul_eq_mul] at h

omit [Fintype I] [Fintype C] [DecidableEq X] in
theorem weighted (hp : ∀ i, (H i).card = 2) (hs : Sparse H r f F) (hF : F ≤ N)
    (a : C) (W : Finset I) (u : V) :
    128*(∑ x ∈ byName f a, loss H W u (r x)) ≤ N*W.card := by
  have he (x : X) : loss H W u (r x) =
      ∑ y, if y ∈ H (r x) then mult H W u y else 0 := by
    rw [← sum_filter]
    simp [loss]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  have h (y : V) (_ : y ∈ univ) :
      128*(∑ x ∈ byName f a, if y ∈ H (r x) then mult H W u y else 0) ≤
      N*mult H W u y := by
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ((hs.onName y a).trans hF)
  apply (sum_le_sum h).trans
  rw [← mul_sum,degree_sum H W hp]
  exact Nat.mul_le_mul_left _ (card_filter_le _ _)

end ListEFL.Candidates
end CandidateMass

section CandidateTests
namespace ListEFL.Candidates
open Finset Reserve Demands Orientation
variable {I V C X J : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  (H : I → Finset V) (r : X → I) (f : X → C) (U : J → Finset I) (v : J → V) (c : J → C)
  {t n N q m F : ℕ}

abbrev Test (V C J : Type) := (V ⊕ J) ⊕ (C ⊕ J)

def weight (t : ℕ) : Test V C J → X → ℕ
  | .inl (.inl u), x => if u ∈ H (r x) then 1 else 0
  | .inl (.inr j), x => if r x ∈ U j then 4 else 0
  | .inr (.inl a), x => if f x = a then t else 0
  | .inr (.inr j), x => if f x = c j then 4*loss H (U j) (v j) (r x) else 0

def limit (F : ℕ) : Test V C J → ℕ
  | .inl (.inl _) | .inr (.inl _) => F
  | .inl (.inr j) | .inr (.inr j) => (U j).card

def unit (t : ℕ) : Test V C J → ℕ
  | .inl (.inl _) => 1
  | .inl (.inr _) => 4
  | .inr (.inl _) => t
  | .inr (.inr _) => 8*t

def large : Finset (Test V C J) := (univ : Finset (V ⊕ J)).image Sum.inl
def localTests (a : C) : Finset (Test V C J) :=
  insert (.inr (.inl a)) ((univ.filter fun j => c j = a).image fun j => .inr (.inr j))

structure Scales (t n N q F : ℕ) : Prop where
  positive : 0 < t
  equiv : t*n = N
  order : Fintype.card V ≤ n
  big : 0 < q
  growth : Sampling.threshold q ≤ n
  size : 8 ≤ N
  small : F ≤ N
  lower : N ≤ q*F
  support : ∀ j, 8*N ≤ q*(U j).card
  count : Fintype.card J ≤ N^2
  names : ∀ a, (univ.filter fun j => c j = a).card ≤ n

omit [Fintype V] [Fintype J] [Fintype I] [Fintype C] [DecidableEq C] [DecidableEq I] [DecidableEq J] [DecidableEq V] in
theorem unit_pos (ht : 0 < t) : ∀ j : Test V C J, 0 < unit t j := by
  rintro ((u|j)|(a|j)) <;> simp [unit,ht]

omit [Fintype V] [Fintype C] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J] in
theorem weight_le (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) :
    ∀ j x, weight H r f U v c t j x ≤ unit t j := by
  rintro ((u|j)|(a|j)) x <;> simp only [weight,unit] <;> split <;> try omega
  have := bounded H hp ht (U j) (v j) (r x)
  omega

omit [Fintype C] [DecidableEq X] [Fintype J] [DecidableEq J] in
theorem mean (hp : ∀ i, (H i).card = 2) (hs : Sparse H r f F) (hF : F ≤ N)
    (ho : t*Fintype.card V ≤ N) (hd : ∀ u, deg H u ≤ N) :
    ∀ j, 32*(∑ x, weight H r f U v c t j x) ≤ N*limit U F j := by
  rintro ((u|j)|(a|j)) <;> simp only [weight,limit]
  · rw [← card_filter]; exact at_vertex H r f hs u (hd u)
  · rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
    linarith only [on_set H r f hs (U j),Nat.mul_le_mul_right (U j).card hF]
  · rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]
    exact class_size H r f hp hs ho a
  · rw [← sum_filter,← mul_sum,← Nat.mul_assoc]
    exact weighted H r f hp hs hF _ _ _

omit [Fintype I] [Fintype C] [DecidableEq X] [Fintype X] in
theorem relevant (x : X) (j : Test V C J) (h : 0 < weight H r f U v c t j x) :
    j ∈ large ∪ localTests c (f x) := by
  rcases j with j|a|j
  · exact mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  · by_cases he : f x = a
    · subst a; exact mem_union_right _ (mem_insert_self ..)
    · simp [weight,he] at h
  · by_cases he : f x = c j
    · exact mem_union_right _ (mem_insert_of_mem (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,he.symm⟩,rfl⟩))
    · simp [weight,he] at h

omit [Fintype C] in
theorem pick (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hs : Sparse H r f F) (h : Scales (V := V) U c t n N q F)
    (hm : N*m ≤ 4*Fintype.card X) :
    ∃ T : Finset X, T.card = m ∧ (∀ x ∈ T, ∀ y ∈ clash H r f x, y ∉ T) ∧
      ∀ j, (∑ x ∈ T, weight H r f U v c t j x) ≤ limit U F j := by
  have ho := (Nat.mul_le_mul_left t h.order).trans_eq h.equiv
  have hn : n ≤ N := (Nat.le_mul_of_pos_left n h.positive).trans_eq h.equiv
  have hd (u) : deg H u ≤ N := by
    have hh := sum_le_sum (s := univ) fun y _ => cap H ht univ u y
    rw [degree_sum H univ hp,sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm] at hh
    exact hh.trans ho
  refine Sampling.two_scales (clash H r f) (fun _ => large) (fun x => localTests c (f x))
    (weight H r f U v c t) (limit U F) (unit t) h.big h.growth hn h.size hm
    (fun x => notMem_erase _ _) (conflicts H r f hp hs h.small) (unit_pos h.positive)
    (weight_le H r f U v c hp ht) (mean H r f U v c hp hs h.small ho hd)
    (relevant H r f U v c) ?_ ?_ ?_ ?_
  · intro x
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_sum]
    have := h.count
    nlinarith [h.order.trans hn]
  · intro x
    refine (card_insert_le _ _).trans ((Nat.add_le_add_right card_image_le _).trans ?_)
    have hpos : 1 ≤ n := by
      have he := h.equiv
      have hh := h.size
      by_contra! hz
      rw [show n = 0 by omega,Nat.mul_zero] at he
      omega
    nlinarith [h.names (f x)]
  · intro x j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    cases u with
    | inl u => simpa [unit,limit] using h.lower
    | inr j => simp only [unit,limit]; have := h.support j; omega
  · intro x j hj
    rcases mem_insert.mp hj with rfl | hej
    · simp only [unit,limit,Nat.mul_comm n,h.equiv]; exact h.lower
    obtain ⟨k,_,rfl⟩ := mem_image.mp hej
    simp only [unit,limit]
    linarith only [h.support k,h.equiv]

end ListEFL.Candidates
end CandidateTests

section CandidateRows
namespace ListEFL.Candidates
open Finset Reserve Demands Orientation
variable {I V C X J : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  (H : I → Finset V) (r : X → I) (f : X → C) (U : J → Finset I) (v : J → V) (c : J → C)
  {t n N q m F : ℕ}

structure Assignment (W : I → Finset C) (R : Finset I) (g : I → C) (t F m : ℕ) : Prop where
  size : R.card = m
  valid : Legal H (fun _ => univ) W R g
  load : ∀ u, degree H R u ≤ F
  quota : ∀ a, t*(uses R g a).card ≤ F
  first : ∀ j, 4*(R.filter fun i => i ∈ U j).card ≤ (U j).card
  second : ∀ j, 4*(∑ i ∈ uses R g (c j), loss H (U j) (v j) i) ≤ (U j).card

set_option maxHeartbeats 800000 in
theorem assign [Nonempty C] (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hs : Sparse H r f F) (h : Scales (V := V) U c t n N q F)
    (hm : N*m ≤ 4*Fintype.card X) (W : I → Finset C) (hw : ∀ x, f x ∈ W (r x)) :
    ∃ R g, Assignment H U v c W R g t F m := by
  classical
  obtain ⟨T,hT,hs',hb⟩ := pick H r f U v c hp ht hs h hm
  have hi : Set.InjOn r ↑T := by
    intro x hx y hy he
    by_contra hn
    exact hs' x hx y (mem_erase.mpr ⟨Ne.symm hn,mem_union_left _
      (mem_filter.mpr ⟨mem_univ _,he.symm⟩)⟩) hy
  let R := T.image r
  let g (i) : C := if h : i ∈ R then f (Classical.choose (mem_image.mp h))
    else Classical.arbitrary C
  have hg (x) (hx : x ∈ T) : g (r x) = f x := by
    have hr : r x ∈ R := mem_image_of_mem r hx
    rw [show g (r x) = _ from dite_eq_left hr]
    obtain ⟨h₁,h₂⟩ := Classical.choose_spec (mem_image.mp hr)
    exact congrArg f (hi h₁ hx h₂)
  have hsum (z : I → C → ℕ) : (∑ i ∈ R, z i (g i)) = ∑ x ∈ T, z (r x) (f x) := by
    unfold R
    rw [sum_image hi]
    exact sum_congr rfl fun x hx => by rw [hg x hx]
  refine ⟨R,g,(card_image_of_injOn hi).trans hT,⟨?_,fun _ _ _ _ => mem_univ _,?_⟩,?_,?_,?_,?_⟩
  · intro i hi'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    rw [hg x hx]; exact hw x
  · intro i hi' j hj hne hmeet he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨u,hu⟩ := hmeet
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hu
    rw [hg x hx,hg y hy] at he
    exact hs' x hx y (mem_erase.mpr ⟨fun h => hne (congrArg r h.symm),
      mem_union_right _ (mem_biUnion.mpr ⟨u,h₁,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,he.symm⟩,h₂⟩⟩)⟩) hy
  · intro u
    unfold degree R
    rw [card_filter,sum_image hi]
    exact hb (.inl (.inl u))
  · intro a
    have he := hsum (fun _ d => if d = a then t else 0)
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at he
    exact he.le.trans (hb (.inr (.inl a)))
  · intro j
    have he := hsum (fun i _ => if i ∈ U j then 4 else 0)
    rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at he
    exact he.le.trans (hb (.inl (.inr j)))
  · intro j
    have he := hsum (fun i d => if d = c j then 4*loss H (U j) (v j) i else 0)
    rw [← sum_filter,← mul_sum] at he
    exact he.le.trans (hb (.inr (.inr j)))

/-- A selected occurrence of a colour can block at most the total
multiplicity from the owner to its two endpoints. -/
def blocked (Z : Finset I) (u : V) (i : I) :=
  (H i).biUnion fun y => Z.filter fun j => u ≠ y ∧ u ∈ H j ∧ y ∈ H j

omit [Fintype C] [Fintype V] in
theorem preserve (Z : Finset I) (u : V) (a : C) (R : Finset I) (g : I → C)
    (h₁ : 4*(R.filter fun i => i ∈ Z).card ≤ Z.card)
    (h₂ : 4*(∑ i ∈ uses R g a, loss H Z u i) ≤ Z.card)
    (hz : ∀ i ∈ Z, u ∈ H i) (hn : a ∉ used H R g u)
    (p : I → Prop) [DecidablePred p] (hp : ∀ i ∈ Z, (∀ y ∈ H i, a ∉ used H R g y) → p i) :
    Z.card ≤ 2*(Rᶜ.filter p).card := by
  let B := (uses R g a).biUnion (blocked H Z u)
  have hb : B.card ≤ ∑ i ∈ uses R g a, loss H Z u i :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_biUnion_le)
  have hs : Z ⊆ (Rᶜ.filter p ∪ R.filter (fun i => i ∈ Z)) ∪ B := by
    intro i hi
    by_cases hr : i ∈ R
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,hi⟩))
    by_cases hh : i ∈ B
    · exact mem_union_right _ hh
    refine mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_compl.mpr hr,hp i hi ?_⟩))
    intro y hy ha
    have hne : u ≠ y := fun e => hn (e.symm ▸ ha)
    obtain ⟨j,hj,hyj,he⟩ := (mem_used H).mp ha
    exact hh (mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨hj,he⟩,
      mem_biUnion.mpr ⟨y,hyj,mem_filter.mpr ⟨hi,hne,hz i hi,hy⟩⟩⟩)
  have := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

end ListEFL.Candidates
end CandidateRows

section DeficitLists
namespace ListEFL.Deficit
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b l h q m n : ℕ}

abbrev Owner := ↥(jobs A)
def around (j : Owner A) := Immediate.listed H (eligible H P A L e) j.val.1 j.val.2

def Chosen (t F m : ℕ) :=
  Assignment H (around H P A L e) (fun j => j.val.1) (fun j => j.val.2)
    (Trim.outside H (enlarged P A) L e) R f t F m

omit [Fintype V] [DecidableEq I] [Fintype I] [DecidableEq B] in
theorem keep (hg : Legal H (fun _ => univ) (Trim.outside H (enlarged P A) L e) R f)
    (v) (c) (hc : c ∈ enlarged P A v) : c ∉ used H R f v := by
  intro hn
  obtain ⟨i,hi,hv,rfl⟩ := (mem_used H).mp hn
  exact (mem_sdiff.mp (hg.row i hi)).2
    (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hc⟩))

omit [DecidableEq B] in
theorem untouched (hc : Chosen H P A L e R f t F m) :
    Selected H D P (fun _ => ∅) L e R f t F := by
  have h : Assignment H (around H P A L e) (fun j => j.val.1) (fun j => j.val.2)
      (Trim.outside H (enlarged P A) L e) R f t F m := hc
  have ho (i) (hi : i ∈ R) := mem_sdiff.mp (h.valid.row _ hi)
  have he (i) (hi : i ∈ R) (x : B) : f i ≠ e x :=
    fun hh => (ho i hi).2 (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,hh.symm⟩))
  have hk (v) (c) (hc : c ∈ P v) := keep H P A L e R f h.valid v c (mem_union_left _ hc)
  refine ⟨⟨⟨fun i hi => (ho i hi).1,h.valid.valid,h.valid.proper⟩,
    fun i hi x hh => (he i hi x hh).elim,?_⟩,fun _ => empty_subset _,hk,?_,h.load,h.quota⟩
  · intro i hi v hv u _ h₁ _
    exact (hk v (f i) (by simpa [enlarged] using h₁) ((mem_used H).mpr ⟨i,hi,hv,rfl⟩)).elim
  · intro v x hh
    obtain ⟨i,hi,_,he'⟩ := (mem_used H).mp hh
    exact he i hi x he'

omit [DecidableEq B] in
theorem still_available (hc : Chosen H P A L e R f t F m)
    (v : V) (a : C) (ha : a ∈ A v) :
    (Immediate.listed H (eligible H P A L e) v a).card ≤
    2*(Immediate.listed (fun i : ↥Rᶜ => H i.val)
      (eligible (fun i : ↥Rᶜ => H i.val) P A (fun i => Trim.lists H L R f i.val) e) v a).card := by
  let j : Owner A := ⟨(v,a),mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  let Z := Immediate.listed H (eligible H P A L e) v a
  have h : Assignment H (around H P A L e) (fun j => j.val.1) (fun j => j.val.2)
      (Trim.outside H (enlarged P A) L e) R f t F m := hc
  have hn := keep H P A L e R f h.valid v a (mem_union_right _ ha)
  have hx : (Immediate.listed (fun i : ↥Rᶜ => H i.val)
      (eligible (fun i : ↥Rᶜ => H i.val) P A (fun i => Trim.lists H L R f i.val) e) v a).card =
      (Rᶜ.filter fun i => v ∈ H i ∧ a ∈ eligible H P A (Trim.lists H L R f) e i).card :=
    restricted_card Rᶜ (fun i => v ∈ H i ∧ a ∈ eligible H P A (Trim.lists H L R f) e i)
  rw [hx]
  refine preserve H Z v a R f (h.first j) (h.second j) (fun i hi => (mem_filter.mp hi).2.1)
    hn _ ?_
  intro i hi hkeep
  obtain ⟨hv,hl⟩ := (mem_filter.mp hi).2
  obtain ⟨ho,hs⟩ := mem_filter.mp hl
  obtain ⟨hl',hn'⟩ := mem_sdiff.mp ho
  exact ⟨hv,mem_filter.mpr ⟨mem_sdiff.mpr
    ⟨(Trim.mem_lists H L R f).mpr ⟨hl',hkeep⟩,hn'⟩,hs⟩⟩

end ListEFL.Deficit
end DeficitLists

section DeficitBudget
namespace ListEFL.Deficit
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b l h q m n : ℕ}
structure Budget (t N d k F m : ℕ) : Prop where
  pairs : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  order : t*Fintype.card V ≤ N
  order' : N ≤ t*Fintype.card V+F
  small : t ≤ F
  size : Fintype.card B+2*k ≤ N
  size' : N ≤ Fintype.card B+2*k+F
  gap : N ≤ d*k
  degree : ∀ v, t*(Fintype.card V-1) ≤ deg H v+F
  owners : ∀ c, t*(univ.filter fun v => c ∈ P v).card ≤ F
  privateSize : ∀ v, k ≤ (P v).card+F ∧ (P v).card ≤ k+F
  disjoint : ∀ v c, e c ∉ P v
  column : ∀ c, (column D c).card % 2 = 0 ∧ t*(column D c)ᶜ.card ≤ F
  vertex : ∀ v, Fintype.card B ≤ (D v).card+F
  surplus : 2 * Fintype.card I ≤ (∑ v, ((D v).card + 2 * (P v).card)) + 2*m


structure Input (t N d k F b l h q m : ℕ) : Prop where
  initial : Budget H D (enlarged P A) e t N d k F m
  additions : ∀ v, b+1+(A v).card ≤ F
  owners : ∀ c, (column A c).card ≤ h
  quota : t*h ≤ F
  receivers : 2*(∑ v, (A v).card) ≤ (b+1)*l
  support : ∀ v, ∀ c ∈ A v, 2*(b+1+(A v).card + t*(2*h+l)) <
    (Immediate.listed H (eligible H P A L e) v c).card
  length : ∀ i, N ≤ (L i).card+F
  stars : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (Trim.template H P e i \ L i).card) ≤ F*N
  names : ∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N
  supply : ∀ v, ∀ c ∈ Trim.target D P e v, N ≤ d*(Immediate.listed H L v c).card
  growth : N ≤ q*F
  uniform : ∀ v, ∀ c ∈ A v, 8*N ≤ q*(Immediate.listed H (eligible H P A L e) v c).card

omit [DecidableEq I] in
theorem params (hi : Input H D P A L e t N d k F b l h q m)
    (ht : 0 < t) (hq : 0 < q) (hn : Sampling.threshold q ≤ n)
    (hs : 8 ≤ N) (heq : t*n = N) (hF : F ≤ N) :
    Scales (V := V) (around H P A L e) (fun j => j.val.2) t n N q F := by
  have ho := Nat.le_of_mul_le_mul_left (hi.initial.order.trans_eq heq.symm) ht
  have hv := ho.trans ((Nat.le_mul_of_pos_left n ht).trans_eq heq)
  refine ⟨ht,heq,ho,hq,hn,hs,hF,hi.growth,fun j => hi.uniform _ _ (mem_filter.mp j.property).2,?_,?_⟩
  · have hJ := sum_le_sum (s := univ) fun v _ => jobs_vertex A v
    unfold Immediate.byVertex at hJ
    rw [sum_card_fiberwise_eq_card_filter] at hJ
    simp only [mem_univ,filter_true] at hJ
    have h' := sum_le_sum (s := univ) fun v _ =>
      (show (A v).card ≤ N by have := hi.additions v; omega)
    rw [sum_const,Nat.nsmul_eq_mul,card_univ] at h'
    rw [Fintype.card_coe,pow_two]
    exact hJ.trans (h'.trans (Nat.mul_le_mul_right N hv))
  · intro a
    rw [restricted_card (jobs A) (fun j => j.2 = a)]
    exact (jobs_name A a).trans ((card_filter_le _ _).trans (by rw [card_univ]; exact ho))

theorem reduced (hi : Budget H D (enlarged P A) e t N d k F m)
    (hg : Chosen H P A L e R f t F m) :
    Trim.Initial (fun i : ↥Rᶜ => H i.val) D (enlarged P A) e t N d k (3*F) := by
  unfold Chosen at hg
  refine ⟨fun i => hi.pairs _,?_,hi.order,hi.order'.trans (by omega),hi.small.trans (by omega),
    hi.size,hi.size'.trans (by omega),hi.gap,?_,fun a => (hi.owners a).trans (by omega),
    ?_,hi.disjoint,fun a => ⟨(hi.column a).1,(hi.column a).2.trans (by omega)⟩,
    fun v => (hi.vertex v).trans (by omega),?_⟩
  · intro x y hxy
    rw [restricted_card Rᶜ (fun i => x ∈ H i ∧ y ∈ H i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hi.cap x y hxy)
  · intro v
    rw [restricted_degree]
    have := degree_split H R v
    have := hi.degree v
    have := hg.load v
    omega
  · intro v
    obtain ⟨h₁,h₂⟩ := hi.privateSize v
    constructor <;> omega
  · have hh := hi.surplus
    have he := hg.size
    rw [Fintype.card_coe,card_compl]
    omega

theorem restore_input (hi : Input H D P A L e t N d k F b l h q m)
    (hg : Chosen H P A L e R f t F m) (hs : 6*d*F ≤ N) :
    Ready (fun i : ↥Rᶜ => H i.val) D P A (fun i => Trim.lists H L R f i.val)
      e t N (2*d) k (3*F) b l h := by
  have hred := reduced H D P A L e R f hi.initial hg
  have h := untouched H D P A L e R f hg
  have hgap := hi.initial.gap.trans (Nat.mul_le_mul_right k (show d ≤ 2*d by omega))
  have hd (u) : deg H u ≤ N := by
    have hh := sum_le_sum (s := univ) fun y _ => cap H hi.initial.cap univ u y
    rw [degree_sum H univ hi.initial.pairs,sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm] at hh
    exact hh.trans hi.initial.order
  refine ⟨{hred with gap := hgap},fun u => (hi.additions u).trans (by omega),hi.owners,
    hi.quota.trans (by omega),hi.receivers,?_,
    fun i => row_bound H L R f hi.initial.pairs h.load _ (hi.length i.val),
    fun u => star_bound H P L e R f hi.initial.pairs h.load u (hd u) (hi.stars u),
    fun x => name_bound H D P (fun _ => ∅) L e R f h x (hi.names x),?_⟩
  · intro v a ha
    have hh := still_available H P A L e R f hg v a ha
    have := hi.support v a ha
    omega
  · intro u a ha
    have hh := supply H D P (fun _ => ∅) L e R f h hi.initial.pairs hi.initial.cap u a ha
    linarith only [Nat.mul_le_mul_left d hh,hi.supply u a ha,hs]

end ListEFL.Deficit
end DeficitBudget

section BeforeSelection
namespace ListEFL.Deficit
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b l h q m n : ℕ}

/-- Finite form of Section 10.5.1 through the end of the mixed case.
The number of candidate occurrences and the local sparsity bounds are
inputs. No earlier selection or colour assignment on these rows is needed. -/
theorem finish (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q n t N k F b l h m : ℕ), 0 < q → Sampling.threshold q ≤ n →
    0 < t → t*n = N → 8 ≤ N → Q*F ≤ N →
    ∀ (I V B C X : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] [Fintype X]
      (H : I → Finset V) (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
      (r : X → I) (f : X → C) [DecidableEq I],
      Input H D P A L e t N d k F b l h q m →
      Sparse H r f F → (∀ x, f x ∈ Trim.outside H (enlarged P A) L e (r x)) →
      N*m ≤ 4*Fintype.card X →
      ∃ g : I → C, (∀ i, g i ∈ L i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → g i ≠ g j := by
  classical
  obtain ⟨Q,hQ,hfin⟩ := Extras.finish (2*d) (by omega)
  refine ⟨3*Q+6*d,by omega,?_⟩
  intro q n t N k F b l h m hq hn ht he hN hF I V B C X _ _ _ _ _ _ _ _ H D P A L e r f _ hi hs hf hm
  have hF' : 2*F ≤ N := (Nat.mul_le_mul_right _ (by omega : 2 ≤ 3*Q+6*d)).trans hF
  cases isEmpty_or_nonempty I with
  | inl hI => exact ⟨isEmptyElim,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr hI =>
    obtain ⟨i⟩ := hI
    have : Nonempty C := (card_pos.mp (show 0 < (L i).card by
      have := hi.length i
      omega)).to_subtype |>.map Subtype.val
    have hw := params H D P A L e hi ht hq hn hN he (by omega)
    obtain ⟨R,g,hg⟩ := assign H r f (around H P A L e) (fun j => j.val.1) (fun j => j.val.2)
      hi.initial.pairs hi.initial.cap hs hw hm _ hf
    have ha := restore_input H D P A L e R g hi hg
      ((Nat.mul_le_mul_right _ (by omega : 6*d ≤ 3*Q+6*d)).trans hF)
    have hb : Q*(3*F) ≤ N := by linarith only [hF,Nat.zero_le (d*F)]
    obtain ⟨p,hp,hp'⟩ := hfin _ _ _ _ _ _ _ ht hb _ _ _ _ _ _ _ _ _ _ ha
    exact Trim.restore_plain H D (enlarged P (fun _ => ∅)) L e R g
      (untouched H D P A L e R g hg).valid p hp hp'

end ListEFL.Deficit
end BeforeSelection

section DeficitStage
namespace ListEFL

namespace Instance
open Finset
variable {n t : ℕ} (J : Instance n t)

/-- Data just before the selection of candidates in Section 10.5.1. -/
structure DeficitStage (d Q : ℕ) where
  F : Front J
  [dec : DecidableEq ↥F.S]
  k : ℕ
  error : ℕ
  small : Q*error ≤ t*n
  q : ℕ
  big : 0 < q
  growth : Sampling.threshold q ≤ n
  size : 8 ≤ t*n
  b : ℕ
  l : ℕ
  h : ℕ
  m : ℕ
  D : F.V → Finset F.B
  P : F.V → Finset J.Colour
  A : F.V → Finset J.Colour
  L : ↥F.S → Finset J.Colour
  sub : ∀ i, L i ⊆ J.lists i.val
  avoid : ∀ i : ↥F.S, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty → F.g j hj ∉ L i
  data : Deficit.Input F.H D P A L F.e t (t*n) d k error b l h q m
  X : Type
  [points : Fintype X]
  r : X → ↥F.S
  f : X → J.Colour
  sparsity : Candidates.Sparse F.H r f error
  outside : ∀ x, f x ∈ Trim.outside F.H (Extras.enlarged P A) L F.e (r x)
  mass : t*n*m ≤ 4*Fintype.card X

attribute [instance] DeficitStage.dec DeficitStage.points

theorem deficit_stage (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (n t : ℕ) (J : Instance n t), 0 < t → DeficitStage J d Q → J.Solved := by
  classical
  obtain ⟨Q,hq,h⟩ := Deficit.finish d hd
  refine ⟨Q,hq,?_⟩
  intro n t J ht X
  obtain ⟨p,hp,hp'⟩ := h X.q n t (t*n) X.k X.error X.b X.l X.h X.m X.big X.growth
    ht rfl X.size X.small _ _ _ _ _ _ _ _ _ _ _ X.r X.f X.data X.sparsity X.outside X.mass
  exact J.extend_plain X.F.S X.F.g X.F.listed X.F.proper X.F.meet X.sub X.avoid p hp hp'

end Instance

/-- The mixed preparation now stops before the deficit is eliminated.
Producing the candidates and proving the mass estimate are still required. -/
def MixedCandidates : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    ∀ ε : ℝ, 0 < ε → (∀ j, (P j).Mixed ε (tolerance j)) →
    ∃ d : ℕ, 0 < d ∧ ∀ Q : ℕ, 0 < Q → ∃ j, Nonempty ((P j).DeficitStage d Q)

theorem mixed_of_candidates (h : MixedCandidates) : MixedCompletion := by
  intro m b P hn ε he hm
  obtain ⟨d,hd,hp⟩ := h m b P hn ε he hm
  obtain ⟨Q,hq,hQ⟩ := Instance.deficit_stage d hd
  obtain ⟨j,⟨X⟩⟩ := hp Q hq
  exact ⟨j,hQ _ _ _ (hn j).2 X⟩

theorem of_candidates (hD : Scale.Designs) (hC : CommonPreparation)
    (hM : MixedCandidates) (hF : FractionalCompletion) : BoundedCodegree :=
  bounded_iff_completions.mpr
    ⟨common_of_preparation hD hC,mixed_of_candidates hM,hF⟩

end ListEFL
end DeficitStage

section CountCandidates
namespace ListEFL.Mass
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (Z : V → Finset B) (T : V → Finset C) (Q : Finset C)
  (p z a : V → ℕ) (M K : ℕ) {t N d k F b l h q m n : ℕ}

def choices (W : I → Finset C) := univ.filter fun x : I × C => x.2 ∈ W x.1

theorem size : (choices W).card = ∑ i, (W i).card := by
  have h (i : I) : ((choices W).filter fun x : I × C => x.1 = i).card = (W i).card := by
    apply card_bij (fun (x : I × C) _ => x.2)
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      rw [← h₂]; exact (mem_filter.mp h₁).2
    · intro x hx y hy he
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
    · exact fun a ha => ⟨(i,a),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩,rfl⟩
  have hh := sum_congr (s₁ := univ) rfl fun i _ => h i
  rw [sum_card_fiberwise_eq_card_filter] at hh
  simpa using hh

omit [Fintype V] in
theorem sparse (hrow : ∀ i, 128*(W i).card ≤ F)
    (hname : ∀ u b, 128*(Immediate.listed H W u b).card ≤ F) :
    Sparse H (fun x : ↥(choices W) => x.val.1) (fun x => x.val.2) F := by
  constructor
  · intro i
    apply le_trans _ (hrow i)
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun x => x.val.2)
    · intro x hx
      have he : x.val.1 = i := (mem_filter.mp hx).2
      rw [← he]; exact (mem_filter.mp x.property).2
    · intro x hx y hy he
      exact Subtype.ext (Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he)
  · intro u b
    apply le_trans _ (hname u b)
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn (fun x => x.val.1)
    · intro x hx
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      have he : x.val.2 = b := (mem_filter.mp h₁).2
      exact mem_filter.mpr ⟨mem_univ _,h₂,he ▸ (mem_filter.mp x.property).2⟩
    · intro x hx y hy he
      exact Subtype.ext (Prod.ext he (((mem_filter.mp (mem_filter.mp hx).1).2).trans
        (mem_filter.mp (mem_filter.mp hy).1).2.symm))

omit [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem truncate : ∃ Y : I → Finset C, (∀ i, Y i ⊆ W i) ∧
    ∀ i, (Y i).card = min K (W i).card := by
  choose Y hy hc using fun i => exists_subset_card_eq (min_le_right K (W i).card)
  exact ⟨Y,hy,hc⟩

omit [Fintype V] in
theorem enough (hk : 128*K ≤ F)
    (hname : ∀ u b, 128*(Immediate.listed H W u b).card ≤ F)
    (hm : N*m ≤ 4*∑ i, min K (W i).card) :
    ∃ Y : I → Finset C, (∀ i, Y i ⊆ W i) ∧ N*m ≤ 4*Fintype.card ↥(choices Y) ∧
    Sparse H (fun x : ↥(choices Y) => x.val.1) (fun x => x.val.2) F := by
  obtain ⟨Y,hy,hc⟩ := truncate W K
  refine ⟨Y,hy,?_,sparse H Y ?_ ?_⟩
  · simp only [Fintype.card_coe,size,hc]; exact hm
  · intro i
    rw [hc]
    exact (Nat.mul_le_mul_left _ (min_le_left _ _)).trans hk
  · intro u b
    apply le_trans _ (hname u b)
    apply Nat.mul_le_mul_left
    exact card_le_card fun i hi => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hi).2.1,hy _ (mem_filter.mp hi).2.2⟩

end ListEFL.Mass
end CountCandidates
