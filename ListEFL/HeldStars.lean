module

public import ListEFL.Reduction
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section HigherOrder
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}

def inside (i : I) := (H i ∩ X).card
def outside (i : I) := (H i \ X).card
def rank (i : I) := ((H i).card - 1) + 20*(inside H X i - 1)
def neighbours (i : I) := S.filter fun j => (H i ∩ H j).Nonempty

structure Order (t N d : ℕ) : Prop where
  pair : CodegreeLE H J t
  size : ∀ i ∈ J, 3 ≤ (H i).card ∨ ((H i).card = 2 ∧ H i ⊆ X)
  light : ∀ x ∉ X, (∑ i ∈ star H J x, ((H i).card-1)) ≤ d
  total : n*t ≤ N
  small : 100*(X.card*t) ≤ N
  local_bound : 1000*d ≤ N

omit [DecidableEq I] in
theorem partition (i : I) : inside H X i + outside H X i = (H i).card := by
  rw [inside,outside,add_comm,card_sdiff_add_card_inter]

omit [DecidableEq I] in
theorem pair_load (hc : CodegreeLE H J t) (x : Fin n) :
    (∑ i ∈ star H J x, (inside H X i-1)) ≤ X.card*t := by
  have ht : (∑ i ∈ star H J x, ((H i ∩ X).erase x).card) ≤ t*(X.erase x).card := by
    apply sum_cards_le
    · exact fun _ _ => erase_subset_erase _ inter_subset_right
    · intro y hy
      refine (card_le_card ?_).trans (hc x y (mem_erase.mp hy).1.symm)
      intro i hi
      obtain ⟨hi',hy'⟩ := mem_filter.mp hi
      obtain ⟨hj,hx⟩ := mem_star.mp hi'
      exact mem_filter.mpr ⟨hj,hx,(mem_inter.mp (mem_erase.mp hy').2).1⟩
  have hh (i) (_ : i ∈ star H J x) : inside H X i - 1 ≤ ((H i ∩ X).erase x).card := by
    unfold inside
    by_cases he : x ∈ H i ∩ X
    · rw [card_erase_of_mem he]
    · rw [erase_eq_of_notMem he]; omega
  exact (sum_le_sum hh).trans (ht.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right t (card_le_card (erase_subset _ _))))

omit [DecidableEq I] in
theorem rank_star (h : Order H X J t N d) (hs : S ⊆ J) (x : Fin n) :
    (∑ i ∈ star H S x, rank H X i) ≤ if x ∈ X then N+20*(X.card*t) else 21*d := by
  refine (sum_le_sum_of_subset (f := rank H X) (filter_subset_filter _ hs)).trans ?_
  unfold rank
  rw [sum_add_distrib,← mul_sum]
  split
  next =>
    have h₁ := h.pair.star_capacity x
    have h₂ : t*(n-1) ≤ N := by
      rw [mul_comm]; exact (Nat.mul_le_mul_right _ (Nat.sub_le n 1)).trans h.total
    exact Nat.add_le_add (h₁.trans h₂) (Nat.mul_le_mul_left _ (pair_load H X J h.pair x))
  next hx =>
    have h₁ := h.light x hx
    have h₂ := (sum_le_sum (s := star H J x) fun i _ =>
      Nat.sub_le_sub_right (show inside H X i ≤ (H i).card from card_le_card inter_subset_left)
        1).trans h₁
    exact (Nat.add_le_add h₁ (Nat.mul_le_mul_left 20 h₂)).trans (by omega)

omit [DecidableEq I] in
theorem rank_pos (h : Order H X J t N d) (i) (hi : i ∈ J) : 0 < rank H X i := by
  unfold rank
  have := h.size i hi
  omega

end
end ListEFL.Higher
end HigherOrder

section HigherCount
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}

omit [DecidableEq I] in
theorem count (i : I) (p : I → ℕ) :
    (∑ j ∈ neighbours H S i, p j) ≤ ∑ x ∈ H i, ∑ j ∈ star H S x, p j := by
  unfold neighbours star
  simp_rw [sum_filter]
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_ite_mem,sum_const,Nat.nsmul_eq_mul]
  split
  next h => exact Nat.le_mul_of_pos_left _ (card_pos.mpr h)
  next => omega

omit [DecidableEq I] in
theorem count_rank (h : Order H X J t N d) (hs : S ⊆ J) (i : I)
    (he : ∀ j ∈ S, rank H X i ≤ rank H X j) :
    (neighbours H S i).card * rank H X i ≤
      inside H X i*(N+20*(X.card*t)) + outside H X i*(21*d) := by
  have h₁ := sum_le_sum (s := neighbours H S i) fun j hj => he j (mem_filter.mp hj).1
  rw [sum_const,Nat.nsmul_eq_mul] at h₁
  refine (h₁.trans (count H S i (rank H X))).trans ?_
  refine (sum_le_sum (s := H i) fun x _ => rank_star H X J S h hs x).trans ?_
  have hsplit := sum_filter_add_sum_filter_not (H i) (fun x => x ∈ X)
    (fun x => if x ∈ X then N+20*(X.card*t) else 21*d)
  rw [← hsplit]
  have h₂ (x) (hx : x ∈ (H i).filter fun x => x ∈ X) :
      (if x ∈ X then N+20*(X.card*t) else 21*d) = N+20*(X.card*t) :=
    ite_eq_left (mem_filter.mp hx).2
  have h₃ (x) (hx : x ∈ (H i).filter fun x => x ∉ X) :
      (if x ∈ X then N+20*(X.card*t) else 21*d) = 21*d :=
    ite_eq_right (mem_filter.mp hx).2
  rw [sum_congr rfl h₂,sum_congr rfl h₃,sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,
    show (H i).filter (fun x => x ∈ X) = H i ∩ X by ext; simp,
    show (H i).filter (fun x => x ∉ X) = H i \ X by ext; simp]
  exact le_rfl

theorem numerical {x y s : ℕ} (hs : 100*s ≤ N) (hd : 1000*d ≤ N)
    (he : 3 ≤ x+y ∨ (x = 2 ∧ y = 0)) :
    4*(x*(N+20*s)+y*(21*d)) ≤ 3*N*(x+y-1+20*(x-1)) := by
  have h₁ : 16*(x*(N+20*s)+y*(21*d)) ≤ (20*x+y)*N := by
    linarith only [Nat.mul_le_mul_left x hs,Nat.mul_le_mul_left y hd,
      Nat.zero_le (x*N),Nat.zero_le (y*N)]
  have h₂ : 20*x+y ≤ 12*(x+y-1+20*(x-1)) := by omega
  linarith only [h₁,Nat.mul_le_mul_right N h₂]

omit [DecidableEq I] in
theorem earlier (h : Order H X J t N d) (hs : S ⊆ J) {i : I} (hi : i ∈ J)
    (he : ∀ j ∈ S, rank H X i ≤ rank H X j) :
    4*(neighbours H S i).card ≤ 3*N := by
  have hh : 3 ≤ inside H X i+outside H X i ∨
      (inside H X i = 2 ∧ outside H X i = 0) := by
    rw [partition]
    rcases h.size i hi with h'|⟨hc,hx⟩
    · exact Or.inl h'
    · right
      rw [inside,outside,inter_eq_left.mpr hx,sdiff_eq_empty_iff_subset.mpr hx,hc,card_empty]
      exact ⟨rfl,rfl⟩
  have hn := numerical h.small h.local_bound hh
  rw [partition] at hn
  apply Nat.le_of_mul_le_mul_right _ (rank_pos H X J h i hi)
  rw [mul_assoc 4]
  exact (Nat.mul_le_mul_left 4 (count_rank H X J S h hs i he)).trans hn

end
end ListEFL.Higher
end HigherCount

section HigherBudget
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}

omit [DecidableEq I] in
theorem vertex_degree (h₀ : Order H X J t N d) (hs : S ⊆ J)
    {x : Fin n} (hx : x ∉ X) : (star H S x).card ≤ d := by
  have hh := sum_le_sum (s := star H J x) fun i hi =>
    (show 1 ≤ (H i).card-1 by have := h₀.size i (mem_star.mp hi).1; omega)
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at hh
  exact (card_le_card (filter_subset_filter _ hs)).trans (hh.trans (h₀.light x hx))

def limited {N : ℕ} (i : I) : Prop :=
  (H i).card = 3 ∧ inside H X i ≤ 1 ∧
  ∀ x ∈ H i ∩ X, 4*(star H S x).card ≤ N

omit [DecidableEq I] in
theorem restricted (h₀ : Order H X J t N d) (hs : S ⊆ J)
    {i : I} (hl : limited H X S (N := N) i) :
    4*(neighbours H S i).card ≤ N+12*d := by
  have hc := count H S i (fun _ => 1)
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at hc
  have h₁ (x) (hx : x ∈ H i) : 4*(star H S x).card ≤ (if x ∈ X then N else 0) + 4*d := by
    by_cases he : x ∈ X
    · rw [ite_eq_left he]
      exact (hl.2.2 x (mem_inter.mpr ⟨hx,he⟩)).trans (Nat.le_add_right _ _)
    · rw [ite_eq_right he]
      have := vertex_degree H X J S h₀ hs he
      omega
  have hh := sum_le_sum h₁
  rw [← mul_sum,sum_add_distrib,sum_ite_mem,sum_const,sum_const,hl.1,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul] at hh
  have he : (H i ∩ X).card * N ≤ N := (Nat.mul_le_mul_right N hl.2.1).trans (one_mul _).le
  omega

def Restrictions (N : ℕ) : Prop :=
  ∀ S ⊆ J, ∀ i ∈ J, i ∉ S →
    20*(deny S i).card ≤ N ∨ (limited H X S (N := N) i ∧ 100*(deny S i).card ≤ 51*N)

omit [DecidableEq I] [Fintype C] [DecidableEq C] in
theorem room (h₀ : Order H X J t N d) (hd : Restrictions H X J deny N)
    (hs : S ⊆ J) {i : I} (hi : i ∈ J) (hn : i ∉ S)
    (he : ∀ j ∈ S, rank H X i ≤ rank H X j) :
    5*((neighbours H S i).card+(deny S i).card) ≤ 4*N := by
  rcases hd S hs i hi hn with h|⟨hl,h⟩
  · have := earlier H X J S h₀ hs hi he
    omega
  · have := restricted H X J S h₀ hs hl
    have := h₀.local_bound
    omega

end
end ListEFL.Higher
end HigherBudget

section HigherHistory
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}

def use (c : C) := ∑ i ∈ S, if f i = c then (H i).card else 0
def full (h : ℕ) := univ.filter fun c => h ≤ use H S f c
def prior (i : I) := (neighbours H S i).image f

/-- The first member of every nonempty subfamily was selected before
any of the others in that subfamily. -/
def History : Prop := ∀ R : I → Prop, (∃ i ∈ S, R i) →
  ∃ i ∈ S, R i ∧ ∃ T ⊆ S, (∀ j ∈ T, ¬ R j) ∧ f i ∉ deny T i

structure Good (h b : ℕ) : Prop where
  listed : ∀ i ∈ S, f i ∈ L i
  proper : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j
  cap : ∀ c, use H S f c ≤ h+b
  history : History S f deny

omit [Fintype C] [DecidableEq C] in
theorem add_history (hh : History S f deny)
    {i : I} (hi : i ∉ S) {c : C} (hc : c ∉ deny S i) :
    History (insert i S) (Function.update f i c) deny := by
  intro R h
  by_cases hr : ∃ j ∈ S, R j
  · obtain ⟨j,hj,he,T,ht,h₀,h₁⟩ := hh R hr
    refine ⟨j,mem_insert_of_mem hj,he,T,ht.trans (subset_insert _ _),h₀,?_⟩
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact h₁
  obtain ⟨j,hj,he⟩ := h
  obtain rfl := (mem_insert.mp hj).resolve_right (fun h => hr ⟨j,h,he⟩)
  exact ⟨_,mem_insert_self _ _,he,S,subset_insert _ _,fun j hj h => hr ⟨j,hj,h⟩,
    by rw [Function.update_self]; exact hc⟩

omit [Fintype C] in
theorem add_use {i : I} (hi : i ∉ S) (c z : C) :
    use H (insert i S) (Function.update f i c) z =
      (if c = z then (H i).card else 0) + use H S f z := by
  rw [use,sum_insert hi,Function.update_self]
  exact congrArg (fun a => (if c = z then (H i).card else 0) + a)
    (sum_congr rfl (fun j hj => by
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]))

omit [DecidableEq I] in
theorem full_bound (hs : S ⊆ J) (hh : 0 < h)
    (hm : (∑ i ∈ J, (H i).card) ≤ g*h) : (full H S f h).card ≤ g := by
  have hc := sum_le_sum (s := full H S f h) fun c hc => (mem_filter.mp hc).2
  rw [sum_const,Nat.nsmul_eq_mul] at hc
  have h₁ := hc.trans (sum_le_sum_of_subset (subset_univ _))
  have he : (∑ c, use H S f c) = ∑ i ∈ S, (H i).card := by
    unfold use
    rw [sum_comm]; simp
  rw [he] at h₁
  exact Nat.le_of_mul_le_mul_right (h₁.trans ((sum_le_sum_of_subset hs).trans hm)) hh

end
end ListEFL.Higher
end HigherHistory

section WeightStep
namespace ListEFL.Weighted
open Finset
noncomputable section
variable {A C I : Type} [Fintype A] [Fintype C] [DecidableEq I]
  (T : Finset C) (J : Finset I) (r : I → ℕ) (w : A → I → C → ℝ)
  (f : I → C) {q : ℕ}

def pos (x : ℝ) := max x 0

theorem shift (x y : ℝ) :
    pos (x+y)^2 ≤ pos x ^ 2 + 2*pos x*y + y^2 := by
  have h₁ : pos x ^ 2 + 2*pos x*y + y^2 = (pos x+y)^2 := by ring
  rw [h₁]
  by_cases h : x+y ≤ 0
  · rw [pos,max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  have h' := le_max_left x (0:ℝ)
  unfold pos
  rw [max_eq_left (le_of_not_ge h)]
  exact pow_le_pow_left₀ (le_of_not_ge h) (add_le_add_left h' _) _

omit [Fintype C] in
theorem moment {a : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (ht : T.card = q) (x : ℝ)
    (W : C → ℝ) (hw : ∀ c ∈ T, 0 ≤ W c) (hs : (∑ c ∈ T, W c) ≤ a) :
    (∑ c ∈ T, pos (x + ((q:ℝ)*W c - a))^2) ≤
      q * (pos x ^ 2 + 2*q*a^2) := by
  have h₁ (c) (hc : c ∈ T) : pos (x + ((q:ℝ)*W c - a))^2 ≤
      pos x ^ 2 + 2*pos x*((q:ℝ)*W c-a) + ((q:ℝ)^2*a*W c+a^2) := by
    have h := (single_le_sum hw hc).trans hs
    refine (shift _ _).trans (add_le_add_right ?_ _)
    nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (hw c hc)) ha,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (hw c hc)) (sq_nonneg (q:ℝ))]
  have h := sum_le_sum h₁
  rw [sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,sum_sub_distrib,
    ← mul_sum,sum_const,sum_add_distrib,← mul_sum,sum_const,ht,nsmul_eq_mul,nsmul_eq_mul,
    nsmul_eq_mul] at h
  have he : (q:ℝ)*(∑ c ∈ T, W c) - q*a ≤ 0 :=
    sub_nonpos.mpr (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _))
  have hp : 0 ≤ 2 * pos x := mul_nonneg (by norm_num) (le_max_right _ _)
  have hm : (1:ℝ) ≤ q := by exact_mod_cast hq
  linarith only [h,mul_nonpos_of_nonneg_of_nonpos hp he,
    mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg (q:ℝ)) ha),
    mul_le_mul_of_nonneg_right hm (mul_nonneg (Nat.cast_nonneg q) (sq_nonneg a))]

omit [Fintype C] in
theorem choose {a : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (ht : T.card = q) (x : A → ℝ)
    (W : A → C → ℝ) (hw : ∀ j c, c ∈ T → 0 ≤ W j c)
    (hs : ∀ j, (∑ c ∈ T, W j c) ≤ a) :
    ∃ c ∈ T, (∑ j, pos (x j + ((q:ℝ)*W j c - a))^2) ≤
      (∑ j, pos (x j)^2) + Fintype.card A * (2*(q:ℝ)*a^2) := by
  have h := sum_le_sum (s := univ) fun j _ => moment T ha hq ht (x j) (W j) (hw j) (hs j)
  rw [sum_comm,← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at h
  by_contra! hn
  have he : T.Nonempty := card_pos.mp (by omega)
  have ht' := sum_lt_sum_of_nonempty he hn
  rw [sum_const,ht,nsmul_eq_mul] at ht'
  exact ht'.not_ge h

end
end ListEFL.Weighted
end WeightStep

section WeightGreedy
namespace ListEFL.Weighted
open Finset
noncomputable section
variable {A C I : Type} [Fintype A] [Fintype C] [DecidableEq I]
  (T : Finset C) (J : Finset I) (r : I → ℕ) (w : A → I → C → ℝ)
  (f : I → C) {q : ℕ}

def deviation (q : ℕ) (j : A) := ∑ i ∈ J, ((q:ℝ)*w j i (f i) - r i)
def energy (q : ℕ) := ∑ j, pos (deviation J r w f q j)^2

omit [Fintype A] [Fintype C] in
theorem next (q : ℕ) (j : A) {i : I} (hi : i ∉ J) (c : C) :
    deviation (insert i J) r w (Function.update f i c) q j =
    deviation J r w f q j + (q*w j i c-r i) := by
  rw [deviation,sum_insert hi,Function.update_self,add_comm]
  exact congrArg (fun z => z + ((q:ℝ)*w j i c-r i)) (sum_congr rfl fun k hk => by
    rw [Function.update_of_ne (show k ≠ i by rintro rfl; contradiction)])

variable (score : I → ℕ) (ok : Finset I → (I → C) → Prop)

def Enough (q : ℕ) : Prop :=
  ∀ i ∈ J, ∀ U ⊆ J, i ∉ U → (∀ k ∈ U, score i ≤ score k) →
    ∀ f, ok U f → ∃ T : Finset C, q ≤ T.card ∧
      ∀ c ∈ T, ok (insert i U) (Function.update f i c)

theorem greedy (hq : 0 < q) (init : ∃ f, ok ∅ f) (he : Enough J score ok q)
    (hw : ∀ j i, i ∈ J → ∀ c, 0 ≤ w j i c)
    (hs : ∀ j i, i ∈ J → ∑ c, w j i c ≤ (r i:ℝ)) :
    ∃ f, ok J f ∧ energy J r w f q ≤
      (Fintype.card A:ℝ)*(2*q)*(∑ i ∈ J, (r i:ℝ)^2) := by
  suffices h : ∀ U ⊆ J, ∃ f, ok U f ∧ energy U r w f q ≤
      (Fintype.card A:ℝ)*(2*q)*(∑ i ∈ U, (r i:ℝ)^2) from h J (Subset.refl _)
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu
    by_cases hm : U.Nonempty
    · obtain ⟨i,hi,hmin⟩ := exists_min_image U score hm
      let V := U.erase i
      have hv : V ⊆ U := erase_subset _ _
      have hn : i ∉ V := notMem_erase _ _
      obtain ⟨f,hf,hg⟩ := ih V (erase_ssubset hi) (hv.trans hu)
      obtain ⟨S,hS,hopt⟩ := he i (hu hi) V (hv.trans hu) hn
        (fun k hk => hmin k (hv hk)) f hf
      obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hS
      obtain ⟨c,hc',hh⟩ := choose T (Nat.cast_nonneg (α := ℝ) (r i)) hq hc
        (deviation V r w f q) (fun j c => w j i c)
        (fun j c _ => hw j i (hu hi) c)
        (fun j => (sum_le_univ_sum_of_nonneg (hw j i (hu hi))).trans (hs j i (hu hi)))
      rw [show U = insert i V from (insert_erase hi).symm]
      refine ⟨_,hopt c (ht hc'),?_⟩
      unfold energy at *
      simp_rw [next V r w f q _ hn]
      rw [sum_insert hn]
      linarith only [hh,hg]
    · rw [not_nonempty_iff_eq_empty.mp hm]
      obtain ⟨f,hf⟩ := init
      exact ⟨f,hf,by simp [energy,deviation,pos]⟩

theorem simultaneous {m : ℕ} (hq : 0 < q) (init : ∃ f, ok ∅ f) (he : Enough J score ok q)
    (hw : ∀ j i, i ∈ J → ∀ c, 0 ≤ w j i c)
    (hs : ∀ j i, i ∈ J → ∑ c, w j i c ≤ (r i:ℝ))
    (h₁ : 2*(∑ i ∈ J, r i) ≤ q*m)
    (h₂ : 8*Fintype.card A*(∑ i ∈ J, r i^2) ≤ q*m^2) :
    ∃ f, ok J f ∧ ∀ j, (∑ i ∈ J, w j i (f i)) ≤ (m:ℝ) := by
  obtain ⟨f,hf,h⟩ := greedy J r w score ok hq init he hw hs
  refine ⟨f,hf,fun j => ?_⟩
  have hc : pos (deviation J r w f q j)^2 ≤ energy J r w f q :=
    single_le_sum (f := fun a => pos (deviation J r w f q a)^2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have hr : 8*(Fintype.card A:ℝ)*(∑ i ∈ J, (r i:ℝ)^2) ≤ (q:ℝ)*(m:ℝ)^2 := by exact_mod_cast h₂
  have hd : pos (deviation J r w f q j)^2 ≤ ((q:ℝ)*m/2)^2 := by
    linarith only [hc,h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg q)]
  have ht : deviation J r w f q j ≤ (q:ℝ)*m/2 := by
    apply (le_max_left _ 0).trans
    change pos (deviation J r w f q j) ≤ _
    nlinarith only [hd,show (0:ℝ) ≤ q*(m:ℝ)/2 by positivity]
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hh : 2*(∑ i ∈ J, (r i:ℝ)) ≤ (q:ℝ)*m := by exact_mod_cast h₁
  rw [deviation,sum_sub_distrib,← mul_sum] at ht
  apply le_of_mul_le_mul_left _ hq'
  linarith only [ht,hh]

end
end ListEFL.Weighted
end WeightGreedy

section HigherChoices
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}

def available (h : ℕ) (i : I) := L i \ (prior H S f i ∪ deny S i ∪ full H S f h)

omit [Fintype C] [DecidableEq I] in
theorem empty (h b : ℕ) : Good H ∅ L f deny h b := by
  exact ⟨by simp,by simp,by simp [use],by simp [History]⟩

theorem add (hf : Good H S L f deny h b) {i : I} (hi : i ∉ S) (hb : (H i).card ≤ b)
    {c : C} (hc : c ∈ available H S L f deny h i) :
    Good H (insert i S) L (Function.update f i c) deny h b := by
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hc
  simp only [mem_union,not_or] at hn
  have h₁ (j) (hj : j ∈ S) : Function.update f i c j = f j :=
    Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
  have h₂ (j) (hj : j ∈ S) (hh : (H i ∩ H j).Nonempty) : c ≠ f j :=
    fun h => hn.1.1 (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hh⟩,h.symm⟩)
  refine ⟨?_,?_,?_,add_history S f deny hf.history hi hn.1.2⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rwa [Function.update_self]
    · rw [h₁ j hj]; exact hf.listed j hj
  · intro x hx y hy hxy hh
    rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
    · contradiction
    · rw [Function.update_self,h₁ y hy']
      exact h₂ y hy' hh
    · rw [Function.update_self,h₁ x hx']
      rw [inter_comm] at hh
      exact (h₂ x hx' hh).symm
    · rw [h₁ x hx',h₁ y hy']
      exact hf.proper x hx' y hy' hxy hh
  · intro z
    rw [add_use H S f hi]
    by_cases he : c = z
    · subst z
      have h₃ : use H S f c < h := lt_of_not_ge fun h' =>
        hn.2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
      rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right he,zero_add]; exact hf.cap z

omit [DecidableEq I] in
theorem supply (h₀ : Order H X J t N d) (hd : Restrictions H X J deny N)
    (hl : ∀ i ∈ J, m ≤ (L i).card)
    (hh : 0 < h) (hm : (∑ i ∈ J, (H i).card) ≤ g*h)
    (hq : 5*(q+g)+4*N ≤ 5*m) (hs : S ⊆ J) {i : I} (hi : i ∈ J) (hn : i ∉ S)
    (he : ∀ j ∈ S, rank H X i ≤ rank H X j) :
    q ≤ (available H S L f deny h i).card := by
  have h₁ := room H X J S deny h₀ hd hs hi hn he
  have h₂ : (prior H S f i).card ≤ (neighbours H S i).card := card_image_le
  have h₃ := card_union_le (prior H S f i) (deny S i)
  have h₄ := card_union_le (prior H S f i ∪ deny S i) (full H S f h)
  have h₅ := full_bound H J S f hs hh hm
  have h₆ := le_card_sdiff (prior H S f i ∪ deny S i ∪ full H S f h) (L i)
  have := hl i hi
  unfold available; omega

theorem enough (h₀ : Order H X J t N d) (hd : Restrictions H X J deny N)
    (hl : ∀ i ∈ J, m ≤ (L i).card) (hb : ∀ i ∈ J, (H i).card ≤ b)
    (hh : 0 < h) (hm : (∑ i ∈ J, (H i).card) ≤ g*h)
    (hq : 5*(q+g)+4*N ≤ 5*m) :
    Weighted.Enough J (rank H X) (fun S f => Good H S L f deny h b) q := by
  intro i hi S hs hn he f hf
  exact ⟨_,supply H X J S L f deny h₀ hd hl hh hm hq hs hi hn he,
    fun _ hc => add H S L f deny hf hn (hb i hi) hc⟩

end
end ListEFL.Higher
end HigherChoices

section HeldDemand
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  (J : Finset I) (L : I → Finset C) (v : I → V) (Z : Finset C)
  (T B : V → Finset C) (P : I → Finset C) {N D q p r t l u w : ℕ}

def misses (c : C) := (J.filter fun i => c ∉ L i).card
def high (D : ℕ) := univ.filter fun c => misses J L c < D
def gap (N D : ℕ) := N - (high J L D).card
def need (D : ℕ) := J.card - (high J L D \ Z).card
def quota (N D r : ℕ) := if gap J L N D ≤ r then need J L Z D else 0

structure Tests (N D : ℕ) : Prop where
  sub : ∀ i ∈ J, P i ⊆ L i \ high J L D
  size : ∀ i ∈ J, (P i).card = gap J L N D

omit [DecidableEq I] in
theorem tests (D : ℕ) (hl : ∀ i ∈ J, (L i).card = N) :
    ∃ P, Tests J L P N D := by
  have h (i : I) : ∃ S, i ∈ J → S ⊆ L i \ high J L D ∧ S.card = gap J L N D := by
    by_cases hi : i ∈ J
    · have he : gap J L N D ≤ (L i \ high J L D).card := by
        rw [gap,← hl i hi]; exact le_card_sdiff _ _
      obtain ⟨S,hs,hc⟩ := exists_subset_card_eq he
      exact ⟨S,fun _ => ⟨hs,hc⟩⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose P hp using h
  exact ⟨P,fun i hi => (hp i hi).1,fun i hi => (hp i hi).2⟩

omit [DecidableEq I] in
theorem required (hz : Z.card + J.card ≤ N) (hn : 0 < need J L Z D) :
    need J L Z D + (Z \ high J L D).card ≤ gap J L N D := by
  have h₁ := card_sdiff_add_card_inter Z (high J L D)
  have h₂ := card_sdiff_add_card_inter (high J L D) Z
  rw [inter_comm] at h₂
  unfold need gap at *
  omega

omit [DecidableEq I] in
theorem quota_bound (hz : Z.card + J.card ≤ N) :
    quota J L Z N D r ≤ gap J L N D ∧ quota J L Z N D r ≤ r := by
  unfold quota
  split
  · by_cases h : 0 < need J L Z D
    · have := required J L Z hz h; omega
    · omega
  · omega

omit [DecidableEq I] [Fintype C] in
theorem complement (c : C) :
    (J.filter fun i => c ∈ L i).card + misses J L c = J.card :=
  card_filter_add_card_filter_not _

omit [DecidableEq I] in
theorem capacity (hp : Tests J L P N D) (hd : D ≤ J.card) (c : C) :
    (J.filter fun i => c ∈ P i).card ≤ J.card-D := by
  by_cases hh : c ∈ high J L D
  · have he : J.filter (fun i => c ∈ P i) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      exact (mem_sdiff.mp (hp.sub i hi hc)).2 hh
    rw [he,card_empty]; omega
  have h₁ : D ≤ misses J L c :=
    le_of_not_gt fun h => hh (mem_filter.mpr ⟨mem_univ _,h⟩)
  have h₂ := complement J L c
  refine (card_le_card ?_).trans (show (J.filter fun i => c ∈ L i).card ≤ J.card-D by omega)
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,(mem_sdiff.mp (hp.sub i hi hc)).1⟩

end
end ListEFL.Held
end HeldDemand

section HeldLarge
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  (J : Finset I) (L : I → Finset C) (v : I → V) (Z : Finset C)
  (T B : V → Finset C) (P : I → Finset C) {N D q p r t l u w : ℕ}

variable (Y : Finset C) (R : Finset I)

omit [Fintype C] [DecidableEq I] in
theorem double :
    (∑ c ∈ Y, misses J L c) = ∑ i ∈ J, (Y \ L i).card := by
  have he (i) : Y \ L i = Y.filter (fun c => c ∉ L i) := by ext; simp
  simp_rw [misses,he,card_filter]
  exact sum_comm

omit [DecidableEq I] in
theorem few_low (D : ℕ) :
    (Y \ high J L D).card * D ≤ ∑ i ∈ J, (Y \ L i).card := by
  rw [← double]
  have hh := sum_le_sum (s := Y \ high J L D) fun c hc =>
    (show D ≤ misses J L c from le_of_not_gt fun h =>
      (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  rw [sum_const,Nat.nsmul_eq_mul] at hh
  exact hh.trans (sum_le_sum_of_subset sdiff_subset)

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq I] in
theorem short (hl : ∀ i ∈ J, (L i).card = N) (hb : ∀ y, (B y).card ≤ l)
    (hy : Y.card ≤ N) (i : I) (hi : i ∈ J) (hs : L i ⊆ Y ∪ B (v i)) :
    N ≤ Y.card+l ∧ (Y \ L i).card ≤ l := by
  have h : L i \ Y ⊆ B (v i) := fun c hc =>
    (mem_union.mp (hs (mem_sdiff.mp hc).1)).resolve_left (mem_sdiff.mp hc).2
  have he := (card_le_card h).trans (hb _)
  have h₁ := card_sdiff_add_card_inter Y (L i)
  have h₂ := card_sdiff_add_card_inter (L i) Y
  rw [inter_comm,hl i hi] at h₂
  omega

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem short_total (hl : ∀ i ∈ J, (L i).card = N) (hb : ∀ y, (B y).card ≤ l)
    (hy : Y.card ≤ N) (hj : J.card ≤ N) (hr : R ⊆ J) (hm : J.card ≤ R.card+l)
    (hs : ∀ i ∈ R, L i ⊆ Y ∪ B (v i)) :
    (∑ i ∈ J, (Y \ L i).card) ≤ 2*N*l := by
  have h₁ := sum_le_sum (s := R) fun i hi =>
    (short J L v B Y hl hb hy i (hr hi) (hs i hi)).2
  have h₂ := sum_le_sum (s := J \ R) fun i _ =>
    (show (Y \ L i).card ≤ N from (card_le_card sdiff_subset).trans hy)
  rw [sum_const,Nat.nsmul_eq_mul] at h₁ h₂
  rw [← sum_sdiff hr]
  have hh : (J \ R).card ≤ l := by rw [card_sdiff_of_subset hr]; omega
  linarith only [h₁,h₂,Nat.mul_le_mul_right l ((card_le_card hr).trans hj),
    Nat.mul_le_mul_right N hh]

omit [Fintype V] [DecidableEq V] in
theorem large_bound (hl : ∀ i ∈ J, (L i).card = N) (hb : ∀ y, (B y).card ≤ l)
    (hy : Y.card ≤ N) (hy' : N ≤ Y.card+l) (hj : J.card ≤ N)
    (hr : R ⊆ J) (hm : J.card ≤ R.card+l)
    (hs : ∀ i ∈ R, L i ⊆ Y ∪ B (v i)) (hc : 2*N*l + l*D ≤ r*D)
    (hd : 0 < D) : gap J L N D ≤ r := by
  have ht := (few_low J L Y D).trans (short_total J L v B Y R hl hb hy hj hr hm hs)
  have hh : gap J L N D ≤ (Y \ high J L D).card + l := by
    have := le_card_sdiff (high J L D) Y
    unfold gap; omega
  apply Nat.le_of_mul_le_mul_right _ hd
  linarith only [hc,ht,Nat.mul_le_mul_right D hh]

end
end ListEFL.Held
end HeldLarge

section HeldTrial
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  (J : Finset I) (L : I → Finset C) (v : I → V) (Z : Finset C)
  (T B : V → Finset C) (P : I → Finset C) {N D q p r t l u w : ℕ}

def cost := ∑ i ∈ J, (P i ∩ T (v i)).card

omit [DecidableEq I] in
theorem centre_loss (hp : Tests J L P N D) (hd : D ≤ J.card) :
    (∑ i ∈ J, (P i ∩ Z).card) ≤ Z.card*(J.card-D) := by
  have h := sum_le_sum (s := Z) fun c _ => capacity J L P hp hd c
  rw [sum_const,Nat.nsmul_eq_mul] at h
  have he (i : I) : P i ∩ Z = Z.filter fun c => c ∈ P i := by ext; simp [and_comm]
  simp_rw [he,card_filter]
  rw [sum_comm]
  simpa only [card_filter] using h

omit [DecidableEq I] [Fintype C] in
theorem receiver_loss (ht : ∀ y, (J.filter fun i => v i = y).card ≤ t) :
    cost J v B P ≤ t*(∑ y, (B y).card) := by
  have he : ∑ i ∈ J, (B (v i)).card =
      ∑ y, ∑ i ∈ J.filter (fun i => v i = y), (B (v i)).card := by
    rw [sum_fiberwise_eq_sum_filter]
    simp
  refine (sum_le_sum (s := J) fun i _ =>
    (show (P i ∩ B (v i)).card ≤ (B (v i)).card from card_le_card inter_subset_right)).trans ?_
  rw [he,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_congr rfl (fun i hi => congrArg (fun w => (B w).card) (mem_filter.mp hi).2),
    sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (ht y)

omit [DecidableEq I] [Fintype C] [Fintype V] [DecidableEq V] in
theorem covered (i : I) (h : P i ⊆ Z ∪ T (v i) ∪ B (v i)) :
    (P i).card ≤ (P i ∩ Z).card + (P i ∩ T (v i)).card + (P i ∩ B (v i)).card := by
  have hs : P i ⊆ P i ∩ Z ∪ P i ∩ T (v i) ∪ P i ∩ B (v i) := by
    intro c hc
    have he := h hc
    simp only [mem_union,mem_inter] at he ⊢
    tauto
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    (card_union_le _ _) _))

omit [DecidableEq I] [Fintype C] [Fintype V] [DecidableEq V] in
theorem uncovered (S : Finset I) (hs : S ⊆ J) (hp : ∀ i ∈ J, (P i).card = q)
    (h : J.card*q > S.card*q + (∑ i ∈ J, (P i ∩ Z).card) + cost J v T P + cost J v B P) :
    ∃ i ∈ J, i ∉ S ∧ ∃ c ∈ P i, c ∉ Z ∪ T (v i) ∪ B (v i) := by
  classical
  by_contra! hn
  have he (i) (hi : i ∈ J \ S) := covered v Z T B P i (fun _ hc =>
    hn i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2 _ hc)
  have hc (i) (hi : i ∈ J \ S) := hp i (mem_sdiff.mp hi).1
  have hh := sum_le_sum he
  rw [sum_congr rfl hc,sum_const,Nat.nsmul_eq_mul] at hh
  have hh' := hh.trans (sum_le_sum_of_subset (show J \ S ⊆ J from sdiff_subset))
  rw [sum_add_distrib,sum_add_distrib] at hh'
  unfold cost at h
  linarith only [h,hh',congrArg (fun z => z*q) (card_sdiff_add_card_eq_card hs)]

end
end ListEFL.Held
end HeldTrial

section HeldReserve
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  (J : Finset I) (L : I → Finset C) (v : I → V) (Z : Finset C)
  (T B : V → Finset C) (P : I → Finset C) {N D q p r t l u w : ℕ}
variable {S : Finset I} {f : I → C}

structure Mark (D : ℕ) (S : Finset I) (f : I → C) : Prop where
  subset : S ⊆ J
  unique : Set.InjOn f S
  allowed : ∀ i ∈ S, f i ∈ L i ∧ f i ∉ high J L D ∧ f i ∉ Z ∧ f i ∉ T (v i)

def combine (y : V) := T y ∪ B y

omit [DecidableEq I] in
theorem trial (hp : Tests J L P N D) (hd : D ≤ J.card)
    (ht : ∀ y, (J.filter fun i => v i = y).card ≤ t)
    (hz : Z.card + J.card ≤ N) (hs : S ⊆ J)
    (hh : S.card < quota J L Z N D r)
    (hc : cost J v T P ≤ u * gap J L N D)
    (hb : t*(∑ y, (B y).card) ≤ w * gap J L N D)
    (hr : r+u+w < D) (f : I → C) :
    ∃ i ∈ J, i ∉ S ∧ ∃ c ∈ P i,
      c ∉ (Z \ high J L D ∪ S.image f) ∪ T (v i) ∪ B (v i) := by
  let q := gap J L N D
  have hq : 0 < q := Nat.zero_lt_of_lt (hh.trans_le (quota_bound J L Z hz).1)
  have hm : S.card ≤ r := hh.le.trans (quota_bound J L Z hz).2
  have hneed : S.card < need J L Z D := by
    unfold quota at hh; split at hh <;> omega
  let Y := Z \ high J L D ∪ S.image f
  have hy : Y.card ≤ q := by
    have h := required J L Z hz (Nat.zero_lt_of_lt hneed)
    have h' := card_union_le (Z \ high J L D) (S.image f)
    have hi : (S.image f).card ≤ S.card := card_image_le
    unfold Y q; omega
  have h₁ := (centre_loss J L Y P hp hd).trans (Nat.mul_le_mul_right _ hy)
  have h₂ := (receiver_loss J v B P ht).trans hb
  refine uncovered J v Y T B P S hs hp.size ?_
  change J.card*q > S.card*q + (∑ i ∈ J, (P i ∩ Y).card) + cost J v T P + cost J v B P
  change cost J v T P ≤ u*q at hc
  change cost J v B P ≤ w*q at h₂
  linarith only [h₁,h₂,hc,Nat.mul_le_mul_right q hm,Nat.mul_lt_mul_of_pos_right hr hq,
    congrArg (fun z => z*q) (Nat.sub_add_cancel hd)]

theorem reserve [Nonempty C] (hp : Tests J L P N D) (hd : D ≤ J.card)
    (ht : ∀ y, (J.filter fun i => v i = y).card ≤ t)
    (hz : Z.card + J.card ≤ N)
    (hc : cost J v T P ≤ u * gap J L N D)
    (hb : t*(∑ y, (B y).card) ≤ w * gap J L N D)
    (hr : r+u+w < D) :
    ∃ (S : Finset I) (f : I → C), S.card = quota J L Z N D r ∧ Mark J L v Z (combine T B) D S f := by
  classical
  suffices h : ∀ m ≤ quota J L Z N D r,
      ∃ (S : Finset I) (f : I → C), S.card = m ∧ Mark J L v Z (combine T B) D S f from h _ le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨∅,fun _ => Classical.choice ‹Nonempty C›,rfl,empty_subset _,
      by simp,by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨S,f,he,hf⟩ := ih (by omega)
    obtain ⟨i,hi,hn,c,hcp,hc'⟩ := trial J L v Z T B P hp hd ht hz hf.subset
      (by rw [he]; exact hm) hc hb hr f
    simp only [mem_union,mem_sdiff,not_or] at hc'
    obtain ⟨hl,hh⟩ := mem_sdiff.mp (hp.sub i hi hcp)
    have hz' : c ∉ Z := fun h => hc'.1.1.1 ⟨h,hh⟩
    have he' : ∀ j ∈ S, c ≠ f j := fun j hj e => hc'.1.1.2 (mem_image.mpr ⟨j,hj,e.symm⟩)
    refine ⟨insert i S,Function.update f i c,by rw [card_insert_of_notMem hn,he],
      insert_subset hi hf.subset,?_,?_⟩
    · intro j hj' k hk' he
      rcases mem_insert.mp hj' with rfl|hj <;> rcases mem_insert.mp hk' with rfl|hk
      · rfl
      · rw [Function.update_self,Function.update_of_ne (show k ≠ j by rintro rfl; contradiction)] at he
        exact (he' k hk he).elim
      · rw [Function.update_self,Function.update_of_ne (show j ≠ k by rintro rfl; contradiction)] at he
        exact (he' j hj he.symm).elim
      · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction),
          Function.update_of_ne (show k ≠ i by rintro rfl; contradiction)] at he
        exact hf.unique hj hk he
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]
        exact ⟨hl,hh,hz',fun h => (mem_union.mp h).elim hc'.1.2 hc'.2⟩
      · rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
        exact hf.allowed j hj

end
end ListEFL.Held
end HeldReserve

section HeldHall
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  (J : Finset I) (L : I → Finset C) (v : I → V) (Z : Finset C)
  (T B : V → Finset C) (P : I → Finset C) {N D q p r t l u w : ℕ}
variable {S : Finset I} {f : I → C}

def choices (S : Finset I) (f : I → C) (i : I) :=
  L i \ (Z ∪ S.image f ∪ B (v i))

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem large_sees {R : Finset I} (hr : R ⊆ J)
    (hc : ∀ c, (J.filter fun i => c ∈ B (v i)).card ≤ w)
    (hd : D+w ≤ R.card) (hf : ∀ i ∈ S, f i ∉ high J L D) :
    high J L D \ Z ⊆ R.biUnion (choices L v Z B S f) := by
  classical
  intro c h
  obtain ⟨hh,hz⟩ := mem_sdiff.mp h
  have hm : misses J L c < D := (mem_filter.mp hh).2
  have ha : c ∉ S.image f := by
    intro hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact hf i hi hh
  by_contra hn
  have hs : R ⊆ (J.filter fun i => c ∉ L i) ∪ J.filter (fun i => c ∈ B (v i)) := by
    intro i hi
    by_cases h₁ : c ∈ L i
    · by_cases h₂ : c ∈ B (v i)
      · exact mem_union_right _ (mem_filter.mpr ⟨hr hi,h₂⟩)
      · exact (hn (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨h₁,
          fun h => (mem_union.mp h).elim (fun h' => (mem_union.mp h').elim hz ha) h₂⟩⟩)).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨hr hi,h₁⟩)
  have he := (card_le_card hs).trans (card_union_le _ _)
  have := hc c
  unfold misses at hm
  omega

omit [Fintype V] [DecidableEq V] in
theorem hall (hl : ∀ i ∈ J, (L i).card = N) (hz : Z.card + J.card ≤ N)
    (hb : ∀ y, (B y).card ≤ l) (hc : ∀ c, (J.filter fun i => c ∈ B (v i)).card ≤ w)
    (hr : 2*N*l + l*D ≤ r*D) (hd : 0 < D) (hm : D+w+l+r ≤ J.card)
    (hs : S ⊆ J) (he : S.card = quota J L Z N D r) (hf : ∀ i ∈ S, f i ∉ high J L D)
    (R : Finset I) (hR : R ⊆ J \ S) : R.card ≤ (R.biUnion (choices L v Z B S f)).card := by
  let W := R.biUnion (choices L v Z B S f)
  have h₁ : R ⊆ J := hR.trans sdiff_subset
  have h₂ : R.card + S.card ≤ J.card := by
    have h := card_le_card hR
    have := card_sdiff_add_card_eq_card hs
    omega
  by_contra! hn
  change W.card < R.card at hn
  let Y := Z ∪ S.image f ∪ W
  have hy : Y.card ≤ Z.card+S.card+W.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _)) _)
  have hy' : Y.card ≤ N := by omega
  have hcover (i) (hi : i ∈ R) : L i ⊆ Y ∪ B (v i) := by
    intro c h
    by_cases h₃ : c ∈ Z ∪ S.image f ∪ B (v i)
    · rcases mem_union.mp h₃ with h₃|h₃
      · exact mem_union_left _ (mem_union_left _ h₃)
      · exact mem_union_right _ h₃
    · exact mem_union_left _ (mem_union_right _
        (mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨h,h₃⟩⟩))
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_lt_of_lt hn)
  have hY := (short J L v B Y hl hb hy' i (h₁ hi) (hcover i hi)).1
  have hq : gap J L N D ≤ r := by
    by_contra! h
    have h₀ : S.card = 0 := by rw [he,quota,ite_eq_right (not_le.mpr h)]
    exact h.not_ge (large_bound J L v B Y R hl hb hy' hY (by omega) h₁
      (by omega) hcover hr hd)
  have h₃ := (quota_bound J L Z (r := r) hz (D := D)).2
  have h₄ : (high J L D \ Z).card ≤ W.card := card_le_card
    (large_sees J L v Z B h₁ hc (by omega) hf)
  rw [quota,ite_eq_left hq,need] at he
  omega

end
end ListEFL.Held
end HeldHall

section HeldComplete
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  (J : Finset I) (L : I → Finset C) (v : I → V) (Z : Finset C)
  (T B : V → Finset C) (P : I → Finset C) {N D q p r t l u w : ℕ}
variable {S : Finset I} {f : I → C}

omit [Fintype C] in
theorem match_rows [Nonempty C] (h : ∀ R ⊆ J, R.card ≤ (R.biUnion L).card) :
    ∃ f : I → C, Set.InjOn f J ∧ ∀ i ∈ J, f i ∈ L i := by
  let E (i : ↥J) := L i.val
  have hh (R : Finset ↥J) : R.card ≤ (R.biUnion E).card := by
    have hr : R.image Subtype.val ⊆ J := by
      intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      exact k.2
    have he : (R.image Subtype.val).biUnion L = R.biUnion E := by
      ext c
      simp [E]
    have ht := h _ hr
    rwa [card_image_of_injective _ Subtype.val_injective,he] at ht
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' E).mp hh
  let f (i) := if hi : i ∈ J then g ⟨i,hi⟩ else Classical.choice ‹Nonempty C›
  have he (i) (hi : i ∈ J) : f i = g ⟨i,hi⟩ := by simp [f,hi]
  refine ⟨f,?_,fun i hi => by rw [he i hi]; exact hg' ⟨i,hi⟩⟩
  intro i hi j hj h
  rw [he i hi,he j hj] at h
  exact congrArg Subtype.val (hg h)

omit [Fintype V] [DecidableEq V] in
theorem complete (hl : ∀ i ∈ J, (L i).card = N) (hz : Z.card + J.card ≤ N)
    (hb : ∀ y, (B y).card ≤ l) (hc : ∀ c, (J.filter fun i => c ∈ B (v i)).card ≤ w)
    (hr : 2*N*l + l*D ≤ r*D) (hd : 0 < D) (hm : D+w+l+r ≤ J.card)
    (hs : Mark J L v Z T D S f) (he : S.card = quota J L Z N D r) :
    ∃ g : I → C, Set.InjOn g J ∧ (∀ i ∈ S, g i = f i) ∧
      ∀ i ∈ J, g i ∈ L i ∧ g i ∉ Z ∧ (i ∉ S → g i ∉ B (v i)) := by
  have : Nonempty C := by
    obtain ⟨i,_⟩ := card_pos.mp (show 0 < J.card by omega)
    exact ⟨f i⟩
  have hh := hall J L v Z B hl hz hb hc hr hd hm hs.subset he
    (f := f) (fun i hi => (hs.allowed i hi).2.1)
  obtain ⟨g,hg,ha⟩ := match_rows _ _ hh
  let F (i : I) := if i ∈ S then f i else g i
  have hn (i) (hi : i ∈ J) (h : i ∉ S) :
      g i ∈ L i ∧ g i ∉ Z ∧ g i ∉ S.image f ∧ g i ∉ B (v i) := by
    have h₁ := ha i (mem_sdiff.mpr ⟨hi,h⟩)
    simp only [choices,mem_sdiff,mem_union,not_or] at h₁
    tauto
  refine ⟨F,?_,fun i hi => by simp [F,hi],?_⟩
  · intro i hi j hj h
    unfold F at h
    by_cases h₁ : i ∈ S <;> by_cases h₂ : j ∈ S <;> simp only [h₁,h₂,ite_true,ite_false] at h
    · exact hs.unique h₁ h₂ h
    · exact ((hn j hj h₂).2.2.1 (mem_image.mpr ⟨i,h₁,h⟩)).elim
    · exact ((hn i hi h₁).2.2.1 (mem_image.mpr ⟨j,h₂,h.symm⟩)).elim
    · exact hg (mem_sdiff.mpr ⟨hi,h₁⟩) (mem_sdiff.mpr ⟨hj,h₂⟩) h
  · intro i hi
    by_cases h : i ∈ S
    · have ha' := hs.allowed i h
      exact by simpa [F,h] using (And.intro ha'.1 ha'.2.2.1)
    · have he' := hn i hi h
      simpa [F,h] using (And.intro he'.1 (And.intro he'.2.1 he'.2.2.2))

end
end ListEFL.Held
end HeldComplete

section HeldAt
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [DecidableEq A] (X : Finset A) (H S : A → Finset I) (v : A → I → V)
  (f : A → I → C) (ok : A → Finset I → (I → C) → Prop)
  {t q N D r l u w : ℕ}

def atVertex (v : I → V) (S : Finset I) (f : I → C) (y : V) :=
  (S.filter fun i => v i = y).image f

def previous (y : V) := X.biUnion fun x => atVertex (v x) (S x) (f x) y
def users (T : V → Finset C) (c : C) := univ.filter fun y => c ∈ T y

omit [DecidableEq I] [Fintype C] [Fintype V] [DecidableEq A] in
theorem mem_previous {y : V} {c : C} :
    c ∈ previous X S v f y ↔ ∃ x ∈ X, ∃ i ∈ S x, v x i = y ∧ f x i = c := by
  simp only [previous,atVertex,mem_biUnion,mem_image,mem_filter]
  grind

omit [DecidableEq I] [Fintype C] [DecidableEq A] in
theorem total_previous (hs : ∀ x ∈ X, (S x).card ≤ q) :
    (∑ y, (previous X S v f y).card) ≤ X.card*q := by
  have h (y : V) : (previous X S v f y).card ≤
      ∑ x ∈ X, ((S x).filter fun i => v x i = y).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  refine (sum_le_sum (s := univ) fun y _ => h y).trans ?_
  rw [sum_comm,← Nat.nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans (hs x hx)

omit [DecidableEq I] [Fintype C] [Fintype V] [DecidableEq A] in
theorem previous_size (ht : ∀ x ∈ X, ∀ y, ((S x).filter fun i => v x i = y).card ≤ t)
    (y : V) : (previous X S v f y).card ≤ X.card*t := by
  refine card_biUnion_le.trans ?_
  rw [← Nat.nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => card_image_le.trans (ht x hx y)

omit [DecidableEq I] [Fintype C] [DecidableEq A] in
theorem previous_users (hi' : ∀ x ∈ X, Set.InjOn (f x) (S x)) (c : C) :
    (users (previous X S v f) c).card ≤ X.card := by
  let T (x : A) := users (atVertex (v x) (S x) (f x)) c
  have hs : users (previous X S v f) c ⊆ X.biUnion T := by
    intro y hy
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have he (x) (hx : x ∈ X) : (T x).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y hy z hz
    obtain ⟨i,hi,he⟩ := mem_image.mp (mem_filter.mp hy).2
    obtain ⟨j,hj,he'⟩ := mem_image.mp (mem_filter.mp hz).2
    obtain ⟨hi,hy⟩ := mem_filter.mp hi
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    exact hy.symm.trans ((congrArg (v x) (hi' x hx hi hj (he.trans he'.symm))).trans hz)
  have hh := sum_le_sum he
  rw [sum_const,Nat.nsmul_eq_mul,mul_one] at hh
  exact (card_le_card hs).trans (card_biUnion_le.trans hh)

end
end ListEFL.Held
end HeldAt
