module

public import ListEFL.HigherEdges
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section PrefixPotential
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] [Fintype C] [DecidableEq C]
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}

open Real

theorem increment (hx : 0 ≤ x) (he : exp x ≤ Z) :
    exp x ≤ 1+x+Z*x^2 := by
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h₁ hx,mul_le_mul_of_nonneg_right he (sq_nonneg x)]

omit [Fintype C] [DecidableEq C] in
theorem avg_step {p : C → ℝ} (hl : 0 < L) (_hz : 0 ≤ Z)
    (hw : ∀ c ∈ T, 0 ≤ p c) (he : ∀ c ∈ T, exp (L*p c) ≤ Z)
    (ha : (∑ c ∈ T, (p c + L*Z*(p c)^2)) ≤ T.card*d) :
    (∑ c ∈ T, exp (L*(x+p c-d))) ≤ T.card*exp (L*x) := by
  have hs : (∑ c ∈ T, exp (L*p c)) ≤ T.card*exp (L*d) := by
    calc
      _ ≤ ∑ c ∈ T, (1+L*(p c+L*Z*(p c)^2)) := sum_le_sum fun c hc => by
        linarith only [increment (mul_nonneg hl.le (hw c hc)) (he c hc)]
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left ha hl.le,
          mul_le_mul_of_nonneg_left (add_one_le_exp (L*d)) (Nat.cast_nonneg T.card)]
  have ht := mul_le_mul_of_nonneg_left hs (exp_pos (L*(x-d))).le
  rw [mul_sum,mul_left_comm _ (T.card : ℝ),← exp_add,show L*(x-d)+L*d = L*x by ring] at ht
  apply le_trans _ ht
  apply sum_le_sum
  intro c _
  rw [← exp_add]
  exact le_of_eq (by ring_nf)

def cost (w : A → I → C → ℝ) (S : Finset I) (f : I → C) (a : A) :=
  ∑ i ∈ S, w a i (f i)

def potential (w : A → I → C → ℝ) (L : ℝ) (h : Finset I → ℝ) (S : Finset I) (f : I → C) :=
  ∑ a, exp (L*(cost w S f a - h S))

omit [Fintype A] [Fintype C] [DecidableEq C] in
theorem extend (hi : i ∉ S) (a : A) (c : C) :
    cost w (insert i S) (Function.update f i c) a = cost w S f a + w a i c := by
  rw [cost,sum_insert hi,Function.update_self,add_comm,cost]
  congr 1
  exact sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

def ValidStep (w : A → I → C → ℝ) (L Z d : ℝ) (i : I) (T : Finset C) : Prop :=
  ∀ a, (∀ c ∈ T, 0 ≤ w a i c) ∧ (∀ c ∈ T, exp (L*w a i c) ≤ Z) ∧
    (∑ c ∈ T, (w a i c + L*Z*(w a i c)^2)) ≤ T.card*d

omit [Fintype C] [DecidableEq C] in
theorem step (hl : 0 < L) (hz : 0 ≤ Z) (hi : i ∉ S) {h : Finset I → ℝ}
    (hb : ValidStep w L Z (h (insert i S)-h S) i T) :
    (∑ c ∈ T, potential w L h (insert i S) (Function.update f i c)) ≤
      T.card*potential w L h S f := by
  unfold potential
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro a _
  obtain ⟨hw,he,ha⟩ := hb a
  apply le_trans _ (avg_step (x := cost w S f a - h S) hl hz hw he ha)
  apply sum_le_sum
  intro c _
  rw [extend hi]
  exact le_of_eq (by ring_nf)

end
end ListEFL.Prefix
end PrefixPotential

section PrefixWalk
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable {ok : Finset I → (I → C) → Prop} {h : Finset I → ℝ}
    {G : Finset I → (I → C) → ℝ}

def Steps (J : Finset I) (w : A → I → C → ℝ) (L Z : ℝ) (h : Finset I → ℝ)
    (ok : Finset I → (I → C) → Prop) (G : Finset I → (I → C) → ℝ) : Prop :=
  ∀ U ⊆ J, U.Nonempty → ∃ i ∈ U, ∀ f, ok (U.erase i) f →
    ∃ T : Finset C, T.Nonempty ∧ (∀ c ∈ T, ok U (Function.update f i c)) ∧
      ValidStep w L Z (h U - h (U.erase i)) i T ∧
      (∑ c ∈ T, G U (Function.update f i c)) ≤ T.card*G (U.erase i) f

theorem walk (hl : 0 < L) (hz : 0 ≤ Z) (hs : Steps J w L Z h ok G)
    (hi : ∃ f, ok ∅ f ∧ potential w L h ∅ f + G ∅ f ≤ b) :
    ∃ f, ok J f ∧ potential w L h J f + G J f ≤ b := by
  suffices ha : ∀ U ⊆ J, ∃ f, ok U f ∧ potential w L h U f + G U f ≤ b from ha J Subset.rfl
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu
    by_cases hne : U.Nonempty
    · obtain ⟨i,hi,ht⟩ := hs U hu hne
      obtain ⟨f,hf,hb⟩ := ih _ (erase_ssubset hi) ((erase_subset _ _).trans hu)
      obtain ⟨T,hm,hok,hv,hg⟩ := ht f hf
      have hp : (∑ c ∈ T, potential w L h U (Function.update f i c)) ≤
          T.card*potential w L h (U.erase i) f := by
        have hr := step (f := f) (h := h) (i := i) (T := T) (w := w) hl hz
          (notMem_erase i U) (by rw [insert_erase hi]; exact hv)
        rwa [insert_erase hi] at hr
      have ha : (∑ c ∈ T, (potential w L h U (Function.update f i c)+G U (Function.update f i c))) ≤
          ∑ _c ∈ T, b := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul]
        apply le_trans (add_le_add hp hg)
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
      obtain ⟨c,hc,hh⟩ := exists_le_of_sum_le hm ha
      exact ⟨_,hok c hc,hh⟩
    rw [not_nonempty_iff_eq_empty.mp hne]
    exact hi

omit [DecidableEq I] in
theorem extract (hl : 0 < L) (h₁ : potential w L h J f ≤ b) (h₂ : b ≤ exp (L*d)) (a : A) :
    cost w J f a ≤ h J + d := by
  have hh : exp (L*(cost w J f a-h J)) ≤ potential w L h J f :=
    single_le_sum (f := fun j => exp (L*(cost w J f j-h J))) (fun _ _ => (exp_pos _).le) (mem_univ a)
  have ht := le_of_mul_le_mul_left (exp_le_exp.mp (hh.trans (h₁.trans h₂))) hl
  linarith only [ht]

theorem alone (hl : 0 < L) (hz : 0 ≤ Z) (hs : Steps J w L Z h ok (fun _ _ => 0))
    (hi : ∃ f, ok ∅ f) (he : h ∅ = 0) (hn : Fintype.card A ≤ exp (L*d)) :
    ∃ f, ok J f ∧ ∀ a, cost w J f a ≤ h J + d := by
  obtain ⟨f,hf⟩ := hi
  obtain ⟨g,hg,ha⟩ := walk (b := Fintype.card A) hl hz hs
    ⟨f,hf,by simp [potential,cost,he]⟩
  rw [add_zero] at ha
  exact ⟨g,hg,extract hl ha hn⟩

end
end ListEFL.Prefix
end PrefixWalk

section PrefixCosts
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable {ok : Finset I → (I → C) → Prop} {h : Finset I → ℝ}
    {G : Finset I → (I → C) → ℝ}
variable [Fintype C] {s : I → ℝ}

structure Fees (J : Finset I) (w : A → I → C → ℝ) (s : I → ℝ) (L Z : ℝ) : Prop where
  rate : 0 < L
  upper : 0 ≤ Z
  size : ∀ i ∈ J, 0 ≤ s i
  positive : ∀ a, ∀ i ∈ J, ∀ c, 0 ≤ w a i c
  mass : ∀ a, ∀ i ∈ J, ∑ c, w a i c ≤ s i
  bound : ∀ i ∈ J, exp (L*s i) ≤ Z

def allowance (s : I → ℝ) (L Z q : ℝ) (S : Finset I) :=
  (∑ i ∈ S, (s i + L*Z*(s i)^2))/q

variable (hw : Fees J w s L Z)
include hw
omit [Fintype A] [DecidableEq I] in

theorem Fees.le (hi : i ∈ J) (a : A) (c : C) : w a i c ≤ s i :=
  le_trans (single_le_sum (fun c _ => hw.positive a i hi c) (mem_univ c)) (hw.mass a i hi)

omit [Fintype A] [DecidableEq I] in
theorem Fees.cap (hi : i ∈ J) (a : A) (c : C) : exp (L*w a i c) ≤ Z :=
  le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw.le hi a c) hw.rate.le)) (hw.bound i hi)

omit [Fintype A] [DecidableEq I] in
theorem Fees.sum (hi : i ∈ J) (a : A) (T : Finset C) :
    ∑ c ∈ T, (w a i c+L*Z*(w a i c)^2) ≤ s i + L*Z*(s i)^2 := by
  have h₁ := (sum_le_univ_sum_of_nonneg (s := T) (hw.positive a i hi)).trans (hw.mass a i hi)
  rw [sum_add_distrib,← mul_sum]
  apply add_le_add h₁
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hw.rate.le hw.upper)
  rw [sq]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (hw.size i hi))
  rw [mul_sum]
  exact sum_le_sum fun c _ => by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hw.le hi a c) (hw.positive a i hi c)


omit [Fintype A] in
theorem Fees.valid (hi : i ∈ J) (hs : i ∈ S) (hq : 0 < q) (ht : q ≤ T.card) :
    ValidStep w L Z (allowance s L Z q S - allowance s L Z q (S.erase i)) i T := by
  · intro a
    refine ⟨fun c _ => hw.positive a i hi c,fun c _ => hw.cap hi a c,?_⟩
    apply le_trans (hw.sum hi a T)
    unfold allowance
    rw [← sum_erase_add _ _ hs,add_div,add_sub_cancel_left]
    have hh := add_nonneg (hw.size i hi) (mul_nonneg (mul_nonneg hw.rate.le hw.upper) (sq_nonneg (s i)))
    rw [← mul_div_assoc,le_div_iff₀ hq,mul_comm _ q]
    exact mul_le_mul_of_nonneg_right ht hh


theorem ample (hq : 0 < q) (hi : ∃ f, ok ∅ f)
    (hc : ∀ U ⊆ J, U.Nonempty → ∃ i ∈ U, ∀ f, ok (U.erase i) f →
      ∃ T : Finset C, q ≤ T.card ∧ ∀ c ∈ T, ok U (Function.update f i c))
    (hn : Fintype.card A ≤ exp (L*d)) :
    ∃ f, ok J f ∧ ∀ a, cost w J f a ≤ allowance s L Z q J + d := by
  apply alone hw.rate hw.upper _ hi (by simp [allowance]) hn
  intro U hu hne
  obtain ⟨i,hi,ht⟩ := hc U hu hne
  refine ⟨i,hi,?_⟩
  intro f hf
  obtain ⟨T,ht,hc⟩ := ht f hf
  refine ⟨T,card_pos.mp ?_,hc,hw.valid (hu hi) hi hq ht,by simp⟩
  exact_mod_cast hq.trans_le ht

end
end ListEFL.Prefix
end PrefixCosts

section PrefixHarmonic
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable {ok : Finset I → (I → C) → Prop} {h : Finset I → ℝ}
    {G : Finset I → (I → C) → ℝ}
variable [Fintype C] {s : I → ℝ}

theorem log_step (hx : 1 < x) : 1 ≤ x*(log x-log (x-1)) := by
  have h : 0 < x := by linarith only [hx]
  have h' : 0 < x-1 := by linarith only [hx]
  have ha := log_le_sub_one_of_pos (div_pos h' h)
  rw [log_div h'.ne' h.ne'] at ha
  have hb := mul_le_mul_of_nonneg_left ha h.le
  rw [mul_sub x _ 1,mul_div_cancel₀ _ h.ne'] at hb
  linarith only [hb]

def harmonic (K u : ℝ) (J S : Finset I) :=
  6*K*(log (u+J.card) - log (u+J.card-S.card))

omit [Fintype C] in
theorem harmonic_step (hk : 0 ≤ K) (hu : 0 < u) (hi : i ∈ S) (hs : S ⊆ J) :
    6*K ≤ (u+J.card-(S.erase i).card)*(harmonic K u J S - harmonic K u J (S.erase i)) := by
  have h₁ : ((S.erase i).card:ℝ)+1 = S.card := by exact_mod_cast card_erase_add_one hi
  have h₂ : (S.card:ℝ) ≤ J.card := by exact_mod_cast card_le_card hs
  let x : ℝ := u+J.card-(S.erase i).card
  have h₃ : 1 < x := by dsimp [x]; linarith only [h₁,h₂,hu]
  have he : u+J.card-(S.card:ℝ) = x-1 := by dsimp [x]; linarith only [h₁]
  unfold harmonic
  rw [he]
  unfold x at *
  linarith only [mul_le_mul_of_nonneg_left (log_step h₃) hk]

variable (hw : Fees J w s L Z) (hs : ∀ i ∈ J, s i ≤ K) (hk : L*Z*K ≤ 1)
    (hc : ∀ a, ∀ i ∈ J, ∀ c, u*w a i c ≤ 2*K)
include hw hs hk

omit [DecidableEq I] [Fintype A] in
theorem twice (hi : i ∈ J) (a : A) (c : C) : w a i c+L*Z*(w a i c)^2 ≤ 2*w a i c := by
  have hd := mul_le_mul_of_nonneg_left ((hw.le hi a c).trans (hs i hi))
    (mul_nonneg hw.rate.le hw.upper)
  linarith only [mul_le_mul_of_nonneg_right (hd.trans hk) (hw.positive a i hi c)]

include hc
omit [Fintype A] in
theorem tight_step (hu : 0 < u) (hi : i ∈ S) (hj : S ⊆ J)
    (ht : J.card ≤ T.card+(S.erase i).card) :
    ValidStep w L Z (harmonic K u J S - harmonic K u J (S.erase i)) i T := by
  have hh := hj hi
  intro a
  refine ⟨fun c _ => hw.positive a i hh c,fun c _ => hw.cap hh a c,?_⟩
  let W := ∑ c ∈ T, w a i c
  have h₁ : W ≤ K := ((sum_le_univ_sum_of_nonneg (hw.positive a i hh)).trans
    (hw.mass a i hh)).trans (hs i hh)
  have h₂ : u*W ≤ T.card*(2*K) := by
    have hh' := sum_le_sum (s := T) fun c _ => hc a i hh c
    rwa [← mul_sum,sum_const,nsmul_eq_mul] at hh'
  have h₃ : (J.card:ℝ) - (S.erase i).card ≤ T.card := by
    rw [sub_le_iff_le_add]
    exact_mod_cast ht
  have h₄ : 0 ≤ W := sum_nonneg fun c _ => hw.positive a i hh c
  have h₅ : ((S.erase i).card:ℝ) ≤ J.card := by
    exact_mod_cast card_le_card ((erase_subset i S).trans hj)
  apply le_trans (sum_le_sum fun c _ => twice hw hs hk hh a c)
  rw [← mul_sum]
  apply le_of_mul_le_mul_left _ (show 0 < u+J.card-((S.erase i).card:ℝ) by linarith only [h₅,hu])
  change (u+J.card-((S.erase i).card:ℝ))*(2*W) ≤ _
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ h₄,mul_le_mul_of_nonneg_left h₁
    (Nat.cast_nonneg T.card),mul_le_mul_of_nonneg_left (harmonic_step (h₄.trans h₁) hu hi hj)
    (Nat.cast_nonneg T.card)]

end
end ListEFL.Prefix
end PrefixHarmonic

section PrefixDistinct
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable {ok : Finset I → (I → C) → Prop} {h : Finset I → ℝ}
    {G : Finset I → (I → C) → ℝ}
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}

structure Placed (D : I → Finset C) (S : Finset I) (f : I → C) : Prop where
  listed : ∀ i ∈ S, f i ∈ D i
  injective : Set.InjOn f ↑S

omit [Fintype C] [DecidableEq C] [DecidableEq I] in
theorem initial [Nonempty C] (D : I → Finset C) : ∃ f, Placed D ∅ f :=
  ⟨fun _ => Classical.arbitrary C,⟨by simp,by simp⟩⟩

omit [Fintype C] in
theorem choices (_hi : i ∈ S) (hf : Placed D (S.erase i) f) :
    ∃ T : Finset C, (D i).card ≤ T.card+(S.erase i).card ∧
      ∀ c ∈ T, Placed D S (Function.update f i c) := by
  refine ⟨D i \ (S.erase i).image f,card_le_card_sdiff_add_card.trans
    (Nat.add_le_add_left card_image_le _),?_⟩
  intro c hc
  obtain ⟨hd,ha⟩ := mem_sdiff.mp hc
  have hne (j : I) (hj : j ∈ S) (hne : j ≠ i) : f j ≠ c :=
    fun h => ha (mem_image.mpr ⟨j,mem_erase.mpr ⟨hne,hj⟩,h⟩)
  constructor
  · intro j hj
    by_cases he : j = i
    · subst j; simpa using hd
    rw [Function.update_of_ne he]
    exact hf.listed j (mem_erase.mpr ⟨he,hj⟩)
  intro j hj k hk h
  by_cases he : j = i
  · subst j
    by_contra h'
    rw [Function.update_self,Function.update_of_ne (Ne.symm h')] at h
    exact hne k hk (Ne.symm h') h.symm
  rw [Function.update_of_ne he] at h
  by_cases he' : k = i
  · subst k; rw [Function.update_self] at h
    exact (hne j hj he h).elim
  rw [Function.update_of_ne he'] at h
  exact hf.injective (mem_erase.mpr ⟨he,hj⟩) (mem_erase.mpr ⟨he',hk⟩) h

variable [Nonempty C] (hw : Fees J w s L Z) (hn : Fintype.card A ≤ exp (L*d))
include hw hn

theorem slack (hq : 0 < q) (hd : ∀ i ∈ J, (J.card:ℝ)+q ≤ (D i).card) :
    ∃ f, Placed D J f ∧ ∀ a, cost w J f a ≤ allowance s L Z q J + d := by
  apply ample hw hq (initial D) _ hn
  intro U hu hne
  obtain ⟨i,hi⟩ := hne
  refine ⟨i,hi,?_⟩
  intro f hf
  obtain ⟨T,ht,hc⟩ := choices hi hf
  refine ⟨T,?_,hc⟩
  have h₁ : ((D i).card:ℝ) ≤ T.card+(U.erase i).card := by exact_mod_cast ht
  have h₂ : ((U.erase i).card:ℝ) ≤ J.card := by
    exact_mod_cast card_le_card ((erase_subset _ _).trans hu)
  linarith only [h₁,h₂,hd i (hu hi)]

theorem tight (hu : 0 < u) (hs : ∀ i ∈ J, s i ≤ K) (hk : L*Z*K ≤ 1)
    (hc : ∀ a, ∀ i ∈ J, ∀ c, u*w a i c ≤ 2*K) (hd : ∀ i ∈ J, J.card ≤ (D i).card) :
    ∃ f, Placed D J f ∧ ∀ a, cost w J f a ≤ harmonic K u J J + d := by
  apply alone (h := harmonic K u J) hw.rate hw.upper _ (initial D) (by simp [harmonic]) hn
  intro U hu' hne
  obtain ⟨i,hi⟩ := hne
  refine ⟨i,hi,?_⟩
  intro f hf
  obtain ⟨T,ht,hf'⟩ := choices hi hf
  have h₀ := (hd i (hu' hi)).trans ht
  refine ⟨T,card_pos.mp ?_,hf',tight_step hw hs hk hc hu hi hu' h₀,by simp⟩
  have h₁ := card_erase_add_one hi
  have h₂ := card_le_card hu'
  omega

end
end ListEFL.Prefix
end PrefixDistinct

section PrefixJoin
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable {ok : Finset I → (I → C) → Prop} {h : Finset I → ℝ}
    {G : Finset I → (I → C) → ℝ}
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}
variable {U V W : Finset I} {g : I → C} {N : ℕ}

def avoid (D : I → Finset C) (B : Finset C) (i : I) := D i \ B

structure Batch (D : I → Finset C) (w : A → I → C → ℝ) (J : Finset I)
    (B : Finset C) (d : ℝ) (f : I → C) : Prop where
  fits : Placed (avoid D B) J f
  paid : ∀ a, cost w J f a ≤ d

omit [Fintype A] [Fintype C] [DecidableEq I] in
theorem Batch.used (hf : Batch D w J B d f) :
    (B ∪ J.image f).card = B.card + J.card := by
  have h : Disjoint B (J.image f) := by
    apply disjoint_left.mpr
    intro c hc ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (mem_sdiff.mp (hf.fits.listed i hi)).2 hc
  rw [card_union_of_disjoint h,card_image_of_injOn hf.fits.injective]

def piece (U : Finset I) (f g : I → C) (i : I) := if i ∈ U then f i else g i

omit [Fintype C] [Fintype A] [DecidableEq C] in
theorem cost_piece (hd : Disjoint U V) (a : A) :
    cost w (U ∪ V) (piece U f g) a = cost w U f a + cost w V g a := by
  rw [cost,sum_union hd,cost,cost]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [piece,ite_eq_left hi]
  exact sum_congr rfl fun i hi => by rw [piece,ite_eq_right (disjoint_right.mp hd hi)]

omit [Fintype A] [Fintype C] in
theorem Batch.join (hf : Batch D w U B x f) (hg : Batch D w V (B ∪ U.image f) y g)
    (hd : Disjoint U V) : Batch D w (U ∪ V) B (x+y) (piece U f g) := by
  have h₁ (i : I) (hi : i ∈ U) : piece U f g i = f i := ite_eq_left hi
  have h₂ (i : I) (hi : i ∈ V) : piece U f g i = g i := ite_eq_right (disjoint_right.mp hd hi)
  have h₃ (i : I) (hi : i ∈ U) (j : I) (hj : j ∈ V) : f i ≠ g j := fun h =>
    (mem_sdiff.mp (hg.fits.listed j hj)).2 (mem_union_right _ (mem_image.mpr ⟨i,hi,h⟩))
  refine ⟨⟨?_,?_⟩,fun a => by rw [cost_piece hd]; exact add_le_add (hf.paid a) (hg.paid a)⟩
  · intro i hi
    rcases mem_union.mp hi with he|he
    · rw [h₁ i he]; exact hf.fits.listed i he
    rw [h₂ i he]
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (hg.fits.listed i he)
    exact mem_sdiff.mpr ⟨ha,fun h => hb (mem_union_left _ h)⟩
  intro i hi j hj h
  rcases mem_union.mp hi with ha|ha <;> rcases mem_union.mp hj with hb|hb
  · rw [h₁ i ha,h₁ j hb] at h; exact hf.fits.injective ha hb h
  · rw [h₁ i ha,h₂ j hb] at h; exact (h₃ i ha j hb h).elim
  · rw [h₂ i ha,h₁ j hb] at h; exact (h₃ j hb i ha h.symm).elim
  rw [h₂ i ha,h₂ j hb] at h; exact hg.fits.injective ha hb h

omit [Fintype A] [DecidableEq I] [DecidableEq C] in
theorem Fees.restrict (hf : Fees J w s L Z) (hu : U ⊆ J) : Fees U w s L Z :=
  ⟨hf.rate,hf.upper,fun i hi => hf.size i (hu hi),
    fun a i hi => hf.positive a i (hu hi),fun a i hi => hf.mass a i (hu hi),
    fun i hi => hf.bound i (hu hi)⟩

end
end ListEFL.Prefix
end PrefixJoin

section PrefixKit
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable {ok : Finset I → (I → C) → Prop} {h : Finset I → ℝ}
    {G : Finset I → (I → C) → ℝ}
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}
variable {U V W : Finset I} {g : I → C} {N : ℕ}

structure Kit (J : Finset I) (D : I → Finset C) (w : A → I → C → ℝ)
    (s : I → ℝ) (L Z K u d : ℝ) (N : ℕ) : Prop where
  order : 100 ≤ N
  size : ∀ i ∈ J, (D i).card = N
  fees : Fees J w s L Z
  count : Fintype.card A ≤ exp (L*d)
  positive : 0 < u
  rank : 0 ≤ K
  upper : L*Z*K ≤ 1
  point : ∀ a, ∀ i ∈ J, ∀ c, u*w a i c ≤ 2*s i
  sparse : 10*(J.filter (fun i => K < s i)).card ≤ N
  usual : allowance s L Z (N/100) J ≤ d
  last : 6*K*(log (u+N)-log u) ≤ d

variable [Nonempty C] (m : Kit J D w s L Z K u d N)
include m

omit [Nonempty C] [DecidableEq C] [DecidableEq I] in
theorem allowance_le (hu : U ⊆ J) : allowance s L Z (N/100) U ≤ d := by
  apply le_trans _ m.usual
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sum_le_sum_of_subset_of_nonneg hu fun i hi _ =>
    add_nonneg (m.fees.size i hi) (mul_nonneg (mul_nonneg m.fees.rate.le m.fees.upper) (sq_nonneg _))

theorem pay (hu : U ⊆ J) (h : ∀ i ∈ U, 100*U.card+N ≤ 100*(D i \ B).card) :
    ∃ f, Batch D w U B (2*d) f := by
  have h₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := m.order; omega)
  have he (i : I) (hi : i ∈ U) : (U.card:ℝ) + (N:ℝ)/100 ≤ (avoid D B i).card := by
    have h₁ : 100*(U.card:ℝ)+N ≤ 100*((avoid D B i).card:ℝ) := by
      unfold avoid; exact_mod_cast h i hi
    linarith only [h₁]
  obtain ⟨f,hf,hc⟩ := slack (m.fees.restrict hu) m.count (by positivity) he
  exact ⟨f,hf,fun a => (hc a).trans (by linarith only [allowance_le m hu])⟩

theorem early (hu : U ⊆ J) (h : 100*(U.card+B.card) ≤ 99*N) :
    ∃ f, Batch D w U B (2*d) f := by
  apply pay m hu
  intro i hi
  have ht : (D i).card ≤ (D i \ B).card+B.card := card_le_card_sdiff_add_card
  rw [m.size _ (hu hi)] at ht
  omega

theorem late (hu : U ⊆ J) (h : U.card+B.card ≤ N) (hs : ∀ i ∈ U, s i ≤ K) :
    ∃ f, Batch D w U B (2*d) f := by
  have he (i : I) (hi : i ∈ U) : U.card ≤ (avoid D B i).card := by
    have ht : (D i).card ≤ (D i \ B).card+B.card := card_le_card_sdiff_add_card
    rw [m.size _ (hu hi)] at ht
    unfold avoid; omega
  have hp := m.positive
  obtain ⟨f,hf,hc⟩ := tight (m.fees.restrict hu) m.count hp hs m.upper
    (fun a i hi c => (m.point a i (hu hi) c).trans (by linarith only [hs i hi])) he
  have hh : harmonic K u U U ≤ d := by
    unfold harmonic
    rw [add_sub_cancel_right]
    apply le_trans _ m.last
    apply mul_le_mul_of_nonneg_left _ (by linarith only [m.rank])
    exact sub_le_sub (Real.log_le_log (by positivity)
      (add_le_add_right (Nat.cast_le.mpr (by omega : U.card ≤ N)) _)) le_rfl
  exact ⟨f,hf,fun a => (hc a).trans (by linarith only [hh])⟩

end
end ListEFL.Prefix
end PrefixKit

section PrefixFinish
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable {ok : Finset I → (I → C) → Prop} {h : Finset I → ℝ}
    {G : Finset I → (I → C) → ℝ}
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}
variable {U V W : Finset I} {g : I → C} {N : ℕ}
variable [Nonempty C] (m : Kit J D w s L Z K u d N)

include m

theorem ordinary (hu : U ⊆ J) (h : U.card+B.card ≤ N) (hb : 5*B.card ≤ 3*N) :
    ∃ f, Batch D w U B (4*d) f := by
  let R := U.filter fun i => K < s i
  have hr : R ⊆ U := filter_subset _ _
  have h₀ : 10*R.card ≤ N :=
    (Nat.mul_le_mul_left 10 (card_le_card (filter_subset_filter _ hu))).trans m.sparse
  obtain ⟨f,hf⟩ := early (B := B) m (hr.trans hu) (by omega)
  have he : (U \ R).card+R.card = U.card := card_sdiff_add_card_eq_card hr
  obtain ⟨g,hg⟩ := late (B := B ∪ R.image f) m ((sdiff_subset (t := R)).trans hu)
    (by rw [hf.used]; omega) (fun i hi => by
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
      exact le_of_not_gt fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩))
  have hfg := hf.join hg (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha)
  rw [union_sdiff_of_subset hr,show 2*d+2*d = 4*d by ring] at hfg
  exact ⟨_,hfg⟩

def rich (D : I → Finset C) (B : Finset C) (N : ℕ) (i : I) :=
  11*N ≤ 10*((D i \ B).card+B.card)

theorem last_batch (hu : U ⊆ J) (hv : V ⊆ U) (h : (U \ V).card+B.card ≤ N)
    (hb : 5*B.card ≤ 3*N) (hc : 20*V.card ≤ N) (he : ∀ i ∈ V, rich D B N i) :
    ∃ f, Batch D w U B (6*d) f := by
  obtain ⟨f,hf⟩ := ordinary m (sdiff_subset.trans hu) h hb
  have ht (i : I) (hi : i ∈ V) :
      100*V.card+N ≤ 100*(D i \ (B ∪ (U \ V).image f)).card := by
    have h₁ := he i hi
    unfold rich at h₁
    have h₂ : (D i \ B).card ≤ ((D i \ B) \ (U \ V).image f).card+((U \ V).image f).card :=
      card_le_card_sdiff_add_card
    have h₃ : ((U \ V).image f).card ≤ (U \ V).card := card_image_le
    rw [sdiff_sdiff_left] at h₂
    change (D i \ B).card ≤ (D i \ (B ∪ (U \ V).image f)).card+((U \ V).image f).card at h₂
    omega
  obtain ⟨g,hg⟩ := pay m (hv.trans hu) ht
  have hfg := hf.join hg (disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 hb)
  rw [sdiff_union_of_subset hv,show 4*d+2*d = 6*d by ring] at hfg
  exact ⟨_,hfg⟩

end
end ListEFL.Prefix
end PrefixFinish

section PrefixPairs
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable {ok : Finset I → (I → C) → Prop} 
    {G : Finset I → (I → C) → ℝ}
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}
variable {U V W : Finset I} {g : I → C} {N : ℕ}
variable {M E H : Finset (I × I)} {p e : I × I}

omit [DecidableEq I] [Fintype C] in
theorem one_rich (hn : 100 ≤ N) (hi : (D i).card = N) (hj : (D j).card = N)
    (hb : N/2 ≤ B.card) (h : 4*(D i ∩ D j).card < N) :
    rich D B N i ∨ rich D B N j := by
  have hu : ((D i ∩ B) ∪ (D j ∩ B)).card ≤ B.card :=
    card_le_card (union_subset inter_subset_right inter_subset_right)
  have hv : ((D i ∩ B) ∩ (D j ∩ B)).card ≤ (D i ∩ D j).card :=
    card_le_card (inter_subset_inter inter_subset_left inter_subset_left)
  have h₁ := card_sdiff_add_card_inter (D i) B
  have h₂ := card_sdiff_add_card_inter (D j) B
  have h₃ := card_union_add_card_inter (D i ∩ B) (D j ∩ B)
  unfold rich
  omega

def ends (p : I × I) : Finset I := {p.1,p.2}
def covered (M : Finset (I × I)) := M.biUnion ends

structure Pairs (J : Finset I) (M : Finset (I × I)) : Prop where
  inside : ∀ p ∈ M, ends p ⊆ J
  different : ∀ p ∈ M, p.1 ≠ p.2
  unique : ∀ p ∈ M, ∀ e ∈ M, ∀ i ∈ ends p, i ∈ ends e → p = e

@[simp] theorem in_ends : i ∈ ends p ↔ i = p.1 ∨ i = p.2 := by simp [ends]
theorem left_end (p : I × I) : p.1 ∈ ends p := in_ends.mpr (Or.inl rfl)
theorem right_end (p : I × I) : p.2 ∈ ends p := in_ends.mpr (Or.inr rfl)

variable (h : Pairs J M)
include h

theorem Pairs.cover : covered M ⊆ J := by
  intro i hi
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hi
  exact h.inside p hp he

theorem Pairs.part (he : E ⊆ M) : Pairs J E :=
  ⟨fun p hp => h.inside p (he hp),fun p hp => h.different p (he hp),
    fun p hp e ha => h.unique p (he hp) e (he ha)⟩

theorem Pairs.size : (covered M).card = 2*M.card := by
  have hd : Set.PairwiseDisjoint (M : Set (I × I)) (ends (I := I)) := fun p hp e he hne =>
    disjoint_left.mpr fun i hi hi' => hne (h.unique p hp e he i hi hi')
  rw [covered,card_biUnion hd]
  have hs (p : I × I) (hp : p ∈ M) : (ends p).card = 2 := by
    simp [ends,h.different p hp]
  rw [sum_congr rfl hs,sum_const,Nat.nsmul_eq_mul,mul_comm]

theorem Pairs.remaining (he : E ⊆ M) (hh : H ⊆ M) (hd : Disjoint E H) :
    Pairs (J \ covered E) H := by
  have h₁ := h.part hh
  refine ⟨?_,h₁.different,h₁.unique⟩
  intro p hp i hi
  refine mem_sdiff.mpr ⟨h₁.inside p hp hi,?_⟩
  intro h₀
  obtain ⟨e,h₃,h₄⟩ := mem_biUnion.mp h₀
  have ha := h.unique p (hh hp) e (he h₃) i hi h₄
  exact disjoint_left.mp hd h₃ (ha ▸ hp)

theorem Pairs.choose {P : I → Prop} (ha : ∀ p ∈ M, P p.1 ∨ P p.2) :
    ∃ V ⊆ covered M, V.card = M.card ∧ ∀ i ∈ V, P i := by
  let k (p : I × I) := if P p.1 then p.1 else p.2
  have hk (p : I × I) : k p ∈ ends p := by unfold k; split <;> simp
  have ht : Set.InjOn k ↑M := by
    intro p hp e he hpe
    exact h.unique p hp e he (k p) (hk p) (hpe.symm ▸ hk e)
  refine ⟨M.image k,?_,card_image_of_injOn ht,?_⟩
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨p,hp,hk p⟩
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  unfold k
  split
  · assumption
  exact (ha p hp).resolve_left (by assumption)

end
end ListEFL.Prefix
end PrefixPairs

section PrefixDefer
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}
variable {U V W : Finset I} {g : I → C} {N : ℕ}
variable {M E H : Finset (I × I)} {p e : I × I}
variable [Nonempty C] (m : Kit J D w s L Z K u d N)

include m

/-- Assign half a palette on singletons. From each pair leave a row with
many unused entries until after the rows with the tight lists. -/
theorem defer (hu : U ⊆ J) (hp : Pairs U M) (hm : U.card+B.card = N+M.card)
    (hb : 20*B.card ≤ N) (hc : 20*M.card ≤ N)
    (hs : ∀ p ∈ M, 4*(D p.1 ∩ D p.2).card < N) :
    ∃ f, Batch D w U B (8*d) f := by
  have h₁ := card_sdiff_add_card_eq_card hp.cover
  rw [hp.size] at h₁
  obtain ⟨W,hw,hw'⟩ := exists_subset_card_eq (show N/2 ≤ (U \ covered M).card by omega)
  have hw₀ := hw.trans sdiff_subset
  obtain ⟨f,hf⟩ := early (B := B) m (hw₀.trans hu) (by omega)
  let R := B ∪ W.image f
  have hr : R.card = B.card+W.card := hf.used
  have h₀ (p : I × I) (he : p ∈ M) : rich D R N p.1 ∨ rich D R N p.2 :=
    one_rich m.order (m.size _ (hu (hp.inside p he (left_end p))))
      (m.size _ (hu (hp.inside p he (right_end p)))) (by omega) (hs p he)
  obtain ⟨V,hv,hv',he⟩ := hp.choose h₀
  have ha : V ⊆ U \ W := fun i hi =>
    mem_sdiff.mpr ⟨hp.cover (hv hi),fun hw' => (mem_sdiff.mp (hw hw')).2 (hv hi)⟩
  have h₂ := card_sdiff_add_card_eq_card hw₀
  have h₃ := card_sdiff_add_card_eq_card ha
  obtain ⟨g,hg⟩ := last_batch m (sdiff_subset.trans hu) ha
    (B := R) (by omega) (by omega) (by omega) he
  have ht := hf.join hg (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)
  rw [union_sdiff_of_subset hw₀,show 2*d+6*d = 8*d by ring] at ht
  exact ⟨_,ht⟩

end
end ListEFL.Prefix
end PrefixDefer

section PrefixDouble
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}
variable {U V W : Finset I} {g : I → C} {N : ℕ}
variable {M E H : Finset (I × I)} {p e : I × I}

def together (s : I → ℝ) (p : I × I) := s p.1 + s p.2
def shared (D : I → Finset C) (p : I × I) := D p.1 ∩ D p.2
def joint (w : A → I → C → ℝ) (a : A) (p : I × I) (c : C) :=
  w a p.1 c + w a p.2 c

variable (hp : Pairs J M)
include hp

theorem Pairs.total (r : I → ℝ) : ∑ i ∈ covered M, r i = ∑ p ∈ M, together r p := by
  have hd : Set.PairwiseDisjoint (M : Set (I × I)) (ends (I := I)) := fun p hm e he hne =>
    disjoint_left.mpr fun i hi hi' => hne (hp.unique p hm e he i hi hi')
  rw [covered,sum_biUnion hd]
  apply sum_congr rfl
  intro p he
  simp [ends,together,hp.different p he]

variable (hf : Fees J w s L Z)
include hf

omit [Fintype A] [DecidableEq C] in
theorem combined (he : ∀ i ∈ J, exp (L*(2*s i)) ≤ Z) :
    Fees M (joint w) (together s) L Z := by
  have h₁ (p : I × I) (ha : p ∈ M) := hp.inside p ha (left_end p)
  have h₂ (p : I × I) (ha : p ∈ M) := hp.inside p ha (right_end p)
  refine ⟨hf.rate,hf.upper,fun p ha => add_nonneg (hf.size _ (h₁ p ha)) (hf.size _ (h₂ p ha)),
    fun a p ha c => add_nonneg (hf.positive a _ (h₁ p ha) c) (hf.positive a _ (h₂ p ha) c),?_,?_⟩
  · intro a p ha
    unfold joint together
    rw [sum_add_distrib]
    exact add_le_add (hf.mass a _ (h₁ p ha)) (hf.mass a _ (h₂ p ha))
  intro p ha
  unfold together
  rcases le_total (s p.1) (s p.2) with h|h
  · exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [h])
      hf.rate.le)) (he _ (h₂ p ha))
  exact le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [h])
    hf.rate.le)) (he _ (h₁ p ha))

omit [Fintype A] [DecidableEq C] in
theorem combined_allowance (hq : 0 ≤ q) :
    allowance (together s) L Z q M ≤ 2*allowance s L Z q J := by
  let F : I → ℝ := fun i => s i + L*Z*(s i)^2
  have hz := mul_nonneg hf.rate.le hf.upper
  have ht : (∑ i ∈ covered M, F i) ≤ ∑ i ∈ J, F i :=
    sum_le_sum_of_subset_of_nonneg hp.cover fun i hi _ =>
      add_nonneg (hf.size i hi) (mul_nonneg hz (sq_nonneg _))
  rw [hp.total] at ht
  unfold allowance
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hq
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  apply sum_le_sum
  intro p ha
  have hh := add_nonneg (hf.size _ (hp.inside p ha (left_end p)))
    (hf.size _ (hp.inside p ha (right_end p)))
  unfold together F
  linarith only [hh,mul_nonneg hz (sq_nonneg (s p.1-s p.2))]

end
end ListEFL.Prefix
end PrefixDouble

section PrefixShare
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}
variable {U V W : Finset I} {g : I → C} {N : ℕ}
variable {M E H : Finset (I × I)} {p e : I × I}
variable [Nonempty C] (m : Kit J D w s L Z K u d N)

include m in
theorem share (hp : Pairs J M) (hm : 20*M.card ≤ N)
    (he : ∀ i ∈ J, exp (L*(2*s i)) ≤ Z)
    (ha : ∀ p ∈ M, N ≤ 4*(shared D p).card) :
    ∃ g, Placed (shared D) M g ∧ ∀ a, cost (joint w) M g a ≤ 3*d := by
  have h₀ : (0:ℝ) < N := by exact_mod_cast (show 0 < N by have := m.order; omega)
  have ht (p : I × I) (h : p ∈ M) : (M.card:ℝ)+(N:ℝ)/100 ≤ (shared D p).card := by
    have h₁ : (N:ℝ) ≤ 4*((shared D p).card:ℝ) := by exact_mod_cast ha p h
    have h₂ : 20*(M.card:ℝ) ≤ N := by exact_mod_cast hm
    linarith only [h₁,h₂,h₀]
  obtain ⟨g,hg,hc⟩ := slack (combined hp m.fees he) m.count (by positivity) ht
  have h₁ := combined_allowance (q := N/100) hp m.fees (by positivity)
  exact ⟨g,hg,fun a => (hc a).trans (by linarith only [h₁,m.usual])⟩

def Repeats (J : Finset I) (M : Finset (I × I)) (f : I → C) :=
  ∀ i ∈ J, ∀ j ∈ J, i ≠ j → f i = f j → ∃ p ∈ M, i ∈ ends p ∧ j ∈ ends p

structure Partial (J : Finset I) (M : Finset (I × I)) (D : I → Finset C)
    (w : A → I → C → ℝ) (d : ℝ) (f : I → C) : Prop where
  listed : ∀ i ∈ J, f i ∈ D i
  pairs : Repeats J M f
  paid : ∀ a, cost w J f a ≤ d

variable (hp : Pairs J E) {k : I × I → C} (hg : Placed (shared D) E k)
include hp

omit [Fintype C] [DecidableEq C] in
theorem Pairs.lift (k : I × I → C) : ∃ f : I → C, ∀ p ∈ E, ∀ i ∈ ends p, f i = k p := by
  have h (i : I) : ∃ c, ∀ p ∈ E, i ∈ ends p → c = k p := by
    by_cases hi : i ∈ covered E
    · obtain ⟨p,he,hs⟩ := mem_biUnion.mp hi
      exact ⟨k p,fun e ht h' => congrArg k (hp.unique p he e ht i hs h')⟩
    exact ⟨Classical.arbitrary C,fun p he hs => (hi (mem_biUnion.mpr ⟨p,he,hs⟩)).elim⟩
  choose f hf using h
  exact ⟨f,fun p he i hi => hf i p he hi⟩

include hg
omit [Fintype C] [Fintype A] in
theorem recover (hr : E ⊆ M) (hk : ∀ a, cost (joint w) E k a ≤ d) :
    ∃ f, Partial (covered E) M D w d f ∧ ∀ i ∈ covered E, f i ∈ E.image k := by
  obtain ⟨f,hf⟩ := hp.lift k
  refine ⟨f,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨p,he,hs⟩ := mem_biUnion.mp hi
    rw [hf p he i hs]
    have ha := mem_inter.mp (hg.listed p he)
    rcases in_ends.mp hs with rfl|rfl
    · exact ha.1
    exact ha.2
  · intro i hi j hj _ h
    obtain ⟨p,he,hs⟩ := mem_biUnion.mp hi
    obtain ⟨e,ha,ht⟩ := mem_biUnion.mp hj
    rw [hf p he i hs,hf e ha j ht] at h
    have hh := hg.injective he ha h
    exact ⟨p,hr he,hs,hh.symm ▸ ht⟩
  · intro a
    rw [cost,hp.total]
    apply le_trans _ (hk a)
    apply sum_le_sum
    intro p he
    simp [together,joint,hf p he p.1 (left_end _),hf p he p.2 (right_end _)]
  intro i hi
  obtain ⟨p,he,hs⟩ := mem_biUnion.mp hi
  exact mem_image.mpr ⟨p,he,(hf p he i hs).symm⟩

end
end ListEFL.Prefix
end PrefixShare

section PrefixAssign
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {A I C : Type} [Fintype A] [DecidableEq I] 
    {J S : Finset I} {i j : I} {f : I → C} {T B : Finset C}
    {w : A → I → C → ℝ} {L Z d b q r x y K u : ℝ}
open Real
variable [Fintype C] {s : I → ℝ}
variable [DecidableEq C] {D : I → Finset C}
variable {U V W : Finset I} {g : I → C} {N : ℕ}
variable {M E H : Finset (I × I)} {p e : I × I}
variable [Nonempty C] (m : Kit J D w s L Z K u d N)

omit [Fintype A] [Fintype C] [Nonempty C] in
theorem glue (hf : Partial U M D w x f) (hb : ∀ i ∈ U, f i ∈ B)
    (hg : Batch D w V B y g) (hd : Disjoint U V) :
    Partial (U ∪ V) M D w (x+y) (piece U f g) := by
  have h₁ (i : I) (hi : i ∈ U) : piece U f g i = f i := ite_eq_left hi
  have h₂ (i : I) (hi : i ∈ V) : piece U f g i = g i := ite_eq_right (disjoint_right.mp hd hi)
  have h₃ (i : I) (hi : i ∈ U) (j : I) (hj : j ∈ V) : f i ≠ g j := fun h =>
    (mem_sdiff.mp (hg.fits.listed j hj)).2 (h ▸ hb i hi)
  refine ⟨?_,?_,fun a => by rw [cost_piece hd]; exact add_le_add (hf.paid a) (hg.paid a)⟩
  · intro i hi
    rcases mem_union.mp hi with he|he
    · rw [h₁ i he]; exact hf.listed i he
    rw [h₂ i he]
    exact (mem_sdiff.mp (hg.fits.listed i he)).1
  intro i hi j hj hn h
  rcases mem_union.mp hi with ha|ha <;> rcases mem_union.mp hj with hb'|hb'
  · rw [h₁ i ha,h₁ j hb'] at h; exact hf.pairs i ha j hb' hn h
  · rw [h₁ i ha,h₂ j hb'] at h; exact (h₃ i ha j hb' h).elim
  · rw [h₂ i ha,h₁ j hb'] at h; exact (h₃ j hb' i ha h.symm).elim
  rw [h₂ i ha,h₂ j hb'] at h; exact (hn (hg.fits.injective ha hb' h)).elim

include m

theorem over (hp : Pairs J M) (hm : M.card+N = J.card) (hc : 20*M.card ≤ N)
    (he : ∀ i ∈ J, exp (L*(2*s i)) ≤ Z) :
    ∃ f, Partial J M D w (11*d) f := by
  let E := M.filter fun p => N ≤ 4*(shared D p).card
  have hr : E ⊆ M := filter_subset _ _
  have h₁ := hp.part hr
  have h₂ := card_le_card hr
  obtain ⟨k,hk,hc'⟩ := share m h₁ (by omega) he fun p h => (mem_filter.mp h).2
  obtain ⟨f,hf,hb⟩ := recover h₁ hk hr hc'
  have h₃ := card_sdiff_add_card_eq_card h₁.cover
  rw [h₁.size] at h₃
  have h₄ := card_sdiff_add_card_eq_card hr
  have h₅ := hp.remaining hr (sdiff_subset (t := E)) (disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a)
  have h₆ : (E.image k).card = E.card := card_image_of_injOn hk.injective
  have h₇ (p : I × I) (ha : p ∈ M \ E) : 4*(D p.1 ∩ D p.2).card < N := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
    exact lt_of_not_ge fun h => hb (mem_filter.mpr ⟨ha,h⟩)
  obtain ⟨g,hg⟩ := defer m sdiff_subset h₅ (B := E.image k) (by omega) (by omega) (by omega) h₇
  have ht := glue hf hb hg (disjoint_left.mpr fun _ h ha => (mem_sdiff.mp ha).2 h)
  rw [union_sdiff_of_subset h₁.cover,show 3*d+8*d = 11*d by ring] at ht
  exact ⟨_,ht⟩

theorem assign (hp : Pairs J M) (hm : M.card = J.card - N) (hc : 20*M.card ≤ N)
    (he : ∀ i ∈ J, exp (L*(2*s i)) ≤ Z) (hd : 0 ≤ d) :
    ∃ f, Partial J M D w (11*d) f := by
  rcases le_total N J.card with h|h
  · exact over m hp (by omega) hc he
  obtain ⟨f,hf⟩ := ordinary m (Subset.refl J) (B := ∅) (by simpa using h) (by simp)
  exact ⟨f,fun i hi => (mem_sdiff.mp (hf.fits.listed i hi)).1,
    fun _ hi _ hj hne h => (hne (hf.fits.injective hi hj h)).elim,
    fun a => (hf.paid a).trans (by linarith only [hd])⟩

end
end ListEFL.Prefix
end PrefixAssign

section PrefixMatching
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} [DecidableEq I] {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}

def hit (F : I → Finset (Fin n)) (i j : I) := (F i ∩ F j).Nonempty

structure Separated (F : I → Finset (Fin n)) (J : Finset I)
    (M : Finset (I × I))  : Prop extends Pairs J M where
  apart : ∀ p ∈ M, ¬ hit F p.1 p.2

theorem Separated.more (h : Separated F J M) (hi : i ∈ J \ covered M) (hj : j ∈ J \ covered M)
    (hne : i ≠ j) (hh : ¬ hit F i j) : Separated F J (insert (i,j) M) := by
  obtain ⟨hi,h₁⟩ := mem_sdiff.mp hi
  obtain ⟨hj,h₂⟩ := mem_sdiff.mp hj
  have hu (e : I × I) (he : e ∈ M) (a : I) (ha : a ∈ ends (i,j)) (hb : a ∈ ends e) : False := by
    have ht : a ∈ covered M := mem_biUnion.mpr ⟨e,he,hb⟩
    rcases in_ends.mp ha with rfl|rfl
    · exact h₁ ht
    exact h₂ ht
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|he
    · exact insert_subset hi (singleton_subset_iff.mpr hj)
    exact h.inside p he
  · intro p hp
    rcases mem_insert.mp hp with rfl|he
    · exact hne
    exact h.different p he
  · intro p hp e he a ha hb
    rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp he with rfl|he
    · rfl
    · exact (hu e he a ha hb).elim
    · exact (hu p hp a hb ha).elim
    exact h.unique p hp e he a ha hb
  intro p hp
  rcases mem_insert.mp hp with rfl|he
  · exact hh
  exact h.apart p he

theorem maximal (F : I → Finset (Fin n)) (h₁ : A ⊆ J) (h₂ : B ⊆ J) :
    ∃ M, Separated F J M ∧ M ⊆ A ×ˢ B ∧
      ∀ i ∈ A \ covered M, ∀ j ∈ B \ covered M, i ≠ j → hit F i j := by
  let T := (A ×ˢ B).powerset.filter (Separated F J)
  have he : ∅ ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    ⟨⟨by simp,by simp,by simp⟩,by simp⟩⟩
  obtain ⟨M,hm,ht⟩ := exists_max_image T card ⟨∅,he⟩
  obtain ⟨hs,hg⟩ := mem_filter.mp hm
  refine ⟨M,hg,mem_powerset.mp hs,?_⟩
  intro i hi j hj hne
  by_contra hh
  obtain ⟨hi,h₃⟩ := mem_sdiff.mp hi
  obtain ⟨hj,h₄⟩ := mem_sdiff.mp hj
  have h' := hg.more (mem_sdiff.mpr ⟨h₁ hi,h₃⟩) (mem_sdiff.mpr ⟨h₂ hj,h₄⟩) hne hh
  have hv := ht (insert (i,j) M) (mem_filter.mpr ⟨mem_powerset.mpr
    (insert_subset (mem_product.mpr ⟨hi,hj⟩) (mem_powerset.mp hs)),h'⟩)
  have ha : (i,j) ∉ M := fun h => h₃ (mem_biUnion.mpr ⟨_,h,left_end _⟩)
  rw [card_insert_of_notMem ha] at hv
  omega

theorem trim (h : Separated F J M) (hr : r ≤ M.card) :
    ∃ E, Separated F J E ∧ E.card = r := by
  obtain ⟨E,he,hk⟩ := exists_subset_card_eq hr
  exact ⟨E,⟨h.toPairs.part he,fun p hp => h.apart p (he hp)⟩,hk⟩

structure Block (F : I → Finset (Fin n)) (J A C R : Finset I) (k r : ℕ) : Prop where
  left : C ⊆ A
  right : R ⊆ J
  bound : A.card ≤ C.card + 4*r
  size : k < R.card
  meets : ∀ i ∈ C, ∀ j ∈ R, hit F i j
  clique : ∀ i ∈ C, ∀ j ∈ C, hit F i j

theorem block_or_pairs (h : A ⊆ J) (hs : ∀ i ∈ J, (F i).Nonempty) (hr : J.card = k+r) :
    (∃ E, Separated F J E ∧ E.card = r) ∨ ∃ C R, Block F J A C R k r := by
  obtain ⟨M,hm,_,h₁⟩ := maximal F h h
  rcases le_or_gt r M.card with hh|hh
  · exact Or.inl (trim hm hh)
  let S := A \ covered M
  have he (i : I) (hi : i ∈ S) (j : I) (hj : j ∈ S) : hit F i j := by
    by_cases hij : i = j
    · subst j; simpa [hit] using hs i (h (mem_sdiff.mp hi).1)
    exact h₁ i hi j hj hij
  obtain ⟨E,hg,ht,h₂⟩ := maximal F (show S ⊆ J from sdiff_subset.trans h)
    (show J \ S ⊆ J from sdiff_subset)
  rcases le_or_gt r E.card with ha|ha
  · exact Or.inl (trim hg ha)
  have h₃ : A.card ≤ S.card+(covered M).card := card_le_card_sdiff_add_card
  have h₄ : S.card ≤ (S \ covered E).card+(covered E).card := card_le_card_sdiff_add_card
  have h₅ : J.card ≤ (J \ E.image Prod.snd).card+(E.image Prod.snd).card :=
    card_le_card_sdiff_add_card
  have h₆ : (E.image Prod.snd).card ≤ E.card := card_image_le
  rw [hm.toPairs.size] at h₃
  rw [hg.toPairs.size] at h₄
  refine Or.inr ⟨S \ covered E,J \ E.image Prod.snd,sdiff_subset.trans sdiff_subset,
    sdiff_subset,by omega,by omega,?_,fun i hi j hj =>
      he i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1⟩
  intro i hi j hj
  by_cases hj' : j ∈ S
  · exact he i (mem_sdiff.mp hi).1 j hj'
  obtain ⟨hj,hb⟩ := mem_sdiff.mp hj
  apply h₂ i hi j _ (fun h => hj' (h ▸ (mem_sdiff.mp hi).1))
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj,hj'⟩,?_⟩
  intro hc
  obtain ⟨e,ha,hc⟩ := mem_biUnion.mp hc
  rcases in_ends.mp hc with rfl|rfl
  · exact hj' (mem_product.mp (ht ha)).1
  exact hb (mem_image.mpr ⟨e,ha,rfl⟩)

end
end ListEFL.Prefix
end PrefixMatching

section PrefixIncidence
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}

theorem double_count (F : I → Finset (Fin n)) (R : Finset I) (X : Finset (Fin n))
    (z : I → ℕ) :
    (∑ i ∈ R, (X ∩ F i).card*z i) = ∑ v ∈ X, ∑ i ∈ star F R v, z i := by
  simp only [star,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [sum_ite_mem,sum_const,smul_eq_mul]

theorem degree_sum (F : I → Finset (Fin n)) (R : Finset I) (X : Finset (Fin n)) :
    (∑ i ∈ R, (X ∩ F i).card) = ∑ v ∈ X, (star F R v).card := by
  simpa using double_count F R X (fun _ => 1)

theorem cross_bound (hc : CodegreeLE F R t) (hd : Disjoint X Y) :
    (∑ i ∈ R, (X ∩ F i).card*(Y ∩ F i).card) ≤ X.card*(Y.card*t) := by
  rw [double_count,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x hx
  rw [degree_sum,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have he : x ≠ y := fun h => disjoint_left.mp hd hx (h.symm ▸ hy)
  simpa [star,filter_filter] using hc x y he

theorem volume (hc : CodegreeLE F J t) :
    (∑ i ∈ J, (F i).card*((F i).card-1)) ≤ n*(n-1)*t := by
  simpa [Higher.inside] using Higher.internal F univ J hc

theorem combined_cut (hc : CodegreeLE F R t)
    (hh : ∀ i ∈ R, (X ∩ F i).Nonempty) :
    2*(∑ i ∈ R, ((F i).card-1)) ≤ X.card*(t*(n-1)) + X.card*((n-X.card)*t) := by
  have h₁ : (∑ i ∈ R, (X ∩ F i).card*((F i).card-1)) ≤ X.card*(t*(n-1)) := by
    rw [double_count,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun v _ => hc.star_capacity v
  have h₂ := cross_bound hc (show Disjoint X Xᶜ from disjoint_compl_right)
  rw [card_compl,Fintype.card_fin] at h₂
  apply le_trans _ (Nat.add_le_add h₁ h₂)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have ha := card_pos.mpr (hh i hi)
  have hb : (X ∩ F i).card + (Xᶜ ∩ F i).card = (F i).card := by
    rw [inter_comm,inter_comm Xᶜ,← sdiff_eq_inter_compl,add_comm,card_sdiff_add_card_inter]
  by_cases he : (X ∩ F i).card = 1
  · rw [he,one_mul,one_mul]; omega
  apply le_trans _ (Nat.le_add_right _ _)
  exact Nat.mul_le_mul_right _ (by omega)

theorem both_bound (hc : CodegreeLE F R t)
    (ha : ∀ i ∈ R, (X ∩ F i).Nonempty) (hb : ∀ i ∈ R, (Y ∩ F i).Nonempty) :
    R.card ≤ (X \ Y).card*((Y \ X).card*t) + ∑ v ∈ X ∩ Y, (star F R v).card := by
  have hd : Disjoint (X \ Y) (Y \ X) := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  rw [← degree_sum]
  apply le_trans _ (Nat.add_le_add_right (cross_bound hc hd) _)
  rw [← sum_add_distrib,show R.card = ∑ _i ∈ R, (1:ℕ) by simp]
  apply sum_le_sum
  intro i hi
  obtain ⟨x,hx⟩ := ha i hi
  obtain ⟨y,hy⟩ := hb i hi
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hy
  by_cases he : x ∈ Y
  · exact (card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨h₁,he⟩,h₂⟩⟩).trans_le (Nat.le_add_left _ _)
  by_cases hf : y ∈ X
  · exact (card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_inter.mpr ⟨hf,h₃⟩,h₄⟩⟩).trans_le (Nat.le_add_left _ _)
  exact (Nat.mul_pos (card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_sdiff.mpr ⟨h₁,he⟩,h₂⟩⟩)
    (card_pos.mpr ⟨y,mem_inter.mpr ⟨mem_sdiff.mpr ⟨h₃,hf⟩,h₄⟩⟩)).trans_le (Nat.le_add_right _ _)

end
end ListEFL.Prefix
end PrefixIncidence
