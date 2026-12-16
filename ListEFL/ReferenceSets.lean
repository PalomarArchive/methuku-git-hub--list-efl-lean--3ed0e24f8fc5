module

public import ListEFL.StructuralAlternative
public import ListEFL.HigherEdges
public import ListEFL.StarClassification
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section HoldStars
namespace ListEFL.Hold
open Finset
noncomputable section
variable {A V : Type} [Fintype A] [DecidableEq V] (S B : Finset V)
    (f : A → V → ℕ) {b K e : ℕ}
variable {I C : Type} [Fintype C] [DecidableEq C] [Fintype V]
  (H : A → Finset I) (L : A → I → Finset C) (R : V → Finset C)
  (G : Finset C) (v : A → I → V) {o t M d : ℕ}

variable (J K' : Finset I) (U P : I → Finset C) {q r : ℕ}

def Recovered (M q r : ℕ) : Prop := ∃ Z : Finset C,
  Disjoint Z G ∧ G.card + 2*Z.card ≤ M ∧ M ≤ G.card + 2*Z.card+2*r+1 ∧
  (∀ c ∈ Z, q ≤ (K'.filter fun i => c ∈ U i).card) ∧ cost J U P G Z ≤ 17*r*M

def Cheap (M q r : ℕ) : Prop :=
  ∀ (F : ↥K' → Finset C) (h : ↥K' → ℕ) (k : ℕ) (z : ℝ),
    Stars.Room F h q M k z → Stars.overhead _ h q k z ≤ (q:ℝ)*r →
    ∃ f : ↥K' ↪ C, (∀ i : ↥K', f i ∈ U i \ F i) ∧
      (∑ i, Stars.weight G (fun j : ↥K' => P j) i (f i)) + M + r < 2*K'.card

omit [Fintype C] in
theorem count_subtype (c : C) : (univ.filter fun i : ↥K' => c ∈ U i).card =
    (K'.filter fun i => c ∈ U i).card := by
  have hh := sum_coe_sort K' (fun i => if c ∈ U i then 1 else 0)
  simpa using hh

omit [Fintype C] in
theorem cost_subtype (Z : Finset C) :
    (∑ i : ↥K', distance (U i) (G ∪ Z ∪ P i)) = cost K' U P G Z :=
  sum_coe_sort K' (err U P G Z)

theorem split_star (hl : ∀ i ∈ K', (U i).card = M) (hs : ∀ i ∈ K', G.card+2*(P i).card ≤ M)
    (hg : G.card+4*q ≤ M) (hr : M+G.card+4*r+2*q < 2*K'.card)
    (ha : 3*q+2*r ≤ K'.card) (hq : 0 < q) (hm : K'.card+q < M)
    (he : 4*((12*r+1)*M+e) ≤ 51*r*M)
    (ht : ∀ Z, Disjoint Z G → Z.card ≤ M → 3*cost J U P G Z ≤ 4*(cost K' U P G Z+e)) :
    Recovered G J K' U P M q r ∨ Cheap G K' U P M q r := by
  classical
  have hd : Stars.Data (fun i : ↥K' => U i) G (fun i => P i) M q r := by
    refine ⟨fun i => hl i i.2,fun i => hs i i.2,hg,?_,?_,hq,?_⟩ <;>
      rwa [Fintype.card_coe]
  rcases Stars.classified_injection _ _ _ hd with ⟨Z,hz,h₁,h₂,h₃,h₄⟩|hc
  · left
    refine ⟨Z,hz,h₁,h₂,fun c hc => ?_,?_⟩
    · rw [← count_subtype K' U c]; exact h₃ c hc
    · rw [cost_subtype G K' U P Z] at h₄
      linarith only [he,h₄,ht Z hz (by omega)]
  right
  intro F h k z hd' hb
  obtain ⟨f,hf,he'⟩ := hc F h k z hd'
  refine ⟨f,hf,?_⟩
  rw [Fintype.card_coe] at he'
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hh : (∑ i, (Stars.weight G (fun j : ↥K' => P j) i (f i):ℝ)) + M + r <
      2*(K'.card:ℝ) := by
    apply lt_of_mul_lt_mul_left _ hq'.le
    linarith only [he',hb]
  exact_mod_cast hh

end
end ListEFL.Hold
end HoldStars

section CrossCost
namespace ListEFL.Cross
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [DecidableEq V]
  [DecidableEq A] (J : Finset I) (L P : I → Finset C) (G : Finset C)
  (F : I → Finset C) (w : I → C → ℕ) {t M k q r b d e : ℕ} {z : ℝ}

omit [DecidableEq I] [Fintype C] in
theorem convert_cost [Nonempty C] (f : ↥J ↪ C)
    (hl : ∀ i : ↥J, f i ∈ L i \ F i)
    (hw : ∀ i ∈ J, ∀ c ∉ F i, w i c ≤ Stars.weight G P i c) :
    ∃ g : I → C, Set.InjOn g J ∧ (∀ i ∈ J, g i ∈ L i ∧ g i ∉ F i) ∧
      (∑ i ∈ J, w i (g i)) ≤ ∑ i : ↥J, Stars.weight G (fun j : ↥J => P j) i (f i) := by
  classical
  let g (i : I) := if hi : i ∈ J then f ⟨i,hi⟩ else Classical.choice ‹Nonempty C›
  have hg (i : ↥J) : g i = f i := dite_eq_left i.2
  have ha (i) (hi : i ∈ J) : g i ∈ L i ∧ g i ∉ F i := by
    rw [show g i = f ⟨i,hi⟩ from hg ⟨i,hi⟩]
    exact mem_sdiff.mp (hl ⟨i,hi⟩)
  refine ⟨g,?_,ha,?_⟩
  · intro i hi j hj hij
    exact congrArg Subtype.val (f.injective
      ((hg ⟨i,hi⟩).symm.trans (hij.trans (hg ⟨j,hj⟩))))
  · rw [← sum_coe_sort J (fun i => w i (g i))]
    refine sum_le_sum fun i _ => ?_
    have hh := hw i i.2 _ (ha i i.2).2
    rw [hg i] at hh ⊢
    exact hh

theorem ordinary [Nonempty C]
    (hl : ∀ i ∈ J, (L i).card = M)
    (hs : ∀ i ∈ J, G.card + 2*(P i).card ≤ M)
    (hw : ∀ i ∈ J, ∀ c ∉ F i, w i c ≤ Stars.weight G P i c)
    (hf : ∀ i ∈ J, (F i).card ≤ k)
    (hr : J.card + k + 1 < M)
    (hc : J.card + 2*k + 2 ≤ M+e) :
    ∃ g : I → C, Set.InjOn g J ∧ (∀ i ∈ J, g i ∈ L i ∧ g i ∉ F i) ∧
      (∑ i ∈ J, w i (g i)) ≤ J.card + e := by
  let U (i : ↥J) := L i \ F i
  let D (i : ↥J) := P i
  have hm : Fintype.card ↥J+1 < M-k := by rw [Fintype.card_coe]; omega
  have hu (i : ↥J) : M-k ≤ (U i).card :=
    (show M-k ≤ (L i).card - (F i).card by have := hl i i.2; have := hf i i.2; omega).trans (le_card_sdiff _ _)
  obtain ⟨X,hX,hv⟩ := Stars.star_cost U (Stars.weight G D) (by decide : 0 < 1) hm
    hu (fun i c _ => Stars.weight_small G D i c)
    (fun i => (Stars.weight_total U G D i).trans (hs i i.2))
  obtain ⟨f,ha,hf'⟩ := Stars.integral_min U (Stars.weight G D) X hX
  obtain ⟨g,hg,hg',hc'⟩ := convert_cost J L P G F w f ha hw
  refine ⟨g,hg,hg',hc'.trans ?_⟩
  have hh : (∑ i : ↥J, (Stars.weight G D i (f i):ℝ)) ≤ (J.card:ℝ)+e := by
    refine hf'.trans (hv.trans (max_le ?_ ?_)) <;>
      rw [Fintype.card_coe] <;> push_cast [Nat.cast_sub (show k ≤ M by omega)] <;>
      linarith [show (J.card:ℝ)+2*k+2 ≤ M+(e:ℝ) by exact_mod_cast hc, Nat.cast_nonneg (α := ℝ) e]
  exact_mod_cast hh

structure Fit (m M q k r : ℕ) (z : ℝ) : Prop where
  pos : 0 < q
  small : 2*k ≤ q
  lo : 0 ≤ z
  hi : z ≤ 1
  slack : (M:ℝ)*k ≤ z*q*((M:ℝ)-m)
  loss : 2*z*m*q+2*m*(k:ℝ) ≤ (q:ℝ)*r

omit [DecidableEq I] [Fintype C] in
theorem light [Nonempty C] (hp : Hold.Cheap G J L P M q r)
    (hw : ∀ i ∈ J, ∀ c ∉ F i, w i c ≤ Stars.weight G P i c)
    (hf : ∀ i ∈ J, (F i).card ≤ k)
    (hb : Fit J.card M q k r z) :
    ∃ g : I → C, Set.InjOn g J ∧ (∀ i ∈ J, g i ∈ L i ∧ g i ∉ F i) ∧
      (∑ i ∈ J, w i (g i)) + M + r < 2*J.card := by
  have hr : Stars.Room (fun i : ↥J => F i) (fun _ => 0) q M k z := by
    refine ⟨⟨hb.pos,by have := hb.small; have := hb.pos; omega,
      fun i => by simpa using hf i i.2,fun _ => by simpa using hb.small⟩,hb.lo,hb.hi,?_⟩
    simp only [Nat.cast_zero,sum_const_zero,mul_zero,add_zero,Fintype.card_coe]
    linarith only [mul_le_mul_of_nonneg_left hb.slack (Nat.cast_nonneg (α := ℝ) q)]
  have hc : Stars.overhead ↥J (fun _ => 0) q k z ≤ (q:ℝ)*r := by
    simp only [Stars.overhead,Nat.cast_zero,sum_const_zero,Fintype.card_coe,add_zero]
    linarith only [hb.loss]
  obtain ⟨f,ha,hf'⟩ := hp _ _ _ _ hr hc
  obtain ⟨g,hg,hg',hc'⟩ := convert_cost J L P G F w f ha hw
  exact ⟨g,hg,hg',by omega⟩

end
end ListEFL.Cross
end CrossCost

section CrossPlace
namespace ListEFL.Cross
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [DecidableEq V]
  [DecidableEq A] (J : Finset I) (L P : I → Finset C) (G : Finset C)
  (F : I → Finset C) (w : I → C → ℕ) {t M k q r b d e : ℕ} {z : ℝ}

variable (X Y : Finset A) (K : A → Finset I) (v : A → I → V) (B : Finset V)
  (Z : A → Finset C) (T D R : V → Finset C) (f g : A → I → C)
  (W : V → C → ℕ) {l u a s : ℕ}

def cost (x : A) := ∑ i ∈ K x, W (v x i) (f x i)

structure Placed : Prop where
  one : ∀ x ∈ X, Set.InjOn (f x) (K x)
  listed : ∀ x ∈ X, ∀ i ∈ K x, f x i ∈ L i ∧ f x i ∉ Z x ∧ f x i ∉ T (v x i)
  joint : Held.Compatible X K v f

def Bounded (t : ℕ) := ∀ x ∈ X, ∀ y, ((K x).filter fun i => v x i = y).card ≤ t

def Dominate := ∀ y, ∀ c ∉ D y, W y c ≤ if c ∈ G then 1 else if c ∈ R y then 2 else 0

omit [DecidableEq I] [Fintype C] in
theorem series [Nonempty C] (ok : A → (I → C) → Prop)
    (ht : Bounded X K v t) (hc : ∀ y, (T y).card + (D y).card + X.card*t ≤ u)
    (step : ∀ x ∈ X, ∀ F : I → Finset C,
      (∀ i ∈ K x, (F i).card ≤ (Z x).card + u) →
      (∀ i ∈ K x, D (v x i) ⊆ F i) →
      ∃ g, Set.InjOn g (K x) ∧ (∀ i ∈ K x, g i ∈ L i ∧ g i ∉ F i) ∧ ok x g) :
    ∃ f, Placed L X K v Z T f ∧ ∀ x ∈ X, ok x (f x) := by
  let good (x : A) (J : Finset I) (g : I → C) := J = K x ∧ Set.InjOn g J ∧
    (∀ i ∈ J, g i ∈ L i ∧ g i ∉ Z x ∧ g i ∉ T (v x i)) ∧ ok x g
  have h₀ : ∃ S f, (∀ x ∈ X, good x (S x) (f x)) ∧ Held.Compatible X S v f := by
    apply Held.greedy X v good (fun _ => 0)
    intro x hx Y hy _ _ S f hf
    let P := Held.previous Y S v f
    have hb (y) : (P y).card ≤ X.card*t := by
      refine (Held.previous_size Y S v f ?_ y).trans (Nat.mul_le_mul_right t (card_le_card hy))
      intro x hx z
      rw [(hf x hx).1]
      exact ht x (hy hx) z
    let E y := T y ∪ D y ∪ P y
    let F i := Z x ∪ E (v x i)
    have he (y) : (E y).card ≤ u :=
      (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) (hb y)).trans (hc y))
    have hs (i) : D (v x i) ⊆ F i := by
      intro c h
      exact mem_union_right _ (mem_union_left _ (mem_union_right _ h))
    obtain ⟨g,hg,hg',hok⟩ := step x hx F
      (fun i _ => (card_union_le _ _).trans (Nat.add_le_add_left (he _) _)) (fun i _ => hs i)
    exact ⟨K x,g,⟨rfl,hg,fun i hi => ⟨(hg' i hi).1,
      fun h => (hg' i hi).2 (mem_union_left _ h),
      fun h => (hg' i hi).2 (mem_union_right _ (mem_union_left _ (mem_union_left _ h)))⟩,hok⟩,
      fun i hi h => (hg' i hi).2 (mem_union_right _ (mem_union_right _ h))⟩
  obtain ⟨S,f,hf,hg⟩ := h₀
  have hh (x) (hx : x ∈ X) : good x (K x) (f x) := (hf x hx).1 ▸ hf x hx
  refine ⟨f,⟨fun x hx => (hh x hx).2.1,fun x hx => (hh x hx).2.2.1,?_⟩,
    fun x hx => (hh x hx).2.2.2⟩
  intro x hx y hy hxy
  rw [← (hf x hx).1,← (hf y hy).1]
  exact hg x hx y hy hxy

end
end ListEFL.Cross
end CrossPlace

section CrossSeries
namespace ListEFL.Cross
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [DecidableEq V]
  [DecidableEq A] (J : Finset I) (L P : I → Finset C) (G : Finset C)
  (F : I → Finset C) (w : I → C → ℕ) {t M k q r b d e : ℕ} {z : ℝ}

variable (X Y : Finset A) (K : A → Finset I) (v : A → I → V) (B : Finset V)
  (Z : A → Finset C) (T D R : V → Finset C) (f g : A → I → C)
  (W : V → C → ℕ) {l u a s : ℕ}

theorem ordinary_stars [Nonempty C] (ht : Bounded X K v t)
    (hc : ∀ y, (T y).card + (D y).card + X.card*t ≤ u)
    (hl : ∀ x ∈ X, ∀ i ∈ K x, (L i).card = M)
    (hs : ∀ y, G.card + 2*(R y).card ≤ M)
    (hw : Dominate G D R W)
    (hr : ∀ x ∈ X, (K x).card + ((Z x).card + u) + 1 < M)
    (hb : ∀ x ∈ X, (K x).card + 2*((Z x).card+u) + 2 ≤ M+e) :
    ∃ f, Placed L X K v Z T f ∧ ∀ x ∈ X, cost K v f W x ≤ (K x).card + e := by
  apply series L X K v Z T D
    (fun x g => (∑ i ∈ K x, W (v x i) (g i)) ≤ (K x).card + e) ht hc
  intro x hx F hf hd
  exact ordinary (K x) L (fun i => R (v x i)) G F (fun i => W (v x i)) (hl x hx)
    (fun i _ => hs _) (fun i hi c hn => hw _ c (fun h => hn (hd i hi h))) hf (hr x hx) (hb x hx)

omit [DecidableEq I] [Fintype C] in
theorem light_stars [Nonempty C] (ht : Bounded X K v t)
    (hc : ∀ y, (T y).card + (D y).card + X.card*t ≤ u)
    (hp : ∀ x ∈ X, Hold.Cheap G (K x) L (fun i => R (v x i)) M q r)
    (hw : Dominate G D R W)
    (hf : ∀ x ∈ X, Fit (K x).card M q ((Z x).card+u) r z) :
    ∃ f, Placed L X K v Z T f ∧ ∀ x ∈ X, cost K v f W x + M + r < 2*(K x).card := by
  apply series L X K v Z T D
    (fun x g => (∑ i ∈ K x, W (v x i) (g i)) + M + r < 2*(K x).card) ht hc
  intro x hx F ha hd
  exact light (K x) L (fun i => R (v x i)) G F (fun i => W (v x i)) (hp x hx)
    (fun i hi c hn => hw _ c (fun h => hn (hd i hi h))) ha (hf x hx)

def fixed (x : A) := Hold.held B (K x) (v x)
def free (x : A) := Hold.rest B (K x) (v x)
def added (x : A) := Z x ∪ (K x).image (f x)

omit [DecidableEq A] [DecidableEq I] [Fintype C] in
theorem count_parts (x : A) :
    (free K v B x).card + (fixed K v B x).card = (K x).card := by
  rw [add_comm]; exact card_filter_add_card_filter_not _

omit [DecidableEq A] [DecidableEq I] [Fintype C] in
theorem add_room (x : A) (h : (Z x).card + (K x).card ≤ M) :
    (added (free K v B) Z f x).card + (fixed K v B x).card ≤ M := by
  have hh : (added (free K v B) Z f x).card ≤ (Z x).card + (free K v B x).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have := count_parts K v B x
  omega

end
end ListEFL.Cross
end CrossSeries

section CrossSplice
namespace ListEFL.Cross
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [DecidableEq V]
  [DecidableEq A] (J : Finset I) (L P : I → Finset C) (G : Finset C)
  (F : I → Finset C) (w : I → C → ℕ) {t M k q r b d e : ℕ} {z : ℝ}

variable (X Y : Finset A) (K : A → Finset I) (v : A → I → V) (B : Finset V)
  (Z : A → Finset C) (T D R : V → Finset C) (f g : A → I → C)
  (W : V → C → ℕ) {l u a s : ℕ}

def splice (x : A) (i : I) := if v x i ∈ B then g x i else f x i

omit [DecidableEq I] [Fintype C] [DecidableEq A] in
theorem splice_ok (hf : Placed L X (free K v B) v Z T f)
    (hg : Placed L X (fixed K v B) v (added (free K v B) Z f) T g) :
    Placed L X K v Z T (splice v B f g) := by
  have hne (x) (hx : x ∈ X) (i) (hi : i ∈ fixed K v B x) (j) (hj : j ∈ free K v B x) :
      g x i ≠ f x j := fun he => (hg.listed x hx i hi).2.1
        (mem_union_right _ (mem_image.mpr ⟨j,hj,he.symm⟩))
  refine ⟨?_,?_,?_⟩
  · intro x hx i hi j hj he
    unfold splice at he
    split at he <;> split at he
    · exact hg.one x hx (mem_filter.mpr ⟨hi,by assumption⟩)
        (mem_filter.mpr ⟨hj,by assumption⟩) he
    · exact (hne x hx i (mem_filter.mpr ⟨hi,by assumption⟩)
        j (mem_filter.mpr ⟨hj,by assumption⟩) he).elim
    · exact (hne x hx j (mem_filter.mpr ⟨hj,by assumption⟩)
        i (mem_filter.mpr ⟨hi,by assumption⟩) he.symm).elim
    · exact hf.one x hx (mem_filter.mpr ⟨hi,by assumption⟩)
        (mem_filter.mpr ⟨hj,by assumption⟩) he
  · intro x hx i hi
    unfold splice
    split
    next hb =>
      obtain ⟨ha,hb',hc⟩ := hg.listed x hx i (mem_filter.mpr ⟨hi,hb⟩)
      exact ⟨ha,fun h => hb' (mem_union_left _ h),hc⟩
    next hb => exact hf.listed x hx i (mem_filter.mpr ⟨hi,hb⟩)
  · intro x hx y hy hxy i hi j hj hv
    simp only [splice,hv]
    split
    next hb =>
      exact hg.joint x hx y hy hxy i (mem_filter.mpr ⟨hi,hv.symm ▸ hb⟩)
        j (mem_filter.mpr ⟨hj,hb⟩) hv
    next hb =>
      exact hf.joint x hx y hy hxy i (mem_filter.mpr ⟨hi,hv.symm ▸ hb⟩)
        j (mem_filter.mpr ⟨hj,hb⟩) hv

omit [DecidableEq I] [Fintype C] [DecidableEq A] [DecidableEq C] in
theorem splice_cost (hw : ∀ y c, W y c ≤ 2) (x : A) :
    cost K v (splice v B f g) W x ≤ cost (free K v B) v f W x + 2*(fixed K v B x).card := by
  unfold cost
  rw [← sum_filter_add_sum_filter_not (K x) (fun i => v x i ∈ B),add_comm]
  refine Nat.add_le_add (le_of_eq (sum_congr rfl ?_)) ?_
  · intro i hi
    rw [splice,ite_eq_right (mem_filter.mp hi).2]
  · have hh := sum_le_sum (s := fixed K v B x) fun i _ => hw (v x i) (splice v B f g x i)
    rwa [sum_const,smul_eq_mul,mul_comm] at hh

def Finish (M : ℕ) := ∀ U : A → Finset C,
    (∀ x ∈ X, (U x).card + (fixed K v B x).card ≤ M) →
    ∃ g, Placed L X (fixed K v B) v U T g

omit [DecidableEq I] [Fintype C] in
theorem complete_light [Nonempty C] (ht : Bounded Y K v t)
    (hc : ∀ y, (T y).card + (D y).card + Y.card*t ≤ u)
    (hp : ∀ x ∈ Y, Hold.Cheap G (free K v B x) L (fun i => R (v x i)) M q r)
    (hw : Dominate G D R W) (hw' : ∀ y c, W y c ≤ 2)
    (hf : ∀ x ∈ Y, Fit (free K v B x).card M q ((Z x).card+u) r z)
    (hz : ∀ x ∈ Y, (Z x).card + (K x).card ≤ M)
    (ha : Finish L Y K v B T M) :
    ∃ f, Placed L Y K v Z T f ∧ ∀ x ∈ Y, cost K v f W x + M + r < 2*(K x).card := by
  have ht' : Bounded Y (free K v B) v t :=
    fun x hx y => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (ht x hx y)
  obtain ⟨f,hf',he⟩ := light_stars L G Y (free K v B) v Z T D R W ht' hc hp hw hf
  obtain ⟨g,hg⟩ := ha (added (free K v B) Z f) (fun x hx => add_room K v B Z f x (hz x hx))
  refine ⟨_,splice_ok L Y K v B Z T f g hf' hg,fun x hx => ?_⟩
  have := splice_cost K v B f g W hw' x
  have := he x hx
  have := count_parts K v B x
  omega

end
end ListEFL.Cross
end CrossSplice

section CrossTogether
namespace ListEFL.Cross
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [DecidableEq V]
  [DecidableEq A] (J : Finset I) (L P : I → Finset C) (G : Finset C)
  (F : I → Finset C) (w : I → C → ℕ) {t M k q r b d e : ℕ} {z : ℝ}

variable (X Y : Finset A) (K : A → Finset I) (v : A → I → V) (B : Finset V)
  (Z : A → Finset C) (T D R : V → Finset C) (f g : A → I → C)
  (W : V → C → ℕ) {l u a s : ℕ}

def later (y : V) := T y ∪ Held.previous Y K v f y
def merge (x : A) := if x ∈ Y then f x else g x

omit [DecidableEq I] [Fintype C] in
theorem merged (hf : Placed L Y K v Z T f)
    (hg : Placed L (X \ Y) K v Z (later Y K v T f) g) :
    Placed L X K v Z T (merge Y f g) := by
  have hne (x) (hx : x ∈ Y) (y) (hy : y ∈ X \ Y) (i) (hi : i ∈ K x) (j) (hj : j ∈ K y)
      (hv : v x i = v y j) : f x i ≠ g y j := by
    intro he
    exact (hg.listed y hy j hj).2.2 (mem_union_right _ ((Held.mem_previous Y K v f).mpr
      ⟨x,hx,i,hi,hv,he⟩))
  refine ⟨?_,?_,?_⟩
  · intro x hx
    unfold merge
    split
    next hy => exact hf.one x hy
    next hy => exact hg.one x (mem_sdiff.mpr ⟨hx,hy⟩)
  · intro x hx i hi
    unfold merge
    split
    next hy => exact hf.listed x hy i hi
    next hy =>
      obtain ⟨hl,hz,ht⟩ := hg.listed x (mem_sdiff.mpr ⟨hx,hy⟩) i hi
      exact ⟨hl,hz,fun h => ht (mem_union_left _ h)⟩
  · intro x hx y hy hxy i hi j hj hv
    unfold merge
    split <;> split
    next h₁ h₂ => exact hf.joint x h₁ y h₂ hxy i hi j hj hv
    next h₁ h₂ => exact hne x h₁ y (mem_sdiff.mpr ⟨hy,h₂⟩) i hi j hj hv
    next h₁ h₂ => exact (hne y h₂ x (mem_sdiff.mpr ⟨hx,h₁⟩) j hj i hi hv.symm).symm
    next h₁ h₂ =>
      exact hg.joint x (mem_sdiff.mpr ⟨hx,h₁⟩) y (mem_sdiff.mpr ⟨hy,h₂⟩) hxy i hi j hj hv

structure Plan (M t u q r e : ℕ) (z : ℝ) : Prop where
  sub : Y ⊆ X
  pair : Bounded X K v t
  receiver : ∀ y, (T y).card + (D y).card + X.card*t ≤ u
  length : ∀ x ∈ X, ∀ i ∈ K x, (L i).card = M
  size : ∀ y, G.card + 2*(R y).card ≤ M
  rate : Dominate G D R W
  cap : ∀ y c, W y c ≤ 2
  classification : ∀ x ∈ Y, Hold.Cheap G (free K v B x) L (fun i => R (v x i)) M q r
  fit : ∀ x ∈ Y, Fit (free K v B x).card M q ((Z x).card+u) r z
  room : ∀ x ∈ Y, (Z x).card + (K x).card ≤ M
  spare : ∀ x ∈ X \ Y, (K x).card + ((Z x).card+u) + 1 < M
  cost : ∀ x ∈ X \ Y, (K x).card + 2*((Z x).card+u) + 2 ≤ M+e

theorem together [Nonempty C] (p : Plan L G X Y K v B Z T D R W M t u q r e z)
    (ha : Finish L Y K v B T M) :
    ∃ f, Placed L X K v Z T f ∧ (∀ x ∈ Y, cost K v f W x + M + r < 2*(K x).card) ∧
      (∀ x ∈ X \ Y, cost K v f W x ≤ (K x).card+e) := by
  have ht : Bounded Y K v t := fun x hx => p.pair x (p.sub hx)
  have hv : ∀ y, (T y).card + (D y).card + Y.card*t ≤ u := fun y =>
    (Nat.add_le_add_left (Nat.mul_le_mul_right t (card_le_card p.sub)) _).trans (p.receiver y)
  obtain ⟨f,hf,hf'⟩ := complete_light L G Y K v B Z T D R W ht hv
    p.classification p.rate p.cap p.fit p.room ha
  have hl (y) : (later Y K v T f y).card + (D y).card + (X \ Y).card*t ≤ u := by
    have hb : (later Y K v T f y).card ≤ (T y).card + Y.card*t :=
      (card_union_le _ _).trans (Nat.add_le_add_left (Held.previous_size Y K v f ht y) _)
    have hc := congrArg (· * t) (card_sdiff_add_card_eq_card p.sub)
    simp only [add_mul] at hc
    have := p.receiver y
    omega
  obtain ⟨g,hg,hg'⟩ := ordinary_stars L G (X \ Y) K v Z (later Y K v T f) D R W
    (t := t) (fun x hx => p.pair x (mem_sdiff.mp hx).1) hl
    (fun x hx => p.length x (mem_sdiff.mp hx).1) p.size p.rate p.spare p.cost
  refine ⟨_,merged L X Y K v Z T f g hf hg,?_,?_⟩
  · intro x hx; simpa [cost,merge,hx] using hf' x hx
  · intro x hx; simpa [cost,merge,(mem_sdiff.mp hx).2] using hg' x hx

end
end ListEFL.Cross
end CrossTogether

section RefMean
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}

variable (y : Fin n → ℝ)

def load (x : Fin n) := ∑ z ∈ univ.erase x, |y x + y z|

theorem row_identity (x : Fin n) :
    (∑ z ∈ univ.erase x, (y x + y z)) = ((n:ℝ)-2)*y x + ∑ z, y z := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos x)
  have he := sum_erase_add univ y (mem_univ x)
  rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one]
  linarith

theorem accounting :
    ((2*(n:ℝ)-2)*|∑ z, y z|) ≤ ∑ x, load y x := by
  have h := sum_le_sum (s := univ) fun x _ =>
    abs_sum_le_sum_abs (fun z => y x + y z) (univ.erase x)
  have hr := (abs_sum_le_sum_abs _ _).trans h
  simp_rw [row_identity] at hr
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    show ((n:ℝ)-2)*(∑ z, y z) + n*(∑ z, y z) = (2*(n:ℝ)-2)*(∑ z, y z) by ring,
    abs_mul] at hr
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans hr

theorem local_bound (x : Fin n) :
    ((n:ℝ)-2)*|y x| ≤ load y x + |∑ z, y z| := by
  have h := abs_sum_le_sum_abs (fun z => y x + y z) (univ.erase x)
  rw [row_identity] at h
  have he := abs_sub_le (((n:ℝ)-2)*y x + ∑ z, y z) 0 (∑ z, y z)
  rw [add_sub_cancel_right,abs_mul,sub_zero,zero_sub,abs_neg] at he
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans
    (he.trans (add_le_add_left h _))

/-- Estimate all private sizes directly from the off-diagonal pair sums. -/
theorem total_bound (hn : 4 ≤ n) :
    n*(∑ x, |y x|) ≤ 4*(∑ x, load y x) := by
  have h := sum_le_sum (s := univ) fun x _ => local_bound y x
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have ht := mul_le_mul_of_nonneg_right
    (show (n:ℝ) ≤ 2*n-2 by linarith) (abs_nonneg (∑ z, y z))
  have hs := mul_le_mul_of_nonneg_right hn'
    (sum_nonneg (s := univ) fun x _ => abs_nonneg (y x))
  linarith only [h,ht,hs,accounting y]

end
end ListEFL.Reference
end RefMean

section RefPair
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)

def imbalance (x : Fin n) : ℝ := (G.card:ℝ) + 2*(U x).card - (t*n:ℕ)

def discrepancy (x y : Fin n) (B : Finset P.Colour) : ℝ :=
  (distance B (G ∪ U x ∪ U y):ℝ) + (U x ∩ U y).card

theorem union_card (hd : ∀ x, Disjoint G (U x)) (x y : Fin n) :
    (G ∪ U x ∪ U y).card + (U x ∩ U y).card = G.card + (U x).card + (U y).card := by
  have h : G ∪ U x ∪ U y = G ∪ (U x ∪ U y) := union_assoc _ _ _
  rw [h,card_union_of_disjoint (disjoint_union_right.mpr ⟨hd x,hd y⟩)]
  have := card_union_add_card_inter (U x) (U y)
  omega

theorem discrepancy_lower (hd : ∀ x, Disjoint G (U x)) (x y : Fin n)
    (B : Finset P.Colour) (hb : B.card ≤ t*n) :
    |imbalance P G U x + imbalance P G U y| ≤
      2*(discrepancy P G U x y B + (((t*n:ℕ):ℝ)-B.card)) := by
  let T := G ∪ U x ∪ U y
  have hc : (T.card:ℝ)+(U x ∩ U y).card = (G.card:ℝ)+(U x).card+((U y).card:ℝ) := by
    exact_mod_cast union_card P G U hd x y
  have hl : (T.card:ℝ) ≤ B.card + (distance B T:ℝ) := by
    exact_mod_cast (show T.card ≤ B.card + distance B T by
      unfold distance
      have := le_card_sdiff B T
      omega)
  have hu : (B.card:ℝ) ≤ T.card + (distance B T:ℝ) := by
    exact_mod_cast (show B.card ≤ T.card + distance B T by
      unfold distance
      have := le_card_sdiff T B
      omega)
  have hh : (B.card:ℝ) ≤ (t*n:ℕ) := by exact_mod_cast hb
  unfold imbalance discrepancy
  change (T.card:ℝ)+(U x ∩ U y).card =
    (G.card:ℝ)+(U x).card+((U y).card:ℝ) at hc
  unfold T at *
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (U x ∩ U y).card]

theorem missing_mass (x y : Fin n) :
    (∑ j, (((t*n:ℕ):ℝ)-(P.position x y j).card)) =
      ((t-(P.pairRows x y).card:ℕ):ℝ)*(t*n:ℕ) := by
  have h := P.sum_position x y (fun B => ((t*n:ℕ):ℝ) - B.card)
  simpa [P.exactLists,nsmul_eq_mul] using h

theorem pair (hd : ∀ x, Disjoint G (U x)) (x y : Fin n) :
    t*|imbalance P G U x+imbalance P G U y| ≤
      2*((∑ j, discrepancy P G U x y (P.position x y j)) +
        ((t-(P.pairRows x y).card:ℕ):ℝ)*(t*n:ℕ)) := by
  have hb (j : Fin t) : (P.position x y j).card ≤ t*n := by
    rcases P.position_size x y j with h|h
    · exact h.le
    · simp [h]
  have hh := sum_le_sum (s := univ) fun j _ => discrepancy_lower P G U hd x y _ (hb j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_add_distrib,
    missing_mass] at hh
  exact hh

end
end ListEFL.Reference
end RefPair

section RefGlobal
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)

def error (x : Fin n) : ℝ :=
  ∑ y ∈ univ.erase x, ∑ j, discrepancy P G U x y (P.position x y j)

theorem error_sum : (∑ x, error P G U x) = P.templateCost G U := rfl

theorem error_nonneg (x : Fin n) : 0 ≤ error P G U x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem incident (hd : ∀ x, Disjoint G (U x)) (x : Fin n) :
    t*load (imbalance P G U) x ≤ 2*(error P G U x + P.holes x*(t*n:ℕ)) := by
  have he := sum_le_sum (s := univ.erase x) fun y _ => pair P G U hd x y
  rw [← mul_sum,← mul_sum,sum_add_distrib,← sum_mul,← Nat.cast_sum,P.vacancies] at he
  exact he

theorem global (hd : ∀ x, Disjoint G (U x)) (hn : 4 ≤ n) :
    ((t*n:ℕ):ℝ)*(∑ x, |imbalance P G U x|) ≤
      8*(P.templateCost G U + 2*missing P.edges univ t*(t*n:ℕ)) := by
  have he := sum_le_sum (s := univ) fun x _ => incident P G U hd x
  rw [← mul_sum,← mul_sum,sum_add_distrib,← sum_mul,error_sum,P.sum_holes (by omega)] at he
  have h := mul_le_mul_of_nonneg_left (total_bound (imbalance P G U) hn)
    (Nat.cast_nonneg (α := ℝ) t)
  rw [Nat.cast_mul] at he ⊢
  linarith only [he,h]

theorem global_bound {η : ℝ} (hd : ∀ x, Disjoint G (U x))
    (hn : 4 ≤ n) (ht : 0 < t)
    (h₁ : (missing P.edges univ t:ℝ) ≤ η*n*(t*n:ℕ))
    (h₂ : P.templateCost G U ≤ η*n*((t*n:ℕ):ℝ)^2) :
    (∑ x, |imbalance P G U x|) ≤ 24*η*n*(t*n:ℕ) := by
  have hm : (0:ℝ) < (t*n:ℕ) := by
    have : 0 < n := by omega
    positivity
  apply le_of_mul_le_mul_left _ hm
  linarith only [global P G U hd hn,h₂,mul_le_mul_of_nonneg_right h₁ hm.le]

theorem exact_rows (x : Fin n) :
    (∑ y ∈ univ.erase x, ∑ i ∈ P.pairRows x y, discrepancy P G U x y (P.lists i)) ≤
      error P G U x := by
  refine sum_le_sum fun y _ => ?_
  rw [P.sum_position x y (discrepancy P G U x y)]
  refine le_add_of_nonneg_right ?_
  rw [nsmul_eq_mul]
  unfold discrepancy; positivity

theorem mixed_sizes {ε η : ℝ} (hn : 4 ≤ n) (ht : 0 < t) (hm : P.Mixed ε η) :
    ∃ G U, (∀ x, Disjoint G (U x)) ∧ (G.card:ℝ) ≤ (1-ε)*(t*n:ℕ) ∧
      (∑ x, error P G U x) ≤ η*n*((t*n:ℕ):ℝ)^2 ∧
      (∑ x, |imbalance P G U x|) ≤ 24*η*n*(t*n:ℕ) := by
  obtain ⟨h₁,G,U,hd,hg,h₂⟩ := hm
  exact ⟨G,U,hd,hg,h₂,global_bound P G U hd hn ht h₁ h₂⟩

end
end ListEFL.Reference
end RefGlobal

section RefBad
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)

def damage (x : Fin n) : ℝ :=
  error P G U x + (P.holes x + |imbalance P G U x|) * (t*n:ℕ)

theorem nonneg_damage (x : Fin n) : 0 ≤ damage P G U x :=
  add_nonneg (error_nonneg P G U x) (mul_nonneg (add_nonneg (Nat.cast_nonneg _)
    (abs_nonneg _)) (Nat.cast_nonneg _))

theorem total_damage {η : ℝ} (hd : ∀ x, Disjoint G (U x))
    (hn : 4 ≤ n) (ht : 0 < t)
    (h₁ : (missing P.edges univ t:ℝ) ≤ η*n*(t*n:ℕ))
    (h₂ : P.templateCost G U ≤ η*n*((t*n:ℕ):ℝ)^2) :
    (∑ x, damage P G U x) ≤ 27*η*n*((t*n:ℕ):ℝ)^2 := by
  unfold damage
  rw [sum_add_distrib,← sum_mul,sum_add_distrib,error_sum,P.sum_holes (by omega)]
  have h := global_bound P G U hd hn ht h₁ h₂
  have hh : (0:ℝ) ≤ (t*n:ℕ) := Nat.cast_nonneg _
  linarith only [h₂,mul_le_mul_of_nonneg_right h hh,mul_le_mul_of_nonneg_right h₁ hh]

def bad (a : ℕ) := univ.filter fun x => (a:ℝ)*(t*n:ℕ) < damage P G U x

theorem count_bad {a : ℕ} :
    ((bad P G U a).card:ℝ)*(a*(↑(t*n:ℕ):ℝ)) ≤ ∑ x, damage P G U x := by
  have h := sum_le_sum (s := bad P G U a) fun x hx => (mem_filter.mp hx).2.le
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (sum_le_univ_sum_of_nonneg (nonneg_damage P G U))

theorem good {a : ℕ} (hn : 0 < n) (ht : 0 < t)
    {x : Fin n} (hx : x ∉ bad P G U a) :
    error P G U x ≤ (a:ℝ)*(t*n:ℕ) ∧ t*(n-1) ≤ (P.graphStar x).card + a ∧
    G.card + 2*(U x).card ≤ t*n+a ∧ t*n ≤ G.card+2*(U x).card+a := by
  have h : damage P G U x ≤ (a:ℝ)*(t*n:ℕ) :=
    le_of_not_gt fun hh => hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hn' : (0:ℝ) < (t*n:ℕ) := by positivity
  have he : 0 ≤ P.holes x := Nat.cast_nonneg _
  have hu := abs_nonneg (imbalance P G U x)
  unfold damage at h
  have hs : P.holes x + |imbalance P G U x| ≤ a := by
    apply le_of_mul_le_mul_right _ hn'
    linarith only [h,error_nonneg P G U x]
  have hh : P.holes x ≤ a := by linarith
  have hi : |imbalance P G U x| ≤ a := by linarith
  have hm : t*(n-1) - (P.graphStar x).card ≤ a := Nat.cast_le.mp hh
  obtain ⟨hl,hr⟩ := abs_le.mp hi
  unfold imbalance at hl hr
  refine ⟨?_,by omega,?_,?_⟩
  · linarith only [h,mul_nonneg (add_nonneg he hu) hn'.le]
  · have h₁ : (G.card:ℝ) + 2*(U x).card ≤ (t*n:ℕ) + (a:ℝ) := by linarith
    exact_mod_cast h₁
  · have h₂ : ((t*n:ℕ):ℝ) ≤ G.card + 2*((U x).card:ℝ) + a := by linarith
    exact_mod_cast h₂

end
end ListEFL.Reference
end RefBad

section RefColumns
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)

def owners (c : P.Colour) := univ.filter fun x => c ∈ U x

def omitted (c : P.Colour) : ℕ :=
  ∑ x, ∑ y ∈ univ.erase x, ∑ j, if c ∈ P.position x y j then 0 else 1

def expense :=
  ∑ x, ∑ y ∈ univ.erase x, ∑ j,
    (distance (P.position x y j) (G ∪ U x ∪ U y) + (U x ∩ U y).card)

theorem expense_eq : (expense P G U:ℝ) = P.templateCost G U := by
  simp only [expense,Instance.templateCost,Nat.cast_sum,Nat.cast_add]

theorem omitted_sum : (∑ c ∈ G, omitted P c) =
    ∑ x, ∑ y ∈ univ.erase x, ∑ j, (G \ P.position x y j).card := by
  unfold omitted
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he : G \ P.position x y j = G.filter (fun c => c ∉ P.position x y j) := by ext; simp
  rw [he,card_filter]
  simp

theorem owned_one (x : Fin n) (c : P.Colour) :
    (∑ y ∈ univ.erase x, if c ∈ U x ∩ U y then 1 else 0) =
      if c ∈ U x then (owners P U c).card-1 else 0 := by
  by_cases h : c ∈ U x
  · have he : (univ.erase x).filter (fun y => c ∈ U y) = (owners P U c).erase x := by
      ext y; simp [owners,and_comm]
    simp only [mem_inter,h,true_and,ite_true,sum_boole,Nat.cast_id,he]
    exact card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩)
  · simp [h]

theorem owned_sum : (∑ c, (owners P U c).card*((owners P U c).card-1)) =
    ∑ x, ∑ y ∈ univ.erase x, (U x ∩ U y).card := by
  have he (x y : Fin n) : (U x ∩ U y).card =
      ∑ c, if c ∈ U x ∩ U y then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    congr 1; ext; simp
  simp_rw [he]
  have hh (x) : (∑ y ∈ univ.erase x, ∑ c, if c ∈ U x ∩ U y then 1 else 0) =
      ∑ c, if c ∈ U x then (owners P U c).card-1 else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun c _ => owned_one P U x c
  simp_rw [hh]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]; rfl

theorem breakdown : (∑ c ∈ G, omitted P c) +
    t*(∑ c, (owners P U c).card*((owners P U c).card-1)) ≤ expense P G U := by
  rw [omitted_sum,owned_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have he : t*(U x ∩ U y).card = ∑ _ : Fin t, (U x ∩ U y).card := by simp
  rw [he,← sum_add_distrib]
  refine sum_le_sum fun j _ => Nat.add_le_add_right ?_ _
  have hs : G \ P.position x y j ⊆ (G ∪ U x ∪ U y) \ P.position x y j :=
    sdiff_subset_sdiff (subset_union_left.trans subset_union_left) (Subset.refl _)
  exact (card_le_card hs).trans (Nat.le_add_left _ _)

end
end ListEFL.Reference
end RefColumns

section RefPrune
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)

def sparse (s : ℕ) := G.filter fun c => s < omitted P c
def heavy (o : ℕ) := univ.filter fun c => o < (owners P U c).card
def drops (W : Finset P.Colour) (s o : ℕ) := W ∪ sparse P G s ∪ heavy P U o

theorem prune_bound (s o : ℕ) :
    (s+1)*(sparse P G s).card + t*((o+1)*o)*(heavy P U o).card ≤ expense P G U := by
  have h₁ := sum_le_sum (s := sparse P G s) fun c hc =>
    (show s+1 ≤ omitted P c from (mem_filter.mp hc).2)
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm] at h₁
  have h₂ := sum_le_sum (s := heavy P U o) fun c hc =>
    (show (o+1)*o ≤ (owners P U c).card*((owners P U c).card-1) from
      Nat.mul_le_mul (mem_filter.mp hc).2 (by have := (mem_filter.mp hc).2; omega))
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm (heavy P U o).card] at h₂
  rw [mul_assoc t]
  exact (Nat.add_le_add (h₁.trans (sum_le_sum_of_subset (filter_subset _ _)))
    (Nat.mul_le_mul_left _ (h₂.trans (sum_le_sum_of_subset (subset_univ _))))).trans
      (breakdown P G U)

variable (W : Finset P.Colour) {j s o p : ℕ}

theorem few_drops (hw : W.card ≤ j)
    (hb : expense P G U ≤ p*min (s+1) (t*((o+1)*o))) (ht : 0 < t) (ho : 0 < o) :
    (drops P G U W s o).card ≤ j+p := by
  have h := prune_bound P G U s o
  let m := min (s+1) (t*((o+1)*o))
  have h₁ : m ≤ s+1 := min_le_left _ _
  have h₂ : m ≤ t*((o+1)*o) := min_le_right _ _
  have h₃ : (sparse P G s).card + (heavy P U o).card ≤ p := by
    apply Nat.le_of_mul_le_mul_left _ (by unfold m; positivity : 0 < m)
    change expense P G U ≤ p*m at hb
    linarith only [h,hb,Nat.mul_le_mul_right (sparse P G s).card h₁,
      Nat.mul_le_mul_right (heavy P U o).card h₂]
  unfold drops
  have := card_union_le (W ∪ sparse P G s) (heavy P U o)
  have := card_union_le W (sparse P G s)
  omega

theorem retained (s o : ℕ) (c : P.Colour) (hc : c ∈ G \ drops P G U W s o) :
    c ∉ W ∧ omitted P c ≤ s := by
  obtain ⟨hg,hd⟩ := mem_sdiff.mp hc
  refine ⟨fun h => hd (mem_union_left _ (mem_union_left _ h)),le_of_not_gt fun h => ?_⟩
  exact hd (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hg,h⟩)))

theorem retained_owners (s o : ℕ) {R : Fin n → Finset P.Colour}
    (hr : ∀ x, R x ⊆ U x \ drops P G U W s o) (c : P.Colour) : (owners P R c).card ≤ o := by
  by_cases h : (owners P U c).card ≤ o
  · refine (card_le_card ?_).trans h
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (hr x (mem_filter.mp hx).2)).1⟩
  · have he : owners P R c = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (mem_sdiff.mp (hr x (mem_filter.mp hx).2)).2
        (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,lt_of_not_ge h⟩))
    rw [he,card_empty]; exact Nat.zero_le _

end
end ListEFL.Reference
end RefPrune

section RefSupport
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}

open Classical

def localRows (x : Fin n) := P.graphStar x \ A.biUnion (P.pairRows x)
def present (x : Fin n) (c : P.Colour) := (localRows P A x).filter fun i => c ∈ L i
def frequent (x : Fin n) (l : ℕ) := (U x).filter fun c => l ≤ (present P L A x c).card

theorem local_count (ha : A.card ≤ σ) {x : Fin n}
    (h : t*(n-1) ≤ (P.graphStar x).card + a) (hn : 0 < n) :
    t*n ≤ (localRows P A x).card + t + a + σ*t := by
  have hf : (A.biUnion (P.pairRows x)).card ≤ σ*t := by
    refine card_biUnion_le.trans ?_
    have hh := sum_le_sum (s := A) fun y _ => P.pairRows_card x y
    rw [sum_const,Nat.nsmul_eq_mul] at hh
    exact hh.trans (Nat.mul_le_mul_right t ha)
  have hc := le_card_sdiff (A.biUnion (P.pairRows x)) (P.graphStar x)
  have he : t*(n-1)+t = t*n := by
    rw [← Nat.mul_succ,show (n-1).succ=n by omega]
  unfold localRows
  omega

theorem actual_error {x : Fin n} (hx : error P G U x ≤ (a:ℝ)*(t*n:ℕ)) :
    (∑ y ∈ univ.erase x, ∑ i ∈ P.pairRows x y,
      distance (P.lists i) (G ∪ U x ∪ U y)) ≤ a*(t*n) := by
  have he := (exact_rows P G U x).trans hx
  have hh : (∑ y ∈ univ.erase x, ∑ i ∈ P.pairRows x y,
      (distance (P.lists i) (G ∪ U x ∪ U y):ℝ)) ≤ (a:ℝ)*(t*n:ℕ) := by
    refine le_trans ?_ he
    exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact_mod_cast hh

theorem missed {x : Fin n} (hx : error P G U x ≤ (a:ℝ)*(t*n:ℕ))
    (hl : ∀ i, distance (P.lists i) (L i) ≤ j) :
    (∑ i ∈ localRows P A x, (U x \ L i).card) ≤ (a+j)*(t*n) := by
  have hh : (∑ i ∈ P.graphStar x, (U x \ L i).card) ≤
      (∑ i ∈ P.graphStar x, (U x \ P.lists i).card) + (P.graphStar x).card*j := by
    have h := sum_le_sum (s := P.graphStar x) fun i _ =>
      (show (U x \ L i).card ≤ (U x \ P.lists i).card + j by
        have hs : U x \ L i ⊆ (U x \ P.lists i) ∪ (P.lists i \ L i) := by
          intro c hc; simp only [mem_sdiff,mem_union] at hc ⊢; tauto
        have ht := (card_le_card hs).trans (card_union_le _ _)
        have he := hl i; unfold distance at he; omega)
    rwa [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h
  have he : (∑ i ∈ P.graphStar x, (U x \ P.lists i).card) ≤ a*(t*n) := by
    rw [← P.star_partition x (fun i => (U x \ P.lists i).card)]
    refine le_trans ?_ (actual_error P G U hx)
    refine sum_le_sum fun y _ => sum_le_sum fun i _ => ?_
    exact (card_le_card (sdiff_subset_sdiff
      (subset_union_right.trans subset_union_left) (Subset.refl _))).trans (Nat.le_add_left _ _)
  have hg := (P.graphStar_bound x).trans (Nat.mul_le_mul_left t (Nat.sub_le n 1))
  refine (sum_le_sum_of_subset (show localRows P A x ⊆ P.graphStar x from sdiff_subset)).trans
    (hh.trans ?_)
  rw [add_mul,mul_comm j]
  exact Nat.add_le_add he (Nat.mul_le_mul_right j hg)

theorem rare_sum (x : Fin n) : (∑ c ∈ U x,
    ((localRows P A x).filter (fun i => c ∉ L i)).card) =
      ∑ i ∈ localRows P A x, (U x \ L i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he : U x \ L i = (U x).filter fun c => c ∉ L i := by ext; simp
  rw [he,card_filter]

theorem rare_count {x : Fin n} (hx : error P G U x ≤ (a:ℝ)*(t*n:ℕ))
    (hl : ∀ i, distance (P.lists i) (L i) ≤ j)
    (hd : t*n + 2*l ≤ 2*(localRows P A x).card) (hN : 0 < t*n) :
    (U x \ frequent P U L A x l).card ≤ 2*(a+j) := by
  have h (c) (hc : c ∈ U x \ frequent P U L A x l) :
      t*n ≤ 2*((localRows P A x).filter fun i => c ∉ L i).card := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hc
    have hh : (present P L A x c).card < l :=
      lt_of_not_ge fun h' => hn (mem_filter.mpr ⟨hu,h'⟩)
    have he := card_filter_add_card_filter_not (s := localRows P A x) (fun i => c ∈ L i)
    unfold present at hh; omega
  have he := sum_le_sum h
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at he
  have h₁ := sum_le_sum_of_subset (f := fun c =>
    ((localRows P A x).filter fun i => c ∉ L i).card)
    (show U x \ frequent P U L A x l ⊆ U x from sdiff_subset)
  rw [rare_sum] at h₁
  apply Nat.le_of_mul_le_mul_right _ hN
  linarith only [he,h₁,missed P G U L A hx hl]

end
end ListEFL.Reference
end RefSupport

section RefTrim
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}

variable {C : Type} [DecidableEq C] {N M a j p u : ℕ}
  (U F D G : Finset C)

def removed (p a j : ℕ) := p + 2*(a+j) + 1

theorem trim (h₁ : M ≤ N) (h₂ : N ≤ M+j) (hg : (G \ D).card ≤ M) (hd : D.card ≤ p)
    (hs : G.card+2*U.card ≤ N+a) (hl : N ≤ G.card+2*U.card+a)
    (hf : F ⊆ U) (hh : (U \ F).card ≤ 2*(a+j)) :
    ∃ R ⊆ F \ D, (U \ R).card ≤ removed p a j ∧ (G \ D).card + 2*R.card ≤ M ∧
      M ≤ (G \ D).card+2*R.card+(a+p+2*removed p a j) := by
  obtain ⟨R,hr,he⟩ := exists_subset_card_eq (min_le_left (F \ D).card ((M-(G \ D).card)/2))
  have hc := card_sdiff_add_card_eq_card ((hr.trans sdiff_subset).trans hf)
  have hc' := card_sdiff_add_card_eq_card hf
  have hd₁ := le_card_sdiff D G
  have hd₂ := le_card_sdiff D F
  have hg' : (G \ D).card ≤ G.card := card_le_card sdiff_subset
  unfold removed
  exact ⟨R,hr,by omega,by omega,by omega⟩

theorem diff_bound (V P R : Finset C) (h₁ : P ⊆ U) (h₂ : R ⊆ V)
    (h₃ : (U \ P).card ≤ u) (h₄ : (V \ R).card ≤ u) (hd : D.card ≤ p) :
    distance (G ∪ U ∪ V) (G \ D ∪ P ∪ R) ≤ p+2*u := by
  have hs : G \ D ∪ P ∪ R ⊆ G ∪ U ∪ V :=
    union_subset_union (union_subset_union sdiff_subset h₁) h₂
  have he : (G ∪ U ∪ V) \ (G \ D ∪ P ∪ R) ⊆ D ∪ (U \ P) ∪ (V \ R) := by
    intro c hc; simp only [mem_sdiff,mem_union] at hc ⊢; tauto
  rw [distance,sdiff_eq_empty_iff_subset.mpr hs,card_empty,add_zero]
  refine (card_le_card he).trans ?_
  have := card_union_le (D ∪ (U \ P)) (V \ R)
  have := card_union_le D (U \ P)
  omega

theorem change [Fintype C] (V P R W L : Finset C)
    (h₁ : P ⊆ U) (h₂ : R ⊆ V) (h₃ : (U \ P).card ≤ u) (h₄ : (V \ R).card ≤ u)
    (hd : D.card ≤ p) (hw : distance W L ≤ j) :
    distance L (G \ D ∪ P ∪ R) ≤ distance W (G ∪ U ∪ V) + (j+p+2*u) := by
  have h := Hold.tri L (G \ D ∪ P ∪ R) W
  rw [Hold.distance_symm L W] at h
  have := Hold.tri W (G \ D ∪ P ∪ R) (G ∪ U ∪ V)
  have := diff_bound U D G V P R h₁ h₂ h₃ h₄ hd
  omega

end
end ListEFL.Reference
end RefTrim

section RefLocal
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}

variable (D : Finset P.Colour) {M p u : ℕ}

def localError (x : Fin n) :=
  ∑ y ∈ univ.erase x \ A, ∑ i ∈ P.pairRows x y, distance (L i) (G ∪ U x ∪ U y)

theorem local_sum (R : Fin n → Finset P.Colour) (h₁ : ∀ x, R x ⊆ U x)
    (h₂ : ∀ x ∉ A, (U x \ R x).card ≤ u) (hd : D.card ≤ p)
    (hw : ∀ i, distance (P.lists i) (L i) ≤ j) {x : Fin n} (hx : x ∉ A)
    (he : error P G U x ≤ (a:ℝ)*(t*n:ℕ)) :
    localError P (G \ D) R L A x ≤ (a+j+p+2*u)*(t*n) := by
  let z := j+p+2*u
  have hh (y : Fin n) (hy : y ∈ univ.erase x \ A) :
      (∑ i ∈ P.pairRows x y, distance (L i) (G \ D ∪ R x ∪ R y)) ≤
      (∑ i ∈ P.pairRows x y, distance (P.lists i) (G ∪ U x ∪ U y)) + t*z := by
    have ht := sum_le_sum (s := P.pairRows x y) fun i _ =>
      change (U x) D G (U y) (R x) (R y) (P.lists i) (L i) (h₁ x) (h₁ y)
        (h₂ x hx) (h₂ y (mem_sdiff.mp hy).2) hd (hw i)
    rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at ht
    exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_right z (P.pairRows_card x y)) _)
  have h := sum_le_sum hh
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h
  have hn : (univ.erase x \ A).card ≤ n := (card_le_univ _).trans (Fintype.card_fin n).le
  have ht := (sum_le_sum_of_subset
    (show univ.erase x \ A ⊆ univ.erase x from sdiff_subset)).trans (actual_error P G U he)
  refine h.trans ((Nat.add_le_add ht (Nat.mul_le_mul_right (t*z) hn)).trans ?_)
  unfold z; exact le_of_eq (by ring)

theorem choose_vertex (hn : 0 < n) (ht : 0 < t) (ha : A.card ≤ σ)
    (hb : ∀ x ∉ A, x ∉ bad P G U a) (h₁ : M ≤ t*n) (h₂ : t*n ≤ M+j)
    (hg : (G \ D).card ≤ M) (hd : D.card ≤ p) (hh : 2*(t+a+σ*t+l) ≤ t*n)
    (hw : ∀ i, distance (P.lists i) (L i) ≤ j) (x : Fin n) :
    ∃ R ⊆ U x \ D, (G \ D).card+2*R.card ≤ M ∧
      (∀ c ∈ R, l ≤ (present P L A x c).card) ∧
      (x ∉ A → (U x \ R).card ≤ removed p a j ∧
        M ≤ (G \ D).card+2*R.card+(a+p+2*removed p a j)) := by
  by_cases hx : x ∈ A
  · exact ⟨∅,empty_subset _,by simpa using hg,by simp,fun he => (he hx).elim⟩
  obtain ⟨he,hc,hu,hv⟩ := good P G U hn ht (hb x hx)
  have h := local_count P A ha hc hn
  have hl := rare_count P G U L A (l := l) he hw (by omega) (Nat.mul_pos ht hn)
  obtain ⟨R,hr,h₃,h₄,h₅⟩ := trim (U x) (frequent P U L A x l) D G h₁ h₂ hg hd hu hv
    (filter_subset _ _) hl
  refine ⟨R,hr.trans (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)),h₄,?_,
    fun _ => ⟨h₃,h₅⟩⟩
  exact fun _ hc => (mem_filter.mp (mem_sdiff.mp (hr hc)).1).2

end
end ListEFL.Reference
end RefLocal

section RefPrepare
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}

variable (W : Finset P.Colour) {M p s o : ℕ} {ε η : ℝ}

structure Prepared (M a j p s o l : ℕ) : Prop where
  common : ∀ c ∈ G, c ∉ W ∧ omitted P c ≤ s
  private_colours : ∀ x, Disjoint (U x) W ∧ Disjoint G (U x)
  max_owners : ∀ c, (owners P U c).card ≤ o
  upper : ∀ x, G.card + 2*(U x).card ≤ M
  lower : ∀ x ∉ A, M ≤ G.card + 2*(U x).card + (a+(j+p)+2*removed (j+p) a j)
  frequent : ∀ x, ∀ c ∈ U x, l ≤ (present P L A x c).card
  close : ∀ x ∉ A, localError P G U L A x ≤ (a+j+(j+p)+2*removed (j+p) a j)*(t*n)

theorem generate (hn : 0 < n) (ht : 0 < t) (ho : 0 < o) (ha : A.card ≤ σ)
    (hb : ∀ x ∉ A, x ∉ bad P G U a) (hd : ∀ x, Disjoint G (U x))
    (hg : G.card ≤ M) (h₁ : M ≤ t*n) (h₂ : t*n ≤ M+j) (hh : 2*(t+a+σ*t+l) ≤ t*n)
    (he : expense P G U ≤ p*min (s+1) (t*((o+1)*o)))
    (hw : W.card ≤ j) (hl : ∀ i, distance (P.lists i) (L i) ≤ j) :
    ∃ G' R, G' ⊆ G ∧ Prepared P G' R L A W M a j p s o l := by
  let D := drops P G U W s o
  have hc : D.card ≤ j+p := few_drops P G U W hw he ht ho
  have hg' : (G \ D).card ≤ M := (card_le_card sdiff_subset).trans hg
  choose R hR hmax hfreq hmin using choose_vertex P G U L A D hn ht ha hb h₁ h₂ hg' hc hh hl
  have hr (x) : R x ⊆ U x := (hR x).trans sdiff_subset
  have hsub : W ⊆ D := subset_union_left.trans subset_union_left
  refine ⟨G \ D,R,sdiff_subset,retained P G U W s o,fun x => ?_,
    retained_owners P G U W s o hR,hmax,fun x hx => (hmin x hx).2,hfreq,?_⟩
  · refine ⟨disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp (hR x h)).2 (hsub h')),
      (hd x).mono sdiff_subset (hr x)⟩
  · intro x hx
    exact local_sum P G U L A D R hr (fun y hy => (hmin y hy).1) hc hl hx
      (good P G U hn ht (hb x hx)).1

/-- All later deletions and list adjustments are quantified after the choice
of exceptional vertices. -/
theorem initial (hn : 4 ≤ n) (ht : 0 < t) (ho : 0 < o) (ha : 0 < a)
    (hm : P.Mixed ε η)
    (hg : (1-ε)*(t*n:ℕ) ≤ M) (h₁ : M ≤ t*n) (h₂ : t*n ≤ M+j)
    (hh : 2*(t+a+σ*t+l) ≤ t*n)
    (hb : 27*η*n*(t*n:ℕ) ≤ (σ:ℝ)*a)
    (he : η*n*((t*n:ℕ):ℝ)^2 ≤ ((p*min (s+1) (t*((o+1)*o)):ℕ):ℝ)) :
    ∃ A : Finset (Fin n), A.card ≤ σ ∧
      (∀ x ∉ A, t*(n-1) ≤ (P.graphStar x).card+a) ∧
      ∀ (W : Finset P.Colour) (L : P.Row → Finset P.Colour),
      W.card ≤ j → (∀ i, distance (P.lists i) (L i) ≤ j) →
      ∃ G U, (G.card:ℝ) ≤ (1-ε)*(t*n:ℕ) ∧ Prepared P G U L A W M a j p s o l := by
  obtain ⟨hmiss,G,U,hd,hs,hcost⟩ := hm
  have hN : 0 < n := by omega
  have ha' : (bad P G U a).card ≤ σ := by
    have h₃ := (count_bad P G U (a := a)).trans (total_damage P G U hd hn ht hmiss hcost)
    have h₄ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (t*n))
    apply Nat.cast_le (α := ℝ) |>.mp
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < a*((t*n:ℕ):ℝ) by positivity)
    linarith only [h₃,h₄]
  have hG : G.card ≤ M := Nat.cast_le.mp (hs.trans hg)
  have he' : expense P G U ≤ p*min (s+1) (t*((o+1)*o)) :=
    Nat.cast_le.mp ((expense_eq P G U).le.trans (hcost.trans he))
  refine ⟨bad P G U a,ha',fun _ hx => (good P G U hN ht hx).2.1,?_⟩
  intro W L hw hl
  obtain ⟨G',R,hsub,hs'⟩ := generate P G U L (bad P G U a) W hN ht ho ha'
    (fun _ h => h) hd hG h₁ h₂ hh he' hw hl
  exact ⟨G',R,(Nat.cast_le.mpr (card_le_card hsub)).trans hs,hs'⟩

end
end ListEFL.Reference
end RefPrepare

section HoldClassify
namespace ListEFL.Hold
open Finset
noncomputable section
variable {A V : Type} [Fintype A] [DecidableEq V] (S B : Finset V)
    (f : A → V → ℕ) {b K e : ℕ}
variable {I C : Type} [Fintype C] [DecidableEq C] [Fintype V]
  (H : A → Finset I) (L : A → I → Finset C) (R : V → Finset C)
  (G : Finset C) (v : A → I → V) {o t M d : ℕ}

variable {q r : ℕ}

structure Initial (t M o d b e q r : ℕ) : Prop extends Supply S H L R G v t M o d b e where
  exact_length : ∀ x i, i ∈ H x → (L x i).card = M
  palettes : ∀ y, G.card + 2*(R y).card ≤ M
  positive : 0 < q
  gap : G.card + 4*q ≤ M
  margin : M+G.card+4*r+2*q+2*(b*t+d) < 2*(Fintype.card V*t)
  cap : 3*q+2*r+b*t+d ≤ Fintype.card V*t
  length : Fintype.card V*t+q < M+b*t
  error : 4*((12*r+1)*M+e) ≤ 51*r*M

theorem classification (hs : Initial S H L R G v t M o d b e q r) :
    ∃ B ⊆ S, B.card = b ∧ ∀ x,
      b*t ≤ (held B (H x) (v x)).card+d ∧
      (Recovered G (H x) (rest B (H x) (v x)) (L x) (R ∘ v x) M q r ∨
       Cheap G (rest B (H x) (v x)) (L x) (R ∘ v x) M q r) := by
  obtain ⟨B,hB,hb,hstar⟩ := hold S H L R G v hs.toSupply
  refine ⟨B,hB,hb,fun x => ?_⟩
  obtain ⟨hh,hu,hl,he⟩ := hstar x
  refine ⟨hh,split_star _ _ _ _ _ (fun i hi => hs.exact_length x i (mem_filter.mp hi).1)
    (fun i _ => hs.palettes (v x i)) hs.gap ?_ ?_ hs.positive ?_ hs.error he⟩
  · have := hs.margin; omega
  · have := hs.cap; omega
  · have := hs.length; omega

omit [Fintype A] [DecidableEq V] [Fintype V] [Fintype C] in
theorem occurrence {J : Finset I} {U P : I → Finset C} {W : Finset I}
    (h : Recovered G J W U P M q r) (hw : W ⊆ J) :
    ∃ Z : Finset C, Disjoint Z G ∧ G.card + 2*Z.card ≤ M ∧
      M ≤ G.card + 2*Z.card+2*r+1 ∧
      (∀ c ∈ Z, q ≤ (J.filter fun i => c ∈ U i).card) ∧ cost J U P G Z ≤ 17*r*M := by
  obtain ⟨Z,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨Z,h₁,h₂,h₃,fun c hc => (h₄ c hc).trans (card_le_card (filter_subset_filter _ hw)),h₅⟩

end
end ListEFL.Hold
end HoldClassify

section RefReceivers
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}

open Classical

def base (A : Finset (Fin n)) := univ \ A

theorem base_card : (base A).card + A.card = n := by
  simpa only [base,card_univ,Fintype.card_fin] using card_sdiff_add_card_eq_card (subset_univ A)

theorem other {x : Fin n} {i : P.Row} (hi : i ∈ P.graphStar x) :
    ∃ y, y ≠ x ∧ i ∈ P.pairRows x y := by
  obtain ⟨h,hx⟩ := mem_star.mp hi
  have hc : (P.edges i).card = 2 := (mem_filter.mp h).2
  have he : ((P.edges i).erase x).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hx,hc]; decide)
  obtain ⟨y,hy⟩ := he
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hy
  exact ⟨y,h₁,by rw [Instance.pairRows,ite_eq_right h₁.symm]; exact mem_filter.mpr ⟨hi,h₂⟩⟩

theorem has_receiver {x : Fin n} {i : P.Row} (hi : i ∈ localRows P A x) :
    ∃ y : ↥(base A), i ∈ P.pairRows x y := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hi
  obtain ⟨y,_,hy⟩ := other P h
  have hn : y ∉ A := fun h => h' (mem_biUnion.mpr ⟨y,h,hy⟩)
  exact ⟨⟨y,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩,hy⟩

theorem receiver_map (ha : A.card < n) :
    ∃ v : Fin n → P.Row → ↥(base A), ∀ x i, i ∈ localRows P A x →
      i ∈ P.pairRows x (v x i) := by
  have he : (base A).Nonempty := card_pos.mp (by have := base_card A; omega)
  obtain ⟨y,hy⟩ := he
  have h (x : Fin n) (i : P.Row) : ∃ z : ↥(base A),
      i ∈ localRows P A x → i ∈ P.pairRows x z := by
    by_cases hi : i ∈ localRows P A x
    · obtain ⟨z,hz⟩ := has_receiver P A hi
      exact ⟨z,fun _ => hz⟩
    · exact ⟨⟨y,hy⟩,fun h => (hi h).elim⟩
  choose v hv using h
  exact ⟨v,hv⟩

theorem receiver_bound (x : Fin n) (v : P.Row → ↥(base A))
    (h : ∀ i, i ∈ localRows P A x → i ∈ P.pairRows x (v i)) (y : ↥(base A)) :
    ((localRows P A x).filter fun i => v i = y).card ≤ t := by
  refine (card_le_card ?_).trans (P.pairRows_card x y)
  intro i hi
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  rw [← hv]; exact h i hi

theorem receiver_owners {o : ℕ} (ho : ∀ c, (owners P U c).card ≤ o) (c : P.Colour) :
    (univ.filter fun y : ↥(base A) => c ∈ U y).card ≤ o := by
  apply le_trans _ (ho c)
  exact card_le_card_of_injOn Subtype.val
    (fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩) Subtype.val_injective.injOn

theorem base_degree {x : Fin n} (hn : 0 < n) (hx : t*(n-1) ≤ (P.graphStar x).card + a) :
    Fintype.card ↥(base A)*t ≤ (localRows P A x).card + (t+a) := by
  have he := local_count P A (Nat.le_refl A.card) hx hn
  rw [Fintype.card_coe]
  have hs := congrArg (fun z => z*t) (base_card A)
  simp only [add_mul] at hs
  linarith only [he,hs]

end
end ListEFL.Reference
end RefReceivers

section RefFrame
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}
variable (W : Finset P.Colour) {M p s o b e q r d g : ℕ}
    (E : Finset (Fin n)) (S : Finset ↥(base A)) (v : Fin n → P.Row → ↥(base A))

structure Limits (n t M g σ o b d e q r : ℕ) : Prop where
  small : σ < n
  budget : b*σ*(t*(3*M))^2 ≤ e^2
  enough : 32*b*t + 3*(o*t) + 3*(σ*t+t+d) ≤ 3*(n*t)
  positive : 0 < q
  gap : g + 4*q ≤ M
  margin : M+g+4*r+2*q+2*(b*t+(t+d)+σ*t) < 2*(n*t)
  cap : 3*q+2*r+b*t+(t+d)+σ*t ≤ n*t
  length : n*t+q < M+b*t
  error : 4*((12*r+1)*M+e) ≤ 51*r*M

theorem frame (h : Limits n t M g σ o b d e q r)
    (ha : A.card ≤ σ) (hs : 0 < S.card) (hb : 16*b ≤ S.card)
    (hp : Prepared P G U L A W M a j p s o l) (hg : G.card ≤ g)
    (hl : ∀ i, (L i).card = M)
    (he : E ⊆ A) (hd : ∀ x ∈ E, t*(n-1) ≤ (P.graphStar x).card + d)
    (hv : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)) :
    Hold.Initial S (fun x : ↥E => localRows P A x) (fun _ => L)
      (fun y => U y) G (fun x => v x) t M o (t+d) b e q r := by
  have hn : 0 < n := by have := h.small; omega
  have h₁ : Fintype.card ↥E ≤ σ := (Fintype.card_coe E).le.trans ((card_le_card he).trans ha)
  have h₂ : Fintype.card ↥(base A)*t + A.card*t = n*t := by
    rw [Fintype.card_coe,← add_mul,base_card]
  have h₃ := Nat.mul_le_mul_right t ha
  have hd' := fun x (hx : x ∈ E) => base_degree P A hn (hd x hx)
  have hs' (y : ↥(base A)) := hp.upper y
  refine ⟨⟨hs,hb,?_,fun _ i _ => (hl i).le,fun y => by have := hs' y; omega,
    fun x => receiver_bound P A x _ (hv x),
    fun c _ => receiver_owners P U A hp.max_owners c,?_,fun x => hd' x x.2⟩,
    fun _ i _ => hl i,hs',h.positive,?_,?_,?_,?_,h.error⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left b h₁)).trans h.budget
  · intro x
    have := hd' x x.2
    have := h.enough
    omega
  · exact (Nat.add_le_add_right hg _).trans h.gap
  · have := h.margin; omega
  · have := h.cap; omega
  · have := h.length; omega

def holds (x : Fin n) (B : Finset ↥(base A)) :=
  Hold.held B (localRows P A x) (v x)
def unheld (x : Fin n) (B : Finset ↥(base A)) :=
  Hold.rest B (localRows P A x) (v x)
def across (x : Fin n) (i : P.Row) := U (v x i)

def Split (M b d q r : ℕ) : Prop :=
  ∃ B ⊆ S, B.card = b ∧ ∀ x ∈ E, b*t ≤ (holds P A v x B).card+(t+d) ∧
    (Hold.Recovered G (localRows P A x) (unheld P A v x B) L (across P U A v x) M q r ∨
      Hold.Cheap G (unheld P A v x B) L (across P U A v x) M q r)

theorem assignment (h : Limits n t M g σ o b d e q r)
    (ha : A.card ≤ σ) (hs : 0 < S.card) (hb : 16*b ≤ S.card)
    (hp : Prepared P G U L A W M a j p s o l) (hg : G.card ≤ g)
    (hl : ∀ i, (L i).card = M)
    (he : E ⊆ A) (hd : ∀ x ∈ E, t*(n-1) ≤ (P.graphStar x).card + d)
    (hv : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)) :
    Split P G U L A E S v M b d q r := by
  obtain ⟨B,hB,hb',ht⟩ := Hold.classification _ _ _ _ _ _
    (frame P G U L A W E S v h ha hs hb hp hg hl he hd hv)
  exact ⟨B,hB,hb',fun x hx => ht ⟨x,hx⟩⟩

end
end ListEFL.Reference
end RefFrame

section RefJoin
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}
variable (W : Finset P.Colour) {M p s o b e q r d g : ℕ}
    (E : Finset (Fin n)) (S : Finset ↥(base A)) (v : Fin n → P.Row → ↥(base A))

open Classical

theorem pair_unique {x y z : Fin n} {i : P.Row}
    (hy : i ∈ P.pairRows x y) (hz : i ∈ P.pairRows x z) : y = z := by
  have hxy : x ≠ y := by intro h; simp [Instance.pairRows,h] at hy
  have h : y ∈ P.edges i := by rw [P.edge_eq_pair hy]; simp
  rw [P.edge_eq_pair hz,mem_insert,mem_singleton] at h
  exact h.resolve_left hxy.symm

theorem local_iff {x y : Fin n} {i : P.Row} (hi : i ∈ P.pairRows x y) :
    i ∈ localRows P A x ↔ y ∉ A := by
  constructor
  · exact fun h hy => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨y,hy,hi⟩)
  · intro hy
    have hxy : x ≠ y := by intro h; simp [Instance.pairRows,h] at hi
    have hg := hi
    rw [Instance.pairRows,ite_eq_right hxy] at hg
    refine mem_sdiff.mpr ⟨(mem_filter.mp hg).1,?_⟩
    intro h
    obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp h
    exact hy ((pair_unique P hz' hi) ▸ hz)

theorem grouped (x : Fin n) (f : P.Row → ℕ) :
    (∑ i ∈ localRows P A x, f i) =
      ∑ y ∈ univ.erase x \ A, ∑ i ∈ P.pairRows x y, f i := by
  have hh : (P.graphStar x).filter (fun i => i ∈ localRows P A x) = localRows P A x := by
    ext; simp [localRows]
  have hk : univ.erase x \ A = (univ.erase x).filter fun y => y ∉ A := by ext; simp
  conv_lhs => rw [← hh,sum_filter,← P.star_partition]
  rw [hk,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ A
  · rw [ite_eq_right (not_not.mpr hy)]
    exact sum_eq_zero fun i hi => ite_eq_right (fun h => (local_iff P A hi).mp h hy)
  · rw [ite_eq_left hy]
    exact sum_congr rfl fun i hi => ite_eq_left ((local_iff P A hi).mpr hy)

theorem error_identity (R : Fin n → Finset P.Colour)
    (hu : ∀ y ∉ A, R y = U y)
    (hv : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)) (x : Fin n) :
    localError P G R L A x = Hold.cost (localRows P A x) L (across P U A v x) G (R x) := by
  rw [Hold.cost,grouped]
  refine sum_congr rfl fun y hy => sum_congr rfl fun i hi => ?_
  have ha := (mem_sdiff.mp hy).2
  have he : (v x i).val = y :=
    pair_unique P (hv x i ((local_iff P A hi).mpr ha)) hi
  simp only [Hold.err,across,he,hu y ha]

theorem old_error (R : Fin n → Finset P.Colour)
    (hu : ∀ y ∉ A, R y = U y) {x : Fin n} (hx : x ∉ A) :
    localError P G R L A x = localError P G U L A x := by
  unfold localError
  exact sum_congr rfl fun y hy =>
    sum_congr rfl fun _ _ => by rw [hu x hx,hu y (mem_sdiff.mp hy).2]

end
end ListEFL.Reference
end RefJoin

section RefReturn
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}
variable (W : Finset P.Colour) {M p s o b e q r d g : ℕ}
    (E : Finset (Fin n)) (S : Finset ↥(base A)) (v : Fin n → P.Row → ↥(base A))

variable (R : Fin n → Finset P.Colour) (H : Finset (Fin n))

theorem row_error (hu : ∀ x, G.card+2*(R x).card ≤ M) (hl : ∀ i, (L i).card = M)
    (x y : Fin n) (i : P.Row) : distance (L i) (G ∪ R x ∪ R y) ≤ 2*M := by
  have h₁ := card_union_le G (R x)
  have h₂ := card_union_le (G ∪ R x) (R y)
  have h₃ : (L i \ (G ∪ R x ∪ R y)).card ≤ (L i).card := card_le_card sdiff_subset
  have h₄ : ((G ∪ R x ∪ R y) \ L i).card ≤ (G ∪ R x ∪ R y).card := card_le_card sdiff_subset
  unfold distance
  have := hu x; have := hu y; have := hl i; omega

theorem return_cost (hu : ∀ x, G.card+2*(R x).card ≤ M) (hl : ∀ i, (L i).card = M)
    (ha : A.card ≤ σ) (x : Fin n) :
    localError P G R L (A \ H) x ≤ localError P G R L A x + 2*σ*t*M := by
  let f y := ∑ i ∈ P.pairRows x y, distance (L i) (G ∪ R x ∪ R y)
  have h₁ (y) (_ : y ∈ A) : f y ≤ t*(2*M) := by
    have h := sum_le_sum (s := P.pairRows x y) fun i _ => row_error P G L R hu hl x y i
    rw [sum_const,Nat.nsmul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (P.pairRows_card x y))
  have hh := sum_le_sum h₁
  rw [sum_const,Nat.nsmul_eq_mul] at hh
  have hs : univ.erase x \ (A \ H) ⊆ (univ.erase x \ A) ∪ A := by
    intro y hy
    simp only [mem_sdiff,mem_union] at hy ⊢
    tauto
  have hr := sum_le_sum_of_subset (f := f) hs
  rw [sum_union (show Disjoint (univ.erase x \ A) A from disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)] at hr
  apply hr.trans
  exact Nat.add_le_add_left (hh.trans ((Nat.mul_le_mul_right _ ha).trans (le_of_eq (by ring)))) _

theorem owner_count (hu : ∀ y ∉ A, R y = U y)
    (ho : ∀ c, (owners P U c).card ≤ o) (ha : A.card ≤ σ) (c : P.Colour) :
    (owners P R c).card ≤ o+σ := by
  have hs : owners P R c ⊆ owners P U c ∪ A := by
    intro y hy
    by_cases he : y ∈ A
    · exact mem_union_right _ he
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by rw [← hu y he]; exact (mem_filter.mp hy).2⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add (ho c) ha))

theorem avoids {x : Fin n} {Z : Finset P.Colour} (hq : 0 < q)
    (hl : ∀ i, Disjoint (L i) W) (hz : ∀ c ∈ Z, q ≤ (present P L A x c).card) :
    Disjoint Z W := by
  refine disjoint_left.mpr fun c hc hw => ?_
  obtain ⟨i,hi⟩ := card_pos.mp (hq.trans_le (hz c hc))
  exact disjoint_left.mp (hl i) (mem_filter.mp hi).2 hw

end
end ListEFL.Reference
end RefReturn

section RefRecovered
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}
variable (W : Finset P.Colour) {M p s o b e q r d g : ℕ}
    (E : Finset (Fin n)) (S : Finset ↥(base A)) (v : Fin n → P.Row → ↥(base A))

variable (H : Finset (Fin n)) (R : Fin n → Finset P.Colour)

structure Updated (M a j p o l σ q r : ℕ) : Prop where
  unchanged : ∀ x ∉ H, R x = U x
  disjoint : ∀ x, Disjoint (R x) W ∧ Disjoint G (R x)
  upper : ∀ x, G.card + 2*(R x).card ≤ M
  owners_bound : ∀ c, (owners P R c).card ≤ o+σ
  support : ∀ x, ∀ c ∈ R x, min l q ≤ (present P L A x c).card
  original : ∀ x ∉ A, M ≤ G.card+2*(R x).card + (a+(j+p)+2*removed (j+p) a j) ∧
    localError P G R L (A \ H) x ≤ (a+j+(j+p)+2*removed (j+p) a j)*(t*n) + 2*σ*t*M
  recovered : ∀ x ∈ H, M ≤ G.card+2*(R x).card+2*r+1 ∧
    (∀ c ∈ R x, q ≤ (present P L A x c).card) ∧
    localError P G R L (A \ H) x ≤ 17*r*M+2*σ*t*M

def New (M q r : ℕ) (x : Fin n) (Z : Finset P.Colour) :=
    Disjoint Z G ∧ G.card + 2*Z.card ≤ M ∧ M ≤ G.card + 2*Z.card+2*r+1 ∧
    (∀ c ∈ Z, q ≤ (present P L A x c).card) ∧
    Hold.cost (localRows P A x) L (across P U A v x) G Z ≤ 17*r*M

theorem update (hp : Prepared P G U L A W M a j p s o l) (ha : A.card ≤ σ)
    (hl : ∀ i, (L i).card = M) (hw : ∀ i, Disjoint (L i) W) (hq : 0 < q)
    (hv : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i))
    (hh : H ⊆ A) (hnew : ∀ x ∈ H, ∃ Z, New P G U L A v M q r x Z) :
    ∃ R, Updated P G U L A W H R M a j p o l σ q r := by
  have h (x) : ∃ Z, (x ∉ H → Z = U x) ∧ (x ∈ H → New P G U L A v M q r x Z) := by
    by_cases he : x ∈ H
    · obtain ⟨Z,hz⟩ := hnew x he
      exact ⟨Z,fun h => (h he).elim,fun _ => hz⟩
    · exact ⟨U x,fun _ => rfl,fun h => (he h).elim⟩
  choose R ho hn using h
  have hu (x) (hx : x ∉ A) : R x = U x := ho x (fun h => hx (hh h))
  have hmax (x) : G.card+2*(R x).card ≤ M := by
    by_cases hx : x ∈ H
    · exact (hn x hx).2.1
    · rw [ho x hx]; exact hp.upper x
  have hcost := return_cost P G L A R H hmax hl ha
  refine ⟨R,ho,?_,hmax,owner_count P U A R hu hp.max_owners ha,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ H
    · exact ⟨avoids P L A W hq hw (hn x hx).2.2.2.1,(hn x hx).1.symm⟩
    · rw [ho x hx]; exact hp.private_colours x
  · intro x c hc
    by_cases hx : x ∈ H
    · exact (min_le_right _ _).trans ((hn x hx).2.2.2.1 c hc)
    · rw [ho x hx] at hc; exact (min_le_left _ _).trans (hp.frequent x c hc)
  · intro x hx
    refine ⟨by rw [hu x hx]; exact hp.lower x hx,(hcost x).trans (Nat.add_le_add_right ?_ _)⟩
    rw [old_error P G U L A R hu hx]
    exact hp.close x hx
  · intro x hx
    have hz := hn x hx
    refine ⟨hz.2.2.1,hz.2.2.2.1,(hcost x).trans (Nat.add_le_add_right ?_ _)⟩
    rw [error_identity P G U L A v R hu hv]
    exact hz.2.2.2.2

end
end ListEFL.Reference
end RefRecovered

section RefOrganize
namespace ListEFL.Reference
open Finset
noncomputable section
variable {n t : ℕ}
variable (P : Instance n t) (G : Finset P.Colour) (U : Fin n → Finset P.Colour)
variable (L : P.Row → Finset P.Colour) (A : Finset (Fin n)) {a j l σ : ℕ}
variable (W : Finset P.Colour) {M p s o b e q r d g : ℕ}
    (E : Finset (Fin n)) (S : Finset ↥(base A)) (v : Fin n → P.Row → ↥(base A))

def Organized (M a j p o l σ q r b d : ℕ) : Prop :=
  ∃ B ⊆ S, B.card = b ∧ ∃ H ⊆ E, ∃ R,
    Updated P G U L A W H R M a j p o l σ q r ∧
    (∀ x ∈ E, b*t ≤ (holds P A v x B).card + (t+d)) ∧
    (∀ x ∈ E \ H, Hold.Cheap G (unheld P A v x B) L (across P R A v x) M q r)

theorem organize (hp : Prepared P G U L A W M a j p s o l) (ha : A.card ≤ σ)
    (hl : ∀ i, (L i).card = M) (hw : ∀ i, Disjoint (L i) W) (hq : 0 < q)
    (hv : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i))
    (he : E ⊆ A) (h : Split P G U L A E S v M b d q r) :
    Organized P G U L A W E S v M a j p o l σ q r b d := by
  classical
  obtain ⟨B,hB,hb,hh⟩ := h
  let recov x := Hold.Recovered G (localRows P A x) (unheld P A v x B) L (across P U A v x) M q r
  let H := E.filter recov
  have hH : H ⊆ E := filter_subset _ _
  have hn (x) (hx : x ∈ H) : ∃ Z, New P G U L A v M q r x Z := by
    exact Hold.occurrence G (mem_filter.mp hx).2 (filter_subset _ _)
  obtain ⟨R,hR⟩ := update P G U L A W v H hp ha hl hw hq hv (hH.trans he) hn
  refine ⟨B,hB,hb,H,hH,R,hR,fun x hx => (hh x hx).1,?_⟩
  intro x hx
  obtain ⟨he',hn'⟩ := mem_sdiff.mp hx
  have hu : across P R A v x = across P U A v x := by
    funext i
    exact hR.unchanged _ (fun hm => (mem_sdiff.mp (v x i).2).2 ((hH.trans he) hm))
  rw [hu]
  exact (hh x he').2.resolve_left (fun hr => hn' (mem_filter.mpr ⟨he',hr⟩))

variable {ε η : ℝ}

structure Margins (n t M g σ a j p s o l b d e q r : ℕ) (ε η : ℝ) : Prop
    extends Limits n t M g σ o b d e q r where
  order : 4 ≤ n
  multiplicity : 0 < t
  owners : 0 < o
  damage : 0 < a
  ceiling : (1-ε)*(t*n:ℕ) ≤ g
  max_length : M ≤ t*n
  min_length : t*n ≤ M+j
  supported : 2*(t+a+σ*t+l) ≤ t*n
  bad_count : 27*η*n*(t*n:ℕ) ≤ (σ:ℝ)*a
  removals : η*n*((t*n:ℕ):ℝ)^2 ≤ ((p*min (s+1) (t*((o+1)*o)):ℕ):ℝ)

theorem from_mixed (hm : P.Mixed ε η)
    (h : Margins n t M g σ a j p s o l b d e q r ε η) :
    ∃ A : Finset (Fin n), A.card ≤ σ ∧
      (∀ x ∉ A, t*(n-1) ≤ (P.graphStar x).card+a) ∧
      ∃ v : Fin n → P.Row → ↥(base A),
        (∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)) ∧
        ∀ (W : Finset P.Colour) (L : P.Row → Finset P.Colour),
        W.card ≤ j → (∀ i, distance (P.lists i) (L i) ≤ j) →
        (∀ i, (L i).card = M) → (∀ i, Disjoint (L i) W) →
        ∃ G U, (G.card:ℝ) ≤ (1-ε)*(t*n:ℕ) ∧ Prepared P G U L A W M a j p s o l ∧
        ∀ E ⊆ A, (∀ x ∈ E, t*(n-1) ≤ (P.graphStar x).card+d) →
        ∀ S : Finset ↥(base A), 0 < S.card → 16*b ≤ S.card →
        Organized P G U L A W E S v M a j p o l σ q r b d := by
  have hg : (1-ε)*(t*n:ℕ) ≤ M :=
    h.ceiling.trans (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans h.gap))
  obtain ⟨A,ha,hg',ht⟩ := initial P h.order h.multiplicity h.owners h.damage hm
    hg h.max_length h.min_length h.supported h.bad_count h.removals
  obtain ⟨v,hv⟩ := receiver_map P A (ha.trans_lt h.small)
  refine ⟨A,ha,hg',v,hv,?_⟩
  intro W L hw hl hlen hd
  obtain ⟨G,U,hg'',hp⟩ := ht W L hw hl
  refine ⟨G,U,hg'',hp,?_⟩
  intro E he hd' S hs hb
  exact organize P G U L A W E S v hp ha hlen hd h.positive hv he
    (assignment P G U L A W E S v h.toLimits ha hs hb hp
      (Nat.cast_le.mp (hg''.trans h.ceiling)) hlen he hd' hv)

end
end ListEFL.Reference
end RefOrganize
