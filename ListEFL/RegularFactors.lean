module

public import ListEFL.ExchangeCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FactorCount
namespace ListEFL.Factor
open Finset
noncomputable section
open Classical
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable (f g : I → V) {d t b : ℕ}

def fibre (x : V) := univ.filter fun i => f i = x
def between (X Y : Finset V) := univ.filter fun i => f i ∈ X ∧ g i ∈ Y

def Capacity (t : ℕ) := ∀ x y, ((fibre f x).filter fun i => g i = y).card ≤ t

omit [Fintype V] in
theorem cap_flip (hc : Capacity f g t) : Capacity g f t := by
  intro y x
  simpa only [fibre,filter_filter,and_comm] using hc x y

omit [Fintype V] in
theorem between_flip (X Y : Finset V) : between f g X Y = between g f Y X := by
  ext; simp [between,and_comm]

omit [Fintype V] in
theorem edge_total (X : Finset V) :
    (∑ x ∈ X, (fibre f x).card) = (univ.filter (fun i => f i ∈ X)).card := by
  exact sum_card_fiberwise_eq_card_filter _ _ _

theorem split_total (X Y : Finset V) :
    (between f g X Y).card + (between f g X Yᶜ).card = ∑ x ∈ X, (fibre f x).card := by
  rw [edge_total]
  simpa only [between,filter_filter,mem_compl] using card_filter_add_card_filter_not
    (s := univ.filter (fun i => f i ∈ X)) (fun i => g i ∈ Y)

omit [Fintype V] in
theorem upper (hc : Capacity f g t) (X Y : Finset V) :
    (between f g X Y).card ≤ X.card*(t*Y.card) := by
  have he (x : V) (_ : x ∈ X) :
      ((fibre f x).filter fun i => g i ∈ Y).card ≤ t*Y.card :=
    Exchange.traffic (fibre f x) g (hc x) Y
  have hs := sum_le_sum he
  rw [sum_const,smul_eq_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  have hh := sum_card_fiberwise_eq_card_filter
    (s := univ.filter fun i => g i ∈ Y) (t := X) f
  simpa only [between,fibre,filter_filter,and_comm] using hh.symm

theorem lower (hc : Capacity f g t) (h : ∀ x, d+b ≤ (fibre f x).card)
    (X Y : Finset V) :
    X.card*(d+b) ≤ (between f g X Yᶜ).card + X.card*(t*Y.card) := by
  have hh := sum_le_sum (s := X) (fun x _ => h x)
  rw [sum_const,smul_eq_mul,← split_total f g X Y,add_comm (between f g X Y).card] at hh
  exact hh.trans (Nat.add_le_add_left (upper f g hc X Y) _)

end
end ListEFL.Factor
end FactorCount

section FactorCut
namespace ListEFL.Factor
open Finset
noncomputable section
open Classical
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable (f g : I → V) {d t b : ℕ}

theorem numeric {x y n z : ℕ} (ht : 0 < t) (hb : 4*b ≤ d) (hn : t*n ≤ d+2*b)
    (hx : x ≤ n) (hy : y ≤ n)
    (hl : x*(d+b) ≤ z+x*(t*y))
    (hr : (n-y)*(d+b) ≤ z+(n-y)*(t*(n-x))) :
    x*d ≤ y*d + z := by
  by_cases h₁ : t*x ≤ d
  · have hh := Nat.mul_le_mul_left y h₁
    linarith only [hl,hh,Nat.zero_le (x*b)]
  by_cases h₂ : t*(n-y) ≤ d
  · have hh := Nat.mul_le_mul_left (n-x) h₂
    have hc : (n-y)*d ≤ (n-x)*d + z := by
      linarith only [hr,hh,Nat.zero_le ((n-y)*b)]
    rw [Nat.sub_mul,Nat.sub_mul] at hc
    have := Nat.mul_le_mul_right d hx
    have := Nat.mul_le_mul_right d hy
    omega
  have h₃ : x ≤ n := hx
  have h₄ : t*y < 2*b := by
    rw [Nat.mul_sub] at h₂
    omega
  have h₅ : 2*y ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [mul_left_comm]
    omega
  have h₆ := Nat.mul_le_mul_left y
    ((Nat.mul_le_mul_left t h₃).trans hn)
  have h₇ := Nat.mul_le_mul_right b h₅
  linarith only [hl,h₆,h₇]

theorem factor_cut (ht : 0 < t) (hb : 4*b ≤ d) (hn : t*Fintype.card V ≤ d+2*b)
    (hc : Capacity f g t) (hf : ∀ x, d+b ≤ (fibre f x).card)
    (hg : ∀ y, d+b ≤ (fibre g y).card) (X Y : Finset V) :
    (between f g X Y).card ≤ (∑ x ∈ X, ((fibre f x).card-d)) + Y.card*d := by
  have hr := lower g f (cap_flip f g hc) hg Yᶜ Xᶜ
  rw [compl_compl,between_flip,card_compl,card_compl] at hr
  have h := numeric ht hb hn (card_le_univ X) (card_le_univ Y) (lower f g hc hf X Y) hr
  have hh := split_total f g X Y
  have he : (∑ x ∈ X, ((fibre f x).card-d)) + X.card*d =
      ∑ x ∈ X, (fibre f x).card := by
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_congr rfl fun x _ => Nat.sub_add_cancel ((Nat.le_add_right _ _).trans (hf x))
  omega

end
end ListEFL.Factor
end FactorCut

section FactorSelect
namespace ListEFL.Factor
open Finset
noncomputable section
open Classical
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable (f g : I → V) {d t b : ℕ}

def copies (i : I) : Finset (V ⊕ V) := {Sum.inl (f i), Sum.inr (g i)}
def budget (d : ℕ) : V ⊕ V → ℕ := Sum.elim (fun x => (fibre f x).card - d) (fun _ => d)

theorem cuts (ht : 0 < t) (hb : 4*b ≤ d) (hn : t*Fintype.card V ≤ d+2*b)
    (hc : Capacity f g t) (hf : ∀ x, d+b ≤ (fibre f x).card)
    (hg : ∀ y, d+b ≤ (fibre g y).card) (S : Finset (V ⊕ V)) :
    Orientation.inside (copies f g) S ≤ ∑ v ∈ S, budget f d v := by
  let X := univ.filter fun x => Sum.inl x ∈ S
  let Y := univ.filter fun y => Sum.inr y ∈ S
  have he : Orientation.inside (copies f g) S = (between f g X Y).card := by
    refine congrArg card (filter_congr ?_)
    intro i _
    simp [copies,X,Y,insert_subset_iff]
  have hs : (∑ v ∈ S, budget f d v) = ∑ v, if v ∈ S then budget f d v else 0 := by
    rw [sum_ite_mem,univ_inter]
  rw [he,hs,Fintype.sum_sum_type]
  simpa only [X,Y,budget,Sum.elim_inl,Sum.elim_inr,← sum_filter,sum_const,
    smul_eq_mul] using factor_cut f g ht hb hn hc hf hg X Y

theorem budget_sum (hf : ∀ x, d+b ≤ (fibre f x).card) :
    ∑ v, budget f d v = Fintype.card I := by
  rw [Fintype.sum_sum_type]
  change (∑ x, ((fibre f x).card - d)) + (∑ _x : V, d) = _
  rw [← sum_add_distrib,sum_congr rfl (show ∀ x ∈ univ, (fibre f x).card-d+d =
    (fibre f x).card from fun x _ => Nat.sub_add_cancel ((Nat.le_add_right _ _).trans (hf x))),
    edge_total]
  simp

/-- The two copies of the vertex set have different quotas. Assigning a
row to its left endpoint discards it. Assigning it to the right keeps it. -/
theorem select (ht : 0 < t) (hb : 4*b ≤ d) (hn : t*Fintype.card V ≤ d+2*b)
    (hc : Capacity f g t) (hf : ∀ x, d+b ≤ (fibre f x).card)
    (hg : ∀ y, d+b ≤ (fibre g y).card) :
    ∃ T : Finset I, (∀ x, (T.filter fun i => f i = x).card = d) ∧
      ∀ y, (T.filter fun i => g i = y).card = d := by
  obtain ⟨o,ho,hq⟩ := Orientation.quotas (copies f g) (budget f d)
    (budget_sum f hf) (cuts f g ht hb hn hc hf hg)
  have hh (i) : o i = Sum.inl (f i) ∨ o i = Sum.inr (g i) := by
    simpa [copies] using ho i
  let T := univ.filter fun i => o i = Sum.inr (g i)
  refine ⟨T,fun x => ?_,fun y => ?_⟩
  · have he : ((fibre f x).filter fun i => o i ≠ Sum.inr (g i)) =
        univ.filter (fun i => o i = Sum.inl x) := by
      ext i
      simp only [fibre,mem_filter,mem_univ,true_and]
      rcases hh i with h|h <;> simp [h]
    have ha : (T.filter fun i => f i = x) =
        (fibre f x).filter (fun i => o i = Sum.inr (g i)) := by
      ext; simp [T,fibre,and_comm]
    have h₁ := card_filter_add_card_filter_not (s := fibre f x) (fun i => o i = Sum.inr (g i))
    rw [← ha,he,hq] at h₁
    change _ + ((fibre f x).card - d) = _ at h₁
    have := hf x
    omega
  · have he : (T.filter fun i => g i = y) = univ.filter (fun i => o i = Sum.inr y) := by
      ext i
      simp only [T,mem_filter,mem_univ,true_and]
      rcases hh i with h|h <;> simp [h]
    rw [he,hq]
    rfl

end
end ListEFL.Factor
end FactorSelect

section FactorArcs
namespace ListEFL.Factor
open Finset
noncomputable section
open Classical
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable (f g : I → V) {d t b : ℕ}

variable (A : Finset V) (E : V → Finset I) (u : V → I → V)

abbrev Arc := {p : V × I // p.1 ∈ A ∧ p.2 ∈ E p.1}

structure Frame : Prop where
  target : ∀ x ∈ A, ∀ i ∈ E x, u x i ∈ A
  closed : ∀ x ∈ A, ∀ i ∈ E x, i ∈ E (u x i)
  back : ∀ x ∈ A, ∀ i ∈ E x, u (u x i) i = x

variable (H : Frame A E u) (T : Finset (Arc A E))

def left (a : Arc A E) : ↥A := ⟨a.1.1,a.2.1⟩

def right (H : Frame A E u) (a : Arc A E) : ↥A :=
  ⟨u a.1.1 a.1.2,H.target _ a.2.1 _ a.2.2⟩

def out (x : V) := (T.filter fun p => p.1.1 = x).image fun p => p.1.2

omit [Fintype I] [Fintype V] in
theorem out_sub (x : V) : out A E T x ⊆ E x := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  rw [← (mem_filter.mp hp).2]
  exact p.2.2

omit [Fintype I] [Fintype V] in
theorem out_mem {x : V} {i : I} (hx : x ∈ A) (hi : i ∈ E x) :
    i ∈ out A E T x ↔ (⟨(x,i),hx,hi⟩ : Arc A E) ∈ T := by
  constructor
  · intro hm
    obtain ⟨p,hp,he⟩ := mem_image.mp hm
    obtain ⟨hh,hy⟩ := mem_filter.mp hp
    have h : p = ⟨(x,i),hx,hi⟩ := Subtype.ext (Prod.ext hy he)
    rwa [← h]
  · exact fun h => mem_image.mpr ⟨⟨(x,i),hx,hi⟩,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

omit [Fintype I] [Fintype V] in
theorem left_card (x : ↥A) :
    (T.filter fun i => left A E i = x).card = (out A E T x).card := by
  have he : (T.filter fun i => left A E i = x) = T.filter (fun p => p.1.1 = x.1) := by
    exact filter_congr fun _ _ => Subtype.ext_iff
  rw [he,out]
  symm
  refine card_image_of_injOn ?_
  intro p hp q hq hh
  exact Subtype.ext (Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) hh)

theorem out_univ (x : ↥A) : out A E univ x = E x :=
  Subset.antisymm (out_sub A E univ _) (fun _ hi =>
    (out_mem A E univ x.2 hi).mpr (mem_univ _))

def rev (H : Frame A E u) (a : Arc A E) : Arc A E :=
  ⟨(u a.1.1 a.1.2,a.1.2),H.target _ a.2.1 _ a.2.2,H.closed _ a.2.1 _ a.2.2⟩

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem rev_rev (a : Arc A E) : rev A E u H (rev A E u H a) = a :=
  Subtype.ext (Prod.ext (H.back _ a.2.1 _ a.2.2) rfl)

end
end ListEFL.Factor
end FactorArcs

section FactorFrame
namespace ListEFL.Factor
open Finset
noncomputable section
open Classical
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
variable (f g : I → V) {d t b : ℕ}

variable (A : Finset V) (E : V → Finset I) (u : V → I → V)

variable (H : Frame A E u) (T : Finset (Arc A E))

omit [Fintype I] [Fintype V] in
theorem right_card (x : ↥A) :
    (T.filter fun i => right A E u H i = x).card =
      (out A E (T.image (rev A E u H)) x).card := by
  rw [← left_card]
  have he : (T.image (rev A E u H)).filter (fun p => left A E p = x) =
      (T.filter fun p => right A E u H p = x).image (rev A E u H) := by
    rw [filter_image]
    rfl
  rw [he,card_image_of_injective _ (Function.LeftInverse.injective (rev_rev A E u H))]

theorem full_right (x : ↥A) : (fibre (right A E u H) x).card = (E x).card := by
  have he : univ.image (rev A E u H) = univ := by
    exact eq_univ_iff_forall.mpr fun p =>
      mem_image.mpr ⟨_,mem_univ _,rev_rev A E u H p⟩
  rw [fibre,right_card,he,out_univ]

theorem frame_capacity (hc : ∀ x ∈ A, ∀ y, ((E x).filter (fun i => u x i = y)).card ≤ t) :
    Capacity (left A E) (right A E u H) t := by
  intro x y
  refine le_trans (card_le_card_of_injOn (fun p : Arc A E => p.1.2) ?_ ?_) (hc x x.2 y)
  · intro p hp
    obtain ⟨hp,hy⟩ := mem_filter.mp hp
    have hx : p.1.1 = x.1 := congrArg Subtype.val (mem_filter.mp hp).2
    rw [← hx]
    exact mem_filter.mpr ⟨p.2.2,congrArg Subtype.val hy⟩
  · intro p hp q hq he
    have h : left A E p = left A E q :=
      (mem_filter.mp (mem_filter.mp hp).1).2.trans (mem_filter.mp (mem_filter.mp hq).1).2.symm
    exact Subtype.ext (Prod.ext (congrArg Subtype.val h) he)

include H in
theorem frame_regular (ht : 0 < t) (hb : 4*b ≤ d) (hn : t*A.card ≤ d+2*b)
    (hc : ∀ x ∈ A, ∀ y, ((E x).filter (fun i => u x i = y)).card ≤ t)
    (hd : ∀ x ∈ A, d+b ≤ (E x).card) :
    ∃ T : Finset (Arc A E), (∀ x ∈ A, (out A E T x).card = d) ∧
      ∀ x ∈ A, (out A E (T.image (rev A E u H)) x).card = d := by
  have hl (x : ↥A) : d+b ≤ (fibre (left A E) x).card := by
    rw [fibre,left_card,out_univ]
    exact hd x x.2
  have hr (x : ↥A) : d+b ≤ (fibre (right A E u H) x).card := by
    rw [full_right]
    exact hd x x.2
  obtain ⟨T,hT,hU⟩ := select _ _ ht hb (by simpa using hn)
    (frame_capacity A E u H hc) hl hr
  exact ⟨T,fun x hx => (left_card A E T ⟨x,hx⟩).symm.trans (hT _),
    fun x hx => (right_card A E u H T ⟨x,hx⟩).symm.trans (hU _)⟩

end
end ListEFL.Factor
end FactorFrame

section NearRegularNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem regular_room : (((s.t + s.irregular) + s.peak) + ((3 * s.t) * s.nearGap)) ≤ s.loadMax :=
  (((((((s.tU.shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (7*s.K)).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((s.num 3).times s.tU).times (s.upper 0 1 (10*s.K+1))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem regular_degree : (12 * s.loadMax) ≤ (s.t * s.n) :=
  (((s.num 12).times (s.upper 1 1 (2*s.K))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem regular_near : (4 * s.loadMax) ≤ s.touchError :=
  (((s.num 4).times (s.upper 1 1 (2*s.K))).lt (s.lower 1 1 (1*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem regular_many : (1000 * s.nearGap) ≤ s.n :=
  (((s.num 1000).times (s.upper 0 1 (10*s.K+1))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearRegularNumbers

section NearRegular
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

def regularity := s.t*s.n - 4*s.loadMax

def availableRows (W : Finset (Fin s.n)) (x : Fin s.n) :=
  cutRows s P M x (P.graphStar x) Wᶜ

theorem eligible {W : Finset (Fin s.n)} :
    i ∈ availableRows s P M W x ↔
      i ∈ P.graphStar x ∧ Exchange.free M i ∧ far s P x i ∈ W := by
  simp [availableRows,cutRows]

theorem eligible_frame (W : Finset (Fin s.n)) :
    Factor.Frame W (availableRows s P M W) (far s P) := by
  refine ⟨fun _ _ _ h => ((eligible s P M).mp h).2.2,?_,
    fun _ _ _ h => (far_back s P ((eligible s P M).mp h).1).2⟩
  intro x hx i hi
  obtain ⟨hi,hf,_⟩ := (eligible s P M).mp hi
  obtain ⟨hg,he⟩ := far_back s P hi
  exact (eligible s P M).mpr ⟨hg,hf,he.symm ▸ hx⟩

include ho hs in
theorem reached_outside (hx : x ∈ Reach) : x ∉ J.X :=
  (reached_account s P J H g e M A ho hs (mem_filter.mp hx).2).1

include hq ho hs hL in
theorem eligible_degree (hx : x ∈ Reach) :
    regularity s + 2*s.loadMax ≤ (availableRows s P M (Reach) x).card := by
  have h₁ := star_large s P J (reached_outside s P J H g e M A ho hs hx)
  have h₂ := cut_cost s P J H g e M x (Subset.rfl : P.graphStar x ⊆ P.graphStar x) (Reach)ᶜ
  have hd := (load_bounds s P J H g R e M hq ho).2.1 x
  have hl : ((Reach)ᶜ).card ≤ 3*s.nearGap := by
    rw [card_compl,Fintype.card_fin];omega
  have hh := Nat.mul_le_mul_right s.t hl
  rw [mul_assoc,mul_comm s.nearGap,← mul_assoc] at hh
  have := s.regular_room
  have := s.regular_degree
  unfold availableRows regularity
  omega

include hq ho hs hL in
theorem pick_factor :
    ∃ T : Finset (Factor.Arc (Reach) (availableRows s P M (Reach))),
      (∀ x ∈ Reach, (Factor.out (Reach) (availableRows s P M (Reach)) T x).card = regularity s) ∧
      ∀ x ∈ Reach, (Factor.out (Reach) (availableRows s P M (Reach))
        (T.image (Factor.rev _ _ _ (eligible_frame s P M (Reach)))) x).card = regularity s := by
  have hh : (Reach).card ≤ s.n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have h₁ := Nat.mul_le_mul_left s.t hh
  have h₂ := s.regular_degree
  refine Factor.frame_regular _ _ _ (eligible_frame s P M (Reach)) s.mul
    (b := 2*s.loadMax) (by unfold regularity;omega) (by unfold regularity;omega)
    ?_ (fun _ hx => eligible_degree s P J H g R e M A hq ho hs hL hx)
  intro x _ y
  exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (far_bound s P x y)

end
end ListEFL.Near
end NearRegular

section NearSelected
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

theorem incoming_rev (W : Finset (Fin s.n)) (T : Finset (Factor.Arc W (availableRows s P M W)))
    (x : Fin s.n) :
    incomingRows s P (Factor.out W (availableRows s P M W) T) x =
      Factor.out W (availableRows s P M W)
        (T.image (Factor.rev _ _ _ (eligible_frame s P M W))) x := by
  let E := availableRows s P M W
  let q := Factor.rev W E (far s P) (eligible_frame s P M W)
  ext i
  constructor
  · intro hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    obtain ⟨p,hp,he⟩ := mem_image.mp hg
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    refine mem_image.mpr ⟨q p,mem_filter.mpr ⟨mem_image_of_mem q hp,?_⟩,he⟩
    change far s P p.1.1 p.1.2 = x
    rw [hx,he,(far_back s P hi).2]
  · intro hi
    obtain ⟨p,hp,he⟩ := mem_image.mp hi
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    have hg : i ∈ P.graphStar x := by
      rw [← hx,← he]
      exact ((eligible s P M).mp p.2.2).1
    refine mem_filter.mpr ⟨hg,mem_image.mpr ⟨q p,mem_filter.mpr ⟨?_,?_⟩,he⟩⟩
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      change q (q a) ∈ T
      rw [show q (q a) = a from Factor.rev_rev _ _ _ (eligible_frame s P M W) a]
      exact ha
    · change far s P p.1.1 p.1.2 = _
      rw [hx,he]

structure Selected (W : Finset (Fin s.n)) : Prop where
  rows : ∀ x, G x ⊆ P.graphStar x
  source : ∀ x, ∀ i ∈ G x, x ∈ W
  target : ∀ x, ∀ i ∈ G x, far s P x i ∈ W
  unused : ∀ x, ∀ i ∈ G x, Exchange.free M i
  outgoing : ∀ x ∈ W, (G x).card = regularity s
  incoming : ∀ x ∈ W, (incomingRows s P G x).card = regularity s

variable {W : Finset (Fin s.n)} (hW : Selected s P M G W)

include hW in
theorem Selected.in_bound (x : Fin s.n) : (incomingRows s P G x).card ≤ regularity s := by
  by_cases hx : x ∈ W
  · exact (hW.incoming x hx).le
  have hh : incomingRows s P G x = ∅ := by
    refine eq_empty_of_forall_notMem fun i hi => hx ?_
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    exact (far_back s P hi).2 ▸ hW.target _ i hg
  simp [hh]

include hq ho hs hL in
theorem select_regular : ∃ G, Selected s P M G (Reach) := by
  obtain ⟨T,ht,hu⟩ := pick_factor s P J H g R e M A hq ho hs hL
  let G := Factor.out (Reach) (availableRows s P M (Reach)) T
  have hh (x) (i) (hi : i ∈ G x) :=
    (eligible s P M).mp (Factor.out_sub _ _ T x hi)
  refine ⟨G,fun x _ hi => (hh x _ hi).1,?_,fun _ _ hi => (hh _ _ hi).2.2,
    fun _ _ hi => (hh _ _ hi).2.1,ht,?_⟩
  · intro x i hi
    obtain ⟨p,hp,_⟩ := mem_image.mp hi
    exact (mem_filter.mp hp).2 ▸ p.2.1
  · intro x hx
    unfold G
    rw [incoming_rev]
    exact hu x hx

end
end ListEFL.Near
end NearSelected

section NearLowerNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem prior_limit : ((((((s.irregular + (s.sigma * s.t)) + s.peak) + s.irregular) + s.deviation) + s.del0) + 1) ≤ s.uniformLoss :=
  ((((((((((((((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (7*s.K)).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (8*s.K)).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (300*s.K)).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (6*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem dark_room : (2 * ((s.sigma + (6 * s.nearGap)) * s.t)) ≤ s.dark :=
  (((s.num 2).times ((((s.upper 0 1 (155*s.K)).shift 0 1 0 (10*s.K+1) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 6).times (s.upper 0 1 (10*s.K+1))).shift 0 1 0 (10*s.K+1) (by decide) (by decide) (by have := s.depth; omega))).times s.tU)).lt (s.lower 1 1 (10*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem bad_receivers : ((s.sigma + s.pool) * s.t) ≤ s.trialLoss :=
  (((((s.upper 0 1 (155*s.K)).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (12*s.K)).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega))).times s.tU).lt (s.lower 1 1 (11*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem dead_room : (s.totalNeed * s.t) ≤ (s.trialLoss * (s.t * s.n)) :=
  (((s.upper 1 2 (280*s.K)).times s.tU).lt ((s.lower 1 1 (11*s.K) (by have := s.depth; omega)).times (s.tL.times s.nL))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem extra_room : (s.deviation + s.t) ≤ s.trialLoss :=
  ((((s.upper 1 1 (300*s.K)).shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (11*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem trial_dark : (4000 * s.trialLoss) ≤ s.dark :=
  (((s.num 4000).times (s.upper 1 1 (11*s.K))).lt (s.lower 1 1 (10*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem many_regular : 100000 ≤ s.n :=
  ((s.num 100000).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem row_demand : (400 * s.loadMax) ≤ (s.t * s.n) :=
  (((s.num 400).times (s.upper 1 1 (2*s.K))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearLowerNumbers

section NearTargets
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

/-- All infrequent outside colours already present at x. The priority
colours used to choose the extra demands form a subset. -/
def infrequent (x : Fin s.n) := (earlier s P J H g x \ J.C).filter fun c =>
  10*visits P J.L x c ≤ s.t*s.n

def boost := if J.X = ∅ ∧ 0 < margin s P J then eighth s P J else 0

def liftAt (x : Fin s.n) (i : P.Row) :=
  if boost s P J ≤ short s P J x i then boost s P J else 0

def savedAt (x : Fin s.n) (i : P.Row) := (infrequent s P J H g x \ J.L i).card

def penalty (x : Fin s.n) (i : P.Row) :=
  (offers s P J x i ∩ earlier s P J H g (far s P x i)).card

def targetAt (x : Fin s.n) (i : P.Row) :=
  K x + spare s P x + liftAt s P J x i + savedAt s P J H g x i

def budgetAt (x : Fin s.n) :=
  K x + spare s P x + boost s P J + (infrequent s P J H g x).card

theorem lift_small (x : Fin s.n) (i : P.Row) :
    liftAt s P J x i ≤ short s P J x i ∧ liftAt s P J x i ≤ boost s P J := by
  unfold liftAt
  split <;> omega

theorem target_le (x : Fin s.n) (i : P.Row) :
    targetAt s P J H g e M A x i ≤ budgetAt s P J H g e M A x :=
  Nat.add_le_add (Nat.add_le_add_left (lift_small s P J x i).2 _) (card_le_card sdiff_subset)

theorem boost_bound : boost s P J ≤ s.deviation + s.del0 + 1 := by
  unfold boost
  split
  · exact eighth_limit s P J
  · exact Nat.zero_le _

theorem rare_block (x : Fin s.n) : infrequent s P J H g x ⊆ B₀ x := by
  intro c hc
  obtain ⟨ha,hb⟩ := mem_sdiff.mp (mem_filter.mp hc).1
  exact mem_union_left _ (mem_sdiff.mpr ⟨ha,fun h => hb (mem_filter.mp h).1⟩)

include hq in
theorem priority_sub (hx : x ∉ J.X) : Z x ⊆ infrequent s P J H g x := by
  intro c hc
  have hh := saved_rare s P J H g R hq.colour hx hc
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨saved_sub s P J H g R hq.colour x hc,hh.1⟩,hh.2⟩

include hq ho hs in
theorem budget_le (hx : x ∈ Reach) : budgetAt s P J H g e M A x ≤ s.uniformLoss := by
  obtain ⟨hX,hK,_⟩ := reached_account s P J H g e M A ho hs (mem_filter.mp hx).2
  have ht : (infrequent s P J H g x).card ≤ height P x + J.X.card*s.t :=
    (card_le_card ((filter_subset _ _).trans sdiff_subset)).trans (pointwise s P J H g x hX)
  have ha := spare_limit s P J hX
  rw [J.exceptional_eq] at hX
  have hb := (regular P J.L J.C hX).1
  have := (scarcity P x).1
  have := Nat.mul_le_mul_right s.t J.small
  have := hq.peak x
  have := boost_bound s P J
  have := s.prior_limit
  unfold budgetAt
  omega

end
end ListEFL.Near
end NearTargets

section NearTrialLower
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

local notation "rareAt" => infrequent s P J H g
local notation "post" => earlier s P J H g
local notation "capAt" => targetAt s P J H g e M A
local notation "billAt" => penalty s P J H g
variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))

theorem available_charge (x : Fin s.n) (i : P.Row) :
    (offers s P J x i).card + savedAt s P J H g x i ≤
      (N₀ x i).card + billAt x i + (B₀ x).card := by
  let O := offers s P J x i
  let B := B₀ x
  let Y := post (far s P x i)
  have hh : O ⊆ N₀ x i ∪ (O ∩ Y) ∪ (O ∩ B) := by
    intro c hc
    by_cases hb : c ∈ B
    · exact mem_union_right _ (mem_inter.mpr ⟨hc,hb⟩)
    by_cases hy : c ∈ Y
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hc,hy⟩))
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr
      ⟨hc,fun h => (mem_union.mp h).elim hb hy⟩))
  have hb := (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have he : (O ∩ B).card + savedAt s P J H g x i ≤ B.card := by
    have hd : Disjoint (O ∩ B) (rareAt x \ J.L i) :=
      disjoint_left.mpr fun _ hc hn =>
        (mem_sdiff.mp hn).2 (mem_sdiff.mp (mem_inter.mp hc).1).1
    rw [savedAt,← card_union_of_disjoint hd]
    exact card_le_card (union_subset inter_subset_right
      (sdiff_subset.trans (rare_block s P J H g e M A x)))
  change O.card + _ ≤ _ + (O ∩ Y).card + B.card
  omega

include ho hs in
theorem candidate_bound (hx : x ∈ Reach) (i : P.Row) :
    capAt x i ≤ (N₀ x i).card + billAt x i + bonus s P J e x := by
  have ht := (reached_account s P J H g e M A ho hs (mem_filter.mp hx).2).2.2
  have hu := offers_exact s P J x i
  have he := available_charge s P J H g e M A x i
  have hh := (lift_small s P J x i).1
  unfold targetAt
  omega

include ho hs in
theorem candidate_shortfall (hx : x ∈ Reach) (i : P.Row) :
    capAt x i - (N₀ x i).card ≤ billAt x i + bonus s P J e x := by
  have := candidate_bound s P J H g e M A ho hs hx i
  omega

theorem out_total (f : Fin s.n → ℕ)
    {W : Finset (Fin s.n)} (hw : Selected s P M G W) :
    ∑ x, ∑ _i ∈ G x, f x = regularity s * ∑ x ∈ W, f x := by
  rw [← sum_subset (subset_univ W) (f := fun x => ∑ _i ∈ G x, f x)
    (fun x _ hn => sum_eq_zero fun i hi => (hn (hw.source x i hi)).elim),mul_sum]
  exact sum_congr rfl fun x hx => by rw [sum_const,smul_eq_mul,hw.outgoing _ hx]

end
end ListEFL.Near
end NearTrialLower

section NearGains
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

local notation "rareAt" => infrequent s P J H g
local notation "post" => earlier s P J H g
local notation "capAt" => targetAt s P J H g e M A
local notation "billAt" => penalty s P J H g
variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))

theorem dense_degree : 99*(s.t*s.n) ≤ 100*regularity s := by
  have := s.row_demand
  unfold regularity
  omega

theorem infrequent_sum (x : Fin s.n) :
    10*(∑ i ∈ P.graphStar x, (J.L i ∩ rareAt x).card) ≤ (rareAt x).card*(s.t*s.n) := by
  rw [sum_cards_by_columns _ _ (rareAt x) (fun _ _ => inter_subset_right),
    mul_sum,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun c hc => le_trans (Nat.mul_le_mul_left 10 (card_le_card ?_))
    (show 10*visits P J.L x c ≤ _ from (mem_filter.mp hc).2)
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_inter.mp (mem_filter.mp hi).2).1⟩

include hg in
theorem saving_point (hx : x ∈ Reach) :
    8*((rareAt x).card*(s.t*s.n)) ≤ 10*(∑ i ∈ G x, savedAt s P J H g x i) := by
  have he (i) (_ : i ∈ G x) :
      savedAt s P J H g x i + (J.L i ∩ rareAt x).card = (rareAt x).card := by
    rw [savedAt,inter_comm,card_sdiff_add_card_inter]
  have hh := sum_congr rfl he
  rw [sum_add_distrib,sum_const,smul_eq_mul,hg.outgoing _ hx] at hh
  have hs := (Nat.mul_le_mul_left 10 (sum_le_sum_of_subset (hg.rows x))).trans
    (infrequent_sum s P J H g x)
  have ht := Nat.mul_le_mul_right (rareAt x).card (dense_degree s)
  linarith only [hh,hs,ht,Nat.zero_le ((rareAt x).card*(s.t*s.n))]

include hg in
theorem saving_total :
    8*((∑ x ∈ Reach, (rareAt x).card)*(s.t*s.n)) ≤
      10*(∑ x, ∑ i ∈ G x, savedAt s P J H g x i) := by
  rw [sum_mul,mul_sum]
  refine (sum_le_sum (fun x hx => saving_point s P J H g e M A G hg hx)).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))

include hq ho hs in
theorem boost_bad (hx : x ∈ Reach) (hb : 0 < boost s P J) :
    250*(badRows s P J x).card ≤ s.t*s.n := by
  unfold boost at hb
  split at hb
  next hh =>
    obtain ⟨hX,hK,_⟩ := reached_account s P J H g e M A ho hs (mem_filter.mp hx).2
    have hp : 0 < need s P J H g e x := ((mem_filter.mp hx).2).trans_le hK
    have ht := (need_eq s P J H g e hp).2
    have he : e x ≤ eighth s P J := by
      by_cases hi : 0 < e x
      · exact (hq.extras.none hh.1 x (mem_filter.mpr ⟨mem_univ _,hi⟩)).1
      · omega
    have := credit_limit s P J x
    unfold bonus at ht
    exact bad_bound s P J x hh.2 (by omega)
  · omega

include hq ho hs hg in
theorem boost_point (hx : x ∈ Reach) :
    8*(boost s P J*(s.t*s.n)) ≤
      10*(∑ i ∈ incomingRows s P G x, liftAt s P J (far s P x i) i) := by
  rcases Nat.eq_zero_or_pos (boost s P J) with h|h
  · simp [h]
  have hl : boost s P J ≤ eighth s P J := by unfold boost;split <;> omega
  let U := incomingRows s P G x
  let V := U \ badRows s P J x
  have h₁ : U.card ≤ V.card + (badRows s P J x).card :=
    (card_sdiff_add_card_inter _ _).ge.trans (Nat.add_le_add_left
      (card_le_card inter_subset_right) _)
  have h₂ := boost_bad s P J H g R e M A hq ho hs hx h
  have h₃ : U.card = regularity s := hg.incoming _ hx
  have h₄ := dense_degree s
  have hh : 8*(s.t*s.n) ≤ 10*V.card := by omega
  have he (i) (hi : i ∈ V) : boost s P J ≤ liftAt s P J (far s P x i) i := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    have hb : eighth s P J ≤ short s P J (far s P x i) i :=
      le_of_not_gt fun ht => hn (mem_filter.mpr ⟨(mem_filter.mp hi).1,ht⟩)
    rw [liftAt,ite_eq_left (hl.trans hb)]
  have ht := (sum_le_sum he).trans (sum_le_sum_of_subset (show V ⊆ U from sdiff_subset))
  rw [sum_const,smul_eq_mul] at ht
  rw [mul_comm (boost s P J),← mul_assoc]
  exact (Nat.mul_le_mul_right _ hh).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ ht)

include hq ho hs hg in
theorem boost_total :
    8*((Reach).card * boost s P J * (s.t*s.n)) ≤
      10*(∑ x, ∑ i ∈ G x, liftAt s P J x i) := by
  have he := sum_le_sum (s := Reach) fun _ hx =>
    boost_point s P J H g R e M A hq ho hs G hg hx
  rw [sum_const,smul_eq_mul,← mul_sum] at he
  rw [oriented s P G hg.rows,mul_assoc (Reach).card,mul_left_comm]
  exact he.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))

end
end ListEFL.Near
end NearGains

section NearCrossNames
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

local notation "rareAt" => infrequent s P J H g
local notation "post" => earlier s P J H g
local notation "capAt" => targetAt s P J H g e M A
local notation "billAt" => penalty s P J H g
variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))

def fringe := initial s P J H \ core s P J
def crossing (x : Fin s.n) := used P (fringe s P J H) g x
def reserveVertices := H.A ∪ H.B.image Subtype.val

theorem fringe_row (hi : i ∈ fringe s P J H) :
    i ∈ graphRows P.edges univ ∧ (P.edges i ∩ J.X).Nonempty :=
  nonmain P H.A J.X (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2

theorem cross_size (hx : x ∉ J.X) : (crossing s P J H g x).card ≤ J.X.card*s.t := by
  have hh : star P.edges (fringe s P J H) x ⊆ J.X.biUnion (P.pairRows x) := by
    intro i hi
    obtain ⟨hi,hx'⟩ := mem_star.mp hi
    obtain ⟨hg,y,hy⟩ := fringe_row s P J H hi
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    have hxy : x ≠ y := fun h => hx (h.symm ▸ hy')
    refine mem_biUnion.mpr ⟨y,hy',?_⟩
    rw [Instance.pairRows,ite_eq_right hxy]
    exact mem_filter.mpr ⟨mem_star.mpr ⟨hg,hx'⟩,hy⟩
  refine card_image_le.trans ((card_le_card hh).trans (card_biUnion_le.trans ?_))
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => P.pairRows_card _ _

include hq in
theorem cross_support (c : P.Colour) :
    (names P J.X (fringe s P J H) g c).card ≤ J.X.card := by
  let L := col P (fringe s P J H) g c
  have hu (i) (hi : i ∈ L) : Higher.outside P.edges J.X i ≤ 1 := by
    obtain ⟨hg,hh⟩ := fringe_row s P J H (mem_filter.mp hi).1
    have : (P.edges i).card = 2 := (mem_filter.mp hg).2
    have : 0 < Higher.inside P.edges J.X i := card_pos.mpr hh
    have := Higher.partition P.edges J.X i
    omega
  have hs := sum_le_sum hu
  rw [sum_const,smul_eq_mul,mul_one] at hs
  refine (Earlier.column P J.X (fringe s P J H) g c).trans (hs.trans ?_)
  have hv : Valid P J.L (fringe s P J H) g :=
    ⟨fun i hi => hq.colour.placed.valid.listed i (mem_sdiff.mp hi).1,
      fun i hi j hj => hq.colour.placed.valid.proper i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1⟩
  have hm : L ⊆ J.X.biUnion (star P.edges L) := by
    intro i hi
    obtain ⟨y,hy⟩ := (fringe_row s P J H (mem_filter.mp hi).1).2
    obtain ⟨he,hx⟩ := mem_inter.mp hy
    exact mem_biUnion.mpr ⟨y,hx,mem_star.mpr ⟨hi,he⟩⟩
  have hb := sum_le_sum (s := J.X) fun x _ => at_most_one P J.L _ g hv c x
  rw [sum_const,smul_eq_mul,mul_one] at hb
  exact (card_le_card hm).trans (card_biUnion_le.trans hb)

theorem reserve_size : (reserveVertices s P J H).card ≤ s.sigma + s.pool :=
  (card_union_le _ _).trans (Nat.add_le_add H.small (card_image_le.trans_eq H.count))

end
end ListEFL.Near
end NearCrossNames

section NearCrossGuard
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

local notation "rareAt" => infrequent s P J H g
local notation "post" => earlier s P J H g
local notation "capAt" => targetAt s P J H g e M A
local notation "billAt" => penalty s P J H g
variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))

include hq in
theorem cross_rare (hx : x ∉ reserveVertices s P J H) (hc : c ∈ crossing s P J H g x)
    (hn : c ∉ J.C) : c ∈ rareAt x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨hi,he⟩ := mem_star.mp hi
  obtain ⟨hi,hm⟩ := mem_sdiff.mp hi
  have hp : g i ∈ post x :=
    mem_image.mpr ⟨i,mem_star.mpr ⟨hi,he⟩,rfl⟩
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,hn⟩,?_⟩
  have ha : x ∉ H.A := fun h => hx (mem_union_left _ h)
  rcases mem_union.mp hi with hi|hi
  · have hl := (mem_union.mp hi).resolve_left hm
    exact (ha ((mem_filter.mp hl).2.1 he)).elim
  obtain ⟨y,hy,hi⟩ := mem_biUnion.mp hi
  rw [P.edge_eq_pair (H.ends y i hi),mem_insert,mem_singleton] at he
  have hv : x = (H.v y i).val :=
    he.resolve_left (fun h => ha (h.symm ▸ H.split.sub hy))
  have hb : H.v y i ∉ H.B := fun h =>
    hx (mem_union_right _ (mem_image.mpr ⟨H.v y i,h,hv.symm⟩))
  have hg := hq.colour.placed.guarded y hy i (mem_filter.mpr ⟨hi,hb⟩)
  rw [← hv] at hg
  by_contra hu
  exact hg (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,by omega⟩)

def crossLoss (x : Fin s.n) (i : P.Row) :=
  (dead s P J x ∩ crossing s P J H g (far s P x i)).card

include hq in
theorem cross_column (x : Fin s.n) (U : Finset P.Row)
    (hu : U ⊆ P.graphStar x) (hx : ∀ i ∈ U, far s P x i ∉ J.X) :
    (∑ i ∈ U, crossLoss s P J H g x i) ≤ J.X.card*s.t*(dead s P J x).card := by
  refine sum_cards_le U (fun i => dead s P J x ∩ crossing s P J H g (far s P x i))
    (dead s P J x) (fun _ _ => inter_subset_left) ?_
  intro c _
  refine le_trans (card_le_card ?_) ((far_count s P x
    (names P J.X (fringe s P J H) g c)).trans (Nat.mul_le_mul_right _ (cross_support
      s P J H g R e hq c)))
  intro i hi
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hu hi,mem_filter.mpr ⟨mem_compl.mpr (hx i hi),(mem_inter.mp hc).2⟩⟩

include hq ho hs hg in
theorem cross_total :
    (∑ x, ∑ i ∈ G x, crossLoss s P J H g x i) ≤ J.X.card*(s.trialLoss*(s.t*s.n)) := by
  have ha : (Reach) ⊆ J.Xᶜ :=
    fun _ hx => mem_compl.mpr (reached_outside s P J H g e M A ho hs hx)
  have hb : (∑ x ∈ J.Xᶜ, (dead s P J x).card) ≤ s.totalNeed := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos s.mul s.vertices)
    exact (dead_sum s P J).trans ((Nat.le_add_right _ _).trans s.total_bound)
  rw [← sum_subset (subset_univ J.Xᶜ) (f := fun x => ∑ i ∈ G x, crossLoss s P J H g x i)
    (fun x _ hn => sum_eq_zero fun i hi => (hn (ha (hg.source x i hi))).elim)]
  refine le_trans (sum_le_sum (fun x _ => cross_column s P J H g R e hq x (G x)
    (hg.rows x) (fun i hi => mem_compl.mp (ha (hg.target x i hi))))) ?_
  rw [← mul_sum,mul_assoc,mul_comm s.t]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hb).trans s.dead_room)

end
end ListEFL.Near
end NearCrossGuard

section NearHigherLoss
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

local notation "rareAt" => infrequent s P J H g
local notation "post" => earlier s P J H g
local notation "capAt" => targetAt s P J H g e M A
local notation "billAt" => penalty s P J H g
variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))

def incomingOffers (x : Fin s.n) (i : P.Row) := offers s P J (far s P x i) i
def expense (x : Fin s.n) (c : P.Colour) :=
  ((P.graphStar x).filter fun i => c ∈ incomingOffers s P J x i).card

def mainLoss (x : Fin s.n) (i : P.Row) :=
  (incomingOffers s P J x i ∩ used P (core s P J) g x).card

theorem common_expense (x) (hc : c ∈ J.C) : 2*expense s P J x c ≤ s.t*s.n := by
  have he : expense s P J x c ≤ (inactive_set s P J c).card*s.t := by
    refine (card_le_card ?_).trans (far_count s P x _)
    intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,mem_filter.mpr
      ⟨mem_univ _,mem_sdiff.mpr ⟨hc,(mem_sdiff.mp hv).2⟩⟩⟩
  have := inactive_size s P J hc
  omega

include hq in
theorem triple_expense (hx : x ∉ J.X) (hi : i ∈ core s P J) (he : x ∈ P.edges i)
    (ht : (P.edges i).card = 3) : 2*expense s P J x (g i) ≤ s.t*s.n := by
  by_cases hc : g i ∈ J.C
  · exact common_expense s P J x hc
  obtain ⟨j,hj,hij,U,_,_,hu⟩ := hq.colour.placed.selected.history
    (fun j => j = i) ⟨i,hi,rfl⟩
  subst j
  rw [restrictions,ite_eq_left ht] at hu
  have hb : visits P J.L x (g i) ≤ s.t*s.n/10 := by
    by_contra! hv
    exact hu (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨he,hx⟩,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_univ _,hc⟩,hv⟩⟩)
  have hh : expense s P J x (g i) ≤ visits P J.L x (g i) := by
    refine card_le_card fun _ hi => mem_filter.mpr
      ⟨(mem_filter.mp hi).1,(mem_sdiff.mp (mem_filter.mp hi).2).1⟩
  omega

theorem slack_used (x) :
    (∑ i ∈ star P.edges (core s P J) x, ((P.edges i).card-2)) ≤ spare s P x := by
  have he (i) (_ : i ∈ star P.edges univ x) :
      (P.edges i).card-1 = 1+((P.edges i).card-2) := by have := P.size i;omega
  have hc := P.codeg.star_capacity x
  rw [sum_congr rfl he,sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hc
  refine (sum_le_sum_of_subset (show star P.edges (core s P J) x ⊆ star P.edges univ x from
    filter_subset_filter _ (subset_univ _))).trans ?_
  unfold spare slack
  omega

include hq in
theorem main_expense (hx : x ∉ J.X) :
    2*(∑ i ∈ P.graphStar x, mainLoss s P J g x i) ≤ spare s P x*(s.t*s.n) := by
  let T := star P.edges (core s P J) x
  have hu : 2*(∑ i ∈ P.graphStar x, mainLoss s P J g x i) ≤
      2*(∑ c ∈ used P (core s P J) g x, expense s P J x c) := by
    unfold mainLoss
    rw [sum_cards_by_columns _ _ (used P (core s P J) g x) (fun _ _ => inter_subset_right)]
    exact Nat.mul_le_mul_left _ (sum_le_sum fun _ _ => card_le_card fun _ hi =>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_inter.mp (mem_filter.mp hi).2).1⟩)
  have hinj : Set.InjOn g (T : Set P.Row) := by
    intro i hi j hj he
    obtain ⟨hi,hx⟩ := mem_star.mp hi
    obtain ⟨hj,hy⟩ := mem_star.mp hj
    by_contra hn
    exact hq.colour.placed.selected.proper i hi j hj hn ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ he
  refine hu.trans (le_trans ?_ (Nat.mul_le_mul_right _ (slack_used s P J x)))
  rw [used,sum_image hinj,mul_sum,sum_mul]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hi,he⟩ := mem_star.mp hi
  have h₃ : 2 < (P.edges i).card :=
    (mem_filter.mp hi).2.2.resolve_right fun hh => hx (hh he)
  by_cases ht : (P.edges i).card = 3
  · rw [ht,show 3-2 = (1:ℕ) by decide,one_mul]
    exact triple_expense s P J H g R e hq hx hi he ht
  exact Nat.mul_le_mul (by omega) ((card_filter_le _ _).trans (graph_bound P x))

end
end ListEFL.Near
end NearHigherLoss

section NearPenalty
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

local notation "rareAt" => infrequent s P J H g
local notation "post" => earlier s P J H g
local notation "capAt" => targetAt s P J H g e M A
local notation "billAt" => penalty s P J H g
variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))

def unguarded (x : Fin s.n) :=
  if x ∈ reserveVertices s P J H then J.X.card*s.t else 0

def localCost (x : Fin s.n) (i : P.Row) :=
  mainLoss s P J g x i + (J.L i ∩ rareAt x).card + unguarded s P J H x

include hq in
theorem cover_penalty (hi : i ∈ P.graphStar x) (hx : far s P x i ∉ J.X) :
    billAt x i ≤ localCost s P J H g (far s P x i) i + crossLoss s P J H g x i := by
  let y := far s P x i
  let U := used P (core s P J) g y
  let V := crossing s P J H g y
  let B := if y ∈ reserveVertices s P J H then V else ∅
  have hb : B.card ≤ unguarded s P J H y := by
    unfold B unguarded
    split
    · exact cross_size s P J H g hx
    · simp
  have hh : offers s P J x i ∩ post y ⊆
      (offers s P J x i ∩ U) ∪ (J.L i ∩ rareAt y) ∪ B ∪ (dead s P J x ∩ V) := by
    intro c hc
    obtain ⟨ho,hc⟩ := mem_inter.mp hc
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    obtain ⟨hj,hy⟩ := mem_star.mp hj
    by_cases hg : j ∈ core s P J
    · have hu : g j ∈ U := mem_image.mpr ⟨j,mem_star.mpr ⟨hg,hy⟩,rfl⟩
      exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨ho,hu⟩)))
    have hv : g j ∈ V :=
      mem_image.mpr ⟨j,mem_star.mpr ⟨mem_sdiff.mpr ⟨hj,hg⟩,hy⟩,rfl⟩
    by_cases hm : g j ∈ J.C
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hm,(mem_sdiff.mp ho).2⟩,hv⟩)
    by_cases ht : y ∈ reserveVertices s P J H
    · exact mem_union_left _ (mem_union_right _ (by rw [show B = V from ite_eq_left ht];exact hv))
    exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr
      ⟨(mem_sdiff.mp ho).1,cross_rare s P J H g R e hq ht hv hm⟩)))
  unfold localCost mainLoss incomingOffers
  rw [(far_back s P hi).2]
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) hb)) _))

include hq in
theorem local_paid (hx : x ∉ J.X) :
    10*(∑ i ∈ incomingRows s P G x, localCost s P J H g x i) ≤
      5*(spare s P x*(s.t*s.n)) + (rareAt x).card*(s.t*s.n) +
      10*(unguarded s P J H x*(s.t*s.n)) := by
  have hh := main_expense s P J H g R e hq hx
  have ht := infrequent_sum s P J H g x
  have hu := Nat.mul_le_mul_left (unguarded s P J H x) (graph_bound P x)
  rw [mul_comm _ (P.graphStar x).card] at hu
  refine (Nat.mul_le_mul_left 10 (sum_le_sum_of_subset
    (show incomingRows s P G x ⊆ P.graphStar x from filter_subset _ _))).trans ?_
  unfold localCost
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul]
  omega

theorem unguarded_sum (W : Finset (Fin s.n)) :
    (∑ x ∈ W, unguarded s P J H x) ≤ J.X.card*s.trialLoss := by
  unfold unguarded
  rw [sum_ite_mem,sum_const,smul_eq_mul,mul_left_comm]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _
    ((card_le_card inter_subset_right).trans (reserve_size s P J H))).trans s.bad_receivers)

include hg in
theorem sum_receivers (f : Fin s.n → P.Row → ℕ) :
    (∑ x, ∑ i ∈ G x, f (far s P x i) i) =
      ∑ y ∈ Reach, ∑ i ∈ incomingRows s P G y, f y i := by
  rw [oriented s P G hg.rows]
  symm
  refine Eq.trans ?_ (sum_congr rfl (s₁ := univ)
    (f := fun y => ∑ i ∈ incomingRows s P G y, f y i) ?_)
  · exact sum_subset (subset_univ _) fun y _ hn =>
      sum_eq_zero fun i hi => (hn ((far_back s P (mem_filter.mp hi).1).2 ▸
        hg.target _ i (mem_filter.mp hi).2)).elim
  · intro y _
    refine sum_congr rfl fun i hi => ?_
    rw [(far_back s P (mem_filter.mp hi).1).2]

include hq ho hs hg in
theorem penalty_total :
    10*(∑ x, ∑ i ∈ G x, billAt x i) ≤
      5*((∑ x ∈ Reach, spare s P x)*(s.t*s.n)) +
      (∑ x ∈ Reach, (rareAt x).card)*(s.t*s.n) +
      20*(J.X.card*s.trialLoss*(s.t*s.n)) := by
  have ha := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := G x) fun i hi =>
    cover_penalty s P J H g R e hq (hg.rows x hi)
      (reached_outside s P J H g e M A ho hs (hg.target x i hi))
  simp only [sum_add_distrib] at ha
  rw [sum_receivers s P J H g e M A G hg (localCost s P J H g)] at ha
  have hb := sum_le_sum (s := Reach) fun x hx => local_paid s P J H g R e hq G
    (reached_outside s P J H g e M A ho hs hx)
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hb
  have hc := Nat.mul_le_mul_right (s.t*s.n) (unguarded_sum s P J H (Reach))
  have hd := cross_total s P J H g R e M A hq ho hs G hg
  rw [← mul_assoc] at hd
  linarith only [ha,hb,hc,hd]

end
end ListEFL.Near
end NearPenalty

section NearResources
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

local notation "rareAt" => infrequent s P J H g
local notation "post" => earlier s P J H g
local notation "capAt" => targetAt s P J H g e M A
local notation "billAt" => penalty s P J H g
variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))

theorem vacant_reach (W : Finset (Fin s.n)) (hw : W ⊆ J.Xᶜ) :
    (∑ x ∈ J.X, gap P x) ≤ J.X.card*(Wᶜ.card*s.t) + ∑ y ∈ W, gap P y := by
  have hb (x) (_ : x ∈ J.X) : gap P x ≤ Wᶜ.card*s.t + ∑ y ∈ W, vacant s P x y := by
    have hi := sum_le_sum (s := Wᶜ) fun y _ =>
      (show vacant s P x y ≤ s.t from Nat.sub_le _ _)
    rw [sum_const,smul_eq_mul] at hi
    have := sum_add_sum_compl W (vacant s P x)
    rw [gap_total] at this
    omega
  have hc := sum_le_sum hb
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at hc
  refine hc.trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro y hy
  have he := sum_le_sum_of_subset (f := vacant s P y)
    (show J.X ⊆ univ.erase y from fun x hx =>
      mem_erase.mpr ⟨by rintro rfl; exact (mem_compl.mp (hw hy)) hx,mem_univ _⟩)
  have hr := sum_erase_add univ (vacant s P y) (mem_univ y)
  rw [gap_total] at hr
  have hd : vacant s P y y = s.t := by simp [vacant,Instance.pairRows]
  rw [hd] at hr
  refine (le_of_eq (sum_congr rfl ?_)).trans (he.trans (by omega))
  exact fun x _ => by rw [vacant,vacant,P.pairRows_symm]

include hq in
theorem saved_reach (W : Finset (Fin s.n)) (hw : W ⊆ J.Xᶜ) :
    (light s P J).card*s.dark ≤ Wᶜ.card*(J.X.card*s.t) +
      ∑ y ∈ W, (rareAt y).card := by
  have ht := saved_mass s P J H g R hq.colour
  rw [← sum_sdiff hw] at ht
  have hi := sum_le_sum (s := J.Xᶜ \ W) fun x hx =>
    saved_height s P J H g R hq.colour (mem_compl.mp (mem_sdiff.mp hx).1)
  rw [sum_const,smul_eq_mul] at hi
  have he : J.Xᶜ \ W ⊆ Wᶜ := fun _ hx => mem_compl.mpr (mem_sdiff.mp hx).2
  exact ht.trans (Nat.add_le_add (hi.trans (Nat.mul_le_mul_right _ (card_le_card he)))
    (sum_le_sum fun _ hx =>
      card_le_card (priority_sub s P J H g R e hq (mem_compl.mp (hw hx)))))

theorem gap_spare (x : Fin s.n) : gap P x ≤ 2*spare s P x := by
  obtain ⟨hh,he⟩ := local_slack P.codeg (fun i _ => P.size i) x
  change gap P x = spare s P x + _ at he
  change _ ≤ spare s P x at hh
  omega

include hq ho hs hL in
theorem centre_bound :
    J.X.card*s.dark ≤ 4*((∑ x ∈ Reach, spare s P x) + ∑ x ∈ Reach, (rareAt x).card) := by
  have hw : (Reach) ⊆ J.Xᶜ :=
    fun _ hx => mem_compl.mpr (reached_outside s P J H g e M A ho hs hx)
  have hp (x) (_ : x ∈ J.X) : s.dark ≤ gap P x +
      (if gap P x ≤ s.dark then s.dark else 0) := by split <;> omega
  have hh := sum_le_sum hp
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hh
  change _ ≤ _ + (light s P J).card*s.dark at hh
  have hv := vacant_reach s P J _ hw
  have hz := saved_reach s P J H g R e hq _ hw
  have hg := sum_le_sum (s := Reach) fun x _ => gap_spare s P x
  rw [← mul_sum] at hg
  have hl : ((Reach)ᶜ).card ≤ 3*s.nearGap := by
    rw [card_compl,Fintype.card_fin]; omega
  have hc := Nat.mul_le_mul_left J.X.card ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s.t
    (show 2*((Reach)ᶜ).card ≤ s.sigma+6*s.nearGap by omega))).trans s.dark_room)
  linarith only [hv,hz,hg,hh,hc,Nat.zero_le (∑ x ∈ Reach, (rareAt x).card)]

theorem extra_small :
    excess s P J ≤ J.X.card*s.trialLoss + 16*boost s P J := by
  rcases J.X.eq_empty_or_nonempty with he|he
  · have ha := all_regular s P J he
    by_cases hh : 0 < margin s P J
    · rw [boost,ite_eq_left ⟨he,hh⟩,eighth]
      omega
    · omega
  have hh := Nat.mul_le_mul_right s.deviation (card_pos.mpr he)
  have ht := Nat.mul_le_mul_left J.X.card s.extra_room
  rw [mul_add] at ht
  have := excess_le s P J
  omega

include hq in
theorem bonus_bound (W : Finset (Fin s.n)) :
    10*(∑ x ∈ W, bonus s P J e x) ≤
      (∑ x ∈ W, spare s P x) + 10*(J.X.card*s.trialLoss+16*boost s P J) := by
  have he : ∑ x ∈ W, e x ≤ J.X.card*s.trialLoss+16*boost s P J :=
    (sum_le_sum_of_subset (subset_univ _)).trans (hq.extras.total.le.trans (extra_small s P J))
  have hc := sum_le_sum (s := W) fun x _ => credit_limit s P J x
  rw [← mul_sum] at hc
  unfold bonus
  rw [sum_add_distrib,mul_add]
  exact Nat.add_le_add hc (Nat.mul_le_mul_left _ he)

def resource (x : Fin s.n) := spare s P x + (rareAt x).card + boost s P J

def reserveMass (W : Finset (Fin s.n)) := ∑ x ∈ W, resource s P J H g x

theorem mass_parts (W : Finset (Fin s.n)) :
    reserveMass s P J H g W = (∑ x ∈ W, spare s P x) +
      (∑ x ∈ W, (rareAt x).card) + W.card*boost s P J := by
  unfold reserveMass resource
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul]

include hq ho hs hL in
theorem small_losses :
    1000*(J.X.card*s.trialLoss+16*boost s P J) ≤ reserveMass s P J H g (Reach) := by
  have hr := centre_bound s P J H g R e M A hq ho hs hL
  have hd := Nat.mul_le_mul_left J.X.card s.trial_dark
  have hl : 16000 ≤ (Reach).card := by
    have := s.regular_many
    have := s.many_regular
    omega
  rw [mass_parts,mul_add]
  refine Nat.add_le_add ?_ (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hl)
  rw [mul_left_comm] at hd
  omega

end
end ListEFL.Near
end NearResources

section NearSurplus
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

local notation "rareAt" => infrequent s P J H g
local notation "post" => earlier s P J H g
local notation "capAt" => targetAt s P J H g e M A
local notation "billAt" => penalty s P J H g
variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))

local notation "Q₀" => reserveMass s P J H g (Reach)

include hq ho hs hL hg in
theorem surplus :
    Q₀*(s.t*s.n) +
      10*(regularity s*(∑ x ∈ Reach, bonus s P J e x) +
        ∑ x, ∑ i ∈ G x, billAt x i) ≤
    10*(regularity s*(∑ x ∈ Reach, spare s P x) +
      (∑ x, ∑ i ∈ G x, liftAt s P J x i) + ∑ x, ∑ i ∈ G x, savedAt s P J H g x i) := by
  have ha := penalty_total s P J H g R e M A hq ho hs G hg
  have hb := saving_total s P J H g e M A G hg
  have hc := boost_total s P J H g R e M A hq ho hs G hg
  have hd := Nat.mul_le_mul_right (s.t*s.n) (bonus_bound s P J H g R e hq (Reach))
  have he := Nat.mul_le_mul_right (s.t*s.n) (small_losses s P J H g R e M A hq ho hs hL)
  have hf := Nat.mul_le_mul_right (∑ x ∈ Reach, spare s P x) (dense_degree s)
  have hh := Nat.mul_le_mul_right (∑ x ∈ Reach, bonus s P J e x)
    (show regularity s ≤ s.t*s.n from Nat.sub_le _ _)
  rw [mass_parts] at he ⊢
  linarith only [ha,hb,hc,hd,he,hf,hh,
    Nat.zero_le ((∑ x ∈ Reach, (rareAt x).card)*(s.t*s.n)),
    Nat.zero_le ((∑ x ∈ Reach, spare s P x)*(s.t*s.n)),
    Nat.zero_le ((Reach).card*boost s P J*(s.t*s.n)),
    Nat.zero_le (boost s P J*(s.t*s.n))]

def quotaAt (x : Fin s.n) (i : P.Row) := min (capAt x i) (N₀ x i).card

include hq ho hs hL hg in
theorem lower_base :
    10*(regularity s*volume D M A) + Q₀*(s.t*s.n) ≤
      10*(∑ x, ∑ i ∈ G x, quotaAt s P J H g e M A x i) := by
  have hh (x) (i) (hi : i ∈ G x) : capAt x i ≤
      quotaAt s P J H g e M A x i + billAt x i + bonus s P J e x := by
    have := candidate_bound s P J H g e M A ho hs (hg.source x i hi) i
    unfold quotaAt
    omega
  have ht := sum_le_sum (s := univ) fun x _ => sum_le_sum (hh x)
  simp only [targetAt,sum_add_distrib] at ht
  rw [out_total s P M G (K) hg,active_sum,
    out_total s P M G (spare s P) hg,out_total s P M G (bonus s P J e) hg] at ht
  have hs' := surplus s P J H g R e M A hq ho hs G hL hg
  omega

end
end ListEFL.Near
end NearSurplus
