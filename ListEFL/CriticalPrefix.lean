module

public import ListEFL.CentreTests
public import ListEFL.ShortPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section PrefixWindow
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}

def lower (F : I → Finset (Fin n)) (J : Finset I) (k : ℕ) :=
  J.filter fun i => (F i).card ≤ k
def short (F : I → Finset (Fin n)) (J : Finset I) (k : ℕ) :=
  J.filter fun i => (F i).card < k
def dropAt (F : I → Finset (Fin n)) (k : ℕ) (i : I) := k+1-(F i).card
def dropSum (F : I → Finset (Fin n)) (J : Finset I) (k : ℕ) := ∑ i ∈ J, dropAt F k i

structure Window (n k : ℕ) : Prop where
  big : 100000 ≤ k
  low : k*k+2 ≤ n+k
  high : n ≤ k*k+k+1

structure Close (F : I → Finset (Fin n)) (J : Finset I) (t k : ℕ) : Prop extends Window n k where
  pos : 1 ≤ t
  cap : CodegreeLE F J t
  width : ∀ i ∈ J, 99999*k ≤ 100000*((F i).card-1)

variable (z : Close F J t k)
include z

theorem Close.basic (hi : i ∈ J) : 2 ≤ (F i).card := by
  have ha := z.big
  have := z.width i hi
  omega

theorem Close.loss (hi : i ∈ J) : 100000*dropAt F k i ≤ k := by
  have := z.width i hi
  have hh := z.basic hi
  unfold dropAt
  omega

theorem Close.large : k ≤ n := by
  have hh := Nat.mul_le_mul_right k z.big
  have := z.low
  omega

theorem Close.star_le (hu : U ⊆ J) (x : Fin n) :
    5*(star F U x).card ≤ 6*k*t := by
  have ht := sum_le_sum (s := star F U x) fun i hi => z.width i (hu (mem_star.mp hi).1)
  rw [sum_const,smul_eq_mul,← mul_sum] at ht
  have hs := ht.trans (Nat.mul_le_mul_left _ ((z.cap.mono hu).star_capacity x))
  have he : 10*(n-1) ≤ 11*(k*k) := by
    have ha := z.high
    have := Nat.mul_le_mul_right k z.big
    omega
  apply le_of_mul_le_mul_left _ (show 0 < 99999*k by have := z.big; omega)
  linarith only [hs,Nat.mul_le_mul_left t he,Nat.zero_le (k*k*t)]

theorem Close.point (v : Fin n) :
    (k-1)*(star F J v).card*100000 ≤
      100000*(t*(n-1))+k*(star F (short F J k) v).card := by
  have hh (i : I) (hi : i ∈ star F J v) :
      (k-1)*100000 ≤ 100000*((F i).card-1) + if (F i).card < k then k else 0 := by
    have := z.width i (mem_star.mp hi).1
    split <;> omega
  have hs := sum_le_sum hh
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at hs
  have he : ((star F J v).filter fun i => (F i).card < k) = star F (short F J k) v := by
    ext i
    simp [short,and_assoc,and_comm]
  rw [he] at hs
  linarith only [hs,z.cap.star_capacity v]

end
end ListEFL.Prefix
end PrefixWindow

section PrefixSurplus
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}
variable (z : Close F J t k)
include z

theorem Close.capacity (hi : i ∈ J) :
    n-1 ≤ (F i).card*((F i).card-1) + 2*k*dropAt F k i := by
  have ht : n-1 ≤ (k+1)*k := by rw [add_mul,one_mul]; have := z.high; omega
  apply ht.trans
  rcases le_or_gt (k+1) (F i).card with h|h
  · exact (Nat.mul_le_mul h (by omega)).trans (Nat.le_add_right _ _)
  have ha : (F i).card-1+1 = (F i).card := by have := z.basic hi; omega
  have hb : dropAt F k i+(F i).card = k+1 := Nat.sub_add_cancel h.le
  have he : (F i).card ≤ k := by omega
  have h₁ := congrArg (fun a => k*a) hb
  have h₂ := congrArg (fun a => (F i).card*a) ha
  have h₃ := congrArg (fun a => (F i).card*a) hb
  linarith only [h₁,h₂,h₃,Nat.mul_le_mul_left (dropAt F k i) he]

theorem Close.surplus (hm : J.card = t*n+r) : k*r ≤ 4*dropSum F J k := by
  have hs := sum_le_sum fun i hi => z.capacity (i := i) hi
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,hm] at hs
  have hn : k*k ≤ 2*(n-1) := by
    have h := z.low
    have h' := z.large
    omega
  apply le_of_mul_le_mul_left _ (show 0 < k by have := z.big; omega)
  unfold dropSum
  linarith only [Nat.mul_le_mul_right r hn,hs,volume z.cap]

theorem Close.total : 100000*dropSum F J k ≤ (lower F J k).card*k := by
  have ht := sum_le_sum (s := lower F J k) fun i hi => z.loss (mem_filter.mp hi).1
  rw [sum_const,smul_eq_mul,← mul_sum] at ht
  apply le_trans _ ht
  unfold lower dropSum
  rw [sum_filter]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  unfold dropAt; omega

theorem Close.ratio (hm : J.card = t*n+r) : 25000*r ≤ (lower F J k).card := by
  apply le_of_mul_le_mul_right _ (show 0 < k by have := z.big; omega)
  linarith only [z.surplus hm,z.total]

theorem Close.few (hm : J.card = t*n+r) : 20*r ≤ t*n := by
  have ht : (lower F J k).card ≤ J.card := card_le_card (filter_subset _ _)
  have := z.ratio hm
  omega

theorem Close.many (hu : R ⊆ J) (hr : t*n < R.card)
    (hx : X.card ≤ k) (hh : ∀ i ∈ R, (X ∩ F i).Nonempty) :
    k*k*t ≤ 2*dropSum F J k := by
  have ha := combined_cut (z.cap.mono hu) hh
  have hb := sum_le_sum (s := R) fun i hi =>
    (show k ≤ (F i).card-1+dropAt F k i by
      have := z.basic (hu hi); unfold dropAt; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib] at hb
  have hd : (∑ i ∈ R, dropAt F k i) ≤ dropSum F J k := sum_le_sum_of_subset hu
  have h₁ := z.large
  have h₂ := Nat.mul_le_mul_left ((k-X.card)*t) (show k+X.card ≤ 2*n by omega)
  have h₃ := congrArg (fun a => X.card*t*a) (Nat.sub_add_cancel (hx.trans h₁))
  have h₄ := Nat.mul_le_mul_left (X.card*t) (Nat.sub_le n 1)
  have h₅ := congrArg (fun a => a*t*(2*n)) (Nat.sub_add_cancel hx)
  have h₆ := congrArg (fun a => a*t*(k+X.card)) (Nat.sub_add_cancel hx)
  linarith only [ha,hb,hd,h₂,h₃,h₄,h₅,h₆,Nat.mul_le_mul_right k hr.le]

end
end ListEFL.Prefix
end PrefixSurplus

section PrefixOverlap
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}

variable {a b c m g : ℕ} (h : Window n k)
include h

theorem Window.multiple (hx : b+a ≤ k) (hy : c+a ≤ k) (ha : 2 ≤ a) (hd : 4*a ≤ k) :
    5*b*c+6*a*k ≤ 5*n := by
  have he : b*c ≤ (k-a)*(k-a) := Nat.mul_le_mul (by omega) (by omega)
  have hh : (k-a)*(k-a)+2*k*a = k*k+a*a := by
    have ht := Nat.sub_add_cancel (show a ≤ k by omega)
    have h₁ := congrArg (fun x => x*x) ht
    have h₂ := congrArg (fun x => x*a) ht
    linarith only [h₁,h₂]
  linarith only [h.low,he,hh,Nat.mul_le_mul_right a hd,Nat.mul_le_mul_right k ha,Nat.zero_le k]

theorem Window.smaller (hx : b+1 < k) (hy : c+1 ≤ k) :
    5*b*c+6*k ≤ 5*n := by
  have he : b*c ≤ (k-2)*(k-1) := Nat.mul_le_mul (by omega) (by omega)
  have h₁ := congrArg (fun x => x*(k-1)) (Nat.sub_add_cancel (show 2 ≤ k by omega))
  have h₂ := congrArg (fun x => x*k) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  linarith only [h₁,h₂,he,h.low,Nat.sub_add_cancel (show 1 ≤ k by omega),Nat.zero_le k]

theorem Window.unique (hx : b+1 ≤ k) (hy : c+1 ≤ k)
    (hg : (k-1)*g*100000 ≤ 100000*(t*(n-1))+k*m) (hm : m ≤ 10000*t) :
    b*(c*t)+g ≤ t*n := by
  have hk : 100000 ≤ k := h.big
  have hn : 1 ≤ n := by have := h.low; have h₁ := Nat.mul_le_mul_right k hk; omega
  have h₁ : b*(c*t) ≤ (k-1)*((k-1)*t) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right t (by omega))
  apply le_trans (Nat.add_le_add_right h₁ _)
  let x := k-1
  have he : x+1 = k := Nat.sub_add_cancel (by omega)
  have hl : x*x+x+2 ≤ n := by
    have hh := h.low
    rw [← he] at hh
    linarith only [hh]
  have hz : 0 < x := by omega
  have ht := Nat.mul_le_mul_right (x-1) hl
  have h₂ := congrArg (fun y => y*(x*x+x+2)) (Nat.sub_add_cancel hz)
  have h₃ := congrArg (fun y => y*n) (Nat.sub_add_cancel hz)
  have h₄ : 100000*(x*x*x+(n-1))+k*10000 ≤ 100000*(x*n) := by
    linarith only [ht,h₂,h₃,he,hk,Nat.sub_add_cancel hn]
  apply le_of_mul_le_mul_left _ (show 0 < 100000*x by positivity)
  change x*g*100000 ≤ _ at hg
  change 100000*x*(x*(x*t)+g) ≤ _
  linarith only [hg,Nat.mul_le_mul_left k hm,Nat.mul_le_mul_right t h₄]

end
end ListEFL.Prefix
end PrefixOverlap

section PrefixCommon
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}
variable (z : Close F J t k) (b : Block F J (lower F J k) C R (t*n) r)
include z b

theorem common_bound (hi : i ∈ C) (hj : j ∈ C) :
    t*n < (F i \ F j).card*((F j \ F i).card*t) +
      ∑ v ∈ F i ∩ F j, (star F J v).card := by
  have hs := both_bound (z.cap.mono b.right) (b.meets i hi) (b.meets j hj)
  apply b.size.trans_le
  apply hs.trans
  exact Nat.add_le_add_left (sum_le_sum fun _ _ =>
    card_le_card (filter_subset_filter _ b.right)) _

theorem common (hi : i ∈ C) (hj : j ∈ C) (hd : 4*(F i ∩ F j).card ≤ k) :
    (F i).card = k ∧ 10000*t ≤ ∑ v ∈ F i ∩ F j, (star F (short F J k) v).card := by
  have hs := common_bound z b hi hj
  have ht := sum_le_sum (s := F i ∩ F j) fun v _ => z.star_le (Subset.refl J) v
  rw [← mul_sum,sum_const,smul_eq_mul] at ht
  have h₁ := (mem_filter.mp (b.left hi)).2
  have h₂ := (mem_filter.mp (b.left hj)).2
  have hx := card_sdiff_add_card_inter (F i) (F j)
  have hy := card_sdiff_add_card_inter (F j) (F i)
  rw [inter_comm (F j)] at hy
  have ha : 0 < (F i ∩ F j).card := card_pos.mpr (b.clique i hi j hj)
  have hw : (F i ∩ F j).card = 1 := by
    by_contra hne
    have he := z.toWindow.multiple (hx.le.trans h₁) (hy.le.trans h₂) (by omega) hd
    linarith only [hs,ht,Nat.mul_le_mul_right t he]
  constructor
  · by_contra hg
    rw [hw] at hx hy ht
    have he := z.toWindow.smaller (hx.trans_lt (lt_of_le_of_ne h₁ hg)) (hy.le.trans h₂)
    linarith only [hs,ht,Nat.mul_le_mul_right t he]
  rw [hw] at hx hy
  obtain ⟨v,hv⟩ := card_eq_one.mp hw
  rw [hv,sum_singleton] at hs ⊢
  by_contra hne
  exact hs.not_ge (z.toWindow.unique (hx.le.trans h₁) (hy.le.trans h₂) (z.point v)
    (le_of_not_ge hne))

end
end ListEFL.Prefix
end PrefixCommon

section PrefixBlock
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} [DecidableEq I] {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}
variable (z : Close F J t k) (b : Block F J (lower F J k) C R (t*n) r)
include z b
variable (hm : J.card = t*n+r) (hr : 0 < r)
include hm hr

omit [DecidableEq I] in
theorem wide : (lower F J k).card ≤ 2*C.card ∧ 0 < C.card ∧ 20000*k*t ≤ C.card := by
  have h₁ := z.ratio hm
  have h₂ := b.bound
  have ht : (lower F J k).card ≤ 2*C.card := by omega
  have hp : 0 < C.card := by omega
  obtain ⟨i,hi⟩ := card_pos.mp hp
  have he := z.many b.right b.size (mem_filter.mp (b.left hi)).2 (b.meets i hi)
  refine ⟨ht,hp,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < k by have := z.big; omega)
  linarith only [he,z.total,Nat.mul_le_mul_left k ht,Nat.zero_le (k*k*t)]

omit [DecidableEq I] hm hr in
theorem average (hi : i ∈ C) :
    (∑ j ∈ C, (F i ∩ F j).card) ≤ k*(2*k*t) := by
  rw [degree_sum]
  apply le_trans _ (Nat.mul_le_mul_right _ (mem_filter.mp (b.left hi)).2)
  rw [← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v _
  have h := z.star_le (b.left.trans (filter_subset _ _)) v
  linarith only [h,Nat.zero_le (k*t)]

theorem narrow (hi : i ∈ C) :
    C.card ≤ 2*(C.filter fun j => 4*(F i ∩ F j).card ≤ k).card := by
  let G := C.filter fun j => 4*(F i ∩ F j).card ≤ k
  have hg : G ⊆ C := filter_subset _ _
  have hs := sum_le_sum (s := C \ G) fun j hj =>
    (show k ≤ 4*(F i ∩ F j).card from (lt_of_not_ge fun h =>
      (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)).le)
  rw [sum_const,smul_eq_mul,← mul_sum] at hs
  have ht := (sum_le_sum_of_subset (f := fun j => (F i ∩ F j).card) (sdiff_subset (t := G))).trans
    (average z b hi)
  have hb := (wide z b hm hr).2.2
  have ha : 2*(C \ G).card ≤ C.card := by
    apply le_of_mul_le_mul_left _ (show 0 < k by have := z.big; omega)
    linarith only [hs,ht,Nat.mul_le_mul_left k hb,Nat.zero_le (k*k*t)]
  have := card_sdiff_add_card_eq_card hg
  change C.card ≤ 2*G.card
  omega

theorem exact_size (hi : i ∈ C) : (F i).card = k := by
  have hh := narrow z b hm hr hi
  have hc := (wide z b hm hr).2.1
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < (C.filter fun j => 4*(F i ∩ F j).card ≤ k).card by omega)
  obtain ⟨hj,hd⟩ := mem_filter.mp hj
  exact (common z b hi hj hd).1

end
end ListEFL.Prefix
end PrefixBlock

section PrefixRare
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} [DecidableEq I] {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}
variable (z : Close F J t k) (b : Block F J (lower F J k) C R (t*n) r)
include z b
variable (hm : J.card = t*n+r) (hr : 0 < r)
include hm hr

theorem rare : k*(short F J k).card ≤ 32*C.card ∧ k*k*t ≤ 4*C.card := by
  let U := lower F J k \ C
  have hu : U.card + C.card = (lower F J k).card := card_sdiff_add_card_eq_card b.left
  have h₀ := b.bound
  have h₁ : U.card ≤ 4*r := by omega
  have hs : short F J k ⊆ U := by
    intro i hi
    obtain ⟨hj,hk⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj,hk.le⟩,
      fun h => hk.ne (exact_size z b hm hr h)⟩
  have h₂ := sum_le_sum (s := U) fun _ hi =>
    z.loss (mem_filter.mp (mem_sdiff.mp hi).1).1
  rw [sum_const,smul_eq_mul,← mul_sum] at h₂
  have h₃ : dropSum F J k = (∑ i ∈ U, dropAt F k i) + C.card := by
    have he : dropSum F J k = ∑ i ∈ lower F J k, dropAt F k i := by
      unfold dropSum lower
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split
      · rfl
      unfold dropAt; omega
    rw [he,← sum_sdiff b.left]
    congr 1
    have hx (i : I) (hi : i ∈ C) : dropAt F k i = 1 := by
      unfold dropAt; rw [exact_size z b hm hr hi]; omega
    rw [sum_congr rfl hx]; simp
  have h₄ : dropSum F J k ≤ 2*C.card := by
    linarith only [h₂,h₃,z.surplus hm,Nat.mul_le_mul_right k h₁,Nat.zero_le C.card]
  obtain ⟨i,hi⟩ := card_pos.mp (wide z b hm hr).2.1
  have ha := z.many b.right b.size (mem_filter.mp (b.left hi)).2 (b.meets i hi)
  exact ⟨by linarith only [z.surplus hm,h₄,Nat.mul_le_mul_left k ((card_le_card hs).trans h₁)],
    by omega⟩

def load (F : I → Finset (Fin n)) (J : Finset I) (k : ℕ) (v : Fin n) :=
  (star F (short F J k) v).card

theorem demand (hi : i ∈ C) :
    C.card*(5000*t) ≤ ∑ j ∈ C, ∑ v ∈ F i ∩ F j, load F J k v := by
  let G := C.filter fun j => 4*(F i ∩ F j).card ≤ k
  have hh := sum_le_sum (s := G) fun j hj =>
    (common z b hi (mem_filter.mp hj).1 (mem_filter.mp hj).2).2
  rw [sum_const,smul_eq_mul] at hh
  apply le_trans _ (sum_le_sum_of_subset (show G ⊆ C from filter_subset _ _))
  apply le_trans _ hh
  have he : C.card ≤ 2*G.card := narrow z b hm hr hi
  linarith only [Nat.mul_le_mul_right t he]

omit [DecidableEq I] hm hr in
theorem charges (X : Finset (Fin n)) (f : Fin n → ℕ) :
    (∑ j ∈ C, ∑ v ∈ X ∩ F j, f v) ≤ 2*k*t*(∑ v ∈ X, f v) := by
  have he (j : I) : ∑ v ∈ X ∩ F j, f v = ∑ v ∈ X, if v ∈ F j then f v else 0 := by
    rw [sum_ite_mem]
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro v _
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  have hh := z.star_le (b.left.trans (filter_subset _ _)) v
  change (star F C v).card ≤ _
  linarith only [hh,Nat.zero_le (k*t)]

end
end ListEFL.Prefix
end PrefixRare

section PrefixObstruction
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} [DecidableEq I] {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}
variable (z : Close F J t k) (b : Block F J (lower F J k) C R (t*n) r)
include z b
variable (hm : J.card = t*n+r) (hr : 0 < r)
include hm hr

theorem impossible : False := by
  have hv := sum_le_sum (s := C) fun _ hi => demand z b hm hr hi
  rw [sum_const,smul_eq_mul] at hv
  have hw := sum_le_sum (s := C) fun i _ => charges z b (F i) (load F J k)
  rw [← mul_sum] at hw
  have hx := charges z b univ (load F J k)
  simp only [univ_inter] at hx
  have hy : ∑ v, load F J k v ≤ (short F J k).card*k := by
    have ha := degree_sum F (short F J k) univ
    simp only [univ_inter] at ha
    unfold load
    rw [← ha,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
  obtain ⟨hd,he⟩ := rare z b hm hr
  have hz := hv.trans (hw.trans (Nat.mul_le_mul_left (2*k*t)
    (hx.trans (Nat.mul_le_mul_left (2*k*t) hy))))
  have hc := (wide z b hm hr).2.1
  have ht := z.pos
  linarith only [hz,Nat.mul_le_mul_left (4*(k*k*t)*t) hd,
    Nat.mul_le_mul_left (128*C.card*t) he,show 0 < C.card*C.card*t by positivity]

omit b hm hr in
theorem Close.matching : ∃ M, Separated F J M ∧ M.card = J.card-t*n ∧ 20*M.card ≤ t*n := by
  rcases lt_or_ge (t*n) J.card with h|h
  · have hj : J.card = t*n+(J.card-t*n) := (Nat.add_sub_of_le h.le).symm
    rcases block_or_pairs (F := F) (show lower F J k ⊆ J from filter_subset _ _)
        (fun i hi => card_pos.mp (by have := z.basic hi; omega)) hj with ha|ha
    · obtain ⟨M,he,hs⟩ := ha
      exact ⟨M,he,hs,by rw [hs]; exact z.few hj⟩
    obtain ⟨C,R,hb⟩ := ha
    exact (impossible z hb hj (by omega)).elim
  exact ⟨∅,⟨⟨by simp,by simp,by simp⟩,by simp⟩,by simp [Nat.sub_eq_zero_of_le h],by simp⟩

end
end ListEFL.Prefix
end PrefixObstruction

section PrefixCritical
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {I : Type} [DecidableEq I] {n t k r : ℕ} {F : I → Finset (Fin n)}
    {A B C J U S R : Finset I} {M E : Finset (I × I)} {p e : I × I}
    {i j : I} {v x : Fin n} {X Y : Finset (Fin n)}

theorem window (hn : 200000000000000 ≤ n) :
    ∃ k : ℕ, Window n k ∧ 10000000 ≤ k := by
  have h : ∃ k : ℕ, n ≤ k*k+k+1 := ⟨n,by omega⟩
  let k := Nat.find h
  have hh : n ≤ k*k+k+1 := Nat.find_spec h
  have ht : 10000000 ≤ k := by
    by_contra! h₀
    have hs := Nat.mul_le_mul h₀.le h₀.le
    omega
  refine ⟨k,⟨by omega,?_,hh⟩,ht⟩
  have hp : ¬ n ≤ (k-1)*(k-1)+(k-1)+1 := Nat.find_min h (show k-1 < k by omega)
  have he := congrArg (fun x => x*x) (Nat.sub_add_cancel (show 1 ≤ k by omega))
  linarith only [lt_of_not_ge hp,he,Nat.sub_add_cancel (show 1 ≤ k by omega)]

variable {A₀ C₀ : Type} [Fintype A₀] [Fintype C₀] [DecidableEq C₀] [Nonempty C₀]
    {D : I → Finset C₀} {w : A₀ → I → C₀ → ℝ} {s : I → ℝ} {L Z K u d : ℝ}

structure Coloured (F : I → Finset (Fin n)) (J : Finset I) (D : I → Finset C₀)
    (w : A₀ → I → C₀ → ℝ) (d : ℝ) (f : I → C₀) : Prop where
  listed : ∀ i ∈ J, f i ∈ D i
  proper : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → hit F i j → f i ≠ f j
  twice : ∀ c, (J.filter fun i => f i = c).card ≤ 2
  paid : ∀ a, cost w J f a ≤ d

omit [Fintype A₀] [Fintype C₀] [Nonempty C₀] in
theorem collected {f : I → C₀} (hm : Separated F J M) (hf : Partial J M D w d f) :
    Coloured F J D w d f := by
  refine ⟨hf.listed,?_,?_,hf.paid⟩
  · intro i hi j hj hne hmeet he
    obtain ⟨p,hp,hi,hj⟩ := hf.pairs i hi j hj hne he
    rcases in_ends.mp hi with rfl|rfl <;> rcases in_ends.mp hj with rfl|rfl
    · exact hne rfl
    · exact hm.apart p hp hmeet
    · exact hm.apart p hp (by unfold hit at *; rwa [inter_comm])
    exact hne rfl
  intro c
  let S := J.filter fun i => f i = c
  by_cases hs : 1 < S.card
  · obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp hs
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hg⟩ := mem_filter.mp hj
    obtain ⟨p,hp,h₁,_⟩ := hf.pairs i hi j hj hne (he.trans hg.symm)
    have hh : S ⊆ ends p := by
      intro l hl
      obtain ⟨hl,ht⟩ := mem_filter.mp hl
      by_cases ha : i = l
      · exact ha ▸ h₁
      obtain ⟨e,hm',hu,hv⟩ := hf.pairs i hi l hl ha (he.trans ht.symm)
      exact (hm.unique e hm' p hp i hu h₁) ▸ hv
    exact (card_le_card hh).trans (by simp [ends,hm.different p hp])
  change S.card ≤ 2
  omega

theorem critical (z : Close F J t k) (m : Kit J D w s L Z K u d (t*n))
    (he : ∀ i ∈ J, Real.exp (L*(2*s i)) ≤ Z) (hd : 0 ≤ d) :
    ∃ f, Coloured F J D w (11*d) f := by
  obtain ⟨M,hM,hm,hc⟩ := z.matching
  obtain ⟨f,hf⟩ := assign m hM.toPairs hm hc he hd
  exact ⟨f,collected hM hf⟩

end
end ListEFL.Prefix
end PrefixCritical

section PrefixRate
namespace ListEFL.Prefix
open Finset Real
noncomputable section
open Classical
variable {n q L Z K ε δ α β x y : ℝ}

structure Rate (n q ε δ L Z K : ℝ) : Prop where
  order : 100 ≤ n
  fraction : 0 < q
  tolerance : 0 < ε
  cutoff : 0 < δ
  speed : 0 < L
  positive : 0 < Z
  rank : 0 < K
  square : K^2 = 100*n
  small : exp (L*(2*δ*n)) ≤ Z
  tests : 2*n ≤ exp (L*(ε*n))
  product : L*Z*K ≤ 1
  variance : L*Z ≤ q*ε/4
  final : 6*K*log (n+1) ≤ ε*n

theorem rate_of_root (hn : 100 ≤ n) (hz : 2 ≤ Z) (he : Z^8 = n)
    (hq : 0 < q) (hε : 0 < ε) (hd : 0 < δ) (ht : 32*δ ≤ ε)
    (h₁ : 1000 ≤ ε*Z) (h₂ : 100 ≤ q*ε^2*Z) :
    Rate n q ε δ (16*log Z/(ε*n)) Z (10*Z^4) := by
  have hn' : 0 < n := by linarith only [hn]
  have hz' : 1 < Z := by linarith only [hz]
  have hz₀ : 0 < Z := zero_lt_one.trans hz'
  have hl := log_pos hz'
  have he' : exp (16*log Z) = n^2 := by
    rw [show (16:ℝ) = (↑(16:ℕ) : ℝ) by norm_num,exp_nat_mul,exp_log hz₀,← he]
    ring
  have hh : 2*n ≤ n^2 := by nlinarith only [hn]
  have hh' : log Z ≤ Z := by linarith only [log_le_sub_one_of_pos hz₀]
  have h₃ : 1000*Z^6 ≤ ε*n := by
    rw [← he]
    apply (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hz₀.le 6)).trans
    rw [mul_assoc,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz'.le (by decide : 7 ≤ 8)) hε.le
  refine ⟨hn,hq,hε,hd,by positivity,hz₀,by positivity,by rw [← he]; ring,?_,?_,?_,?_,?_⟩
  · apply le_trans _ (exp_log hz₀).le
    apply exp_le_exp.mpr
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg hl.le hn'.le)]
  · rw [div_mul_cancel₀ _ (by positivity : ε*n ≠ 0),he']
    exact hh
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [h₃,mul_le_mul_of_nonneg_right hh' (pow_nonneg hz₀.le 5),pow_nonneg hz₀.le 6,
      pow_le_pow_right₀ hz'.le (by decide : 5 ≤ 6)]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hv := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hz₀.le 2)
    have hw := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz'.le (by decide : 3 ≤ 8))
      (show 0 ≤ q*ε^2 by positivity)
    rw [← he]
    linarith only [hv,hw,mul_le_mul_of_nonneg_right hh' hz₀.le,sq_nonneg Z]
  have h₄ : log (n+1) ≤ 16*log Z := by
    rw [← exp_le_exp,exp_log (by positivity),he']
    linarith only [hh,hn]
  linarith only [h₃,mul_le_mul_of_nonneg_right
    (h₄.trans (mul_le_mul_of_nonneg_left hh' (by norm_num))) (pow_nonneg hz₀.le 4),
    pow_nonneg hz₀.le 5,pow_le_pow_right₀ hz'.le (by decide : 5 ≤ 6)]

theorem rate (hq : 0 < q) (hε : 0 < ε) (hd : 0 < δ) (ht : 32*δ ≤ ε) :
    ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → ∃ L Z K, Rate n q ε δ L Z K := by
  let a := max 2 (max (1000/ε) (100/(q*ε^2)))
  refine ⟨max 100 (a^8),?_⟩
  intro n hn
  obtain ⟨hn,ha⟩ := max_le_iff.mp hn
  have hn' : 0 < n := by linarith only [hn]
  let Z := exp (log n/8)
  have he : Z^8 = n := by
    unfold Z
    rw [← exp_nat_mul,show (↑(8:ℕ):ℝ)*(log n/8) = log n by norm_num; ring,exp_log hn']
  have h₀ : a ≤ Z := by
    by_contra! hh
    exact (pow_lt_pow_left₀ hh (exp_pos _).le (show (8:ℕ) ≠ 0 by decide)).not_ge (ha.trans he.ge)
  obtain ⟨hz,hh⟩ := max_le_iff.mp h₀
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hh
  rw [div_le_iff₀ hε,mul_comm] at h₁
  rw [div_le_iff₀ (by positivity),mul_comm] at h₂
  exact ⟨_,_,_,rate_of_root hn hz he hq hε hd ht h₁ h₂⟩

end
end ListEFL.Prefix
end PrefixRate

section PrefixRanks
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}

def rank (P : Instance n t) (i : P.Row) : ℝ := (P.edges i).card
def high (P : Instance n t) (J : Finset P.Row) (δ : ℝ) :=
  J.filter fun i => δ*n ≤ rank P i
def clipped (P : Instance n t) (δ : ℝ) (i : P.Row) : Finset (Fin n) :=
  if δ*n ≤ rank P i then ∅ else P.edges i

def lengthAt (P : Instance n t) (δ : ℝ) (i : P.Row) : ℝ := (clipped P δ i).card
def charge (P : Instance n t) (A : Fin n → Fin n → P.Colour → ℝ)
    (x : Fin n) := Held.price P.edges (A x)
def light (P : Instance n t) (A : Fin n → Fin n → P.Colour → ℝ)
    (δ : ℝ) (x : Fin n) := Held.price (clipped P δ) (A x)

theorem rank_pos (P : Instance n t) (i : P.Row) : 0 ≤ rank P i := Nat.cast_nonneg _
theorem rank_le (P : Instance n t) (i : P.Row) : rank P i ≤ n := by
  unfold rank
  exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem length_bounds (P : Instance n t) (δ : ℝ) (i : P.Row) :
    0 ≤ lengthAt P δ i ∧ lengthAt P δ i ≤ rank P i := by
  refine ⟨Nat.cast_nonneg _,?_⟩
  unfold lengthAt clipped rank
  split <;> simp

theorem square_bound (P : Instance n t) (J : Finset P.Row) :
    (∑ i ∈ J, (rank P i)^2) ≤ 2*(n:ℝ)*(t*n:ℕ) := by
  have h₁ := volume (P.codeg.mono (subset_univ J))
  have h₂ : (∑ i ∈ J, (P.edges i).card^2) ≤ 2*n*(t*n) := by
    have ha : n*(n-1)*t ≤ n*n*t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    apply le_trans _ ((Nat.mul_le_mul_left 2 (h₁.trans ha)).trans_eq (by ring))
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [sq,← mul_assoc,mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by have := P.size i; omega)
  unfold rank
  exact_mod_cast h₂

theorem rank_bound (he : ∀ i ∈ J, r ≤ rank P i) :
    r*(∑ i ∈ J, rank P i) ≤ 2*(n:ℝ)*(t*n:ℕ) := by
  apply le_trans _ (square_bound P J)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [sq]; exact mul_le_mul_of_nonneg_right (he i hi) (rank_pos _ _)

theorem large_bound (hδ : 0 ≤ δ) (P : Instance n t) (J : Finset P.Row) :
    ((high P J δ).card:ℝ)*(δ*n)^2 ≤ 2*(n:ℝ)*(t*n:ℕ) := by
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (square_bound P (high P J δ))
  apply sum_le_sum
  intro i hi
  exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2 _

end
end ListEFL.Prefix
end PrefixRanks

section PrefixAllowance
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable (h : Rate n q ε δ L Z K) (ht : 1 ≤ t) (hr : ∀ i ∈ J, r ≤ rank P i)
    (hm : 4 ≤ r*(q*ε)) (hs : ∀ i ∈ J, 0 ≤ s i ∧ s i ≤ rank P i)

include h ht hr hm hs

theorem allowance_bound : allowance s L Z (q*(t*n:ℕ)) J ≤ ε*n := by
  have hq := h.fraction
  have he := h.tolerance
  have hn : 0 < (n:ℝ) := by linarith only [h.order]
  have hu : 0 < (t:ℝ) := by exact_mod_cast ht
  have hv : 0 < (↑(t*n:ℕ):ℝ) := by rw [Nat.cast_mul]; positivity
  have hx : 0 < r := pos_of_mul_pos_left (by linarith only [hm] : 0 < r*(q*ε)) (by positivity)
  have h₁ : r*(∑ i ∈ J, s i) ≤ 2*(n:ℝ)*(t*n:ℕ) :=
    (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => (hs i hi).2) hx.le).trans (rank_bound hr)
  have h₂ : (∑ i ∈ J, s i^2) ≤ 2*(n:ℝ)*(t*n:ℕ) := by
    apply le_trans _ (square_bound P J)
    exact sum_le_sum fun i hi => pow_le_pow_left₀ (hs i hi).1 (hs i hi).2 _
  have h₃ : 2*(∑ i ∈ J, s i) ≤ (q*ε)*n*(t*n:ℕ) := by
    apply le_of_mul_le_mul_left _ hx
    linarith only [h₁,mul_le_mul_of_nonneg_right hm (mul_nonneg hn.le hv.le)]
  unfold allowance
  rw [div_le_iff₀ (by positivity),sum_add_distrib,← mul_sum]
  have h₄ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg h.speed.le h.positive.le)
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h.variance (mul_nonneg hn.le hv.le)]

omit ht hr hm in
theorem sparse_bound :
    10*(J.filter (fun i => K < s i)).card ≤ t*n := by
  let H := J.filter (fun i => K < s i)
  have h₁ : (H.card:ℝ)*K^2 ≤ 2*(n:ℝ)*(t*n:ℕ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (square_bound P H)
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,h'⟩ := mem_filter.mp hi
    exact pow_le_pow_left₀ h.rank.le (h'.le.trans (hs i hi).2) _
  rw [h.square] at h₁
  have h₂ : 10*(H.card:ℝ) ≤ (t*n:ℕ) := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by linarith only [h.order])
    linarith only [h₁,mul_nonneg (Nat.cast_nonneg H.card) (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast h₂

omit hr hm hs in
theorem end_bound :
    6*K*(Real.log ((t:ℝ)+(t*n:ℕ))-Real.log t) ≤ ε*n := by
  have hu : 0 < (t:ℝ) := by exact_mod_cast ht
  rw [Nat.cast_mul,← Real.log_div (by positivity) hu.ne',
    show ((t:ℝ)+t*n)/t = n+1 by rw [add_div,div_self hu.ne',mul_div_cancel_left₀ _ hu.ne',add_comm]]
  exact h.final

end
end ListEFL.Prefix
end PrefixAllowance

section PrefixTickets
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable (h : Rate n (1/100) ε δ L Z K) (ht : 1 ≤ t)
    (ha : Chart A (fun _ => 1)) (hc : ∀ x v c, (t:ℝ)*A x v c ≤ 2)
    (hr : ∀ i ∈ J, r ≤ rank P i) (hm : 400 ≤ r*ε)

theorem test_cap {Y : Finset (Fin n)} (x : Fin n) (c : P.Colour)
    (hc : ∀ x v c, (t:ℝ)*A x v c ≤ 2) :
    (t:ℝ)*(∑ v ∈ Y, A x v c) ≤ 2*(Y.card:ℝ) := by
  rw [mul_sum,mul_comm 2,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun v _ => hc x v c

include h in
theorem clipped_limit (P : Instance n t) (i : P.Row) :
    Real.exp (L*(2*lengthAt P δ i)) ≤ Z := by
  apply le_trans _ h.small
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ h.speed.le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold lengthAt clipped
  split
  · rw [card_empty,Nat.cast_zero]; exact mul_nonneg h.cutoff.le (Nat.cast_nonneg _)
  exact le_of_not_ge (by assumption)

include h ha in
theorem light_fees (J : Finset P.Row) : Fees J (light P A δ) (lengthAt P δ) L Z := by
  refine ⟨h.speed,h.positive.le,fun i _ => (length_bounds P δ i).1,
    fun x _ _ c => sum_nonneg fun v _ => ha.pos x v c,
    fun x i _ => Held.price_total _ (A x) (ha.sum x) i,?_⟩
  intro i _
  exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith only [(length_bounds P δ i).1]) h.speed.le)) (clipped_limit h P i)

include h ht ha hc hr hm in
theorem tickets :
    Kit J P.lists (light P A δ) (lengthAt P δ) L Z K t (ε*n) (t*n) := by
  have hn : 100 ≤ n := by exact_mod_cast h.order
  have h₁ : 100 ≤ t*n := hn.trans (Nat.le_mul_of_pos_left n ht)
  have hs := fun i (_ : i ∈ J) => length_bounds P δ i
  refine ⟨h₁,fun i _ => P.exactLists i,light_fees h ha J,?_,by exact_mod_cast ht,
    h.rank.le,h.product,fun x _ _ c => test_cap x c hc,sparse_bound h hs,?_,end_bound h ht⟩
  · rw [Fintype.card_fin]
    exact le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) n]) h.tests
  have he := allowance_bound h ht hr (by linarith only [hm]) hs
  rwa [show 1/100*(↑(t*n:ℕ):ℝ) = (t*n:ℕ)/100 by ring] at he

theorem instances_nonempty (P : Instance n t) (hn : 0 < n) (ht : 1 ≤ t) :
    Nonempty P.Colour := by
  obtain ⟨i,_⟩ := P.shortEdge
  obtain ⟨c,_⟩ := card_pos.mp (show 0 < (P.lists i).card by rw [P.exactLists]; positivity)
  exact ⟨c⟩

end
end ListEFL.Prefix
end PrefixTickets

section PrefixCover
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable (h : Rate n (1/100) ε δ L Z K) (ht : 1 ≤ t)
    (ha : Chart A (fun _ => 1)) (hc : ∀ x v c, (t:ℝ)*A x v c ≤ 2)
    (hr : ∀ i ∈ J, r ≤ rank P i) (hm : 400 ≤ r*ε)

include hc ht

theorem restore (hu : ((high P J δ).card:ℝ) ≤ ε*t) (f : P.Row → P.Colour)
    (x : Fin n) :
    cost (charge P A) J f x ≤ cost (light P A δ) J f x+2*ε*n := by
  have h₀ : 0 < (t:ℝ) := by exact_mod_cast ht
  have he (i : P.Row) (_ : i ∈ J) :
      (t:ℝ)*charge P A x i (f i) ≤
      (t:ℝ)*light P A δ x i (f i) + if δ*n ≤ rank P i then (2:ℝ)*n else 0 := by
    unfold charge light Held.price clipped
    split
    · rw [sum_empty,mul_zero,zero_add]
      exact (test_cap x (f i) hc).trans (mul_le_mul_of_nonneg_left (rank_le P i) (by norm_num))
    rw [add_zero]
  have hh := sum_le_sum he
  rw [← mul_sum,sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ h₀
  unfold high at hu
  unfold cost
  linarith only [hh,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)]

include h ha hr hm

theorem near (z : Close P.edges J t k) (hu : ((high P J δ).card:ℝ) ≤ ε*t) :
    ∃ f, Coloured P.edges J P.lists (charge P A) (13*ε*n) f := by
  have hn : 100 ≤ n := by exact_mod_cast h.order
  let _ := instances_nonempty P (by omega) ht
  obtain ⟨f,hf⟩ := critical z (tickets h ht ha hc hr hm) (fun i _ => clipped_limit h P i)
    (mul_nonneg h.tolerance.le (Nat.cast_nonneg _))
  refine ⟨f,hf.listed,hf.proper,hf.twice,fun x => ?_⟩
  apply le_trans (restore ht hc hu f x)
  linarith only [hf.paid x]

omit hc ht h ha hr hm in
theorem critical_stage (he : 0 < ε) (hd : 0 < δ) (hs : 32*δ ≤ ε) :
    ∃ n₀ : ℝ, ∀ {n t k : ℕ} (P : Instance n t) (J : Finset P.Row)
        (A : Fin n → Fin n → P.Colour → ℝ) (r : ℝ),
      n₀ ≤ n → Close P.edges J t k → 400 ≤ r*ε → (∀ i ∈ J, r ≤ rank P i) →
      ((high P J δ).card:ℝ) ≤ ε*t →
      Chart A (fun _ => 1) → (∀ x v c, (t:ℝ)*A x v c ≤ 2) →
      ∃ f, Coloured P.edges J P.lists (charge P A) (13*ε*n) f := by
  obtain ⟨n₀,h₀⟩ := rate (show (0:ℝ) < 1/100 by norm_num) he hd hs
  refine ⟨n₀,?_⟩
  intro n t k P J A r hn z hm hr hu ha hc
  obtain ⟨L,Z,K,h⟩ := h₀ _ hn
  exact near h z.pos ha hc hr hm z hu

end
end ListEFL.Prefix
end PrefixCover
