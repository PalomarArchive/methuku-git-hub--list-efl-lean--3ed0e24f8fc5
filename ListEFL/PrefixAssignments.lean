module

public import ListEFL.EdgeOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section PrefixBand
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}


structure Band (P : Instance n t) (J : Finset P.Row) (m d : ℝ) : Prop where
  positive : 0 < d
  small : d ≤ 1/100000000
  length : 1 ≤ d*(m-1)
  low : ∀ i ∈ J, m ≤ rank P i
  high : ∀ i ∈ J, rank P i ≤ (1+d)*m
  below : ((1+d)*m)^2 ≤ (1-1/100000)*(n:ℝ)

variable (h : Band P J m d)
include h

theorem Band.long : 100000000 ≤ m := by
  have hh : 0 < m-1 :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h.length) h.positive.le
  linarith only [h.length,mul_le_mul_of_nonneg_right h.small hh.le]

theorem Band.upper (hi : i ∈ J) :
    (∑ j ∈ J, ((P.edges i ∩ P.edges j).card:ℝ)) ≤ (1+3*d)*(↑(t*n:ℕ):ℝ) := by
  have hr : rank P i ≤ (1+3*d)*(m-1) := by
    linarith only [h.high i hi,h.length,h.small]
  have hh := sum_le_sum (s := P.edges i) fun v _ => weighted_degree h.low v
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hh
  change _ ≤ rank P i*(↑(t*n:ℕ):ℝ) at hh
  rw [← Nat.cast_sum,degree_sum,Nat.cast_sum]
  change ∑ v ∈ P.edges i, degree P J v ≤ _
  apply le_of_mul_le_mul_right _ (show 0 < m-1 by linarith only [h.long])
  linarith only [hh,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (t*n))]

theorem Band.max (hi : i ∈ J) : ((around P J i).card:ℝ) ≤ (1+3*d)*(↑(t*n:ℕ):ℝ) := by
  apply (around_bound _ _ _).trans
  have hh := h.upper hi
  rwa [← Nat.cast_sum,degree_sum,Nat.cast_sum] at hh

theorem Band.exceptional (hi : i ∈ J) :
    ((J.filter fun j => m < 1000000*((P.edges i ∩ P.edges j).card:ℝ)).card:ℝ) ≤ (↑(t*n:ℕ):ℝ)/10 := by
  let S := J.filter fun j => m < 1000000*((P.edges i ∩ P.edges j).card:ℝ)
  have he := sum_le_sum (s := S) fun j hj =>
    (show m ≤ 1000000*((P.edges i ∩ P.edges j).card:ℝ) from (mem_filter.mp hj).2.le)
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  have hh : (∑ j ∈ S, ((P.edges i ∩ P.edges j).card:ℝ)) ≤ (1+3*d)*(↑(t*n:ℕ):ℝ) :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
      (h.upper hi)
  have ht := Nat.cast_nonneg (α := ℝ) (t*n)
  change (S.card:ℝ) ≤ _
  linarith only [he,hh,mul_le_mul_of_nonneg_left h.long (Nat.cast_nonneg S.card),
    mul_le_mul_of_nonneg_right h.small ht,ht]

theorem Band.common (hi : i ∈ J) (hj : j ∈ J)
    (he : 1000000*((P.edges i ∩ P.edges j).card:ℝ) ≤ m) :
    ((around P J i ∩ around P J j).card:ℝ) ≤ (1-1/200000)*(↑(t*n:ℕ):ℝ) := by
  have hw := sum_le_sum (s := P.edges i ∩ P.edges j) fun v _ => weighted_degree h.low v
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hw
  have hh : (∑ v ∈ P.edges i ∩ P.edges j, degree P J v) ≤ (↑(t*n:ℕ):ℝ)/500000 := by
    apply le_of_mul_le_mul_right _ (show 0 < m-1 by linarith only [h.long])
    have ht := Nat.cast_nonneg (α := ℝ) (t*n)
    linarith only [hw,mul_le_mul_of_nonneg_right he ht,mul_le_mul_of_nonneg_right h.long ht,ht]
  have hu := mul_le_mul (h.high i hi) (h.high j hj) (rank_pos _ _) ((rank_pos _ _).trans (h.high i hi))
  rw [← sq] at hu
  apply le_trans (linked P J i j)
  have ht := Nat.cast_nonneg (α := ℝ) (t*n)
  rw [Nat.cast_mul] at hh ht ⊢
  linarith only [hh,mul_le_mul_of_nonneg_right (hu.trans h.below) (Nat.cast_nonneg (α := ℝ) t),ht]

end
end ListEFL.Prefix
end PrefixBand

section PrefixLoose
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}


def good (P : Instance n t) (J : Finset P.Row) (i : P.Row) :=
  (around P J i).filter fun j => (↑(t*n:ℕ):ℝ)/1000000 ≤ ((around P J i \ around P J j).card:ℝ)

structure Loose (P : Instance n t) (J : Finset P.Row) (d : ℝ) : Prop where
  upper : ∀ i ∈ J, ((around P J i).card:ℝ) ≤ (1+3*d)*(↑(t*n:ℕ):ℝ)
  supply : ∀ i ∈ J, (1-3*d)*(↑(t*n:ℕ):ℝ) ≤ ((around P J i).card:ℝ) →
    (↑(t*n:ℕ):ℝ)/2 ≤ ((good P J i).card:ℝ)

theorem Band.loose (h : Band P J m d) : Loose P J d := by
  refine ⟨fun _ hi => h.max hi,?_⟩
  intro i hi hs
  let B := J.filter fun j => m < 1000000*((P.edges i ∩ P.edges j).card:ℝ)
  have hh : (B.card:ℝ) ≤ (↑(t*n:ℕ):ℝ)/10 := h.exceptional hi
  have ht := Nat.cast_nonneg (α := ℝ) (t*n)
  have ha := mul_le_mul_of_nonneg_right h.small ht
  have hu : around P J i \ B ⊆ good P J i := by
    intro j hj
    obtain ⟨hj,hb⟩ := mem_sdiff.mp hj
    have h₁ := (mem_filter.mp hj).1
    have h₂ := h.common hi h₁ (le_of_not_gt fun h' => hb (mem_filter.mpr ⟨h₁,h'⟩))
    have he := congrArg (fun a : ℕ => (a:ℝ)) (card_sdiff_add_card_inter (around P J i) (around P J j))
    rw [Nat.cast_add] at he
    exact mem_filter.mpr ⟨hj,by linarith only [hs,he,h₂,ha,ht]⟩
  have h₁ : (around P J i).card ≤ (good P J i).card+B.card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card hu) _)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr h₁
  rw [Nat.cast_add] at h₂
  linarith only [hh,h₂,hs,ht,ha]

def outer (P : Instance n t) (J : Finset P.Row) (m d : ℝ) :=
  J.filter fun i => (1+d)*m < rank P i

theorem band_or_close (h : Packed P J m u) (hn : 200000000000000 ≤ n)
    (hd : 0 < d) (hh : d ≤ 1/100000000) (hr : 1 ≤ d*(m-1)) :
    (∃ k, Close P.edges J t k) ∨ Band P (J \ outer P J m d) m d := by
  refine (window_split hn h.copies h.low (by linarith only [h.base]) hh hd.le).imp_right fun he =>
    ⟨hd,hh,hr,fun i hi => h.low _ (mem_sdiff.mp hi).1,?_,he⟩
  intro i hi
  obtain ⟨hi,hb⟩ := mem_sdiff.mp hi
  exact le_of_not_gt fun h₁ => hb (mem_filter.mpr ⟨hi,h₁⟩)

end
end ListEFL.Prefix
end PrefixLoose

section PrefixSignal
namespace ListEFL.Prefix
open Finset Real
noncomputable section
open Classical
variable {I C A X : Type} [DecidableEq I] [Fintype A] [Fintype X]
    {x : X} {J U S : Finset I} {T : Finset C} {f : I → C} {i : I}
    {p : X → Finset I → (I → C) → ℝ} {w : A → I → C → ℝ}
    {B : X → Finset I} {L Z α a b d N : ℝ}

def ticks (B : X → Finset I) (x : X) (U : Finset I) : ℝ := (U ∩ B x).card

def Drift (p : X → Finset I → (I → C) → ℝ) (B : X → Finset I)
    (U : Finset I) (i : I) (f : I → C) (T : Finset C) : Prop :=
  ∀ x, (if i ∈ B x then
    (∀ c ∈ T, |p x U (Function.update f i c) - p x (U.erase i) f| ≤ 2) ∧
      (∑ c ∈ T, (p x U (Function.update f i c) - p x (U.erase i) f)) ≤ 0
    else ∀ c ∈ T, p x U (Function.update f i c) ≤ p x (U.erase i) f)

def bill (p : X → Finset I → (I → C) → ℝ) (B : X → Finset I) (L b : ℝ)
    (U : Finset I) (f : I → C) (x : X) :=
  exp (L*(p x U f - b - 4*L*ticks B x U))

omit [Fintype X] in
theorem ticks_step (hi : i ∈ U) :
    ticks B x U = ticks B x (U.erase i) + if i ∈ B x then 1 else 0 := by
  have he : U.erase i ∩ B x = (U ∩ B x).erase i := by ext; simp
  unfold ticks
  rw [he]
  split
  next h => exact_mod_cast (card_erase_add_one (mem_inter.mpr ⟨hi,h⟩)).symm
  next h => rw [erase_eq_of_notMem (fun ha => h (mem_inter.mp ha).2),add_zero]

theorem centered {g : C → ℝ} (hl : 0 < L) (hs : 2*L ≤ 1)
    (hg : ∀ c ∈ T, |g c| ≤ 2) (he : ∑ c ∈ T, g c ≤ 0) :
    (∑ c ∈ T, exp (L*g c)) ≤ T.card*exp (4*L^2) := by
  have ht (c : C) (hc : c ∈ T) : exp (L*g c) ≤ (1+4*L^2)+L*g c := by
    have hh : |L*g c| ≤ 2*L := by
      rw [abs_mul,abs_of_pos hl,mul_comm 2]
      exact mul_le_mul_of_nonneg_left (hg c hc) hl.le
    have hb := (abs_le.mp (abs_exp_sub_one_sub_id_le (hh.trans hs))).2
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [sq_abs] at h₁
    linarith only [hb,h₁]
  apply le_trans (sum_le_sum ht)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  apply le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hl.le he))
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (4*L^2)]) (Nat.cast_nonneg _)

omit [Fintype X] in
theorem signal_step (hl : 0 < L) (hs : 2*L ≤ 1) (hi : i ∈ U) (hd : Drift p B U i f T) (x : X) :
    (∑ c ∈ T, bill p B L b U (Function.update f i c) x) ≤
      T.card*bill p B L b (U.erase i) f x := by
  have he := hd x
  unfold bill
  rw [ticks_step hi]
  by_cases hb : i ∈ B x
  · rw [ite_eq_left hb] at he ⊢
    let r := L*(p x (U.erase i) f-b-4*L*(ticks B x (U.erase i)+1))
    have hh := mul_le_mul_of_nonneg_left (centered hl hs he.1 he.2) (exp_pos r).le
    rw [mul_sum,mul_left_comm _ (T.card:ℝ),← exp_add] at hh
    apply le_trans _ (hh.trans_eq ?_)
    · apply sum_le_sum
      intro c _
      rw [← exp_add]
      exact le_of_eq (by dsimp [r]; ring_nf)
    dsimp [r]; ring_nf
  rw [ite_eq_right hb] at he ⊢
  rw [add_zero,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun c hc => exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub (sub_le_sub (he c hc) le_rfl) le_rfl) hl.le)

def watch (p : X → Finset I → (I → C) → ℝ) (B : X → Finset I) (L b a : ℝ)
    (U : Finset I) (f : I → C) := a*∑ x, bill p B L b U f x

theorem watch_step (hl : 0 < L) (hs : 2*L ≤ 1) (ha : 0 ≤ a)
    (hi : i ∈ U) (hd : Drift p B U i f T) :
    (∑ c ∈ T, watch p B L b a U (Function.update f i c)) ≤
      T.card*watch p B L b a (U.erase i) f := by
  unfold watch
  rw [← mul_sum,sum_comm,mul_left_comm (T.card:ℝ)]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [mul_sum]
  exact sum_le_sum fun x _ => signal_step hl hs hi hd x

theorem watch_pos (ha : 0 ≤ a) :
    0 ≤ watch p B L b a U f := mul_nonneg ha (sum_nonneg fun _ _ => (exp_pos _).le)

theorem watch_start (ha : 0 ≤ a) (hl : 0 < L) (hh : ∀ x, p x ∅ f ≤ 0)
    (he : Fintype.card X * exp (-(L*b)) ≤ 1/2) :
    watch p B L b a ∅ f ≤ a*(1/2) := by
  unfold watch
  apply mul_le_mul_of_nonneg_left _ ha
  apply le_trans _ he
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  unfold bill
  simp only [ticks,empty_inter,card_empty,Nat.cast_zero,mul_zero,sub_zero]
  exact exp_le_exp.mpr (by linarith only [mul_nonpos_of_nonneg_of_nonpos hl.le (hh x)])

theorem watch_end (ha : 0 < a) (hl : 0 < L) (hh : watch p B L b a J f ≤ a) (x : X) :
    p x J f ≤ b+4*L*ticks B x J := by
  have h₀ := le_of_mul_le_mul_left (hh.trans_eq (mul_one a).symm) ha
  have he := (single_le_sum (f := bill p B L b J f)
    (fun _ _ => (exp_pos _).le) (mem_univ x)).trans h₀
  have h₁ := exp_le_one_iff.mp he
  have h₂ := nonpos_of_mul_nonpos_right h₁ hl
  linarith only [h₂]

end
end ListEFL.Prefix
end PrefixSignal

section PrefixTrack
namespace ListEFL.Prefix
open Finset Real
noncomputable section
open Classical
variable {I C A X : Type} [DecidableEq I] [Fintype A] [Fintype X]
    {x : X} {J U S : Finset I} {T : Finset C} {f : I → C} {i : I}
    {p : X → Finset I → (I → C) → ℝ} {w : A → I → C → ℝ}
    {B : X → Finset I} {L Z α a b d N : ℝ}
variable [Fintype C] {q n : ℝ} {s : I → ℝ} {ok : Finset I → (I → C) → Prop}

structure Trackable (N α : ℝ) : Prop where
  positive : 0 < α
  unit : α ≤ 1
  tail : N^4 * exp (-(α/64*(α/2*N))) ≤ 1/2

theorem trackable (ha : 0 < α) (hb : α ≤ 1) :
    ∃ k : ℝ, ∀ N : ℝ, k ≤ N → Trackable N α := by
  obtain ⟨k,hk⟩ := Flow.tail_bound 4 (show 0 < α/64*(α/2) by positivity)
    (by norm_num : (0:ℝ) < 1/2)
  exact ⟨k,fun N hN => ⟨ha,hb,by rw [← mul_assoc]; exact hk N hN⟩⟩

def Feasible (J : Finset I) (q : ℝ) (ok : Finset I → (I → C) → Prop)
    (p : X → Finset I → (I → C) → ℝ) (B : X → Finset I) :=
  ∀ U ⊆ J, U.Nonempty → ∃ i ∈ U, ∀ f, ok (U.erase i) f →
    ∃ T : Finset C, q ≤ T.card ∧ (∀ c ∈ T, ok U (Function.update f i c)) ∧
      Drift p B U i f T

theorem track (ht : Trackable N α) (hf : Fees J w s L Z)
    (hn : 0 < n) (hN : 0 < N) (hq : 0 < q)
    (ha : Fintype.card A ≤ n) (he : 2*n ≤ exp (L*d))
    (hx : Fintype.card X ≤ N^4) (hb : ∀ x, ticks B x J ≤ 4*N)
    (hs : Feasible J q ok p B)
    (hi : ∃ f, ok ∅ f ∧ ∀ x, p x ∅ f ≤ 0) :
    ∃ f, ok J f ∧ (∀ a, cost w J f a ≤ allowance s L Z q J + d) ∧
      ∀ x, p x J f ≤ α*N := by
  have h₁ := ht.positive
  have hl : 0 < α/64 := by positivity
  let G := watch p B (α/64) (α/2*N) (2*n)
  have hg : Steps J w L Z (allowance s L Z q) ok G := by
    intro U hu hne
    obtain ⟨i,hi,hu'⟩ := hs U hu hne
    refine ⟨i,hi,?_⟩
    intro f hf'
    obtain ⟨T,hc,hg,h⟩ := hu' f hf'
    exact ⟨T,card_pos.mp (by exact_mod_cast hq.trans_le hc),hg,
      hf.valid (hu hi) hi hq hc,watch_step hl (by linarith only [ht.unit]) (by positivity) hi h⟩
  obtain ⟨f,hf',hi⟩ := hi
  have h₀ : potential w L (allowance s L Z q) ∅ f ≤ n := by
    simpa [potential,cost,allowance] using ha
  have h₂ : G ∅ f ≤ 2*n*(1/2) := watch_start (by positivity) hl hi
    ((mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans ht.tail)
  obtain ⟨g,hg,hc⟩ := walk (b := 2*n) hf.rate hf.upper hg
    ⟨f,hf',by linarith only [h₀,h₂]⟩
  have h₃ : G J g ≤ 2*n :=
    le_trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => (exp_pos _).le)) hc
  have h₄ : potential w L (allowance s L Z q) J g ≤ 2*n :=
    le_trans (le_add_of_nonneg_right (watch_pos (by positivity))) hc
  refine ⟨_,hg,extract hf.rate h₄ he,fun x => ?_⟩
  apply le_trans (watch_end (by positivity) hl h₃ x)
  linarith only [mul_le_mul_of_nonneg_left (hb x) h₁.le,mul_nonneg h₁.le hN.le]

end
end ListEFL.Prefix
end PrefixTrack

section PrefixSupport
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}

def used (P : Instance n t) (U : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :=
  (around P U i).image f

def spent (P : Instance n t) (δ : ℝ) (U : Finset P.Row) (f : P.Row → P.Colour) (c : P.Colour) :=
  ∑ i ∈ U, if f i = c then lengthAt P δ i else 0

def full (P : Instance n t) (δ ζ : ℝ) (U : Finset P.Row) (f : P.Row → P.Colour) :=
  univ.filter fun c => ζ*n < spent P δ U f c

theorem length_cut (P : Instance n t) (i : P.Row) (hd : 0 ≤ δ) :
    lengthAt P δ i ≤ δ*n := by
  by_cases he : δ*n ≤ rank P i
  · simp [lengthAt,clipped,he,mul_nonneg hd (Nat.cast_nonneg n)]
  exact (length_bounds P δ i).2.trans (le_of_not_ge he)

theorem spent_pos (P : Instance n t) (δ : ℝ) (U : Finset P.Row)
    (f : P.Row → P.Colour) (c : P.Colour) : 0 ≤ spent P δ U f c :=
  sum_nonneg fun _ _ => by split; exact (length_bounds _ _ _).1; exact le_rfl

theorem spent_total (P : Instance n t) (δ : ℝ) (U : Finset P.Row) (f : P.Row → P.Colour) :
    ∑ c, spent P δ U f c ≤ mass P U := by
  unfold spent
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  simpa using (length_bounds P δ i).2

theorem full_bound (hn : 0 < n) (hz : 0 < ζ) (hr : ∀ i ∈ U, r ≤ rank P i)
    (hq : 0 < q) (hs : 2 ≤ r*ζ*q) (δ : ℝ) (f : P.Row → P.Colour) :
    ((full P δ ζ U f).card:ℝ) ≤ q*(↑(t*n:ℕ):ℝ) := by
  have he := sum_le_sum (s := full P δ ζ U f) fun c hc => (mem_filter.mp hc).2.le
  rw [sum_const,nsmul_eq_mul] at he
  have hh := he.trans ((sum_le_univ_sum_of_nonneg (spent_pos P δ U f)).trans
    (spent_total P δ U f))
  unfold mass at hh
  have ht : 0 < r := pos_of_mul_pos_left
    (pos_of_mul_pos_left (show 0 < r*ζ*q by linarith only [hs]) hq.le) hz.le
  apply le_of_mul_le_mul_left _ (show 0 < r*ζ*n by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh ht.le,rank_bound hr,
    mul_le_mul_of_nonneg_right hs (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (Nat.cast_nonneg (α := ℝ) (t*n)))]

theorem spent_step (hi : i ∈ U) (c : P.Colour) (f : P.Row → P.Colour) (δ : ℝ) (z : P.Colour) :
    spent P δ U (Function.update f i c) z =
      spent P δ (U.erase i) f z + if c = z then lengthAt P δ i else 0 := by
  rw [spent,← sum_erase_add _ _ hi,Function.update_self,spent]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem used_step (hi : i ∈ U) (c : P.Colour) (f : P.Row → P.Colour) (j : P.Row) :
    used P U (Function.update f i c) j =
      if hit P.edges j i then insert c (used P (U.erase i) f j) else used P (U.erase i) f j := by
  have he : used P U (Function.update f i c) j =
      used P (insert i (U.erase i)) (Function.update f i c) j := by rw [insert_erase hi]
  have hh : (around P (U.erase i) j).image (Function.update f i c) = used P (U.erase i) f j :=
    image_congr fun _ h => Function.update_of_ne (mem_erase.mp (mem_filter.mp h).1).1 _ _
  rw [he,used,around,filter_insert]
  unfold around at hh
  split <;> simp only [image_insert,Function.update_self,hh]

end
end ListEFL.Prefix
end PrefixSupport

section PrefixRun
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}

structure Run (P : Instance n t) (D : P.Row → Finset P.Colour) (δ ζ : ℝ)
    (U : Finset P.Row) (f : P.Row → P.Colour) : Prop where
  listed : ∀ i ∈ U, f i ∈ D i
  proper : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → hit P.edges i j → f i ≠ f j
  cap : ∀ c, spent P δ U f c ≤ ζ*n

def after (P : Instance n t) (D : P.Row → Finset P.Colour) (U : Finset P.Row)
    (f : P.Row → P.Colour) (i : P.Row) := D i \ used P U f i

def options (P : Instance n t) (D : P.Row → Finset P.Colour) (δ ζ : ℝ) (U : Finset P.Row)
    (f : P.Row → P.Colour) (i : P.Row) := after P D U f i \ full P δ ζ U f

theorem hit_symm (h : hit P.edges i j) : hit P.edges j i := by
  unfold hit at *
  rwa [inter_comm]

theorem mem_used : c ∈ used P U f i ↔ ∃ j ∈ U, hit P.edges i j ∧ f j = c := by
  simp [used,around,and_assoc]

theorem run_empty (P : Instance n t) (D : P.Row → Finset P.Colour) (δ : ℝ)
    (hz : 0 ≤ ζ) (f : P.Row → P.Colour) : Run P D δ ζ ∅ f :=
  ⟨by simp,by simp,fun _ => by simp [spent,mul_nonneg hz (Nat.cast_nonneg n)]⟩

theorem Run.step (hi : i ∈ U) (hf : Run P D δ (2*ζ) (U.erase i) f)
    (hd : 0 ≤ δ) (hz : δ ≤ ζ) (hc : c ∈ options P D δ ζ (U.erase i) f i) :
    Run P D δ (2*ζ) U (Function.update f i c) := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
  obtain ⟨hl,hu⟩ := mem_sdiff.mp ha
  have he (j : P.Row) (hj : j ∈ U) (hne : j ≠ i) (h : hit P.edges i j) : f j ≠ c :=
    fun hh => hu (mem_used.mpr ⟨j,mem_erase.mpr ⟨hne,hj⟩,h,hh⟩)
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j; simpa using hl
    rw [Function.update_of_ne h]
    exact hf.listed _ (mem_erase.mpr ⟨h,hj⟩)
  · intro j hj l h₁ hne h
    by_cases h₂ : j = i
    · subst j; rw [Function.update_self,Function.update_of_ne (Ne.symm hne)]
      exact Ne.symm (he l h₁ (Ne.symm hne) h)
    rw [Function.update_of_ne h₂]
    by_cases h₃ : l = i
    · subst l; rw [Function.update_self]; exact he j hj h₂ (hit_symm h)
    rw [Function.update_of_ne h₃]
    exact hf.proper _ (mem_erase.mpr ⟨h₂,hj⟩) _ (mem_erase.mpr ⟨h₃,h₁⟩) hne h
  intro a
  rw [spent_step hi]
  split
  next h =>
    subst a
    have hu : spent P δ (U.erase i) f c ≤ ζ*n := le_of_not_gt fun ht =>
      hb (mem_filter.mpr ⟨mem_univ _,ht⟩)
    linarith only [hu,length_cut P i hd,mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg (α := ℝ) n)]
  rw [add_zero]; exact hf.cap _

theorem used_join (hd : Disjoint U V) (i : P.Row) :
    used P (U ∪ V) (piece U f g) i = used P U f i ∪ used P V g i := by
  ext c
  rw [mem_used,mem_union,mem_used,mem_used]
  constructor
  · rintro ⟨j,hj,h,rfl⟩
    rcases mem_union.mp hj with hj|hj
    · exact Or.inl ⟨j,hj,h,(ite_eq_left hj).symm⟩
    exact Or.inr ⟨j,hj,h,(ite_eq_right (disjoint_right.mp hd hj)).symm⟩
  rintro (⟨j,hj,h,rfl⟩|⟨j,hj,h,rfl⟩)
  · exact ⟨j,mem_union_left _ hj,h,ite_eq_left hj⟩
  exact ⟨j,mem_union_right _ hj,h,ite_eq_right (disjoint_right.mp hd hj)⟩

end
end ListEFL.Prefix
end PrefixRun

section PrefixRunJoin
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}

theorem Run.mono (hf : Run P D δ ζ U f) (hs : ∀ i ∈ U, D i ⊆ E i) (hz : ζ ≤ γ) :
    Run P E δ γ U f := ⟨fun i hi => hs i hi (hf.listed i hi),hf.proper,fun c =>
      (hf.cap c).trans (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _))⟩

theorem Run.join (hf : Run P D δ ζ U f) (hg : Run P (after P D U f) δ γ V g)
    (hd : Disjoint U V) : Run P D δ (ζ+γ) (U ∪ V) (piece U f g) := by
  have h₁ (i : P.Row) (hi : i ∈ U) : piece U f g i = f i := ite_eq_left hi
  have h₂ (i : P.Row) (hi : i ∈ V) : piece U f g i = g i := ite_eq_right (disjoint_right.mp hd hi)
  have h₃ (i : P.Row) (hi : i ∈ U) (j : P.Row) (hj : j ∈ V) (h : hit P.edges j i) : f i ≠ g j :=
    fun he => (mem_sdiff.mp (hg.listed j hj)).2 (mem_used.mpr ⟨i,hi,h,he⟩)
  constructor
  · intro i hi
    rcases mem_union.mp hi with he|he
    · rw [h₁ i he]; exact hf.listed i he
    rw [h₂ i he]; exact (mem_sdiff.mp (hg.listed i he)).1
  · intro i hi j hj hn h
    rcases mem_union.mp hi with ha|ha <;> rcases mem_union.mp hj with hb'|hb'
    · rw [h₁ i ha,h₁ j hb']; exact hf.proper i ha j hb' hn h
    · rw [h₁ i ha,h₂ j hb']; exact h₃ i ha j hb' (hit_symm h)
    · rw [h₂ i ha,h₁ j hb']; exact Ne.symm (h₃ j hb' i ha h)
    rw [h₂ i ha,h₂ j hb']; exact hg.proper i ha j hb' hn h
  intro c
  rw [add_mul]
  apply le_trans _ (add_le_add (hf.cap c) (hg.cap c))
  rw [spent,sum_union hd,spent,spent]
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun i hi => by rw [h₁ i hi])
  exact le_of_eq (sum_congr rfl fun i hi => by rw [h₂ i hi])

theorem after_join (hd : Disjoint U V) :
    after P (after P D U f) V g = after P D (U ∪ V) (piece U f g) := by
  funext i
  unfold after
  rw [used_join hd,sdiff_sdiff_left]
  rfl

theorem after_size (P : Instance n t) (U : Finset P.Row) (D : P.Row → Finset P.Colour)
    (f : P.Row → P.Colour) (i : P.Row) :
    ((D i).card:ℝ) ≤ ((after P D U f i).card:ℝ)+(around P U i).card := by
  have h : (D i).card ≤ (after P D U f i).card+(around P U i).card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left card_image_le _)
  exact_mod_cast h

end
end ListEFL.Prefix
end PrefixRunJoin

section PrefixGreedy
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}

theorem Rate.fees (h : Rate n q ε δ L Z K) (ha : Chart A (fun _ => 1)) (J : Finset P.Row) : Fees J (light P A δ) (lengthAt P δ) L Z := by
  refine ⟨h.speed,h.positive.le,fun i _ => (length_bounds P δ i).1,
    fun x _ _ c => sum_nonneg fun v _ => ha.pos x v c,
    fun x i _ => Held.price_total _ (A x) (ha.sum x) i,?_⟩
  intro i _
  exact le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith only [length_cut P i h.cutoff.le,mul_nonneg h.cutoff.le (Nat.cast_nonneg (α := ℝ) n)]) h.speed.le)) h.small

structure Budget (P : Instance n t) (J : Finset P.Row)
    (A : Fin n → Fin n → P.Colour → ℝ) (δ ζ q ε r : ℝ) : Prop where
  order : 1 ≤ n
  copies : 1 ≤ t
  cap : δ ≤ ζ
  chart : Chart A (fun _ => 1)
  scale : ∃ L Z K, Rate n q ε δ L Z K
  minimum : ∀ i ∈ J, r ≤ rank P i
  costs : 4 ≤ r*(q*ε)
  users : 2 ≤ r*ζ*q

def Ready (P : Instance n t) (D : P.Row → Finset P.Colour) (J : Finset P.Row) (q : ℝ) :=
  ∀ U ⊆ J, U.Nonempty → ∃ i ∈ U, 2*q*(↑(t*n:ℕ):ℝ)+(around P U i).card ≤ ((D i).card:ℝ)

variable (h : Budget P J A δ ζ q ε r)
include h

theorem Budget.restrict (hu : U ⊆ J) : Budget P U A δ ζ q ε r :=
  ⟨h.order,h.copies,h.cap,h.chart,h.scale,fun i hi => h.minimum i (hu hi),h.costs,h.users⟩

theorem Budget.basic : 0 < q ∧ 0 < ε ∧ 0 < δ ∧ 0 < ζ ∧ 0 < (↑(t*n:ℕ):ℝ) := by
  obtain ⟨_,_,_,ht⟩ := h.scale
  exact ⟨ht.fraction,ht.tolerance,ht.cutoff,ht.cutoff.trans_le h.cap,
    by exact_mod_cast Nat.mul_pos h.copies h.order⟩

theorem Budget.full (hf : U ⊆ J) (f : P.Row → P.Colour) :
    ((Prefix.full P δ ζ U f).card:ℝ) ≤ q*(↑(t*n:ℕ):ℝ) :=
  full_bound h.order h.basic.2.2.2.1 (h.restrict hf).minimum h.basic.1 h.users δ f

theorem Budget.choices (hu : U ⊆ J) (f : P.Row → P.Colour)
    (hh : 2*q*(↑(t*n:ℕ):ℝ)+(around P U i).card ≤ ((D i).card:ℝ)) :
    q*(↑(t*n:ℕ):ℝ) ≤ ((options P D δ ζ (U.erase i) f i).card:ℝ) := by
  have hs : ((after P D (U.erase i) f i).card:ℝ) ≤ ((options P D δ ζ (U.erase i) f i).card:ℝ)+
      (Prefix.full P δ ζ (U.erase i) f).card := by
    unfold options
    exact_mod_cast card_le_card_sdiff_add_card
  have ht : ((around P (U.erase i) i).card:ℝ) ≤ (around P U i).card :=
    Nat.cast_le.mpr (card_le_card (around_mono (erase_subset _ _) _))
  linarith only [hs,ht,hh,after_size P (U.erase i) D f i,h.full ((erase_subset i U).trans hu) f]

theorem Budget.run (hd : Ready P D J q) :
    ∃ f, Run P D δ (2*ζ) J f ∧ ∀ x, cost (light P A δ) J f x ≤ 2*ε*n := by
  obtain ⟨L,Z,K,ht⟩ := h.scale
  obtain ⟨hq,he,hδ,hζ,hN⟩ := h.basic
  obtain ⟨c⟩ := instances_nonempty P h.order h.copies
  have hn : Fintype.card (Fin n) ≤ Real.exp (L*(ε*n)) := by
    rw [Fintype.card_fin]
    exact le_trans (by linarith only [Nat.cast_nonneg (α := ℝ) n]) ht.tests
  have hc := ample (d := ε*n) (ok := Run P D δ (2*ζ)) (Rate.fees ht h.chart J) (mul_pos hq hN)
    ⟨fun _ => c,run_empty P D δ (show 0 ≤ 2*ζ by positivity) _⟩
  have hh := allowance_bound ht h.copies h.minimum h.costs (fun i _ => length_bounds P δ i)
  have hp : ∀ U ⊆ J, U.Nonempty → ∃ i ∈ U, ∀ f, Run P D δ (2*ζ) (U.erase i) f →
      ∃ T : Finset P.Colour, q*(↑(t*n:ℕ):ℝ) ≤ T.card ∧
        ∀ c ∈ T, Run P D δ (2*ζ) U (Function.update f i c) := by
    intro U hu hne
    obtain ⟨i,hi,hb⟩ := hd U hu hne
    exact ⟨i,hi,fun f hf => ⟨_,h.choices hu f hb,fun _ ha => hf.step hi hδ.le h.cap ha⟩⟩
  obtain ⟨f,hf,hg⟩ := hc hp hn
  exact ⟨f,hf,fun x => (hg x).trans (by linarith only [hh])⟩

end
end ListEFL.Prefix
end PrefixGreedy

section PrefixBudget
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable (h : Budget P J A δ ζ q ε r)
    {X : Type} [Fintype X] {Z₀ : X → Finset P.Row}
    {p : X → Finset P.Row → (P.Row → P.Colour) → ℝ}

include h in
theorem Budget.track (hd : Ready P D J q)
    (ht : Trackable (↑(t*n:ℕ):ℝ) α) (hx : Fintype.card X ≤ (↑(t*n:ℕ):ℝ)^4)
    (hb : ∀ x, ticks Z₀ x J ≤ 4*(↑(t*n:ℕ):ℝ))
    (he : ∀ f x, p x ∅ f ≤ 0)
    (hs : ∀ U ⊆ J, ∀ i ∈ U, ∀ f, Run P D δ (2*ζ) (U.erase i) f →
      ∀ T : Finset P.Colour, q*(↑(t*n:ℕ):ℝ) ≤ T.card → T ⊆ after P D (U.erase i) f i →
        Drift p Z₀ U i f T) :
    ∃ f, Run P D δ (2*ζ) J f ∧ (∀ x, cost (light P A δ) J f x ≤ 2*ε*n) ∧
      ∀ x, p x J f ≤ α*(↑(t*n:ℕ):ℝ) := by
  obtain ⟨L,Z,K,hr⟩ := h.scale
  obtain ⟨hq,_,hδ,hζ,hN⟩ := h.basic
  obtain ⟨c⟩ := instances_nonempty P h.order h.copies
  have hh := allowance_bound hr h.copies h.minimum h.costs (fun i _ => length_bounds P δ i)
  have hp : Feasible J (q*(↑(t*n:ℕ):ℝ)) (Run P D δ (2*ζ)) p Z₀ := by
    intro U hu hne
    obtain ⟨i,hi,hk⟩ := hd U hu hne
    refine ⟨i,hi,?_⟩
    intro f hf
    have ha := h.choices hu f hk
    exact ⟨_,ha,fun _ hc => hf.step hi hδ.le h.cap hc,hs U hu i hi f hf _ ha sdiff_subset⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.order
  obtain ⟨f,hf,hc,hg⟩ := Prefix.track ht (hr.fees h.chart J) hn hN (mul_pos hq hN)
    (by simp) hr.tests hx hb hp ⟨fun _ => c,run_empty P D δ (by positivity) _,he _⟩
  exact ⟨f,hf,fun x => (hc x).trans (by linarith only [hh]),hg⟩

theorem ready_of_bound (he : ∀ i ∈ J, 2*q*(↑(t*n:ℕ):ℝ)+(around P J i).card ≤ ((D i).card:ℝ)) :
    Ready P D J q := by
  intro U hu hne
  obtain ⟨i,hi⟩ := hne
  exact ⟨i,hi,le_trans (add_le_add (le_refl _) (Nat.cast_le.mpr
    (card_le_card (around_mono hu i)))) (he i (hu hi))⟩

theorem Peels.ready (he : Peels P J ∅ a)
    (hb : ∀ i ∈ J, (2*q+a)*(↑(t*n:ℕ):ℝ) ≤ ((D i).card:ℝ)) : Ready P D J q := by
  intro U hu hne
  obtain ⟨i,hi,hh⟩ := he U hu hne
  rw [union_empty] at hh
  exact ⟨i,hi,by linarith only [hh,hb i (hu hi)]⟩

theorem Peels.ready_after (he : Peels P J S a) (hg : Disjoint J S)
    (hb : ∀ i ∈ J, (2*q+a)*(↑(t*n:ℕ):ℝ) ≤ ((D i).card:ℝ)) (f : P.Row → P.Colour) :
    Ready P (after P D S f) J q := by
  intro U hu hne
  obtain ⟨i,hi,hh⟩ := he U hu hne
  have hh' : Disjoint (around P U i) (around P S i) :=
    hg.mono ((filter_subset _ _).trans hu) (filter_subset _ _)
  unfold around at hh'
  rw [around,filter_union,card_union_of_disjoint hh',Nat.cast_add] at hh
  refine ⟨i,hi,?_⟩
  change ((around P U i).card:ℝ) + (around P S i).card ≤ _ at hh
  linarith only [hh,hb i (hu hi),after_size P S D f i]

end
end ListEFL.Prefix
end PrefixBudget

section PrefixDecay
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Real
variable {N : ℝ} {l : ℕ}

def start (q : ℝ) := q*exp (-(4/q))
def growth (q N : ℝ) := 1+2/(q*N)
def factor (q N : ℝ) (l : ℕ) := start q*(growth q N)^l

theorem start_pos (hq : 0 < q) : 0 < start q := mul_pos hq (exp_pos _)

theorem factor_pos (hq : 0 < q) (hN : 0 < N) (l : ℕ) : 0 < factor q N l :=
  mul_pos (start_pos hq) (pow_pos (by unfold growth; positivity) l)

theorem factor_bound (hq : 0 < q) (hN : 0 < N) (hl : l ≤ 2*N) : factor q N l ≤ q := by
  have hh : (growth q N)^l ≤ exp (4/q) := by
    apply (Flow.growth_le (show 0 ≤ 2/(q*N) by positivity) l).trans
    apply exp_le_exp.mpr
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hq]
    linarith only [mul_le_mul_of_nonneg_right hl hq.le]
  apply le_trans (mul_le_mul_of_nonneg_left hh (start_pos hq).le)
  rw [start,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]

theorem growth_bound (hm : 2 ≤ q*N) : growth q N ≤ 2 := by
  unfold growth
  have h₀ : 0 < q*N := by linarith only [hm]
  linarith only [(div_le_iff₀ h₀).mpr (by simpa using hm : (2:ℝ) ≤ 1*(q*N))]

theorem decay_change (hq : 0 < q) (hN : 0 < N) (hu : q ≤ 1) (hm : 2 ≤ q*N)
    (hl : l ≤ 2*N) (ha : 0 ≤ a) (hb : a ≤ N) (hd : 0 ≤ d) (he : d ≤ 1) :
    |factor q N l*a-factor q N (l+1)*(a-d)| ≤ 2 := by
  have hg : factor q N (l+1) = factor q N l * growth q N := by
    rw [factor,pow_succ,← mul_assoc,factor]
  have hh : factor q N l * (2/(q*N))*a ≤ 2 := by
    have h₀ := mul_le_mul (mul_le_mul_of_nonneg_right (factor_bound hq hN hl)
      (show 0 ≤ 2/(q*N) by positivity)) hb ha (by positivity)
    exact h₀.trans_eq (by field_simp)
  have h₁ := factor_pos hq hN l
  have h₂ := mul_le_mul (factor_bound hq hN hl) (growth_bound hm)
    (by unfold growth; positivity) hq.le
  rw [hg]
  have h₃ := mul_le_mul he (h₂.trans (show q*2 ≤ 2 by linarith only [hu]))
    (mul_nonneg h₁.le (by unfold growth; positivity)) zero_le_one
  rw [abs_le]
  have ht := mul_nonneg (mul_nonneg h₁.le (show 0 ≤ growth q N by unfold growth; positivity)) hd
  have ht' := mul_nonneg (mul_nonneg h₁.le (show 0 ≤ 2/(q*N) by positivity)) ha
  unfold growth at *
  constructor <;> linarith only [ht,ht',h₃,hh]

end
end ListEFL.Prefix
end PrefixDecay

section PrefixSurvival
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Real
variable {N : ℝ} {l : ℕ}

theorem decay_average (hq : 0 < q) (hN : 0 < N) (hm : 2 ≤ q*N) (ha : 0 ≤ a)
    (ht : q*N ≤ b) (hd : d ≤ a) :
    b*(factor q N l*a) ≤ factor q N (l+1)*(b*a-d) := by
  have hg : factor q N (l+1) = factor q N l * growth q N := by
    rw [factor,pow_succ,← mul_assoc,factor]
  rw [hg,mul_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (factor_pos hq hN l).le
  have h₁ := mul_le_mul_of_nonneg_left hd (show 0 ≤ growth q N by unfold growth; positivity)
  have h₂ := mul_le_mul_of_nonneg_right (growth_bound hm) ha
  have h₃ : 2 ≤ 2/(q*N)*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  unfold growth at *
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ ha]

theorem erased (B : Finset P.Colour) (c : P.Colour) :
    ((B.erase c).card:ℝ) = (B.card:ℝ) - if c ∈ B then 1 else 0 := by
  split
  next h =>
    have he := congrArg (fun l : ℕ => (l:ℝ)) (card_erase_add_one h)
    rw [Nat.cast_add,Nat.cast_one] at he
    linarith only [he]
  next h => rw [erase_eq_of_notMem h,sub_zero]

theorem decay_sum (hq : 0 < q) (hN : 0 < N) (hm : 2 ≤ q*N) (ht : q*N ≤ T.card)
    (l : ℕ) (B : Finset P.Colour) :
    (∑ c ∈ T, (factor q N l*B.card - factor q N (l+1)*(B.erase c).card)) ≤ 0 := by
  simp_rw [erased]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
    sum_const,nsmul_eq_mul,sum_ite_mem,sum_const,nsmul_eq_mul,mul_one]
  exact sub_nonpos.mpr (decay_average hq hN hm (Nat.cast_nonneg _) ht
    (Nat.cast_le.mpr (card_le_card inter_subset_right)))

theorem after_step (hi : i ∈ U) (c : P.Colour) (f : P.Row → P.Colour)
    (D : P.Row → Finset P.Colour) (j : P.Row) :
    after P D U (Function.update f i c) j =
      if hit P.edges j i then (after P D (U.erase i) f j).erase c else after P D (U.erase i) f j := by
  unfold after
  rw [used_step hi]
  split
  · ext z; simp; tauto
  rfl

def relevant (P : Instance n t) (J S : Finset P.Row) (j : ↥S) := around P J j.val
def remaining (P : Instance n t) (J S : Finset P.Row) (D : P.Row → Finset P.Colour)
    (q : ℝ) (j : ↥S) (U : Finset P.Row) (f : P.Row → P.Colour) :=
  start q*(D j.val).card -
    factor q (↑(t*n:ℕ):ℝ) (U ∩ relevant P J S j).card * (after P D U f j.val).card

end
end ListEFL.Prefix
end PrefixSurvival

section PrefixRemain
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Real
variable {N : ℝ} {l : ℕ}
variable (h : Budget P J A δ ζ q ε r) (hu : q ≤ 1) (hm : 2 ≤ q*(↑(t*n:ℕ):ℝ))
    (hn : ∀ j ∈ S, ((around P J j).card:ℝ) ≤ 2*(↑(t*n:ℕ):ℝ))
    (he : ∀ j ∈ S, (E j).card ≤ t*n)

theorem touches (_hu : U ⊆ J) (hi : i ∈ U) (B : Finset P.Row) :
    (U ∩ B).card = (U.erase i ∩ B).card + if i ∈ B then 1 else 0 := by
  have he : U.erase i ∩ B = (U ∩ B).erase i := by ext; simp
  rw [he]
  split
  next h => exact (card_erase_add_one (mem_inter.mpr ⟨hi,h⟩)).symm
  next h => rw [erase_eq_of_notMem (fun ha => h (mem_inter.mp ha).2),add_zero]

include hn in
theorem ticks_le (U : Finset P.Row) (j : ↥S) : ticks (relevant P J S) j U ≤ 2*(↑(t*n:ℕ):ℝ) :=
  le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) (hn j.val j.property)

include h hu hm hn he in
theorem drift_remaining (hU : U ⊆ J) (hi : i ∈ U) (f : P.Row → P.Colour)
    (ht : q*(↑(t*n:ℕ):ℝ) ≤ T.card) :
    Drift (remaining P J S E q) (relevant P J S) U i f T := by
  obtain ⟨hq,_,_,_,hN⟩ := h.basic
  intro j
  let B := after P E (U.erase i) f j.val
  let l := (U.erase i ∩ relevant P J S j).card
  split
  next hv =>
    have hh := (mem_filter.mp hv).2
    have ht' : ∀ c, remaining P J S E q j U (Function.update f i c) -
        remaining P J S E q j (U.erase i) f =
        factor q (↑(t*n:ℕ):ℝ) l*B.card - factor q (↑(t*n:ℕ):ℝ) (l+1)*(B.erase c).card := by
      intro c
      unfold remaining
      rw [after_step hi,ite_eq_left hh,touches hU hi,ite_eq_left hv]
      unfold B l
      ring
    constructor
    · intro c _
      rw [ht',erased]
      have hb : (B.card:ℝ) ≤ (↑(t*n:ℕ):ℝ) :=
        Nat.cast_le.mpr ((card_le_card sdiff_subset).trans (he _ j.property))
      exact decay_change hq hN hu hm (ticks_le hn _ j) (Nat.cast_nonneg _) hb
        (by split <;> norm_num) (by split <;> norm_num)
    simp_rw [ht']
    exact decay_sum hq hN hm ht l B
  next hv =>
    have hh : ¬ hit P.edges j.val i := fun he => hv (mem_filter.mpr ⟨hU hi,he⟩)
    intro c _
    unfold remaining
    rw [after_step hi,ite_eq_right hh,touches hU hi,ite_eq_right hv,add_zero]

theorem near_ticks (hr : 2 ≤ r) (hi : rank P i ≤ r)
    (hl : ∀ j ∈ J, r ≤ rank P j) : ((around P J i).card:ℝ) ≤ 2*(↑(t*n:ℕ):ℝ) := by
  have hh := sum_le_sum (s := P.edges i) fun v _ => weighted_degree hl v
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hh
  change _ ≤ rank P i*(↑(t*n:ℕ):ℝ) at hh
  apply le_of_mul_le_mul_right _ (show 0 < r-1 by linarith only [hr])
  have h₀ := Nat.cast_nonneg (α := ℝ) (t*n)
  linarith only [hh,mul_le_mul_of_nonneg_right hi h₀,mul_le_mul_of_nonneg_right hr h₀,
    mul_le_mul_of_nonneg_right (around_bound P J i) (by linarith only [hr] : 0 ≤ r-1)]

end
end ListEFL.Prefix
end PrefixRemain

section PrefixSave
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Real
variable {N : ℝ} {l : ℕ}
variable (h : Budget P J A δ ζ q ε r) (hu : q ≤ 1) (hm : 2 ≤ q*(↑(t*n:ℕ):ℝ))
    (hn : ∀ j ∈ S, ((around P J j).card:ℝ) ≤ 2*(↑(t*n:ℕ):ℝ))
    (he : ∀ j ∈ S, (E j).card ≤ t*n)

theorem four_bound (P : Instance n t) (S : Finset P.Row)
    (ht : 1 ≤ t) (hn : 1 ≤ n) : (Fintype.card ↥S:ℝ) ≤ (↑(t*n:ℕ):ℝ)^4 := by
  have hh : (Fintype.card ↥S:ℝ) ≤ n*(↑(t*n:ℕ):ℝ) :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans
      (Flow.Division.row_bound P)
  have he : (n:ℝ) ≤ (↑(t*n:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left n ht)
  have ha : 1 ≤ (↑(t*n:ℕ):ℝ) := (Nat.one_le_cast.mpr hn).trans he
  apply hh.trans
  apply le_trans _ (pow_le_pow_right₀ ha (by decide : 2 ≤ 4))
  rw [sq]; exact mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)

theorem preservation (hq : 0 < q) (hu : q ≤ 1) (hN : 0 < N) (hl : l ≤ 2*N)
    (hb : N/2 ≤ b) (ha : 0 ≤ a) (hs : start q*b-factor q N l*a ≤ start q/8*N) :
    3*(start q/10)*N ≤ a := by
  have hh := mul_le_mul_of_nonneg_right ((factor_bound hq hN hl).trans hu) ha
  linarith only [hh,hs,mul_le_mul_of_nonneg_left hb (start_pos hq).le,
    mul_nonneg (start_pos hq).le hN.le]

include h hu hm hn he in
theorem Budget.save (hd : Ready P D J q)
    (ht : Trackable (↑(t*n:ℕ):ℝ) (start q/8)) (hl : ∀ j ∈ S, (↑(t*n:ℕ):ℝ)/2 ≤ ((E j).card:ℝ)) :
    ∃ f, Run P D δ (2*ζ) J f ∧ (∀ x, cost (light P A δ) J f x ≤ 2*ε*n) ∧
      ∀ j ∈ S, 3*(start q/10)*(↑(t*n:ℕ):ℝ) ≤ ((after P E J f j).card:ℝ) := by
  have hb (j : ↥S) : ticks (relevant P J S) j J ≤ 4*(↑(t*n:ℕ):ℝ) := by
    linarith only [ticks_le hn J j,h.basic.2.2.2.2]
  have hi (f : P.Row → P.Colour) (j : ↥S) : remaining P J S E q j ∅ f ≤ 0 := by
    simp [remaining,factor,after,used,around]
  obtain ⟨f,hf,hc,hs⟩ := h.track hd ht (four_bound P S h.copies h.order) hb hi
    (fun _ hU _ hj f _ _ ha _ => drift_remaining h hu hm hn he hU hj f ha)
  refine ⟨f,hf,hc,fun j hj => ?_⟩
  exact preservation h.basic.1 hu h.basic.2.2.2.2 (ticks_le hn J ⟨j,hj⟩)
    (hl j hj) (Nat.cast_nonneg _) (hs ⟨j,hj⟩)

end
end ListEFL.Prefix
end PrefixSave

section PrefixEarly
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Flow.Division
variable {σ : ℝ}

theorem used_exact (P : Instance n t) (U : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :
    used P U f i = (P.edges i).biUnion (Held.uses U P.edges f) := by
  ext c
  rw [mem_used,mem_biUnion]
  constructor
  · rintro ⟨j,hj,⟨v,hv⟩,rfl⟩
    obtain ⟨hv,ha⟩ := mem_inter.mp hv
    exact ⟨v,hv,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ha⟩,rfl⟩⟩
  rintro ⟨v,hv,ha⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact ⟨j,hj,⟨v,mem_inter.mpr ⟨hv,he⟩⟩,rfl⟩

theorem users_bound (hb : (high P J δ).image f ⊆ B) (hc : c ∉ B) :
    ((Held.users (Held.uses J P.edges f) c).card:ℝ) ≤ spent P δ J f c := by
  let S := J.filter fun i => f i = c
  have hu : Held.users (Held.uses J P.edges f) c ⊆ S.biUnion P.edges := by
    intro v hv
    obtain ⟨i,hi,he⟩ := mem_image.mp (mem_filter.mp hv).2
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,ha⟩
  have ht (i : P.Row) (hi : i ∈ S) : (P.edges i).card = lengthAt P δ i := by
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have h₁ : ¬ δ*n ≤ rank P i := fun h =>
      hc (hb (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,he⟩))
    rw [lengthAt,clipped,ite_eq_right h₁]
  apply le_trans (Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le))
  rw [Nat.cast_sum,spent,← sum_filter]
  exact le_of_eq (sum_congr rfl ht)

theorem Run.early (hf : Run P P.lists δ ζ (top P r) f)
    (hb : (high P (top P r) δ).image f ⊆ B) (hu : (B.card:ℝ) ≤ β*(↑(t*n:ℕ):ℝ))
    (hz : ζ ≤ κ/100) (hs : ∀ i ∈ middle P r,
      3*σ*(↑(t*n:ℕ):ℝ) ≤ ((after P P.lists (top P r) f i).card:ℝ)) :
    Early P f B r σ κ β := by
  refine ⟨hf.listed,hf.proper,hu,?_,fun c hc =>
    (users_bound hb hc).trans ((hf.cap c).trans (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)))⟩
  intro i hi
  have h := hs i hi
  rwa [after,used_exact] at h

theorem cost_debit (ha : Chart A (fun _ => 1)) (f : P.Row → P.Colour)
    (U : Finset P.Row) (x : Fin n) :
    debit A (Held.uses U P.edges f) x ≤ cost (charge P A) U f x :=
  Held.cost_of_uses U P.edges (A x) f (ha.pos x)

end
end ListEFL.Prefix
end PrefixEarly

section PrefixSuffix
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Flow.Division
variable {σ : ℝ}
variable (h : Budget P (top P r) A δ ζ q ε r)
    (hu : q ≤ 1) (hm : 2 ≤ q*(↑(t*n:ℕ):ℝ)) (hr : 2 ≤ r)
    (hs : Trackable (↑(t*n:ℕ):ℝ) (start q/8))

structure Painted (P : Instance n t) (J : Finset P.Row) (D : P.Row → Finset P.Colour)
    (A : Fin n → Fin n → P.Colour → ℝ) (δ ζ a : ℝ) (f : P.Row → P.Colour)
    : Prop extends Run P D δ ζ J f where
  paid : ∀ x, cost (light P A δ) J f x ≤ a*n

theorem Painted.join (hf : Painted P U D A δ ζ a f)
    (hg : Painted P V (after P D U f) A δ γ b g) (hd : Disjoint U V) :
    Painted P (U ∪ V) D A δ (ζ+γ) (a+b) (piece U f g) := by
  refine ⟨hf.toRun.join hg.toRun hd,?_⟩
  intro x
  rw [cost_piece hd,add_mul]
  exact add_le_add (hf.paid x) (hg.paid x)

theorem Painted.mono (hf : Painted P U D A δ ζ a f)
    (hd : ∀ i ∈ U, D i ⊆ E i) (hz : ζ ≤ γ) (ha : a ≤ b) :
    Painted P U E A δ γ b f := ⟨hf.toRun.mono hd hz,fun x =>
      (hf.paid x).trans (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))⟩

include h hu hm hr hs

theorem suffix (hj : J ⊆ top P r)
    (hf : Painted P J P.lists A δ γ a f)
    (hd : Ready P (after P P.lists J f) (top P r \ J) q)
    (he : ∀ i ∈ middle P r, (↑(t*n:ℕ):ℝ)/2 ≤ ((after P P.lists J f i).card:ℝ)) :
    ∃ g, Painted P (top P r) P.lists A δ (γ+2*ζ) (a+2*ε) g ∧
      ∀ i ∈ middle P r, 3*(start q/10)*(↑(t*n:ℕ):ℝ) ≤ ((after P P.lists (top P r) g i).card:ℝ) := by
  have hh := h.restrict (show top P r \ J ⊆ top P r from sdiff_subset)
  have hl (i : P.Row) (hi : i ∈ middle P r) :
      ((around P (top P r \ J) i).card:ℝ) ≤ 2*(↑(t*n:ℕ):ℝ) :=
    near_ticks hr (mem_middle.mp hi).2 hh.minimum
  have hk (i : P.Row) (_ : i ∈ middle P r) : (after P P.lists J f i).card ≤ t*n :=
    (card_le_card sdiff_subset).trans_eq (P.exactLists i)
  obtain ⟨g,hg,ha,hb⟩ := hh.save hu hm hl hk hd hs he
  have h₀ : Disjoint J (top P r \ J) := disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp hi').2 hi
  have ht := hf.join ⟨hg,ha⟩ h₀
  rw [union_sdiff_of_subset hj] at ht
  rw [after_join h₀,union_sdiff_of_subset hj] at hb
  exact ⟨_,ht,hb⟩

theorem Hard.append (hp : Hard P J r m u) (hq : 2*q ≤ u)
    (hf : Painted P J P.lists A δ γ a f) :
    ∃ g, Painted P (top P r) P.lists A δ (γ+2*ζ) (a+2*ε) g ∧
      ∀ i ∈ middle P r, 3*(start q/10)*(↑(t*n:ℕ):ℝ) ≤ ((after P P.lists (top P r) g i).card:ℝ) := by
  have ht := h.basic.2.2.2.2.le
  apply suffix h hu hm hr hs hp.subset hf
  · apply hp.peels.ready_after (disjoint_left.mpr fun _ hi hi' => (mem_sdiff.mp hi).2 hi')
    intro i _
    rw [P.exactLists]
    linarith only [mul_le_mul_of_nonneg_right hq ht]
  intro i hi
  have hh := after_size P J P.lists f i
  rw [P.exactLists] at hh
  linarith only [hh,ht,hp.toPacked.touch (by linarith only [hr] : 1 ≤ r)
    hp.gap (mem_middle.mp hi).2]

end
end ListEFL.Prefix
end PrefixSuffix

section PrefixWiden
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Flow.Division
variable {σ : ℝ}

theorem Rate.widen (h : Rate n q ε δ L Z K) (hh : q ≤ a) : Rate n a ε δ L Z K :=
  ⟨h.order,h.fraction.trans_le hh,h.tolerance,h.cutoff,h.speed,h.positive,h.rank,h.square,
    h.small,h.tests,h.product,h.variance.trans (by linarith only [mul_le_mul_of_nonneg_right hh h.tolerance.le]),h.final⟩

variable (h : Budget P J A δ ζ q ε r)
include h

theorem Budget.widen (hr : 0 ≤ r) (hh : q ≤ a) : Budget P J A δ ζ a ε r := by
  obtain ⟨L,Z,K,he⟩ := h.scale
  exact ⟨h.order,h.copies,h.cap,h.chart,⟨L,Z,K,he.widen hh⟩,h.minimum,
    h.costs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh he.tolerance.le) hr),
    h.users.trans (mul_le_mul_of_nonneg_left hh (mul_nonneg hr h.basic.2.2.2.1.le))⟩

theorem Budget.critical (hr : 0 ≤ r) (hq : q ≤ 1/100) (hk : Close P.edges J t k)
    (hc : ∀ x v c, (t:ℝ)*A x v c ≤ 2) :
    ∃ f, Painted P J P.lists A δ (2*ζ) (11*ε) f := by
  obtain ⟨L,Z,K,he⟩ := (h.widen hr hq).scale
  have ht := tickets he h.copies h.chart hc h.minimum
    (by linarith only [(h.widen hr hq).costs])
  let _ := instances_nonempty P h.order h.copies
  obtain ⟨f,hf⟩ := Prefix.critical hk ht (fun _ _ => clipped_limit he _ _)
    (mul_nonneg he.tolerance.le (Nat.cast_nonneg _))
  refine ⟨f,⟨hf.listed,hf.proper,?_⟩,fun x => (hf.paid x).trans_eq (by ring)⟩
  intro c
  have hh := sum_le_sum (s := J.filter fun i => f i = c) fun i _ => length_cut P i he.cutoff.le
  rw [sum_const,nsmul_eq_mul] at hh
  rw [spent,← sum_filter]
  apply hh.trans
  have hl : ((J.filter fun i => f i = c).card:ℝ) ≤ 2 := by exact_mod_cast hf.twice c
  linarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg he.cutoff.le (Nat.cast_nonneg (α := ℝ) n)),
    mul_le_mul_of_nonneg_right h.cap (Nat.cast_nonneg (α := ℝ) n)]

end
end ListEFL.Prefix
end PrefixWiden

section PrefixPrepared
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Flow.Division
variable {σ : ℝ}
variable (h : Budget P (top P r) A δ ζ q ε r)
    (hu : q ≤ 1) (hm : 2 ≤ q*(↑(t*n:ℕ):ℝ)) (hr : 2 ≤ r)
    (hs : Trackable (↑(t*n:ℕ):ℝ) (start q/8))
variable (hp : Hard P J r m u) (hq : 2*q ≤ u)
    (hc : ∀ x v c, (t:ℝ)*A x v c ≤ 2)
    (hδ : 16 ≤ δ^2*n) (hε : 16*u ≤ ε*δ^2) (hβ : ε ≤ β*n)
    (hz : 12*ζ ≤ κ/100)

def Prepared (P : Instance n t) (A : Fin n → Fin n → P.Colour → ℝ) (r σ κ β ε : ℝ) :=
  ∃ f B, Early P f B r σ κ β ∧ (B.card:ℝ) ≤ ε*t ∧
    ∀ x, debit A (prior P r f) x ≤ 15*ε*n

include h hu hm hr hs hp hq hc hδ hε hβ hz

theorem Hard.prepared (hf : Painted P J P.lists A δ (10*ζ) (11*ε) f) :
    Prepared P A r (start q/10) κ β ε := by
  obtain ⟨g,hg,hh⟩ := hp.append h hu hm hr hs hq hf
  let U := high P (top P r) δ
  let B := U.image g
  have h₁ : (U.card:ℝ) ≤ ε*t := hp.toPacked.few_large _ h.basic.2.2.1 hδ hε
  have h₂ : (B.card:ℝ) ≤ ε*t := (Nat.cast_le.mpr card_image_le).trans h₁
  have h₃ : (B.card:ℝ) ≤ β*(↑(t*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    linarith only [h₂,mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg (α := ℝ) t)]
  refine ⟨g,B,hg.toRun.early (Subset.refl B) h₃ (by linarith only [hz]) hh,h₂,?_⟩
  intro x
  apply le_trans (cost_debit h.chart g (top P r) x)
  apply le_trans (restore h.copies hc h₁ g x)
  linarith only [hg.paid x]

theorem Hard.critical (h₀ : q ≤ 1/100) (hk : Close P.edges J t k) :
    Prepared P A r (start q/10) κ β ε := by
  obtain ⟨f,hf⟩ := (h.restrict hp.subset).critical (by linarith only [hr]) h₀ hk hc
  apply Hard.prepared h hu hm hr hs hp hq hc hδ hε hβ hz
    (hf.mono (fun _ _ => Subset.refl _) _ le_rfl)
  linarith only [h.basic.2.2.2.1]

end
end ListEFL.Prefix
end PrefixPrepared
