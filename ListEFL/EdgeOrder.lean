module

public import ListEFL.FractionalDivision
public import ListEFL.CriticalPrefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section PrefixCore
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}


def around (P : Instance n t) (S : Finset P.Row) (i : P.Row) :=
  S.filter (fun j => hit P.edges i j)
def degree (P : Instance n t) (S : Finset P.Row) (v : Fin n) : ℝ :=
  (star P.edges S v).card

def Core (P : Instance n t) (J : Finset P.Row) (a : ℝ) :=
  ∀ i ∈ J, a*(↑(t*n:ℕ):ℝ) ≤ ((around P J i).card:ℝ)

def Peels (P : Instance n t) (U J : Finset P.Row) (a : ℝ) :=
  ∀ S ⊆ U, S.Nonempty → ∃ i ∈ S, ((around P (S ∪ J) i).card:ℝ) ≤ a*(↑(t*n:ℕ):ℝ)

theorem around_mono (hu : U ⊆ S) (i : P.Row) : around P U i ⊆ around P S i :=
  filter_subset_filter _ hu

theorem peel (P : Instance n t) (U : Finset P.Row) (a : ℝ) :
    ∃ J ⊆ U, Core P J a ∧ Peels P (U \ J) J a := by
  let T := U.powerset.filter (fun J => Core P J a)
  have he : ∅ ∈ T := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Core]⟩
  obtain ⟨J,hj,hm⟩ := exists_max_image T card ⟨∅,he⟩
  obtain ⟨hu,hc⟩ := mem_filter.mp hj
  have hh := mem_powerset.mp hu
  refine ⟨J,hh,hc,?_⟩
  intro S hs hn
  by_contra! h
  have hg : Core P (S ∪ J) a := by
    intro i hi
    rcases mem_union.mp hi with he|he
    · exact (h i he).le
    exact (hc i he).trans (Nat.cast_le.mpr (card_le_card (around_mono subset_union_right i)))
  have ht := hm (S ∪ J) (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (hs.trans sdiff_subset) hh),hg⟩)
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hs h)).2 h')] at ht
  have := card_pos.mpr hn
  omega

theorem Peels.restrict (he : Peels P U J a) (hs : S ⊆ U) (hr : R ⊆ J) : Peels P S R a := by
  intro W hw hne
  obtain ⟨i,hi,h₁⟩ := he W (hw.trans hs) hne
  exact ⟨i,hi,(Nat.cast_le.mpr (card_le_card (around_mono
    (union_subset_union (Subset.refl W) hr) i))).trans h₁⟩

theorem deg_pos (P : Instance n t) (J : Finset P.Row) (v : Fin n) : 0 ≤ degree P J v :=
  Nat.cast_nonneg _

theorem around_bound (P : Instance n t) (J : Finset P.Row) (i : P.Row) :
    ((around P J i).card:ℝ) ≤ ∑ v ∈ P.edges i, degree P J v := by
  have h₁ : (around P J i).card ≤ ∑ j ∈ J, (P.edges i ∩ P.edges j).card := by
    have hs := sum_le_sum (s := around P J i) fun j hj =>
      (show 1 ≤ (P.edges i ∩ P.edges j).card from card_pos.mpr (mem_filter.mp hj).2)
    rw [sum_const,smul_eq_mul,mul_one] at hs
    exact hs.trans (sum_le_sum_of_subset (filter_subset _ _))
  rw [degree_sum] at h₁
  unfold degree
  exact_mod_cast h₁

end
end ListEFL.Prefix
end PrefixCore

section PrefixLocal
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}


theorem incident_sum (P : Instance n t) (J : Finset P.Row) (f : Fin n → ℝ) :
    (∑ i ∈ J, ∑ v ∈ P.edges i, f v) = ∑ v, degree P J v*f v := by
  have ht (i : P.Row) : ∑ v ∈ P.edges i, f v = ∑ v, if v ∈ P.edges i then f v else 0 := by
    rw [sum_ite_mem,univ_inter]
  simp_rw [ht]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

theorem degree_total (P : Instance n t) (J : Finset P.Row) :
    ∑ v, degree P J v = ∑ i ∈ J, rank P i := by
  simpa [rank] using (incident_sum P J (fun _ => 1)).symm

theorem local_bound (P : Instance n t) (J : Finset P.Row) (x : Fin n) :
    (∑ i ∈ star P.edges J x, ((around P J i).card:ℝ)) ≤
      (degree P J x)^2 + t*(∑ i ∈ J, rank P i) := by
  apply le_trans (sum_le_sum fun i _ => around_bound P J i)
  have he : (degree P J x)^2 = ∑ v, if x = v then (degree P J v)^2 else 0 := by simp
  rw [incident_sum,← degree_total,mul_sum,he,
    ← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases h : x = v
  · subst v
    simp only [sq]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (deg_pos _ _ _)))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (filter_subset _ _))) (deg_pos _ _ _)
  rw [ite_eq_right h,zero_add]
  apply mul_le_mul_of_nonneg_right _ (deg_pos _ _ _)
  apply Nat.cast_le.mpr
  simpa [star,filter_filter] using (P.codeg.mono (subset_univ J)) x v h

theorem star_weight (P : Instance n t) (J : Finset P.Row) (v : Fin n) :
    ∑ i ∈ star P.edges J v, (rank P i-1) ≤ (↑(t*n:ℕ):ℝ) := by
  have ht := (P.codeg.mono (subset_univ J)).star_capacity v
  have he (i : P.Row) : rank P i-1 = (↑((P.edges i).card-1):ℝ) := by
    rw [Nat.cast_sub (by have := P.size i; omega),Nat.cast_one,rank]
  simp_rw [he]
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (ht.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

theorem weighted_degree (h : ∀ i ∈ J, m ≤ rank P i) (x : Fin n) :
    degree P J x*(m-1) ≤ (↑(t*n:ℕ):ℝ) := by
  have he := sum_le_sum (s := star P.edges J x) fun i hi =>
    sub_le_sub (h i (mem_star.mp hi).1) (le_refl (1:ℝ))
  rw [sum_const,nsmul_eq_mul] at he
  exact he.trans (star_weight P J x)

theorem small_degree (h : ∀ i ∈ J, m ≤ rank P i)
    (hb : 0 ≤ b) (hu : 1 ≤ b*(m-1)) (x : Fin n) : degree P J x ≤ b*(↑(t*n:ℕ):ℝ) := by
  linarith only [mul_le_mul_of_nonneg_left hu (deg_pos P J x),
    mul_le_mul_of_nonneg_left (weighted_degree h x) hb]

end
end ListEFL.Prefix
end PrefixLocal

section PrefixVolume
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}


def weight (P : Instance n t) (i : P.Row) := rank P i*(rank P i-1)
def vol (P : Instance n t) (J : Finset P.Row) := ∑ i ∈ J, weight P i
def mass (P : Instance n t) (J : Finset P.Row) := ∑ i ∈ J, rank P i

theorem rank_min (P : Instance n t) (i : P.Row) : 2 ≤ rank P i := by
  unfold rank; exact_mod_cast P.size i

theorem weight_pos (P : Instance n t) (i : P.Row) : 0 ≤ weight P i :=
  mul_nonneg (rank_pos P i) (by linarith only [rank_min P i])

theorem vol_bound (P : Instance n t) (J : Finset P.Row) : vol P J ≤ n*(↑(t*n:ℕ):ℝ) := by
  have ht := volume (P.codeg.mono (subset_univ J))
  have hh : n*(n-1)*t ≤ n*(t*n) :=
    (Nat.mul_le_mul_right t (Nat.mul_le_mul_left n (Nat.sub_le n 1))).trans_eq (by ring)
  have he (i : P.Row) : weight P i = (↑((P.edges i).card*((P.edges i).card-1)):ℝ) := by
    rw [weight,rank,Nat.cast_mul,Nat.cast_sub (by have := P.size i; omega),Nat.cast_one]
  unfold vol
  simp_rw [he]
  exact_mod_cast ht.trans hh

theorem vol_floor (hs : ∀ i ∈ J, m ≤ rank P i) : (m-1)*mass P J ≤ vol P J := by
  rw [vol,mass,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [weight,mul_comm (m-1)]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (hs i hi) le_rfl) (rank_pos _ _)

theorem Core.local_mass (hc : Core P J a) (hs : ∀ i ∈ J, m ≤ rank P i)
    (hu : 0 ≤ u) (hr : 1 ≤ u*(m-1)) (v : Fin n) :
    degree P J v*((a-u)*(↑(t*n:ℕ):ℝ)) ≤ t*mass P J := by
  have h₁ := sum_le_sum (s := star P.edges J v) fun i hi => hc i (mem_star.mp hi).1
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ : degree P J v*(a*(↑(t*n:ℕ):ℝ)) ≤ (degree P J v)^2 + t*mass P J :=
    h₁.trans (local_bound P J v)
  linarith only [h₂,mul_le_mul_of_nonneg_right (small_degree hs hu hr v) (deg_pos P J v)]

theorem Core.floor (hc : Core P J a) (hi : i ∈ J)
    (hs : ∀ j ∈ J, rank P i ≤ rank P j) (ht : 1 ≤ t)
    (hu : 0 ≤ u) (hr : 1 ≤ u*(rank P i-1)) (ha : u ≤ a) :
    a*(a-u)*(n*(↑(t*n:ℕ):ℝ)) ≤ rank P i*mass P J := by
  have h₁ := sum_le_sum (s := P.edges i) fun v _ => hc.local_mass hs hu hr v
  rw [← sum_mul,sum_const,nsmul_eq_mul] at h₁
  have h₂ := ((mul_le_mul_of_nonneg_right ((hc i hi).trans (around_bound P J i))
    (mul_nonneg (sub_nonneg.mpr ha) (Nat.cast_nonneg _))).trans h₁)
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ) by exact_mod_cast ht)
  rw [rank,Nat.cast_mul]
  rw [Nat.cast_mul] at h₂
  linarith only [h₂]

end
end ListEFL.Prefix
end PrefixVolume

section PrefixMass
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}


theorem mass_pos (P : Instance n t) (J : Finset P.Row) : 0 ≤ mass P J :=
  sum_nonneg fun _ _ => rank_pos _ _

theorem vol_mono (hs : S ⊆ J) : vol P S ≤ vol P J :=
  sum_le_sum_of_subset_of_nonneg hs fun i _ _ => weight_pos P i

theorem mass_bound (hs : ∀ i ∈ J, m ≤ rank P i) (hu : 0 ≤ u) (hr : 1 ≤ u*(m-1)) :
    mass P J ≤ u*(n*(↑(t*n:ℕ):ℝ)) := by
  linarith only [mul_le_mul_of_nonneg_right hr (mass_pos P J),
    mul_le_mul_of_nonneg_left ((vol_floor hs).trans (vol_bound P J)) hu]

theorem Core.mass (hc : Core P J a) (hi : i ∈ J)
    (hs : ∀ j ∈ J, rank P i ≤ rank P j) (ht : 1 ≤ t)
    (hu : 0 ≤ u) (hr : 1 ≤ u*(rank P i-1)) (ha : u ≤ a) :
    (a*(a-u)-u)*(n*(↑(t*n:ℕ):ℝ)) ≤ (rank P i-1)*Prefix.mass P J := by
  linarith only [hc.floor hi hs ht hu hr ha,mass_bound hs hu hr]

theorem sparse_peel (ht : 1 ≤ t)
    (hs : ∀ i ∈ J, r ≤ rank P i) (hu : 0 ≤ u) (hr : 1 ≤ u*(r-1)) (ha : u ≤ a)
    (hv : vol P J < (a*(a-u)-u)*(n*(↑(t*n:ℕ):ℝ))) :
    Peels P J ∅ a := by
  intro S hS hne
  obtain ⟨i,hi,hm⟩ := exists_min_image S (rank P) hne
  by_contra! he
  have hc : Core P S a := by
    intro j hj
    simpa using (he j hj).le
  have hw : 1 ≤ u*(rank P i-1) :=
    hr.trans (mul_le_mul_of_nonneg_left (sub_le_sub (hs i (hS hi)) le_rfl) hu)
  exact hv.not_ge ((hc.mass hi hm ht hu hw ha).trans ((vol_floor hm).trans (vol_mono hS)))

structure Packed (P : Instance n t) (J : Finset P.Row) (m u : ℝ) : Prop where
  order : 1 ≤ n
  copies : 1 ≤ t
  positive : 0 < u
  small : u ≤ 1/2
  base : 2 ≤ m
  low : ∀ i ∈ J, m ≤ rank P i
  count : (1-u)*(↑(t*n:ℕ):ℝ) ≤ J.card
  bound : (1-4*u)*(n*(↑(t*n:ℕ):ℝ)) ≤ (m-1)*mass P J

theorem pack_core (ht : 1 ≤ t) (hn : 1 ≤ n) (hs : ∀ i ∈ J, r ≤ rank P i)
    (hu : 0 < u) (hr : 1 ≤ u*(r-1)) (ha : u ≤ 1/2)
    (hc : Core P J (1-u)) (he : J.Nonempty) :
    ∃ m, Packed P J m u ∧ r ≤ m := by
  obtain ⟨i,hi,hm⟩ := exists_min_image J (rank P) he
  have hw : 1 ≤ u*(rank P i-1) :=
    hr.trans (mul_le_mul_of_nonneg_left (sub_le_sub (hs i hi) le_rfl) hu.le)
  refine ⟨rank P i,⟨hn,ht,hu,ha,rank_min P i,hm,(hc i hi).trans
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))),?_⟩,hs i hi⟩
  have hg := hc.mass hi hm ht hu.le hw (by linarith only [ha])
  linarith only [hg,mul_nonneg (sq_nonneg u)
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) (t*n)))]

end
end ListEFL.Prefix
end PrefixMass

section PrefixConcentration
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable (h : Packed P J m u)
include h

theorem Packed.limit : m^2 ≤ 4*n := by
  have h₁ : (J.card:ℝ)*m ≤ mass P J := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum h.low
  have h₂ : (↑(t*n:ℕ):ℝ) ≤ 2*(J.card:ℝ) := by
    linarith only [h.count,mul_le_mul_of_nonneg_right h.small (Nat.cast_nonneg (α := ℝ) (t*n))]
  have ht : 0 < (↑(t*n:ℕ):ℝ) := by
    exact_mod_cast (Nat.mul_pos h.copies h.order)
  have hm : 0 ≤ m := by linarith only [h.base]
  have he : 0 ≤ m-1 := by linarith only [h.base]
  apply le_of_mul_le_mul_right _ ht
  linarith only [(vol_floor h.low).trans (vol_bound P J),mul_le_mul_of_nonneg_right h₂ (sq_nonneg m),
    mul_le_mul_of_nonneg_right h₁ he,mul_le_mul_of_nonneg_left h.base
      (mul_nonneg (Nat.cast_nonneg J.card) hm)]

theorem Packed.high_volume : (1-4*u)*(n*(↑(t*n:ℕ):ℝ)) ≤ vol P J :=
  h.bound.trans (vol_floor h.low)

theorem Packed.far (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hs : ∀ i ∈ S, (1+d)*m ≤ rank P i) :
    d*vol P S ≤ 8*u*(n*(↑(t*n:ℕ):ℝ)) := by
  have h₁ (i : P.Row) (_ : i ∈ univ) :
      (if i ∈ J then (m-1)*rank P i else 0) +
        (if i ∈ S then (d/2)*weight P i else 0) ≤ weight P i := by
    by_cases he : i ∈ J
    · rw [ite_eq_left he]
      have hr := h.low i he
      have hx := rank_pos P i
      rw [weight]
      by_cases ht : i ∈ S
      · rw [ite_eq_left ht]
        have hh : d/2*(rank P i-1) ≤ rank P i-m := by
          linarith only [hs i ht,mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hr),hd]
        linarith only [mul_le_mul_of_nonneg_right hh hx]
      rw [ite_eq_right ht]
      linarith only [mul_le_mul_of_nonneg_right hr hx]
    rw [ite_eq_right he,zero_add]
    split
    · exact mul_le_of_le_one_left (weight_pos _ _) (by linarith only [hd'])
    exact weight_pos _ _
  have hh := (sum_le_sum h₁).trans (vol_bound P univ)
  rw [sum_add_distrib,sum_ite_mem,sum_ite_mem,univ_inter,univ_inter,← mul_sum,← mul_sum] at hh
  change (m-1)*mass P J + d/2*vol P S ≤ _ at hh
  linarith only [h.bound,hh]

end
end ListEFL.Prefix
end PrefixConcentration

section PrefixHigh
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable (h : Packed P J m u)
include h

omit h in
theorem square_weight (P : Instance n t) (i : P.Row) : rank P i^2 ≤ 2*weight P i := by
  unfold weight
  linarith only [mul_le_mul_of_nonneg_left (rank_min P i) (rank_pos P i)]

omit h in
theorem high_cost (P : Instance n t) (U : Finset P.Row) (hδ : 0 ≤ δ) :
    ((high P U δ).card:ℝ)*(δ*n)^2 ≤ 2*vol P (high P U δ) := by
  rw [← nsmul_eq_mul,← sum_const,vol,mul_sum]
  apply sum_le_sum
  intro i hi
  exact (pow_le_pow_left₀ (by positivity) (mem_filter.mp hi).2 _).trans (square_weight _ _)

theorem Packed.few_large (U : Finset P.Row) (hδ : 0 < δ)
    (hn : 16 ≤ δ^2*n) (hu : 16*u ≤ ε*δ^2) :
    ((high P U δ).card:ℝ) ≤ ε*t := by
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast h.order
  have hm : 2*m ≤ δ*n := by
    have h₁ := mul_le_mul_of_nonneg_right hn h₀.le
    nlinarith only [h.limit,h₁,mul_nonneg hδ.le h₀.le]
  have hh (i : P.Row) (hi : i ∈ high P U δ) :
      (1+(1:ℝ))*m ≤ rank P i := by linarith only [hm,(mem_filter.mp hi).2]
  have he := h.far zero_le_one le_rfl hh
  rw [Nat.cast_mul] at he
  apply le_of_mul_le_mul_right _ (show 0 < (δ*n)^2 by positivity)
  have ht := mul_le_mul_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (sq_nonneg (n:ℝ)))
  linarith only [high_cost P U hδ.le,he,ht]

theorem Packed.larger {m' : ℝ} (h' : Packed P U m' u) (hu : 12*u < 1) :
    m' < 2*m := by
  by_contra! he
  have hs (i : P.Row) (hi : i ∈ U) : (1+(1:ℝ))*m ≤ rank P i := by
    linarith only [he,h'.low i hi]
  have ht := h.far zero_le_one le_rfl hs
  have hn : 0 < n*(↑(t*n:ℕ):ℝ) := by
    have h₁ := h.order
    have h₂ := h.copies
    positivity
  linarith only [ht,h'.high_volume,mul_lt_mul_of_pos_right hu hn]

theorem Packed.touch (hr : 1 ≤ r) (hm : 20*r ≤ m) (hi : rank P i ≤ r) :
    ((around P J i).card:ℝ) ≤ (↑(t*n:ℕ):ℝ)/10 := by
  have he (v : Fin n) (_ : v ∈ P.edges i) :
      degree P J v*(10*r) ≤ (↑(t*n:ℕ):ℝ) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith only [hr,hm]) (deg_pos P J v))
      (weighted_degree h.low v)
  have hh := sum_le_sum he
  rw [← sum_mul,sum_const,nsmul_eq_mul] at hh
  change _ ≤ rank P i*(↑(t*n:ℕ):ℝ) at hh
  apply le_of_mul_le_mul_right _ (show 0 < r by linarith only [hr])
  linarith only [hh,mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (t*n)),
    mul_le_mul_of_nonneg_right (around_bound P J i) (show 0 ≤ r by linarith only [hr])]

end
end ListEFL.Prefix
end PrefixHigh

section PrefixOrder
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

open Flow.Division

theorem Peels.base (hh : Peels P U J a) (hi : i ∈ U) :
    ((around P J i).card:ℝ) ≤ a*(↑(t*n:ℕ):ℝ) := by
  obtain ⟨j,hj,h⟩ := hh {i} (singleton_subset_iff.mpr hi) (singleton_nonempty i)
  rw [mem_singleton.mp hj] at h
  exact (Nat.cast_le.mpr (card_le_card (around_mono subset_union_right _))).trans h

structure Hard (P : Instance n t) (J : Finset P.Row) (r m u : ℝ) : Prop
    extends Packed P J m u where
  subset : J ⊆ top P r
  gap : 20*r ≤ m
  peels : Peels P (top P r \ J) J (1-u)

theorem full_order (P : Instance n t) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hr : 2 ≤ r) (hu : 0 < u) (hb : 12*u < 1) (hg : 1 ≤ u*(r-1)) :
    Peels P (top P (40*r)) ∅ (1-u) ∨ ∃ J m, Hard P J r m u := by
  have h₀ : u ≤ 1/2 := by linarith only [hb]
  obtain ⟨U,hU,hc,hy⟩ := peel P (top P (40*r)) (1-u)
  rcases U.eq_empty_or_nonempty with he|he
  · subst U; simp only [sdiff_empty] at hy; exact Or.inl hy
  have had : ∀ i ∈ U, 40*r ≤ rank P i := fun i hi => (mem_top.mp (hU hi)).le
  have h₁ : 1 ≤ u*(40*r-1) :=
    hg.trans (mul_le_mul_of_nonneg_left (by linarith only [hr]) hu.le)
  obtain ⟨m',hp,hk⟩ := pack_core ht hn had hu h₁ h₀ hc he
  let T := (top P r).powerset.filter (fun J => U ⊆ J ∧ Core P J (1-u))
  have hu₀ : U ⊆ top P r := fun i hi => mem_top.mpr (lt_of_lt_of_le
    (by linarith only [hr] : r < 40*r) (had i hi))
  have he₀ : U ∈ T := mem_filter.mpr ⟨mem_powerset.mpr hu₀,Subset.refl _,hc⟩
  obtain ⟨J,hJ,hm⟩ := exists_max_image T card ⟨U,he₀⟩
  obtain ⟨hs,hs',hcore⟩ := mem_filter.mp hJ
  have hj := mem_powerset.mp hs
  have hl : ∀ i ∈ J, r ≤ rank P i := fun i hi => (mem_top.mp (hj hi)).le
  obtain ⟨m,h,_⟩ := pack_core ht hn hl hu hg h₀ hcore (he.mono hs')
  refine Or.inr ⟨J,m,h,hj,by linarith only [h.larger hp hb,hk],?_⟩
  intro S hs hn
  by_contra! hv
  have hf : Core P (S ∪ J) (1-u) := by
    intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact (hv i hi).le
    exact (hcore i hi).trans (Nat.cast_le.mpr (card_le_card (around_mono subset_union_right i)))
  have hh := hm (S ∪ J) (mem_filter.mpr ⟨mem_powerset.mpr
    (union_subset (hs.trans sdiff_subset) hj),hs'.trans subset_union_right,hf⟩)
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hs h)).2 h')] at hh
  have := card_pos.mpr hn
  omega

end
end ListEFL.Prefix
end PrefixOrder

section PrefixNarrow
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}


theorem below_window (hw : Window n k) (hk : 10000000 ≤ k) (hm : 0 ≤ m)
    (hf : 100000*(m-1) < 99999*k) (hd : d ≤ 1/100000000) (hd₀ : 0 ≤ d) :
    ((1+d)*m)^2 ≤ (1-1/100000)*(n:ℝ) := by
  have h₁ : (k:ℝ)*k+2 ≤ (n:ℝ)+k := by exact_mod_cast hw.low
  have h₂ : 10000000 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₃ : (1+d)*m ≤ (1-9/1000000)*(k:ℝ) := by
    linarith only [hf,h₂,mul_le_mul_of_nonneg_right hd hm]
  have h₄ := pow_le_pow_left₀ (show 0 ≤ (1+d)*m by positivity) h₃ 2
  linarith only [h₄,h₁,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) k),h₂]

theorem window_split (hn : 200000000000000 ≤ n) (ht : 1 ≤ t)
    (hs : ∀ i ∈ J, m ≤ rank P i) (hm : 0 ≤ m)
    (hd : d ≤ 1/100000000) (hd₀ : 0 ≤ d) :
    (∃ k, Close P.edges J t k) ∨ ((1+d)*m)^2 ≤ (1-1/100000)*(n:ℝ) := by
  obtain ⟨k,hw,hk⟩ := window hn
  rcases le_or_gt (99999*(k:ℝ)) (100000*(m-1)) with hh|hh
  · refine Or.inl ⟨k,hw,ht,P.codeg.mono (subset_univ J),?_⟩
    intro i hi
    have he : 99999*(k:ℝ) ≤ 100000*(↑((P.edges i).card-1):ℝ) := by
      rw [Nat.cast_sub (by have := P.size i; omega),Nat.cast_one]
      change _ ≤ 100000*(rank P i-1)
      linarith only [hh,hs i hi]
    exact_mod_cast he
  exact Or.inr (below_window hw hk hm hh hd hd₀)

theorem linked (P : Instance n t) (U : Finset P.Row) (i j : P.Row) :
    ((around P U i ∩ around P U j).card:ℝ) ≤
      rank P i*(rank P j*t) + ∑ v ∈ P.edges i ∩ P.edges j, degree P U v := by
  let R := around P U i ∩ around P U j
  have hu : R ⊆ U := inter_subset_left.trans (filter_subset _ _)
  have ha : ∀ l ∈ R, (P.edges i ∩ P.edges l).Nonempty :=
    fun l hl => (mem_filter.mp (mem_inter.mp hl).1).2
  have hb : ∀ l ∈ R, (P.edges j ∩ P.edges l).Nonempty :=
    fun l hl => (mem_filter.mp (mem_inter.mp hl).2).2
  have hh := both_bound (P.codeg.mono (subset_univ R)) ha hb
  have he : R.card ≤ (P.edges i).card*((P.edges j).card*t) +
      ∑ v ∈ P.edges i ∩ P.edges j, (star P.edges U v).card := by
    apply hh.trans
    apply Nat.add_le_add (Nat.mul_le_mul (card_le_card sdiff_subset)
      (Nat.mul_le_mul_right t (card_le_card sdiff_subset)))
    exact sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hu)
  unfold degree rank
  exact_mod_cast he

end
end ListEFL.Prefix
end PrefixNarrow
