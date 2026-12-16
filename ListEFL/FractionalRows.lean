module

public import ListEFL.PriceEstimates
public import ListEFL.Extension
public import ListEFL.WeightedMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowCoin
namespace ListEFL.Flow.Bernoulli
open Finset
noncomputable section
open Classical
variable {C I : Type} [Fintype I] [DecidableEq C] {s S : Finset C}
  {p q a L D K : ℝ} {i : I} {c : C}

def coin (hp : 0 ≤ p) (hp' : p ≤ 1) : Law Bool where
  mass j := if j then p else 1-p
  pos j := by cases j <;> simp [hp,hp']
  total := by simp

def draw (s : Finset C) (c : C) (j : Bool) := if j then insert c s else s

def deviation (g : C → ℝ) (p q : ℝ) (S s : Finset C) :=
  (∑ c ∈ s, g c) - p*(∑ c ∈ S, g c) - q*∑ c ∈ S, |g c|

theorem step (g : C → ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hL : 0 ≤ L) (hg : L* |g c| ≤ q) (hs : s ⊆ S) (hc : c ∉ S) :
    (coin hp hp').mean (fun j => Real.exp (L*deviation g p q (insert c S) (draw s c j))) ≤
      Real.exp (L*deviation g p q S s) := by
  let a := deviation g p q S s
  let F := fun j : Bool => a + ((if j then 1 else 0) - p)*g c
  have hh : ∀ j, deviation g p q (insert c S) (draw s c j) = F j - q* |g c| := by
    have hc' : c ∉ s := fun h => hc (hs h)
    intro j
    cases j <;> simp [F,a,deviation,draw,sum_insert,hc,hc'] <;> ring
  have hu : ∀ j, |F j-a| ≤ |g c| := by
    intro j
    simp only [F,add_sub_cancel_left,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    cases j <;> simp only [Bool.false_eq_true,↓reduceIte,abs_le] <;>
      constructor <;> linarith only [hp,hp']
  simp_rw [hh]
  apply (coin hp hp').exponential (a := a) (b := 0) (c := |g c|) hL hq hq'
  · exact fun j _ => (mul_le_mul_of_nonneg_left (hu j) hL).trans hg
  · simp [Law.mean,coin,F]
    exact le_of_eq (by ring)
  · simpa using (coin hp hp').mono (F := fun j => |F j-a|) (G := fun _ => |g c|) (fun j _ => hu j)
  · simp

theorem selection (g : I → C → ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (hq' : q ≤ 1) (hL : 0 ≤ L) (hg : ∀ i c, L* |g i c| ≤ q) (S : Finset C) :
    ∃ s ⊆ S, ∑ i, Real.exp (L*deviation (g i) p q S s) ≤ Fintype.card I := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp [deviation]⟩
  | @insert c S hc ih =>
    obtain ⟨s,hs,hh⟩ := ih
    let F := fun i j => Real.exp (L*deviation (g i) p q (insert c S) (draw s c j))
    have h : (coin hp hp').mean (fun j => ∑ i, F i j) ≤ Fintype.card I := by
      rw [(coin hp hp').sum univ F]
      exact (sum_le_sum fun i _ => step (g i) hp hp' hq hq' hL (hg i c) hs hc).trans hh
    obtain ⟨j,_,hj⟩ := (coin hp hp').choose h
    refine ⟨draw s c j,?_,hj⟩
    unfold draw
    split
    · exact insert_subset (mem_insert_self _ _) (hs.trans (subset_insert _ _))
    exact hs.trans (subset_insert _ _)

end
end ListEFL.Flow.Bernoulli
end FlowCoin

section FlowReserve
namespace ListEFL.Flow.Bernoulli
open Finset
noncomputable section
open Classical
variable {C I : Type} [Fintype I] [DecidableEq C] {s S : Finset C}
  {p q a L D K : ℝ} {i : I} {c : C}

def signed (g : I → C → ℝ) (u : I × Bool) (c : C) :=
  if u.2 then g u.1 c else -g u.1 c

theorem two_sided (g : I → C → ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q)
    (hq' : q ≤ 1) (hL : 0 < L) (hg : ∀ i c, L* |g i c| ≤ q) (S : Finset C)
    (ht : Fintype.card I * Real.exp (-(L*q)) ≤ 1/4) :
    ∃ s ⊆ S, ∀ i, |(∑ c ∈ s, g i c) - p*(∑ c ∈ S, g i c)| ≤ q+q*∑ c ∈ S, |g i c| := by
  have ha : ∀ u c, L* |signed g u c| ≤ q := by
    intro u c
    unfold signed
    split <;> simpa using hg u.1 c
  obtain ⟨s,hs,hh⟩ := selection (signed g) hp hp' hq hq' hL.le ha S
  have hb : (Fintype.card (I × Bool) : ℝ) < Real.exp (L*q) := by
    rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at ht
    linarith only [ht,Real.exp_pos (L*q)]
  have hu : ∀ u, deviation (signed g u) p q S s ≤ q := by
    intro u
    have h₁ := single_le_sum (s := univ) (f := fun v => Real.exp (L*deviation (signed g v) p q S s))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ u)
    exact le_of_mul_le_mul_left (Real.exp_le_exp.mp (h₁.trans (hh.trans hb.le))) hL
  refine ⟨s,hs,fun i => ?_⟩
  have h₁ := hu (i,true)
  have h₂ := hu (i,false)
  simp [deviation,signed] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

/-- Simultaneous restriction of weighted lists using one global set of colours. -/
theorem reserve (hK : 0 < K) (hq : 0 < q) (hq' : q ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (z : ℕ) : ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
    ∀ (I C : Type) [Fintype I] [DecidableEq C] [Fintype C] (g : I → C → ℝ),
    (Fintype.card I : ℝ) ≤ N^z → (∀ i c, 0 ≤ g i c) → (∀ i c, g i c ≤ K/N) →
    (∀ i, ∑ c, g i c ≤ 1) →
    ∃ s : Finset C, ∀ i, |(∑ c ∈ s, g i c) - p*(∑ c, g i c)| ≤ 2*q := by
  obtain ⟨a,ha⟩ := tail_bound z (show 0 < q*q/K by positivity) (by norm_num : (0 : ℝ) < 1/4)
  refine ⟨max 1 a,?_⟩
  intro N hN I C _ _ _ g hI hg hu hS
  have hn : 0 < N := lt_of_lt_of_le zero_lt_one (max_le_iff.mp hN).1
  let L := q*N/K
  have hL : 0 < L := by unfold L; positivity
  have hj : ∀ i c, L* |g i c| ≤ q := by
    intro i c
    rw [abs_of_nonneg (hg i c)]
    apply le_trans (mul_le_mul_of_nonneg_left (hu i c) hL.le)
    unfold L
    exact le_of_eq (by field_simp)
  have ht : (Fintype.card I : ℝ) * Real.exp (-(L*q)) ≤ 1/4 := by
    rw [show L*q = q*q/K*N by unfold L; ring]
    exact (mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le).trans (ha N (max_le_iff.mp hN).2)
  obtain ⟨s,_,hs⟩ := two_sided g hp hp' hq.le hq' hL hj univ ht
  refine ⟨s,fun i => (hs i).trans ?_⟩
  simp_rw [abs_of_nonneg (hg i _)]
  linarith only [mul_le_mul_of_nonneg_left (hS i) hq.le]

end
end ListEFL.Flow.Bernoulli
end FlowReserve

section FlowMatrix
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

/-- Each entry uses one row tag and one place per vertex of its row. -/
def edge (H : I → Finset V) (a : I × C) : Finset (I ⊕ V × C) :=
  insert (.inl a.1) ((H a.1).image fun v => .inr (v,a.2))

def weight (W : I → C → ℝ) (a : I × C) := W a.1 a.2
def column (H : I → Finset V) (W : I → C → ℝ) (v : V) (c : C) :=
  ∑ i ∈ through H v, W i c

section
omit [Fintype I] [Fintype V] [Fintype C]
@[simp] theorem tag : Sum.inl i ∈ edge H (j,c) ↔ i = j := by simp [edge]
@[simp] theorem occ : Sum.inr (v,c) ∈ edge H (j,a) ↔ v ∈ H j ∧ c = a := by
  simp [edge,eq_comm]

theorem shape (hr : 0 ≤ r) (h : ∀ i, ((H i).card : ℝ) ≤ r) :
    Shape (edge (C := C) H) (r+1) := by
  constructor
  · linarith only [hr]
  · rintro ⟨i,c⟩
    have hs : (edge H (i,c)).card ≤ (H i).card + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
    exact le_trans (Nat.cast_le.mpr hs) (by push_cast; linarith only [h i])
  · rintro ⟨i,c⟩
    exact ⟨.inl i,tag.mpr rfl⟩
end

omit [Fintype V]

theorem tag_set (H : I → Finset V) (i : I) :
    through (edge (C := C) H) (.inl i) = ({i} : Finset I) ×ˢ univ := by
  ext ⟨j,c⟩
  simp [eq_comm]

theorem occ_set (H : I → Finset V) (v : V) (c : C) :
    through (edge H) (.inr (v,c)) = through H v ×ˢ ({c} : Finset C) := by
  ext ⟨j,a⟩
  simp [eq_comm]

@[simp] theorem tag_load (H : I → Finset V) (W : I → C → ℝ) (i : I) :
    load (edge H) (weight W) (.inl i) = ∑ c, W i c := by
  rw [load,tag_set,sum_product]
  simp [weight]

@[simp] theorem occ_load (H : I → Finset V) (W : I → C → ℝ) (v : V) (c : C) :
    load (edge H) (weight W) (.inr (v,c)) = column H W v c := by
  rw [load,occ_set,sum_product]
  simp [weight,column]

theorem tag_occ_bound (H : I → Finset V) (hW : ∀ i c, 0 ≤ W i c) (i : I) (v : V) (c : C) :
    ∑ e ∈ through (edge H) (.inl i) ∩ through (edge H) (.inr (v,c)), weight W e ≤ W i c := by
  have hs : through (edge H) (.inl i) ∩ through (edge H) (.inr (v,c)) ⊆ {(i,c)} := by
    rintro ⟨j,a⟩ he
    simp at he
    exact mem_singleton.mpr (Prod.ext he.1.symm he.2.2.symm)
  exact (sum_le_sum_of_subset_of_nonneg (f := weight W) hs
    (fun e _ _ => hW e.1 e.2)).trans (by simp [weight])

theorem pairs (hn : 0 < n) (hN : n ≤ N) (hk : 0 ≤ K) (hW : ∀ i c, 0 ≤ W i c)
    (hu : ∀ i c, W i c ≤ K/N)
    (hc : ∀ v u, v ≠ u → ((through H v ∩ through H u).card : ℝ) ≤ N/n) :
    ∀ a b, a ≠ b →
      ∑ e ∈ through (edge H) a ∩ through (edge H) b, weight W e ≤ K/n := by
  have hN₀ := hn.trans_le hN
  have hm : ∀ i c, W i c ≤ K/n := fun i c => (hu i c).trans (div_le_div_of_nonneg_left hk hn hN)
  rintro (i|⟨v,c⟩) (j|⟨u,a⟩) h
  · rw [sum_eq_zero]
    · positivity
    rintro ⟨k,b⟩ hb
    simp at hb
    exact (h (congrArg _ (hb.1.trans hb.2.symm))).elim
  · exact (tag_occ_bound H hW i u a).trans (hm i a)
  · rw [inter_comm]
    exact (tag_occ_bound H hW j v c).trans (hm j c)
  · by_cases hca : c = a
    · subst a
      have hv : v ≠ u := by rintro rfl; exact h rfl
      have hs : through (edge H) (.inr (v,c)) ∩ through (edge H) (.inr (u,c)) =
          (through H v ∩ through H u) ×ˢ ({c} : Finset C) := by
        ext ⟨i,b⟩
        simp [eq_comm]
        tauto
      rw [hs,sum_product]
      simp only [sum_singleton,weight]
      apply le_trans (sum_le_sum (fun i _ => hu i c))
      rw [sum_const,nsmul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (hc v u hv) (by positivity : 0 ≤ K/N))
      exact le_of_eq (by field_simp)
    rw [sum_eq_zero]
    · positivity
    rintro ⟨k,b⟩ hb
    simp at hb
    exact (hca (hb.1.2.trans hb.2.2.symm)).elim

end
end ListEFL.Flow.Matrix
end FlowMatrix

section FlowGeometry
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

structure Geometry (H : I → Finset V) (r n N : ℝ) : Prop where
  order : 2 ≤ n
  size : n ≤ N
  rows : (Fintype.card I : ℝ) ≤ n*N
  vertices : (Fintype.card V : ℝ) ≤ n
  rank : ∀ i, ((H i).card : ℝ) ≤ r
  degree : ∀ v, ((through H v).card : ℝ) ≤ N
  pair : ∀ u v, u ≠ v → ((through H u ∩ through H v).card : ℝ) ≤ N/n

structure Fraction (H : I → Finset V) (W : I → C → ℝ) (K N d : ℝ) : Prop where
  nonneg : ∀ i c, 0 ≤ W i c
  bound : ∀ i c, W i c ≤ K/N
  mass : ∀ i, ∑ c, W i c = 1-2*d
  load : ∀ v c, column H W v c ≤ 1-2*d

namespace Geometry
omit [DecidableEq C]
variable (G : Geometry H r n N)
include G
theorem np : 0 < n := by linarith only [G.order]
theorem Np : 0 < N := G.np.trans_le G.size
theorem rows_sq : (Fintype.card I : ℝ) ≤ N^2 :=
  G.rows.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right G.size G.Np.le)
theorem cardV : (Fintype.card V : ℝ) ≤ N^3 := by
  have hn : 1 ≤ N := by linarith only [G.size,G.order]
  exact G.vertices.trans (G.size.trans (le_self_pow₀ hn (by decide : 3 ≠ 0)))

theorem size_aux (hc : (Fintype.card C : ℝ) ≤ n*N) :
    (Fintype.card (I ⊕ V × C) : ℝ) ≤ N*n^3 := by
  rw [Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul]
  have hh := mul_le_mul G.vertices hc (Nat.cast_nonneg _) G.np.le
  apply le_trans (add_le_add G.rows hh)
  have hn := G.order
  have h₁ : n+n*n ≤ n^3 := by
    have h₀ := G.np
    linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg n),
      mul_le_mul_of_nonneg_right hn h₀.le,h₀]
  linarith only [mul_le_mul_of_nonneg_left h₁ G.Np.le]

end Geometry


theorem flow (hr : 0 ≤ r) (hd : 0 < d) (hd' : d ≤ 1/4) (hk : 0 ≤ K) :
    ∃ n₀ : ℝ, ∀ (n N : ℝ), n₀ ≤ n →
    ∀ (I V C : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
      [Fintype C] [DecidableEq C] (H : I → Finset V) (W : I → C → ℝ),
      Geometry H r n N → (Fintype.card C : ℝ) ≤ n*N → Fraction H W K N d →
      ∃ T, Repair.Matching (edge H) T ∧ (∀ e ∈ T, 0 < weight W e) ∧
        ∀ v, ((through H v).card : ℝ) ≤
          (((through H v ×ˢ univ) ∩ T).card : ℝ) + 13*d*N := by
  obtain ⟨n₀,hh⟩ := matching_counts (show 1 ≤ r+1 by linarith) hd hd' hk 3
  refine ⟨n₀,?_⟩
  intro n N hn I V C _ _ _ _ _ _ H W G hc F
  let S := fun v => through H v ×ˢ (univ : Finset C)
  have hu : ∀ a, load (edge H) (weight W) a ≤ 1-2*d := by
    rintro (i|⟨v,c⟩)
    · rw [tag_load,F.mass]
    · rw [occ_load]
      exact F.load v c
  have hv : ∀ v, ∃ A : Finset (I ⊕ V × C), (A.card : ℝ) ≤ N ∧
      ∀ e ∈ S v, ∃ a ∈ A, a ∈ edge H e := by
    intro v
    refine ⟨(through H v).image Sum.inl, (Nat.cast_le.mpr card_image_le).trans (G.degree v),?_⟩
    rintro ⟨i,c⟩ he
    exact ⟨.inl i,mem_image_of_mem _ (mem_product.mp he).1,tag.mpr rfl⟩
  obtain ⟨T,hT,h₁,h₂⟩ := hh n N hn G.size (I × C) _ V (edge H) (weight W) S (G.size_aux hc)
    G.cardV (shape hr G.rank) (fun a => F.nonneg a.1 a.2) hu
    (pairs G.np G.size hk F.nonneg F.bound G.pair) hv
  refine ⟨T,hT,h₁,fun v => ?_⟩
  have h₃ := h₂ v
  unfold S at h₃
  rw [sum_product] at h₃
  simp only [weight,F.mass,sum_const,nsmul_eq_mul] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left (G.degree v) hd.le]


end
end ListEFL.Flow.Matrix
end FlowGeometry

section FlowMissing
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

def missed (T : Finset (I × C)) := univ \ T.image Prod.fst

omit [Fintype V]

section
omit [Fintype I] [Fintype C]

theorem unique (hT : Repair.Matching (edge H) T) :
    Set.InjOn Prod.fst (T : Set (I × C)) := by
  rintro ⟨i,c⟩ he ⟨j,a⟩ hf h
  exact hT _ he _ hf (.inl i) (tag.mpr rfl) (tag.mpr h)
end

theorem missed_count (hT : Repair.Matching (edge H) T) (v : V) :
    (through H v ∩ missed T).card + ((through H v ×ˢ univ) ∩ T).card =
      (through H v).card := by
  have h : ((through H v ×ˢ univ) ∩ T).image Prod.fst = T.image Prod.fst ∩ through H v := by
    ext i
    constructor
    · intro hi
      obtain ⟨⟨j,a⟩,he,hj⟩ := mem_image.mp hi
      change j = i at hj
      subst j
      exact mem_inter.mpr ⟨mem_image.mpr ⟨(i,a),(mem_inter.mp he).2,rfl⟩,
        (mem_product.mp (mem_inter.mp he).1).1⟩
    · intro hi
      obtain ⟨he,hv⟩ := mem_inter.mp hi
      obtain ⟨⟨j,a⟩,hf,hj⟩ := mem_image.mp he
      change j = i at hj
      subst j
      exact mem_image.mpr ⟨(i,a),mem_inter.mpr
        ⟨mem_product.mpr ⟨hv,mem_univ _⟩,hf⟩,rfl⟩
  have h₁ : ((through H v ×ˢ univ) ∩ T).card = (T.image Prod.fst ∩ through H v).card := by
    rw [← h]
    symm
    apply card_image_of_injOn
    intro e he f hf he'
    exact unique hT (mem_inter.mp he).2 (mem_inter.mp hf).2 he'
  rw [h₁]
  have h₂ : through H v ∩ missed T = through H v \ T.image Prod.fst := by
    ext i
    simp [missed]
  rw [h₂,inter_comm (T.image Prod.fst),card_sdiff_add_card_inter]

theorem missed_load (hT : Repair.Matching (edge H) T)
    (ht : ∀ v, ((through H v).card : ℝ) ≤ (((through H v ×ˢ univ) ∩ T).card : ℝ) + 13*d*N)
    (v : V) : ((through H v ∩ missed T).card : ℝ) ≤ 13*d*N := by
  have hh : ((through H v ∩ missed T).card : ℝ) + (((through H v ×ˢ univ) ∩ T).card : ℝ) =
      (through H v).card := by exact_mod_cast missed_count hT v
  linarith only [hh,ht v]

end
end ListEFL.Flow.Matrix
end FlowMissing

section FlowGreedy
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {D : ℝ}
omit [Fintype V] [Fintype C]
theorem adj_bound (hD : 0 ≤ D) (hr : ∀ i, ((H i).card : ℝ) ≤ r)
    (hc : ∀ v, ((through H v ∩ s).card : ℝ) ≤ D) (i : I) :
    ((s.filter fun j => (H i ∩ H j).Nonempty).card : ℝ) ≤ r*D := by
  let A := fun v => through H v ∩ s
  let R := s.filter fun j => (H i ∩ H j).Nonempty
  have hs : ∀ j ∈ R, ∃ v ∈ H i, j ∈ A v := by
    intro j hj
    obtain ⟨hj,v,hv⟩ := mem_filter.mp hj
    exact ⟨v,(mem_inter.mp hv).1,mem_inter.mpr ⟨through_iff.mpr (mem_inter.mp hv).2,hj⟩⟩
  have hh : ∀ v ∈ H i, ∑ _ ∈ A v, (1 : ℝ) ≤ D := by
    intro v _
    simpa [A] using hc v
  have hu := (cover (fun _ => zero_le_one) hs hh).trans (mul_le_mul_of_nonneg_right (hr i) hD)
  simpa [R] using hu

omit [Fintype I] in
theorem greedy (h : ∀ i, ((s.filter fun j => (H i ∩ H j).Nonempty).card : ℝ) < (L i).card) :
    ∃ f : I → C, (∀ i ∈ s, f i ∈ L i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  induction s using Finset.induction_on with
  | empty =>
    have hl : ∀ i, ∃ c, c ∈ L i := by
      intro i
      exact card_pos.mp (by exact_mod_cast (show (0 : ℝ) < (L i).card by simpa using h i))
    choose f hf using hl
    exact ⟨f,by simp⟩
  | @insert i s hi ih =>
    have h' : ∀ j, ((s.filter fun k => (H j ∩ H k).Nonempty).card : ℝ) < (L j).card := by
      intro j
      exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card
        (filter_subset_filter _ (subset_insert i s)))) (h j)
    obtain ⟨f,hf,hp⟩ := ih h'
    let R := s.filter fun j => (H i ∩ H j).Nonempty
    have hh : (R.image f).card < (L i).card :=
      lt_of_le_of_lt card_image_le (by exact_mod_cast h' i)
    obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card hh
    let g := Function.update f i c
    have hu : ∀ j ∈ s, g j = f j := by
      intro j hj
      exact Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _
    have hg : g i = c := Function.update_self _ _ _
    have hn : ∀ j ∈ s, (H i ∩ H j).Nonempty → g i ≠ g j := by
      intro j hj hv
      rw [hg,hu j hj]
      exact fun he => hc' (mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,hv⟩,he.symm⟩)
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj'
      · rwa [hg]
      rw [hu j hj']
      exact hf j hj'
    · intro j hj k hk hne hv
      rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
      · exact (hne rfl).elim
      · exact hn _ hk' hv
      · exact (hn _ hj' (by rwa [inter_comm])).symm
      rw [hu _ hj',hu _ hk']
      exact hp _ hj' _ hk' hne hv

theorem combine (hT : Repair.Matching (edge H) T) (hl : ∀ a ∈ T, a.2 ∈ L a.1 ∧ a.2 ∉ U)
    (hD : 0 ≤ D) (hr : ∀ i, ((H i).card : ℝ) ≤ r)
    (hc : ∀ v, ((through H v ∩ missed T).card : ℝ) ≤ D)
    (hU : ∀ i, r*D < ((L i ∩ U).card : ℝ)) :
    ∃ f : I → C, (∀ i, f i ∈ L i) ∧
      ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  obtain ⟨g,hg,hp⟩ := greedy (L := fun i => L i ∩ U)
    (fun i => (adj_bound hD hr hc i).trans_lt (hU i))
  have hh : ∀ i, ∃ c, c ∈ L i ∧
      (((i,c) ∈ T ∧ c ∉ U) ∨ (i ∈ missed T ∧ c ∈ U ∧ c = g i)) := by
    intro i
    by_cases hi : i ∈ T.image Prod.fst
    · obtain ⟨⟨j,a⟩,he,hj⟩ := mem_image.mp hi
      change j = i at hj
      subst j
      exact ⟨_,(hl _ he).1,Or.inl ⟨he,(hl _ he).2⟩⟩
    have he : i ∈ missed T := mem_sdiff.mpr ⟨mem_univ _,hi⟩
    obtain ⟨h₀,h₁⟩ := mem_inter.mp (hg i he)
    exact ⟨_,h₀,Or.inr ⟨he,h₁,rfl⟩⟩
  choose f hf using hh
  refine ⟨f,fun i => (hf i).1,?_⟩
  intro i j hne hv hij
  rcases (hf i).2 with ⟨hi,hu⟩|⟨hi,hu,he⟩ <;>
    rcases (hf j).2 with ⟨hj,hw⟩|⟨hj,hw,hf'⟩
  · obtain ⟨v,hv⟩ := hv
    have h' := hT _ hi _ hj (.inr (v,f i)) (occ.mpr ⟨(mem_inter.mp hv).1,rfl⟩)
      (occ.mpr ⟨(mem_inter.mp hv).2,hij⟩)
    exact hne (congrArg Prod.fst h')
  · exact hu (hij.symm ▸ hw)
  · exact hw (hij ▸ hu)
  · exact hp i hi j hj hne hv (he.symm.trans (hij.trans hf'))

end
end ListEFL.Flow.Matrix
end FlowGreedy

section FlowSlack
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

/-- Hypotheses for completion after all permanent conflicts have been
removed. Zero entries need no interpretation as available colours. -/
structure Slack (H : I → Finset V) (L : I → Finset C) (W : I → C → ℝ) (K N ε : ℝ) : Prop where
  nonneg : ∀ i c, 0 ≤ W i c
  bound : ∀ i c, W i c ≤ K/N
  listed : ∀ i c, 0 < W i c → c ∈ L i
  lo : ∀ i, 1-ε ≤ ∑ c, W i c
  hi : ∀ i, ∑ c, W i c ≤ 1
  loads : ∀ v c, column H W v c ≤ 1-20*ε

def ReserveOK (W : I → C → ℝ) (U : Finset C) (ε : ℝ) :=
  ∀ i, ε ≤ ∑ c ∈ U, W i c ∧ ∑ c ∈ U, W i c ≤ 5*ε

def remove (W : I → C → ℝ) (U : Finset C) (i : I) (c : C) :=
  if c ∈ U then 0 else W i c

def scale (W : I → C → ℝ) (U : Finset C) (d : ℝ) (i : I) (c : C) :=
  (1-2*d)*remove W U i c / ∑ a, remove W U i a

omit [Fintype V] [DecidableEq I]
namespace Slack
variable (S : Slack H L W K N ε)
include S

omit [DecidableEq C] in
theorem reserve_all (he : 0 < ε) (he' : ε ≤ 1/20)
    (hu : ∀ i, |(∑ c ∈ U, W i c) - (4*ε)*(∑ c, W i c)| ≤ 2*(ε/2)) :
    ReserveOK W U ε := by
  intro i
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hu i)
  constructor
  · linarith only [h₁,mul_le_mul_of_nonneg_left (S.lo i) he.le,
      mul_le_mul_of_nonneg_left he' he.le,he]
  · linarith only [h₂,mul_le_mul_of_nonneg_left (S.hi i) he.le]

theorem many (hU : ReserveOK W U ε) (i : I) :
    ε ≤ ((L i ∩ U).card : ℝ)*(K/N) := by
  have hh : ∑ c ∈ L i ∩ U, W i c = ∑ c ∈ U, W i c := by
    apply sum_subset inter_subset_right
    intro c hc hn
    exact le_antisymm (le_of_not_gt fun h => hn (mem_inter.mpr ⟨S.listed i c h,hc⟩)) (S.nonneg i c)
  apply le_trans (hU i).1
  rw [← hh]
  apply le_trans (sum_le_sum (fun c _ => S.bound i c))
  simp

theorem rest (hU : ReserveOK W U ε) (i : I) :
    1-6*ε ≤ ∑ c, remove W U i c := by
  have hh : (∑ c, remove W U i c) + ∑ c ∈ U, W i c = ∑ c, W i c := by
    have ha : ∑ c ∈ U, W i c = ∑ c, if c ∈ U then W i c else 0 := by
      rw [← sum_filter]
      simp
    rw [ha,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold remove
    split <;> simp
  linarith only [hh,S.lo i,(hU i).2]

theorem rest_pos (hU : ReserveOK W U ε) (he' : ε ≤ 1/20) (i : I) :
    0 < ∑ c, remove W U i c := by linarith only [S.rest hU i,he']

theorem allowed (hU : ReserveOK W U ε) (he' : ε ≤ 1/20) (i : I) (c : C)
    (h : 0 < scale W U d i c) (hd : d ≤ ε) : c ∈ L i ∧ c ∉ U := by
  rw [scale,lt_div_iff₀ (S.rest_pos hU he' i),zero_mul] at h
  have hh : 0 < remove W U i c := pos_of_mul_pos_right h (by linarith only [he',hd])
  unfold remove at hh
  split at hh
  · exact (lt_irrefl _ hh).elim
  · rename_i hc
    exact ⟨S.listed i c hh,hc⟩

theorem scale_bound (hU : ReserveOK W U ε) (he' : ε ≤ 1/20) (hd : 0 < d) (hd' : d ≤ ε)
    (i : I) (c : C) :
    0 ≤ scale W U d i c ∧ scale W U d i c ≤ W i c/(1-6*ε) := by
  have hs : 0 ≤ 1-2*d := by linarith only [hd',he']
  have hr : 0 ≤ remove W U i c ∧ remove W U i c ≤ W i c := by
    unfold remove
    split <;> simp [S.nonneg i c]
  exact ⟨div_nonneg (mul_nonneg hs hr.1) (S.rest_pos hU he' i).le,
    (div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left hr.1 (by linarith only [hd] : 1-2*d ≤ 1)).trans hr.2)
    (S.rest_pos hU he' i).le).trans (div_le_div_of_nonneg_left
      (S.nonneg i c) (by linarith only [he']) (S.rest hU i))⟩
end Slack

end
end ListEFL.Flow.Matrix
end FlowSlack

section FlowNormalize
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

omit [Fintype V] [DecidableEq I] in
theorem Slack.normal (S : Slack H L W K N ε) (hU : ReserveOK W U ε)
    (he' : ε ≤ 1/20) (hd : 0 < d) (hd' : d ≤ ε) (hK : 0 < K) (hN : 0 < N) :
    Fraction H (scale W U d) (2*K) N d := by
  have hl : 0 < 1-6*ε := by linarith only [he']
  constructor
  · exact fun i c => (S.scale_bound hU he' hd hd' i c).1
  · intro i c
    apply le_trans (S.scale_bound hU he' hd hd' i c).2
    apply (div_le_iff₀ hl).mpr
    apply le_trans (S.bound i c)
    rw [mul_div_assoc]
    have h := div_pos hK hN
    linarith only [h,mul_le_mul_of_nonneg_left he' h.le]
  · intro i
    unfold scale
    rw [← sum_div, ← mul_sum, mul_div_cancel_right₀ _ (S.rest_pos hU he' i).ne']
  · intro v c
    unfold column
    apply le_trans (sum_le_sum (s := through H v) (fun i _ => (S.scale_bound hU he' hd hd' i c).2))
    rw [← sum_div]
    apply (div_le_iff₀ hl).mpr
    apply le_trans (S.loads v c)
    linarith only [hd,hd',mul_nonneg hd.le (hd.le.trans hd')]

theorem delta (he : 0 < ε) (hr : 0 ≤ r) (hK : 0 < K) :
    ∃ d, 0 < d ∧ d ≤ ε ∧ K*r*(13*d) < ε := by
  have hh : 0 < 1+13*K*r := by positivity
  refine ⟨ε/(1+13*K*r),by positivity,?_,?_⟩
  · exact div_le_self he.le (le_add_of_nonneg_right (by positivity))
  · rw [← mul_assoc,← mul_div_assoc]
    apply (div_lt_iff₀ hh).mpr
    linarith only [he]

omit [Fintype V] [DecidableEq I] in
theorem Slack.room (S : Slack H L W K N ε) (hU : ReserveOK W U ε)
    (hg : K*r*(13*d) < ε) (hK : 0 < K) (hN : 0 < N) (i : I) :
    r*(13*d*N) < ((L i ∩ U).card : ℝ) := by
  have h := (mul_le_mul_of_nonneg_right (S.many hU i) hN.le)
  rw [mul_assoc,div_mul_cancel₀ _ hN.ne'] at h
  apply lt_of_mul_lt_mul_left _ hK.le
  linarith only [h,mul_lt_mul_of_pos_right hg hN]

end
end ListEFL.Flow.Matrix
end FlowNormalize

section FlowComplete
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

/-- A bounded-rank completion theorem with slack at every vertex-colour
pair. This includes the final colouring step of Section 7.8. -/
theorem complete (hr : 0 ≤ r) (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1/20) :
    ∃ n₀ : ℝ, ∀ (n N : ℝ), n₀ ≤ n →
    ∀ (I V C : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
      [Fintype C] [DecidableEq C] (H : I → Finset V) (L : I → Finset C) (W : I → C → ℝ),
      Geometry H r n N → (Fintype.card C : ℝ) ≤ n*N → Slack H L W K N ε →
      ∃ f : I → C, (∀ i, f i ∈ L i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  obtain ⟨d,hd,hd',hgap⟩ := delta he hr hK
  obtain ⟨k,hk⟩ := flow hr hd (by linarith only [hd',he']) (show 0 ≤ 2*K by positivity)
  obtain ⟨b,hb⟩ := Bernoulli.reserve hK (show 0 < ε/2 by positivity) (by linarith only [he'])
    (show 0 ≤ 4*ε by positivity) (by linarith only [he']) 2
  refine ⟨max k b,?_⟩
  intro n N hn I V C _ _ _ _ _ _ H L W G hC S
  obtain ⟨U,hU⟩ := hb N ((max_le_iff.mp hn).2.trans G.size) I C W G.rows_sq S.nonneg S.bound S.hi
  have hu := S.reserve_all he he' hU
  have hz := S.normal hu he' hd hd' hK G.Np
  obtain ⟨T,hT,hl,ht⟩ := hk n N (max_le_iff.mp hn).1 I V C H _ G hC hz
  have hN := G.Np
  exact combine hT (fun a ha => S.allowed hu he' _ _ (hl a ha) hd') (by positivity)
    G.rank (missed_load hT ht) (S.room hu hgap hK hN)

/-- Restricting the row type to the remaining copies gives a form with
the same conclusion as the original colouring problem. -/
theorem remaining (hr : 0 ≤ r) (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1/20) :
    ∃ k : ℕ, ∀ {n t : ℕ}, k ≤ n → 1 ≤ t → ∀ (P : Instance n t) (s : Finset P.Row)
      (L : ↥s → Finset P.Colour) (W : ↥s → P.Colour → ℝ),
      (∀ i : ↥s, ((P.edges i.val).card : ℝ) ≤ r) →
      Slack (fun i : ↥s => P.edges i.val) L W K (t*n : ℕ) ε →
      ∃ f : ↥s → P.Colour, (∀ i, f i ∈ L i) ∧
        ∀ i j : ↥s, i ≠ j → (P.edges i.val ∩ P.edges j.val).Nonempty → f i ≠ f j := by
  obtain ⟨n₀,hn₀⟩ := complete hr hK he he'
  obtain ⟨k,hk⟩ := exists_nat_gt n₀
  refine ⟨max k 2,?_⟩
  intro n t hn ht P s L W hh hS
  classical
  let H := fun i : ↥s => P.edges i.val
  have hn' := (max_le_iff.mp hn).2
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ : ((Fintype.card P.Row : ℕ) : ℝ) ≤ (n:ℝ)*(t*n : ℕ) := by
    have hu : n.choose 2 ≤ n^2 := Nat.choose_le_pow _ _
    have hs : Fintype.card P.Row ≤ n*(t*n) :=
      P.few.trans ((Nat.mul_le_mul_left t hu).trans_eq (by ring))
    exact_mod_cast hs
  have h₂ : Geometry H r n (t*n : ℕ) := by
    constructor
    · exact_mod_cast hn'
    · exact_mod_cast (Nat.le_mul_of_pos_left n ht)
    · exact (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans h₁
    · simp
    · exact hh
    · intro v
      have h₃ : (through H v).card ≤ (univ.filter fun i => v ∈ P.edges i).card := by
        apply card_le_card_of_injOn Subtype.val
        · intro i hi
          exact mem_filter.mpr ⟨mem_univ _,(through_iff (H := H)).mp hi⟩
        exact Subtype.val_injective.injOn
      exact Nat.cast_le.mpr (h₃.trans (P.degree v))
    · intro v u hne
      have h₃ : (through H v ∩ through H u).card ≤ t := by
        apply le_trans _ (P.codeg v u hne)
        apply card_le_card_of_injOn Subtype.val
        · intro i hi
          obtain ⟨hv,hu⟩ := mem_inter.mp hi
          exact mem_filter.mpr ⟨mem_univ _,(through_iff (H := H)).mp hv,(through_iff (H := H)).mp hu⟩
        exact Subtype.val_injective.injOn
      rw [Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne']
      exact Nat.cast_le.mpr h₃
  exact hn₀ n (t*n : ℕ) (hk.le.trans (Nat.cast_le.mpr (max_le_iff.mp hn).1))
    _ _ _ H L W h₂ ((Nat.cast_le.mpr P.smallPalette.le).trans h₁) hS

end
end ListEFL.Flow.Matrix
end FlowComplete

section FlowStage
namespace ListEFL.Instance
open Finset Flow Flow.Matrix
noncomputable section
open Classical
variable {n t : ℕ} {K r ε κ τ b : ℝ} (P : Instance n t)

/-- A partial assignment and the residual weights, with all permanent
conflicts already excluded from the remaining lists. -/
structure Residual (r K ε : ℝ) where
  S : Finset P.Row
  g : ∀ i, i ∉ S → P.Colour
  listed : ∀ i hi, g i hi ∈ P.lists i
  proper : ∀ i hi j hj, i ≠ j → (P.edges i ∩ P.edges j).Nonempty → g i hi ≠ g j hj
  L : ↥S → Finset P.Colour
  sub : ∀ i : ↥S, L i ⊆ P.lists i.val
  avoid : ∀ i : ↥S, ∀ j hj, (P.edges i.val ∩ P.edges j).Nonempty → g j hj ∉ L i
  rank : ∀ i : ↥S, ((P.edges i.val).card : ℝ) ≤ r
  W : ↥S → P.Colour → ℝ
  slack : Slack (fun i : ↥S => P.edges i.val) L W K (t*n : ℕ) ε

theorem residual_complete (hr : 0 ≤ r) (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1/20) :
    ∃ k : ℕ, ∀ {n t : ℕ}, k ≤ n → 1 ≤ t → ∀ P : Instance n t,
      P.Residual r K ε → P.Solved := by
  obtain ⟨k,hk⟩ := Matrix.remaining hr hK he he'
  refine ⟨k,?_⟩
  intro n t hn ht P D
  obtain ⟨f,hf,hp⟩ := hk hn ht P D.S D.L D.W D.rank D.slack
  exact P.extend_plain D.S D.g D.listed D.proper (H := fun i => P.edges i.val)
    (fun _ _ h => h) D.sub D.avoid f hf hp

theorem geometry (hn : 2 ≤ n) (ht : 1 ≤ t) (hr : ∀ i, ((P.edges i).card : ℝ) ≤ r) :
    Geometry P.edges r n (t*n : ℕ) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  constructor
  · exact_mod_cast hn
  · exact_mod_cast Nat.le_mul_of_pos_left n ht
  · have hh : Fintype.card P.Row ≤ n*(t*n) :=
      P.few.trans ((Nat.mul_le_mul_left t (Nat.choose_le_pow _ _)).trans_eq (by ring))
    exact_mod_cast hh
  · simp
  · exact hr
  · intro v
    exact Nat.cast_le.mpr (P.degree v)
  · intro v u hne
    have hh : through P.edges v ∩ through P.edges u =
        univ.filter fun i => v ∈ P.edges i ∧ u ∈ P.edges i := by ext i; simp
    rw [hh,Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne']
    exact Nat.cast_le.mpr (P.codeg v u hne)

/-- In the absence of low-variation vertices there is a fixed gap in
all column constraints of the weights supplied by the alternative. -/
theorem slack_of_high (hκ : 0 < κ) (hκ' : κ < 1/10) (hτ : 0 < τ)
    (he : 0 < ε) (hε : 20*ε ≤ (κ/100*τ)*b)
    (hv : ∀ v, b ≤ P.variation v) (hw : P.HasWeights (κ/100) τ) :
    ∃ W, Slack P.edges P.lists W 2 (t*n : ℕ) ε := by
  obtain ⟨W,h₀,h₁,h₂,h₃⟩ := hw
  have hs : ∀ i, ∑ c, W i c = 1 := by
    intro i
    rw [← h₁ i]
    exact (sum_subset (subset_univ _) (fun c _ hc => h₀ i c hc)).symm
  refine ⟨W,?_,?_,?_,?_,?_,?_⟩
  · intro i c
    by_cases h : c ∈ P.lists i
    · exact le_trans (div_nonneg (by linarith only [hκ']) (Nat.cast_nonneg _)) (h₂ i c h).1
    rw [h₀ i c h]
  · intro i c
    by_cases h : c ∈ P.lists i
    · exact (h₂ i c h).2.trans (div_le_div_of_nonneg_right (by linarith only [hκ']) (Nat.cast_nonneg _))
    rw [h₀ i c h]
    positivity
  · intro i c h
    exact by_contra fun hc => h.ne' (h₀ i c hc)
  · intro i
    rw [hs]
    exact sub_le_self _ he.le
  · exact fun i => (hs i).le
  · intro v c
    apply le_trans (h₃ v c)
    exact sub_le_sub_left (hε.trans (mul_le_mul_of_nonneg_left (hv v) (by positivity))) _

/-- The fractional case is solved for arbitrary fixed rank and a fixed
positive lower bound on variation at every vertex. -/
theorem bounded_rank_high_variation (hr : 0 ≤ r) (hb : 0 < b) (hκ : 0 < κ) (hκ' : κ < 1/10)
    (hτ : 0 < τ) :
    ∃ k : ℕ, ∀ {n t : ℕ}, k ≤ n → 1 ≤ t → ∀ P : Instance n t,
      (∀ i, ((P.edges i).card : ℝ) ≤ r) → (∀ v, b ≤ P.variation v) →
      P.HasWeights (κ/100) τ → P.Solved := by
  let ε := min (1/20) ((κ/100*τ)*b/20)
  have he : 0 < ε := by unfold ε; positivity
  have hε : 20*ε ≤ (κ/100*τ)*b := by
    have hh : ε ≤ (κ/100*τ)*b/20 := min_le_right _ _
    linarith only [hh]
  obtain ⟨n₀,h₀⟩ := Matrix.complete hr (by norm_num : (0:ℝ) < 2) he (min_le_left _ _)
  obtain ⟨k,hk⟩ := exists_nat_gt n₀
  refine ⟨max k 2,?_⟩
  intro n t hn ht P hh hv hw
  obtain ⟨W,S⟩ := P.slack_of_high hκ hκ' hτ he hε hv hw
  have G := P.geometry (max_le_iff.mp hn).2 ht hh
  have hc := (Nat.cast_le.mpr P.smallPalette.le).trans G.rows
  obtain ⟨f,hf,hp⟩ := h₀ n (t*n : ℕ) (hk.le.trans (Nat.cast_le.mpr (max_le_iff.mp hn).1))
    _ _ _ P.edges P.lists W G hc S
  exact ⟨fun i => f i.val,fun i => hf _,fun i j h => hp _ _ (fun he => h (Subtype.ext he))⟩

end
end ListEFL.Instance
end FlowStage
