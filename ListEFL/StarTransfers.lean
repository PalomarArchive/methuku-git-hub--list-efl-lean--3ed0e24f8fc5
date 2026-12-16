module

public import ListEFL.TestFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowCountTests
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}

section
omit [Fintype V]

omit [Fintype I] [Fintype C] in
theorem cardinal_sum (R T : Finset (I × C)) :
    (sums R (fun _ => 1)).value (Series.coeff T) = ((R ∩ T).card : ℝ) := by
  rw [sums_value]
  simp only [one_mul,Series.coeff,← sum_filter,filter_mem_eq_inter]
  simp

theorem test_counts (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (hr : Room H) (R : J → Finset (I × C))
    (hR : ∀ j ∈ S, ∃ A : Finset I, R j ⊆ A ×ˢ univ ∧ (A.card : ℝ) ≤ N) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      |(((R j ∩ T).card : ℝ)) - ∑ e ∈ R j, weight W e| ≤ 32*d*N) := by
  have hp := zero_le_one.trans hn
  apply Task.global_task hp (hp.trans hN) hS
  intro j hj
  obtain ⟨A,hA,h₁⟩ := hR j hj
  have hg : ∀ _e ∈ R j, |(1:ℝ)| ≤ 1 := by simp
  refine ⟨linearQuery hr hA h₁ hg, global_sum hn hN hl hr hA h₁ hg,?_⟩
  intro T Z _ _ hh
  dsimp only [Approx,linearQuery] at hh
  rw [cardinal_sum,sums_value] at hh
  simpa only [one_mul] using hh

theorem test_pairs (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (v u : J → V) (hvu : ∀ j ∈ S, v j ≠ u j)
    (A B : J → Finset I) (F : J → Finset C) (g : J → C → ℝ)
    (hF : ∀ j ∈ S, ((F j).card : ℝ) ≤ N) (hg : ∀ j ∈ S, ∀ c ∈ F j, |g j c| ≤ 1) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      |(∑ c ∈ F j, g j c * (free H (Series.coeff T) (A j) (v j) c *
          free H (Series.coeff T) (B j) (u j) c)) -
       ∑ c ∈ F j, g j c * (free H (weight W) (A j) (v j) c *
          free H (weight W) (B j) (u j) c)| ≤ 64*d*N) := by
  have hp := zero_le_one.trans hn
  apply Task.global_task hp (hp.trans hN) hS
  intro j hj
  refine ⟨_,global_pair (H := H) hn hN hl (hvu j hj) (A j) (B j) (hF j hj) (hg j hj),?_⟩
  intro T Z _ _ hh
  dsimp only [Approx,pairQuery] at hh
  rw [pairs_value,pairs_value] at hh
  exact hh.trans_eq (by ring)

end
theorem test_stars (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hr : Room H) (hV : (Fintype.card V : ℝ) ≤ N^l)
    (hc : ∀ v, ((through H v).card : ℝ) ≤ N)
    (hs : ∀ i, 1-d ≤ ∑ c, W i c) (hd : 0 ≤ d) :
    Task H W n N d l (fun T _ =>
      ∀ v, ((through H v ∩ missed T).card : ℝ) ≤ 33*d*N) := by
  have hh := test_counts (S := univ) (d := d) W hn hN hl (by simpa using hV) hr
    (fun v => through H v ×ˢ univ) (fun v _ => ⟨_,Subset.rfl,hc v⟩)
  obtain ⟨F,G,h₁,h₂,hf,hg,hp⟩ := hh
  refine ⟨F,G,h₁,h₂,hf,hg,?_⟩
  intro T Z ht he ha hb v
  have hm := (abs_le.mp (hp T Z ht he ha hb v (mem_univ _))).1
  rw [sum_product] at hm
  have hu := sum_le_sum (s := through H v) fun i _ => hs i
  rw [sum_const,nsmul_eq_mul] at hu
  have hv := congrArg (Nat.cast : ℕ → ℝ) (missed_count ht v)
  rw [Nat.cast_add] at hv
  unfold weight at hm
  linarith only [hm,hu,hv,mul_le_mul_of_nonneg_left (hc v) hd]

end
end ListEFL.Flow.Matrix
end FlowCountTests

section FlowNameTests
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}

variable [Nontrivial V] {b : ℝ}

theorem test_names (W : I → C → ℝ) (hN : 0 ≤ N)
    (hS : (S.card : ℝ) ≤ N*n^l) (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (R : J → Finset I) (c : J → C)
    (g : J → V → ℝ) (hg : ∀ j ∈ S, ∀ v, |g j v| ≤ 1) :
    Task H W n N d l (fun T Z => ∀ j ∈ S, c j ∉ Z →
      |(∑ v, g j v * free H (Series.coeff T) (R j) v (c j)) -
        ∑ v, g j v * free H (weight W) (R j) v (c j)| ≤ 30*d*r*n) := by
  apply Task.local_task hN hS
  intro j hj
  refine ⟨c j,_,name_ratio (R j) (c j) hr hV hh (hg j hj),
    name_local (R j) (c j) hr hV hh (hg j hj),?_⟩
  intro T Z _ _ hc h
  exact name_close _ _ hr hV hh _ (hc h)

theorem test_arrays (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 4 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (R : J → Finset I)
    (g : J → V → C → ℝ) (hg : ∀ j ∈ S, ∀ v, ∑ c, |g j v c| ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (h₁ : N*b ≤ n^4)
    (hu : ∀ j ∈ S, ∀ v c, |g j v c| ≤ b) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      |(∑ v, ∑ c, g j v c * free H (Series.coeff T) (R j) v c) -
        ∑ v, ∑ c, g j v c * free H (weight W) (R j) v c| ≤ 32*d*r*n) := by
  have hp := zero_le_one.trans hn
  apply Task.global_task hp (hp.trans hN) hS
  intro j hj
  refine ⟨_,global_array hn hl (R j) hr hV hh hb (hg j hj) (hu j hj) hb' h₁,?_⟩
  intro T Z _ _ hc
  dsimp only [Approx,arrayQuery] at hc
  rw [array_value,array_value] at hc
  exact hc.trans_eq (by ring)

end
end ListEFL.Flow.Matrix
end FlowNameTests

section FlowRouteTests
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}

def helpers (H : I → Finset V) (T E : Finset (I × C))
    (z : I → V) (w : V) (c : C) :=
  E.filter fun e => e ∈ T ∧ (¬∃ i, z e.1 ∈ H i ∧ (i,c) ∈ T) ∧
    ¬∃ i, w ∈ H i ∧ (i,e.2) ∈ T

def sectionRows (H : I → Finset V) (T E : Finset (I × C)) (w : V) :=
  E.filter fun e => e ∈ T ∧ ¬∃ i, w ∈ H i ∧ (i,e.2) ∈ T

theorem test_routes (W : I → C → ℝ) (G : Geometry H r n N) (hl : 17 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (hr : 0 ≤ r) (hm : N ≤ n^17)
    (R : J → Finset (I × C)) (v w : J → V) (z : J → I → V) (c : J → C)
    (hv : ∀ j ∈ S, ∀ e ∈ R j, v j ∈ H e.1) (hw : ∀ j ∈ S, ∀ e ∈ R j, w j ∉ H e.1)
    (hz : ∀ j ∈ S, ∀ e ∈ R j, z j e.1 ∈ H e.1) (hx : ∀ j ∈ S, ∀ e ∈ R j, z j e.1 ≠ v j)
    (hc : ∀ j ∈ S, ∀ e ∈ R j, e.2 ≠ c j) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      |((helpers H T (R j) (z j) (w j) (c j)).card : ℝ) -
        ∑ e ∈ R j, weight W e * (1-column H W (z j e.1) (c j)) *
          (1-column H W (w j) e.2)| ≤ 32*d*((2+r)*N)) := by
  apply Task.global_task G.np.le G.Np.le hS
  intro j hj
  have h := routes_all G (hv j hj) (hw j hj) (hz j hj) (hx j hj) (hc j hj)
  have hp := G.Np
  have hn := G.np
  have hh : N ≤ (2+r)*N := le_mul_of_one_le_left hp.le (by linarith only [hr])
  refine ⟨_,route_all_global h G.order G.size hl hm (by positivity) hh,?_⟩
  intro T Z ht _ hu
  dsimp only [Approx,routeQuery] at hu
  rw [count_witnesses ht,witness_value] at hu
  unfold helpers
  simpa only [free_all,show ∀ e, openMass (receiver H (z j) (c j) e) (weight W) =
      1-column H W (z j e.1) (c j) from fun e => free_all _ _ _ _] using hu

theorem test_sections (W : I → C → ℝ) (G : Geometry H r n N) (hl : 2 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (hr : Room H) (hm : n^2 ≤ N)
    (R : J → Finset (I × C)) (v u w : J → V) (hn : ∀ j ∈ S, v j ≠ u j)
    (hv : ∀ j ∈ S, ∀ e ∈ R j, v j ∈ H e.1) (hu : ∀ j ∈ S, ∀ e ∈ R j, u j ∈ H e.1)
    (hw : ∀ j ∈ S, ∀ e ∈ R j, w j ∉ H e.1) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      |((sectionRows H T (R j) (w j)).card : ℝ) -
        ∑ e ∈ R j, weight W e * (1-column H W (w j) e.2)| ≤ 64*d*(N/n)) := by
  apply Task.global_task G.np.le G.Np.le hS
  intro j hj
  have h := routes_one G hr (hn j hj) (hv j hj) (hu j hj) (hw j hj)
  have hh : N/n ≤ 2*(N/n) :=
    le_mul_of_one_le_left (div_nonneg G.Np.le G.np.le) (by norm_num)
  refine ⟨_,route_one_global h G.order hl hm hh,?_⟩
  intro T Z ht _ hu
  dsimp only [Approx,routeQuery] at hu
  rw [count_one ht,witness_value] at hu
  simp only [free_all,show openMass (∅ : Finset (I × C)) (weight W) = 1 by simp [openMass],
    mul_one] at hu
  exact hu.trans_eq (by ring)

end
end ListEFL.Flow.Matrix
end FlowRouteTests

section FlowFree
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}

def vacant (H : I → Finset V) (T : Finset (I × C)) (Y : Finset V) (c : C) :=
  Y.filter fun v => ¬∃ i, v ∈ H i ∧ (i,c) ∈ T

omit [Fintype C] in
theorem vacant_count (ht : Repair.Matching (edge H) T) (Y : Finset V) (c : C) :
    (∑ v, (if v ∈ Y then (1:ℝ) else 0) * free H (Series.coeff T) univ v c) =
      ((vacant H T Y c).card : ℝ) := by
  unfold vacant
  rw [← sum_boole]
  simp only [ite_mul,one_mul,zero_mul]
  rw [← sum_filter]
  have h₀ : univ.filter (fun v => v ∈ Y) = Y := by ext; simp
  rw [h₀]
  refine sum_congr rfl fun v _ => ?_
  rw [free_matching ht]
  simp only [mem_univ,true_and,ite_not]

theorem vacant_task [Nontrivial V] (G : Geometry H r n N)
    (hc : (Fintype.card C : ℝ) ≤ n*N) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (hW : ∀ i c, 0 ≤ W i c) (Y : C → Finset V) (hd : 0 ≤ d) :
    Task H W n N d l (fun T _ => ∀ c, (∑ v ∈ Y c, (1-column H W v c)) ≤
      ((vacant H T (Y c) c).card : ℝ) + 30*d*r*n) := by
  have h₁ : 1 ≤ n := by linarith only [G.order]
  have h₂ : ((univ : Finset C).card : ℝ) ≤ N*n^l := by
    rw [card_univ]
    rw [mul_comm N]
    exact hc.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ h₁ (by omega : l ≠ 0)) G.Np.le)
  let g := fun c v => if v ∈ Y c then (1:ℝ) else 0
  have hg : ∀ c ∈ univ, ∀ v, |g c v| ≤ 1 := by
    intro c _ v
    unfold g
    split <;> norm_num
  have hh := test_names (d := d) W G.Np.le h₂ hr G.vertices G.rank
    (fun _ => univ) id g hg
  obtain ⟨F,R,ha,hb,hf,hg',hp⟩ := hh
  refine ⟨F,R,ha,hb,hf,hg',?_⟩
  intro T Z ht he hs hR c
  by_cases hu : c ∈ Z
  · have hc : vacant H T (Y c) c = Y c := by
      apply filter_eq_self.mpr
      rintro v _ ⟨i,_,hi⟩
      exact (he _ hi).2 hu
    rw [hc]
    apply le_trans (b := ∑ _ ∈ Y c, (1:ℝ))
    · exact sum_le_sum fun v _ => sub_le_self _ (sum_nonneg fun i _ => hW i c)
    simp only [sum_const,nsmul_eq_mul,mul_one]
    have hn := G.np
    exact le_add_of_nonneg_right (by have := zero_le_one.trans hr; positivity)
  have h₀ := hp T Z ht he hs hR c (mem_univ _) hu
  dsimp only [id,g] at h₀
  rw [vacant_count ht] at h₀
  simp only [free_all,ite_mul,one_mul,zero_mul] at h₀
  rw [← sum_filter, show univ.filter (fun v => v ∈ Y c) = Y c by ext; simp] at h₀
  linarith only [(abs_le.mp h₀).1]

end
end ListEFL.Flow.Matrix
end FlowFree

section FlowSlices
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}

def slice (E : Finset (I × C)) (z : I → V) (u : V) := E.filter fun e => z e.1 = u
def towards (E : Finset (I × C)) (z : I → V) (Y : Finset V) := E.filter fun e => z e.1 ∈ Y
def massAt (H : I → Finset V) (W : I → C → ℝ) (w : V) (e : I × C) :=
  weight W e * (1-column H W w e.2)

omit [Fintype I] [Fintype C] [Fintype V] [DecidableEq I] [DecidableEq C] in
theorem collect (E : Finset (I × C)) (z : I → V) (Y : Finset V) (f : I × C → ℝ) :
    (∑ u ∈ Y, ∑ e ∈ slice E z u, f e) = ∑ e ∈ towards E z Y, f e := by
  have hh : ∀ u ∈ Y, (towards E z Y).filter (fun e => z e.1 = u) = slice E z u := by
    intro u hu
    ext e
    simp only [slice,towards,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ hu⟩,h.2⟩⟩
  have he : ∀ e ∈ towards E z Y, z e.1 ∈ Y := fun e ha => (mem_filter.mp ha).2
  rw [← sum_fiberwise_of_maps_to (g := fun e : I × C => z e.1) he f]
  exact sum_congr rfl fun u hu => by rw [hh u hu]

omit [Fintype V] [Fintype C] in
theorem collect_count (T E : Finset (I × C)) (z : I → V) (Y : Finset V) (w : V) :
    (∑ u ∈ Y, ((sectionRows H T (slice E z u) w).card : ℝ)) =
    ((sectionRows H T (towards E z Y) w).card : ℝ) := by
  let f := fun e : I × C => if e ∈ T ∧ (¬∃ i, w ∈ H i ∧ (i,e.2) ∈ T) then (1:ℝ) else 0
  have he : ∀ E, ((sectionRows H T E w).card : ℝ) = ∑ e ∈ E, f e := by
    intro E
    unfold f sectionRows
    rw [← sum_filter]
    simp
  simp_rw [he]
  exact collect _ _ _ _

omit [Fintype C] in
theorem combine_sections (G : Geometry H r n N) (hd : 0 ≤ d)
    (hh : ∀ u ∈ Y, (∑ e ∈ slice E z u, massAt H W w e) ≤
      ((sectionRows H T (slice E z u) w).card : ℝ)+64*d*(N/n)) :
    ∑ e ∈ towards E z Y, massAt H W w e ≤
      ((sectionRows H T (towards E z Y) w).card : ℝ)+64*d*N := by
  have hu := sum_le_sum hh
  rw [collect,sum_add_distrib,collect_count,sum_const,nsmul_eq_mul] at hu
  apply le_trans hu
  apply add_le_add_right
  have ha := G.Np
  have hn := G.np
  apply le_trans (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_univ Y)).trans G.vertices) (by positivity : 0 ≤ 64*d*(N/n)))
  apply le_of_eq
  field_simp

omit [Fintype V] [Fintype C] in
theorem vacant_sub :
    sectionRows H T (towards E z (vacant H T Y c)) w ⊆ helpers H T E z w c := by
  intro e he
  obtain ⟨ha,ht,hw⟩ := mem_filter.mp he
  obtain ⟨he,hz⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨he,ht,(mem_filter.mp hz).2,hw⟩

end
end ListEFL.Flow.Matrix
end FlowSlices

section FlowManyCopies
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}

variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V}

theorem many_sections (G : Geometry H r n N) (hr : Room H)
    (hm : n^2 ≤ N) (hl : 1 ≤ l) (hS : (S.card : ℝ) ≤ N^l)
    (hv : ∀ j ∈ S, ∀ e ∈ L₀ j, a₀ j ∈ H e.1)
    (hw : ∀ j ∈ S, ∀ e ∈ L₀ j, w₀ j ∉ H e.1)
    (hb : ∀ j ∈ S, ∀ e ∈ L₀ j, b j e.1 ∈ H e.1)
    (hY : ∀ j ∈ S, a₀ j ∉ Y₀ (c₀ j)) (W : I → C → ℝ) :
    Task H W n N d (l+1) (fun T _ => ∀ j ∈ S, ∀ u ∈ Y₀ (c₀ j),
      (∑ e ∈ slice (L₀ j) (b j) u, massAt H W (w₀ j) e) ≤
      ((sectionRows H T (slice (L₀ j) (b j) u) (w₀ j)).card : ℝ)+64*d*(N/n)) := by
  let S' := (S ×ˢ (univ : Finset V)).filter fun p => p.2 ∈ Y₀ (c₀ p.1)
  let R := fun p : J × V => slice (L₀ p.1) (b p.1) p.2
  have h₀ : (S'.card : ℝ) ≤ N^(l+1) := by
    apply le_trans (Nat.cast_le.mpr (card_filter_le _ _))
    rw [card_product,card_univ,Nat.cast_mul,pow_succ]
    exact mul_le_mul hS (G.vertices.trans G.size) (Nat.cast_nonneg _) (pow_nonneg G.Np.le _)
  have h₁ : ∀ p ∈ S', p.1 ∈ S := fun p hp => (mem_product.mp (mem_filter.mp hp).1).1
  have h₂ : ∀ p ∈ S', a₀ p.1 ≠ p.2 := by
    rintro ⟨j,u⟩ hp h
    exact hY _ (h₁ _ hp) (h.symm ▸ (mem_filter.mp hp).2)
  have h₃ : ∀ p ∈ S', ∀ e ∈ R p, p.2 ∈ H e.1 := by
    intro p hp e he
    obtain ⟨he,h₄⟩ := mem_filter.mp he
    rw [← h₄]
    exact hb _ (h₁ _ hp) _ he
  have ht := test_sections (d := d) W G (by omega : 2 ≤ l+1) h₀ hr hm R
    (fun p => a₀ p.1) Prod.snd (fun p => w₀ p.1) h₂
    (fun p hp e he => hv _ (h₁ p hp) _ (mem_filter.mp he).1) h₃
    (fun p hp e he => hw _ (h₁ p hp) _ (mem_filter.mp he).1)
  apply ht.map
  intro T Z hh j hj u hu
  have hp : (j,u) ∈ S' := mem_filter.mpr ⟨mem_product.mpr ⟨hj,mem_univ _⟩,hu⟩
  have he := (abs_le.mp (hh (j,u) hp)).1
  dsimp [R] at he
  unfold massAt
  linarith only [he]

theorem many_helpers [Nontrivial V] (G : Geometry H r n N) (hr : Room H)
    (hm : n^2 ≤ N) (hl : 1 ≤ l) (hS : (S.card : ℝ) ≤ N^l)
    (hv : ∀ j ∈ S, ∀ e ∈ L₀ j, a₀ j ∈ H e.1)
    (hw : ∀ j ∈ S, ∀ e ∈ L₀ j, w₀ j ∉ H e.1)
    (hb : ∀ j ∈ S, ∀ e ∈ L₀ j, b j e.1 ∈ H e.1)
    (hY : ∀ j ∈ S, a₀ j ∉ Y₀ (c₀ j))
    (hC : (Fintype.card C : ℝ) ≤ n*N) (hr' : 1 ≤ r)
    (hW : ∀ i c, 0 ≤ W i c) (hd : 0 ≤ d)
    (h₀ : ∀ j ∈ S, (ρ+30*d*r)*n ≤ ∑ u ∈ Y₀ (c₀ j), (1-column H W u (c₀ j)))
    (h₁ : ∀ j ∈ S, ∀ Y ⊆ Y₀ (c₀ j), ρ*n ≤ (Y.card : ℝ) →
      (σ+64*d)*N ≤ ∑ e ∈ towards (L₀ j) (b j) Y, massAt H W (w₀ j) e) :
    Task H W n N d (l+1+1) (fun T _ => ∀ j ∈ S,
      σ*N ≤ ((helpers H T (L₀ j) (b j) (w₀ j) (c₀ j)).card : ℝ)) := by
  have ht := many_sections (d := d) G hr hm hl hS hv hw hb hY W
  have hu := vacant_task G hC hr' (by omega : 1 ≤ l+1) hW Y₀ hd
  apply (ht.join hu G.order G.size).map
  rintro T Z ⟨hf,hg⟩ j hj
  let Y := vacant H T (Y₀ (c₀ j)) (c₀ j)
  have hs : Y ⊆ Y₀ (c₀ j) := filter_subset _ _
  have hy : ρ*n ≤ (Y.card : ℝ) := by
    unfold Y
    linarith only [hg (c₀ j),h₀ j hj]
  have hh := (h₁ j hj Y hs hy).trans
    (combine_sections G hd (fun u hu => hf j hj u (hs hu)))
  have ha : ((sectionRows H T (towards (L₀ j) (b j) Y) (w₀ j)).card : ℝ) ≤
      (helpers H T (L₀ j) (b j) (w₀ j) (c₀ j)).card :=
    Nat.cast_le.mpr (card_le_card vacant_sub)
  linarith only [hh,ha]

end
end ListEFL.Flow.Matrix
end FlowManyCopies

section FlowFewCopies
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}

omit [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq C] [Fintype I] in
theorem lower_count (hN : 0 < N)
    (hE : D*N^2 ≤ (E.card : ℝ)) (p : I × C → ℝ) (hq : 0 ≤ q)
    (hp : ∀ e ∈ E, q ≤ p e * N) :
    D*q*N ≤ ∑ e ∈ E, p e := by
  apply le_of_mul_le_mul_right _ hN
  rw [sum_mul]
  calc
    _ = D*N^2*q := by ring
    _ ≤ (E.card : ℝ)*q := mul_le_mul_of_nonneg_right hE hq
    _ = ∑ _ ∈ E, q := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum hp

omit [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem mass_lower (hp : 0 < κ)
    (hf : (4:ℝ)/5 ≤ weight W (i,a)*N) (hw : κ/4 ≤ 1-column H W w a) :
    κ/5 ≤ massAt H W w (i,a)*N := by
  unfold massAt
  linarith only [mul_le_mul hf hw (by positivity) ((by norm_num : (0:ℝ) ≤ 4/5).trans hf)]

theorem few_helpers (G : Geometry H r n N) (hm : N ≤ n^17)
    (hl : 17 ≤ l) (hS : (S.card : ℝ) ≤ N^l)
    (hv : ∀ j ∈ S, ∀ e ∈ L₀ j, a₀ j ∈ H e.1)
    (hw : ∀ j ∈ S, ∀ e ∈ L₀ j, w₀ j ∉ H e.1)
    (hb : ∀ j ∈ S, ∀ e ∈ L₀ j, b j e.1 ∈ H e.1)
    (hx : ∀ j ∈ S, ∀ e ∈ L₀ j, b j e.1 ≠ a₀ j)
    (hc : ∀ j ∈ S, ∀ e ∈ L₀ j, e.2 ≠ c₀ j)
    (hr : 1 ≤ r) (hp : 0 < κ) (hd : 32*d*(2+r) ≤ κ^3/100000)
    (hf : ∀ j ∈ S, ∀ e ∈ L₀ j, (4:ℝ)/5 ≤ weight W e*N)
    (hw' : ∀ j ∈ S, ∀ e ∈ L₀ j, κ/4 ≤ 1-column H W (w₀ j) e.2)
    (hz : ∀ j ∈ S, ∀ e ∈ L₀ j, κ/4 ≤ 1-column H W (b j e.1) (c₀ j))
    (hL : ∀ j ∈ S, κ/100*N^2 ≤ ((L₀ j).card : ℝ)) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      κ^3/100000*N ≤ ((helpers H T (L₀ j) (b j) (w₀ j) (c₀ j)).card : ℝ)) := by
  have h := test_routes (d := d) W G hl hS (zero_le_one.trans hr) hm L₀ a₀ w₀ b c₀ hv hw hb hx hc
  apply h.map
  intro T Z ht j hj
  have hh := lower_count G.Np (hL j hj)
    (fun e => weight W e * (1-column H W (b j e.1) (c₀ j)) *
      (1-column H W (w₀ j) e.2)) (by positivity : 0 ≤ κ^2/20) (by
    rintro ⟨i,a⟩ he
    have ha := mass_lower hp (hf j hj _ he) (hw' j hj _ he)
    have hh := mul_le_mul ha (hz j hj _ he) (by positivity) ((by positivity : 0 ≤ κ/5).trans ha)
    unfold massAt at hh
    dsimp only at hh ⊢
    linarith only [hh])
  linarith only [hh,(abs_le.mp (ht j hj)).1,mul_le_mul_of_nonneg_right hd G.Np.le,
    show 0 < κ^3*N by have := G.Np; positivity]

end
end ListEFL.Flow.Matrix
end FlowFewCopies

section FlowHelpers
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}

structure Candidates (H : I → Finset V) (W : I → C → ℝ) (n N κ : ℝ)
    (v w : V) (z : I → V) (c : C) (Y : Finset V) (E : Finset (I × C)) : Prop where
  centre : v ∉ Y
  size : κ/4*n ≤ (Y.card : ℝ)
  slack : ∀ u ∈ Y, κ/4 ≤ 1-column H W u c
  here : ∀ e ∈ E, v ∈ H e.1
  there : ∀ e ∈ E, z e.1 ∈ H e.1
  away : ∀ e ∈ E, w ∉ H e.1
  other : ∀ e ∈ E, z e.1 ∈ Y
  fresh : ∀ e ∈ E, e.2 ≠ c
  weight_lb : ∀ e ∈ E, (4:ℝ)/5 ≤ weight W e*N
  space : ∀ e ∈ E, κ/4 ≤ 1-column H W w e.2
  full : κ/100*N^2 ≤ (E.card : ℝ)
  part : ∀ B ⊆ Y, κ^2/20*n ≤ (B.card : ℝ) →
    κ^2/2000*N^2 ≤ ((towards E z B).card : ℝ)

omit [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem Candidates.total (h : Candidates H W n N κ v w z c Y E)
    (hp : 0 < κ) (hn : 0 < n) (hd : 30*d*r ≤ κ^2/80) :
    (κ^2/20+30*d*r)*n ≤ ∑ u ∈ Y, (1-column H W u c) := by
  apply le_trans _ (sum_le_sum h.slack)
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right h.size hp.le,mul_le_mul_of_nonneg_right hd hn.le]

omit [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem Candidates.portion (h : Candidates H W n N κ v w z c Y E)
    (hp : 0 < κ) (hN : 0 < N) (hd : 64*d ≤ κ^3/100000)
    (B : Finset V) (hs : B ⊆ Y) (hh : κ^2/20*n ≤ (B.card : ℝ)) :
    (κ^3/100000+64*d)*N ≤ ∑ e ∈ towards E z B, massAt H W w e := by
  have hf := lower_count hN (h.part B hs hh) (massAt H W w)
    (by positivity : 0 ≤ κ/5) (by
      rintro ⟨i,a⟩ he
      have hu := (mem_filter.mp he).1
      exact mass_lower hp (h.weight_lb _ hu) (h.space _ hu))
  linarith only [hf,mul_le_mul_of_nonneg_right hd hN.le,show 0 < κ^3*N by positivity]

theorem test_helpers [Nontrivial V] (G : Geometry H r n N) (hr : Room H)
    (hl : 17 ≤ l) (hS : (S.card : ℝ) ≤ N^l)
    (hC : (Fintype.card C : ℝ) ≤ n*N) (hr' : 1 ≤ r) (hp : 0 < κ)
    (hW : ∀ i c, 0 ≤ W i c) (hd : 0 ≤ d) (h₀ : 30*d*r ≤ κ^2/80)
    (h₁ : 32*d*(2+r) ≤ κ^3/100000)
    (hc : ∀ j ∈ S, Candidates H W n N κ (a₀ j) (w₀ j) (b j) (c₀ j) (Y₀ (c₀ j)) (L₀ j)) :
    Task H W n N d (l+1+1) (fun T _ => ∀ j ∈ S,
      κ^3/100000*N ≤ ((helpers H T (L₀ j) (b j) (w₀ j) (c₀ j)).card : ℝ)) := by
  have hn : 1 ≤ n := by linarith only [G.order]
  have hv := fun j hj => (hc j hj).here
  have hw := fun j hj => (hc j hj).away
  have hb := fun j hj => (hc j hj).there
  by_cases hm : N ≤ n^17
  · apply Task.raise _ hn (hn.trans G.size) (by omega : l ≤ l+1+1)
    refine few_helpers G hm hl hS hv hw hb ?_ (fun j hj => (hc j hj).fresh) hr' hp h₁
      (fun j hj => (hc j hj).weight_lb) (fun j hj => (hc j hj).space)
      (fun j hj e he => (hc j hj).slack _ ((hc j hj).other e he))
      (fun j hj => (hc j hj).full)
    intro j hj e he heq
    exact (hc j hj).centre (heq ▸ (hc j hj).other e he)
  have ha : n^2 ≤ N := (pow_le_pow_right₀ hn (by decide : 2 ≤ 17)).trans (le_of_not_ge hm)
  have hd' : 64*d ≤ κ^3/100000 := by
    linarith only [h₁,mul_nonneg hd (zero_le_one.trans hr')]
  exact many_helpers G hr ha (by omega) hS hv hw hb (fun j hj => (hc j hj).centre) hC hr' hW hd
    (fun j hj => (hc j hj).total hp G.np h₀) (fun j hj => (hc j hj).portion hp G.Np hd')

end
end ListEFL.Flow.Matrix
end FlowHelpers

section FlowSpokes
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}

omit [Fintype I] [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq V] [DecidableEq C] in
theorem erase_cost {α : Type} [DecidableEq α] (s : Finset α) (x : α) :
    (s.card : ℝ) ≤ ((s.erase x).card : ℝ)+1 := by
  by_cases hx : x ∈ s
  · exact_mod_cast (card_erase_add_one hx).symm.le
  rw [erase_eq_of_notMem hx]
  linarith

omit [Fintype C] in
theorem destinations (G : Geometry H r n N)
    (hv : ∀ i ∈ A, v ∈ H i) (hz : ∀ i ∈ A, z i ∈ H i)
    (hne : ∀ i ∈ A, z i ≠ v) (Y : Finset V) :
    (A.card : ℝ) ≤ ((A.filter fun i => z i ∈ Y).card : ℝ) + (n-(Y.card : ℝ))*(N/n) := by
  have hpair : ∀ u, ((A.filter fun i => z i = u).card : ℝ) ≤ N/n := by
    intro u
    by_cases hu : v = u
    · subst u
      rw [show (A.filter fun i => z i = v) = ∅ from
        filter_eq_empty_iff.mpr hne,card_empty,Nat.cast_zero]
      exact div_nonneg G.Np.le G.np.le
    apply le_trans _ (G.pair v u hu)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨ha,rfl⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨through_iff.mpr (hv i ha),through_iff.mpr (hz i ha)⟩
  have hx := sum_le_sum (s := Yᶜ) fun u _ => hpair u
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,sum_const,nsmul_eq_mul,card_compl,
    Nat.cast_sub (card_le_univ _)] at hx
  simp only [mem_compl] at hx
  have hh := card_filter_add_card_filter_not (s := A) (fun i => z i ∈ Y)
  have he := congrArg Nat.cast (α := ℕ) (β := ℝ) hh
  rw [Nat.cast_add] at he
  linarith only [hx,he,mul_le_mul_of_nonneg_right G.vertices (div_nonneg G.Np.le G.np.le)]

def spokes (A : Finset I) (z : I → V) (w : V) (Y : Finset V) :=
  A.filter fun i => z i ∈ Y.erase w

omit [Fintype C] in
theorem spokes_count (G : Geometry H r n N)
    (hv : ∀ i ∈ A, v ∈ H i) (hz : ∀ i ∈ A, z i ∈ H i)
    (hne : ∀ i ∈ A, z i ≠ v) (w : V) (hA : N-N/n-ε*N ≤ (A.card : ℝ))
    (hY : ρ*n ≤ (Y.card : ℝ)) :
    (ρ-ε)*N-2*(N/n) ≤ ((spokes A z w Y).card : ℝ) := by
  have h := destinations G hv hz hne (Y.erase w)
  have hh := mul_le_mul_of_nonneg_right (hY.trans (erase_cost Y w)) (div_nonneg G.Np.le G.np.le)
  have he : n*(N/n) = N := mul_div_cancel₀ N G.np.ne'
  unfold spokes
  linarith only [hh,h,hA,he,congrArg (ρ * ·) he]

end
end ListEFL.Flow.Matrix
end FlowSpokes

section FlowOffers
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}
variable {D₀ : V → Finset C} {M₀ : I → Finset C} {B₀ : Finset V}

def offers (A : Finset I) (M : I → Finset C) :=
  (A ×ˢ (univ : Finset C)).filter fun e => e.2 ∈ M e.1

def menu (L : I → Finset C) (D : V → Finset C) (z : I → V) (c : C) (i : I) :=
  (D (z i) ∩ L i).erase c

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
@[simp] theorem offer_iff {e : I × C} : e ∈ offers A M₀ ↔ e.1 ∈ A ∧ e.2 ∈ M₀ e.1 := by
  simp [offers]

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem offers_towards (hB : B₀ ⊆ Y) :
    towards (offers (spokes A z w Y) M₀) z B₀ = offers (spokes A z w B₀) M₀ := by
  ext e
  simp only [towards,mem_filter,offer_iff,spokes,mem_erase]
  exact ⟨fun ⟨⟨⟨ha,hne,_⟩,hm⟩,hb⟩ => ⟨⟨ha,hne,hb⟩,hm⟩,
    fun ⟨⟨ha,hne,hb⟩,hm⟩ => ⟨⟨⟨ha,hne,hB hb⟩,hm⟩,hb⟩⟩

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem count_offers (A : Finset I) (M : I → Finset C) :
    ((offers A M).card : ℝ) = ∑ i ∈ A, ((M i).card : ℝ) := by
  have he : (offers A M).filter (fun e => e.1 ∈ A) = offers A M :=
    filter_eq_self.mpr fun _ ha => (offer_iff.mp ha).1
  have hh := sum_card_fiberwise_eq_card_filter (offers A M) A Prod.fst
  rw [he] at hh
  rw [← hh,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have h : (offers A M).filter (fun e => e.1 = i) = ({i} : Finset I) ×ˢ M i := by
    ext ⟨j,c⟩
    simp only [mem_filter,offer_iff,mem_product,mem_singleton]
    exact ⟨fun ⟨⟨_,ha⟩,he⟩ => ⟨he,he ▸ ha⟩,fun ⟨he,ha⟩ => he.symm ▸ ⟨⟨hi,ha⟩,rfl⟩⟩
  rw [h,card_product,card_singleton,one_mul]

omit [Fintype I] [Fintype C] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem menu_lower (hD : D₀ (z i) ⊆ F) (h : N/20 ≤ ((D₀ (z i)).card : ℝ)) (c : C) :
    N/20 ≤ ((menu L D₀ z c i).card : ℝ)+1+((F \ L i).card : ℝ) := by
  have hu : D₀ (z i) \ L i ⊆ F \ L i :=
    fun _ hx => mem_sdiff.mpr ⟨hD (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have he := card_sdiff_add_card_inter (D₀ (z i)) (L i)
  have he' := congrArg Nat.cast (α := ℕ) (β := ℝ) he
  rw [Nat.cast_add] at he'
  unfold menu
  linarith only [h,erase_cost (D₀ (z i) ∩ L i) c,he',
    show (((D₀ (z i) \ L i).card : ℝ)) ≤ (F \ L i).card from Nat.cast_le.mpr (card_le_card hu)]

end
end ListEFL.Flow.Matrix
end FlowOffers

section FlowSupply
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}
variable {D₀ : V → Finset C} {M₀ : I → Finset C} {B₀ : Finset V}

omit [Fintype I] [Fintype V] [DecidableEq V] in
theorem supply_base (hD : ∀ i ∈ B, D₀ (z i) ⊆ F) (h : ∀ i ∈ B, N/20 ≤ ((D₀ (z i)).card : ℝ))
    (hB : (B.card : ℝ) ≤ N) (ha : B ⊆ A)
    (hL : ∑ i ∈ A, ((F \ L i).card : ℝ) ≤ ε*N^2) (c : C) :
    (B.card : ℝ)*(N/20) ≤ ((offers B (menu L D₀ z c)).card : ℝ)+N+ε*N^2 := by
  have hs := sum_le_sum (s := B) fun i hi => menu_lower (L := L) (hD i hi) (h i hi) c
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,
    ← count_offers] at hs
  exact hs.trans (add_le_add (add_le_add le_rfl hB)
    ((sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => Nat.cast_nonneg _)).trans hL))

theorem supply (G : Geometry H r n N)
    (hv : ∀ i ∈ A, v ∈ H i) (hz : ∀ i ∈ A, z i ∈ H i)
    (hne : ∀ i ∈ A, z i ≠ v) (hA : N-N/n-ε*N ≤ (A.card : ℝ))
    (hY : ρ*n ≤ (Y.card : ℝ)) (hD : ∀ u ∈ Y, u ≠ w → D₀ u ⊆ F)
    (h : ∀ u ∈ Y, u ≠ w → N/20 ≤ ((D₀ u).card : ℝ))
    (hL : ∑ i ∈ A, ((F \ L i).card : ℝ) ≤ ε*N^2)
    (hε : N/n ≤ ε*N) (c : C) :
    (ρ/20-3*ε)*N^2 ≤ ((offers (spokes A z w Y) (menu L D₀ z c)).card : ℝ) := by
  have hsp := spokes_count G hv hz hne w hA hY
  have hs : spokes A z w Y ⊆ A := filter_subset _ _
  have hB : ((spokes A z w Y).card : ℝ) ≤ N := by
    apply le_trans _ (G.degree v)
    exact Nat.cast_le.mpr (card_le_card fun i hi => through_iff.mpr (hv i (hs hi)))
  have he : ∀ i ∈ spokes A z w Y, z i ≠ w ∧ z i ∈ Y :=
    fun _ hi => mem_erase.mp (mem_filter.mp hi).2
  have hu := supply_base (z := z) (D₀ := D₀)
    (fun i hi => hD _ (he i hi).2 (he i hi).1)
    (fun i hi => h _ (he i hi).2 (he i hi).1) hB hs hL c
  have hh : 1 ≤ ε*N := (one_le_div G.np).mpr G.size |>.trans hε
  have hp := G.Np
  linarith only [hu,mul_le_mul_of_nonneg_right hsp hp.le,mul_le_mul_of_nonneg_right hε hp.le,
    mul_le_mul_of_nonneg_right hh hp.le,mul_pos (show 0 < ε*N by linarith only [hh]) hp]

end
end ListEFL.Flow.Matrix
end FlowSupply

section FlowCrossings
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}
variable {D₀ : V → Finset C} {M₀ : I → Finset C} {B₀ : Finset V}
variable {L' : I → Finset C} {P₀ : Finset C} {B₁ : V → Finset C}

/-- The eligible entries at a crossing row with free colour c. The set A
consists of the graph rows at v originally listing c. The set F is the
reference list at v, P is the available list at the hole, and B u records
higher-row uses at u. -/
def crossEntries (L : I → Finset C) (A : Finset I) (z : I → V) (w : V)
    (Y : Finset V) (F P : Finset C) (B : V → Finset C) (c : C) :=
  offers (spokes A z w Y) (menu L (fun u => (P ∩ F) \ B u) z c)

/-- Local hypotheses on a crossing row. These involve no partial matching. -/
structure Crossing (H : I → Finset V) (W : I → C → ℝ) (L : I → Finset C)
    (n N κ ε : ℝ) (v w : V) (A : Finset I) (z : I → V) (Y : Finset V)
    (F P : Finset C) (B : V → Finset C) (c : C) : Prop where
  centre : v ∉ Y
  distinct : v ≠ w
  size : κ/4*n ≤ (Y.card : ℝ)
  slack : ∀ u ∈ Y, κ/4 ≤ 1-column H W u c
  space : ∀ a, κ/4 ≤ 1-column H W w a
  through_v : ∀ i ∈ A, v ∈ H i
  through_z : ∀ i ∈ A, z i ∈ H i
  diff : ∀ i ∈ A, z i ≠ v
  ends : ∀ i ∈ A, ∀ u ∈ H i, u = v ∨ u = z i
  many : N-N/n-ε*N ≤ (A.card : ℝ)
  overlap : ∑ i ∈ A, ((F \ L i).card : ℝ) ≤ ε*N^2
  choices : ∀ u ∈ Y, u ≠ w → N/20 ≤ (((P ∩ F) \ B u).card : ℝ)
  listed : ∀ i ∈ A, c ∈ L i
  free_v : c ∉ B v
  free_z : ∀ u ∈ Y, c ∉ B u
  free_P : Disjoint P (B v)
  positive : ∀ i ∈ A, ∀ a ∈ L i, a ∉ B v → a ∉ B (z i) → (4:ℝ)/5 ≤ W i a*N

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem in_cross {e : I × C} :
    e ∈ crossEntries L A z w Y F P₀ B₁ c ↔
    e.1 ∈ A ∧ z e.1 ≠ w ∧ z e.1 ∈ Y ∧ e.2 ≠ c ∧ e.2 ∈ P₀ ∧ e.2 ∈ F ∧
    e.2 ∉ B₁ (z e.1) ∧ e.2 ∈ L e.1 := by
  simp only [crossEntries,offer_iff,spokes,menu,mem_filter,mem_erase,mem_inter,mem_sdiff,and_assoc]

variable (h : Crossing H W L n N κ ε v w A z Y F P₀ B₁ c)
include h
theorem Crossing.supply (G : Geometry H r n N)
    (hε : N/n ≤ ε*N) (hB : B₀ ⊆ Y) (hY : ρ*n ≤ (B₀.card : ℝ)) :
    (ρ/20-3*ε)*N^2 ≤ ((crossEntries L A z w B₀ F P₀ B₁ c).card : ℝ) := by
  refine Matrix.supply G h.through_v h.through_z h.diff h.many hY ?_
    (fun u hu => h.choices u (hB hu)) h.overlap hε c
  exact fun _ _ _ _ ha => (mem_inter.mp (mem_sdiff.mp ha).1).2

theorem Crossing.enough (G : Geometry H r n N)
    (hε : N/n ≤ ε*N) (h₁ : 1500*ε ≤ κ^2) (h₂ : 1200*ε ≤ κ) :
    Candidates H W n N κ v w z c Y (crossEntries L A z w Y F P₀ B₁ c) := by
  refine ⟨h.centre,h.size,h.slack,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ he => h.through_v _ (in_cross.mp he).1
  · exact fun _ he => h.through_z _ (in_cross.mp he).1
  · intro e he hw
    have hu := in_cross.mp he
    exact (h.ends _ hu.1 _ hw).elim h.distinct.symm hu.2.1.symm
  · exact fun _ he => (in_cross.mp he).2.2.1
  · exact fun _ he => (in_cross.mp he).2.2.2.1
  · intro e he
    obtain ⟨ha,_,_,_,hp,_,hb,hl⟩ := in_cross.mp he
    exact h.positive _ ha _ hl (disjoint_left.mp h.free_P hp) hb
  · exact fun e _ => h.space e.2
  · apply le_trans _ (h.supply G hε Subset.rfl h.size)
    exact mul_le_mul_of_nonneg_right (by linarith only [h₂]) (sq_nonneg _)
  intro U hu hs
  unfold crossEntries
  rw [offers_towards hu]
  apply le_trans _ (h.supply G hε hu hs)
  exact mul_le_mul_of_nonneg_right (by linarith only [h₁]) (sq_nonneg _)

end
end ListEFL.Flow.Matrix
end FlowCrossings

section FlowSwitch
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}
variable {D₀ : V → Finset C} {M₀ : I → Finset C} {B₀ : Finset V}
variable {L' : I → Finset C} {P₀ : Finset C} {B₁ : V → Finset C}

/-- Simultaneous certificates for recolouring the given hole from a free
centre colour. Cardinalities are counts of rows, including parallel copies. -/
structure Switches (H : I → Finset V) (L : I → Finset C) (T E : Finset (I × C))
    (n N κ : ℝ) (v w : V) (z : I → V) (c : C) (Y : Finset V) (P : Finset C) : Prop where
  size : κ^3/100000*N ≤ (E.card : ℝ)
  row : Set.InjOn Prod.fst (E : Set (I × C))
  name : Set.InjOn Prod.snd (E : Set (I × C))
  receiver : ∀ u, ((slice E z u).card : ℝ) ≤ N/n
  witnesses : ∀ e ∈ E, e ∈ T ∧ H e.1 = {v,z e.1} ∧ z e.1 ∈ Y ∧ z e.1 ≠ w ∧
    c ∈ L e.1 ∧ e.2 ∈ P ∧ e.2 ≠ c ∧
    (¬∃ i, z e.1 ∈ H i ∧ (i,c) ∈ T) ∧ ¬∃ i, w ∈ H i ∧ (i,e.2) ∈ T

omit [Fintype V] [Fintype C] [Fintype I] in
theorem name_inj (ht : Repair.Matching (edge H) T) (hs : E ⊆ T)
    (hv : ∀ e ∈ E, v ∈ H e.1) : Set.InjOn Prod.snd (E : Set (I × C)) := by
  rintro ⟨i,a⟩ ha ⟨j,d⟩ hd h
  exact ht _ (hs ha) _ (hs hd) (.inr (v,a)) (occ.mpr ⟨hv _ ha,rfl⟩) (occ.mpr ⟨hv _ hd,h⟩)

omit [Fintype C] in
theorem receiver_bound (G : Geometry H r n N) (ht : Repair.Matching (edge H) T)
    (hs : E ⊆ T) (hv : ∀ e ∈ E, v ∈ H e.1) (hz : ∀ e ∈ E, z e.1 ∈ H e.1)
    (hd : ∀ e ∈ E, z e.1 ≠ v) (u : V) :
    ((slice E z u).card : ℝ) ≤ N/n := by
  by_cases he : u = v
  · subst u
    rw [show slice E z v = ∅ from filter_eq_empty_iff.mpr hd,card_empty,Nat.cast_zero]
    exact div_nonneg G.Np.le G.np.le
  apply le_trans _ (G.pair v u (Ne.symm he))
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨ha,rfl⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨through_iff.mpr (hv _ ha),through_iff.mpr (hz _ ha)⟩
  exact (unique ht).mono fun _ ha => hs (mem_filter.mp ha).1

theorem Crossing.switches (h : Crossing H W L n N κ ε v w A z Y F P₀ B₁ c)
    (G : Geometry H r n N) (ht : Repair.Matching (edge H) T)
    (he : κ^3/100000*N ≤
      ((helpers H T (crossEntries L A z w Y F P₀ B₁ c) z w c).card : ℝ)) :
    Switches H (fun i => L i \ (B₁ v ∪ B₁ (z i))) T
      (helpers H T (crossEntries L A z w Y F P₀ B₁ c) z w c) n N κ v w z c Y P₀ := by
  let E := helpers H T (crossEntries L A z w Y F P₀ B₁ c) z w c
  have hs : E ⊆ T := fun _ hx => (mem_filter.mp hx).2.1
  have ha : ∀ e ∈ E, e.1 ∈ A := fun _ hx => (in_cross.mp (mem_filter.mp hx).1).1
  have hv := fun e hx => h.through_v _ (ha e hx)
  have hz := fun e hx => h.through_z _ (ha e hx)
  refine ⟨he,(unique ht).mono hs,name_inj ht hs hv,
    receiver_bound G ht hs hv hz (fun e hx => h.diff _ (ha e hx)),?_⟩
  intro e hx
  obtain ⟨hc,ht',hz',hw⟩ := mem_filter.mp hx
  obtain ⟨ha,hd,hy,hne,hp,_⟩ := in_cross.mp hc
  refine ⟨ht',?_,hy,hd,mem_sdiff.mpr ⟨h.listed _ ha,?_⟩,hp,hne,hz',hw⟩
  · ext u
    rw [mem_insert,mem_singleton]
    exact ⟨h.ends _ ha u,fun hu => hu.elim (fun he => he.symm ▸ hv e hx)
      (fun he => he.symm ▸ hz e hx)⟩
  exact fun hu => (mem_union.mp hu).elim h.free_v (h.free_z _ hy)

end
end ListEFL.Flow.Matrix
end FlowSwitch

section FlowReroute
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}

omit [Fintype V] in
theorem Task.with_matching (h : Task H W n N d l P) :
    Task H W n N d l (fun T Z => Repair.Matching (edge H) T ∧
      (∀ e ∈ T, 0 < weight W e ∧ e.2 ∉ Z) ∧ P T Z) := by
  obtain ⟨F,G,h₁,h₂,hf,hg,hp⟩ := h
  exact ⟨F,G,h₁,h₂,hf,hg,fun T Z ht he ha hb => ⟨ht,he,hp T Z ht he ha hb⟩⟩

theorem test_crossings [Nontrivial V] (G : Geometry H r n N) (hr : Room H)
    (hl : 17 ≤ l) (hS : (S.card : ℝ) ≤ N^l)
    (hC : (Fintype.card C : ℝ) ≤ n*N) (hr' : 1 ≤ r) (hp : 0 < κ)
    (hW : ∀ i c, 0 ≤ W i c) (hd : 0 ≤ d) (h₀ : 30*d*r ≤ κ^2/80)
    (h₁ : 32*d*(2+r) ≤ κ^3/100000)
    (hε : N/n ≤ ε*N) (h₂ : 1500*ε ≤ κ^2) (h₃ : 1200*ε ≤ κ)
    (A : J → Finset I) (F P : J → Finset C) (B : V → Finset C)
    (hc : ∀ j ∈ S, Crossing H W L n N κ ε (a₀ j) (w₀ j) (A j) (b j) (Y₀ (c₀ j))
      (F j) (P j) B (c₀ j)) :
    Task H W n N d (l+1+1) (fun T _ => ∀ j ∈ S, ∃ E,
      Switches H (fun i => L i \ (B (a₀ j) ∪ B (b j i))) T E n N κ
        (a₀ j) (w₀ j) (b j) (c₀ j) (Y₀ (c₀ j)) (P j)) := by
  let E := fun j => crossEntries L (A j) (b j) (w₀ j) (Y₀ (c₀ j)) (F j) (P j) B (c₀ j)
  have hh := test_helpers (Y₀ := Y₀) (L₀ := E) (b := b) (a₀ := a₀) (w₀ := w₀)
    (c₀ := c₀) G hr hl hS hC hr' hp hW hd h₀ h₁
    (fun j hj => (hc j hj).enough G hε h₂ h₃)
  exact hh.with_matching.map (fun _ _ h j hj =>
    ⟨_,(hc j hj).switches G h.1 (h.2.2 j hj)⟩)

end
end ListEFL.Flow.Matrix
end FlowReroute

section FlowSpare
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}

def unused (H : I → Finset V) (T : Finset (I × C)) (A : Finset I) (v : V) (c : C) :=
  ¬∃ i ∈ A, v ∈ H i ∧ (i,c) ∈ T

def spare (H : I → Finset V) (T : Finset (I × C)) (A B : Finset I) (v w : V)
    (F : Finset C) := F.filter fun c => unused H T A v c ∧ unused H T B w c

omit [Fintype V]
omit [Fintype C] in
theorem spare_size (ht : Repair.Matching (edge H) T) (A B : Finset I) (v w : V)
    (F : Finset C) :
    ((spare H T A B v w F).card : ℝ) =
      ∑ c ∈ F, 1*(free H (Series.coeff T) A v c * free H (Series.coeff T) B w c) := by
  unfold spare
  rw [← sum_boole]
  refine sum_congr rfl fun c _ => ?_
  rw [free_matching ht,free_matching ht]
  unfold unused
  split_ifs <;> simp_all

theorem test_spare (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (v u : J → V) (hvu : ∀ j ∈ S, v j ≠ u j)
    (A B : J → Finset I) (F : J → Finset C)
    (hF : ∀ j ∈ S, ((F j).card : ℝ) ≤ N) (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hv : ∀ j ∈ S, ∀ c ∈ F j, ρ ≤ free H (weight W) (A j) (v j) c)
    (hu : ∀ j ∈ S, ∀ c ∈ F j, σ ≤ free H (weight W) (B j) (u j) c) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      ((F j).card : ℝ)*(ρ*σ)-64*d*N ≤ ((spare H T (A j) (B j) (v j) (u j) (F j)).card : ℝ)) := by
  have h := test_pairs (H := H) (d := d) W hn hN hl hS v u hvu A B F
    (fun _ _ => 1) hF (by simp)
  apply h.with_matching.map
  rintro T Z ⟨ht,_,hh⟩ j hj
  rw [spare_size ht]
  have ha := sum_le_sum (s := F j) fun c hc =>
    mul_le_mul (hv j hj c hc) (hu j hj c hc) hσ (hρ.trans (hv j hj c hc))
  rw [sum_const,nsmul_eq_mul] at ha
  have hb := (abs_le.mp (hh j hj)).1
  simp only [one_mul] at hb ⊢
  linarith only [ha,hb]

end
end ListEFL.Flow.Matrix
end FlowSpare

section FlowAvailability
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}

section
omit [Fintype V]
theorem test_internal (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (v u : J → V) (hvu : ∀ j ∈ S, v j ≠ u j)
    (A : Finset I) (F : J → Finset C)
    (hF : ∀ j ∈ S, ((F j).card : ℝ) ≤ N) (hκ : 0 < κ) (hd : 64*d ≤ κ^2/100)
    (hf : ∀ j ∈ S, 4*N/5 ≤ ((F j).card : ℝ))
    (hv : ∀ j ∈ S, ∀ c ∈ F j, κ/4 ≤ free H (weight W) A (v j) c)
    (hu : ∀ j ∈ S, ∀ c ∈ F j, κ/4 ≤ free H (weight W) A (u j) c) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      κ^2/25*N ≤ ((spare H T A A (v j) (u j) (F j)).card : ℝ)) := by
  have h := test_spare (d := d) W hn hN hl hS v u hvu (fun _ => A) (fun _ => A)
    F hF (by positivity) (by positivity) hv hu
  apply h.map
  intro T Z ht j hj
  apply le_trans _ (ht j hj)
  linarith only [mul_le_mul_of_nonneg_right (hf j hj) (sq_nonneg κ),
    mul_le_mul_of_nonneg_right hd (zero_le_one.trans (hn.trans hN))]

theorem test_exceptional (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (v u : J → V) (hvu : ∀ j ∈ S, v j ≠ u j)
    (F : J → Finset C)
    (hF : ∀ j ∈ S, ((F j).card : ℝ) ≤ N) (hκ : 0 < κ) (hd : 64*d ≤ κ/240)
    (hf : ∀ j ∈ S, N/12 ≤ ((F j).card : ℝ))
    (hu : ∀ j ∈ S, ∀ c ∈ F j, κ/4 ≤ 1-column H W (u j) c) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      κ/60*N ≤ (((F j).filter (unused H T univ (u j))).card : ℝ)) := by
  have h := test_spare (H := H) (d := d) W hn hN hl hS v u hvu (fun _ => ∅) (fun _ => univ)
    F hF (zero_le_one) (by positivity : 0 ≤ κ/4) (by simp [free_sum])
    (fun j hj c hc => by rw [free_all]; exact hu j hj c hc)
  apply h.map
  intro T Z ht j hj
  have ha := ht j hj
  have he : spare H T ∅ univ (v j) (u j) (F j) = (F j).filter (unused H T univ (u j)) := by
    ext a
    simp [spare,unused]
  rw [he] at ha
  linarith only [ha,mul_le_mul_of_nonneg_right (hf j hj) hκ.le,
    mul_le_mul_of_nonneg_right hd (zero_le_one.trans (hn.trans hN))]
end

theorem test_receivers [Nontrivial V] (G : Geometry H r n N)
    (hc : (Fintype.card C : ℝ) ≤ n*N) (hr : 1 ≤ r) (hl : 1 ≤ l)
    (hW : ∀ i c, 0 ≤ W i c) (Y : C → Finset V) (hd : 0 ≤ d)
    (hp : 0 < κ) (h₀ : 30*d*r ≤ κ^2/80) (F : Finset C)
    (hf : ∀ c ∈ F, κ/4*n ≤ ((Y c).card : ℝ))
    (hs : ∀ c ∈ F, ∀ u ∈ Y c, κ/4 ≤ 1-column H W u c) :
    Task H W n N d l (fun T _ => ∀ c ∈ F,
      κ^2/20*n ≤ ((vacant H T (Y c) c).card : ℝ)) := by
  apply (vacant_task G hc hr hl hW Y hd).map
  intro T Z ht c h
  have hh := (sum_le_sum (hs c h)).trans (ht c)
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (hf c h) hp.le,
    mul_le_mul_of_nonneg_right h₀ G.np.le]

end
end ListEFL.Flow.Matrix
end FlowAvailability

section FlowBudget
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}
variable {E : Finset (I × C)} {w : V} {z : I → V} {ρ σ : ℝ} {Y : Finset V}
variable {L₀ : J → Finset (I × C)} {a₀ w₀ : J → V} {b : J → I → V} {c₀ : J → C}
    {Y₀ : C → Finset V} {κ : ℝ}

def atVertex (H : I → Finset V) (T : Finset (I × C)) (v : V) :=
  (through H v ×ˢ univ) ∩ T

def taken (H : I → Finset V) (T : Finset (I × C)) (v : V) :=
  (atVertex H T v).image Prod.snd

omit [Fintype V]
@[simp] theorem atVertex_iff {e : I × C} : e ∈ atVertex H T v ↔ v ∈ H e.1 ∧ e ∈ T := by
  simp [atVertex]

@[simp] theorem taken_iff : c ∈ taken H T v ↔ ∃ i, v ∈ H i ∧ (i,c) ∈ T := by
  simp [taken]

theorem taken_count (ht : Repair.Matching (edge H) T) (v : V) :
    (through H v ∩ missed T).card + (taken H T v).card = (through H v).card := by
  have h : atVertex H T v ⊆ T := fun _ he => (atVertex_iff.mp he).2
  have hv := name_inj (v := v) ht h fun _ he => (atVertex_iff.mp he).1
  rw [taken,card_image_of_injOn hv]
  exact missed_count ht v

theorem unmet (ht : Repair.Matching (edge H) T) (v : V) (F P : Finset C) :
    ((P \ taken H T v).card : ℝ) ≤ (P.card : ℝ) - (through H v).card +
      (through H v ∩ missed T).card + (taken H T v \ F).card + (F \ P).card := by
  have hs : taken H T v \ P ⊆ (taken H T v \ F) ∪ (F \ P) := by
    intro a ha
    obtain ⟨he,hp⟩ := mem_sdiff.mp ha
    by_cases hf : a ∈ F
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hf,hp⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,hf⟩)
  have hh := (card_le_card hs).trans (card_union_le _ _)
  have h₀ := card_sdiff_add_card_inter P (taken H T v)
  have h₁ := card_sdiff_add_card_inter (taken H T v) P
  rw [inter_comm] at h₁
  have h₂ := taken_count ht v
  have hm : (P \ taken H T v).card + (through H v).card ≤ P.card +
      (through H v ∩ missed T).card + (taken H T v \ F).card + (F \ P).card := by omega
  have he := (Nat.cast_le (α := ℝ)).mpr hm
  push_cast at he
  linarith only [he]

theorem test_budget (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hS : (S.card : ℝ) ≤ N^l) (hr : Room H) (v : J → V) (B : J → I → Finset C)
    (hc : ∀ v, ((through H v).card : ℝ) ≤ N) (hb : ∀ i c, W i c ≤ K/N) :
    Task H W n N d l (fun T _ => ∀ j ∈ S,
      (((offers (through H (v j)) (B j) ∩ T).card : ℝ)) ≤
        (∑ i ∈ through H (v j), ((B j i).card : ℝ))*(K/N)+32*d*N) := by
  let R := fun j => offers (through H (v j)) (B j)
  have ht := test_counts (d := d) W hn hN hl hS hr R
    (fun j _ => ⟨_,filter_subset _ _,hc (v j)⟩)
  apply ht.map
  intro T Z hh j hj
  have hu := sum_le_sum (s := R j) fun e _ => hb e.1 e.2
  rw [sum_const,nsmul_eq_mul] at hu
  have ha := (abs_le.mp (hh j hj)).2
  unfold weight at ha
  unfold R at hu ha
  rw [count_offers] at hu
  linarith only [ha,hu]

end
end ListEFL.Flow.Matrix
end FlowBudget
