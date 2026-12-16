module

public import ListEFL.StarTransfers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowOutside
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
theorem outside_le (hs : ∀ e ∈ T, e.2 ∈ L e.1) (v : V) (F : Finset C) :
    (taken H T v \ F).card ≤ (offers (through H v) (fun i => L i \ F) ∩ T).card := by
  apply le_trans _ (card_image_le (f := (Prod.snd : I × C → C)))
  apply card_le_card
  intro a ha
  obtain ⟨he,hf⟩ := mem_sdiff.mp ha
  obtain ⟨i,hv,hi⟩ := taken_iff.mp he
  exact mem_image.mpr ⟨(i,a),mem_inter.mpr ⟨offer_iff.mpr
    ⟨through_iff.mpr hv,mem_sdiff.mpr ⟨hs _ hi,hf⟩⟩,hi⟩,rfl⟩

theorem test_outside (G : Geometry H r n N) (hr : Room H) (hl : 1 ≤ l)
    (hb : ∀ i c, W i c ≤ K/N) (hs : ∀ i c, 0 < W i c → c ∈ L i)
    (F : V → Finset C) :
    Task H W n N d l (fun T _ => ∀ v, ((taken H T v \ F v).card : ℝ) ≤
      (∑ i ∈ through H v, ((L i \ F v).card : ℝ))*(K/N)+32*d*N) := by
  have hn : 1 ≤ n := by linarith only [G.order]
  have hv : ((univ : Finset V).card : ℝ) ≤ N^l := by
    rw [card_univ]
    exact (G.vertices.trans G.size).trans (le_self_pow₀ (hn.trans G.size) (by omega : l ≠ 0))
  have ht := test_budget (d := d) W hn G.size hl hv hr id (fun v i => L i \ F v) G.degree hb
  apply ht.with_matching.map
  rintro T Z ⟨_,he,hh⟩ v
  have hx := outside_le (H := H) (T := T) (L := L)
    (fun e hi => hs _ _ (he _ hi).1) v (F v)
  exact (Nat.cast_le.mpr hx).trans (hh v (mem_univ _))

theorem test_unused (G : Geometry H r n N) (hr : Room H) (hl : 1 ≤ l)
    (hb : ∀ i c, W i c ≤ K/N) (hs : ∀ i c, 0 < W i c → c ∈ L i)
    (hrows : ∀ i, 1-d ≤ ∑ c, W i c) (hd : 0 ≤ d) (F P : V → Finset C) :
    Task H W n N d (l+1) (fun T _ => ∀ v,
      ((P v \ taken H T v).card : ℝ) ≤ ((P v).card : ℝ) - (through H v).card +
        (∑ i ∈ through H v, ((L i \ F v).card : ℝ))*(K/N) + (F v \ P v).card + 65*d*N) := by
  have hn : 1 ≤ n := by linarith only [G.order]
  have hv : (Fintype.card V : ℝ) ≤ N^l :=
    (G.vertices.trans G.size).trans (le_self_pow₀ (hn.trans G.size) (by omega : l ≠ 0))
  have ht := test_stars W hn G.size hl hr hv G.degree hrows hd
  have hu := test_outside (d := d) G hr hl hb hs F
  apply (ht.join hu G.order G.size).with_matching.map
  rintro T Z ⟨ht,_,hh,hu⟩ v
  linarith only [unmet ht v (F v) (P v),hh v,hu v]

end
end ListEFL.Flow.Matrix
end FlowOutside

section FlowClash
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

omit [Fintype C] [DecidableEq C] in
theorem other_charge (G : Geometry H r n N) (f : V → ℝ) (hf : ∀ u, 0 ≤ f u)
    (hz : ∀ i ∈ through H v, z i ∈ H i) (hne : ∀ i ∈ through H v, z i ≠ v) :
    (∑ i ∈ through H v, f (z i)) ≤ (∑ u, f u)*(N/n) := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := z) (fun _ _ => mem_univ _) (fun i => f (z i)),
    sum_mul]
  apply sum_le_sum
  intro u _
  have hu : (((through H v).filter fun i => z i = u).card : ℝ) ≤ N/n := by
    by_cases he : v = u
    · subst u
      rw [filter_eq_empty_iff.mpr hne,card_empty,Nat.cast_zero]
      exact div_nonneg G.Np.le G.np.le
    apply le_trans _ (G.pair v u he)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨ha,rfl⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨ha,through_iff.mpr (hz i ha)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (hf u))
  apply le_of_eq
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2

theorem occupied_total (G : Geometry H r n N) (T : Finset (I × C)) :
    (∑ v, ((taken H T v).card : ℝ)) ≤ (T.card : ℝ)*r := by
  apply le_trans (b := ∑ v, ∑ e ∈ T, if v ∈ H e.1 then (1:ℝ) else 0)
  · refine sum_le_sum fun v _ => ?_
    rw [sum_boole]
    have he : atVertex H T v = T.filter fun e => v ∈ H e.1 := by
      ext e
      simp only [atVertex_iff,mem_filter,and_comm]
    rw [← he]
    exact Nat.cast_le.mpr card_image_le
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun e _ => ?_
  rw [sum_boole,show (univ.filter fun v => v ∈ H e.1) = H e.1 by ext; simp]
  exact G.rank _

theorem test_conflicts (G : Geometry H r n N) (hr : Room H) (hl : 1 ≤ l)
    (hb : ∀ i c, W i c ≤ K/N) (hk : 0 ≤ K)
    (z : V → I → V) (hz : ∀ v, ∀ i ∈ through H v, z v i ∈ H i)
    (hne : ∀ v, ∀ i ∈ through H v, z v i ≠ v) (M : Finset (I × C)) :
    Task H W n N d l (fun T _ => ∀ v,
      (((offers (through H v) (fun i => taken H M (z v i)) ∩ T).card : ℝ)) ≤
        (M.card : ℝ)*r*K/n+32*d*N) := by
  have hn : 1 ≤ n := by linarith only [G.order]
  have hv : ((univ : Finset V).card : ℝ) ≤ N^l := by
    rw [card_univ]
    exact (G.vertices.trans G.size).trans (le_self_pow₀ (hn.trans G.size) (by omega : l ≠ 0))
  have ht := test_budget (d := d) W hn G.size hl hv hr id (fun v i => taken H M (z v i))
    G.degree hb
  apply ht.map
  intro T Z hh v
  apply le_trans (hh v (mem_univ _))
  apply add_le_add_left
  have hx := other_charge G (fun u => ((taken H M u).card : ℝ)) (fun _ => Nat.cast_nonneg _)
    (hz v) (hne v)
  have ha := hx.trans (mul_le_mul_of_nonneg_right (occupied_total G M) (div_nonneg G.Np.le G.np.le))
  apply le_trans (mul_le_mul_of_nonneg_right ha (div_nonneg hk G.Np.le))
  have := G.Np
  have := G.np
  exact le_of_eq (by field_simp)

end
end ListEFL.Flow.Matrix
end FlowClash

section FlowReweight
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}

/-- Ordered endpoints for each index of the graph to be coloured later. -/
structure Ends (D : X → Finset V) where
  left : X → V
  right : X → V
  diff : ∀ i, left i ≠ right i
  shape : ∀ i, D i = {left i,right i}

def Ends.other (A : Ends D₀) (v : V) (i : X) :=
  if A.left i = v then A.right i else A.left i

omit [Fintype V] [Fintype X] [DecidableEq X] in
theorem Ends.swap (A : Ends D₀) (hv : v ∈ D₀ x₀) :
    (A.left x₀ = v ∧ A.right x₀ = A.other v x₀) ∨
    (A.left x₀ = A.other v x₀ ∧ A.right x₀ = v) := by
  rw [A.shape,mem_insert,mem_singleton] at hv
  unfold other
  split
  · exact Or.inl ⟨by assumption,rfl⟩
  rename_i he
  exact Or.inr ⟨rfl,(hv.resolve_left (Ne.symm he)).symm⟩

omit [Fintype V] [Fintype X] [DecidableEq X] in
theorem Ends.both (A : Ends D₀) (hv : v ∈ D₀ x₀) :
    A.other v x₀ ∈ D₀ x₀ ∧ v ≠ A.other v x₀ := by
  have hx := A.diff x₀
  have he := A.swap hv
  rw [A.shape,mem_insert,mem_singleton]
  rcases he with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ha,hb] at hx
    exact ⟨Or.inr hb.symm,hx⟩
  rw [ha,hb] at hx
  exact ⟨Or.inl ha.symm,hx.symm⟩

def margin (H : I → Finset V) (W : I → C → ℝ) (v : V) (c : C) := 1-column H W v c
def indicator (H : I → Finset V) (T : Finset (I × C)) (v : V) (c : C) :=
  free H (Series.coeff T) univ v c
def price (f : V → C → ℝ) (v u : V) (c : C) (a : ℝ) := a/(f v c * f u c)
def payment (f g : V → C → ℝ) (v u : V) (c : C) (a : ℝ) :=
  price f v u c a * (g v c * g u c)
def adjust (Z : Finset C) (f g : V → C → ℝ) (v u : V) (c : C) (a : ℝ) :=
  if c ∈ Z then a else payment f g v u c a
def transfer (A : Ends D₀) (p : X → C → ℝ) (H : I → Finset V) (W : I → C → ℝ)
    (T : Finset (I × C)) (Z : Finset C) (i : X) (c : C) :=
  adjust Z (margin H W) (indicator H T) (A.left i) (A.right i) c (p i c)

structure Input (D : X → Finset V) (L : X → Finset C) (p : X → C → ℝ)
    (f : V → C → ℝ) (m K N : ℝ) : Prop where
  gap : ∀ i, ∀ v ∈ D i, ∀ c, m ≤ f v c
  upper : ∀ i, ∀ v ∈ D i, ∀ c, f v c ≤ 1
  nonneg : ∀ i c, 0 ≤ p i c
  bound : ∀ i c, p i c ≤ (K/N)*m^2
  support : ∀ i c, c ∉ L i → p i c = 0
  lists : ∀ i, ((L i).card : ℝ) ≤ N

end
end ListEFL.Flow.Matrix
end FlowReweight

section FlowPrices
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}
variable {A₀ : Ends D₀} {g : V → C → ℝ}

omit [Fintype X] [Fintype V] [DecidableEq X]

theorem Ends.at_left (A : Ends D₀) (i : X) : A.left i ∈ D₀ i := by rw [A.shape]; simp
theorem Ends.at_right (A : Ends D₀) (i : X) : A.right i ∈ D₀ i := by rw [A.shape]; simp

omit [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem Input.cost (h : Input D₀ L₀ p f m K N) (hm : 0 < m) (hk : 0 ≤ K/N)
    (hv : v ∈ D₀ x₀) (hu : u ∈ D₀ x₀) (c : C) :
    p x₀ c ≤ price f v u c (p x₀ c) ∧ price f v u c (p x₀ c) ≤ K/N := by
  have ha := h.gap _ _ hv c
  have hb := h.gap _ _ hu c
  have hp := hm.trans_le ha
  have hq := hm.trans_le hb
  have hs := mul_pos hp hq
  refine ⟨(le_div_iff₀ hs).mpr ?_,(div_le_iff₀ hs).mpr ?_⟩
  · apply mul_le_of_le_one_right (h.nonneg _ _)
    exact (mul_le_of_le_one_right hp.le (h.upper _ _ hu c)).trans (h.upper _ _ hv c)
  apply le_trans (h.bound x₀ c)
  rw [sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ha hb hm.le hp.le) hk

omit [Fintype C] in
theorem indicator_iff (ht : Repair.Matching (edge H) T) (v : V) (c : C) :
    indicator H T v c = if ∃ i, v ∈ H i ∧ (i,c) ∈ T then 0 else 1 := by
  simp only [indicator,free_matching ht, mem_univ,true_and]

omit [Fintype C] in
theorem indicator_range (ht : Repair.Matching (edge H) T) (v : V) (c : C) :
    0 ≤ indicator H T v c ∧ indicator H T v c ≤ 1 := by
  rw [indicator_iff ht]
  split <;> norm_num

omit [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem Input.charge (h : Input D₀ L₀ p f m K N) (hm : 0 < m) (hk : 0 ≤ K/N)
    (hv : v ∈ D₀ x₀) (hu : u ∈ D₀ x₀) (c : C) (hg : ∀ v c, 0 ≤ g v c ∧ g v c ≤ 1) :
    0 ≤ payment f g v u c (p x₀ c) ∧ payment f g v u c (p x₀ c) ≤ K/N := by
  obtain ⟨ha,hb⟩ := h.cost hm hk hv hu c
  have hp := (h.nonneg _ _).trans ha
  have hh := (mul_le_of_le_one_right (hg v c).1 (hg u c).2).trans (hg v c).2
  exact ⟨mul_nonneg hp (mul_nonneg (hg v c).1 (hg u c).1),
    (mul_le_of_le_one_right hp hh).trans hb⟩

omit [Fintype C] [DecidableEq V] in
theorem Input.adjusted (h : Input D₀ L₀ p f m K N) (hm : 0 < m) (hk : 0 ≤ K/N)
    (hv : v ∈ D₀ x₀) (hu : u ∈ D₀ x₀) (c : C) (hg : ∀ v c, 0 ≤ g v c ∧ g v c ≤ 1)
    (Z : Finset C) :
    0 ≤ adjust Z f g v u c (p x₀ c) ∧ adjust Z f g v u c (p x₀ c) ≤ K/N := by
  unfold adjust
  split
  · have ha := h.cost hm hk hv hu c
    exact ⟨h.nonneg _ _,ha.1.trans ha.2⟩
  exact h.charge hm hk hv hu c hg

end
end ListEFL.Flow.Matrix
end FlowPrices

section FlowRowTest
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}

omit [Fintype V] [DecidableEq X]
theorem weighted_pairs (W : I → C → ℝ) (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hX : (Fintype.card X : ℝ) ≤ N^l) (A : Ends D₀) (L : X → Finset C)
    (hL : ∀ i, ((L i).card : ℝ) ≤ N) (hq : 0 < q)
    (h : ∀ i c, 0 ≤ p i c ∧ p i c ≤ q) :
    Task H W n N d l (fun T _ => ∀ i,
      |(∑ c ∈ L i, p i c * (indicator H T (A.left i) c * indicator H T (A.right i) c)) -
        ∑ c ∈ L i, p i c * (margin H W (A.left i) c * margin H W (A.right i) c)| ≤
        64*d*N*q) := by
  have hh : ∀ i ∈ univ, ∀ c ∈ L i, |p i c / q| ≤ 1 := by
    intro i _ c _
    rw [abs_of_nonneg (div_nonneg (h i c).1 hq.le)]
    exact (div_le_one hq).mpr (h i c).2
  have ht := test_pairs (H := H) (d := d) W hn hN hl
    (S := univ) (by simpa using hX) A.left A.right (fun i _ => A.diff i)
    (fun _ => univ) (fun _ => univ) L (fun i c => p i c / q) (fun i _ => hL i) hh
  apply ht.map
  intro T Z he i
  have hx := mul_le_mul_of_nonneg_right (he i (mem_univ _)) hq.le
  rw [← abs_of_pos hq,← abs_mul,sub_mul,sum_mul,sum_mul] at hx
  have hf : ∀ a b : ℝ, a/q*b*q = a*b := fun a b => by field_simp
  simp only [hf,free_all,abs_of_pos hq] at hx
  exact hx

theorem test_payment (A : Ends D₀)
    (h : Input D₀ L₀ p (margin H W) m K N) (hm : 0 < m) (hk : 0 < K)
    (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l) (hX : (Fintype.card X : ℝ) ≤ N^l) :
    Task H W n N d l (fun T _ => ∀ i,
      |(∑ c ∈ L₀ i, payment (margin H W) (indicator H T) (A.left i) (A.right i) c (p i c)) -
        ∑ c ∈ L₀ i, p i c| ≤ 64*d*K) := by
  have hp : 0 < N := lt_of_lt_of_le zero_lt_one (hn.trans hN)
  have hq := div_pos hk hp
  let P := fun i c => price (margin H W) (A.left i) (A.right i) c (p i c)
  have hc : ∀ i c, 0 ≤ P i c ∧ P i c ≤ K/N := by
    intro i c
    have h₀ := h.cost hm hq.le (A.at_left i) (A.at_right i) c
    exact ⟨(h.nonneg i c).trans h₀.1,h₀.2⟩
  apply (weighted_pairs (H := H) (d := d) W hn hN hl hX A L₀ h.lists hq hc).map
  intro T Z he i
  have hf : ∀ c, P i c * (margin H W (A.left i) c * margin H W (A.right i) c) = p i c := by
    intro c
    have ha := hm.trans_le (h.gap i _ (A.at_left i) c)
    have hb := hm.trans_le (h.gap i _ (A.at_right i) c)
    exact div_mul_cancel₀ _ (mul_pos ha hb).ne'
  have ha := he i
  simp only [hf] at ha
  exact ha.trans_eq (by field_simp)

end
end ListEFL.Flow.Matrix
end FlowRowTest

section FlowRowMass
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}

omit [Fintype C] in
theorem sum_change {p q : C → ℝ} (F Z : Finset C) (hK : 0 ≤ K)
    (he : ∀ c ∈ F, c ∉ Z → p c = q c) (hc : ∀ c ∈ F, |p c - q c| ≤ K) :
    |(∑ c ∈ F, p c) - ∑ c ∈ F, q c| ≤ (Z.card : ℝ)*K := by
  rw [← sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have ha := sum_le_sum (s := F) (f := fun c => |p c - q c|)
    (g := fun c => if c ∈ Z then K else 0) (by
      intro c h
      split
      · exact hc c h
      · rename_i hn
        rw [he c h hn,sub_self,abs_zero])
  rw [← sum_filter,sum_const,nsmul_eq_mul] at ha
  exact ha.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card fun _ hx => (mem_filter.mp hx).2)) hK)

omit [Fintype V] [DecidableEq X] [Fintype X] [Fintype C] in
theorem transfer_zero (A : Ends D₀) (h : p x₀ c = 0) :
    transfer A p H W T Z x₀ c = 0 := by
  simp [transfer,adjust,payment,price,h]

omit [Fintype V] [DecidableEq X]
theorem test_transfer_rows (A : Ends D₀)
    (h : Input D₀ L₀ p (margin H W) m K N) (hm : 0 < m) (hk : 0 < K)
    (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l) (hX : (Fintype.card X : ℝ) ≤ N^l) :
    Task H W n N d l (fun T Z => ∀ i,
      |(∑ c, transfer A p H W T Z i c) - ∑ c, p i c| ≤ 64*d*K+(Z.card : ℝ)*(K/N)) := by
  have hp : 0 < N := lt_of_lt_of_le zero_lt_one (hn.trans hN)
  have hq := div_pos hk hp
  apply (test_payment (d := d) A h hm hk hn hN hl hX).with_matching.map
  rintro T Z ⟨ht,_,he⟩ i
  have hh := sum_change (p := transfer A p H W T Z i)
    (q := fun c => payment (margin H W) (indicator H T) (A.left i) (A.right i) c (p i c))
    (L₀ i) Z hq.le (fun c _ hc => ite_eq_right hc) (by
      intro c _
      have ha := h.adjusted hm hq.le (A.at_left i) (A.at_right i) c (indicator_range ht) Z
      have hb := h.charge hm hq.le (A.at_left i) (A.at_right i) c (indicator_range ht)
      unfold transfer
      exact abs_le.mpr ⟨by linarith only [ha.1,hb.2],by linarith only [ha.2,hb.1]⟩)
  have ha := sum_subset (f := transfer A p H W T Z i) (subset_univ (L₀ i))
    (fun c _ hc => transfer_zero A (h.support i c hc))
  have hb := sum_subset (f := p i) (subset_univ (L₀ i)) (fun c _ hc => h.support i c hc)
  rw [← ha,← hb]
  have hu := he i
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp hh).1,(abs_le.mp hu).1],
    by linarith only [(abs_le.mp hh).2,(abs_le.mp hu).2]⟩

end
end ListEFL.Flow.Matrix
end FlowRowMass

section FlowBundle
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}
variable {t : ℝ} {z₀ : X → V} {a₁ : X → ℝ}

/-- Collect the coefficients of all rows pointing to one vertex. -/
def groupCost (s : Finset X) (z : X → V) (a : X → ℝ) (u : V) :=
  ∑ i ∈ s with z i = u, a i

omit [Fintype X] [DecidableEq X] in
theorem sum_group (s : Finset X) (z : X → V) (a : X → ℝ) (f : V → ℝ) :
    (∑ u, groupCost s z a u * f u) = ∑ i ∈ s, a i * f (z i) := by
  rw [← sum_fiberwise_of_maps_to (t := univ) (g := z) (fun _ _ => mem_univ _)
    (fun i => a i * f (z i))]
  refine sum_congr rfl fun u _ => ?_
  rw [groupCost,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

omit [Fintype X] [DecidableEq X] [Fintype V] in
theorem group_bound (ht : ∀ u, ((s₀.filter fun i => z₀ i = u).card : ℝ) ≤ t)
    (ha : ∀ i ∈ s₀, |a₁ i| ≤ q) (hq : 0 ≤ q) (u : V) :
    |groupCost s₀ z₀ a₁ u| ≤ t*q := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply le_trans (sum_le_sum fun i hi => ha i (mem_filter.mp hi).1)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (ht u) hq

omit [Fintype V] in
theorem Ends.multiplicity (A : Ends D₀) (ht : 0 ≤ t)
    (hp : ∀ u v, u ≠ v → ((through D₀ u ∩ through D₀ v).card : ℝ) ≤ t)
    (hs : s₀ ⊆ through D₀ v) (u : V) :
    ((s₀.filter fun i => A.other v i = u).card : ℝ) ≤ t := by
  have hh := fun i hi => A.both (through_iff.mp (hs (show i ∈ s₀ from hi)))
  by_cases h : v = u
  · subst u
    rw [filter_eq_empty_iff.mpr (fun i hi => (hh i hi).2.symm),card_empty,Nat.cast_zero]
    exact ht
  apply le_trans _ (hp v u h)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨ha,rfl⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨hs ha,through_iff.mpr (hh i ha).1⟩

end
end ListEFL.Flow.Matrix
end FlowBundle

section FlowGroupTest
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}
variable {t : ℝ} {z₀ : X → V} {a₁ : X → ℝ}

omit [Fintype X] [DecidableEq X]
theorem test_group [Nontrivial V] (G : Geometry H r n N) (hr : 1 ≤ r)
    (W : I → C → ℝ) (hS : (S.card : ℝ) ≤ N*n^l)
    (c : J → C) (B : J → Finset X) (z : J → X → V) (a : J → X → ℝ)
    (ht : ∀ j ∈ S, ∀ u, (((B j).filter fun i => z j i = u).card : ℝ) ≤ t)
    (ha : ∀ j ∈ S, ∀ i ∈ B j, |a j i| ≤ q) (ht' : 0 < t) (hq : 0 < q) :
    Task H W n N d l (fun T Z => ∀ j ∈ S, c j ∉ Z →
      |(∑ i ∈ B j, a j i * indicator H T (z j i) (c j)) -
        ∑ i ∈ B j, a j i * margin H W (z j i) (c j)| ≤ 30*d*r*n*(t*q)) := by
  let g := fun j => groupCost (B j) (z j) (a j)
  have hp := mul_pos ht' hq
  have hh : ∀ j ∈ S, ∀ u, |g j u/(t*q)| ≤ 1 := by
    intro j hj u
    rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr (group_bound (ht j hj) (ha j hj) hq.le u)
  have hs := test_names (H := H) (d := d) W G.Np.le hS hr G.vertices G.rank
    (fun _ => univ) c (fun j u => g j u/(t*q)) hh
  apply hs.map
  intro T Z he j hj hc
  have hu := mul_le_mul_of_nonneg_right (he j hj hc) hp.le
  rw [← abs_of_pos hp,← abs_mul,sub_mul,sum_mul,sum_mul] at hu
  have hf : ∀ a b : ℝ, a/(t*q)*b*(t*q) = a*b := fun a b => by field_simp
  simp only [abs_of_pos hp,hf,g,free_all] at hu
  rw [← sum_group _ _ _ (fun u => indicator H T u (c j)),
    ← sum_group _ _ _ (fun u => margin H W u (c j))]
  exact hu

end
end ListEFL.Flow.Matrix
end FlowGroupTest

section FlowCharge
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}

def chargeAt (A : Ends D₀) (p : X → C → ℝ) (f : V → C → ℝ) (v : V) (c : C) (i : X) :=
  price f v (A.other v i) c (p i c)

omit [Fintype X] [DecidableEq X] [Fintype V] [Fintype C]
theorem transfer_at (A : Ends D₀) (hv : v ∈ D₀ x₀) (hc : c ∉ Z) :
    transfer A p H W T Z x₀ c =
      chargeAt A p (margin H W) v c x₀ *
      (indicator H T v c * indicator H T (A.other v x₀) c) := by
  rw [transfer,adjust,ite_eq_right hc,payment,chargeAt]
  obtain ⟨ha,hb⟩|⟨ha,hb⟩ := A.swap hv
  · rw [ha,hb]
  rw [ha,hb,price,price,mul_comm (margin H W (A.other v x₀) c),
    mul_comm (indicator H T (A.other v x₀) c)]

omit [DecidableEq C] in
theorem Input.chargeAt_bounds (A : Ends D₀)
    (h : Input D₀ L₀ p f m K N) (hm : 0 < m) (hk : 0 ≤ K/N)
    (hv : v ∈ D₀ x₀) (c : C) :
    0 ≤ chargeAt A p f v c x₀ ∧ chargeAt A p f v c x₀ ≤ K/N := by
  have ha := h.cost hm hk hv (A.both hv).1 c
  exact ⟨(h.nonneg _ _).trans ha.1,ha.2⟩

omit [DecidableEq C] in
theorem Input.restore (A : Ends D₀) (h : Input D₀ L₀ p f m K N)
    (hm : 0 < m) (hv : v ∈ D₀ x₀) (c : C) :
    f v c * (chargeAt A p f v c x₀ * f (A.other v x₀) c) = p x₀ c := by
  have ha := hm.trans_le (h.gap _ _ hv c)
  have hb := hm.trans_le (h.gap _ _ (A.both hv).1 c)
  unfold chargeAt price
  field_simp

theorem Input.active_bound (A : Ends D₀)
    (h : Input D₀ L₀ p (margin H W) m K N) (hm : 0 < m) (hk : 0 ≤ K/N)
    (ht : Repair.Matching (edge H) T) (hc : c ∉ Z) (hv : v ∈ D₀ x₀) :
    transfer A p H W T Z x₀ c ≤
      chargeAt A p (margin H W) v c x₀ * indicator H T (A.other v x₀) c := by
  rw [transfer_at A hv hc]
  apply mul_le_mul_of_nonneg_left _ (h.chargeAt_bounds A hm hk hv c).1
  exact mul_le_of_le_one_left (indicator_range ht _ _).1 (indicator_range ht _ _).2

end
end ListEFL.Flow.Matrix
end FlowCharge

section FlowOneEnd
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}

omit [Fintype V] [Fintype C] [Fintype X] [DecidableEq X]
theorem Input.one_end (A : Ends D₀) (h : Input D₀ L₀ p (margin H W) m K N)
    (hm : 0 < m) (hk : 0 ≤ K/N) (ht : Repair.Matching (edge H) T)
    (hs : ∀ i ∈ s₀, v ∈ D₀ i) (hε : 0 ≤ ε)
    (hc : c ∉ Z →
      |(∑ i ∈ s₀, chargeAt A p (margin H W) v c i * indicator H T (A.other v i) c) -
        ∑ i ∈ s₀, chargeAt A p (margin H W) v c i * margin H W (A.other v i) c| ≤ ε) :
    margin H W v c * (∑ i ∈ s₀, transfer A p H W T Z i c) ≤ (∑ i ∈ s₀, p i c) + ε := by
  by_cases hz : c ∈ Z
  · rw [mul_sum]
    apply le_trans _ (le_add_of_nonneg_right hε)
    refine sum_le_sum fun i hi => ?_
    rw [transfer,adjust,ite_eq_left hz]
    exact mul_le_of_le_one_left (h.nonneg i c) (h.upper _ _ (hs i hi) c)
  obtain h₀|⟨j,hj⟩ := s₀.eq_empty_or_nonempty
  · simp [h₀,hε]
  have hv := (hm.trans_le (h.gap j v (hs j hj) c)).le
  have hu := sum_le_sum (s := s₀) fun i hi => h.active_bound A hm hk ht hz (hs i hi)
  have he := mul_le_mul_of_nonneg_left
    (hu.trans (sub_le_iff_le_add'.mp (abs_le.mp (hc hz)).2)) hv
  apply le_trans he
  rw [mul_add,mul_sum]
  apply add_le_add
  · exact le_of_eq (sum_congr rfl fun i hi => h.restore A hm (hs i hi) c)
  exact mul_le_of_le_one_left hε (h.upper _ _ (hs _ hj) c)

theorem Input.free_support (A : Ends D₀)
    (h : Input D₀ L₀ p (margin H W) m K N) (hm : 0 < m) (hk : 0 ≤ K/N)
    (ht : Repair.Matching (edge H) T) (he : ∀ e ∈ T, e.2 ∉ Z)
    (h₀ : 0 < transfer A p H W T Z x₀ c) :
    c ∈ L₀ x₀ ∧ (∀ v ∈ D₀ x₀, ¬∃ i, v ∈ H i ∧ (i,c) ∈ T) ∧
      p x₀ c ≤ transfer A p H W T Z x₀ c := by
  have hx : c ∈ L₀ x₀ := by
    by_contra hh
    exact h₀.ne' (transfer_zero A (h.support x₀ c hh))
  refine ⟨hx,?_⟩
  by_cases hz : c ∈ Z
  · rw [transfer,adjust,ite_eq_left hz]
    exact ⟨fun _ _ ⟨i,_,hi⟩ => he _ hi hz,le_rfl⟩
  have hu : ∀ v ∈ D₀ x₀, ¬∃ i, v ∈ H i ∧ (i,c) ∈ T := by
    rintro u hv hh
    rw [transfer_at A hv hz,indicator_iff ht,ite_eq_left hh,zero_mul,mul_zero] at h₀
    exact lt_irrefl _ h₀
  refine ⟨hu,?_⟩
  rw [transfer,adjust,ite_eq_right hz,payment,indicator_iff ht,indicator_iff ht,
    ite_eq_right (hu _ (A.at_left x₀)),ite_eq_right (hu _ (A.at_right x₀)),one_mul,mul_one]
  exact (h.cost hm hk (A.at_left x₀) (A.at_right x₀) c).1

end
end ListEFL.Flow.Matrix
end FlowOneEnd

section FlowColumns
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}

theorem test_columns [Nontrivial V] (G : Geometry H r n N) (hr : 1 ≤ r)
    (hC : (Fintype.card C : ℝ) ≤ n*N) (hl : 2 ≤ l)
    (A : Ends D₀) (h : Input D₀ L₀ p (margin H W) m K N) (hm : 0 < m) (hk : 0 < K)
    (hd : 0 ≤ d)
    (hp : ∀ u v, u ≠ v → ((through D₀ u ∩ through D₀ v).card : ℝ) ≤ N/n)
    (B : V → Finset X) (hs : ∀ v, B v ⊆ through D₀ v) :
    Task H W n N d l (fun T Z => ∀ v c,
      margin H W v c * (∑ i ∈ B v, transfer A p H W T Z i c) ≤
        (∑ i ∈ B v, p i c) + 30*d*r*K) := by
  have hn : 1 ≤ n := by linarith only [G.order]
  have ht := div_pos G.Np G.np
  have hq := div_pos hk G.Np
  have hS : ((univ : Finset (V × C)).card : ℝ) ≤ N*n^l := by
    rw [card_univ,Fintype.card_prod,Nat.cast_mul]
    apply le_trans (mul_le_mul G.vertices hC (Nat.cast_nonneg _) G.np.le)
    rw [show n*(n*N) = N*n^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hl) G.Np.le
  let a := fun j : V × C => chargeAt A p (margin H W) j.1 j.2
  have ha : ∀ j ∈ (univ : Finset (V × C)), ∀ i ∈ B j.1, |a j i| ≤ K/N := by
    intro j _ i hi
    have hh := h.chargeAt_bounds A hm hq.le (through_iff.mp (hs _ hi)) j.2
    exact (abs_of_nonneg hh.1).trans_le hh.2
  have hu := test_group (d := d) G hr W hS Prod.snd (fun j => B j.1) (fun j => A.other j.1) a
    (fun j _ => A.multiplicity ht.le hp (hs j.1)) ha ht hq
  apply hu.with_matching.map
  rintro T Z ⟨ht,_,hh⟩ v c
  have hr₀ := zero_le_one.trans hr
  refine h.one_end A hm hq.le ht (fun i hi => through_iff.mp (hs v hi)) (by positivity) ?_
  intro hc
  have hm := hh (v,c) (mem_univ _) hc
  have hn' := G.np
  have hN := G.Np
  exact hm.trans_eq (by field_simp)

end
end ListEFL.Flow.Matrix
end FlowColumns

section FlowTransfer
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}

/-- Estimates valid before further edits of the matching. -/
structure Shift (D : X → Finset V) (L : X → Finset C) (p U : X → C → ℝ)
    (f : V → C → ℝ) (B : V → Finset X) (used : V → Finset C)
    (K N δ ε : ℝ) : Prop where
  nonneg : ∀ i c, 0 ≤ U i c
  bound : ∀ i c, U i c ≤ K/N
  listed : ∀ i c, 0 < U i c → c ∈ L i ∧ ∀ v ∈ D i, c ∉ used v
  available : ∀ i c, (∀ v ∈ D i, c ∉ used v) → p i c ≤ U i c
  mass : ∀ i, |(∑ c, U i c) - ∑ c, p i c| ≤ δ
  loads : ∀ v c, f v c * column D U v c ≤ column D p v c + ε
  partial_loads : ∀ v c, f v c * (∑ i ∈ B v, U i c) ≤ (∑ i ∈ B v, p i c) + ε

omit [Fintype X] [DecidableEq X] [Fintype V] in
theorem Input.available (A : Ends D₀) (h : Input D₀ L₀ p (margin H W) m K N)
    (hm : 0 < m) (hk : 0 ≤ K/N) (ht : Repair.Matching (edge H) T)
    (ha : ∀ v ∈ D₀ x₀, c ∉ taken H T v) :
    p x₀ c ≤ transfer A p H W T Z x₀ c := by
  have he : ∀ v ∈ D₀ x₀, indicator H T v c = 1 := by
    intro v hv
    rw [indicator_iff ht,ite_eq_right (fun hh => ha _ hv (taken_iff.mpr hh))]
  rw [transfer,adjust]
  split
  · exact le_rfl
  rw [payment,he _ (A.at_left _),he _ (A.at_right _),one_mul,mul_one]
  exact (h.cost hm hk (A.at_left _) (A.at_right _) _).1

theorem test_transfer [Nontrivial V] (G : Geometry H r n N) (hr : 1 ≤ r)
    (hC : (Fintype.card C : ℝ) ≤ n*N) (hl : 2 ≤ l)
    (A : Ends D₀) (h : Input D₀ L₀ p (margin H W) m K N) (hm : 0 < m) (hk : 0 < K)
    (hd : 0 ≤ d)
    (hX : (Fintype.card X : ℝ) ≤ N^l)
    (hp : ∀ u v, u ≠ v → ((through D₀ u ∩ through D₀ v).card : ℝ) ≤ N/n)
    (B : V → Finset X) (hs : ∀ v, B v ⊆ through D₀ v) :
    Task H W n N d (l+1+1) (fun T Z => Shift D₀ L₀ p (transfer A p H W T Z)
      (margin H W) B (taken H T) K N (64*d*K+(Z.card : ℝ)*(K/N)) (30*d*r*K)) := by
  have hn : 1 ≤ n := by linarith only [G.order]
  have hq := div_nonneg hk.le G.Np.le
  have ht := test_transfer_rows (d := d) A h hm hk hn G.size (by omega : 1 ≤ l) hX
  have hu := test_columns G hr hC hl A h hm hk hd hp (through D₀) (fun _ => Subset.rfl)
  have hv := test_columns G hr hC hl A h hm hk hd hp B hs
  apply ((ht.raise hn (hn.trans G.size) (Nat.le_succ l)).join (hu.join hv G.order G.size)
    G.order G.size).with_matching.map
  rintro T Z ⟨ht,he,hh,h₁,h₂⟩
  have ha := fun i c => h.adjusted hm hq (A.at_left i) (A.at_right i) c (indicator_range ht) Z
  refine ⟨fun i c => (ha i c).1,fun i c => (ha i c).2,?_,
    fun _ _ hx => h.available A hm hq ht hx,hh,h₁,h₂⟩
  intro i c hc
  obtain ⟨hs,hf,_⟩ := h.free_support A hm hq ht (fun _ hi => (he _ hi).2) hc
  exact ⟨hs,fun v hv ha => hf _ hv (taken_iff.mp ha)⟩

end
end ListEFL.Flow.Matrix
end FlowTransfer

section FlowDelete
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}
variable {B₀ : V → Finset X} {used now : V → Finset C} {P₁ : X → C → ℝ}
    {δ β α₀ : ℝ}

def eraseNew (A : Ends D₀) (U : X → C → ℝ) (now : V → Finset C) (i : X) (c : C) :=
  if c ∈ now (A.left i) ∪ now (A.right i) then 0 else U i c
def residualList (D : X → Finset V) (L : X → Finset C) (now : V → Finset C) (i : X) :=
  (L i).filter fun c => ∀ v ∈ D i, c ∉ now v

omit [Fintype V] [Fintype X] [DecidableEq X] [Fintype C] in
theorem erase_bounds (A : Ends D₀) (now : V → Finset C) (h : 0 ≤ P₁ x₀ c) :
    0 ≤ eraseNew A P₁ now x₀ c ∧ eraseNew A P₁ now x₀ c ≤ P₁ x₀ c := by
  unfold eraseNew
  split <;> simp [h]

variable (h : Shift D₀ L₀ p P₁ f B₀ used K N δ β)
include h

omit [DecidableEq X] in
theorem Shift.survives (A : Ends D₀) (ha : 0 < eraseNew A P₁ now x₀ c) :
    c ∈ residualList D₀ L₀ now x₀ := by
  unfold eraseNew at ha
  split at ha
  · exact (lt_irrefl _ ha).elim
  rename_i hh
  refine mem_filter.mpr ⟨(h.listed _ _ ha).1,?_⟩
  intro v hv he
  rw [A.shape,mem_insert,mem_singleton] at hv
  exact hh (hv.elim (fun hu => mem_union_left _ (hu ▸ he))
    (fun hu => mem_union_right _ (hu ▸ he)))

omit [Fintype V] [DecidableEq X] in
theorem Shift.deletion (A : Ends D₀) (i : X) (hk : 0 ≤ K) (hp : 0 < N)
    (he : ∀ v ∈ D₀ i, ((now v \ used v).card : ℝ) ≤ η*N) :
    |(∑ c, eraseNew A P₁ now i c) - ∑ c, P₁ i c| ≤ 2*η*K := by
  let Z := (now (A.left i) \ used (A.left i)) ∪ (now (A.right i) \ used (A.right i))
  have hz : (Z.card : ℝ) ≤ 2*(η*N) := by
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add,two_mul]
    exact add_le_add (he _ (A.at_left i)) (he _ (A.at_right i))
  have hq := div_nonneg hk hp.le
  apply le_trans _ ((mul_le_mul_of_nonneg_right hz hq).trans_eq (by field_simp))
  apply sum_change _ Z hq
  · intro c _ hc
    unfold eraseNew
    split
    · rename_i ha
      by_contra hn
      have hh := (h.listed i c (lt_of_le_of_ne (h.nonneg _ _) hn)).2
      apply hc
      rcases mem_union.mp ha with hu|hv
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,hh _ (A.at_left i)⟩)
      exact mem_union_right _ (mem_sdiff.mpr ⟨hv,hh _ (A.at_right i)⟩)
    rfl
  intro c _
  have hb := erase_bounds A now (h.nonneg i c)
  exact abs_le.mpr ⟨by linarith only [hb.1,h.bound i c],by linarith only [hb.2,hq]⟩

end
end ListEFL.Flow.Matrix
end FlowDelete

section FlowAfter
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}
variable {B₀ : V → Finset X} {used now : V → Finset C} {P₁ : X → C → ℝ}
    {δ β α₀ : ℝ}

def after (A : Ends D₀) (U : X → C → ℝ) (now : V → Finset C) (ε : ℝ) (i : X) (c : C) :=
  (1-ε/2)*eraseNew A U now i c

variable (h : Shift D₀ L₀ p P₁ f B₀ used K N δ β)
include h
omit [Fintype V] [DecidableEq X] in
theorem Shift.rows_after (A : Ends D₀) (i : X) (hk : 0 ≤ K) (hp : 0 < N)
    (he : ∀ v ∈ D₀ i, ((now v \ used v).card : ℝ) ≤ η*N)
    (_hε : 0 ≤ ε) (hε' : ε ≤ 1/20)
    (h₀ : 1-ε/2+δ+2*η*K ≤ ∑ c, p i c)
    (h₁ : ∑ c, p i c ≤ 1+ε/2-δ) :
    1-ε ≤ (∑ c, after A P₁ now ε i c) ∧ (∑ c, after A P₁ now ε i c) ≤ 1 := by
  have hx := (abs_le.mp (h.deletion A i hk hp he)).1
  have hu := abs_le.mp (h.mass i)
  have hv := sum_le_sum (s := univ) fun c _ => (erase_bounds A now (h.nonneg i c)).2
  have ha : 1-ε/2 ≤ ∑ c, eraseNew A P₁ now i c := by linarith only [hx,hu.1,h₀]
  have hb : ∑ c, eraseNew A P₁ now i c ≤ 1+ε/2 := by linarith only [hv,hu.2,h₁]
  have hc : 0 ≤ 1-ε/2 := by linarith only [hε']
  unfold after
  rw [← mul_sum]
  exact ⟨le_trans (by nlinarith only [sq_nonneg ε]) (mul_le_mul_of_nonneg_left ha hc),
    le_trans (mul_le_mul_of_nonneg_left hb hc) (by nlinarith only [sq_nonneg ε])⟩

omit [Fintype V] [DecidableEq X] in
theorem Shift.column_after (A : Ends D₀) (now : V → Finset C)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/20) (v : V) (c : C)
    (hc : (through D₀ v).Nonempty →
      0 < f v c ∧ column D₀ p v c + β ≤ f v c * (1-20*ε)) :
    column D₀ (after A P₁ now ε) v c ≤ 1-20*ε := by
  rcases (through D₀ v).eq_empty_or_nonempty with hx|hx
  · rw [column,hx,sum_empty]
    linarith only [hε']
  have hu := hc hx
  apply le_trans _ (le_of_mul_le_mul_left ((h.loads v c).trans hu.2) hu.1)
  refine sum_le_sum fun i _ => ?_
  have hb := erase_bounds A now (h.nonneg i c)
  exact (mul_le_of_le_one_left hb.1 (by linarith only [hε])).trans hb.2

end
end ListEFL.Flow.Matrix
end FlowAfter

section FlowRescale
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}
variable {B₀ : V → Finset X} {used now : V → Finset C} {P₁ : X → C → ℝ}
    {δ β α₀ : ℝ}

omit [DecidableEq X] in
theorem Shift.slack (h : Shift D₀ L₀ p P₁ f B₀ used K N δ β)
    (A : Ends D₀) (hk : 0 ≤ K) (hp : 0 < N)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/20)
    (he : ∀ i, ∀ v ∈ D₀ i, ((now v \ used v).card : ℝ) ≤ η*N)
    (h₀ : ∀ i, 1-ε/2+δ+2*η*K ≤ ∑ c, p i c)
    (h₁ : ∀ i, ∑ c, p i c ≤ 1+ε/2-δ)
    (hc : ∀ v c, (through D₀ v).Nonempty →
      0 < f v c ∧ column D₀ p v c + β ≤ f v c * (1-20*ε)) :
    Slack D₀ (residualList D₀ L₀ now) (after A P₁ now ε) K N ε := by
  have hs := fun i => h.rows_after A i hk hp (he i) hε hε' (h₀ i) (h₁ i)
  have hu : 0 ≤ 1-ε/2 := by linarith only [hε']
  have hv : 1-ε/2 ≤ 1 := by linarith only [hε]
  have ha := fun i c => erase_bounds A now (h.nonneg i c)
  have hb : ∀ i c, after A P₁ now ε i c ≤ eraseNew A P₁ now i c :=
    fun i c => mul_le_of_le_one_left (ha i c).1 hv
  exact ⟨fun i c => mul_nonneg hu (ha i c).1,
    fun i c => (hb i c).trans ((ha i c).2.trans (h.bound i c)),
    fun i c hx => h.survives A (hx.trans_le (hb i c)),fun i => (hs i).1,fun i => (hs i).2,
    fun v c => h.column_after A now hε hε' v c (hc v c)⟩

omit [DecidableEq X] [DecidableEq I] in
/-- A strict gap in the combined load survives a change of matching. -/
theorem Shift.graph (h : Shift D₀ L₀ p P₁ (margin H W) B₀ used K N δ β)
    (A : Ends D₀) (hk : 0 ≤ K) (hp : 0 < N)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/20)
    (he : ∀ i, ∀ v ∈ D₀ i, ((now v \ used v).card : ℝ) ≤ η*N)
    (hweights : Input D₀ L₀ p (margin H W) m K N) (hm : 0 < m)
    (hrows : ∀ i, 1-α₀ ≤ (∑ c, p i c) ∧ (∑ c, p i c) ≤ 1)
    (hα : 0 ≤ α₀) (hη : 0 ≤ η) (herr : α₀+δ+2*η*K ≤ ε/2)
    (hload : ∀ v c, (through D₀ v).Nonempty →
      column H W v c + column D₀ p v c ≤ 1-20*ε-β) :
    Slack D₀ (residualList D₀ L₀ now) (after A P₁ now ε) K N ε := by
  apply h.slack A hk hp hε hε' he
  · intro i
    linarith only [(hrows i).1,herr]
  · intro i
    linarith only [(hrows i).2,herr,hα,mul_nonneg hη hk]
  intro v c hv
  obtain ⟨i,hi⟩ := hv
  have ha := through_iff.mp hi
  refine ⟨hm.trans_le (hweights.gap _ _ ha c),?_⟩
  have hu := hweights.upper i v ha c
  have hh := hload v c ⟨i,hi⟩
  unfold margin at hu ⊢
  linarith only [hh,mul_le_mul_of_nonneg_right hu hε]

end
end ListEFL.Flow.Matrix
end FlowRescale

section FlowStable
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
variable [DecidableEq X] {D₀ : X → Finset V} {L₀ : X → Finset C} {p : X → C → ℝ} {x₀ : X}
    {v₀ u₀ : X → V} {f : V → C → ℝ} {s₀ : Finset X} {m : ℝ}
variable {B₀ : V → Finset X} {used now : V → Finset C} {P₁ : X → C → ℝ}
    {δ β α₀ : ℝ}

def Changes (D : X → Finset V) (used now : V → Finset C) (η N : ℝ) :=
  ∀ i, ∀ v ∈ D i, ((now v \ used v).card : ℝ) ≤ η*N

def Stable (D : X → Finset V) (L : X → Finset C) (used : V → Finset C)
    (η N K ε : ℝ) :=
  ∀ now, Changes D used now η N → ∃ U, Slack D (residualList D L now) U K N ε

theorem test_stable [Nontrivial V] (G : Geometry H r n N) (hr : 1 ≤ r)
    (hC : (Fintype.card C : ℝ) ≤ n*N)
    (A : Ends D₀) (G' : Geometry D₀ 2 n N)
    (h : Input D₀ L₀ p (margin H W) m K N) (hm : 0 < m) (hk : 0 < K)
    (hd : 0 ≤ d) (hε : 0 ≤ ε) (hε' : ε ≤ 1/20)
    (hrows : ∀ i, 1-α₀ ≤ (∑ c, p i c) ∧ (∑ c, p i c) ≤ 1)
    (hα : 0 ≤ α₀) (hη : 0 ≤ η) (herr : α₀+65*d*K+2*η*K ≤ ε/2)
    (hload : ∀ v c, (through D₀ v).Nonempty →
      column H W v c + column D₀ p v c ≤ 1-20*ε-30*d*r*K) :
    Task H W n N d 4 (fun T Z => (Z.card : ℝ) ≤ d*N → Stable D₀ L₀ (taken H T) η N K ε) := by
  have ht := test_transfer G hr hC (le_refl 2) A h hm hk hd G'.rows_sq G'.pair
    (through D₀) (fun _ => Subset.rfl)
  apply ht.map
  intro T Z he hz now hc
  have hp := G.Np
  have hz' := mul_le_mul_of_nonneg_right hz (div_nonneg hk.le hp.le)
  rw [show d*N*(K/N) = d*K by field_simp] at hz'
  exact ⟨_,he.graph A hk.le hp hε hε' hc h hm hrows hα hη
    (by linarith only [herr,hz']) hload⟩

def CanFinish (D : X → Finset V) (L : X → Finset C) (used : V → Finset C)
    (η N : ℝ) :=
  ∀ now, Changes D used now η N →
    ∃ g : X → C, (∀ i, g i ∈ L i) ∧ (∀ i, ∀ v ∈ D i, g i ∉ now v) ∧
      ∀ i j, i ≠ j → (D i ∩ D j).Nonempty → g i ≠ g j

theorem stable_finish (hk : 0 < K) (he : 0 < ε) (he' : ε ≤ 1/20) :
    ∃ n₀ : ℝ, ∀ n N η : ℝ, n₀ ≤ n →
      ∀ (X V C : Type) [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V]
        [Fintype C] [DecidableEq C] (D : X → Finset V) (L : X → Finset C) (used : V → Finset C),
        Geometry D 2 n N → (Fintype.card C : ℝ) ≤ n*N →
        Stable D L used η N K ε → CanFinish D L used η N := by
  obtain ⟨n₀,h₀⟩ := complete (by norm_num : (0:ℝ) ≤ 2) hk he he'
  refine ⟨n₀,?_⟩
  intro n N η hn X V C _ _ _ _ _ _ D L used G hc hs now he
  obtain ⟨U,hu⟩ := hs now he
  obtain ⟨g,hg,hp⟩ := h₀ n N hn _ _ _ D (residualList D L now) U G hc hu
  exact ⟨g,fun i => (mem_filter.mp (hg i)).1,fun i => (mem_filter.mp (hg i)).2,hp⟩

end
end ListEFL.Flow.Matrix
end FlowStable
