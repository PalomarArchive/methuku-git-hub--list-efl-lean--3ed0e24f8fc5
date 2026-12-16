module

public import ListEFL.FewCopies
public import ListEFL.CentreTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowFibreChart
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

def table (G : StarGraph H C) (D : V → I → Finset C) (σ : V → ℝ)
    (t : ℕ) (x w : V) (c : C) := σ w * (G.fibre D x c w).card/t

def retainedLists (G : StarGraph H C) (D : V → I → Finset C) (x : V) (i : I) :=
  D x i \ G.blocks (G.other x i)

def valueAt (G : StarGraph H C) (D : V → I → Finset C) (B₀ : V → V → C → ℝ)
    (N : ℝ) (x : V) (c : C) (w : V) := (G.fibre D x c w).card * B₀ x w c / N

variable (hg : Geometry H 2 n N) (ht : N/n = t)

omit [Fintype V] [DecidableEq I] [Fintype C] in
theorem fibre_le (G : StarGraph H C) (D : V → I → Finset C) (x w : V) (c : C) :
    (G.fibre D x c w).card ≤ (G.towards x {w}).card := by
  refine card_le_card fun i hi => ?_
  obtain ⟨hi,hw,_⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,mem_singleton.mpr hw⟩

omit [Fintype V] [DecidableEq I] in
theorem fibre_sum (G : StarGraph H C) (D : V → I → Finset C) (x w : V) :
    ∑ c, (G.fibre D x c w).card = ∑ i ∈ G.towards x {w}, (D x i).card := by
  rw [sum_cards_by_columns (G.towards x {w}) (D x) univ (fun _ _ => subset_univ _)]
  simp only [towards,fibre,filter_filter,mem_singleton]

include hg ht in
omit [Fintype C] [DecidableEq C] in
theorem towards_t (G : StarGraph H C) (x w : V) : ((G.towards x {w}).card : ℝ) ≤ t := by
  simpa only [ht,card_singleton,Nat.cast_one,one_mul] using towards_cap hg G x {w}

include hg ht in
theorem table_chart (hs : ∀ w, 0 ≤ σ w ∧ σ w ≤ 1) (hm : ∀ x, 0 < M₀ x)
    (hd : ∀ x, ∀ i ∈ through H x, ((D x i).card : ℝ) ≤ M₀ x) (G : StarGraph H C) :
    Chart (G.table D σ t) M₀ := by
  have hp : (0 : ℝ) < t := (div_pos hg.Np hg.np).trans_eq ht
  refine ⟨fun x w c => div_nonneg (mul_nonneg (hs w).1 (Nat.cast_nonneg _)) hp.le,?_,hm,?_⟩
  · intro x w c
    apply (div_le_one hp).mpr
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) (hs w).2).trans
      ((Nat.cast_le.mpr (fibre_le G D x w c)).trans (towards_t hg ht G x w))
  intro x w
  unfold table
  rw [← sum_div,← mul_sum,← Nat.cast_sum,fibre_sum]
  apply (div_le_iff₀ hp).mpr
  refine (mul_le_of_le_one_left (Nat.cast_nonneg _) (hs w).2).trans ?_
  rw [Nat.cast_sum,mul_comm]
  have he := sum_le_sum (s := G.towards x {w}) fun i hi => hd x i (mem_filter.mp hi).1
  rw [sum_const,nsmul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (towards_t hg ht G x w) (hm x).le)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFibreChart

section FlowFibreTickets
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

def proportion (Y : Finset V) (w : V) : ℝ := if w ∈ Y then 1 else 3/4

omit [Fintype V] in
theorem proportion_range (Y : Finset V) (w : V) :
    0 ≤ proportion Y w ∧ proportion Y w ≤ 1 := by
  unfold proportion
  split <;> norm_num

variable (hb : ∀ x w c, 0 ≤ B₀ x w c ∧ B₀ x w c ≤ 1)
    (ha : Avoid B₀ G.blocks)

include ha hb in
omit [Fintype C] in
theorem make_tickets (hg : Geometry H 2 n N)
    (hd : ∀ x, ∀ i ∈ through H x, D x i ⊆ G.original i \ G.frequent x)
    (hc : ∀ x, ∀ i ∈ through H x, (D x i).card ≤ g x) :
    G.Tickets (G.retainedLists D) (G.valueAt D B₀ N) g n N := by
  refine ⟨hg,?_,fun x i hi => (card_le_card sdiff_subset).trans (hc x i hi),
    fun x c w => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb x w c).1) hg.Np.le,?_⟩
  · intro x i hi c hx
    obtain ⟨hx,hu⟩ := mem_sdiff.mp hx
    obtain ⟨hl,hf⟩ := mem_sdiff.mp (hd _ _ hi hx)
    exact mem_sdiff.mpr ⟨hl,fun hw => (mem_union.mp hw).elim hf hu⟩
  intro x c w
  rw [valueAt,mul_div_cancel₀ _ hg.Np.ne']
  by_cases hw : c ∈ G.blocks w
  · rw [ha x w c hw,mul_zero]; positivity
  refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (hb _ _ _).2).trans
    (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi
  obtain ⟨hi,he,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi,he,mem_sdiff.mpr ⟨hc,by rw [he]; exact hw⟩⟩

omit [DecidableEq I] [Fintype C] in
theorem table_eq (ht : (0 : ℝ) < t) (G : StarGraph H C) (D : V → I → Finset C)
    (σ : V → ℝ) (B₀ : V → V → C → ℝ) (x : V) (c : C) :
    (t : ℝ)*scoreAt (G.table D σ t) B₀ x c =
      ∑ w, σ w * (G.fibre D x c w).card * B₀ x w c := by
  rw [scoreAt,mul_sum]
  exact sum_congr rfl fun w _ => by rw [table,← mul_assoc,mul_div_cancel₀ _ ht.ne']

omit [DecidableEq I] [Fintype C] in
theorem table_target (ht : (0 : ℝ) < t) (G : StarGraph H C) (D : V → I → Finset C)
    (σ ℓ : V → ℝ) (x : V) (c : C) :
    (t : ℝ)*scoreAt (G.table D σ t) (fun _ w _ => ℓ w) x c =
      G.signal D (fun w => σ w * ℓ w) x c := by
  rw [table_eq ht,signal]
  exact sum_congr rfl fun _ _ => by ring

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFibreTickets

section FlowFibreRates
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

variable (ha : Avoid B₀ G.blocks) (ht : (0 : ℝ) < t) (hp : 0 < N)

include ha ht hp
omit [DecidableEq I] [Fintype C] in
theorem table_ticket (D : V → I → Finset C) (x : V) (c : C) :
    (t : ℝ)*scoreAt (G.table D (proportion G.centres) t) B₀ x c =
      N*G.ticket (G.valueAt D B₀ N) x c := by
  rw [table_eq ht,ticket,← univ_inter (G.receivers c),← sum_ite_mem,mul_sum,← sum_sub_distrib,
    mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases hw : c ∈ G.blocks w
  · simp [valueAt,ha _ _ _ hw]
  by_cases hy : w ∈ G.centres
  · have he : w ∉ G.receivers c := fun hh => (mem_filter.mp hh).2.1 hy
    rw [ite_eq_right he,proportion,ite_eq_left hy,mul_zero,sub_zero,valueAt,
      mul_div_cancel₀ _ hp.ne',one_mul]
  have he : w ∈ G.receivers c := mem_filter.mpr ⟨mem_univ _,hy,hw⟩
  rw [ite_eq_left he,proportion,ite_eq_right hy,valueAt]
  field_simp
  ring

omit [DecidableEq I] in
theorem real_estimates (he : N = t*n) (hm : M₀ x = (g x : ℝ))
    (hr : EntryTest (G.table D (proportion G.centres) t) B₀ M₀ (fun _ => ℓ) n δ x) :
    G.Estimates D (fun w => proportion G.centres w * ℓ w) (G.valueAt D B₀ N) g N δ x := by
  have h₁ := mul_le_mul_of_nonneg_left hr.combined ht.le
  rw [mul_sum,mul_add,mul_sum,hm] at h₁
  simp_rw [table_target ht,table_ticket ha ht hp] at h₁
  constructor
  · rw [mul_sum]
    exact h₁.trans_eq (by rw [he]; ring)
  intro c
  have h₂ := mul_le_mul_of_nonneg_left (hr.each c) ht.le
  rw [table_ticket ha ht hp,mul_add,table_target ht] at h₂
  exact h₂.trans_eq (by rw [he]; ring)


end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFibreRates

section FlowFibrePayments
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

variable (ha : Avoid B₀ G.blocks) (ht : (0 : ℝ) < t)
    (hb : ∀ x w c, 0 ≤ B₀ x w c ∧ B₀ x w c ≤ 1)
include ht

omit [DecidableEq I] [Fintype C] in
theorem table_flat (G : StarGraph H C) (D : V → I → Finset C) (x : V) (c : C) :
    (t : ℝ)*scoreAt (G.table D (fun _ => 1) t) (fun _ _ _ => 2/5) x c =
      (2/5)*((↑((through H x).filter fun i => c ∈ D x i).card) : ℝ) := by
  rw [table_eq ht]
  simp_rw [one_mul]
  rw [← sum_mul,← Nat.cast_sum,sum_fibre]
  simp only [mem_univ,and_true]
  ring

omit [DecidableEq I] in
theorem table_total (G : StarGraph H C) (D : V → I → Finset C) (x : V) :
    (t : ℝ)*(∑ c, scoreAt (G.table D (fun _ => 1) t) (fun _ _ _ => 2/5) x c) =
    (2/5)*(∑ i ∈ through H x, ((D x i).card : ℝ)) := by
  rw [mul_sum]
  simp_rw [table_flat ht]
  rw [← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
    sum_cards_by_columns (through H x) (D x) univ (fun _ _ => subset_univ _)]

include ha hb in
omit [DecidableEq I] [Fintype C] in
theorem table_actual (D : V → I → Finset C) (x : V) (c : C) :
    (t : ℝ)*scoreAt (G.table D (fun _ => 1) t) B₀ x c ≤
    (↑((through H x).filter fun i => c ∈ G.retainedLists D x i).card : ℝ) := by
  rw [table_eq ht]
  refine le_trans (b := ∑ w, ((G.fibre (G.retainedLists D) x c w).card : ℝ)) (sum_le_sum ?_) ?_
  · intro w _
    rw [one_mul]
    by_cases hw : c ∈ G.blocks w
    · rw [ha _ _ _ hw,mul_zero]; positivity
    refine (mul_le_of_le_one_right (Nat.cast_nonneg _) (hb _ _ _).2).trans
      (Nat.cast_le.mpr (card_le_card ?_))
    intro i hi
    obtain ⟨hi,he,hc⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,he,mem_sdiff.mpr ⟨hc,by rw [he];exact hw⟩⟩
  rw [← Nat.cast_sum,sum_fibre]
  simp

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFibrePayments

section FlowFibreFew
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

variable {H₀ : I → Finset (Fin m)} {G₀ : StarGraph H₀ C}
  {D₀ : Fin m → I → Finset C} {A₀ : Fin m → Fin m → C → ℝ} {M₁ : Fin m → ℝ}
  {x₀ : Fin m} {N₀ s₁ P₀ : ℕ}

theorem few_test (hg : G₀.DenseAt x₀ η m N₀ t) (he : N₀ = t*m)
    (ha : Avoid A₀ G₀.blocks) (hb : ∀ x w c, 0 ≤ A₀ x w c ∧ A₀ x w c ≤ 1)
    (hm : M₁ x₀ = 4*s₁) (hη : η ≤ θ/2) (hθ : θ ≤ 1)
    (hf : ∀ i ∈ through H₀ x₀, D₀ x₀ i ⊆ G₀.original i \ G₀.common N₀ θ t x₀)
    (hβ : ε ≤ (2/5)*(θ/2-β)) (hd : 4*ε ≤ d)
    (hr : EntryTest (G₀.table D₀ (fun _ => 1) t) A₀ M₁ (fun _ _ => 2/5) m ε x₀) :
    ∃ p, Few.Tests (through H₀ x₀) (G₀.other x₀) G₀.blocks (D₀ x₀) p N₀ s₁ β d := by
  have ht := (div_pos hg.geometry.Np hg.geometry.np).trans_eq hg.size
  have hh : (N₀ : ℝ) = t*(m : ℝ) := by exact_mod_cast he
  have hn := hg.geometry.Np.le
  refine ⟨fun c => (t : ℝ)*scoreAt (G₀.table D₀ (fun _ => 1) t) A₀ x₀ c,
    fun c => table_actual ha ht hb D₀ x₀ c,?_,?_⟩
  · intro c
    have hx := mul_le_mul_of_nonneg_left (hr.each c) ht.le
    rw [mul_add,table_flat ht] at hx
    have h₁ := hg.missing hη hθ hf c
    have h₂ := hg.geometry.degree x₀
    have h₃ := mul_le_mul_of_nonneg_right hβ hn
    rw [hh] at h₁ h₂ h₃ ⊢
    linarith only [hx,h₁,h₂,h₃]
  have hx := mul_le_mul_of_nonneg_left hr.combined ht.le
  rw [table_total ht,mul_add,hm] at hx
  rw [← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_right hd (mul_nonneg hn (Nat.cast_nonneg (α := ℝ) s₁))
  rw [hh] at h₁ ⊢
  linarith only [hx,h₁]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFibreFew

section FlowFewSupply
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

variable {H₀ : I → Finset (Fin m)} {G₀ : StarGraph H₀ C}
  {D₀ : Fin m → I → Finset C} {A₀ : Fin m → Fin m → C → ℝ} {M₁ : Fin m → ℝ}
  {x₀ : Fin m} {N₀ s₁ P₀ : ℕ}

variable {g₀ : Fin m → ℕ}
theorem few_supply (he : N₀ = t*m)
    (ha : Avoid A₀ G₀.blocks) (hb : ∀ x w c, 0 ≤ A₀ x w c ∧ A₀ x w c ≤ 1)
    (hy : (G₀.centres.card : ℝ) ≤ d*m/3000)
    (hη : η ≤ θ/2) (hθ : θ ≤ 1)
    (hβ : ε ≤ (2/5)*(θ/2-β)) (hd : 4*ε ≤ 2*d)
    (hs : ∀ x, 0 < G₀.deficit x → G₀.DenseAt x η m N₀ t ∧
      ∃ (P s : ℕ) (E : C → Finset (Fin m)),
        G₀.frequent x = G₀.common N₀ θ t x \ G₀.excluded ∧
        (through H₀ x).card + (G₀.blocks x).card + t ≤ N₀ ∧
        g₀ x = 2*s ∧ M₁ x = 4*s ∧
        Few.Star (through H₀ x) (G₀.other x) G₀.original E G₀.blocks (G₀.common N₀ θ t x)
          G₀.excluded (D₀ x) N₀ t P s β (2*d))
    (hr : ∀ x, 0 < G₀.deficit x →
      EntryTest (G₀.table D₀ (fun _ => 1) t) A₀ M₁ (fun _ _ => 2/5) m ε x) :
    G₀.SupplyTests g₀ d m N₀ t := by
  apply SmallTests.supply _ hy
  intro x hx
  obtain ⟨h₀,P,s,E,hf,hk,hg',hm,hh⟩ := hs x hx
  obtain ⟨p,hp⟩ := few_test h₀ he ha hb hm hη hθ
    (fun i hi => (hh.outside i hi).trans sdiff_subset) hβ hd (hr x hx)
  refine ⟨P,s,β,_,E,_,p,hf,?_,hg',hh,hp⟩
  have hu := charge_width hx hk
  have hc := hh.deficit
  rw [width,hf] at hu
  omega

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFewSupply

section FlowFullTests
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

def targetAt (Y : Finset V) (η : ℝ) (w : V) :=
  if w ∈ Y then 1-η else 2/5

omit [Fintype V] in
theorem target_yield (Y : Finset V) (η : ℝ) :
    (fun w => proportion Y w * targetAt Y η w) = yieldAt Y η := by
  funext w
  unfold targetAt proportion yieldAt
  split <;> ring

/-- The tolerances in the two alternatives may differ. Tests needed
only between centres can have the smaller tolerance. -/
structure FullTests (G : StarGraph H C) (D : V → I → Finset C)
    (M₀ : V → ℝ) (k t : ℕ) (η θ κ d n N : ℝ) : Prop where
  geometry : Geometry H 2 n N
  size : N/n = t
  gap : (t : ℝ)*G.centres.card + κ*N ≤ N
  small : 10*η ≤ κ
  fine : η ≤ θ/2
  bound : θ ≤ κ
  unit : θ ≤ 1
  offered : ∀ x, ∀ i ∈ through H x, D x i ⊆ G.original i \ G.frequent x
  cap : ∀ x, ∀ i ∈ through H x, (D x i).card ≤ G.width k x
  mass : ∀ x, 0 < G.deficit x → M₀ x = G.width k x
  high : ∀ x, 0 < G.deficit x → G.DenseAt x η n N t
  degree : ∀ x, 0 < G.deficit x → (through H x).card + (G.blocks x).card + t ≤ k

def FullRow (G : StarGraph H C) (D : V → I → Finset C) (k t : ℕ)
    (δ θ d N : ℝ) (x : V) :=
  3*δ+10*d ≤ θ/10 ∧
  (∀ i ∈ through H x, D x i ⊆ G.original i \ G.common N θ t x) ∧
  ∀ i ∈ through H x, (1-δ)*G.width k x ≤ ((D x i).card : ℝ)

def InnerRow (G : StarGraph H C) (D : V → I → Finset C) (k t : ℕ)
    (δ η d N : ℝ) (x : V) :=
  ∃ α K : ℝ, α*N ≤ (t : ℝ)*G.centres.card ∧ 2*η ≤ δ ∧
    0 ≤ 3*δ+10*d ∧ (3*δ+10*d)*K ≤ α ∧ (G.width k x : ℝ) ≤ K*t ∧
    (∀ i ∈ through H x, G.other x i ∉ G.centres → D x i = ∅) ∧
    (∀ i ∈ through H x, G.other x i ∈ G.centres → (D x i).card = G.width k x)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFullTests

section FlowFullSupply
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

variable (hf : G.FullTests D M₀ k t η θ κ d n N)
include hf
theorem FullTests.gap_at (hx : 0 < G.deficit x) (hd : 0 ≤ δ)
    (hh : G.FullRow D k t δ θ d N x ∨ G.InnerRow D k t δ η d N x) :
    G.Gap D (yieldAt G.centres η) (G.width k) N δ d t x := by
  rcases hh with ⟨he,ha,hb⟩|⟨α,K,hy,hh,hc,he,hw,ha,hb⟩
  · exact (all_rows (hf.high _ hx) (hf.degree _ hx) hx hf.gap hf.small hf.bound hf.fine
      hf.unit he ha hb).gap hf.geometry.Np.le hd
  exact (centre_rows (hf.high _ hx) (hf.degree _ hx) hx hy hh hc he hw ha hb).gap

theorem FullTests.supply (ha : Avoid B₀ G.blocks)
    (hb : ∀ x w c, 0 ≤ B₀ x w c ∧ B₀ x w c ≤ 1)
    (he : ∀ x, 0 < G.deficit x → ∃ δ : ℝ, 0 ≤ δ ∧
      (G.FullRow D k t δ θ d N x ∨ G.InnerRow D k t δ η d N x) ∧
      EntryTest (G.table D (proportion G.centres) t) B₀ M₀
        (fun _ => targetAt G.centres η) n δ x) :
    G.SupplyTests (G.width k) d n N t := by
  have hg := hf.geometry
  have ht := (div_pos hg.Np hg.np).trans_eq hf.size
  refine Or.inl ⟨_,_,make_tickets hb ha hg hf.offered hf.cap,fun x hx => ?_⟩
  obtain ⟨δ,hd,hu,hr⟩ := he x hx
  have hh := real_estimates ha ht hg.Np ((div_eq_iff hg.np.ne').mp hf.size) (hf.mass x hx) hr
  rw [target_yield] at hh
  exact (hf.gap_at hx hd hu).good hh hg.Np hd

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFullSupply

section FlowFullControl
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

/-- Supply from the simultaneous matching tests. U₁ consists of the
initial matching uses and U₂ covers the remaining receiver blocks.
Each centre may use its own tolerance. -/
theorem FullTests.from_control (hf : G.FullTests D M₀ k t η θ κ d n N)
    {U₁ U₂ : V → Finset C}
    (ha : Avoid B₀ U₁)
    (hh : ∀ w, G.blocks w ⊆ U₁ w ∪ U₂ w)
    (hm : ∀ x, 0 < M₀ x)
    (hw : ∀ x, ∀ i ∈ through H x, ((D x i).card : ℝ) ≤ M₀ x)
    (he : 0 ≤ ε)
    (hb : Control (G.table D (proportion G.centres) t) B₀ M₀
      (fun _ => targetAt G.centres η) n ε)
    (hc : ∀ x, 0 < G.deficit x → ∃ δ : ℝ, ε ≤ δ ∧
      (G.FullRow D k t δ θ d N x ∨ G.InnerRow D k t δ η d N x) ∧
      debit (G.table D (proportion G.centres) t) U₂ x ≤ (δ-ε)*n*M₀ x) :
    G.SupplyTests (G.width k) d n N t := by
  have ht := table_chart hf.geometry hf.size (proportion_range G.centres) hm hw G
  apply hf.supply (omit_avoid B₀ G.blocks) (omit_range hb G.blocks)
  intro x hx
  obtain ⟨δ,hd,hs,hu⟩ := hc x hx
  exact ⟨δ,he.trans hd,hs,cut_control ht hb ha hh hf.geometry.np.le hd hu⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFullControl

section FlowFewControl
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
open Repair
variable {G : StarGraph H C} {P Q R S B E : Finset (I × C)} {e b : I × C}
    {Y : Finset V} {F : Finset C} {ω ξ β τ ρ ζ α : ℝ}
namespace StarGraph

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}
variable {M₀ σ ℓ : V → ℝ} {B₀ : V → V → C → ℝ}

variable {H₀ : I → Finset (Fin m)} {G₀ : StarGraph H₀ C}
  {D₀ : Fin m → I → Finset C} {A₀ : Fin m → Fin m → C → ℝ} {M₁ : Fin m → ℝ}
  {x₀ : Fin m} {N₀ s₁ P₀ : ℕ}

variable {g₀ : Fin m → ℕ}

theorem few_from_control (hg : Geometry H₀ 2 m N₀) (he : N₀ = t*m)
    {U₁ U₂ : Fin m → Finset C} (ha : Avoid A₀ U₁)
    (hh : ∀ w, G₀.blocks w ⊆ U₁ w ∪ U₂ w)
    (hm : ∀ x, 0 < M₁ x)
    (hw : ∀ x, ∀ i ∈ through H₀ x, ((D₀ x i).card : ℝ) ≤ M₁ x)
    (hb : Control (G₀.table D₀ (fun _ => 1) t) A₀ M₁ (fun _ _ => 2/5) m δ)
    (hy : (G₀.centres.card : ℝ) ≤ d*m/3000)
    (hη : η ≤ θ/2) (hθ : θ ≤ 1)
    (hβ : ε ≤ (2/5)*(θ/2-β)) (hd : 4*ε ≤ 2*d)
    (hδ : δ ≤ ε)
    (hc : ∀ x, 0 < G₀.deficit x →
      debit (G₀.table D₀ (fun _ => 1) t) U₂ x ≤ (ε-δ)*m*M₁ x)
    (hs : ∀ x, 0 < G₀.deficit x → G₀.DenseAt x η m N₀ t ∧
      ∃ (P s : ℕ) (E : C → Finset (Fin m)),
        G₀.frequent x = G₀.common N₀ θ t x \ G₀.excluded ∧
        (through H₀ x).card + (G₀.blocks x).card + t ≤ N₀ ∧
        g₀ x = 2*s ∧ M₁ x = 4*s ∧
        Few.Star (through H₀ x) (G₀.other x) G₀.original E G₀.blocks (G₀.common N₀ θ t x)
          G₀.excluded (D₀ x) N₀ t P s β (2*d)) :
    G₀.SupplyTests g₀ d m N₀ t := by
  have ht : (N₀ : ℝ)/m = t := (div_eq_iff hg.np.ne').mpr (by exact_mod_cast he)
  have hu := table_chart hg ht (σ := fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) hm hw G₀
  exact few_supply he (omit_avoid A₀ G₀.blocks) (omit_range hb G₀.blocks) hy hη hθ hβ hd hs
    (fun x hx => cut_control hu hb ha hh hg.np.le hδ (hc x hx))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFewControl
