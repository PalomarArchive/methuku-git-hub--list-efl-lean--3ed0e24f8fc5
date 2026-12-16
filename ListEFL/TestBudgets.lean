module

public import ListEFL.FibreEstimates
public import ListEFL.FractionalDivision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowLocalBudget
namespace ListEFL.Flow.Matrix.StarGraph
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {H : I → Finset V} {G : StarGraph H C} {x v : V} {i : I} {c : C}
    {δ θ κ ω α ρ ξ β b r N n : ℝ} {k t m : ℕ} {A : I → Finset C} {S : Finset C}

/-- One centre with a bound on its local variation and the exact graph degree constraint. -/
structure Local (G : StarGraph H C) (x : V) (k t : ℕ) (θ δ β : ℝ) : Prop where
  positive : 0 < (k:ℝ)
  threshold : 0 < θ
  fine : θ ≤ 1/4
  small : δ ≤ θ/2
  nonneg : 0 ≤ δ
  copies : (t:ℝ) ≤ θ*k
  size : (G.reference x).card = k
  degree : (through H x).card + (G.blocks x).card + t ≤ k
  lower : (k:ℝ) ≤ (through H x).card + (t:ℝ) + δ*k
  err : ∑ i ∈ through H x, (distance (G.original i) (G.reference x) : ℝ) ≤ δ*(k:ℝ)^2
  names : G.frequent x = G.common k θ t x \ G.excluded
  excluded : (G.excluded.card : ℝ) ≤ β*k

omit [DecidableEq I] [Fintype V] [Fintype C] in
theorem aggregate_columns (H : I → Finset V) (x : V) (A : I → Finset C)
    (hs : ∀ c ∈ S, r ≤ (((through H x).filter fun i => c ∈ A i).card : ℝ))
    (hm : ∑ i ∈ through H x, ((A i).card : ℝ) ≤ δ) :
    (S.card : ℝ)*r ≤ δ := by
  let R := fun i => S ∩ A i
  have he := sum_cards_by_columns (through H x) R S (fun _ _ => inter_subset_left)
  have hu (c : C) (hc : c ∈ S) : r ≤ (((through H x).filter fun i => c ∈ R i).card : ℝ) := by
    simpa [R,hc] using hs _ hc
  have hh := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,← he,Nat.cast_sum] at hh
  exact hh.trans ((sum_le_sum fun _ _ => Nat.cast_le.mpr (card_le_card inter_subset_right)).trans hm)

variable (h : Local G x k t θ δ β)
include h
omit [DecidableEq I] [Fintype V]

theorem Local.penalty : G.penalty x ≤ δ*(k:ℝ)^2 := by
  apply le_trans _ h.err
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (Nat.le_add_right _ _)

theorem Local.absent : (∑ i ∈ through H x, ((G.reference x \ G.original i).card : ℝ)) ≤
    δ*(k:ℝ)^2 := by
  apply le_trans _ h.err
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (Nat.le_add_left _ _)

end
end ListEFL.Flow.Matrix.StarGraph
end FlowLocalBudget

section FlowLocalNames
namespace ListEFL.Flow.Matrix.StarGraph
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {H : I → Finset V} {G : StarGraph H C} {x v : V} {i : I} {c : C}
    {δ θ κ ω α ρ ξ β b r N n : ℝ} {k t m : ℕ} {A : I → Finset C} {S : Finset C}

variable (h : Local G x k t θ δ β)
include h
omit [DecidableEq I] [Fintype V]

theorem Local.extra : ((G.frequent x \ G.reference x).card : ℝ) ≤ 2*δ*k := by
  have he (c : C) (hc : c ∈ G.frequent x \ G.reference x) :
      (k:ℝ)/2 ≤ (((through H x).filter fun i => c ∈ G.original i \ G.reference x).card : ℝ) := by
    obtain ⟨hc₀,hc₁⟩ := mem_sdiff.mp hc
    rw [h.names] at hc₀
    have hu : (k:ℝ)-t-θ*k ≤ ((G.bearing x c).card : ℝ) :=
      (mem_filter.mp (mem_sdiff.mp hc₀).1).2
    simp only [mem_sdiff,hc₁,not_false_eq_true,and_true]
    unfold bearing at hu
    linarith only [hu,h.copies,mul_le_mul_of_nonneg_right h.fine h.positive.le]
  have hh := aggregate_columns H x (fun i => G.original i \ G.reference x) he h.penalty
  apply le_of_mul_le_mul_right _ h.positive
  linarith only [hh]

theorem Local.rare (hc : c ∈ G.reference x \ G.common k θ t x) :
    θ/2*k ≤ (((through H x).filter fun i => c ∈ G.reference x \ G.original i).card : ℝ) := by
  obtain ⟨hc₀,hc₁⟩ := mem_sdiff.mp hc
  have hu : ((G.bearing x c).card : ℝ) < (k:ℝ) - t - θ*k :=
    lt_of_not_ge fun he => hc₁ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have he := congrArg (Nat.cast : ℕ → ℝ)
    (card_filter_add_card_filter_not (s := through H x) (fun i => c ∈ G.original i))
  rw [Nat.cast_add] at he
  simp only [mem_sdiff,hc₀,true_and]
  unfold bearing at hu
  linarith only [hu,h.lower,he,mul_le_mul_of_nonneg_right h.small h.positive.le]

theorem Local.missing :
    ((G.reference x \ G.frequent x).card : ℝ) ≤ (2*δ/θ+β)*k := by
  have he := aggregate_columns H x (fun i => G.reference x \ G.original i)
    (fun _ => h.rare) h.absent
  have hu : ((G.reference x \ G.common k θ t x).card : ℝ) ≤ 2*δ/θ*k := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h.threshold]
    apply le_of_mul_le_mul_right _ h.positive
    linarith only [he]
  have hh : G.reference x \ G.frequent x ⊆
      (G.reference x \ G.common k θ t x) ∪ G.excluded := by
    rw [h.names]
    intro c
    simp only [mem_sdiff,mem_union]
    tauto
  linarith only [Mend.charge hh,hu,h.excluded]

end
end ListEFL.Flow.Matrix.StarGraph
end FlowLocalNames

section FlowLocalCost
namespace ListEFL.Flow.Matrix.StarGraph
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {H : I → Finset V} {G : StarGraph H C} {x v : V} {i : I} {c : C}
    {δ θ κ ω α ρ ξ β b r N n : ℝ} {k t m : ℕ} {A : I → Finset C} {S : Finset C}

variable (h : Local G x k t θ δ β)
include h
omit [DecidableEq I] [Fintype V]

theorem Local.width_bound : (G.width k x : ℝ) ≤ (2*δ/θ+β)*k := by
  apply le_trans _ h.missing
  apply Nat.cast_le.mpr
  unfold width
  have hu := card_sdiff_add_card_inter (G.reference x) (G.frequent x)
  rw [h.size] at hu
  have he : (G.reference x ∩ G.frequent x).card ≤ (G.frequent x).card := card_le_card inter_subset_right
  omega

theorem Local.deficit_le : G.deficit x ≤ G.width k x := by
  have hh := card_sdiff_add_card_inter (G.frequent x) (G.blocks x)
  have he : (G.frequent x ∩ G.blocks x).card ≤ (G.blocks x).card := card_le_card inter_subset_right
  have hd := h.degree
  unfold deficit width demand
  split <;> omega

theorem Local.charge_small : (G.penalty x)*(8/k) ≤ 8*δ*k := by
  have hk := h.positive
  refine (mul_le_mul_of_nonneg_right h.penalty (by positivity : 0 ≤ 8/(k:ℝ))).trans ?_
  exact le_of_eq (by field_simp)

theorem Local.shortage_le : G.shortage k x ≤ 11*δ*k+t := by
  have he := card_sdiff_add_card_inter (G.reference x) (G.frequent x)
  have hu := card_sdiff_add_card_inter (G.frequent x) (G.reference x)
  rw [h.size,inter_comm] at he
  have hh : (G.frequent x).card + (G.reference x \ G.frequent x).card =
      (G.frequent x \ G.reference x).card + k := by omega
  have h₀ := congrArg (Nat.cast : ℕ → ℝ) hh
  rw [Nat.cast_add,Nat.cast_add] at h₀
  unfold shortage
  linarith only [h₀,h.lower,h.extra,h.charge_small]

end
end ListEFL.Flow.Matrix.StarGraph
end FlowLocalCost

section FlowLocalTotal
namespace ListEFL.Flow.Matrix.StarGraph
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {H : I → Finset V} {G : StarGraph H C} {x v : V} {i : I} {c : C}
    {δ θ κ ω α ρ ξ β b r N n : ℝ} {k t m : ℕ} {A : I → Finset C} {S : Finset C}
variable {z : V → ℝ} {g : V → ℕ} {γ : ℝ}

structure LocalBudgets (G : StarGraph H C) (z : V → ℝ) (k t : ℕ)
    (θ β γ n : ℝ) : Prop where
  positive : 0 < θ
  fine : θ ≤ 1
  nonneg : 0 ≤ β
  step : (t:ℝ) ≤ β*k
  count : (G.centres.card : ℝ) ≤ n
  budget : ∑ v ∈ G.centres, z v ≤ γ*n
  localAt : ∀ v ∈ G.centres, Local G v k t θ (z v) β

variable (h : LocalBudgets G z k t θ β γ n)
include h
omit [DecidableEq I]

omit [Fintype V] in
theorem LocalBudgets.sum_bound (f : V → ℝ)
    (hs : ∀ v ∈ G.centres, f v ≤ (11/θ*z v+β)*k)
    (ha : 11/θ*γ+β ≤ α) (hn : 0 ≤ n) :
    ∑ v ∈ G.centres, f v ≤ α*n*k := by
  apply le_trans (sum_le_sum hs)
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have ht := h.positive
  linarith only [mul_le_mul_of_nonneg_left h.budget (show 0 ≤ 11/θ by positivity),
    mul_le_mul_of_nonneg_right h.count h.nonneg,mul_le_mul_of_nonneg_right ha hn]

omit [Fintype V] in
theorem LocalBudgets.local_deficit (hx : x ∈ G.centres) :
    (G.deficit x : ℝ) ≤ (11/θ*z x+β)*k := by
  have hl := h.localAt x hx
  apply le_trans ((Nat.cast_le.mpr hl.deficit_le).trans hl.width_bound)
  apply mul_le_mul_of_nonneg_right _ hl.positive.le
  apply add_le_add_left
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ h.positive.le
  linarith only [hl.nonneg]

omit [Fintype V] in
theorem LocalBudgets.local_shortage (hx : x ∈ G.centres) :
    G.shortage k x ≤ (11/θ*z x+β)*k := by
  have hl := h.localAt x hx
  apply le_trans hl.shortage_le
  rw [add_mul]
  apply add_le_add _ h.step
  apply mul_le_mul_of_nonneg_right _ hl.positive.le
  apply mul_le_mul_of_nonneg_right _ hl.nonneg
  rw [le_div_iff₀ h.positive]
  linarith only [h.fine]

theorem LocalBudgets.sum_deficit (ha : 11/θ*γ+β ≤ α) (hn : 0 ≤ n) :
    (↑(∑ v, G.deficit v) : ℝ) ≤ α*n*k := by
  have hh : (∑ v, G.deficit v) = ∑ v ∈ G.centres, G.deficit v := by
    exact (sum_subset (subset_univ _) (fun v _ hv => by simp [deficit,hv])).symm
  rw [hh,Nat.cast_sum]
  exact h.sum_bound _ (fun _ => h.local_deficit) ha hn

end
end ListEFL.Flow.Matrix.StarGraph
end FlowLocalTotal

section FlowLocalScales
namespace ListEFL.Flow.Matrix.StarGraph
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C]
    [DecidableEq C] {H : I → Finset V} {G : StarGraph H C} {x v : V} {i : I} {c : C}
    {δ θ κ ω α ρ ξ β b r N n : ℝ} {k t m : ℕ} {A : I → Finset C} {S : Finset C}
variable {z : V → ℝ} {g : V → ℕ} {γ : ℝ}

/-- Scalar bounds to obtain the simultaneous exchange estimates from
local variation. The parameter γ bounds total variation divided by n. -/
structure Allowance (θ β γ b α ρ ω ξ n N : ℝ) : Prop where
  total : 11/θ*γ+β ≤ α
  each : 11/θ*b+β+ρ ≤ min (ξ/100) (min ω θ)
  localSize : b ≤ ω
  large : 2000 ≤ ξ*n
  blocks : (8000/ξ^2)^2 ≤ n
  light : 2 ≤ ρ*N
  few : 4000*α ≤ ξ*ρ

variable (h : LocalBudgets G z k t θ β γ n) (u : Allowance θ β γ b α ρ ω ξ n k)
    (hs : ∀ v ∈ G.centres, z v ≤ b)
include h u hs
omit [DecidableEq I]

omit [Fintype V] in
theorem deficit_at (hb : 0 ≤ b) (v : V) : (G.deficit v : ℝ) + ρ*k ≤
    min (ξ*k/100) (min (ω*k) (θ*k)) := by
  have ht := h.positive
  have he : (G.deficit v : ℝ) ≤ (11/θ*b+β)*k := by
    by_cases hv : v ∈ G.centres
    · exact (h.local_deficit hv).trans (mul_le_mul_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_left (hs v hv) (by positivity)) le_rfl)
        (Nat.cast_nonneg _))
    have h₀ := h.nonneg
    rw [deficit,ite_eq_right hv,Nat.cast_zero]
    positivity
  have hh := u.each
  simp only [le_min_iff] at hh ⊢
  have h₀ := Nat.cast_nonneg (α := ℝ) k
  exact ⟨by linarith only [he,mul_le_mul_of_nonneg_right hh.1 h₀],
    by linarith only [he,mul_le_mul_of_nonneg_right hh.2.1 h₀],
    by linarith only [he,mul_le_mul_of_nonneg_right hh.2.2 h₀]⟩

theorem local_scales (hm : n = m) (hn : 0 ≤ n) (ht : (k:ℝ) = t*n) (hb : 0 ≤ b)
    (hf : ∀ c ∉ G.excluded, κ/3*n ≤ ((G.receivers c).card : ℝ))
    (hg : ∀ v, G.deficit v ≤ g v)
    (hseed : ∀ v, 0 < G.deficit v → t ≤ g v ∨ (G.centres.card : ℝ) ≤ ξ*n/3000) :
    G.Scales g κ θ ω α ρ ξ n k m t := by
  refine ⟨hm,ht,u.large,u.blocks,u.light,u.few,h.sum_deficit u.total hn,deficit_at h u hs hb,
    ?_,h.sum_bound _ (fun _ => h.local_shortage) u.total hn,hf,hg,hseed⟩
  intro v hv
  refine (h.localAt v hv).charge_small.trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ((hs _ hv).trans u.localSize) (by norm_num)) (Nat.cast_nonneg _)

end
end ListEFL.Flow.Matrix.StarGraph
end FlowLocalScales

section FlowDivisionBudget
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}

structure Variation (P : Instance n t) (b β γ θ : ℝ) : Prop where
  order : 2 ≤ n
  copies : 1 ≤ t
  positive : 0 < θ
  fine : θ ≤ 1/4
  small : b ≤ θ/2
  wide : β ≤ θ
  step : (t:ℝ) ≤ β*(t*n:ℕ)
  budget : ∑ v ∈ centres P b, P.variation v ≤ γ*n

variable (h : Variation P b β γ θ) (hr : 2 ≤ r)
    (hej : (J₀.card : ℝ) ≤ β*(t*n:ℕ))

include h hr hej
theorem centre_local (hv : v ∈ centres P b) :
    Local (family ha (blocks P r f g) J₀ θ) v (t*n) t θ (P.variation v) β := by
  have hn : 0 < n := by linarith only [h.order]
  have ht := h.copies
  have hu := (P.variation_bounds hn ht v).1
  have hN : (0:ℝ) < (t*n:ℕ) := by positivity
  refine ⟨hN,h.positive,h.fine,(mem_centres.mp hv).trans h.small,hu,
    h.step.trans (mul_le_mul_of_nonneg_right h.wide hN.le),P.center_card v,
    blocked_degree hr f g hv,?_,?_,rfl,hej⟩
  · rw [star_card hv]
    exact graph_gap h.order ht P v
  have hh := local_distance h.order ht P v
  rw [← whole (part P (graphs P)) hv,sum_image Subtype.val_injective.injOn] at hh
  exact hh

theorem budgets (hb : 0 ≤ β) :
    LocalBudgets (family ha (blocks P r f g) J₀ θ) P.variation (t*n) t θ β γ n := by
  have hc : ((centres P b).card : ℝ) ≤ (n:ℝ) := by
    exact_mod_cast ((card_le_univ _).trans_eq (Fintype.card_fin _))
  exact ⟨h.positive,by linarith only [h.fine],hb,h.step,hc,h.budget,
    fun _ hv => centre_local ha h hr hej hv⟩

variable (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
include hu
theorem tested (hb : 0 ≤ b) (hβ : 0 ≤ β)
    (hg : Next P a f J₀ A m y r b η κ τ d g) (q : Fin n → ℕ)
    (hs : (family ha (blocks P r f g) J₀ θ).SupplyTests q ξ n (t*n:ℕ) t)
    (hq : ∀ v, (family ha (blocks P r f g) J₀ θ).deficit v ≤ q v)
    (hseed : ∀ v, 0 < (family ha (blocks P r f g) J₀ θ).deficit v →
      t ≤ q v ∨ ((centres P b).card : ℝ) ≤ ξ*n/3000) :
    Tested ha (blocks P r f g) J₀ κ θ ω α ρ ξ := by
  have hh := budgets (f := f) (g := g) ha h hr hej hβ
  refine ⟨q,local_scales hh hu (fun _ hv => mem_centres.mp hv) rfl (Nat.cast_nonneg _)
    (Nat.cast_mul _ _) hb ?_ hq hseed,hs⟩
  exact hg.receivers

end
end ListEFL.Flow.Division
end FlowDivisionBudget

section FlowDivisionDense
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)

abbrev frontEdges (P : Instance n t) (b : ℝ) :=
  restrict (part P (graphs P)) (sideRows P b)

theorem front_geometry (P : Instance n t) (b : ℝ) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    Geometry (frontEdges P b) 2 n (t*n:ℕ) :=
  Split.geometry (graph_geometry P hn ht) _

theorem copies (hn : 2 ≤ n) (t : ℕ) : (↑(t*n:ℕ) : ℝ)/n = t := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne']

theorem gap (hcase : P.FractionalCase κ τ) (hb : b < κ) :
    (t:ℝ)*(centres P b).card + κ*(t*n:ℕ) ≤ (↑(t*n:ℕ) : ℝ) := by
  have hh := many_out hcase.1 hb
  have he := congrArg (Nat.cast : ℕ → ℝ)
    (card_sdiff_add_card_eq_card (subset_univ (centres P b)))
  rw [Nat.cast_add,card_univ,Fintype.card_fin] at he
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) t),
    congrArg (fun a => (t:ℝ)*a) he]

include s h in
theorem dense (hb : 2*b ≤ 1/2) (hβ : β ≤ b) (hv : v ∈ centres P b) :
    (family ha E J₀ θ).DenseAt v (2*b) n (t*n:ℕ) t := by
  have hp := s.width.trans hβ
  refine ⟨front_geometry P b h.order h.copies,copies h.order _,by positivity,hb,?_⟩
  rw [star_card hv]
  have hN := Nat.cast_nonneg (α := ℝ) (t*n)
  linarith only [graph_gap h.order h.copies P v,h.step,
    mul_le_mul_of_nonneg_right hβ hN,mul_le_mul_of_nonneg_right (mem_centres.mp hv) hN]

include s in
theorem width_at (hx : 0 < (family ha (blocks P r f g) J₀ θ).deficit x) :
    t < (family ha (blocks P r f g) J₀ θ).width (t*n) x := by
  have hv := is_centre hx
  have hh := charge_width hx (blocked_degree s.rank f g hv)
  unfold StarGraph.charge at hh
  omega

end
end ListEFL.Flow.Division
end FlowDivisionDense

section FlowDivisionTable
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)

abbrev base (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ) :=
  family ha (fun _ => ∅) J₀ θ

abbrev quantities (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ) (v : Fin n) :=
  max 1 ((base ha J₀ θ).width (t*n) v : ℝ)

abbrev bills (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) :=
  (base ha J₀ θ).table D (proportion (centres P b)) t

structure Offers (ha : facing a (centres P b)) (J₀ : Finset P.Colour)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) (θ : ℝ) : Prop where
  subset : ∀ x, ∀ i ∈ through (frontEdges P b) x,
    D x i ⊆ (base ha J₀ θ).original i \ (base ha J₀ θ).frequent x
  size : ∀ x, ∀ i ∈ through (frontEdges P b) x, (D x i).card ≤ (base ha J₀ θ).width (t*n) x

def Affordable (ha : facing a (centres P b)) (J₀ : Finset P.Colour)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) (O : Fin n → Finset P.Colour)
    (θ η ξ : ℝ) :=
  ∀ x ∈ centres P b, t < (base ha J₀ θ).width (t*n) x →
    ∃ δ : ℝ, 2*η ≤ δ ∧
      ((base ha J₀ θ).FullRow D (t*n) t δ θ ξ (t*n:ℕ) x ∨
       (base ha J₀ θ).InnerRow D (t*n) t δ (2*b) ξ (t*n:ℕ) x) ∧
      debit (bills ha J₀ θ D) O x ≤ (δ-2*η)*n*quantities ha J₀ θ x

theorem pos_amount (v : Fin n) : 0 < quantities ha J₀ θ v :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem Offers.cap (ho : Offers ha J₀ D θ) (x : Fin n) (i : ↥(sideRows P b))
    (hi : i ∈ through (frontEdges P b) x) :
    ((D x i).card : ℝ) ≤ quantities ha J₀ θ x :=
  (Nat.cast_le.mpr (ho.size x i hi)).trans (le_max_right _ _)

theorem Offers.chart (ho : Offers ha J₀ D θ) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    Chart (bills ha J₀ θ D) (quantities ha J₀ θ) :=
  table_chart (front_geometry P b hn ht) (copies hn t)
    (proportion_range _) (pos_amount ha) (ho.cap ha) _

include s h in
theorem Offers.full (ho : Offers ha J₀ D θ) (he : 20*b ≤ κ) (hθ : θ ≤ κ)
    (hb : 4*b ≤ θ) (hx : P.FractionalCase κ τ) :
    (family ha (blocks P r f g) J₀ θ).FullTests D (quantities ha J₀ θ)
      (t*n) t (2*b) θ κ ξ n (t*n:ℕ) := by
  refine ⟨front_geometry P b h.order h.copies,copies h.order _,gap hx s.gap,
    by linarith only [he],by linarith only [hb],hθ,by linarith only [h.fine],
    ho.subset,ho.size,?_,?_,?_⟩
  · intro x hx
    have hh : t < (base ha J₀ θ).width (t*n) x := width_at ha s hx
    exact max_eq_right (Nat.one_le_cast.mpr (by omega : 1 ≤ (base ha J₀ θ).width (t*n) x))
  · intro v hv
    exact dense ha s h (by linarith only [s.small])
      (by linarith only [s.graph,s.variation,s.width]) (is_centre hv)
  exact fun _ hv => blocked_degree s.rank f g (is_centre hv)

end
end ListEFL.Flow.Division
end FlowDivisionTable

section FlowDivisionFull
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)

variable (ho : Offers ha J₀ D θ)
    (he : 20*b ≤ κ) (hθ : θ ≤ κ) (hb : 4*b ≤ θ)
    (hc : Affordable ha J₀ D (prior P r f) θ η ξ)
    (hx : P.FractionalCase κ τ)
include s h hu hf ho he hθ hb hc hx

theorem tested_full (hg : Next P a f J₀ (bills ha J₀ θ D) (quantities ha J₀ θ)
    (fun _ => targetAt (centres P b) (2*b)) r b η κ τ d g) :
    Tested ha (blocks P r f g) J₀ κ θ ω α ρ ξ := by
  have hb₀ := s.width.trans (show β ≤ b by linarith only [s.graph,s.variation,s.width])
  let G := family ha (blocks P r f g) J₀ θ
  have h₀ := budgets (f := f) (g := g) ha h s.rank hf.huge s.width
  refine tested ha h s.rank hf.huge hu hb₀ s.width hg (G.width (t*n)) ?_ ?_ ?_
  · obtain ⟨A,ha₁,ht⟩ := hg.control
    have ht' := Offers.full (ξ := ξ) (f := f) (g := g) ha s h ho he hθ hb hx
    apply ht'.from_control (U₂ := prior P r f) ha₁ _ (pos_amount ha) (Offers.cap ha ho)
      (show 0 ≤ 2*η by linarith only [s.param.positive]) ht
    · intro x hi
      exact hc x (is_centre hi) (width_at ha s hi)
    intro w
    exact (union_comm _ _).subset
  · intro x
    by_cases hi : 0 < G.deficit x
    · exact (h₀.localAt x (is_centre hi)).deficit_le
    exact (Nat.eq_zero_of_not_pos hi).le.trans (Nat.zero_le _)
  exact fun x hx => Or.inl (width_at ha s hx).le

omit h hu hf ho he hθ hb hc hx in
theorem full (hs : Fixed κ d ζ ξ) :
    ∃ k : ℝ, ∀ {n t : ℕ} {θ γ ω α ρ χ : ℝ}, k ≤ n → 4 ≤ n → 20*b ≤ κ → 4*b ≤ θ → θ ≤ κ →
      Numerical κ θ d ω α ρ χ (κ/100*τ*b) ζ n (t*n:ℕ) →
      Allowance θ β γ b α ρ ω ξ n (t*n:ℕ) →
      ∀ (P : Instance n t) (a : Ends (part P (graphs P))) (ha : facing a (centres P b))
        (f : P.Row → P.Colour) (J₀ : Finset P.Colour)
        (D : Fin n → ↥(sideRows P b) → Finset P.Colour),
        Variation P b β γ θ → P.FractionalCase κ τ → Early P f J₀ r σ κ β →
        Offers ha J₀ D θ → Affordable ha J₀ D (prior P r f) θ η ξ → P.Solved := by
  obtain ⟨k,hk⟩ := Division.complete s hs
  refine ⟨k,?_⟩
  intro n t θ γ ω α ρ χ hn hn' he hb hθ ht hu P a ha f J D h hx hf ho hc
  have h₀ := s.width.trans (show β ≤ b by linarith only [s.graph,s.variation,s.width])
  apply hk hn hn' h.copies (by linarith only [hb,h₀]) ht P a ha f J _ _
    (fun _ => targetAt (centres P b) (2*b)) hx hf (Offers.chart ha ho h.order h.copies)
  · intro x v
    unfold targetAt
    split <;> linarith only [s.small]
  · intro x v
    exact le_rfl
  exact fun _ => tested_full ha s h hu hf ho he hθ hb hc hx

end
end ListEFL.Flow.Division
end FlowDivisionFull

section FlowDivisionTiny
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}

def short (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ) (x : Fin n) :=
  (base ha J₀ θ).width (t*n) x - t

def before (ha : facing a (centres P b)) (θ : ℝ) (x : Fin n) :=
  (base ha ∅ θ).common (t*n:ℕ) θ t x

def radius (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ) (x : Fin n) :=
  short ha J₀ θ x + ((before ha θ x).card - t*n) + (t*n - (before ha θ x).card)

def amount (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ) (x : Fin n) :=
  max 1 (4*(radius ha J₀ θ x : ℝ))

abbrev rawBill (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) := (base ha J₀ θ).table D (fun _ => 1) t

def fresh (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ)
    (x : Fin n) (i : ↥(sideRows P b)) :=
  ((base ha J₀ θ).original i \ before ha θ x) \ J₀

structure Chosen (ha : facing a (centres P b)) (J₀ : Finset P.Colour)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) (θ : ℝ) : Prop where
  outside : ∀ x i, D x i ⊆ fresh ha J₀ θ x i
  size : ∀ x i, (D x i).card = min (4*radius ha J₀ θ x) (fresh ha J₀ θ x i).card

theorem select (J₀ : Finset P.Colour) (θ : ℝ) : ∃ D, Chosen ha J₀ D θ := by
  have he (x : Fin n) (i : ↥(sideRows P b)) := exists_subset_card_eq
    (min_le_right (4*radius ha J₀ θ x) (fresh ha J₀ θ x i).card)
  choose D hD hh using he
  exact ⟨D,hD,hh⟩

theorem scale_eq (x : Fin n) : (radius ha J₀ θ x : ℝ) =
    (short ha J₀ θ x : ℝ) + |((before ha θ x).card : ℝ) - (↑(t*n:ℕ) : ℝ)| := by
  unfold radius
  rcases le_total (before ha θ x).card (t*n) with hh|hh
  · rw [Nat.sub_eq_zero_of_le hh,Nat.add_zero,Nat.cast_add,Nat.cast_sub hh,
      abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hh))]
    ring
  rw [Nat.sub_eq_zero_of_le hh,Nat.add_zero,Nat.cast_add,Nat.cast_sub hh,
    abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hh))]

theorem amount_pos (x : Fin n) : 0 < amount ha J₀ θ x :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem Chosen.cap (hc : Chosen ha J₀ D θ) (x : Fin n) (i : ↥(sideRows P b))
    (_ : i ∈ through (frontEdges P b) x) : ((D x i).card : ℝ) ≤ amount ha J₀ θ x := by
  rw [hc.size]
  apply le_trans _ (le_max_right _ _)
  exact_mod_cast min_le_left (4*radius ha J₀ θ x) (fresh ha J₀ θ x i).card

end
end ListEFL.Flow.Division
end FlowDivisionTiny

section FlowDivisionVolume
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}

structure Tiny (ha : facing a (centres P b)) (J₀ : Finset P.Colour)
    (O : Fin n → Finset P.Colour) (K : P.Colour → Finset (Fin n)) (θ ξ η μ : ℝ) : Prop where
  low : 0 < ξ
  few : ((centres P b).card : ℝ) ≤ ξ*n/3000
  small : b ≤ ξ
  dense : 4*b ≤ θ
  volume : 100*(2*ξ) ≤ μ
  bound : μ ≤ θ/4
  slim : 8*η ≤ ξ
  codegree : CodegreeLE K J₀ t
  pair : Few.PairVolume K J₀ μ
  prior : ∀ c ∈ J₀, ∀ w, c ∈ O w ↔ w ∈ K c
  loss : ∀ v ∈ centres P b, ∑ i ∈ through (frontEdges P b) v,
    Few.cost ((base ha J₀ θ).original i) (before ha θ v) J₀ ≤ (2*ξ)*(t*n:ℕ)

theorem at_excluded (hg : Next P a f J₀ A m y r b η κ τ d g) (hc : c ∈ J₀) (v : Fin n) :
    c ∈ blocks P r f g v ↔ c ∈ prior P r f v := by
  refine ⟨fun he => (mem_union.mp he).resolve_right ?_,mem_union_left _⟩
  intro hi
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact (mem_sdiff.mp (hg.listed i)).2 hc

variable (hd : Chosen ha J₀ D θ) (hs : Tiny ha J₀ (prior P r f) K θ ξ η μ)
  (hg : Next P a f J₀ A m y r b η κ τ d g)
include s h hd hs hg

theorem few_star (hx : 0 < (family ha (blocks P r f g) J₀ θ).deficit x) :
    Few.Star (through (frontEdges P b) x) ((base ha J₀ θ).other x)
      (base ha J₀ θ).original K (blocks P r f g) (before ha θ x) J₀ (D x)
      (t*n) t (short ha J₀ θ x) (radius ha J₀ θ x) μ (2*ξ) := by
  have hv : x ∈ centres P b := is_centre hx
  have gt := front_geometry P b h.order h.copies
  have hw : t < (base ha J₀ θ).width (t*n) x := width_at ha s hx
  have hn := h.order
  have hq := dense (J₀ := J₀) (E := blocks P r f g) ha s h
    (by linarith only [s.small]) (by linarith only [s.width,s.graph,s.variation]) hv
  refine ⟨hn,rfl,?_,Nat.cast_le (α := ℝ) |>.mp (gt.degree x),?_,
    fun i _ => P.exactLists i.val.val,hs.codegree,hs.pair,
    fun c hc w => (at_excluded hg hc w).trans (hs.prior c hc w),?_,scale_eq ha x,
    by linarith only [hs.low],hs.volume,by linarith only [hs.bound,h.fine],
    hs.loss x hv,fun i _ => hd.outside x i,fun i _ => hd.size x i⟩
  · linarith only [hq.large,mul_le_mul_of_nonneg_right hs.small gt.Np.le]
  · intro w
    have he := towards_t gt (copies hn t) (base ha J₀ θ) x w
    simp only [StarGraph.towards,mem_singleton] at he
    exact_mod_cast he
  change ((base ha J₀ θ).frequent x).card + t + short ha J₀ θ x = t*n
  unfold short
  unfold width at hw ⊢
  omega

omit h hd hs hg in
theorem amount_exact (hx : 0 < (family ha (blocks P r f g) J₀ θ).deficit x) :
    amount ha J₀ θ x = 4*(radius ha J₀ θ x : ℝ) := by
  have hw : t < (base ha J₀ θ).width (t*n) x := width_at ha s hx
  have h₀ : 1 ≤ radius ha J₀ θ x := by unfold radius short; omega
  exact max_eq_right (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr h₀])

omit h hd hs hg in
theorem charge_two (v : Fin n) :
    (family ha (blocks P r f g) J₀ θ).deficit v ≤ 2*radius ha J₀ θ v := by
  by_cases hv : 0 < (family ha (blocks P r f g) J₀ θ).deficit v
  · have he := charge_width hv (blocked_degree s.rank f g (is_centre hv))
    have hh : (family ha (blocks P r f g) J₀ θ).deficit v + t ≤
        (base ha J₀ θ).width (t*n) v :=
      le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) he
    unfold radius short
    omega
  exact (Nat.eq_zero_of_not_pos hv).le.trans (Nat.zero_le _)

end
end ListEFL.Flow.Division
end FlowDivisionVolume

section FlowDivisionFew
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}

def Cheap (ha : facing a (centres P b)) (J₀ : Finset P.Colour)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) (O : Fin n → Finset P.Colour)
    (θ ξ : ℝ) :=
  ∀ x ∈ centres P b, t < (base ha J₀ θ).width (t*n) x →
    debit (rawBill ha J₀ θ D) O x ≤ ξ/4*n*amount ha J₀ θ x

variable (hd : Chosen ha J₀ D θ) (hs : Tiny ha J₀ (prior P r f) K θ ξ η μ)
    (he : Cheap ha J₀ D (prior P r f) θ ξ)
include s h hu hf hd hs he

theorem tested_few (hg : Next P a f J₀ (rawBill ha J₀ θ D) (amount ha J₀ θ)
    (fun _ _ => 2/5) r b η κ τ d g) :
    Tested ha (blocks P r f g) J₀ κ θ ω α ρ ξ := by
  have hb₀ := s.width.trans (show β ≤ b by linarith only [s.graph,s.variation,s.width])
  let G := family ha (blocks P r f g) J₀ θ
  refine tested ha h s.rank hf.huge hu hb₀ s.width hg (fun v => 2*radius ha J₀ θ v)
    ?_ (charge_two ha s) (fun _ _ => Or.inr hs.few)
  obtain ⟨A,ha₁,ht⟩ := hg.control
  have gt := front_geometry P b h.order h.copies
  apply few_from_control (G₀ := G) (D₀ := D) (N₀ := t*n) (t := t)
    (η := 2*b) (θ := θ) (β := μ) (ε := ξ/2) (U₂ := prior P r f) gt rfl ha₁
    (fun _ => (union_comm _ _).subset) (amount_pos ha) (Chosen.cap ha hd) ht hs.few
    (by linarith only [hs.dense]) (by linarith only [h.fine])
    (by linarith only [hs.volume,hs.bound,hs.low]) (by linarith only [hs.low])
    (by linarith only [hs.slim,hs.low])
  · intro x hx
    apply le_trans (he x (is_centre hx) (width_at ha s hx))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hs.slim]) (Nat.cast_nonneg _)) (amount_pos ha _).le
  intro x hx
  exact ⟨dense ha s h (by linarith only [s.small])
    (by linarith only [s.width,s.graph,s.variation]) (is_centre hx),
    short ha J₀ θ x,radius ha J₀ θ x,K,rfl,blocked_degree s.rank f g (is_centre hx),
    rfl,amount_exact ha s hx,few_star ha s h hd hs hg hx⟩

omit h hu hf hd hs he in
theorem few (hζ : Fixed κ d ζ ξ) :
    ∃ k : ℝ, ∀ {n t : ℕ} {θ γ ω α ρ χ μ : ℝ}, k ≤ n → 4 ≤ n →
      Numerical κ θ d ω α ρ χ (κ/100*τ*b) ζ n (t*n:ℕ) →
      Allowance θ β γ b α ρ ω ξ n (t*n:ℕ) →
      ∀ (P : Instance n t) (a : Ends (part P (graphs P))) (ha : facing a (centres P b))
        (f : P.Row → P.Colour) (J₀ : Finset P.Colour)
        (D : Fin n → ↥(sideRows P b) → Finset P.Colour) (K : P.Colour → Finset (Fin n)),
        Variation P b β γ θ → P.FractionalCase κ τ → Early P f J₀ r σ κ β →
        Chosen ha J₀ D θ → Tiny ha J₀ (prior P r f) K θ ξ η μ →
        Cheap ha J₀ D (prior P r f) θ ξ → P.Solved := by
  obtain ⟨k,hk⟩ := Division.complete s hζ
  refine ⟨k,?_⟩
  intro n t θ γ ω α ρ χ μ hn hn' ht hu P a ha f J D K h hx hf hd hs he
  have hc : Chart (rawBill ha J θ D) (amount ha J θ) :=
    table_chart (front_geometry P b h.order h.copies) (copies h.order t)
      (fun _ => ⟨zero_le_one,le_rfl⟩) (amount_pos ha) (Chosen.cap ha hd) (base ha J θ)
  apply hk hn hn' h.copies (by linarith only [hs.dense,h.positive]) ht P a ha f J _ _
    (fun _ _ => 2/5) hx hf hc
  · intro x v
    norm_num
  · intro x v
    split <;> linarith only [s.small]
  exact fun _ => tested_few ha s h hu hf hd hs he

end
end ListEFL.Flow.Division
end FlowDivisionFew
