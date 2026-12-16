module

public import ListEFL.ExchangePaths
public import ListEFL.CentreRepairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowNext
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ} {w z x : V} {j₀ : I}
variable (f : G.Exchange R B S P Q β τ i j c a)
include f

theorem Exchange.fresh_row (h : G.Progress R B S P Q β τ) : (i,a) ∉ P :=
  fun hx => f.hole (row_iff.mpr ⟨a,h.holes hx⟩)

theorem Exchange.sender (h : G.Progress R B S P Q β τ) (hv : v ∈ G.centres) :
    (atVertex H (insert (j,c) Q) v).card ≤ (atVertex H (insert (i,a) P) v).card := by
  have he : v ∈ H j ↔ v ∈ H i := by
    rw [G.shape,G.shape,mem_insert,mem_singleton,mem_insert,mem_singleton,f.same]
    have h₀ : v ≠ G.right j := fun hx => f.away (hx ▸ hv)
    have h₁ : v ≠ G.right i := fun hx => f.cross (hx ▸ hv)
    simp [h₀,h₁]
  simp only [at_insert,he]
  split
  · have hn : (i,a) ∉ atVertex H P v := fun hx => f.fresh_row h (atVertex_iff.mp hx).2
    rw [card_insert_of_notMem hn]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (h.senders v hv) _)
  exact h.senders _ hv

theorem Exchange.progress (h : G.Progress R B S P Q β τ) :
    G.Progress R B (swapped S i j c a) (insert (i,a) P) (insert (j,c) Q) β τ := by
  have hm : B ∪ P ∪ Q ⊆ S := union_subset (union_subset h.fixed h.holes) h.helpers
  have hs := swapped_sub hm f.movable i a c
  refine ⟨f.legal h.legal,?_,?_,?_,?_,?_,?_,fun _ hv => (h.keep _ hv).trans (f.retains hv),
    ?_,name_step h.uses f.colour i,fun _ hv => f.limit h hv,fun _ hv => f.sender h hv,?_⟩
  · exact fun _ he => hs (mem_union_left _ (mem_union_left _ he))
  · exact insert_subset (mem_insert_self _ _) (fun _ he => hs (mem_union_left _ (mem_union_right _ he)))
  · exact insert_subset (mem_insert_of_mem (mem_insert_self _ _)) fun _ he => hs (mem_union_right _ he)
  · intro e he
    rcases mem_insert.mp he with rfl|hx
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_insert_self _ _)))
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_union_right _ (mem_union_right _ (mem_insert_self _ _))
    exact (union_subset_union Subset.rfl
      (union_subset_union (union_subset_union Subset.rfl (subset_insert _ _))
        (subset_insert _ _))) (h.only (mem_erase.mp hx).2)
  · rw [rows,image_insert]
    exact insert_subset (h.fresh_hole f.hole) h.fresh
  · rw [swapped_rows f.helper,h.domain]
    simp only [rows,image_insert,union_insert]
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact f.demand
    exact h.need _ he
  rw [card_insert_of_notMem (f.fresh_row h)]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right h.count _)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowNext

section FlowFill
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ} {w z x : V} {j₀ : I}

variable (D : Geometry H 2 n N) (ht : G.Initial M T κ d n N)
    (p : G.Prepared M T R B F β b₀) (hi : G.internal ⊆ rows (R ∪ B))
    (hb : G.CrossBudget b₀ β τ d ζ L₀ κ n N) (hc : G.Capacity M)
include D ht p hi hb hc

theorem fill_one (h : G.Progress R B S P Q β τ) (hn : i ∉ rows S) :
    ∃ S' P' Q', G.Progress R B S' P' Q' β τ ∧ rows S' = insert i (rows S) := by
  rcases G.cases i with hx|hx|hx
  · exact (hn (h.old (hi hx))).elim
  · obtain ⟨a,ha,hf,hu⟩ := Progress.exceptional p h hb hx ht
    exact ⟨_,_,_,h.direct hn ha hf hu,by rw [rows,image_insert]; rfl⟩
  obtain ⟨j,c,a,he⟩ := Progress.exchange p h hb D hx hn ht hc
  exact ⟨_,_,_,he.progress h,swapped_rows he.helper i c⟩

theorem fill_crossing :
    ∃ S P Q, G.Progress R B S P Q β τ ∧ rows S = univ := by
  suffices hh : ∀ A : Finset I, ∃ S P Q, G.Progress R B S P Q β τ ∧ A ⊆ rows S by
    obtain ⟨S,P,Q,h,hx⟩ := hh univ
    exact ⟨S,P,Q,h,Subset.antisymm (subset_univ _) hx⟩
  intro A
  induction A using Finset.induction_on with
  | empty =>
    have hx : 0 ≤ β := by linarith only [hb.names]
    exact ⟨_,_,_,start_progress p hx hb.places.le,empty_subset _⟩
  | @insert i A _ ih =>
    obtain ⟨S,P,Q,h,ha⟩ := ih
    by_cases hx : i ∈ rows S
    · exact ⟨S,P,Q,h,insert_subset hx ha⟩
    obtain ⟨S',P',Q',hs,he⟩ := fill_one D ht p hi hb hc h hx
    exact ⟨S',P',Q',hs,by rw [he]; exact insert_subset_insert _ ha⟩

theorem correct (he : ∀ v ∉ G.centres, 2*b₀ v+τ+1 ≤ η*N) :
    ∃ S, Legal G S ∧ M ⊆ S ∧ rows S = univ ∧
      ∀ v ∉ G.centres, ((taken H S v \ taken H T v).card : ℝ) ≤ η*N := by
  obtain ⟨S,P,Q,h,hs⟩ := fill_crossing D ht p hi hb hc
  exact ⟨S,h.legal,p.fixed.trans h.fixed,hs,fun v hv =>
    (Progress.at_receiver p h hv).trans (he v hv)⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFill

section FlowMargins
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ} {w z x : V} {j₀ : I}

/-- Normalised inequalities used for the corrections.  The parameters
α and ρ bound aggregate costs and the proportion of special names. -/
structure Margins (κ θ d ω α ρ η n N : ℝ) : Prop where
  gap : 0 < κ
  small : κ ≤ 1/10
  omega : ω = κ^3/10000000
  fine : 1200*θ ≤ κ
  large : N/n ≤ θ*N
  threshold : 2 ≤ ω*n
  capacity : 1 ≤ η/10*N
  pos : 0 < η
  close : η ≤ ω
  nonneg : 0 ≤ d
  round : d ≤ α
  few : 120*α ≤ ρ*ω
  request : ρ ≤ θ*ω
  total : 360*ρ ≤ ω*η

structure Sparse (G : StarGraph H C) (M : Finset (I × C)) (κ θ ω α ρ n N : ℝ) : Prop where
  legal : Legal G M
  capacity : G.Capacity M
  total : (M.card : ℝ) ≤ α*n*N
  centre : ∀ v ∈ G.centres, ((atVertex H M v).card : ℝ) ≤ ω*N
  tiny : ∀ v ∈ G.centres, ((atVertex H M v).card : ℝ) ≤ θ*N
  receiver : ∀ v ∉ G.centres, ((atVertex H M v).card : ℝ) ≤ ρ*N
  penalty : ∀ v ∈ G.centres, G.penalty v*(8/N) ≤ 8*ω*N
  shortage : ∑ v ∈ G.centres, G.shortage N v ≤ α*n*N
  reserved : ∀ c ∉ G.excluded, κ/20*n ≤ ((G.reserve M c).card : ℝ)

namespace Margins
variable (m : Margins κ θ d ω α ρ η n N)
include m
theorem op : 0 < ω := m.pos.trans_le m.close
theorem ap : 0 ≤ α := m.nonneg.trans m.round

theorem rp : 0 ≤ ρ := by
  apply nonneg_of_mul_nonneg_left _ m.op
  exact (mul_nonneg (by norm_num) m.ap).trans m.few

theorem compare : 100*ω < κ/60 ∧ 100*ω < κ^2/25 ∧ ω ≤ 1 := by
  have hp := m.gap
  have hn : κ ≤ 1 := by linarith only [m.small]
  have h₂ := mul_le_mul_of_nonneg_right hn hp.le
  have h₃ := mul_le_mul_of_nonneg_right hn (sq_nonneg κ)
  rw [m.omega]
  constructor
  · linarith only [hp,h₂,h₃]
  constructor
  · linarith only [sq_pos_of_pos hp,h₃]
  linarith only [hn,h₂,h₃]

theorem parameters : 120*α ≤ ρ ∧ 360*ρ ≤ η ∧ 360*ρ ≤ ω^2 := by
  have ht := m.compare.2.2
  refine ⟨m.few.trans (mul_le_of_le_one_right m.rp ht),m.total.trans
    (mul_le_of_le_one_left m.pos.le ht),?_⟩
  rw [sq]
  exact m.total.trans (mul_le_mul_of_nonneg_left m.close m.op.le)

theorem separate (hn : 0 < n) (hp : 0 < N) : ρ ≤ θ ∧ 0 < θ := by
  have ht : 0 < θ := pos_of_mul_pos_left ((div_pos hp hn).trans_le m.large) hp.le
  exact ⟨m.request.trans (mul_le_of_le_one_right ht.le m.compare.2.2),ht⟩
end Margins

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowMargins

section FlowRare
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ} {w z x : V} {j₀ : I}
variable (D : Geometry H 2 n N) (m : Margins κ θ d ω α ρ η n N)
    (s₀ : G.Sparse M κ θ ω α ρ n N)

include D m s₀
theorem rare (h : G.Initial M T κ d n N) :
    ((G.special M T (ω*n)).card : ℝ) ≤ ρ*N := by
  have hp := D.np
  have hn := D.Np
  have ho := m.op
  have ha := special_cost D h s₀.legal m.nonneg (mul_nonneg ho.le hp.le)
  apply le_of_mul_le_mul_right _ (mul_pos ho hp)
  have hx := mul_le_mul_of_nonneg_right m.round (mul_nonneg hp.le hn.le)
  have hy := mul_le_mul_of_nonneg_right m.few (mul_nonneg hp.le hn.le)
  linarith only [ha,s₀.shortage,s₀.total,hx,hy]

theorem requests (h : G.Initial M T κ d n N) (hg : G.Premises W κ θ d n N) :
    G.Requests M T (G.special M T (ω*n)) θ κ (ω*n) n N := by
  have hx := rare D m s₀ h
  have hr := (m.separate D.np D.Np).1
  refine ⟨D,h.matching,s₀.legal,s₀.tiny,hg.many,?_,m.large,m.fine,mul_pos m.op D.np,
    hx.trans (mul_le_mul_of_nonneg_right hr D.Np.le),?_⟩
  · rintro c _ ⟨v,hv⟩
    obtain ⟨hv,hh⟩ := mem_filter.mp hv
    exact s₀.reserved _ (disjoint_left.mp (hg.active v hv) (mem_sdiff.mp (mem_sdiff.mp hh).1).1)
  have hy := mul_le_mul_of_nonneg_right m.request (mul_nonneg D.np.le D.Np.le)
  linarith only [hy,mul_le_mul_of_nonneg_right hx D.np.le]

variable (hf : (F.card : ℝ) ≤ ρ*N)
include hf
theorem initial_size :
    20*(M.card : ℝ)+2*F.card*n+65*d*n*N ≤ 3*ρ*n*N := by
  have hh := mul_nonneg D.np.le D.Np.le
  have hx := mul_le_mul_of_nonneg_right m.parameters.1 hh
  have hy := mul_le_mul_of_nonneg_right m.round hh
  linarith only [hx,hy,mul_le_mul_of_nonneg_right hf D.np.le,s₀.total,
    mul_nonneg m.ap hh]

theorem initial_point (v : V) :
    cost H M F d n N v ≤ 2*((atVertex H M v).card : ℝ)+3*ρ*N := by
  have hm := div_le_div_of_nonneg_right s₀.total D.np.le
  have hn := D.np
  rw [show α*n*N/n = α*N by field_simp] at hm
  unfold cost
  have ha := mul_le_mul_of_nonneg_right m.parameters.1 D.Np.le
  have hb := mul_le_mul_of_nonneg_right m.round D.Np.le
  linarith only [hm,hf,ha,hb,mul_nonneg m.ap D.Np.le,
    show (M.card : ℝ)*16/n = M.card/n*16 by ring]

theorem initial_local (hv : v ∈ G.centres) : cost H M F d n N v ≤ 4*ω*N := by
  have hx := m.parameters.2.1.trans m.close
  linarith only [initial_point D m s₀ hf v,s₀.centre _ hv,
    mul_le_mul_of_nonneg_right hx D.Np.le,mul_nonneg m.rp D.Np.le]

theorem initial_remote (hv : v ∉ G.centres) : cost H M F d n N v ≤ 5*ρ*N := by
  linarith only [initial_point D m s₀ hf v,s₀.receiver _ hv]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowRare

section FlowAfterBounds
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ} {w z x : V} {j₀ : I}
variable (D : Geometry H 2 n N) (m : Margins κ θ d ω α ρ η n N)
    (s₀ : G.Sparse M κ θ ω α ρ n N)
variable (hf : (F.card : ℝ) ≤ ρ*N)
    (hl : ∀ v ∈ G.centres, b₀ v ≤ 3*cost H M F d n N v)
    (hr : ∀ v ∉ G.centres, b₀ v ≤ 2*cost H M F d n N v+η/10*N+1)
    (ht : (∑ v, b₀ v) ≤ 6*(20*(M.card : ℝ)+2*F.card*n+65*d*n*N))
include D m s₀ hf

theorem first_budget : G.InternalBudget (cost H M F d n N) (η/10*N) ω κ n N := by
  have hh := mul_nonneg D.np.le D.Np.le
  have hx := (cost_total D s₀.legal F m.nonneg).trans (initial_size D m s₀ hf)
  refine ⟨lt_of_lt_of_le zero_lt_one m.capacity,?_,?_⟩
  · linarith only [hx,mul_le_mul_of_nonneg_right m.total hh,mul_nonneg m.rp hh]
  intro v hv
  linarith only [initial_local D m s₀ hf hv,mul_lt_mul_of_pos_right m.compare.2.1 D.Np,
    mul_pos m.op D.Np]

include hr in
theorem remote_bound (hv : v ∉ G.centres) : 2*b₀ v+η/10*N+1 ≤ η*N := by
  linarith only [hr v hv,initial_remote D m s₀ hf hv,
    mul_le_mul_of_nonneg_right m.parameters.2.1 D.Np.le,m.capacity,mul_nonneg m.rp D.Np.le]

include hl in
theorem sender_bound (hv : v ∈ G.centres) : b₀ v ≤ 12*ω*N := by
  linarith only [hl v hv,initial_local D m s₀ hf hv]

include hl hr ht in
theorem second_budget : G.CrossBudget b₀ (ω*n) (η/10*N) d ω (ω*N) κ n N := by
  have hh := mul_nonneg D.np.le D.Np.le
  have hx := initial_size D m s₀ hf
  have hu := mul_le_mul_of_nonneg_right m.close D.Np.le
  have ho := mul_pos m.op D.Np
  refine ⟨m.threshold,lt_of_lt_of_le zero_lt_one m.capacity,?_,?_,?_,?_⟩
  · linarith only [hx,ht,mul_le_mul_of_nonneg_right m.parameters.2.2 hh,mul_nonneg m.rp hh]
  · linarith only [hx,ht,mul_le_mul_of_nonneg_right m.total hh]
  · intro i hi
    have hw := G.right_out (mem_sdiff.mp hi).2
    have hd : d ≤ ω := by
      linarith only [m.parameters.1,m.parameters.2.1,m.ap,m.rp,m.round,m.close]
    linarith only [sender_bound D m s₀ hf hl (G.fromCentre i),remote_bound D m s₀ hf hr hw,
      s₀.penalty _ (G.fromCentre i),hu,ho,mul_le_mul_of_nonneg_right hd D.Np.le,
      mul_lt_mul_of_pos_right m.compare.1 D.Np]
  intro i hi
  have hw := G.right_out (fun ha => (mem_sdiff.mp hi).2 (mem_union_left _ ha))
  have hn := D.np
  rw [show 12*(ω*n)*(N/n) = 12*ω*N by field_simp]
  have he : κ^3/100000 = 100*ω := by rw [m.omega]; ring
  rw [he]
  linarith only [sender_bound D m s₀ hf hl (G.fromCentre i),remote_bound D m s₀ hf hr hw,hu,ho]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowAfterBounds

section FlowFinishCentres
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ} {w z x : V} {j₀ : I}
variable (D : Geometry H 2 n N) (m : Margins κ θ d ω α ρ η n N)
    (s₀ : G.Sparse M κ θ ω α ρ n N)

include D m s₀ in
theorem finish_centres (h : G.Initial M T κ d n N) (hg : G.Premises W κ θ d n N) :
    ∃ S, Legal G S ∧ M ⊆ S ∧ rows S = univ ∧
      ∀ v ∉ G.centres, ((taken H S v \ taken H T v).card : ℝ) ≤ η*N := by
  have hf := rare D m s₀ h
  have hq := requests D m s₀ h hg
  have hi := first_budget D m s₀ hf
  obtain ⟨R,B,b,hp,he,hl,hr,ht⟩ := close_inside h m.nonneg hq m.threshold rfl hi
  exact correct D h hp he (second_budget D m s₀ hf hl hr ht)
    s₀.capacity (fun _ hv => remote_bound D m s₀ hf hr hv)

variable {X : Type} [Fintype X] [DecidableEq X] {D₀ : X → Finset V} {L₀' : X → Finset C}

/-- Compatible colourings of the two parts of the graph. -/
def Solved (G : StarGraph H C) (M : Finset (I × C)) (D : X → Finset V) (L : X → Finset C) :=
  ∃ (f : I → C) (g : X → C), (∀ i, f i ∈ G.available i) ∧ (∀ i, g i ∈ L i) ∧
    (∀ e ∈ M, f e.1 = e.2) ∧
    (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
    (∀ i j, i ≠ j → (D i ∩ D j).Nonempty → g i ≠ g j) ∧
    ∀ i j, (H i ∩ D j).Nonempty → f i ≠ g j

omit [Fintype X] [DecidableEq X] [Fintype V] in
theorem final_assignment (hs : Legal G S) (hm : M ⊆ S) (he : rows S = univ)
    (g : X → C) (hg : ∀ i, g i ∈ L₀' i) (hu : ∀ i, ∀ v ∈ D₀ i, g i ∉ taken H S v)
    (hp : ∀ i j, i ≠ j → (D₀ i ∩ D₀ j).Nonempty → g i ≠ g j) :
    G.Solved M D₀ L₀' := by
  choose f hf using fun i : I => row_iff.mp (show i ∈ rows S by rw [he]; exact mem_univ _)
  refine ⟨f,g,fun i => hs.allowed _ (hf i),hg,?_,?_,hp,?_⟩
  · intro e hx
    exact congrArg Prod.snd (unique hs.match_rows (hf e.1) (hm hx) rfl)
  · rintro i j hn ⟨v,hv⟩ ha
    exact hn (congrArg Prod.fst (hs.match_rows _ (hf i) _ (hf j) (.inr (v,f i))
      (occ.mpr ⟨(mem_inter.mp hv).1,rfl⟩) (occ.mpr ⟨(mem_inter.mp hv).2,ha⟩)))
  rintro i j ⟨v,hv⟩ ha
  exact hu j v (mem_inter.mp hv).2 (taken_iff.mpr ⟨i,(mem_inter.mp hv).1,ha ▸ hf i⟩)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFinishCentres

section FlowGraphSolved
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ} {w z x : V} {j₀ : I}

/-- Sections 7.6 to 7.8 with explicit finite bounds. The order threshold
depends only on κ, d and ε. -/
theorem solve (hκ : 0 < κ) (hd : 0 < d) (hd' : d ≤ 1/4)
    (he : 0 < ε) (he' : ε ≤ 1/20) :
    ∃ n₀ : ℝ, ∀ n N θ ω α ρ η : ℝ, n₀ ≤ n →
      ∀ (I X V C : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
        [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype C] [DecidableEq C]
        (H : I → Finset V) (G : StarGraph H C) (W : I → C → ℝ) (M : Finset (I × C))
        (D : X → Finset V) (_ : Ends D) (L : X → Finset C) (p : X → C → ℝ),
        Geometry H 2 n N → 4 ≤ Fintype.card V → (Fintype.card C : ℝ) ≤ n*N →
        Premises G W κ θ d n N → Tolerances κ θ d n N → Remainder G W D L p κ d ε n N →
        Margins κ θ d ω α ρ η n N → G.Sparse M κ θ ω α ρ n N →
        d+65*d*maxWeight κ+2*η*maxWeight κ ≤ ε/2 → G.Solved M D L := by
  obtain ⟨n₀,h₀⟩ := round_centres hκ hd hd' he he'
  refine ⟨n₀,?_⟩
  intro n N θ ω α ρ η hn I X V C _ _ _ _ _ _ _ _ _ H G W M D A L p hg hv hc hw ht hs m hM herr
  obtain ⟨T,hi,hf⟩ := h₀ n N θ η hn _ _ _ _ H G W M D A L p hg hv hc hw ht hs m.pos.le herr
  obtain ⟨S,hl,hm,hr,hc⟩ := finish_centres hg m hM hi hw
  obtain ⟨g,hg,hu,hp⟩ := hf (taken H S) (fun i v hv => hc v (hs.outside i v hv))
  exact final_assignment hl hm hr g hg hu hp

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowGraphSolved

section ExchangeTrials
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]
    {n t a h k K m b l q : ℕ} {v w : V} {i : I} {c : C}
variable (D : Data I V C) (M : Finset (I × C))

/-- Rows need not be free before the test. Each pair offers at most t rows
and each row offers at most 4q useful names. -/
structure Offers (x : V) (B : Finset C) (t q : ℕ) (W : Finset I) (f : I → V)
    (N : I → Finset C) : Prop where
  diff : ∀ i ∈ W, x ≠ f i
  edge : ∀ i ∈ W, D.edge i = {x,f i}
  pair : ∀ y, (W.filter fun i => f i = y).card ≤ t
  listed : ∀ i ∈ W, N i ⊆ D.allowed i
  useful : ∀ i ∈ W, N i ⊆ D.useful x \ B
  cap : ∀ i ∈ W, (N i).card ≤ 4*q

variable {W : Finset I} {f : I → V} {N : I → Finset C} {B : Finset C}

omit [DecidableEq I] in
theorem assigned_bound (ho : Offers D v B t q W f N) :
    (W.filter fun i => ¬free M i).card ≤ degree D M v := by
  refine le_trans (b := ((incident D M v).image Prod.fst).card) (card_le_card ?_) card_image_le
  intro i hi
  obtain ⟨hw,hn⟩ := mem_filter.mp hi
  obtain ⟨c,hc⟩ := not_forall.mp hn
  exact mem_image.mpr ⟨(i,c),mem_filter.mpr ⟨not_not.mp hc,by simp [ho.edge i hw]⟩,rfl⟩

variable [Fintype V]
omit [DecidableEq I] in
theorem count_offers (ho : Offers D v B t q W f N)
    {R : Finset C} {T : Finset V} {U : C → Finset V} {A : V → Finset C}
    (hU : ∀ c ∈ R, (U c).card ≤ k)
    (hh : ∀ i ∈ W, ∀ c ∈ N i, free M i → f i ∉ T → (c ∈ R → f i ∉ U c) → c ∈ A (f i)) :
    ∑ i ∈ W, (N i).card ≤
      (degree D M v + t*T.card)*(4*q) + t*k*R.card + t*(∑ w, (A w).card) := by
  have he (i) (hi : i ∈ W) : (N i).card ≤
      (if ¬free M i then 4*q else 0) + (if f i ∈ T then 4*q else 0) +
      (R.filter fun c => f i ∈ U c).card + (A (f i)).card := by
    have hb := ho.cap i hi
    by_cases hf : free M i
    · by_cases hx : f i ∈ T
      · rw [ite_eq_left hx]; omega
      have hs : N i ⊆ (R.filter fun c => f i ∈ U c) ∪ A (f i) := by
        intro c hc
        by_cases hg : c ∈ R ∧ f i ∈ U c
        · exact mem_union_left _ (mem_filter.mpr hg)
        exact mem_union_right _ (hh i hi c hc hf hx fun a b => hg ⟨a,b⟩)
      have := (card_le_card hs).trans (card_union_le _ _)
      omega
    · rw [ite_eq_left hf]; omega
  have hs := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,← add_mul] at hs
  exact hs.trans (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add (assigned_bound D M ho) (traffic W f ho.pair T)))
    (traffic_named W f ho.pair R U hU)) (traffic_sum W f ho.pair (fun w => (A w).card)))

end
end ListEFL.Exchange
end ExchangeTrials

section ExchangeAllRoutes
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]
    {n t a h k K m b l q : ℕ} {v w : V} {i : I} {c : C}
variable (D : Data I V C) (M : Finset (I × C))

variable [Fintype V] [Fintype C]

def live (k : ℕ) := levels D M (fun _ _ => True) univ k
def units (k : ℕ) := mass (shortfall D M) (live D M k)
def total (k : ℕ) := volume D M (live D M k)
def busy := univ.filter (full D M)
def awake (k : ℕ) := active D M (live D M k)

theorem increases (k : ℕ) : (∑ y, (live D M k y).card) ≤ total D M k := by
  rw [total,volume_eq]
  exact Nat.le_add_left _ _

theorem realised (h : Optimum D M) (hv : 0 < units D M k v)
    {W : Finset I} {f : I → V} {N : I → Finset C}
    (ho : Offers D v (remains D M v (live D M k)) t q W f N) :
    ∑ i ∈ W, (N i).card ≤
      (degree D M v + t*((busy D M).card + (2*k+1)))*(4*q) +
      t*(2*k+1)*(live D M k v).card + t*total D M (k+1) := by
  let R := live D M k
  let A := arrivals D M (live D M (k+1))
  have hs : Sound D M (fun _ _ => True) k 0 R := levels_sound D M _ _ _
  obtain ⟨S,hr,ha⟩ := common_witness D M v hs (fun _ => le_rfl) h hv
  obtain ⟨T,_,hT,he⟩ := touched D M S hr
  obtain ⟨U,hU,hu⟩ := witnesses D M (v := v) hs
  have hx (i) (hi : i ∈ W) (c) (hc : c ∈ N i) (hf : free M i)
      (ht : f i ∉ busy D M ∪ T) (hw : c ∈ R v → f i ∉ U c) : c ∈ A (f i) := by
    obtain ⟨hl,hn⟩ := mem_sdiff.mp (ho.useful i hi hc)
    have ha' (S') (hr' : Route D M (fun _ _ => True) k 0 S' v) (hv' : vacant D S' v c)
        (he' : incident D M (f i) = incident D S' (f i)) : c ∈ A (f i) := by
      have ht' : Trial D S' v (f i) i c :=
        ⟨ho.diff i hi,ho.edge i hi,same_free D M S' (f i) he' (by simp [ho.edge i hi]) hf,
          ho.listed i hi hc,hl,hv',(route_state D M S' hr' h).2.2⟩
      exact level_exit D M S' hr' h ht' hf trivial he'
        (fun hab => ht (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hab⟩))) (mem_univ _)
    by_cases hm : c ∈ R v
    · obtain ⟨S',hr',hv',he'⟩ := hu c hm (f i) (hw hm)
      exact ha' S' hr' hv' he'
    exact ha' S hr (ha c hl hn hm) (he _ (fun hh => ht (mem_union_right _ hh)))
  have hg := count_offers D M ho hU hx
  have hb := (card_union_le (busy D M) T).trans (Nat.add_le_add_left hT _)
  exact hg.trans (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _
    (Nat.add_le_add_left (Nat.mul_le_mul_left t hb) _)) _) (Nat.mul_le_mul_left _
      ((arrival_sum D M h.toLegal _).trans (increases D M _))))

end
end ListEFL.Exchange
end ExchangeAllRoutes

section ExchangeRoom
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]
    {n t a h k K m b l q : ℕ} {v w : V} {i : I} {c : C}
variable (D : Data I V C) (M : Finset (I × C))

variable [Fintype V] [Fintype C]

/-- A finite form of the count (B19). The source has already forbidden
all colours used by the earlier colouring in the definition of allowed. -/
def Surplus (Y : Finset V) (Q : V → ℕ) (t a : ℕ) :=
  ∀ v, 0 < D.need v → ∀ K, 0 < K → ∀ B : Finset C, B ⊆ D.useful v →
    K + B.card ≤ D.need v →
    ∃ W f N, Offers D v B t (Q v) W f N ∧
      t*Y.card*K + 2*t*a*Q v ≤ ∑ i ∈ W, (N i).card

/-- The budget pays for full vertices, assigned rows and touched
receivers during the first six blocks of exchanges. -/
structure Room (Y : Finset V) (Q : V → ℕ) (n t a h b : ℕ) : Prop where
  large : 2 ≤ n
  pos : 0 < t
  gain : 0 < a
  blocks : n*n*n ≤ (h*a)^2
  vertices : Y.card ≤ n
  centre : ∀ v, 0 < D.need v → v ∈ Y
  cap : ∀ v, D.need v ≤ t*n
  enough : ∀ v, D.need v ≤ Q v
  seed : ∀ v, 0 < D.need v → t ≤ Q v ∨ Y.card < a ∧ Y.card ≤ 6*h
  positive : 0 < D.limit
  few : ∑ v, D.need v ≤ b*D.limit
  cost : ∀ v, 4*(D.need v+D.limit+t*(b+(2*(6*h)+1))) + t*(2*(6*h)+1) ≤ t*a

variable {Y : Finset V} {Q : V → ℕ} (r : Room D Y Q n t a h b)
    (ho : Optimum D M) (hs : Surplus D Y Q t a)

include ho in
theorem live_bound (hk : 0 < units D M k v) :
    units D M k v + (remains D M v (live D M k)).card ≤ D.need v :=
  (reached_bound D M v (levels_sound D M _ _ _) (fun _ => le_rfl) ho hk).2.1

include r ho hs in
theorem local_room (hk : k ≤ 6*h) (hv : 0 < units D M k v) :
    Y.card * units D M k v + a*Q v ≤ total D M (k+1) := by
  have hb := live_bound D M ho hv
  have hu : units D M k v ≤ D.need v := (Nat.le_add_right _ _).trans hb
  obtain ⟨W,f,N,he,hl⟩ := hs v (hv.trans_le hu) _ hv _
    (fun c hc => (mem_inter.mp (mem_sdiff.mp hc).1).2) hb
  have hx := hl.trans (realised D M ho hv he)
  have hf : (busy D M).card ≤ b := Nat.le_of_mul_le_mul_right
    ((full_bound D M ho).trans r.few) r.positive
  have hd := degree_bound D M v ho.toFeasible
  have hc : 4*(degree D M v+t*((busy D M).card+(2*k+1)))+t*(2*k+1) ≤ t*a :=
    le_trans (Nat.add_le_add (Nat.mul_le_mul_left 4 (Nat.add_le_add hd
      (Nat.mul_le_mul_left t (Nat.add_le_add hf (by omega)))))
      (Nat.mul_le_mul_left t (by omega))) (r.cost v)
  have hn : (live D M k v).card ≤ Q v :=
    le_trans (Nat.le_add_left _ _) (hu.trans (r.enough v))
  have ha := Nat.mul_le_mul_right (Q v) hc
  have hm := Nat.mul_le_mul_left (t*(2*k+1)) hn
  rw [add_mul,mul_assoc 4,mul_left_comm 4] at ha
  apply Nat.le_of_mul_le_mul_left _ r.pos
  rw [mul_add,← mul_assoc,← mul_assoc]
  rw [mul_assoc 2,mul_assoc 2] at hx
  omega

end
end ListEFL.Exchange
end ExchangeRoom

section ExchangeMass
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]
    {n t a h k K m b l q : ℕ} {v w : V} {i : I} {c : C}
variable (D : Data I V C) (M : Finset (I × C))

variable [Fintype V] [Fintype C]

variable {Y : Finset V} {Q : V → ℕ} (r : Room D Y Q n t a h b)
    (ho : Optimum D M) (hs : Surplus D Y Q t a)

include r ho in
theorem inside (k : ℕ) : awake D M k ⊆ Y := by
  intro v hv
  have hv' : 0 < units D M k v := (mem_filter.mp hv).2
  exact r.centre v (hv'.trans_le ((Nat.le_add_right _ _).trans (live_bound D M ho hv')))

include r ho in
theorem mass_cap (k : ℕ) : total D M k ≤ n*(t*n) := by
  rw [total,← active_sum]
  refine le_trans (b := ∑ _v ∈ awake D M k, t*n) (sum_le_sum ?_) ?_
  · intro v hv
    have hb := live_bound D M ho (show 0 < units D M k v from (mem_filter.mp hv).2)
    exact le_trans ((Nat.le_add_right _ _).trans hb) (r.cap v)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_card (inside D M r ho k)).trans r.vertices)

include r ho hs in
theorem mass_growth (hk : k ≤ 6*h) : (n+a)*total D M k ≤ n*total D M (k+1) := by
  have hu (v) (hv : v ∈ awake D M k) : (Y.card+a)*units D M k v ≤ total D M (k+1) := by
    have hv' : 0 < units D M k v := (mem_filter.mp hv).2
    rw [add_mul]
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left a ?_) _)
      (local_room D M r ho hs hk hv')
    exact le_trans ((Nat.le_add_right _ _).trans (live_bound D M ho hv')) (r.enough v)
  have h₁ := sum_le_sum hu
  rw [← mul_sum,sum_const,smul_eq_mul] at h₁
  have he : ∑ v ∈ awake D M k, units D M k v = total D M k :=
    active_sum D M _
  rw [he] at h₁
  have hb := h₁.trans (Nat.mul_le_mul_right _ (card_le_card (inside D M r ho k)))
  by_cases hy : Y.card = 0
  · have h₀ : total D M k = 0 := by
      rw [← he,show awake D M k = ∅ from eq_empty_of_forall_notMem fun v hv =>
        notMem_empty v (card_eq_zero.mp hy ▸ inside D M r ho k hv),sum_empty]
    simp [h₀]
  have hi : total D M k ≤ total D M (k+1) := Nat.le_of_mul_le_mul_left
    ((Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans hb) (by omega)
  have hx := Nat.mul_le_mul_left (n-Y.card) hi
  have hn := r.vertices
  rw [show n+a = (n-Y.card)+(Y.card+a) by omega, add_mul]
  exact (Nat.add_le_add hx hb).trans_eq (by rw [← add_mul, Nat.sub_add_cancel hn])

end
end ListEFL.Exchange
end ExchangeMass

section ExchangeStable
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]
    {n t a h k K m b l q : ℕ} {v w : V} {i : I} {c : C}
variable (D : Data I V C) (M : Finset (I × C))

variable [Fintype V] [Fintype C]

variable {Y : Finset V} {Q : V → ℕ} (r : Room D Y Q n t a h b)
    (ho : Optimum D M) (hs : Surplus D Y Q t a)

theorem awake_mono {j : ℕ} (hj : j ≤ k) : awake D M j ⊆ awake D M k :=
  active_mono D M _ _ hj

include r ho in
theorem stable_awake : ∃ k ≤ Y.card, awake D M k = awake D M (k+1) := by
  by_contra! he
  have hh (k : ℕ) (hk : k ≤ Y.card+1) : k ≤ (awake D M k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have hl := ih (by omega)
      have h₁ := awake_mono D M (Nat.le_succ j)
      have hx : (awake D M j).card < (awake D M (j+1)).card := by
        by_contra! hv
        exact he j (by omega) (eq_of_subset_of_card_le h₁ hv)
      exact Nat.succ_le_of_lt (hl.trans_lt hx)
  exact (Nat.not_succ_le_self Y.card) ((hh _ le_rfl).trans (card_le_card (inside D M r ho _)))

include r ho hs in
theorem few_awake (he : 0 < units D M 0 v) (hy : Y.card < a ∧ Y.card ≤ 6*h) : False := by
  obtain ⟨k,hk,hh⟩ := stable_awake D M r ho
  have hv : v ∈ awake D M k :=
    awake_mono D M (Nat.zero_le k) (mem_filter.mpr ⟨mem_univ _,he⟩)
  obtain ⟨w,hw,hm⟩ := exists_max_image (awake D M k) Q ⟨v,hv⟩
  have hg : 0 < units D M k w := (mem_filter.mp hw).2
  have hp : 0 < Q w := hg.trans_le (((Nat.le_add_right _ _).trans
    (live_bound D M ho hg)).trans (r.enough w))
  have hl := local_room D M r ho hs (hk.trans hy.2) hg
  have hb : total D M (k+1) ≤ Y.card*Q w := by
    rw [total,← active_sum]
    refine le_trans (b := ∑ _u ∈ awake D M (k+1), Q w) (sum_le_sum ?_) ?_
    · intro u hu
      have hh' : u ∈ awake D M (k+1) := hu
      have hx := live_bound D M ho (show 0 < units D M (k+1) u from (mem_filter.mp hu).2)
      rw [← hh] at hh'
      exact (Nat.le_add_right _ _).trans (hx.trans ((r.enough u).trans (hm u hh')))
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (inside D M r ho _))
  exact (Nat.mul_lt_mul_of_pos_right hy.1 hp).not_ge ((Nat.le_add_left _ _).trans (hl.trans hb))

end
end ListEFL.Exchange
end ExchangeStable

section ExchangeFulfil
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]
    {n t a h k K m b l q : ℕ} {v w : V} {i : I} {c : C}
variable (D : Data I V C) (M : Finset (I × C))

variable [Fintype V] [Fintype C]

variable {Y : Finset V} {Q : V → ℕ} (r : Room D Y Q n t a h b)
    (ho : Optimum D M) (hs : Surplus D Y Q t a)

include r ho hs in
/-- Either the reached set stabilises early, or the initial surplus
supplies t records. Six blocks suffice for the latter argument. -/
theorem fulfil (v : V) : D.need v ≤ count D M v := by
  by_contra! hv
  have hn := r.large
  have he : 0 < units D M 0 v := by
    unfold units mass shortfall served
    omega
  have h₁ := local_room D M r ho hs (by omega) he
  have hy : t ≤ Q v := (r.seed v (by omega)).resolve_right (few_awake D M r ho hs he)
  have ht : t ≤ total D M 1 := le_trans hy
    ((Nat.le_mul_of_pos_left _ r.gain).trans ((Nat.le_add_left _ _).trans h₁))
  have hg := many_blocks (total D M) (show 0 < n by omega) 1 h 3 r.blocks
    (fun _ _ hk => mass_growth D M r ho hs (by omega))
  have hl := ((Nat.mul_le_mul_left (n^3) ht).trans hg).trans (mass_cap D M r ho _)
  have hp := r.pos
  have hh := Nat.mul_lt_mul_of_pos_right (show 1 < n by omega)
    (show 0 < n*(t*n) by positivity)
  rw [one_mul,show n*(n*(t*n)) = n^3*t by ring] at hh
  exact hh.not_ge hl

include r hs in
theorem allocate [Fintype I] : ∃ M, Optimum D M ∧ ∀ v, D.need v ≤ count D M v := by
  obtain ⟨M,hm⟩ := optimum D
  exact ⟨M,hm,fulfil D M r hm hs⟩

end
end ListEFL.Exchange
end ExchangeFulfil
