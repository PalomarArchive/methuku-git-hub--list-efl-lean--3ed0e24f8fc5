module

public import ListEFL.CentreRequests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowInsideChoice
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ}

def avoidAt (G : StarGraph H C) (R S B : Finset (I × C)) (τ : ℝ) (v : V) :=
  taken H (S ∪ B) v ∪ unsafeNames H R v (stressed G R S τ)

structure InternalBudget (G : StarGraph H C) (b : V → ℝ) (τ ζ κ n N : ℝ) : Prop where
  pos : 0 < τ
  total : 2*(∑ v, b v) ≤ ζ*n*τ
  local_bound : ∀ v ∈ G.centres, 4*b v + 2*ζ*N < κ^2/25*N

variable (p : G.Prepared M T R B F β b₀)
    (h : G.Inside T R B S τ) (D : Geometry H 2 n N) (hb : G.InternalBudget b₀ τ ζ κ n N)
include p h D hb

theorem Inside.avoid (v : V) :
    ((G.avoidAt R S B τ v).card : ℝ) ≤ 2*b₀ v+ζ*N := by
  have hr := (p.legal.sub (show R ⊆ R ∪ B from subset_union_left)).match_rows
  have hs := stress_bound D G hr S τ
  have hl : ((stressed G R S τ).card : ℝ) ≤ ζ*n := by
    apply le_of_mul_le_mul_right _ hb.pos
    exact hs.trans ((mul_le_mul_of_nonneg_left (Inside.size p h) (by norm_num : (0:ℝ) ≤ 2)).trans
      hb.total)
  have hu := (unsafe_budget D hr v (stressed G R S τ)).trans
    (mul_le_mul_of_nonneg_right hl (div_nonneg D.Np.le D.np.le))
  have hn := D.np
  rw [show ζ*n*(N/n) = ζ*N by field_simp] at hu
  unfold avoidAt
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add,at_card h.legal.match_rows,at_union]
  apply add_le_add _ hu
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add,two_mul]
  exact add_le_add (Inside.at_bound p h v) (p.charge v)

theorem Inside.pick (hs : G.Supply T κ n N) (hi : i ∈ G.internal) :
    ∃ c ∈ G.spares T i, ∀ v ∈ H i, c ∉ G.avoidAt R S B τ v := by
  have ha := (Nat.cast_le (α := ℝ)).mpr
    (card_union_le (G.avoidAt R S B τ (G.left i)) (G.avoidAt R S B τ (G.right i)))
  rw [Nat.cast_add] at ha
  have hx := (ha.trans (add_le_add (Inside.avoid p h D hb (G.left i)) (Inside.avoid p h D hb
    (G.right i))))
  have hh : (G.avoidAt R S B τ (G.left i) ∪ G.avoidAt R S B τ (G.right i)).card <
      (G.spares T i).card := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    unfold spares
    linarith only [hx,hb.local_bound _ (G.fromCentre i),hb.local_bound _ (mem_filter.mp hi).2,
      hs.both i hi]
  obtain ⟨c,hc,hf⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨c,hc,?_⟩
  intro v hv he
  rw [G.shape,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact hf (mem_union_left _ he)
  exact hf (mem_union_right _ he)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInsideChoice

section FlowInsideFill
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ}

variable (p : G.Prepared M T R B F β b₀)
    (D : Geometry H 2 n N) (hb : G.InternalBudget b₀ τ ζ κ n N) (hs : G.Supply T κ n N)
include p D hb hs

theorem Inside.step (h : G.Inside T R B S τ) (hi : i ∈ G.innerHoles R B) (hn : i ∉ rows S) :
    ∃ c, G.Inside T R B (insert (i,c) S) τ := by
  obtain ⟨c,hc,hf⟩ := Inside.pick p h D hb hs (mem_inter.mp hi).1
  have hr : i ∉ rows (S ∪ B) := by
    rw [rows_union]
    exact fun hx => (mem_union.mp hx).elim hn fun he =>
      (mem_sdiff.mp (mem_inter.mp hi).2).2 (rows_sub subset_union_right he)
  have hu := (p.legal.sub (show R ⊆ R ∪ B from subset_union_left)).match_rows
  refine ⟨c,?_,?_,?_,?_⟩
  · rw [insert_union]
    exact h.legal.add hr (mem_filter.mp hc).1 fun v hv ha => hf _ hv (mem_union_left _ ha)
  · rw [rows,image_insert]
    exact insert_subset hi h.holes
  · intro e he
    rcases mem_insert.mp he with rfl|he
    · exact hc
    exact h.names _ he
  exact throttle hu h.limit (fun _ hv ha => hf _ hv (mem_union_right _ ha))

theorem fill_inside :
    ∃ S, G.Inside T R B S τ ∧ rows S = G.innerHoles R B := by
  suffices hh : ∀ A ⊆ G.innerHoles R B, ∃ S, G.Inside T R B S τ ∧ rows S = A from
    hh _ Subset.rfl
  intro A ha
  induction A using Finset.induction_on with
  | empty =>
    have hB := p.legal.sub (show B ⊆ R ∪ B from subset_union_right)
    refine ⟨∅,⟨by simpa using hB,by simp [rows],by simp,?_⟩,by simp [rows]⟩
    intro v
    have hh := hb.pos
    have hx : wipe G R ∅ = ∅ := by ext; simp [wipe]
    rw [hx]
    simp only [byRight,filter_empty,card_empty,Nat.cast_zero]
    positivity
  | @insert i A hi ih =>
    obtain ⟨S,h,he⟩ := ih ((subset_insert _ _).trans ha)
    obtain ⟨c,hc⟩ := Inside.step p D hb hs h (ha (mem_insert_self _ _)) (by rwa [he])
    exact ⟨_,hc,by rw [rows,image_insert]; exact congrArg (insert i) he⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInsideFill

section FlowInsideKept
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ}

variable (h : G.Inside T R B S τ)
include h

omit [Fintype V] in
theorem Inside.no_internal (hv : v ∈ H i) (hi : i ∈ G.internal)
    (he : (i,c) ∈ T) : c ∉ taken H S v := by
  intro hc
  obtain ⟨j,hv',hj⟩ := taken_iff.mp hc
  obtain ⟨_,ha,hb⟩ := mem_filter.mp (h.names _ hj)
  rw [G.shape,mem_insert,mem_singleton] at hv'
  rcases hv' with rfl|rfl
  · exact ha ⟨i,hi,hv,he⟩
  exact hb ⟨i,hi,hv,he⟩

omit [Fintype V] in
theorem Inside.only_cross (ho : R ⊆ T) (he : e ∈ wipe G R S) : e.1 ∉ G.internal :=
  fun hi => h.no_internal (G.at_left e.1) hi (ho (mem_filter.mp he).1) (mem_filter.mp he).2

omit [Fintype V] in
theorem Inside.no_fixed (he : e ∈ S) (hv : v ∈ H e.1) : e.2 ∉ taken H B v := by
  intro hx
  obtain ⟨j,hv',hj⟩ := taken_iff.mp hx
  have ha : e = (j,e.2) := h.legal.match_rows _ (mem_union_left _ he) _ (mem_union_right _ hj)
    (.inr (v,e.2)) (occ.mpr ⟨hv,rfl⟩) (occ.mpr ⟨hv',rfl⟩)
  have hb : e.1 = j := congrArg Prod.fst ha
  exact (h.location he).2 (hb.symm ▸ row_iff.mpr ⟨e.2,mem_union_right _ hj⟩)

omit [Fintype V] in
theorem Inside.no_survivor (ho : R ⊆ T) (he : e ∈ S) (hv : v ∈ H e.1) :
    e.2 ∉ taken H (R \ wipe G R S) v := by
  intro hx
  obtain ⟨j,hj,ha⟩ := taken_iff.mp hx
  obtain ⟨hr,hn⟩ := mem_sdiff.mp ha
  have hc := taken_mem he hv
  have hz := h.centred he hv
  by_cases hi : j ∈ G.internal
  · exact h.no_internal hj hi (ho hr) hc
  rw [G.shape,mem_insert,mem_singleton] at hj
  have hy := hj.resolve_right fun he => G.right_out hi (he ▸ hz)
  rw [hy] at hc
  exact hn (mem_filter.mpr ⟨hr,hc⟩)

theorem Inside.install (p : G.Prepared M T R B F β b₀) :
    Legal G ((R \ wipe G R S) ∪ (S ∪ B)) := by
  rw [union_left_comm]
  apply h.sub.join (p.legal.sub (union_subset_union sdiff_subset Subset.rfl))
  intro e he
  refine ⟨fun hx => (h.location he).2 (rows_sub (union_subset_union sdiff_subset Subset.rfl) hx),?_⟩
  intro v hv
  rw [taken_union]
  exact fun hx => (mem_union.mp hx).elim (h.no_survivor p.old he hv) (h.no_fixed he hv)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInsideKept

section FlowInsideEffect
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ}

variable (h : G.Inside T R B S τ)
include h

omit [Fintype V] in
theorem Inside.keeps_names (ho : R ⊆ T) (hv : v ∈ G.centres) :
    taken H (R ∪ B) v ⊆ taken H ((R \ wipe G R S) ∪ (S ∪ B)) v := by
  intro a ha
  obtain ⟨i,hi,he⟩ := taken_iff.mp ha
  rcases mem_union.mp he with hr|hb
  · by_cases hw : (i,a) ∈ wipe G R S
    · have hx := (mem_filter.mp hw).2
      have hn := G.right_out (h.only_cross ho hw)
      rw [G.shape,mem_insert,mem_singleton] at hi
      have hh := hi.resolve_right (fun he => hn (he ▸ hv))
      rw [hh]
      exact taken_sub (subset_union_left.trans subset_union_right) _ hx
    exact taken_iff.mpr ⟨i,hi,mem_union_left _ (mem_sdiff.mpr ⟨hr,hw⟩)⟩
  exact taken_iff.mpr ⟨i,hi,mem_union_right _ (mem_union_right _ hb)⟩

omit [Fintype V] in
theorem Inside.receiver (hv : v ∉ G.centres) :
    taken H ((R \ wipe G R S) ∪ (S ∪ B)) v ⊆ taken H (R ∪ B) v := by
  intro a ha
  obtain ⟨i,hi,he⟩ := taken_iff.mp ha
  refine taken_iff.mpr ⟨i,hi,?_⟩
  rcases mem_union.mp he with hr|hs
  · exact mem_union_left _ (mem_sdiff.mp hr).1
  exact mem_union_right _ ((mem_union.mp hs).resolve_left (fun hh => hv (h.centred hh hi)))

omit [Fintype V] in
theorem Inside.complete (ho : R ⊆ T) (he : rows S = G.innerHoles R B) :
    G.internal ⊆ rows ((R \ wipe G R S) ∪ (S ∪ B)) := by
  intro i hi
  rw [rows_union,rows_union,he]
  by_cases hx : i ∈ rows (R ∪ B)
  · rw [rows_union] at hx
    rcases mem_union.mp hx with hr|hb
    · obtain ⟨c,hc⟩ := row_iff.mp hr
      exact mem_union_left _ (row_iff.mpr ⟨c,mem_sdiff.mpr ⟨hc,fun hw => h.only_cross ho hw hi⟩⟩)
    exact mem_union_right _ (mem_union_right _ hb)
  exact mem_union_right _ (mem_union_left _
    (mem_inter.mpr ⟨hi,mem_sdiff.mpr ⟨mem_univ _,hx⟩⟩))

omit [Fintype V] in
theorem Inside.fixed_at_receiver (hv : v ∉ G.centres) : atVertex H (S ∪ B) v = atVertex H B v := by
  have ha : atVertex H S v = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ he =>
      hv (h.centred (atVertex_iff.mp he).2 (atVertex_iff.mp he).1)
  rw [at_union,ha,empty_union]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInsideEffect

section FlowInsideCost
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ}

def nextBudget (G : StarGraph H C) (R S : Finset (I × C)) (b : V → ℝ) (v : V) :=
  2*b v + (atVertex H (wipe G R S) v).card

theorem Prepared.positive (p : G.Prepared M T R B F β b₀) (v : V) : 0 ≤ b₀ v :=
  (Nat.cast_nonneg _).trans (p.charge v)

variable (p : G.Prepared M T R B F β b₀) (h : G.Inside T R B S τ)
include p h

theorem Inside.local_cost (hv : v ∈ G.centres) : G.nextBudget R S b₀ v ≤ 3*b₀ v := by
  have hr := (p.legal.sub (show R ⊆ R ∪ B from subset_union_left)).match_rows
  have hu : atVertex H (wipe G R S) v ⊆ (wipe G R S).filter fun e => G.left e.1 = v := by
    intro e he
    obtain ⟨hx,he⟩ := atVertex_iff.mp he
    have hz := G.right_out (h.only_cross p.old he)
    rw [G.shape,mem_insert,mem_singleton] at hx
    exact mem_filter.mpr ⟨he,(hx.resolve_right fun ha => hz (ha ▸ hv)).symm⟩
  have hh := (card_le_card hu).trans (wipe_count G hr S v)
  rw [at_card h.sub.match_rows] at hh
  have ha := (Nat.cast_le.mpr hh).trans (Inside.at_bound p h v)
  unfold nextBudget
  linarith only [ha]

omit p [Fintype V] in
theorem Inside.remote_cost (hv : v ∉ G.centres) :
    G.nextBudget R S b₀ v ≤ 2*b₀ v + τ + 1 := by
  have hu : atVertex H (wipe G R S) v ⊆ byRight G (wipe G R S) v := by
    intro e he
    obtain ⟨hx,he⟩ := atVertex_iff.mp he
    rw [G.shape,mem_insert,mem_singleton] at hx
    exact mem_filter.mpr ⟨he,(hx.resolve_left fun ha => hv (ha.symm ▸ G.fromCentre _)).symm⟩
  unfold nextBudget
  rw [add_assoc]
  exact add_le_add le_rfl ((Nat.cast_le.mpr (card_le_card hu)).trans (h.limit v))

theorem Inside.total_cost (D : Geometry H 2 n N) :
    ∑ v, G.nextBudget R S b₀ v ≤ 6*(∑ v, b₀ v) := by
  have hr := (p.legal.sub (show R ⊆ R ∪ B from subset_union_left)).match_rows
  have hh := at_total D (hr.sub (show wipe G R S ⊆ R from filter_subset _ _))
  unfold nextBudget
  rw [sum_add_distrib,← mul_sum]
  linarith only [hh,wipe_total D G hr S,Inside.size p h]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInsideCost

section FlowInsideDone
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ}

omit [Fintype V] in
theorem unserved_sub (hc : ∀ v ∈ G.centres, taken H S v ⊆ taken H P v) (c : C) :
    G.unserved P c ⊆ G.unserved S c := by
  intro v hv
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  obtain ⟨ha,hh⟩ := mem_sdiff.mp ha
  exact mem_filter.mpr ⟨hv,mem_sdiff.mpr ⟨ha,fun he => hh (hc _ hv he)⟩⟩

theorem newly_sub (hc : ∀ v ∉ G.centres, taken H P v ⊆ taken H S v) (c : C) :
    G.newlyUsed T P c ⊆ G.newlyUsed T S c := by
  intro v hv
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  obtain ⟨ha,hh⟩ := mem_sdiff.mp ha
  exact mem_filter.mpr ⟨hv,mem_sdiff.mpr ⟨hc _ (mem_compl.mp hv) ha,hh⟩⟩

theorem Inside.ready (p : G.Prepared M T R B F β b₀) (h : G.Inside T R B S τ) :
    G.Prepared M T (R \ wipe G R S) (S ∪ B) F β (G.nextBudget R S b₀) := by
  have hl := h.install p
  refine ⟨hl,p.fixed.trans subset_union_right,sdiff_subset.trans p.old,
    fun v hv => (p.covered v hv).trans (taken_sub subset_union_right v),?_,?_,?_,?_,?_⟩
  · intro c hc
    exact (Nat.cast_le.mpr (card_le_card (unserved_sub (fun _ hv => h.keeps_names p.old hv) c))).trans
      (p.absent _ hc)
  · intro c hc
    exact (Nat.cast_le.mpr (card_le_card (newly_sub (fun _ hv => h.receiver hv) c))).trans
      (p.gained _ hc)
  · intro v
    rw [at_union]
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add]
    unfold nextBudget
    linarith only [Inside.at_bound p h v,p.charge v,
      Nat.cast_nonneg (α := ℝ) (atVertex H (wipe G R S) v).card]
  · intro v
    have ha : R \ (R \ wipe G R S) ⊆ wipe G R S := by
      intro e he
      exact by_contra fun hn => (mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,hn⟩)
    apply le_trans (loss_triangle H T R _ v)
    exact add_le_add ((p.removed v).trans (by linarith only [p.positive v])) (added_loss _ ha)
  intro v
  have ha : (R ∪ B) \ ((R \ wipe G R S) ∪ (S ∪ B)) ⊆ wipe G R S := by
    intro e he
    obtain ⟨hx,hy⟩ := mem_sdiff.mp he
    by_contra hn
    exact hy ((mem_union.mp hx).elim (fun hr => mem_union_left _ (mem_sdiff.mpr ⟨hr,hn⟩))
      (fun hb => mem_union_right _ (mem_union_right _ hb)))
  apply le_trans (lost_holes p.legal.match_rows hl.match_rows v)
  exact add_le_add ((p.holes v).trans (by linarith only [p.positive v])) (added_loss _ ha)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInsideDone

section FlowInsideResult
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
variable {b₀ : V → ℝ} {A : Finset I} {L₀ : ℝ}

/-- The special names have been served and the internal graph is complete.
Only rows from a centre to a receiver may still be unassigned. -/
theorem close_inside (h : G.Initial M T κ d n N) (hd : 0 ≤ d)
    (hq : G.Requests M T (G.special M T β) θ κ β n N) (hb : 2 ≤ β)
    (he : b₀ = cost H M (G.special M T β) d n N)
    (hu : G.InternalBudget b₀ τ ζ κ n N) :
    ∃ R B b, G.Prepared M T R B (G.special M T β) β b ∧
      G.internal ⊆ rows (R ∪ B) ∧
      (∀ v ∈ G.centres, b v ≤ 3*b₀ v) ∧
      (∀ v ∉ G.centres, b v ≤ 2*b₀ v+τ+1) ∧
      (∑ v, b v) ≤ 6*(20*(M.card : ℝ)+2*(G.special M T β).card*n+65*d*n*N) := by
  subst b₀
  obtain ⟨R,B,hp⟩ := prepare h hd hq hb
  obtain ⟨S,hs,he⟩ := fill_inside hp hq.geometry hu h.supply
  refine ⟨_,_,_,Inside.ready hp hs,hs.complete hp.old he,?_,?_,?_⟩
  · exact fun _ hv => Inside.local_cost hp hs hv
  · exact fun _ hv => hs.remote_cost hv
  exact (Inside.total_cost hp hs hq.geometry).trans
    (mul_le_mul_of_nonneg_left (cost_total hq.geometry hq.fixed _ hd) (by norm_num))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInsideResult

section FlowProgress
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

/-- P consists of assignments on holes, Q of new assignments on helper
rows. S is the entire current assignment. -/
structure Progress (G : StarGraph H C) (R B S P Q : Finset (I × C)) (β τ : ℝ) : Prop where
  legal : Legal G S
  fixed : B ⊆ S
  holes : P ⊆ S
  helpers : Q ⊆ S
  only : S ⊆ R ∪ (B ∪ P ∪ Q)
  fresh : rows P ⊆ missed (R ∪ B)
  domain : rows S = rows (R ∪ B) ∪ rows P
  keep : ∀ v ∈ G.centres, taken H (R ∪ B) v ⊆ taken H S v
  need : ∀ e ∈ Q, G.left e.1 ∈ G.unserved (R ∪ B) e.2
  uses : ∀ c, ((singleName P c).card : ℝ) ≤ β+1
  places : ∀ v ∉ G.centres, ((atVertex H Q v).card : ℝ) ≤ τ+1
  senders : ∀ v ∈ G.centres, (atVertex H Q v).card ≤ (atVertex H P v).card
  count : Q.card ≤ P.card

variable (p : G.Prepared M T R B F β b₀)
include p in
theorem start_progress (hb : 0 ≤ β) (ht : 0 ≤ τ) :
    G.Progress R B (R ∪ B) ∅ ∅ β τ := by
  refine ⟨p.legal,subset_union_right,empty_subset _,empty_subset _,by simp,by simp [rows],
    by simp [rows],fun _ _ => Subset.rfl,by simp,?_,?_,fun _ _ => le_rfl,le_rfl⟩
  · intro c
    simp only [singleName,filter_empty,card_empty,Nat.cast_zero]
    positivity
  intro v _
  simp only [atVertex,inter_empty,card_empty,Nat.cast_zero]
  positivity

variable (h : G.Progress R B S P Q β τ)
include h
omit [Fintype V]
theorem Progress.old (hi : i ∈ rows (R ∪ B)) : i ∈ rows S := by
  rw [h.domain]
  exact mem_union_left _ hi

theorem Progress.active (he : e ∈ R) (hf : e.1 ∉ rows (B ∪ P ∪ Q))
    (hr : Matching (edge H) R) : e ∈ S := by
  have ha := h.old (i := e.1) (row_iff.mpr ⟨e.2,mem_union_left _ he⟩)
  obtain ⟨c,hc⟩ := row_iff.mp ha
  have hh := (mem_union.mp (h.only hc)).resolve_right (fun hx => hf (row_iff.mpr ⟨_,hx⟩))
  have heq : e = (e.1,c) := unique hr he hh rfl
  exact heq.symm ▸ hc

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowProgress

section FlowCounters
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

def fullNames (P : Finset (I × C)) (β : ℝ) :=
  univ.filter fun a => β ≤ ((singleName P a).card : ℝ)
def fullReceivers (G : StarGraph H C) (Q : Finset (I × C)) (τ : ℝ) :=
  G.centresᶜ.filter fun v => τ ≤ ((atVertex H Q v).card : ℝ)

omit [Fintype I] [DecidableEq I] in
theorem fullNames_bound (P : Finset (I × C)) (β : ℝ) :
    ((fullNames P β).card : ℝ)*β ≤ P.card := by
  have hh := sum_card_fiberwise_eq_card_filter P univ Prod.snd
  rw [filter_eq_self.mpr (fun _ _ => mem_univ _)] at hh
  rw [← hh,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (fullNames P β))
    (fun _ _ _ => Nat.cast_nonneg _))
  exact sum_le_sum fun _ ha => (mem_filter.mp ha).2

theorem fullReceivers_bound (D : Geometry H 2 n N) (G : StarGraph H C)
    (hq : Matching (edge H) Q) (τ : ℝ) :
    ((fullReceivers G Q τ).card : ℝ)*τ ≤ 2*(Q.card : ℝ) := by
  rw [mul_comm (2:ℝ)]
  apply le_trans _ (at_total D hq)
  rw [← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (fullReceivers G Q τ))
    (fun _ _ _ => Nat.cast_nonneg _))
  exact sum_le_sum fun _ ha => (mem_filter.mp ha).2

section
omit [Fintype I]
theorem name_step (h : ∀ a, ((singleName P a).card : ℝ) ≤ β+1)
    (hc : c ∉ fullNames P β) (i : I) (a : C) :
    ((singleName (insert (i,c) P) a).card : ℝ) ≤ β+1 := by
  rw [singleName,filter_insert]
  split
  · rename_i ha
    change c = a at ha
    subst c
    have hh : ((singleName P a).card : ℝ) < β := lt_of_not_ge fun hx =>
      hc (mem_filter.mpr ⟨mem_univ _,hx⟩)
    apply le_trans (Nat.cast_le.mpr (card_insert_le _ _))
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add hh.le le_rfl
  exact h a

end

omit [Fintype V] in
theorem at_insert : atVertex H (insert (i,c) P) v =
    if v ∈ H i then insert (i,c) (atVertex H P v) else atVertex H P v := by
  ext e
  rw [atVertex_iff,mem_insert]
  by_cases he : e = (i,c)
  · subst e
    split <;> simp_all
  split <;> simp_all

end
end ListEFL.Flow.Matrix
end FlowCounters

section FlowChanged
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
variable (p : G.Prepared M T R B F β b₀) (h : G.Progress R B S P Q β τ)
include p h

theorem Progress.count_holes : (P.card : ℝ) ≤ ∑ v, b₀ v := by
  rw [← rows_card (h.legal.match_rows.sub h.holes)]
  apply le_trans (G.row_count _)
  exact sum_le_sum fun v _ =>
    (Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl h.fresh))).trans (p.holes v)

theorem Progress.here (v : V) : ((atVertex H P v).card : ℝ) ≤ b₀ v := by
  rw [← star_card (h.legal.match_rows.sub h.holes)]
  exact (Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl h.fresh))).trans (p.holes v)

theorem Progress.new_cost (v : V) :
    ((atVertex H (B ∪ P ∪ Q) v).card : ℝ) ≤ 2*b₀ v + (atVertex H Q v).card := by
  rw [at_union,at_union]
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add]
  apply add_le_add _ le_rfl
  apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
  rw [Nat.cast_add,two_mul]
  exact add_le_add (p.charge v) (Progress.here p h v)

theorem Progress.at_centre (hv : v ∈ G.centres) :
    ((atVertex H (B ∪ P ∪ Q) v).card : ℝ) ≤ 3*b₀ v := by
  have hh := (Nat.cast_le.mpr (h.senders v hv)).trans (Progress.here p h v)
  linarith only [Progress.new_cost p h v,hh]

theorem Progress.new_names (v : V) :
    ((taken H S v \ taken H T v).card : ℝ) ≤ (atVertex H (B ∪ P ∪ Q) v).card := by
  apply le_trans lost_names
  apply added_loss
  intro e he
  obtain ⟨he,hn⟩ := mem_sdiff.mp he
  exact (mem_union.mp (h.only he)).resolve_left fun hr => hn (p.old hr)

theorem Progress.at_receiver (hv : v ∉ G.centres) :
    ((taken H S v \ taken H T v).card : ℝ) ≤ 2*b₀ v+τ+1 := by
  apply le_trans (Progress.new_names p h v)
  linarith only [Progress.new_cost p h v,h.places v hv]

theorem Progress.outside (hv : v ∈ G.centres) :
    ((taken H S v \ G.reference v).card : ℝ) ≤
      ((taken H T v \ G.reference v).card : ℝ) + 3*b₀ v := by
  have hs : taken H S v \ G.reference v ⊆
      (taken H T v \ G.reference v) ∪ (taken H S v \ taken H T v) := by
    intro a ha
    obtain ⟨ht,hf⟩ := mem_sdiff.mp ha
    by_cases hx : a ∈ taken H T v
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hf⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨ht,hx⟩)
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_union_le _ _)))
  rw [Nat.cast_add]
  exact add_le_add le_rfl ((Progress.new_names p h v).trans (Progress.at_centre p h hv))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowChanged

section FlowExceptional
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

structure CrossBudget (G : StarGraph H C) (b : V → ℝ) (β τ d ζ L κ n N : ℝ) : Prop where
  names : 2 ≤ β
  places : 0 < τ
  few : (∑ v, b v) ≤ L*β
  total : 2*(∑ v, b v) ≤ ζ*n*τ
  direct : ∀ i ∈ G.exceptional, G.penalty (G.left i)*(8/N)+32*d*N +
    3*b (G.left i)+(2*b (G.right i)+τ+1)+L < κ/60*N
  exchange : ∀ i ∈ G.normal, 4*b (G.left i)+(2*b (G.right i)+τ+1)+L +
    ζ*N+12*β*(N/n) < κ^3/100000*N

variable (p : G.Prepared M T R B F β b₀) (h : G.Progress R B S P Q β τ)
include p h
variable (hb : G.CrossBudget b₀ β τ d ζ L₀ κ n N)
include hb

theorem Progress.full : ((fullNames P β).card : ℝ) ≤ L₀ :=
  le_of_mul_le_mul_right (((fullNames_bound P β).trans (Progress.count_holes p h)).trans hb.few)
    (by linarith only [hb.names])

theorem Progress.marked (D : Geometry H 2 n N) :
    ((fullReceivers G Q τ).card : ℝ) ≤ ζ*n := by
  have ha := (Nat.cast_le.mpr h.count).trans (Progress.count_holes p h)
  apply le_of_mul_le_mul_right _ hb.places
  exact (fullReceivers_bound D G (h.legal.match_rows.sub h.helpers) τ).trans
    ((mul_le_mul_of_nonneg_left ha (by norm_num)).trans hb.total)

theorem Progress.exceptional (hi : i ∈ G.exceptional) (ht : G.Initial M T κ d n N) :
    ∃ c ∈ G.available i, c ∉ fullNames P β ∧ ∀ v ∈ H i, c ∉ taken H S v := by
  let X := taken H S (G.left i) \ G.reference (G.left i)
  let Y := taken H S (G.right i) \ taken H T (G.right i)
  let E := (G.outside i).filter (unused H T univ (G.right i))
  have hx := Progress.outside p h (G.fromCentre i)
  have hy := Progress.at_receiver p h (G.right_out (mem_sdiff.mp hi).2)
  have h₁ := (Nat.cast_le (α := ℝ)).mpr (card_union_le X Y)
  have h₂ := (Nat.cast_le (α := ℝ)).mpr (card_union_le (X ∪ Y) (fullNames P β))
  rw [Nat.cast_add] at h₁ h₂
  have hh : (X ∪ Y ∪ fullNames P β).card < E.card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    unfold X Y at h₁ h₂ ⊢
    unfold E
    linarith only [hx,hy,h₁,h₂,ht.supply.outside i hi,ht.errors.outside (G.left i),
      hb.direct i hi,Progress.full p h hb]
  obtain ⟨c,hc,hf⟩ := exists_mem_notMem_of_card_lt_card hh
  obtain ⟨ha,hu⟩ := mem_filter.mp hc
  obtain ⟨hc,hr⟩ := mem_sdiff.mp ha
  refine ⟨c,hc,fun he => hf (mem_union_right _ he),?_⟩
  intro v hv ha
  apply hf
  apply mem_union_left
  rw [G.shape,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hr⟩)
  apply mem_union_right
  refine mem_sdiff.mpr ⟨ha,?_⟩
  intro ht
  obtain ⟨j,hv,hj⟩ := taken_iff.mp ht
  exact hu ⟨j,mem_univ _,hv,hj⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowExceptional

section FlowInsertHole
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

variable (h : G.Progress R B S P Q β τ)
include h
omit [Fintype V]

theorem Progress.fresh_hole (hi : i ∉ rows S) : i ∈ missed (R ∪ B) :=
  mem_sdiff.mpr ⟨mem_univ _,fun hm => hi (h.old hm)⟩

theorem Progress.direct (hi : i ∉ rows S) (hc : c ∈ G.available i) (hf : c ∉ fullNames P β)
    (ha : ∀ v ∈ H i, c ∉ taken H S v) :
    G.Progress R B (insert (i,c) S) (insert (i,c) P) Q β τ := by
  have hP : P ⊆ insert (i,c) P := subset_insert _ _
  have hs : S ⊆ insert (i,c) S := subset_insert _ _
  refine ⟨h.legal.add hi hc ha,h.fixed.trans hs,insert_subset_insert _ h.holes,
    h.helpers.trans hs,?_,?_,?_,?_,h.need,name_step h.uses hf i,h.places,?_,?_⟩
  · exact insert_subset (mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_insert_self _ _))))
      (h.only.trans (union_subset_union Subset.rfl (union_subset_union
        (union_subset_union Subset.rfl hP) Subset.rfl)))
  · rw [rows,image_insert]
    exact insert_subset (h.fresh_hole hi) h.fresh
  · simp only [rows,image_insert]
    have hx := h.domain
    unfold rows at hx
    rw [hx,union_insert]
  · exact fun v hv => (h.keep v hv).trans (taken_sub hs v)
  · exact fun v hv => (h.senders v hv).trans (card_le_card (at_sub hP _))
  exact h.count.trans (card_le_card hP)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInsertHole

section FlowGains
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

variable (h : G.Progress R B S P Q β τ)
include h

omit [Fintype V] in
theorem Progress.helper_count (c : C) :
    (singleName Q c).card ≤ (G.unserved (R ∪ B) c).card := by
  apply card_le_card_of_injOn (fun e => G.left e.1)
  · intro e he
    obtain ⟨he,ha⟩ := mem_filter.mp he
    exact ha ▸ h.need e he
  intro e he b hb hu
  obtain ⟨he,hc⟩ := mem_filter.mp he
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  change G.left e.1 = G.left b.1 at hu
  have hv : G.left e.1 ∈ H b.1 := by rw [hu]; exact G.at_left _
  exact h.legal.match_rows _ (h.helpers he) _ (h.helpers hb)
    (.inr (G.left e.1,c)) (occ.mpr ⟨G.at_left _,hc.symm⟩) (occ.mpr ⟨hv,hb'.symm⟩)

theorem Progress.used_sub (T : Finset (I × C)) (c : C) :
    G.newlyUsed T S c ⊆ G.newlyUsed T (R ∪ B) c ∪ touched H (singleName P c) ∪
      touched H (singleName Q c) := by
  intro v hv
  obtain ⟨hv,hx⟩ := mem_filter.mp hv
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
  obtain ⟨i,hi,he⟩ := taken_iff.mp ha
  have hu : (i,c) ∈ R ∪ B → v ∈ G.newlyUsed T (R ∪ B) c :=
    fun hh => mem_filter.mpr ⟨hv,mem_sdiff.mpr ⟨taken_iff.mpr ⟨i,hi,hh⟩,hb⟩⟩
  rcases mem_union.mp (h.only he) with hr|hh
  · exact mem_union_left _ (mem_union_left _ (hu (mem_union_left _ hr)))
  rcases mem_union.mp hh with hh|hq
  · apply mem_union_left
    rcases mem_union.mp hh with hh|hp
    · exact mem_union_left _ (hu (mem_union_right _ hh))
    exact mem_union_right _ (touched_mem (e := (i,c)) (mem_filter.mpr ⟨hp,rfl⟩) hi)
  exact mem_union_right _ (touched_mem (e := (i,c)) (mem_filter.mpr ⟨hq,rfl⟩) hi)

theorem Progress.gains (p : G.Prepared M T R B F β b₀) (D : Geometry H 2 n N)
    (hb : 2 ≤ β) (hc : c ∉ F) :
    ((G.newlyUsed T S c).card : ℝ) ≤ 12*β := by
  have hu := (Nat.cast_le.mpr (h.helper_count c)).trans (p.absent c hc)
  have h₁ := (Nat.cast_le (α := ℝ)).mpr
    (card_union_le (G.newlyUsed T (R ∪ B) c) (touched H (singleName P c)))
  have h₂ := (Nat.cast_le (α := ℝ)).mpr
    ((card_le_card (h.used_sub T c)).trans (card_union_le _ _))
  rw [Nat.cast_add] at h₁ h₂
  linarith only [h₁,h₂,p.gained c hc,touched_bound D (singleName P c),
    touched_bound D (singleName Q c),h.uses c,hu,hb]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowGains

section FlowCapacity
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

/-- Demand inequality after the permanent sparse assignment. -/
def Capacity (G : StarGraph H C) (M : Finset (I × C)) :=
  ∀ v ∈ G.centres, (through H v).card ≤
    (G.demand v).card + (taken H M v \ G.demand v).card

omit [Fintype V] in
theorem Capacity.free_count (hc : G.Capacity M) (hl : Legal G S) (hm : M ⊆ S)
    (hv : v ∈ G.centres) :
    (through H v ∩ missed S).card ≤ (G.need S v).card := by
  have ha : taken H M v \ G.demand v ⊆ taken H S v \ G.demand v :=
    fun _ he => mem_sdiff.mpr ⟨taken_sub hm v (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
  have hx := card_le_card ha
  have h₁ := card_sdiff_add_card_inter (taken H S v) (G.demand v)
  have h₂ := card_sdiff_add_card_inter (G.demand v) (taken H S v)
  rw [inter_comm] at h₂
  have hu := taken_count hl.match_rows v
  have hh := hc v hv
  unfold need
  omega

theorem Progress.free (h : G.Progress R B S P Q β τ)
    (p : G.Prepared M T R B F β b₀) (hc : G.Capacity M) (hi : i ∉ rows S) :
    ∃ c ∈ G.need S (G.left i), c ∉ F ∧ G.left i ∈ G.unserved (R ∪ B) c := by
  have hv := G.fromCentre i
  have hm := hc.free_count h.legal (p.fixed.trans h.fixed) hv
  have ha : i ∈ through H (G.left i) ∩ missed S :=
    mem_inter.mpr ⟨through_iff.mpr (G.at_left _),mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨c,hh⟩ := card_pos.mp ((card_pos.mpr ⟨i,ha⟩).trans_le hm)
  refine ⟨c,hh,?_,unserved_sub (G := G) h.keep c (mem_filter.mpr ⟨hv,hh⟩)⟩
  intro he
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hh
  exact hn (taken_sub h.fixed _ (p.covered _ hv (mem_inter.mpr ⟨hu,he⟩)))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowCapacity

section FlowExclude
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

variable {A : Finset I} {z : I → V} {w : V} {Y₀ : Finset V}
variable (hs : Switches H L T E n N κ v w z c Y F)
include hs

omit [Fintype V] [Fintype C] [Fintype I] in
omit [DecidableEq C] in
theorem Switches.reject_rows (A : Finset I) :
    ((E.filter fun e => e.1 ∈ A).card : ℝ) ≤ A.card := by
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn Prod.fst (fun _ he => (mem_filter.mp he).2)
    (hs.row.mono (filter_subset _ _))

omit [Fintype V] [Fintype C] [Fintype I] in
omit [DecidableEq I] in
theorem Switches.reject_names (Z : Finset C) :
    ((E.filter fun e => e.2 ∈ Z).card : ℝ) ≤ Z.card := by
  apply Nat.cast_le.mpr
  exact card_le_card_of_injOn Prod.snd (fun _ he => (mem_filter.mp he).2)
    (hs.name.mono (filter_subset _ _))

omit [Fintype V] [Fintype C] [Fintype I] in
omit [DecidableEq I] [DecidableEq C] in
theorem Switches.reject_receivers (Y₀ : Finset V) :
    ((E.filter fun e => z e.1 ∈ Y₀).card : ℝ) ≤ (Y₀.card : ℝ)*(N/n) := by
  rw [← sum_card_fiberwise_eq_card_filter E Y₀ (fun e => z e.1),Nat.cast_sum,← nsmul_eq_mul,
    ← sum_const]
  exact sum_le_sum fun u _ => hs.receiver u

omit [Fintype V] in
theorem Switches.at_centre (e : I × C) (he : e ∈ E) : e ∈ atVertex H T v := by
  obtain ⟨ht,hx,_⟩ := hs.witnesses _ he
  exact atVertex_iff.mpr ⟨by rw [hx]; simp,ht⟩

omit [Fintype V] in
theorem Switches.choose (h : loss H T R v + A.card + Z.card +
      (Y₀.card : ℝ)*(N/n) < κ^3/100000*N) :
    ∃ e ∈ E, e ∈ R ∧ e.1 ∉ A ∧ e.2 ∉ Z ∧ z e.1 ∉ Y₀ := by
  let X := atVertex H (T \ R) v
  let D := E.filter fun e => e.1 ∈ A
  let B := E.filter fun e => e.2 ∈ Z
  let U := E.filter fun e => z e.1 ∈ Y₀
  have ha : (X ∪ D ∪ B ∪ U).card < E.card := by
    have h₁ := (Nat.cast_le (α := ℝ)).mpr (card_union_le X D)
    have h₂ := (Nat.cast_le (α := ℝ)).mpr (card_union_le (X ∪ D) B)
    have h₃ := (Nat.cast_le (α := ℝ)).mpr (card_union_le (X ∪ D ∪ B) U)
    rw [Nat.cast_add] at h₁ h₂ h₃
    apply (Nat.cast_lt (α := ℝ)).mp
    have hh : (X.card : ℝ) + A.card + Z.card + (Y₀.card : ℝ)*(N/n) < (E.card : ℝ) :=
      h.trans_le hs.size
    have hd : (D.card : ℝ) ≤ A.card := hs.reject_rows _
    have hb : (B.card : ℝ) ≤ Z.card := hs.reject_names _
    have hu : (U.card : ℝ) ≤ (Y₀.card : ℝ)*(N/n) := hs.reject_receivers _
    linarith only [h₁,h₂,h₃,hh,hd,hb,hu]
  obtain ⟨e,he,hn⟩ := exists_mem_notMem_of_card_lt_card ha
  obtain ⟨hv,ht⟩ := atVertex_iff.mp (hs.at_centre _ he)
  simp only [mem_union,not_or] at hn
  exact ⟨e,he,by_contra (fun hh => hn.1.1.1
      (atVertex_iff.mpr ⟨hv,mem_sdiff.mpr ⟨ht,hh⟩⟩)),
    fun hx => hn.1.1.2 (mem_filter.mpr ⟨he,hx⟩),
    fun hx => hn.1.2 (mem_filter.mpr ⟨he,hx⟩),
    fun hx => hn.2 (mem_filter.mpr ⟨he,hx⟩)⟩

end
end ListEFL.Flow.Matrix
end FlowExclude

section FlowHelperSelection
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
variable (p : G.Prepared M T R B F β b₀) (h : G.Progress R B S P Q β τ)
include p h
variable (hb : G.CrossBudget b₀ β τ d ζ L₀ κ n N)
include hb

theorem Progress.select (D : Geometry H 2 n N) (hi : i ∈ G.normal)
    (hc : c ∉ F)
    (hs : Switches H G.available T E n N κ (G.left i) (G.right i)
      (G.other (G.left i)) c (G.receivers c) (G.available i)) :
    ∃ e ∈ E, e ∈ R ∧ e.1 ∉ rows (B ∪ P ∪ Q) ∧
      e.2 ∉ fullNames P β ∪ (taken H S (G.right i) \ taken H T (G.right i)) ∧
      G.other (G.left i) e.1 ∉ fullReceivers G Q τ ∪ G.newlyUsed T S c := by
  let A := through H (G.left i) ∩ rows (B ∪ P ∪ Q)
  let Z := fullNames P β ∪ (taken H S (G.right i) \ taken H T (G.right i))
  let Y := fullReceivers G Q τ ∪ G.newlyUsed T S c
  have h₀ : B ∪ P ∪ Q ⊆ S := union_subset (union_subset h.fixed h.holes) h.helpers
  have ha : (A.card : ℝ) ≤ 3*b₀ (G.left i) := by
    unfold A
    rw [star_card (h.legal.match_rows.sub h₀)]
    exact Progress.at_centre p h (G.fromCentre i)
  have hw := G.right_out (fun he => (mem_sdiff.mp hi).2 (mem_union_left _ he))
  have hz : (Z.card : ℝ) ≤ L₀ + (2*b₀ (G.right i)+τ+1) := by
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add]
    exact add_le_add (Progress.full p h hb) (Progress.at_receiver p h hw)
  have hy : (Y.card : ℝ) ≤ ζ*n+12*β := by
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add]
    exact add_le_add (Progress.marked p h hb D) (h.gains p D hb.names hc)
  have hn := D.np
  have hh := mul_le_mul_of_nonneg_right hy (div_nonneg D.Np.le hn.le)
  rw [add_mul,show ζ*n*(N/n) = ζ*N by field_simp] at hh
  obtain ⟨e,he,hr,hx,hz',hy'⟩ := hs.choose (R := R) (A := A) (Z := Z) (Y₀ := Y)
    (by linarith only [ha,hz,hh,hb.exchange i hi,p.removed (G.left i)])
  have hx' := (atVertex_iff.mp (hs.at_centre _ he)).1
  exact ⟨e,he,hr,fun hu => hx (mem_inter.mpr ⟨through_iff.mpr hx',hu⟩),hz',hy'⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowHelperSelection

section FlowExchange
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

/-- The row i is a hole, j currently carries a. Give c to j and a to i. -/
structure Exchange (G : StarGraph H C) (R B S P Q : Finset (I × C)) (β τ : ℝ)
    (i j : I) (c a : C) : Prop where
  hole : i ∉ rows S
  cross : G.right i ∉ G.centres
  helper : (j,a) ∈ S
  movable : j ∉ rows (B ∪ P ∪ Q)
  same : G.left j = G.left i
  other : G.right j ≠ G.right i
  away : G.right j ∉ G.centres
  different : a ≠ c
  first : a ∈ G.available i
  second : c ∈ G.available j
  fresh : c ∉ taken H S (G.left i)
  open_left : c ∉ taken H S (G.right j)
  open_right : a ∉ taken H S (G.right i)
  demand : G.left j ∈ G.unserved (R ∪ B) c
  place : G.right j ∉ fullReceivers G Q τ
  colour : a ∉ fullNames P β

omit [Fintype V] [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C] in
theorem orient (hx : H j = {x,z}) (hz : z ∉ G.centres) :
    G.left j = x ∧ G.right j = z := by
  have hl := G.at_left j
  have hr := G.at_right j
  rw [hx,mem_insert,mem_singleton] at hl hr
  have he := hl.resolve_right (fun he => hz (he ▸ G.fromCentre _))
  exact ⟨he,hr.resolve_left (fun hu => G.diff j (he.trans hu.symm))⟩

variable (p : G.Prepared M T R B F β b₀) (h : G.Progress R B S P Q β τ)
include p h
variable (hb : G.CrossBudget b₀ β τ d ζ L₀ κ n N)
include hb

theorem Progress.exchange (D : Geometry H 2 n N) (hi : i ∈ G.normal) (hn : i ∉ rows S)
    (ht : G.Initial M T κ d n N) (hcap : G.Capacity M) :
    ∃ j c a, G.Exchange R B S P Q β τ i j c a := by
  obtain ⟨c,hc,hf,hu⟩ := h.free p hcap hn
  obtain ⟨ha,hx⟩ := mem_sdiff.mp hc
  obtain ⟨E,hs⟩ := ht.supply.routes i hi c ha
  obtain ⟨⟨j,a⟩,he,hr,hm,hz,hy⟩ := Progress.select p h hb D hi hf hs
  obtain ⟨_,he',hz',hw,hc,ha,hne,h₁,h₂⟩ := hs.witnesses _ he
  have hx' := G.right_out (fun hu => (mem_sdiff.mp hi).2 (mem_union_left _ hu))
  have h₃ := (mem_filter.mp hz').2.1
  have hh := orient (G := G) he' h₃
  have hj := h.active hr hm (p.legal.match_rows.sub subset_union_left)
  dsimp only at hh h₃ hw h₁ hy
  refine ⟨j,c,a,hn,hx',hj,hm,hh.1,hh.2.trans_ne hw,hh.2.symm ▸ h₃,hne,ha,hc,hx,?_,?_,
    hh.1.symm ▸ hu,?_,fun hx => hz (mem_union_left _ hx)⟩
  · rw [hh.2]
    intro hx
    exact hy (mem_union_right _ (mem_filter.mpr
      ⟨mem_compl.mpr h₃,mem_sdiff.mpr ⟨hx,fun ht => h₁ (taken_iff.mp ht)⟩⟩))
  · intro hx
    exact hz (mem_union_right _ (mem_sdiff.mpr ⟨hx,fun ht => h₂ (taken_iff.mp ht)⟩))
  rw [hh.2]
  exact fun hx => hy (mem_union_left _ hx)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowExchange

section FlowVacate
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

omit [Fintype V]
omit [Fintype I] [Fintype C] in
theorem erase_row (ht : Matching (edge H) S) (he : (j,a) ∈ S) :
    j ∉ rows (S.erase (j,a)) := by
  intro hx
  obtain ⟨b,hb⟩ := row_iff.mp hx
  obtain ⟨hn,hb⟩ := mem_erase.mp hb
  exact hn (unique ht hb he rfl)

theorem erase_name (ht : Matching (edge H) S) (he : (j,a) ∈ S) (hv : v ∈ H j) :
    a ∉ taken H (S.erase (j,a)) v := by
  intro hx
  obtain ⟨k,hk,hb⟩ := taken_iff.mp hx
  obtain ⟨hn,hb⟩ := mem_erase.mp hb
  exact hn (ht _ hb _ he (.inr (v,a)) (occ.mpr ⟨hk,rfl⟩) (occ.mpr ⟨hv,rfl⟩))

theorem free_insert (hf : a ∉ taken H P v) (hne : a ≠ c) (i : I) :
    a ∉ taken H (insert (i,c) P) v := by
  intro ha
  obtain ⟨k,hk,he⟩ := taken_iff.mp ha
  rcases mem_insert.mp he with hu|hu
  · exact hne (Prod.mk.inj hu).2
  exact hf (taken_iff.mpr ⟨k,hk,hu⟩)

omit [Fintype I] [Fintype C] in
theorem preserve_rows (he : (j,a) ∈ S) (c : C) :
    rows (insert (j,c) (S.erase (j,a))) = rows S := by
  conv => rhs; rw [← insert_erase he]
  simp only [rows,image_insert]

def swapped (S : Finset (I × C)) (i j : I) (c a : C) :=
  insert (i,a) (insert (j,c) (S.erase (j,a)))

omit [Fintype I] [Fintype C] in
theorem swapped_rows (he : (j,a) ∈ S) (i : I) (c : C) :
    rows (swapped S i j c a) = insert i (rows S) := by
  rw [swapped,rows,image_insert]
  exact congrArg (insert i) (preserve_rows he c)

omit [Fintype I] [Fintype C] in
theorem swapped_sub (hs : P ⊆ S) (hm : j ∉ rows P) (i : I) (a c : C) :
    P ⊆ swapped S i j c a := by
  intro e he
  apply mem_insert_of_mem
  apply mem_insert_of_mem
  refine mem_erase.mpr ⟨?_,hs he⟩
  rintro rfl
  exact hm (row_iff.mpr ⟨_,he⟩)

end
end ListEFL.Flow.Matrix
end FlowVacate

section FlowInstall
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

theorem Exchange.legal (h : Legal G S) : Legal G (swapped S i j c a) := by
  have hS := h.sub (erase_subset (j,a) S)
  have hs : Legal G (insert (j,c) (S.erase (j,a))) := by
    refine hS.add (erase_row h.match_rows f.helper) f.second ?_
    intro v hv ha
    have hc := taken_sub (erase_subset _ _) v ha
    rw [G.shape,mem_insert,mem_singleton,f.same] at hv
    rcases hv with rfl|rfl
    · exact f.fresh hc
    exact f.open_left hc
  apply hs.add _ f.first
  · intro v hv
    apply free_insert _ f.different
    rw [G.shape,mem_insert,mem_singleton] at hv
    rcases hv with hx|hx
    · rw [hx,← f.same]
      exact erase_name h.match_rows f.helper (G.at_left _)
    rw [hx]
    exact fun ha => f.open_right (taken_sub (erase_subset _ _) _ ha)
  rw [preserve_rows f.helper]
  exact f.hole

theorem Exchange.retains (hv : v ∈ G.centres) :
    taken H S v ⊆ taken H (swapped S i j c a) v := by
  intro b hb
  obtain ⟨k,hv',hk⟩ := taken_iff.mp hb
  by_cases he : (k,b) = (j,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [G.shape,mem_insert,mem_singleton] at hv'
    have hx := hv'.resolve_right fun hh => f.away (hh ▸ hv)
    rw [hx,f.same]
    exact taken_iff.mpr ⟨i,G.at_left _,mem_insert_self _ _⟩
  exact taken_iff.mpr ⟨k,hv',mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨he,hk⟩))⟩

theorem Exchange.limit (h : G.Progress R B S P Q β τ) (hv : v ∉ G.centres) :
    ((atVertex H (insert (j,c) Q) v).card : ℝ) ≤ τ+1 := by
  rw [at_insert]
  split
  · rename_i hx
    rw [G.shape,mem_insert,mem_singleton] at hx
    have he := hx.resolve_left fun hu => hv (hu.symm ▸ G.fromCentre j)
    have hh : ((atVertex H Q v).card : ℝ) < τ := by
      apply lt_of_not_ge
      intro hn
      exact f.place (he ▸ mem_filter.mpr ⟨mem_compl.mpr hv,hn⟩)
    apply le_trans (Nat.cast_le.mpr (card_insert_le _ _))
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add hh.le le_rfl
  exact h.places _ hv

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInstall
