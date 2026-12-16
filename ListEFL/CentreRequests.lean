module

public import ListEFL.StarResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowAdaptive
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
variable {A : Finset I} {D Z₀ B₀ : Finset V}
variable {ok : Finset (I × C) → Prop}

def CanPair (H : I → Finset V) (D Y : Finset V) (c : C) (τ : ℝ)
    (ok : Finset (I × C) → Prop) :=
  ∀ S, ok S → ∀ D' ⊆ D, ∀ Y' ⊆ Y, (∀ x ∈ D' ∪ Y', c ∉ taken H S x) →
    Partners H (univ.filter fun i => ok (insert (i,c) S)) D' Y' τ

omit [Fintype V] in
theorem CanPair.extend (h : CanPair H D Y c τ ok) (he : EnoughPartners D Y τ)
    (hd : Disjoint D Y) (hok : ok P) (hf : ∀ x ∈ D ∪ Y, c ∉ taken H P x) :
    ∃ S, ok S ∧ P ⊆ S ∧ ∀ v ∈ D, c ∈ taken H S v := by
  induction D using Finset.strongInductionOn generalizing Y P with
  | _ D ih =>
    obtain hD|⟨v,hv⟩ := D.eq_empty_or_nonempty
    · subst D
      exact ⟨P,hok,Subset.rfl,fun _ hx => (notMem_empty _ hx).elim⟩
    have hp := h P hok D Subset.rfl Y Subset.rfl hf
    obtain ⟨i,hi,u,_,hx,hy⟩ := hp.next he hd hv
    let B : Finset V := {v,u}
    have ha : D \ B ⊂ D :=
      ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs hv)).2 (mem_insert_self _ _)⟩
    have hc : CanPair H (D \ B) (Y \ B) c τ ok := by
      intro S hs D' hd' Y' hy'
      exact h S hs D' (hd'.trans sdiff_subset) Y' (hy'.trans sdiff_subset)
    have hn : ∀ x ∈ (D \ B) ∪ (Y \ B), c ∉ taken H (insert (i,c) P) x := by
      intro x hh he
      obtain ⟨j,hj,hp⟩ := taken_iff.mp he
      rcases mem_insert.mp hp with hh'|hh'
      · have heq : j = i := congrArg Prod.fst hh'
        rw [heq,hx] at hj
        exact (mem_union.mp hh).elim (fun he => (mem_sdiff.mp he).2 hj)
          (fun he => (mem_sdiff.mp he).2 hj)
      exact hf x (union_subset_union sdiff_subset sdiff_subset hh) (taken_iff.mpr ⟨j,hj,hh'⟩)
    obtain ⟨S,hs,ht,hd'⟩ := ih (D \ B) ha hc hy (hd.mono sdiff_subset sdiff_subset)
      (mem_filter.mp hi).2 hn
    refine ⟨S,hs,(subset_insert _ _).trans ht,?_⟩
    intro x hh
    by_cases hm : x ∈ B
    · exact taken_iff.mpr ⟨i,hx.symm ▸ hm,ht (mem_insert_self _ _)⟩
    exact hd' x (mem_sdiff.mpr ⟨hh,hm⟩)

end
end ListEFL.Flow.Matrix
end FlowAdaptive

section FlowDisplace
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

def displaced (T P : Finset (I × C)) := T.filter fun e => e.1 ∈ rows P
def singleName (E : Finset (I × C)) (a : C) := E.filter fun e => e.2 = a
def forbidden (T P : Finset (I × C)) (β : ℝ) :=
  popular (displaced T P) (fun e => {e.2}) β

section
omit [Fintype I] [Fintype V] [Fintype C]
theorem displaced_card (ht : Matching (edge H) T) (P : Finset (I × C)) :
    (displaced T P).card ≤ P.card :=
  (card_le_card_of_injOn Prod.fst (t := rows P)
    (fun _ h => (mem_filter.mp h).2)
    ((unique ht).mono (filter_subset _ _))).trans card_image_le

theorem displaced_growth (ht : Matching (edge H) T) (P : Finset (I × C))
    (e : I × C) (a : C) :
    (singleName (displaced T (insert e P)) a).card ≤
      (singleName (displaced T P) a).card + 1 := by
  let X := T.filter fun b => b.1 = e.1
  have hx : X.card ≤ 1 := by
    refine card_le_one.mpr fun b hb q hq => ?_
    obtain ⟨ha,hb⟩ := mem_filter.mp hb
    obtain ⟨hc,hd⟩ := mem_filter.mp hq
    exact unique ht ha hc (hb.trans hd.symm)
  have hh : singleName (displaced T (insert e P)) a ⊆ singleName (displaced T P) a ∪ X := by
    intro b hb
    obtain ⟨ht,ha⟩ := mem_filter.mp hb
    obtain ⟨ht,hi⟩ := mem_filter.mp ht
    rw [rows,image_insert] at hi
    exact (mem_insert.mp hi).elim (fun he => mem_union_right _ (mem_filter.mpr ⟨ht,he⟩))
      (fun he => mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,he⟩,ha⟩))
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl hx))

theorem same_risk (h : ∀ a, (i,a) ∈ T → a ∉ F) (ha : a ∈ F) (c : C) :
    singleName (displaced T (insert (i,c) P)) a = singleName (displaced T P) a := by
  ext e
  constructor
  · intro he
    obtain ⟨hx,he⟩ := mem_filter.mp he
    obtain ⟨ht,hr⟩ := mem_filter.mp hx
    rw [rows,image_insert] at hr
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht,(mem_insert.mp hr).resolve_left ?_⟩,he⟩
    intro hi
    change e.1 = i at hi
    have hb : (i,e.2) ∈ T := by rw [← hi]; exact ht
    exact h _ hb (he.symm ▸ ha)
  intro he
  obtain ⟨hx,he⟩ := mem_filter.mp he
  obtain ⟨ht,hr⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,rows_sub (subset_insert _ _) hr⟩,he⟩
end

omit [Fintype I] [Fintype V] in
theorem risk_cap (ht : Matching (edge H) T)
    (hp : ∀ a, ((singleName (displaced T P) a).card : ℝ) ≤ β+1)
    (hi : ∀ a, (i,a) ∈ T → a ∉ forbidden T P β) (c a : C) :
    ((singleName (displaced T (insert (i,c) P)) a).card : ℝ) ≤ β+1 := by
  by_cases hh : a ∈ forbidden T P β
  · rw [same_risk hi hh]
    exact hp a
  have ha := unpopular a hh
  simp only [mem_singleton,show ∀ e : I × C, (a = e.2) = (e.2 = a) from fun _ => propext eq_comm] at ha
  have hb := (Nat.cast_le (α := ℝ)).mpr (displaced_growth ht P (i,c) a)
  rw [Nat.cast_add,Nat.cast_one] at hb
  exact hb.trans (add_le_add ha.le le_rfl)

end
end ListEFL.Flow.Matrix
end FlowDisplace

section FlowRisk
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

omit [Fintype C] [Fintype I] in
theorem colour_budget (hp : Matching (edge H) P) (he : ∀ i, (H i).Nonempty)
    (hf : ∀ e ∈ P, e.2 ∈ F) :
    P.card ≤ F.card * Fintype.card V := by
  have hx := sum_le_sum (s := F) fun a _ => occurrences hp he a
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr hf,sum_const,Nat.nsmul_eq_mul] at hx
  exact hx

theorem forbidden_bound (D : Geometry H r n N) (ht : Matching (edge H) T)
    (hp : Matching (edge H) P) (he : ∀ i, (H i).Nonempty)
    (hf : ∀ e ∈ P, e.2 ∈ F) (β : ℝ) :
    ((forbidden T P β).card : ℝ)*β ≤ (F.card : ℝ)*n := by
  have ha := popular_bound (displaced T P) (fun e => {e.2}) β
  simp only [card_singleton,Nat.cast_one,sum_const,nsmul_eq_mul,mul_one] at ha
  have hh := (Nat.cast_le (α := ℝ)).mpr ((displaced_card ht P).trans (colour_budget hp he hf))
  rw [Nat.cast_mul] at hh
  exact (ha.trans hh).trans (mul_le_mul_of_nonneg_left D.vertices (Nat.cast_nonneg _))

def bannedRows (T : Finset (I × C)) (F : Finset C) :=
  rows (T.filter fun e => e.2 ∈ F)

omit [Fintype V] in
theorem banned_bound (ht : Matching (edge H) T) (F : Finset C) (v : V) :
    (through H v ∩ bannedRows T F).card ≤ F.card := by
  let R := T.filter fun e => e.2 ∈ F
  have hr : Matching (edge H) R := ht.sub (filter_subset _ _)
  have hh : taken H R v ⊆ F := by
    intro a ha
    obtain ⟨i,_,hi⟩ := taken_iff.mp ha
    exact (mem_filter.mp hi).2
  change (through H v ∩ rows R).card ≤ _
  rw [star_card hr,← at_card hr]
  exact card_le_card hh

omit [Fintype V] in
theorem through_budget (hp : Matching (edge H) P) (hf : ∀ e ∈ P, e.2 ∈ F) (v : V) :
    (through H v ∩ rows P).card ≤ F.card := by
  rw [star_card hp,← at_card hp]
  apply card_le_card
  intro a ha
  obtain ⟨i,_,hi⟩ := taken_iff.mp ha
  exact hf _ hi

omit [Fintype V] [Fintype I] [Fintype C] in
theorem avoids_ban (hi : i ∉ bannedRows T F) : ∀ a, (i,a) ∈ T → a ∉ F :=
  fun a ha hf => hi (row_iff.mpr ⟨a,mem_filter.mpr ⟨ha,hf⟩⟩)

end
end ListEFL.Flow.Matrix
end FlowRisk

section FlowRestrict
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

def restricted (M T P : Finset (I × C)) (β : ℝ) :=
  rows M ∪ rows P ∪ bannedRows T (forbidden T P β)

structure Protected (G : StarGraph H C) (M T P : Finset (I × C)) (F : Finset C) (β : ℝ) : Prop where
  legal : Legal G (P ∪ M)
  names : ∀ e ∈ P, e.2 ∈ F
  limit : ∀ a, ((singleName (displaced T P) a).card : ℝ) ≤ β+1

omit [Fintype I] [Fintype V] [Fintype C] in
theorem Protected.partial (h : Protected G M T P F β) : Legal G P :=
  h.legal.sub subset_union_left

omit [Fintype V] in
theorem Protected.add (h : Protected G M T P F β) (ht : Matching (edge H) T) (hf : c ∈ F)
    (hi : i ∉ restricted M T P β) (hc : c ∈ G.available i)
    (he : ∀ v ∈ H i, c ∉ taken H (P ∪ M) v) :
    Protected G M T (insert (i,c) P) F β := by
  have hr : i ∉ rows (P ∪ M) := by
    rw [rows_union,union_comm]
    exact fun hx => hi (mem_union_left _ hx)
  refine ⟨?_,?_,risk_cap ht h.limit
    (avoids_ban (fun hx => hi (mem_union_right _ hx))) c⟩
  · rw [insert_union]
    exact h.legal.add hr hc he
  intro e hh
  rcases mem_insert.mp hh with rfl|hh
  · exact hf
  exact h.names e hh

theorem Protected.budget (h : Protected G M T P F β)
    (D : Geometry H 2 n N) (ht : Matching (edge H) T)
    (hb : 0 < β) (hf : (F.card : ℝ) ≤ θ*N) (hf' : (F.card : ℝ)*n ≤ θ*N*β)
    (hv : ((atVertex H M v).card : ℝ) ≤ θ*N) :
    ((through H v ∩ restricted M T P β).card : ℝ) ≤ 3*θ*N := by
  have hm := (h.legal.sub (show M ⊆ P ∪ M from subset_union_right)).match_rows
  have hp := h.partial.match_rows
  have hu := (Nat.cast_le (α := ℝ)).mpr (through_budget hp h.names v)
  have hw := forbidden_bound D ht hp (fun i => ⟨_,G.at_left i⟩) h.names β
  have he := ((Nat.cast_le (α := ℝ)).mpr (banned_bound ht (forbidden T P β) v)).trans
    (le_of_mul_le_mul_right (hw.trans hf') hb)
  have h₀ := (Nat.cast_le (α := ℝ)).mpr
    (card_union_le (through H v ∩ rows M) (through H v ∩ rows P))
  have h₁ := (Nat.cast_le (α := ℝ)).mpr
    (card_union_le ((through H v ∩ rows M) ∪ (through H v ∩ rows P))
      (through H v ∩ bannedRows T (forbidden T P β)))
  rw [Nat.cast_add,star_card hm] at h₀
  rw [Nat.cast_add] at h₁
  rw [restricted,inter_union_distrib_left,inter_union_distrib_left]
  linarith only [h₀,h₁,hu,hf,hv,he]

end
end ListEFL.Flow.Matrix
end FlowRestrict

section FlowRequests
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

def reserve (G : StarGraph H C) (M : Finset (I × C)) (c : C) :=
  (G.receivers c).filter fun v => c ∉ taken H M v

/-- Hypotheses for the assignment of a small exceptional family of names. -/
structure Requests (G : StarGraph H C) (M T : Finset (I × C)) (F : Finset C)
    (θ κ β n N : ℝ) : Prop where
  geometry : Geometry H 2 n N
  initial : Matching (edge H) T
  fixed : Legal G M
  sparse : ∀ v ∈ G.centres, ((atVertex H M v).card : ℝ) ≤ θ*N
  many : ∀ v ∈ G.centres, ∀ c ∈ G.frequent v,
    N-N/n-θ*N ≤ ((G.bearing v c).card : ℝ)
  receivers : ∀ c ∈ F, (G.unserved M c).Nonempty → κ/20*n ≤ ((G.reserve M c).card : ℝ)
  fine : N/n ≤ θ*N
  gap : 1200*θ ≤ κ
  pos : 0 < β
  few : (F.card : ℝ) ≤ θ*N
  total : (F.card : ℝ)*n ≤ θ*N*β

variable (h : G.Requests M T F θ κ β n N)
include h

theorem Requests.position (hv : v ∈ G.unserved M c)
    (Y : Finset V) (hY : κ/40*n ≤ (Y.card : ℝ)) (hp : Protected G M T P F β) :
    ∃ i ∈ G.bearing v c, G.other v i ∈ Y ∧ i ∉ restricted M T P β := by
  obtain ⟨ha,hb⟩ := mem_filter.mp hv
  have hc := (mem_sdiff.mp (mem_sdiff.mp hb).1).1
  have hg := h.geometry
  have hx : ∀ i ∈ G.bearing v c, v ∈ H i := fun _ hi => through_iff.mp (mem_filter.mp hi).1
  have hm := spokes_count (z := G.other v) hg hx (fun _ hi => (G.both (hx _ hi)).1)
    (fun _ hi => (G.both (hx _ hi)).2.symm) v (h.many v ha c hc) hY
  have hr := hp.budget hg h.initial h.pos h.few h.total (h.sparse v ha)
  by_contra hh
  have hs : spokes (G.bearing v c) (G.other v) v Y ⊆ through H v ∩ restricted M T P β := by
    intro i hi
    obtain ⟨he,hu⟩ := mem_filter.mp hi
    exact mem_inter.mpr ⟨(mem_filter.mp he).1,by_contra fun hn =>
      hh ⟨i,he,(mem_erase.mp hu).2,hn⟩⟩
  have hz := hm.trans (((Nat.cast_le (α := ℝ)).mpr (card_le_card hs)).trans hr)
  linarith only [hz,h.fine,mul_le_mul_of_nonneg_right h.gap hg.Np.le,div_pos hg.Np hg.np]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowRequests

section FlowServeOne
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

variable (h : G.Requests M T F θ κ β n N)
include h

theorem Requests.canPair (hc : c ∈ F) :
    CanPair H (G.unserved M c) (G.reserve M c) c (κ/40*n)
      (fun P => Protected G M T P F β) := by
  intro S hs D' hd Y' hy hu v hv B hb hx
  obtain ⟨i,hi,he,hr⟩ := h.position (hd hv) B hx hs
  refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,G.other v i,he,G.ends (through_iff.mp (mem_filter.mp hi).1)⟩
  have hv' : v ∈ H i := through_iff.mp (mem_filter.mp hi).1
  have ha : ∀ u ∈ H i, u ∈ D' ∪ Y' := by
    intro u hh
    rw [G.ends hv',mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact mem_union_left _ hv
    exact hb he
  have hf : ∀ u ∈ D' ∪ Y', c ∉ G.blocks u ∧ c ∉ taken H M u := by
    intro u hh
    rcases mem_union.mp hh with hd'|hy'
    · obtain ⟨_,hm⟩ := mem_filter.mp (hd hd')
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
      exact ⟨(mem_sdiff.mp h₁).2,h₂⟩
    obtain ⟨hv,hm⟩ := mem_filter.mp (hy hy')
    exact ⟨(mem_filter.mp hv).2.2,hm⟩
  refine hs.add h.initial hc hr ((G.available_iff i c).mpr
    ⟨(mem_filter.mp hi).2,fun u hh => (hf u (ha u hh)).1⟩) ?_
  intro u hh
  rw [taken_union]
  exact fun ht => (mem_union.mp ht).elim (hu u (ha u hh)) (hf u (ha u hh)).2

theorem Requests.serve (hc : c ∈ F) (hp : Protected G M T P F β)
    (hx : ∀ e ∈ P, e.2 ≠ c) :
    ∃ S, Protected G M T S F β ∧ P ⊆ S ∧ ∀ v ∈ G.unserved M c, c ∈ taken H S v := by
  obtain h₀|h₀ := (G.unserved M c).eq_empty_or_nonempty
  · exact ⟨P,hp,Subset.rfl,by simp [h₀]⟩
  have he : EnoughPartners (G.unserved M c) (G.reserve M c) (κ/40*n) :=
    .inl (by linarith only [h.receivers c hc h₀])
  have hd : Disjoint (G.unserved M c) (G.reserve M c) := by
    exact disjoint_left.mpr fun _ hv hy => (mem_filter.mp (mem_filter.mp hy).1).2.1 (mem_filter.mp hv).1
  apply (h.canPair hc).extend he hd hp
  intro u _ hu
  obtain ⟨i,_,hi⟩ := taken_iff.mp hu
  exact hx _ hi rfl

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowServeOne

section FlowServeAll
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

theorem Requests.sub (h : G.Requests M T F θ κ β n N) (hs : Z ⊆ F) :
    G.Requests M T Z θ κ β n N := by
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hs)
  exact ⟨h.geometry,h.initial,h.fixed,h.sparse,h.many,fun c hh => h.receivers c (hs hh),
    h.fine,h.gap,h.pos,hc.trans h.few,(mul_le_mul_of_nonneg_right hc h.geometry.np.le).trans h.total⟩

theorem Requests.serve_all (h : G.Requests M T F θ κ β n N) :
    ∃ P, Protected G M T P F β ∧ ∀ c ∈ F, ∀ v ∈ G.unserved M c, c ∈ taken H P v := by
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅,⟨by simpa using h.fixed,by simp,?_⟩,by simp⟩
    intro c
    have hb := h.pos
    simp [singleName,displaced,rows]
    linarith only [hb]
  | @insert c F hc ih =>
    obtain ⟨P,hp,hf⟩ := ih (h.sub (subset_insert c F))
    have hh : Protected G M T P (insert c F) β :=
      ⟨hp.legal,fun _ he => mem_insert_of_mem (hp.names _ he),hp.limit⟩
    obtain ⟨S,hs,ha,hb⟩ := h.serve (mem_insert_self c F) hh
      (fun _ he hx => hc (hx ▸ hp.names _ he))
    refine ⟨S,hs,?_⟩
    intro a hx v hv
    rcases mem_insert.mp hx with rfl|hx
    · exact hb v hv
    exact taken_sub ha v (hf a hx v hv)

theorem Requests.cover_all (h : G.Requests M T F θ κ β n N) :
    ∃ P, Protected G M T P F β ∧ ∀ v ∈ G.centres, G.demand v ∩ F ⊆ taken H (P ∪ M) v := by
  obtain ⟨P,hp,hs⟩ := h.serve_all
  refine ⟨P,hp,?_⟩
  intro v hv c hc
  rw [taken_union]
  obtain ⟨ha,hf⟩ := mem_inter.mp hc
  by_cases he : c ∈ taken H M v
  · exact mem_union_right _ he
  exact mem_union_left _ (hs c hf v (mem_filter.mpr ⟨hv,mem_sdiff.mpr ⟨ha,he⟩⟩))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowServeAll

section FlowKeep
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

def retained (H : I → Finset V) (T M P : Finset (I × C)) (F : Finset C) :=
  (survivors H T M).filter fun e => e.2 ∉ F ∧ e.1 ∉ rows P

def protectedStart (H : I → Finset V) (T M P : Finset (I × C)) (F : Finset C) :=
  retained H T M P F ∪ (P ∪ M)

theorem retained_sub : retained H T M P F ⊆ T :=
  (filter_subset _ _).trans (filter_subset _ _)

omit [Fintype V] in
theorem Protected.star_bound (h : Protected G M T P F β) (v : V) :
    (atVertex H P v).card ≤ F.card := by
  rw [← star_card h.partial.match_rows]
  exact through_budget h.partial.match_rows h.names v

theorem Protected.start (h : Protected G M T P F β) (ht : Legal G T) :
    Legal G (protectedStart H T M P F) := by
  apply (ht.sub retained_sub).join h.legal
  intro e he
  obtain ⟨hs,hf,hr⟩ := mem_filter.mp he
  obtain ⟨_,hm,hc⟩ := mem_filter.mp hs
  refine ⟨by rw [rows_union]; exact fun ha => (mem_union.mp ha).elim hr hm,?_⟩
  intro v hv ha
  rw [taken_union] at ha
  rcases mem_union.mp ha with hu|hu
  · obtain ⟨i,_,hi⟩ := taken_iff.mp hu
    exact hf (h.names (i,e.2) hi)
  exact hc v hv hu

theorem Protected.retained_loss (h : Protected G M T P F β) (ht : Legal G T) (v : V) :
    loss H T (retained H T M P F) v ≤ 2*((atVertex H M v).card : ℝ) +
      (G.clashes M T v).card + 2*(F.card : ℝ) := by
  have hm := (h.legal.sub (show M ⊆ P ∪ M from subset_union_right)).match_rows
  let S := survivors H T M
  let A := (atVertex H T v).filter fun e => e.2 ∈ F
  let B := (atVertex H T v).filter fun e => e.1 ∈ rows P
  have ha : A.card ≤ F.card := by
    apply card_le_card_of_injOn Prod.snd
    · exact fun _ he => (mem_filter.mp he).2
    exact name_inj ht.match_rows (fun _ he => (atVertex_iff.mp (mem_filter.mp he).1).2)
      (fun _ he => (atVertex_iff.mp (mem_filter.mp he).1).1)
  have hb : B.card ≤ F.card :=
    (row_removals ht.match_rows h.partial.match_rows v).trans (h.star_bound v)
  have hs : atVertex H (S \ retained H T M P F) v ⊆ A ∪ B := by
    intro e he
    obtain ⟨hv,hx⟩ := atVertex_iff.mp he
    obtain ⟨he,hn⟩ := mem_sdiff.mp hx
    have hu : e ∈ atVertex H T v := atVertex_iff.mpr ⟨hv,(mem_filter.mp he).1⟩
    by_cases hx : e.2 ∈ F
    · exact mem_union_left _ (mem_filter.mpr ⟨hu,hx⟩)
    exact mem_union_right _ (mem_filter.mpr
      ⟨hu,by_contra fun hr => hn (mem_filter.mpr ⟨he,hx,hr⟩)⟩)
  apply le_trans (loss_triangle H T S _ v)
  unfold loss
  apply add_le_add
  · exact_mod_cast removal_bound G ht.match_rows hm v
  rw [two_mul]
  exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add ha hb))

end
end ListEFL.Flow.Matrix
end FlowKeep

section FlowExposed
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

def touched (H : I → Finset V) (P : Finset (I × C)) := Repair.cover H (rows P)

omit [Fintype I] [Fintype V] [Fintype C] [DecidableEq C] in
theorem touched_mem (he : e ∈ P) (hv : v ∈ H e.1) : v ∈ touched H P :=
  Repair.mem_cover.mpr ⟨e.1,row_iff.mpr ⟨e.2,he⟩,hv⟩

omit [Fintype C] [DecidableEq C] in
theorem touched_bound (D : Geometry H 2 n N) (P : Finset (I × C)) :
    ((touched H P).card : ℝ) ≤ 2*(P.card : ℝ) := by
  apply le_trans ((Nat.cast_le (α := ℝ)).mpr (card_biUnion_le (s := rows P) (t := H)))
  rw [Nat.cast_sum]
  have hh := sum_le_sum (s := rows P) fun i _ => D.rank i
  rw [sum_const,nsmul_eq_mul,mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_image_le) (by norm_num))

theorem after_displacement (G : StarGraph H C) (hc : c ∉ F) :
    G.unserved (protectedStart H T M P F) c ⊆ G.unserved (overlay H T M) c ∪
      touched H (singleName (displaced T P) c) := by
  intro v hv
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  obtain ⟨hd,hn⟩ := mem_sdiff.mp ha
  by_cases hm : c ∈ taken H (overlay H T M) v
  · obtain ⟨i,hi,he⟩ := taken_iff.mp hm
    rcases mem_union.mp he with he|he
    · have hh : i ∈ rows P := by
        by_contra hx
        exact hn (taken_iff.mpr ⟨i,hi,mem_union_left _ (mem_filter.mpr ⟨he,hc,hx⟩)⟩)
      exact mem_union_right _ (touched_mem (e := (i,c))
        (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he).1,hh⟩,rfl⟩) hi)
    exact (hn (taken_iff.mpr ⟨i,hi,mem_union_right _ (mem_union_right _ he)⟩)).elim
  exact mem_union_left _ (mem_filter.mpr ⟨hv,mem_sdiff.mpr ⟨hd,hm⟩⟩)

theorem Protected.ordinary_absent (h : Protected G M T P (G.special M T β) β)
    (D : Geometry H 2 n N) (hc : c ∉ G.special M T β) (hb : 2 ≤ β) :
    ((G.unserved (protectedStart H T M P (G.special M T β)) c).card : ℝ) ≤ 4*β := by
  have hu := StarGraph.ordinary hc
  have hs := after_displacement (T := T) (M := M) (P := P) G hc
  have hh := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans (card_union_le _ _))
  rw [Nat.cast_add] at hh
  linarith only [hh,hu.1,touched_bound D (singleName (displaced T P) c),h.limit c,hb]

end
end ListEFL.Flow.Matrix
end FlowExposed

section FlowPrepared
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

theorem Protected.ordinary_gain (h : Protected G M T P (G.special M T β) β)
    (hc : c ∉ G.special M T β) :
    ((G.newlyUsed T (protectedStart H T M P (G.special M T β)) c).card : ℝ) ≤ β := by
  apply le_trans _ (StarGraph.ordinary hc).2.le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  obtain ⟨hv,ha⟩ := mem_filter.mp hv
  obtain ⟨ht,hn⟩ := mem_sdiff.mp ha
  obtain ⟨i,hi,he⟩ := taken_iff.mp ht
  refine mem_filter.mpr ⟨hv,taken_iff.mpr ⟨i,hi,?_⟩⟩
  rcases mem_union.mp he with hu|hu
  · exact (hn (taken_iff.mpr ⟨i,hi,retained_sub hu⟩)).elim
  exact (mem_union.mp hu).resolve_left fun hx => hc (h.names (i,c) hx)

namespace StarGraph

def cost (H : I → Finset V) (M : Finset (I × C)) (F : Finset C) (d n N : ℝ) (v : V) :=
  2*((atVertex H M v).card : ℝ) + 2*(F.card : ℝ) + (M.card : ℝ)*16/n + 65*d*N

/-- B is fixed, R consists of assignments surviving from the original matching. -/
structure Prepared (G : StarGraph H C) (M T R B : Finset (I × C)) (F : Finset C)
    (β : ℝ) (b : V → ℝ) : Prop where
  legal : Legal G (R ∪ B)
  fixed : M ⊆ B
  old : R ⊆ T
  covered : ∀ v ∈ G.centres, G.demand v ∩ F ⊆ taken H B v
  absent : ∀ c ∉ F, ((G.unserved (R ∪ B) c).card : ℝ) ≤ 4*β
  gained : ∀ c ∉ F, ((G.newlyUsed T (R ∪ B) c).card : ℝ) ≤ β
  charge : ∀ v, ((atVertex H B v).card : ℝ) ≤ b v
  removed : ∀ v, loss H T R v ≤ b v
  holes : ∀ v, holesAt H (R ∪ B) v ≤ b v

theorem cost_total (D : Geometry H 2 n N) (hm : Legal G M) (F : Finset C)
    (hd : 0 ≤ d) :
    (∑ v, cost H M F d n N v) ≤ 20*(M.card : ℝ)+2*F.card*n+65*d*n*N := by
  unfold cost
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,sum_const,
    sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul]
  have hn := D.np
  have hp := D.Np
  have he := mul_le_mul_of_nonneg_right D.vertices
    (by positivity : 0 ≤ 2*(F.card : ℝ)+(M.card : ℝ)*16/n+65*d*N)
  have hh : n*((M.card : ℝ)*16/n) = (M.card : ℝ)*16 := by field_simp
  linarith only [he,hh,at_total D hm.match_rows]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowPrepared

section FlowPrepare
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

theorem prepare (h : G.Initial M T κ d n N) (hd : 0 ≤ d)
    (hq : G.Requests M T (G.special M T β) θ κ β n N) (hb : 2 ≤ β) :
    ∃ R B, G.Prepared M T R B (G.special M T β) β (cost H M (G.special M T β) d n N) := by
  obtain ⟨P,hp,hf⟩ := hq.cover_all
  let F := G.special M T β
  let R := retained H T M P F
  have ht : Legal G T := ⟨h.matching,h.listed⟩
  have hs : Legal G (R ∪ (P ∪ M)) := hp.start ht
  have hn := hq.geometry.np
  have hN := hq.geometry.Np
  have hr : ∀ v, loss H T R v + 33*d*N ≤ cost H M F d n N v := by
    intro v
    have hh := hp.retained_loss ht v
    unfold R F cost
    linarith only [hh,h.errors.clashes v]
  refine ⟨R,P ∪ M,hs,subset_union_right,retained_sub,hf,
    fun _ hc => hp.ordinary_absent hq.geometry hc hb,fun _ hc => hp.ordinary_gain hc,?_,?_,?_⟩
  · intro v
    rw [at_union]
    apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add]
    unfold cost
    have ha := (Nat.cast_le (α := ℝ)).mpr (hp.star_bound v)
    linarith only [ha,Nat.cast_nonneg (α := ℝ) (atVertex H M v).card,
      Nat.cast_nonneg (α := ℝ) (G.special M T β).card,show 0 ≤ (M.card : ℝ)*16/n by positivity,
      show 0 ≤ d*N by positivity]
  · intro v
    exact le_trans (le_add_of_nonneg_right (by positivity)) (hr v)
  intro v
  have hx : loss H T (R ∪ (P ∪ M)) v ≤ loss H T R v := by
    have ha : T \ (R ∪ (P ∪ M)) ⊆ T \ R := fun _ he =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,fun hu => (mem_sdiff.mp he).2 (mem_union_left _ hu)⟩
    exact added_loss _ ha
  have hh := lost_holes h.matching hs.match_rows v
  have he : holesAt H T v ≤ 33*d*N := h.errors.holes v
  exact hh.trans ((add_le_add he hx).trans (by rw [add_comm]; exact hr v))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowPrepare

section FlowMarked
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

/-- Rows at v meeting a marked vertex different from v. -/
def marked (H : I → Finset V) (v : V) (Y : Finset V) :=
  Y.biUnion fun u => if v = u then ∅ else through H v ∩ through H u

def unsafeNames (H : I → Finset V) (T : Finset (I × C)) (v : V) (Y : Finset V) :=
  (T.filter fun e => e.1 ∈ marked H v Y).image Prod.snd

omit [Fintype C] [DecidableEq C] in
theorem marked_budget (D : Geometry H r n N) (v : V) (Y : Finset V) :
    ((marked H v Y).card : ℝ) ≤ (Y.card : ℝ)*(N/n) := by
  apply le_trans (Nat.cast_le.mpr card_biUnion_le)
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro u _
  split
  · simp only [card_empty,Nat.cast_zero]
    exact div_nonneg D.Np.le D.np.le
  exact D.pair _ _ (by assumption)

omit [Fintype C] in
theorem unsafe_budget (D : Geometry H r n N) (ht : Matching (edge H) T)
    (v : V) (Y : Finset V) :
    ((unsafeNames H T v Y).card : ℝ) ≤ (Y.card : ℝ)*(N/n) := by
  apply le_trans _ (marked_budget D v Y)
  apply Nat.cast_le.mpr
  apply le_trans card_image_le
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ he => (mem_filter.mp he).2
  exact (unique ht).mono (filter_subset _ _)

omit [Fintype C] [Fintype V] in
theorem unsafe_mem (he : e ∈ T) (hv : v ∈ H e.1) (hu : u ∈ H e.1)
    (hne : v ≠ u) (hy : u ∈ Y) : e.2 ∈ unsafeNames H T v Y := by
  refine mem_image.mpr ⟨e,mem_filter.mpr ⟨he,mem_biUnion.mpr ⟨u,hy,?_⟩⟩,rfl⟩
  rw [ite_eq_right hne]
  exact mem_inter.mpr ⟨through_iff.mpr hv,through_iff.mpr hu⟩

end
end ListEFL.Flow.Matrix
end FlowMarked

section FlowWipe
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

def wipe (G : StarGraph H C) (R S : Finset (I × C)) :=
  R.filter fun e => e.2 ∈ taken H S (G.left e.1)
def byRight (G : StarGraph H C) (R : Finset (I × C)) (v : V) :=
  R.filter fun e => G.right e.1 = v
def stressed (G : StarGraph H C) (R S : Finset (I × C)) (τ : ℝ) :=
  univ.filter fun v => τ ≤ ((byRight G (wipe G R S) v).card : ℝ)

omit [Fintype V] in
theorem wipe_count (G : StarGraph H C) (hr : Matching (edge H) R) (S : Finset (I × C))
    (v : V) :
    ((wipe G R S).filter fun e => G.left e.1 = v).card ≤ (taken H S v).card := by
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨ha,rfl⟩ := mem_filter.mp he
    exact (mem_filter.mp ha).2
  apply name_inj (v := v) hr (fun _ he => (mem_filter.mp (mem_filter.mp he).1).1)
  intro e he
  rw [← (mem_filter.mp he).2]
  exact G.at_left _

theorem wipe_total (D : Geometry H 2 n N) (G : StarGraph H C)
    (hr : Matching (edge H) R) (S : Finset (I × C)) :
    ((wipe G R S).card : ℝ) ≤ 2*(S.card : ℝ) := by
  have hh := sum_le_sum (s := univ) fun v _ => (Nat.cast_le (α := ℝ)).mpr (wipe_count G hr S v)
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun _ _ => mem_univ _)] at hh
  exact (hh.trans (occupied_total D S)).trans_eq (mul_comm _ _)

theorem stress_bound (D : Geometry H 2 n N) (G : StarGraph H C)
    (hr : Matching (edge H) R) (S : Finset (I × C)) (τ : ℝ) :
    ((stressed G R S τ).card : ℝ)*τ ≤ 2*(S.card : ℝ) := by
  apply le_trans _ (wipe_total D G hr S)
  have he := sum_card_fiberwise_eq_card_filter (wipe G R S) univ (fun e => G.right e.1)
  rw [filter_eq_self.mpr (fun _ _ => mem_univ _)] at he
  rw [← he,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (stressed G R S τ))
    (fun _ _ _ => Nat.cast_nonneg _))
  exact sum_le_sum fun _ ha => (mem_filter.mp ha).2

omit [Fintype V] in
theorem wipe_new (he : e ∈ wipe G R (insert (i,c) S)) (hn : e ∉ wipe G R S) :
    e ∈ R ∧ G.left e.1 ∈ H i ∧ e.2 = c := by
  obtain ⟨hR,ha⟩ := mem_filter.mp he
  obtain ⟨j,hv,hj⟩ := taken_iff.mp ha
  rcases mem_insert.mp hj with hx|hx
  · obtain ⟨rfl,hc⟩ := Prod.mk.inj hx
    exact ⟨hR,hv,hc⟩
  exact (hn (mem_filter.mpr ⟨hR,taken_iff.mpr ⟨j,hv,hx⟩⟩)).elim

end
end ListEFL.Flow.Matrix
end FlowWipe

section FlowThrottle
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

omit [Fintype V] in
theorem right_growth (hr : Matching (edge H) R) (G : StarGraph H C)
    (S : Finset (I × C)) (i : I) (c : C) (v : V) :
    (byRight G (wipe G R (insert (i,c) S)) v).card ≤
      1+(byRight G (wipe G R S) v).card := by
  let E := byRight G (wipe G R (insert (i,c) S)) v \ byRight G (wipe G R S) v
  have hh : ∀ e ∈ E, e ∈ R ∧ v ∈ H e.1 ∧ e.2 = c := by
    intro e he
    obtain ⟨ha,hb⟩ := mem_sdiff.mp he
    obtain ⟨hx,hv⟩ := mem_filter.mp ha
    obtain ⟨he,_,hc⟩ := wipe_new hx (fun hy => hb (mem_filter.mpr ⟨hy,hv⟩))
    exact ⟨he,hv ▸ G.at_right e.1,hc⟩
  have hinj := name_inj (v := v) (E := E) hr (fun _ he => (hh _ he).1)
    (fun _ he => (hh _ he).2.1)
  have hb : E.card ≤ 1 := card_le_one.mpr fun _ he _ ha =>
    hinj he ha ((hh _ he).2.2.trans (hh _ ha).2.2.symm)
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add hb le_rfl)

theorem throttle (hr : Matching (edge H) R)
    (h : ∀ v, ((byRight G (wipe G R S) v).card : ℝ) ≤ τ+1)
    (hi : ∀ u ∈ H i, c ∉ unsafeNames H R u (stressed G R S τ)) (v : V) :
    ((byRight G (wipe G R (insert (i,c) S)) v).card : ℝ) ≤ τ+1 := by
  by_cases hv : v ∈ stressed G R S τ
  · apply le_trans _ (h v)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro e he
    obtain ⟨he,hu⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨?_,hu⟩
    by_contra hn
    obtain ⟨ha,hx,hc⟩ := wipe_new he hn
    exact hi _ hx (hc ▸ unsafe_mem ha (G.at_left _) (G.at_right _) (G.diff _) (hu.symm ▸ hv))
  have ha : ((byRight G (wipe G R S) v).card : ℝ) < τ :=
    lt_of_not_ge fun hn => hv (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have hb := (Nat.cast_le (α := ℝ)).mpr (right_growth hr G S i c v)
  rw [Nat.cast_add,Nat.cast_one] at hb
  linarith only [ha,hb]

end
end ListEFL.Flow.Matrix
end FlowThrottle

section FlowHoleCount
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

def innerHoles (G : StarGraph H C) (R B : Finset (I × C)) :=
  G.internal ∩ missed (R ∪ B)

def spares (G : StarGraph H C) (T : Finset (I × C)) (i : I) :=
  spare H T G.internal G.internal (G.left i) (G.right i) (G.available i)

structure Inside (G : StarGraph H C) (T R B S : Finset (I × C)) (τ : ℝ) : Prop where
  legal : Legal G (S ∪ B)
  holes : rows S ⊆ G.innerHoles R B
  names : ∀ e ∈ S, e.2 ∈ G.spares T e.1
  limit : ∀ v, ((byRight G (wipe G R S) v).card : ℝ) ≤ τ+1

omit [Fintype V] in
theorem Inside.sub (h : G.Inside T R B S τ) : Legal G S :=
  h.legal.sub subset_union_left

omit [Fintype V] in
theorem Inside.location (h : G.Inside T R B S τ) (he : e ∈ S) :
    e.1 ∈ G.internal ∧ e.1 ∉ rows (R ∪ B) := by
  obtain ⟨hi,hx⟩ := mem_inter.mp (h.holes (row_iff.mpr ⟨e.2,he⟩))
  exact ⟨hi,(mem_sdiff.mp hx).2⟩

omit [Fintype V] in
theorem Inside.centred (h : G.Inside T R B S τ) (he : e ∈ S) (hv : v ∈ H e.1) :
    v ∈ G.centres := by
  rw [G.shape,mem_insert,mem_singleton] at hv
  rcases hv with rfl|rfl
  · exact G.fromCentre _
  exact (mem_filter.mp (h.location he).1).2

omit [Fintype C] [DecidableEq C] in
theorem row_count (G : StarGraph H C) (A : Finset I) :
    (A.card : ℝ) ≤ ∑ v, ((through H v ∩ A).card : ℝ) := by
  have hh := sum_card_fiberwise_eq_card_filter A univ G.left
  rw [filter_eq_self.mpr (fun _ _ => mem_univ _)] at hh
  rw [← hh,Nat.cast_sum]
  apply sum_le_sum
  intro v _
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨ha,rfl⟩ := mem_filter.mp hi
  exact mem_inter.mpr ⟨through_iff.mpr (G.at_left _),ha⟩

variable (p : G.Prepared M T R B F β b₀) (h : G.Inside T R B S τ)
include p h

theorem Inside.at_bound (v : V) : ((atVertex H S v).card : ℝ) ≤ b₀ v := by
  rw [← star_card h.sub.match_rows]
  apply le_trans _ (p.holes v)
  exact Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl
    (h.holes.trans inter_subset_right)))

theorem Inside.size : (S.card : ℝ) ≤ ∑ v, b₀ v := by
  rw [← rows_card h.sub.match_rows]
  apply le_trans (G.row_count _)
  exact sum_le_sum fun v _ => by rw [star_card h.sub.match_rows]; exact Inside.at_bound p h v

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowHoleCount
