module

public import ListEFL.StructuralAlternative
public import ListEFL.HigherCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowDivision
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}

def graphs (P : Instance n t) := graphRows P.edges univ
def middle (P : Instance n t) (r : ℝ) :=
  univ.filter fun i => 2 < (P.edges i).card ∧ ((P.edges i).card : ℝ) ≤ r
def top (P : Instance n t) (r : ℝ) :=
  univ.filter fun i => r < ((P.edges i).card : ℝ)

def centres (P : Instance n t) (b : ℝ) :=
  univ.filter fun v => P.variation v ≤ b

def part (P : Instance n t) (S : Finset P.Row) (i : ↥S) := P.edges i.val
def lists (P : Instance n t) (S : Finset P.Row) (i : ↥S) := P.lists i.val
def entries (S : Finset P.Row) (W : P.Row → P.Colour → ℝ) (i : ↥S) := W i.val

@[simp] theorem mem_graphs : i ∈ graphs P ↔ (P.edges i).card = 2 := by
  simp [graphs,graphRows]
@[simp] theorem mem_middle : i ∈ middle P r ↔
    2 < (P.edges i).card ∧ ((P.edges i).card : ℝ) ≤ r := by simp [middle]
@[simp] theorem mem_top : i ∈ top P r ↔ r < ((P.edges i).card : ℝ) := by simp [top]
@[simp] theorem mem_centres : v ∈ centres P b ↔ P.variation v ≤ b := by simp [centres]

theorem parts (i : P.Row) (r : ℝ) : i ∈ graphs P ∨ i ∈ middle P r ∨ i ∈ top P r := by
  by_cases he : (P.edges i).card = 2
  · exact Or.inl (mem_graphs.mpr he)
  by_cases ht : r < ((P.edges i).card : ℝ)
  · exact Or.inr (Or.inr (mem_top.mpr ht))
  exact Or.inr (Or.inl (mem_middle.mpr ⟨lt_of_le_of_ne (P.size i) (Ne.symm he),le_of_not_gt ht⟩))

theorem through_image (P : Instance n t) (S : Finset P.Row) (v : Fin n) :
    (through (part P S) v).image Subtype.val = star P.edges S v := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_star.mpr ⟨j.property,(through_iff (H := part P S)).mp hj⟩
  intro hi
  obtain ⟨hs,hv⟩ := mem_star.mp hi
  exact mem_image.mpr ⟨⟨i,hs⟩,through_iff.mpr hv,rfl⟩

theorem through_card (P : Instance n t) (S : Finset P.Row) (v : Fin n) :
    (through (part P S) v).card = (star P.edges S v).card := by
  rw [← through_image,card_image_of_injective _ Subtype.val_injective]

theorem through_sum {A : Type} [AddCommMonoid A] (P : Instance n t) (S : Finset P.Row)
    (v : Fin n) (g : P.Row → A) :
    (∑ i ∈ through (part P S) v, g i.val) = ∑ i ∈ star P.edges S v, g i := by
  rw [← through_image,sum_image Subtype.val_injective.injOn]

end
end ListEFL.Flow.Division
end FlowDivision

section FlowDivisionGeo
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}

theorem row_bound (P : Instance n t) :
    (Fintype.card P.Row : ℝ) ≤ n*(↑(t*n:ℕ) : ℝ) := by
  have hh : Fintype.card P.Row ≤ n*(t*n) :=
    P.few.trans ((Nat.mul_le_mul_left t (Nat.choose_le_pow _ _)).trans_eq (by ring))
  exact_mod_cast hh

theorem star_sub (P : Instance n t) (S : Finset P.Row) (v : Fin n) :
    star P.edges S v ⊆ star P.edges univ v := by
  intro i hi
  exact mem_star.mpr ⟨mem_univ _,(mem_star.mp hi).2⟩

theorem geometry (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hr : ∀ i ∈ S, ((P.edges i).card : ℝ) ≤ r) :
    Geometry (part P S) r n (t*n : ℕ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨by exact_mod_cast hn,by exact_mod_cast Nat.le_mul_of_pos_left n ht,
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans
      (row_bound P),by simp,fun i => hr i.val i.property,?_,?_⟩
  · intro v
    rw [through_card]
    exact Nat.cast_le.mpr ((card_le_card (star_sub _ _ _)).trans (P.degree v))
  intro v u hne
  have he : through (part P S) v ∩ through (part P S) u =
      univ.filter fun i => v ∈ part P S i ∧ u ∈ part P S i := by ext; simp
  rw [he,Nat.cast_mul,mul_div_cancel_right₀ _ hp.ne']
  exact Nat.cast_le.mpr ((codegree_subtype (P.codeg.mono (subset_univ S))) v u hne)

theorem rank_sum (P : Instance n t) (S : Finset P.Row) (v : Fin n) :
    ∑ i ∈ through (part P S) v, ((part P S i).card : ℝ) ≤ 2*(↑(t*n:ℕ) : ℝ) := by
  have he := (P.codeg.mono (subset_univ S)).star_capacity v
  have hu : (∑ i ∈ star P.edges S v, (P.edges i).card) ≤ 2*(t*n) := by
    apply le_trans _ (Nat.mul_le_mul_left 2 (he.trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by have := P.size i; omega
  change ∑ i ∈ through (part P S) v, ((P.edges i.val).card : ℝ) ≤ _
  rw [through_sum P S v (fun i => ((P.edges i).card:ℝ)), ← Nat.cast_sum]
  exact_mod_cast hu

end
end ListEFL.Flow.Division
end FlowDivisionGeo

section FlowDivisionDegree
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}

theorem partition (P : Instance n t) (v : Fin n) (hr : 2 ≤ r) :
    (star P.edges (middle P r) v).card + (star P.edges (top P r) v).card =
      largeDegree P.edges univ v := by
  have hh : Disjoint (star P.edges (middle P r) v) (star P.edges (top P r) v) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_top.mp (mem_star.mp hj).1).not_ge (mem_middle.mp (mem_star.mp hi).1).2
  have he : star P.edges (middle P r) v ∪ star P.edges (top P r) v =
      (star P.edges univ v).filter fun i => 2 < (P.edges i).card := by
    ext i
    simp only [mem_union,mem_star,mem_middle,mem_top,mem_filter,mem_univ,true_and]
    by_cases h : r < ((P.edges i).card : ℝ)
    · have hu : 2 < (P.edges i).card := by exact_mod_cast hr.trans_lt h
      simp [h,hu,not_le.mpr h]
    simp [h,le_of_not_gt h,and_comm]
  rw [← card_union_of_disjoint hh,he,largeDegree]

theorem graph_cap (P : Instance n t) (v : Fin n) :
    (P.graphStar v).card + 2*largeDegree P.edges univ v + t ≤ t*n := by
  obtain ⟨hh,he⟩ := local_slack P.codeg (fun i _ => P.size i) v
  have ht : 1 ≤ n := by
    obtain ⟨i,hi⟩ := P.shortEdge
    omega
  have hk : t*(n-1)+t = t*n := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel ht]
  have h₁ := P.graphStar_bound v
  change t*(n-1) - (P.graphStar v).card = _ at he
  omega

theorem degree_sum (P : Instance n t) (v : Fin n) (hr : 2 ≤ r) :
    ((through (part P (graphs P)) v).card : ℝ) +
      2*(through (part P (middle P r)) v).card ≤ (↑(t*n:ℕ) : ℝ) := by
  rw [through_card,through_card]
  have he := partition P v hr
  have hg := graph_cap P v
  change (P.graphStar v).card + (2:ℝ)*(star P.edges (middle P r) v).card ≤ _
  exact_mod_cast (show (P.graphStar v).card + 2*(star P.edges (middle P r) v).card ≤ t*n by omega)

theorem height (hn : 2 ≤ n) (ht : 1 ≤ t) (hv : v ∈ centres P b) :
    (largeDegree P.edges univ v : ℝ) ≤ b*(t*n:ℕ) := by
  have hp : (0:ℝ) < (t*n:ℕ) := by
    have : 0 < n := by omega
    positivity
  have hh := mem_centres.mp hv
  rw [Instance.variation,div_le_iff₀ (sq_pos_of_pos hp)] at hh
  apply le_of_mul_le_mul_right _ hp
  have he := Nat.cast_le (α := ℝ) |>.mpr (P.local_variation v).2
  rw [Nat.cast_mul,Nat.cast_add] at he
  linarith only [hh,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) (slack P.edges univ t v)) hp.le]

end
end ListEFL.Flow.Division
end FlowDivisionDegree

section FlowDivisionWeights
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}

variable (hw : Fractional.Weights P.edges P.lists (t*n) (κ/100) (κ/100*τ) P.variation W)
include hw

theorem original (S : Finset P.Row) :
    Original (lists P S) (entries S W) (t*n:ℕ) κ :=
  ⟨fun i => by rw [lists,P.exactLists],fun i => hw.1 i.val,fun i => hw.2.1 i.val,
    fun i => hw.2.2.1 i.val⟩

theorem joint_column (hn : 2 ≤ n) (ht : 1 ≤ t) (hk : κ < 1/10) (v : Fin n)
    (c : P.Colour) (r : ℝ) :
    column (part P (middle P r)) (entries (middle P r) W) v c +
      column (part P (graphs P)) (entries (graphs P) W) v c ≤
      1-κ/100*τ*P.variation v := by
  have hN : (0:ℝ) < (t*n:ℕ) := by
    have : 0 < n := by omega
    positivity
  have he : Disjoint (star P.edges (middle P r) v) (star P.edges (graphs P) v) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (mem_middle.mp (mem_star.mp hi).1).1.ne (mem_graphs.mp (mem_star.mp hj).1).symm
  have hs := union_subset (star_sub P (middle P r) v) (star_sub P (graphs P) v)
  have hh (i : P.Row) : 0 ≤ W i c :=
    (original hw univ).nonneg (by linarith only [hk]) hN ⟨i,mem_univ _⟩ c
  have hp (S : Finset P.Row) : column (part P S) (entries S W) v c =
      ∑ i ∈ star P.edges S v, W i c := through_sum P S v (fun i => W i c)
  rw [hp,hp,← sum_union he]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hh i)).trans (hw.2.2.2 v c)

omit hw in
theorem many_out (hh : κ*n ≤ ((P.high κ).card : ℝ)) (hb : b < κ) :
    κ*n ≤ ((univ \ centres P b).card : ℝ) := by
  apply hh.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _,fun he => hb.not_ge
    (((mem_filter.mp hv).2 : κ ≤ P.variation v).trans (mem_centres.mp he))⟩

theorem baseline (hn : 2 ≤ n) (ht : 1 ≤ t) (hκ : 0 < κ) (hk : κ < 1/10)
    (hτ : 0 < τ) (hr : 2 ≤ r) (hb : b < κ) (hh : κ*n ≤ ((P.high κ).card : ℝ)) :
    Baseline (part P (middle P r)) (lists P (middle P r)) (entries (middle P r) W)
      (part P (graphs P)) (lists P (graphs P)) (entries (graphs P) W) (centres P b)
      r (t*n:ℕ) κ (κ/100*τ*b) := by
  have h₀ : 0 < n := by omega
  have h₁ : 0 < t := ht
  have he : 0 ≤ κ/100*τ := by positivity
  have ha := joint_column hw hn ht hk
  refine ⟨geometry hn ht (fun _ hi => (mem_middle.mp hi).2),geometry hn ht ?_,?_,
    (Nat.cast_le.mpr P.smallPalette.le).trans (row_bound P),original hw _,original hw _,
    many_out hh hb,rank_sum _ _,fun v => degree_sum P v hr,?_,?_⟩
  · intro i hi
    rw [mem_graphs.mp hi]
    norm_num
  · intro i
    exact card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (P.size i.val))
  · intro v c
    exact (ha v c r).trans (sub_le_self _ (mul_nonneg he (P.variation_bounds h₀ h₁ v).1))
  intro v hv c
  have hu : b ≤ P.variation v := le_of_lt (lt_of_not_ge fun hx => hv (mem_centres.mpr hx))
  exact (ha v c r).trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hu he) _)

end
end ListEFL.Flow.Division
end FlowDivisionWeights

section FlowDivisionTop
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}

def prior (P : Instance n t) (r : ℝ) (f : P.Row → P.Colour) :=
  Held.uses (top P r) P.edges f

/-- The preliminary colouring hypotheses in (B5) at the two families
of rows where they are needed. -/
structure Early (P : Instance n t) (f : P.Row → P.Colour) (J₀ : Finset P.Colour)
    (r σ κ β : ℝ) : Prop where
  listed : ∀ i ∈ top P r, f i ∈ P.lists i
  proper : ∀ i ∈ top P r, ∀ j ∈ top P r, i ≠ j → (P.edges i ∩ P.edges j).Nonempty → f i ≠ f j
  huge : (J₀.card : ℝ) ≤ β*(t*n:ℕ)
  saved : ∀ i ∈ middle P r, 3*σ*(t*n:ℕ) ≤
    ((P.lists i \ (P.edges i).biUnion (prior P r f)).card : ℝ)
  users : ∀ c ∉ J₀, ((Held.users (prior P r f) c).card : ℝ) ≤ κ/100*n

theorem prior_le (P : Instance n t) (f : P.Row → P.Colour) (r : ℝ) (v : Fin n) :
    (prior P r f v).card ≤ (star P.edges (top P r) v).card := card_image_le

theorem prior_small (P : Instance n t) (f : P.Row → P.Colour) (hr : 2 ≤ r)
    (hb : 2 ≤ β*r) (v : Fin n) : ((prior P r f v).card : ℝ) ≤ β*(t*n:ℕ) := by
  have hs : 0 < r := by linarith only [hr]
  have he := sum_le_sum (s := through (part P (top P r)) v) fun i _ =>
    (mem_top.mp i.property).le
  rw [sum_const,nsmul_eq_mul,through_card] at he
  have hh := rank_sum P (top P r) v
  unfold part at hh
  apply le_of_mul_le_mul_right _ hs
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (prior_le P f r v)) hs.le)
  have hu := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (t*n))
  exact he.trans (hh.trans (by linarith only [hu]))

theorem prior_total (hn : 2 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (f : P.Row → P.Colour) (hv : v ∈ centres P b) :
    ((prior P r f v).card : ℝ) + (through (part P (middle P r)) v).card ≤ b*(t*n:ℕ) := by
  rw [through_card,← Nat.cast_add]
  apply le_trans _ (height hn ht hv)
  apply Nat.cast_le.mpr
  rw [add_comm,← partition P v hr]
  exact Nat.add_le_add_left (prior_le P f r v) _

end
end ListEFL.Flow.Division
end FlowDivisionTop

section FlowDivisionStep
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

def survivor (P : Instance n t) (r : ℝ) (f : P.Row → P.Colour) (J₀ : Finset P.Colour) :=
  deleted (part P (middle P r)) (lists P (middle P r)) (prior P r f) J₀

def Next (P : Instance n t) (a : Ends (part P (graphs P))) (f : P.Row → P.Colour)
    (J₀ : Finset P.Colour) (A : Fin n → Fin n → P.Colour → ℝ)
    (m : Fin n → ℝ) (y : Fin n → Fin n → ℝ) (r b η κ τ α : ℝ)
    (g : ↥(middle P r) → P.Colour) :=
  Result (part P (middle P r)) (survivor P r f J₀) g a (lists P (graphs P))
    (prior P r f) P.center (centres P b) J₀ A m y (t*n:ℕ) η κ (κ/100*τ*b) α

theorem palette (P : Instance n t) (hn : 2 ≤ n) (ht : 1 ≤ t) : Nonempty P.Colour := by
  obtain ⟨i,_⟩ := P.shortEdge
  have hh : 0 < (P.lists i).card := by
    rw [P.exactLists]
    exact Nat.mul_pos ht (by omega)
  obtain ⟨c,_⟩ := card_pos.mp hh
  exact ⟨c⟩

structure Sizes (r b κ τ σ ε η α β : ℝ) : Prop where
  param : Parameters r σ ε η κ (κ/100*τ*b) α
  kappa : κ < 1/10
  tau : 0 < τ
  rank : 2 ≤ r
  old : 2 ≤ β*r
  width : 0 ≤ β
  loss : 6*β ≤ ε
  graph : 16*β ≤ α
  variation : α ≤ b
  small : b ≤ 1/100
  gap : b < κ

variable (s : Sizes r b κ τ σ ε η α β)
include s in
theorem start (hn : 2 ≤ n) (ht : 1 ≤ t) (h : P.FractionalCase κ τ) (a : Ends (part P (graphs P)))
    (hf : Early P f J₀ r σ κ β) (hc : Chart A m)
    (hy : ∀ x v, 0 ≤ y x v)
    (hu : ∀ x v, y x v ≤ if v ∈ centres P b then 1-2*b else 2/5) :
    ∃ B V₀, Initial (part P (middle P r)) (survivor P r f J₀) B
      a (lists P (graphs P)) V₀ (prior P r f) (centres P b) J₀ A m y
      (t*n:ℕ) r σ ε κ (κ/100*τ*b) α := by
  obtain ⟨hh,W,hw⟩ := h
  have hb := baseline hw hn ht s.param.kappa s.kappa s.tau s.rank s.gap hh
  have he : Preliminary (part P (middle P r)) (lists P (middle P r)) (prior P r f) J₀
      (t*n:ℕ) σ β := ⟨prior_small P f s.rank s.old,hf.huge,fun i => hf.saved i.val i.property⟩
  exact ⟨_,_,initial s.param hb he a hc hy hu s.width s.loss s.graph s.variation s.small
    (fun _ => prior_total hn ht s.rank f) hf.users⟩

include s in
theorem next_stage :
    ∃ k : ℝ, ∀ {n t : ℕ}, k ≤ n → 2 ≤ n → 1 ≤ t →
      ∀ (P : Instance n t) (a : Ends (part P (graphs P))) (f : P.Row → P.Colour)
        (J₀ : Finset P.Colour) (A : Fin n → Fin n → P.Colour → ℝ)
        (m : Fin n → ℝ) (y : Fin n → Fin n → ℝ),
        P.FractionalCase κ τ → Early P f J₀ r σ κ β → Chart A m →
        (∀ x v, 0 ≤ y x v) → (∀ x v, y x v ≤ if v ∈ centres P b then 1-2*b else 2/5) →
        ∃ g, Next P a f J₀ A m y r b η κ τ α g := by
  obtain ⟨k,hk⟩ := bounded_higher s.param
  refine ⟨k,?_⟩
  intro n t hn hn' ht P a f J A m y h hf hc hy hu
  let _ := palette P hn' ht
  obtain ⟨B,V₀,hB⟩ := start s hn' ht h a hf hc hy hu
  exact hk n (t*n:ℕ) hn _ _ _ _ _ B _ a _ V₀ _ P.center _ _ A m y hB

end
end ListEFL.Flow.Division
end FlowDivisionStep

section FlowDivisionReturn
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

def blocks (P : Instance n t) (r : ℝ) (f : P.Row → P.Colour)
    (g : ↥(middle P r) → P.Colour) :=
  plus (prior P r f) (Held.uses univ (part P (middle P r)) g)

def GraphSolved (P : Instance n t) (a : Ends (part P (graphs P))) (O : Fin n → Finset P.Colour) :=
  ∃ p : ↥(graphs P) → P.Colour, (∀ i, p i ∈ leftOver a (lists P (graphs P)) O i) ∧
    ∀ i j, i ≠ j → (part P (graphs P) i ∩ part P (graphs P) j).Nonempty → p i ≠ p j

def choice (f : P.Row → P.Colour) (g : ↥(middle P r) → P.Colour) (i : P.Row) (c : P.Colour) :=
  (i ∈ top P r ∧ c = f i) ∨ ∃ hi : i ∈ middle P r, c = g ⟨i,hi⟩

theorem assigned (f : P.Row → P.Colour) (g : ↥(middle P r) → P.Colour) (i : P.Row)
    (hi : i ∉ graphs P) : ∃ c, choice f g i c := by
  rcases (parts i r).resolve_left hi with hj|hj
  · exact ⟨_,Or.inr ⟨hj,rfl⟩⟩
  exact ⟨_,Or.inl ⟨hj,rfl⟩⟩

theorem recorded (hc : choice f g i c) (hv : v ∈ P.edges i) : c ∈ blocks P r f g v := by
  rcases hc with ⟨hi,rfl⟩|⟨hi,rfl⟩
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hv⟩,rfl⟩)
  exact mem_union_right _ (mem_image.mpr
    ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩)

variable (hf : Early P f J₀ r σ κ β) (hg : Next P a f J₀ A m y r b η κ τ α g)
include hg

theorem different (hi : i ∈ top P r) (hj : j ∈ middle P r)
    (hv : (P.edges i ∩ P.edges j).Nonempty) : f i ≠ g ⟨j,hj⟩ := by
  intro he
  obtain ⟨v,hv⟩ := hv
  have hh := (mem_sdiff.mp (mem_sdiff.mp (hg.listed ⟨j,hj⟩)).1).2
  apply hh
  rw [← he]
  exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,
    mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,(mem_inter.mp hv).1⟩,rfl⟩⟩

include hf
theorem proper {c' : P.Colour} (hi : choice f g i c) (hj : choice f g j c')
    (hne : i ≠ j) (hv : (P.edges i ∩ P.edges j).Nonempty) : c ≠ c' := by
  rcases hi with ⟨hi,rfl⟩|⟨hi,rfl⟩ <;> rcases hj with ⟨hj,rfl⟩|⟨hj,rfl⟩
  · exact hf.proper i hi j hj hne hv
  · exact different hg hi hj hv
  · exact (different hg hj hi (by rwa [inter_comm])).symm
  exact hg.proper _ _ (fun h => hne (congrArg Subtype.val h)) hv

theorem finish (hp : GraphSolved P a (blocks P r f g)) : P.Solved := by
  obtain ⟨p,hp,hp'⟩ := hp
  choose u hu using assigned f g
  apply P.extend_plain (graphs P) u (H := part P (graphs P))
    (L := leftOver a (lists P (graphs P)) (blocks P r f g))
    _ _ (fun _ _ h => h) (fun _ => sdiff_subset) _ p hp hp'
  · intro i hi
    rcases hu i hi with ⟨hi',he⟩|⟨hi',he⟩
    · rw [he]
      exact hf.listed _ hi'
    rw [he]
    exact trim_subset _ _ _ _ ⟨i,hi'⟩ (hg.listed _)
  · intro i hi j hj
    exact proper hf hg (hu i hi) (hu j hj)
  intro i j hj hv hc
  obtain ⟨v,hv⟩ := hv
  have ht : v ∈ part P (graphs P) i := (mem_inter.mp hv).1
  have hb := recorded (hu j hj) (mem_inter.mp hv).2
  rw [a.shape,mem_insert,mem_singleton] at ht
  exact (mem_sdiff.mp hc).2 (ht.elim (fun h => mem_union_left _ (h ▸ hb))
    (fun h => mem_union_right _ (h ▸ hb)))

end
end ListEFL.Flow.Division
end FlowDivisionReturn

section FlowFront
namespace ListEFL.Flow.Split
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {D : X → Finset (Fin n)} {a : Ends D} {Y : Finset (Fin n)} {v x w : Fin n}
    {S : Finset X} {R : X → Finset C} {ref E F : Fin n → Finset C} {J : Finset C}
    {V₀ : X → C → ℝ} {c : C} {i : X} {b κ τ θ σ ε η α β χ N d ω ξ ρ : ℝ}

def front (D : X → Finset (Fin n)) (Y : Finset (Fin n)) :=
  univ.filter fun i => (D i ∩ Y).Nonempty
def back (D : X → Finset (Fin n)) (Y : Finset (Fin n)) := (front D Y)ᶜ
def facing (a : Ends D) (Y : Finset (Fin n)) :=
  ∀ i ∈ front D Y, a.left i ∈ Y

omit [DecidableEq X] in
theorem orient (D : X → Finset (Fin n)) (Y : Finset (Fin n))
    (hs : ∀ i, (D i).card = 2) : ∃ a : Ends D, facing a Y := by
  have he (i : X) : ∃ x y, x ≠ y ∧ D i = {x,y} ∧ (i ∈ front D Y → x ∈ Y) := by
    obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp (hs i)
    by_cases hx : x ∈ Y
    · exact ⟨x,y,hxy,h,fun _ => hx⟩
    refine ⟨y,x,hxy.symm,h.trans (pair_comm _ _),?_⟩
    intro hi
    obtain ⟨v,hv⟩ := (mem_filter.mp hi).2
    rw [mem_inter,h,mem_insert,mem_singleton] at hv
    rcases hv with ⟨rfl|rfl,hy⟩
    · exact (hx hy).elim
    exact hy
  choose x y h using he
  exact ⟨⟨x,y,fun i => (h i).1,fun i => (h i).2.1⟩,fun i => (h i).2.2⟩

omit [DecidableEq X] in
theorem incident (hi : v ∈ D i) (hv : v ∈ Y) : i ∈ front D Y :=
  mem_filter.mpr ⟨mem_univ _,v,mem_inter.mpr ⟨hi,hv⟩⟩

def restrict (D : X → Finset (Fin n)) (S : Finset X) (i : ↥S) := D i.val
def weights (S : Finset X) (V₀ : X → C → ℝ) (i : ↥S) := V₀ i.val
def ends (a : Ends D) (S : Finset X) : Ends (restrict D S) :=
  ⟨fun i => a.left i.val,fun i => a.right i.val,fun i => a.diff i.val,fun i => a.shape i.val⟩

theorem outside (i : ↥(back D Y)) (hv : v ∈ restrict D (back D Y) i) : v ∉ Y :=
  fun he => (mem_compl.mp i.property) (incident (D := D) (i := i.val) hv he)

end
end ListEFL.Flow.Split
end FlowFront

section FlowFrontGeometry
namespace ListEFL.Flow.Split
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {D : X → Finset (Fin n)} {a : Ends D} {Y : Finset (Fin n)} {v x w : Fin n}
    {S : Finset X} {R : X → Finset C} {ref E F : Fin n → Finset C} {J : Finset C}
    {V₀ : X → C → ℝ} {c : C} {i : X} {b κ τ θ σ ε η α β χ N d ω ξ ρ : ℝ}

theorem part_image (D : X → Finset (Fin n)) (S : Finset X) (v : Fin n) :
    (through (restrict D S) v).image Subtype.val = (through D v).filter fun i => i ∈ S := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨through_iff.mpr ((through_iff (H := restrict D S)).mp hj),j.property⟩
  intro hi
  obtain ⟨hs,hv⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨⟨i,hv⟩,through_iff.mpr ((through_iff (H := D)).mp hs),rfl⟩

theorem restricted_sum {U : Type} [AddCommMonoid U] (D : X → Finset (Fin n))
    (S : Finset X) (v : Fin n) (f : X → U) :
    (∑ i ∈ through (restrict D S) v, f i.val) =
      ∑ i ∈ (through D v).filter (· ∈ S), f i := by
  rw [← part_image,sum_image Subtype.val_injective.injOn]

theorem whole (D : X → Finset (Fin n)) (hv : v ∈ Y) :
    (through (restrict D (front D Y)) v).image Subtype.val = through D v := by
  rw [part_image]
  exact filter_eq_self.mpr fun _ hi => incident (through_iff.mp hi) hv

theorem geometry (g : Geometry D 2 n N) (S : Finset X) :
    Geometry (restrict D S) 2 n N := by
  refine ⟨g.order,g.size,
    (Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)).trans
      g.rows,g.vertices,fun i => g.rank i.val,?_,?_⟩
  · intro v
    rw [← card_image_of_injective _ Subtype.val_injective,part_image]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (g.degree v)
  intro v w hne
  refine le_trans (Nat.cast_le.mpr ?_) (g.pair v w hne)
  apply card_le_card_of_injOn Subtype.val
  · intro i hi
    simp only [mem_coe,mem_inter,through_iff,restrict] at hi ⊢
    exact hi
  exact Subtype.val_injective.injOn

omit [DecidableEq C] [Fintype C] in
theorem sum_split (D : X → Finset (Fin n)) (Y : Finset (Fin n)) (V₀ : X → C → ℝ)
    (v : Fin n) (c : C) :
    column (restrict D (front D Y)) (weights (front D Y) V₀) v c +
      column (restrict D (back D Y)) (weights (back D Y) V₀) v c = column D V₀ v c := by
  unfold column weights
  rw [restricted_sum D (front D Y) v (fun i => V₀ i c),
    restricted_sum D (back D Y) v (fun i => V₀ i c)]
  simp only [back,mem_compl]
  exact sum_filter_add_sum_filter_not _ _ _

end
end ListEFL.Flow.Split
end FlowFrontGeometry

section FlowFrontData
namespace ListEFL.Flow.Split
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {D : X → Finset (Fin n)} {a : Ends D} {Y : Finset (Fin n)} {v x w : Fin n}
    {S : Finset X} {R : X → Finset C} {ref E F : Fin n → Finset C} {J : Finset C}
    {V₀ : X → C → ℝ} {c : C} {i : X} {b κ τ θ σ ε η α β χ N d ω ξ ρ : ℝ}

def stars (ha : facing a Y) (R : X → Finset C) (E ref F : Fin n → Finset C)
    (J : Finset C) (N : ℝ) : StarGraph (restrict D (front D Y)) C where
  toEnds := ends a (front D Y)
  centres := Y
  fromCentre := fun i => ha i.val i.property
  original := fun i => R i.val
  blocks := E
  reference := ref
  frequent := F
  excluded := J
  unusual := univ.filter fun i => N/3 < ((R i.val \ ref (a.left i.val)).card : ℝ)

def side (D : X → Finset (Fin n)) (Y : Finset (Fin n)) (V₀ : X → C → ℝ) :=
  weights (front D Y) V₀

def rest (D : X → Finset (Fin n)) (Y : Finset (Fin n)) (V₀ : X → C → ℝ) :=
  weights (back D Y) V₀

def remainingLists (a : Ends D) (Y : Finset (Fin n)) (R : X → Finset C)
    (E : Fin n → Finset C) (i : ↥(back D Y)) := leftOver a R E i.val

variable (ha : facing a Y)

omit [Fintype C] [DecidableEq X] in
theorem internal_iff (i : ↥(front D Y)) :
    i ∈ (stars ha R E ref F J N).internal ↔ a.right i.val ∈ Y :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype C] in
theorem exceptional_size (i : ↥(front D Y))
    (hi : i ∈ (stars ha R E ref F J N).exceptional) :
    N/3 < ((R i.val \ ref (a.left i.val)).card : ℝ) :=
  (mem_filter.mp (mem_sdiff.mp hi).1).2

omit [Fintype C] in
theorem normal_size (i : ↥(front D Y)) (hi : i ∈ (stars ha R E ref F J N).normal) :
    ((R i.val \ ref (a.left i.val)).card : ℝ) ≤ N/3 := by
  apply le_of_not_gt
  intro he
  exact (mem_sdiff.mp hi).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩))

omit [Fintype C] [DecidableEq X] in
theorem inside (hR : ∀ i, ((R i).card : ℝ) = N)
    (he : ∀ v ∈ Y, ((E v).card : ℝ) ≤ N/100) (i : ↥(front D Y))
    (hi : i ∈ (stars ha R E ref F J N).internal) :
    4*N/5 ≤ (((stars ha R E ref F J N).available i).card : ℝ) := by
  have hh : R i.val ⊆ leftOver a R E i.val ∪ (E (a.left i.val) ∪ E (a.right i.val)) := by
    intro c
    simp only [leftOver,mem_union,mem_sdiff]
    tauto
  have hc := charge (Subset.rfl : E (a.left i.val) ∪ E (a.right i.val) ⊆ _)
  have hr := (internal_iff ha i).mp hi
  change 4*N/5 ≤ ((leftOver a R E i.val).card : ℝ)
  linarith only [charge hh,hc,hR i.val,he _ (ha _ i.property),he _ hr,
    Nat.cast_nonneg (α := ℝ) (R i.val).card]

end
end ListEFL.Flow.Split
end FlowFrontData

section FlowFrontLoads
namespace ListEFL.Flow.Split
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {D : X → Finset (Fin n)} {a : Ends D} {Y : Finset (Fin n)} {v x w : Fin n}
    {S : Finset X} {R : X → Finset C} {ref E F : Fin n → Finset C} {J : Finset C}
    {V₀ : X → C → ℝ} {c : C} {i : X} {b κ τ θ σ ε η α β χ N d ω ξ ρ : ℝ}
variable (ha : facing a Y) (h : GraphOutput a R E Y V₀ N κ χ d)

include h

theorem side_weights : Weights (restrict D (front D Y)) (side D Y V₀) 8 N := by
  refine ⟨fun i => h.weights.nonneg i.val,fun i => h.weights.bound i.val,
    fun i => h.weights.rows i.val,?_⟩
  intro v c
  apply le_trans _ (h.weights.columns v c)
  have hu := sum_split D Y V₀ v c
  unfold side
  rw [← hu]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => h.weights.nonneg i.val c)

theorem inward_subset (S : Finset ↥(front D Y))
    (hs : S ⊆ through (restrict D (front D Y)) v)
    (hy : ∀ i ∈ S, a.other v i.val ∈ Y) (c : C) :
    ∑ i ∈ S, side D Y V₀ i c ≤ 1-κ/3 := by
  have hh : S.image Subtype.val ⊆ inward a Y v := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨through_iff.mpr
      ((through_iff (H := restrict D (front D Y))).mp (hs hi)),hy i hi⟩
  have he := (sum_le_sum_of_subset_of_nonneg hh
    (fun i _ _ => h.weights.nonneg i c)).trans (h.inside v c)
  rw [sum_image Subtype.val_injective.injOn] at he
  exact he

include ha
theorem outer (hk : 0 ≤ κ) (hv : v ∉ Y) (c : C) :
    κ/4 ≤ margin (restrict D (front D Y)) (side D Y V₀) v c := by
  have hi (i : ↥(front D Y)) (_hi : i ∈ through (restrict D (front D Y)) v) :
      a.other v i.val ∈ Y := by
    unfold Ends.other
    rw [ite_eq_right (show a.left i.val ≠ v from fun he => hv (he ▸ ha _ i.property))]
    exact ha _ i.property
  have he := inward_subset h _ Subset.rfl hi c
  unfold margin column
  linarith only [he,hk]

theorem inner (hk : 0 ≤ κ) (v : Fin n) (c : C) :
    κ/4 ≤ free (restrict D (front D Y)) (weight (side D Y V₀))
      (stars ha R E ref F J N).internal v c := by
  have hi (i : ↥(front D Y)) (hi : i ∈ (stars ha R E ref F J N).internal) :
      a.other v i.val ∈ Y := by
    unfold Ends.other
    split
    · exact (internal_iff ha i).mp hi
    exact ha _ i.property
  rw [free_sum]
  have he := inward_subset h
    (through (restrict D (front D Y)) v ∩ (stars ha R E ref F J N).internal)
    inter_subset_left (fun i h => hi i (mem_inter.mp h).2) c
  unfold weight
  linarith only [he,hk]

end
end ListEFL.Flow.Split
end FlowFrontLoads

section FlowFrontSystem
namespace ListEFL.Flow.Split
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {D : X → Finset (Fin n)} {a : Ends D} {Y : Finset (Fin n)} {v x w : Fin n}
    {S : Finset X} {R : X → Finset C} {ref E F : Fin n → Finset C} {J : Finset C}
    {V₀ : X → C → ℝ} {c : C} {i : X} {b κ τ θ σ ε η α β χ N d ω ξ ρ : ℝ}
variable (ha : facing a Y) (h : GraphOutput a R E Y V₀ N κ χ d)

def popular (D : X → Finset (Fin n)) (R : X → Finset C) (Y : Finset (Fin n))
    (N θ : ℝ) (t : ℕ) (v : Fin n) :=
  univ.filter fun c => N - t - θ*N ≤
    (((through (restrict D (front D Y)) v).filter fun i => c ∈ R i.val).card : ℝ)

def system (ha : facing a Y) (R : X → Finset C) (E ref : Fin n → Finset C)
    (J : Finset C) (N θ : ℝ) (t : ℕ) :=
  stars ha R E ref (fun v => popular D R Y N θ t v \ J) J N

omit [DecidableEq X] in
theorem frequent (v : Fin n) : (system ha R E ref J N θ t).frequent v =
    (system ha R E ref J N θ t).common N θ t v \ J := rfl

include h
theorem premises (hg : Geometry D 2 n N) (hk : 0 ≤ κ) (ht : N/n = t)
    (hR : ∀ i, ((R i).card : ℝ) = N) (he : ∀ v ∈ Y, ((E v).card : ℝ) ≤ N/100)
    (hs : Supply a R ref E Y N)
    (hr : ∀ c ∉ J, κ/3*n ≤ ((openAt Y E c).card : ℝ))
    (ho : ∀ v ∈ Y, ∑ i ∈ through D v, ((ref v \ R i).card : ℝ) ≤ θ*N^2) :
    StarGraph.Premises (system ha R E ref J N θ t) (side D Y V₀) κ θ d n N := by
  refine ⟨side_weights h,fun i => h.rows i.val,fun i => h.support i.val,fun i => h.low i.val,
    fun _ hv => outer ha h hk hv,fun v _ => inner ha h hk v,fun i => (hR i.val).le,
    inside ha hR he,?_,?_,?_,?_,?_,?_⟩
  · exact fun i hi => hs.external i.val (ha _ i.property) (exceptional_size ha i hi)
  · exact fun i hi u _ hne => hs.common i.val (ha _ i.property) (normal_size ha i hi) u hne
  · intro c hc
    exact le_trans (by linarith only [mul_nonneg hk hg.np.le] : κ/4*n ≤ κ/3*n) (hr c hc)
  · exact fun _ _ => disjoint_left.mpr fun _ hc => (mem_sdiff.mp hc).2
  · intro v _ c hc
    rw [ht]
    exact (mem_filter.mp (mem_sdiff.mp hc).1).2
  intro v hv
  have hu := ho v hv
  rw [← whole D hv,sum_image Subtype.val_injective.injOn] at hu
  exact hu

theorem remainder (hg : Geometry D 2 n N)
    (hR : ∀ i, ((R i).card : ℝ) = N) (hε : 20*ε+60*d*StarGraph.maxWeight κ ≤ χ/2) :
    StarGraph.Remainder (system ha R E ref J N θ t) (side D Y V₀)
      (restrict D (back D Y)) (remainingLists a Y R E) (rest D Y V₀) κ d ε n N := by
  refine ⟨geometry hg _,fun i _ hv => outside i hv,fun i => h.weights.nonneg i.val,
    fun i => h.weights.bound i.val,?_,?_,
    fun i => ⟨h.rows i.val,h.weights.rows i.val⟩,?_⟩
  · intro i c hc
    exact le_antisymm (le_of_not_gt fun hp => hc (h.support i.val c hp)) (h.weights.nonneg _ _)
  · intro i
    exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (hR i.val).le
  intro v c hv
  obtain ⟨i,hi⟩ := hv
  have hh := h.outside v (outside i (through_iff.mp hi)) c
  unfold side rest
  rw [sum_split]
  linarith only [hh,hε]

end
end ListEFL.Flow.Split
end FlowFrontSystem

section FlowFrontReturn
namespace ListEFL.Flow.Split
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {D : X → Finset (Fin n)} {a : Ends D} {Y : Finset (Fin n)} {v x w : Fin n}
    {S : Finset X} {R : X → Finset C} {ref E F : Fin n → Finset C} {J : Finset C}
    {V₀ : X → C → ℝ} {c : C} {i : X} {b κ τ θ σ ε η α β χ N d ω ξ ρ : ℝ}
variable (ha : facing a Y) (h : GraphOutput a R E Y V₀ N κ χ d)

theorem reunite
    (hsol : StarGraph.Solved (system ha R E ref J N θ t) ∅ (restrict D (back D Y))
      (remainingLists a Y R E)) :
    ∃ p : X → C, (∀ i, p i ∈ leftOver a R E i) ∧
      ∀ i j, i ≠ j → (D i ∩ D j).Nonempty → p i ≠ p j := by
  obtain ⟨f,g,hf,hg,_,hp,hq,hm⟩ := hsol
  let p (i : X) := if hi : i ∈ front D Y then f ⟨i,hi⟩ else g ⟨i,mem_compl.mpr hi⟩
  refine ⟨p,?_,?_⟩
  · intro i
    unfold p
    split
    · rename_i hi
      exact hf ⟨i,hi⟩
    rename_i hi
    exact hg ⟨i,mem_compl.mpr hi⟩
  intro i j hne hv
  unfold p
  split <;> split
  · rename_i hi hj
    exact hp ⟨i,hi⟩ ⟨j,hj⟩ (fun he => hne (congrArg Subtype.val he)) hv
  · rename_i hi hj
    exact hm ⟨i,hi⟩ ⟨j,mem_compl.mpr hj⟩ hv
  · rename_i hi hj
    exact (hm ⟨j,hj⟩ ⟨i,mem_compl.mpr hi⟩ (by rw [inter_comm] at hv; exact hv)).symm
  rename_i hi hj
  exact hq ⟨i,mem_compl.mpr hi⟩ ⟨j,mem_compl.mpr hj⟩ (fun he => hne (congrArg Subtype.val he)) hv

open ListEFL.Flow.Matrix.StarGraph

structure Fixed (κ d ε ξ : ℝ) : Prop where
  gap : 0 < κ
  matching : 0 < d
  bound : d ≤ 1/4
  room : 0 < ε
  cap : ε ≤ 1/20
  rho : 0 < ξ
  unit : ξ ≤ 1
  thin : 100*ξ ≤ κ

structure Numerical (κ θ d ω α ρ η χ ε n N : ℝ) : Prop where
  small : Tolerances κ θ d n N
  margin : Margins κ θ d ω α ρ η n N
  slack : 20*ε+60*d*maxWeight κ ≤ χ/2
  error : d+65*d*maxWeight κ+2*η*maxWeight κ ≤ ε/2

theorem graph_stage (hf : Fixed κ d ε ξ) :
    ∃ k : ℝ, ∀ (n t : ℕ) (N θ χ ω α ρ η : ℝ), k ≤ n → 4 ≤ n → N/n = t →
      ∀ (X C : Type) [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
        (D : X → Finset (Fin n)) (a : Ends D) (R : X → Finset C) (E ref : Fin n → Finset C)
        (Y : Finset (Fin n)) (ha : facing a Y) (J : Finset C)
        (V₀ : X → C → ℝ) (g : Fin n → ℕ),
        Geometry D 2 n N → (Fintype.card C : ℝ) ≤ n*N →
        GraphOutput a R E Y V₀ N κ χ d → (∀ i, ((R i).card : ℝ) = N) →
        (∀ v ∈ Y, ((E v).card : ℝ) ≤ N/100) → Supply a R ref E Y N →
        (∀ c ∉ J, κ/3*n ≤ ((openAt Y E c).card : ℝ)) →
        (∀ v ∈ Y, ∑ i ∈ through D v, ((ref v \ R i).card : ℝ) ≤ θ*N^2) →
        Numerical κ θ d ω α ρ η χ ε n N →
        (system ha R E ref J N θ t).Scales g κ θ ω α ρ ξ n N n t →
        (system ha R E ref J N θ t).SupplyTests g ξ n N t →
        ∃ p : X → C, (∀ i, p i ∈ leftOver a R E i) ∧
          ∀ i j, i ≠ j → (D i ∩ D j).Nonempty → p i ≠ p j := by
  obtain ⟨k,hk⟩ := StarGraph.graphs hf.gap hf.matching hf.bound hf.room hf.cap
    hf.rho hf.unit hf.thin
  refine ⟨k,?_⟩
  intro n t N θ χ ω α ρ η hn hn' ht X C _ _ _ _ D a R E ref Y ha J V₀ g
    hg hc hv hR he hs hr ho hu hsc hst
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have h₁ := premises ha hv hg hf.gap.le ht hR he hs hr ho
  have h₂ := remainder (ref := ref) (J := J) (θ := θ) (t := t) ha hv hg hR hu.slack
  apply reunite (J := J) (N := N) (θ := θ) (t := t) (ref := ref) ha
  exact hk n N θ ω α ρ η hn _ _ _ _ _ _ (side D Y V₀) g n t _ (ends a (back D Y))
    _ (rest D Y V₀) (geometry hg _) (by simpa using hn') hc h₁ hu.small h₂ hu.margin hsc hst hu.error

end
end ListEFL.Flow.Split
end FlowFrontReturn

section FlowDivisionEstimates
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

theorem graph_size (P : Instance n t) (i : ↥(graphs P)) :
    ((lists P (graphs P) i).card : ℝ) = (t*n:ℕ) := by rw [lists,P.exactLists]

theorem cost_eq (hn : 2 ≤ n) (ht : 1 ≤ t) (P : Instance n t) (v : Fin n) :
    (P.starCost v (P.center v) : ℝ) = P.variation v*(↑(t*n:ℕ) : ℝ)^2 := by
  have h₀ : 0 < n := by omega
  have h₁ : 0 < (↑(t*n:ℕ) : ℝ) := by positivity
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 h₁.ne')).symm

theorem local_distance (hn : 2 ≤ n) (ht : 1 ≤ t) (P : Instance n t) (v : Fin n) :
    ∑ i ∈ through (part P (graphs P)) v,
      (distance (lists P (graphs P) i) (P.center v) : ℝ) ≤ P.variation v*(↑(t*n:ℕ) : ℝ)^2 := by
  rw [← cost_eq hn ht,← Nat.cast_sum]
  apply Nat.cast_le.mpr
  have lists_sum : (∑ i ∈ through (part P (graphs P)) v, distance (lists P (graphs P) i) (P.center v)) =
    ∑ i ∈ P.graphStar v, distance (P.lists i) (P.center v) :=
    through_sum P (graphs P) v (fun i => distance (P.lists i) (P.center v))
  rw [lists_sum]
  exact Nat.le_add_right _ _

theorem overlap (hn : 2 ≤ n) (ht : 1 ≤ t) (hb : b ≤ θ) (hv : v ∈ centres P b) :
    ∑ i ∈ through (part P (graphs P)) v, ((P.center v \ lists P (graphs P) i).card : ℝ) ≤
      θ*(↑(t*n:ℕ) : ℝ)^2 := by
  apply le_trans _ ((local_distance hn ht P v).trans
    (mul_le_mul_of_nonneg_right ((mem_centres.mp hv).trans hb) (sq_nonneg _)))
  exact sum_le_sum fun _ _ => Nat.cast_le.mpr (Nat.le_add_left _ _)

theorem graph_gap (hn : 2 ≤ n) (ht : 1 ≤ t) (P : Instance n t) (v : Fin n) :
    (↑(t*n:ℕ) : ℝ) ≤ (P.graphStar v).card + (t:ℝ) + P.variation v*(↑(t*n:ℕ) : ℝ) := by
  have h₀ : 0 < n := by omega
  have hp : 0 < (↑(t*n:ℕ) : ℝ) := by positivity
  have hq : t*n = t*(n-1)+t := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h₀]
  have he := Nat.cast_le (α := ℝ) |>.mpr (P.starCost_bounds v).1
  rw [Nat.cast_mul, Nat.cast_sub (P.graphStar_bound v),cost_eq hn ht] at he
  have hj : (↑(t*n:ℕ) : ℝ) = (↑(t*(n-1):ℕ) : ℝ)+t := by exact_mod_cast hq
  apply le_of_mul_le_mul_right _ hp
  linarith only [he,congrArg (fun y => y*(↑(t*n:ℕ) : ℝ)) hj]

end
end ListEFL.Flow.Division
end FlowDivisionEstimates

section FlowDivisionFamily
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

abbrev sideRows (P : Instance n t) (b : ℝ) := front (part P (graphs P)) (centres P b)
abbrev family (ha : facing a (centres P b)) (E : Fin n → Finset P.Colour)
    (J₀ : Finset P.Colour) (θ : ℝ) :=
  system ha (lists P (graphs P)) E P.center J₀ (t*n:ℕ) θ t

theorem blocks_bound (P : Instance n t) (hr : 2 ≤ r) (f : P.Row → P.Colour)
    (g : ↥(middle P r) → P.Colour) (v : Fin n) :
    (blocks P r f g v).card ≤ largeDegree P.edges univ v := by
  rw [← partition P v hr,add_comm]
  apply le_trans (card_union_le _ _)
  apply Nat.add_le_add (prior_le P f r v)
  rw [← through_card]
  exact use_card _ _ _ _

theorem blocks_small (hn : 2 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r) (hb : b ≤ 1/100)
    (f : P.Row → P.Colour) (g : ↥(middle P r) → P.Colour)
    (v : Fin n) (hv : v ∈ centres P b) :
    ((blocks P r f g v).card : ℝ) ≤ (↑(t*n:ℕ) : ℝ)/100 := by
  have he := (Nat.cast_le.mpr (blocks_bound P hr f g v)).trans (height hn ht hv)
  linarith only [he,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (t*n))]

theorem star_card (hv : v ∈ centres P b) :
    (through (restrict (part P (graphs P)) (sideRows P b)) v).card = (P.graphStar v).card := by
  rw [← card_image_of_injective _ Subtype.val_injective,sideRows,whole _ hv,through_card]
  rfl

theorem blocked_degree (hr : 2 ≤ r) (f : P.Row → P.Colour)
    (g : ↥(middle P r) → P.Colour) (hv : v ∈ centres P b) :
    (through (restrict (part P (graphs P)) (sideRows P b)) v).card +
      (blocks P r f g v).card + t ≤ t*n := by
  rw [star_card hv]
  have hh := graph_cap P v
  have hu := blocks_bound P hr f g v
  omega

theorem faces (P : Instance n t) (b : ℝ) :
    ∃ a : Ends (part P (graphs P)), facing a (centres P b) :=
  orient _ _ (fun i => mem_graphs.mp i.property)

end
end ListEFL.Flow.Division
end FlowDivisionFamily

section FlowDivisionComplete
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

def Tested (ha : facing a (centres P b)) (E : Fin n → Finset P.Colour) (J₀ : Finset P.Colour)
    (κ θ ω α ρ ξ : ℝ) :=
  ∃ u, (family ha E J₀ θ).Scales u κ θ ω α ρ ξ n (t*n:ℕ) n t ∧
    (family ha E J₀ θ).SupplyTests u ξ n (t*n:ℕ) t

theorem graph_geometry (P : Instance n t) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    Geometry (part P (graphs P)) 2 n (t*n:ℕ) := by
  apply Division.geometry hn ht
  intro i hi
  rw [mem_graphs.mp hi]
  norm_num

/-- The fractional case on the original edge copies given a preliminary
colouring, receiver tests and the scalar bounds for the two stages. -/
theorem complete (s : Sizes r b κ τ σ ε η d β) (hs : Fixed κ d ζ ξ) :
    ∃ k : ℝ, ∀ {n t : ℕ} {θ ω α ρ χ : ℝ}, k ≤ n → 4 ≤ n → 1 ≤ t → b ≤ θ →
      Numerical κ θ d ω α ρ χ (κ/100*τ*b) ζ n (t*n:ℕ) →
      ∀ (P : Instance n t) (a : Ends (part P (graphs P))) (ha : facing a (centres P b))
        (f : P.Row → P.Colour) (J₀ : Finset P.Colour)
        (A : Fin n → Fin n → P.Colour → ℝ) (m : Fin n → ℝ) (y : Fin n → Fin n → ℝ),
        P.FractionalCase κ τ → Early P f J₀ r σ κ β → Chart A m →
        (∀ x v, 0 ≤ y x v) → (∀ x v, y x v ≤ if v ∈ centres P b then 1-2*b else 2/5) →
        (∀ g, Next P a f J₀ A m y r b η κ τ d g →
          Tested ha (blocks P r f g) J₀ κ θ ω α ρ ξ) → P.Solved := by
  obtain ⟨k₁,h₁⟩ := next_stage s
  obtain ⟨k₂,h₂⟩ := graph_stage hs
  refine ⟨max k₁ k₂,?_⟩
  intro n t θ ω α ρ χ hn hn' ht hb hu P a ha f J A m y h hf hc hy hv hh
  have h₀ : 2 ≤ n := by omega
  obtain ⟨g,hg⟩ := h₁ (max_le_iff.mp hn).1 h₀ ht P a f J A m y h hf hc hy hv
  obtain ⟨u,hsc,hst⟩ := hh g hg
  obtain ⟨V₀,hV⟩ := hg.graph
  have hG := graph_geometry P h₀ ht
  have he : (↑(t*n:ℕ) : ℝ)/n = t := by rw [Nat.cast_mul,mul_div_cancel_right₀ _ hG.np.ne']
  have hp := (Nat.cast_le.mpr P.smallPalette.le).trans (row_bound P)
  exact finish hf hg (h₂ n t (t*n:ℕ) θ _ ω α ρ χ (max_le_iff.mp hn).2 hn' he
    _ _ _ a _ _ _ _ ha J V₀ u hG hp hV (graph_size P)
    (blocks_small h₀ ht s.rank s.small f g) hg.stock hg.receivers
    (fun _ => overlap h₀ ht hb) hu hsc hst)

end
end ListEFL.Flow.Division
end FlowDivisionComplete
