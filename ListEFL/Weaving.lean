module

public import ListEFL.SignedDesigns
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section WeaveState
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

/-- The two colourings use the same edges. The two remaining sets of
colours at each vertex may differ. -/
structure State (I V C : Type) where
  keep : Finset I
  D : Bool → V → Finset C

variable {P Q R : State I V C}

def Agreed (P : State I V C) := ∀ v, P.D true v = P.D false v

def Half (P : State I V C) (x : V) (s : Bool) (a : C) :=
  a ∈ P.D s x ∧ a ∉ P.D (!s) x

structure Request (P : State I V C) (x : V) (s : Bool) (a b : C) : Prop where
  left : Half P x s a
  right : Half P x (!s) b

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
theorem Request.reverse (h : Request P x s a b) : Request P x (!s) b a :=
  ⟨h.right,by simpa only [Bool.not_not] using h.left⟩

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
theorem Request.ne (h : Request P x s a b) : a ≠ b :=
  fun he => h.left.2 (he ▸ h.right.1)

def Free (P : State I V C) (x : V) (a : C) := ∀ s, a ∈ P.D s x

def paint (s : Bool) (a b : C) (q : Bool) := if s = q then a else b

omit [Fintype C] [DecidableEq C] in
@[simp] theorem paint_same (s : Bool) (a b : C) : paint s a b s = a := ite_eq_left rfl

omit [Fintype C] [DecidableEq C] in
@[simp] theorem paint_flip (s : Bool) (a b : C) : paint s a b (!s) = b :=
  ite_eq_right (by cases s <;> decide)

def State.take (P : State I V C) (H : I → Finset V) (i : I) (f : Bool → C) : State I V C :=
  ⟨P.keep.erase i,fun s x => if x ∈ H i then (P.D s x).erase (f s) else P.D s x⟩

structure Step (H : I → Finset V) (W : Bool → I → Finset C)
    (P : State I V C) (i : I) (f : Bool → C) : Prop where
  here : i ∈ P.keep
  pair : (H i).card = 2
  listed : ∀ s, f s ∈ W s i
  atEnd : ∀ s, ∀ x ∈ H i, f s ∈ P.D s x

inductive Reach {I V C : Type} [DecidableEq I] [DecidableEq V] [DecidableEq C]
    (H : I → Finset V) (W : Bool → I → Finset C) :
    State I V C → State I V C → Prop
  | refl (P : State I V C) : Reach H W P P
  | step {P Q : State I V C} {i : I} {f : Bool → C} (h : Step H W P i f) (e : Reach H W (P.take H i f) Q) : Reach H W P Q

omit [Fintype I] [Fintype V] [Fintype C] in
theorem Reach.trans (h : Reach H W P Q) (g : Reach H W Q R) : Reach H W P R := by
  induction h with
  | refl => exact g
  | step e _ ih => exact .step e (ih g)

def possible (H : I → Finset V) (W : Bool → I → Finset C)
    (P : State I V C) (x : V) (f : Bool → C) :=
  univ.filter fun y => ∃ i ∈ P.keep, H i = {x,y} ∧ ∀ s, f s ∈ W s i

structure Live (H : I → Finset V) (W : Bool → I → Finset C)
    (P : State I V C) (w : ℕ) : Prop where
  same : ∀ x, (P.D true x).card = (P.D false x).card
  parity : ∀ s c, (column (P.D s) c).card % 2 = 0
  room : ∀ x f, (∀ s, f s ∈ P.D s x) →
    (possible H W P x f)ᶜ.card ≤ w + (P.D true x)ᶜ.card

def fee (P : State I V C) (x : V) (a : C) : ℕ :=
  if a ∈ P.D true x then (if a ∈ P.D false x then 0 else 13)
  else if a ∈ P.D false x then 13 else 2

def load (P : State I V C) (x : V) := ∑ a, fee P x a
def weight (P : State I V C) (a : C) := ∑ x, fee P x a
def cost (P : State I V C) := ∑ x, load P x

def Bounds (P : State I V C) (k : ℕ) := (∀ x, load P x ≤ k) ∧ ∀ a, weight P a ≤ k

/-- Up to eight units of excess at the colour that will be consumed
next, and up to four at the colour following it. -/
def Priority (P : State I V C) (k : ℕ) (a b : C) :=
  ∀ c, weight P c ≤ k + (if a = c then 8 else 0) + (if b = c then 4 else 0)

def Marked (P : State I V C) (k : ℕ) :=
  (∀ x, load P x ≤ k) ∧ ((∀ a, weight P a ≤ k) ∨
    ∃ x s a b, Request P x s a b ∧ Priority P k a b)

end
end ListEFL.Weave
end WeaveState

section WeaveLive
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

omit [Fintype I] [Fintype V] [Fintype C] in
theorem take_sub (P : State I V C) (H : I → Finset V) (i : I) (f : Bool → C) (s x) :
    (P.take H i f).D s x ⊆ P.D s x := by
  simp only [State.take]
  split
  · exact erase_subset _ _
  · exact Subset.rfl

omit [Fintype I] in
theorem Step.parity (h : Step H W P i f) (hp : Live H W P w) (s c) :
    (column ((P.take H i f).D s) c).card % 2 = 0 := by
  by_cases he : c = f s
  · have hs : H i ⊆ column (P.D s) c := fun v hv => mem_column.mpr (he ▸ h.atEnd s v hv)
    have heq : column ((P.take H i f).D s) c = column (P.D s) c \ H i := by
      ext v
      by_cases hv : v ∈ H i <;> simp [State.take,hv,he]
    rw [heq,card_sdiff_of_subset hs,h.pair]
    have := hp.parity s c
    omega
  · have heq : column ((P.take H i f).D s) c = column (P.D s) c := by
      ext v
      by_cases hv : v ∈ H i <;> simp [State.take,hv,he]
    rw [heq]
    exact hp.parity s c

omit [Fintype I] [Fintype C] in
theorem at_most_one (P : State I V C) (H : I → Finset V) (W : Bool → I → Finset C)
    (i : I) (f g : Bool → C) (x : V) :
    (possible H W (P.take H i f) x g)ᶜ.card ≤
      (possible H W P x g)ᶜ.card + (if x ∈ H i then 1 else 0) := by
  let T := univ.filter fun y => H i = {x,y}
  have ht : T.card ≤ if x ∈ H i then 1 else 0 := by
    split
    · apply card_le_one.mpr
      intro y hy z hz
      have he := (mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2
      have h₁ : y ∈ ({x,z} : Finset V) := he ▸ (show y ∈ ({x,y} : Finset V) by simp)
      have h₂ : z ∈ ({x,y} : Finset V) := he.symm ▸ (show z ∈ ({x,z} : Finset V) by simp)
      simp only [mem_insert,mem_singleton] at h₁ h₂
      grind
    · rename_i hn
      have hh : T = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        hn (by rw [(mem_filter.mp hy).2]; simp)
      simp [hh]
  refine le_trans (card_le_card ?_) ((card_union_le (possible H W P x g)ᶜ T).trans
    (Nat.add_le_add_left ht _))
  intro y hy
  by_cases hu : y ∈ possible H W P x g
  · obtain ⟨j,hj,he,hg⟩ := (mem_filter.mp hu).2
    by_cases hji : j = i
    · subst j
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
    · exact (mem_compl.mp hy (mem_filter.mpr
        ⟨mem_univ _,j,mem_erase.mpr ⟨hji,hj⟩,he,hg⟩)).elim
  · exact mem_union_left _ (mem_compl.mpr hu)

omit [Fintype I] in
theorem Step.live (h : Step H W P i f) (hp : Live H W P w) :
    Live H W (P.take H i f) w := by
  refine ⟨?_,h.parity hp,?_⟩
  · intro x
    by_cases hx : x ∈ H i
    · simp only [State.take,ite_eq_left hx,card_erase_of_mem (h.atEnd _ _ hx),hp.same]
    · simp [State.take,hx,hp.same]
  · intro x g hg
    have hc : (P.D true x)ᶜ.card + (if x ∈ H i then 1 else 0) =
        ((P.take H i f).D true x)ᶜ.card := by
      by_cases hx : x ∈ H i
      · have hq := card_pos.mpr (show (P.D true x).Nonempty from ⟨_,h.atEnd true x hx⟩)
        have ht := card_le_univ (P.D true x)
        simp only [State.take,ite_eq_left hx,card_compl,card_erase_of_mem (h.atEnd true x hx)]
        omega
      · simp [State.take,hx]
    have hu := hp.room x g (fun s => take_sub P H i f s x (hg s))
    exact (at_most_one P H W i f g x).trans (by omega)

end
end ListEFL.Weave
end WeaveLive

section WeaveFee
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

structure Change (P Q : State I V C) (x z : V) (a b : C) (k m : ℕ) : Prop where
  vertex : ∀ v, load Q v + (if x = v then 22 else 0) + (if z = v then 22 else 0) ≤
    load P v + (if z = v then k+m else 0)
  colour : ∀ d, weight Q d + (if a = d then 22 else 0) + (if b = d then 22 else 0) ≤
    weight P d + (if a = d then k else 0) + (if b = d then m else 0)

omit [Fintype I] [DecidableEq I] in
theorem Change.total (h : Change P Q x z a b k m) : cost Q + 44 ≤ cost P + k+m := by
  have he := sum_le_sum (s := univ) (fun d _ => h.vertex d)
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,← Nat.add_assoc] at he
  unfold cost
  omega

omit [Fintype I] [Fintype V] [Fintype C] in
theorem fee_take {v : V} (P : State I V C) (hi : v ∈ H i) (hab : a ≠ b)
    (ha : a ∈ P.D s v) (hb : b ∈ P.D (!s) v)
    (hu : a ∈ P.D (!s) v → 24 ≤ k) (hl : b ∈ P.D s v → 24 ≤ m) (d : C) :
    fee (P.take H i (paint s a b)) v d + (if a = d then 11 else 0)
      + (if b = d then 11 else 0) ≤
    fee P v d + (if a = d then k else 0) + (if b = d then m else 0) := by
  by_cases h₁ : a = d
  · subst d
    by_cases h₂ : a ∈ P.D (!s) v
    · have := hu h₂
      cases s <;> simp_all [fee,State.take,paint,hab.symm]
    · cases s <;> simp_all [fee,State.take,paint,hab.symm]
  by_cases h₂ : b = d
  · subst d
    by_cases h₃ : b ∈ P.D s v
    · have := hl h₃
      cases s <;> simp_all [fee,State.take,paint,hab.symm]
    · cases s <;> simp_all [fee,State.take,paint,hab.symm]
  cases s <;> simp [fee,State.take,paint,hi,h₁,h₂,Ne.symm h₁,Ne.symm h₂]

omit [Fintype I] in
theorem effect (hr : Request P x s a b)
    (hxz : x ≠ z) (he : H i = {x,z})
    (ha : a ∈ P.D s z) (hb : b ∈ P.D (!s) z)
    (hu : a ∈ P.D (!s) z → 24 ≤ k) (hl : b ∈ P.D s z → 24 ≤ m) :
    Change P (P.take H i (paint s a b)) x z a b k m := by
  let F (d : C) (k m : ℕ) := (if a = d then k else 0) + (if b = d then m else 0)
  have hpt (v d) :
      fee (P.take H i (paint s a b)) v d + (if x = v then F d 11 11 else 0)
        + (if z = v then F d 11 11 else 0) ≤
      fee P v d + (if z = v then F d k m else 0) := by
    by_cases hh : x = v
    · subst v
      have ht : b ∉ P.D s x := by simpa using hr.right.2
      simpa only [F,ite_true,ite_eq_right hxz.symm,add_zero,add_assoc,ite_self]
        using fee_take (i := i) (H := H) P (by simp [he] : x ∈ H i)
          hr.ne hr.left.1 hr.right.1 (k := 0) (m := 0)
          (fun h => (hr.left.2 h).elim) (fun h => (ht h).elim) d
    by_cases ht : z = v
    · subst v
      simpa only [F,ite_true,ite_eq_right hh,add_zero,add_assoc]
        using fee_take (i := i) (H := H) P (by simp [he] : z ∈ H i) hr.ne ha hb hu hl d
    · simp [fee,State.take,he,hh,ht,Ne.symm hh,Ne.symm ht]
  constructor
  · intro v
    have hsum := sum_le_sum (s := univ) fun d _ => hpt v d
    by_cases h₁ : x = v <;> by_cases h₂ : z = v <;>
      simp only [F,h₁,h₂,ite_false,ite_true,load,sum_add_distrib,sum_ite_eq,mem_univ,
        sum_const_zero,show (11:ℕ)+11 = 22 by decide] at hsum ⊢ <;> exact hsum
  · intro d
    have hsum := sum_le_sum (s := univ) fun v _ => hpt v d
    simp only [F,sum_add_distrib,sum_ite_eq,mem_univ,ite_true] at hsum
    unfold weight
    split_ifs at * <;> omega

end
end ListEFL.Weave
end WeaveFee

section WeavePair
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

omit [Fintype I] [DecidableEq I] in
theorem Live.request (h : Live H W P w) (hu : Half P x s a) :
    ∃ b, Request P x s a b := by
  by_contra! hn
  have he : P.D (!s) x = P.D s x := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro b hb
      by_contra hh
      exact hn b ⟨hu,hb,by simpa only [Bool.not_not] using hh⟩
    · cases s <;> simp [h.same]
  exact hu.2 (he.symm ▸ hu.1)

omit [Fintype I] [DecidableEq I] in
theorem Live.partner (h : Live H W P w) (hu : Half P x s a) :
    ∃ y, y ≠ x ∧ ∃ q c, Request P y q a c := by
  by_contra! hn
  have he : column (P.D s) a = insert x (column (P.D (!s)) a) := by
    ext y
    simp only [mem_column,mem_insert]
    by_cases hy : y = x
    · subst y
      simp [hu.1]
    rw [or_iff_right hy]
    constructor
    · intro ha
      by_contra hh
      obtain ⟨c,hc⟩ := h.request (show Half P y s a from ⟨ha,hh⟩)
      exact hn y hy s c hc
    · intro ha
      by_contra hh
      obtain ⟨c,hc⟩ := h.request (show Half P y (!s) a from
        ⟨ha,by simpa only [Bool.not_not] using hh⟩)
      exact hn y hy (!s) c hc
  have h₁ := h.parity s a
  have h₂ := h.parity (!s) a
  rw [he,card_insert_of_notMem (fun hx => hu.2 (mem_column.mp hx))] at h₁
  omega

omit [Fintype I] [DecidableEq I] in
theorem Live.start (h : Live H W P w) (hp : Marked P k) (ha : ¬ Agreed P) :
    ∃ x s a b, Request P x s a b ∧ Priority P k a b := by
  rcases hp.2 with hb|hb
  · unfold Agreed at ha
    push Not at ha
    obtain ⟨x,hx⟩ := ha
    have hf : ¬ P.D true x ⊆ P.D false x := fun he =>
      hx (eq_of_subset_of_card_le he (h.same x).symm.le)
    obtain ⟨a,hai,han⟩ := not_subset.mp hf
    obtain ⟨b,hr⟩ := h.request (show Half P x true a from ⟨hai,han⟩)
    exact ⟨x,true,a,b,hr,fun c => by have := hb c;omega⟩
  · exact hb

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
theorem can_use (hr : Request P x s a b) : ∀ q, paint s a b q ∈ P.D q x := by
  intro q
  by_cases he : q = s
  · subst q;simpa using hr.left.1
  · have : q = !s := by cases q <;> cases s <;> simp_all
    subst q
    simpa using hr.right.1

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
theorem Request.block (hr : Request P x s a b) (h : Free P z a) : x ≠ z := by
  rintro rfl
  exact hr.left.2 (h _)

end
end ListEFL.Weave
end WeavePair

section WeaveChoices
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

structure Size (V : Type) [Fintype V] (w k : ℕ) : Prop where
  low : 100 ≤ k
  high : 12*k+2*w < Fintype.card V

structure Room (P : State I V C) (k : ℕ) : Prop where
  vertex : ∀ x, load P x ≤ k
  colour : ∀ a, weight P a ≤ k+20
  total : cost P ≤ 2*(k*k)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] in
theorem missing (P : State I V C) (s x) : (P.D s x)ᶜ.card ≤ load P x := by
  rw [← univ_inter (P.D s x)ᶜ,← filter_mem_eq_inter,card_filter]
  unfold load
  apply sum_le_sum
  intro a _
  cases s <;> simp only [mem_compl,fee] <;> split_ifs <;> omega

omit [Fintype I] [DecidableEq I] [DecidableEq V] [Fintype C] in
theorem blocked (P : State I V C) (a : C) :
    (univ.filter fun v => ¬ Free P v a).card ≤ weight P a := by
  rw [card_filter]
  apply sum_le_sum
  intro x _
  simp only [Free,Bool.forall_bool,fee]
  split_ifs <;> first | omega | simp_all

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem busy (hl : 100 ≤ k) (hc : cost P ≤ 2*(k*k)) :
    (univ.filter fun v => k < load P v + 40).card ≤ 4*k := by
  let S := univ.filter fun v => k < load P v + 40
  have he := sum_le_sum (s := S) (fun v hv => show k ≤ 2*load P v by
    have : k < load P v + 40 := (mem_filter.mp hv).2
    omega)
  have ht : (∑ v ∈ S, load P v) ≤ cost P :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_const,smul_eq_mul,← mul_sum] at he
  change S.card ≤ _
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
  linarith only [he,ht,hc]

omit [Fintype I] [DecidableEq I] in
theorem choose (hs : Size V w k) (h : Live H W P w) (hr : Room P k)
    (hx : ∀ q, f q ∈ P.D q x) (hy : ∀ q, g q ∈ P.D q y) (a b c : C) :
    ∃ z, load P z + 40 ≤ k ∧ Free P z a ∧ Free P z b ∧ Free P z c ∧
      z ∈ possible H W P x f ∧ z ∈ possible H W P y g := by
  let U := univ.filter fun v => k < load P v + 40
  let Z (d : C) := univ.filter fun v => ¬ Free P v d
  let X := (possible H W P x f)ᶜ
  let Y := (possible H W P y g)ᶜ
  have ht (d : C) : (Z d).card ≤ k+20 := (blocked P d).trans (hr.colour _)
  have hh := (card_union_le ((U ∪ Z a) ∪ Z b ∪ Z c) (X ∪ Y)).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add (busy hs.low hr.total) (ht a))) (ht b))) (ht c)))
      ((card_union_le _ _).trans (Nat.add_le_add (h.room _ _ hx) (h.room _ _ hy))))
  have hz : (U ∪ Z a ∪ Z b ∪ Z c ∪ (X ∪ Y)).card < (univ : Finset V).card := by
    rw [card_univ]
    have := hs.high
    have := hs.low
    have := (missing P true x).trans (hr.vertex _)
    have := (missing P true y).trans (hr.vertex _)
    omega
  obtain ⟨z,_,hn⟩ := exists_mem_notMem_of_card_lt_card hz
  simp only [U,Z,X,Y,mem_union,mem_filter,mem_univ,true_and,mem_compl,not_or,not_not,
    not_lt] at hn
  exact ⟨z,hn.1.1.1.1,hn.1.1.1.2,hn.1.1.2,hn.1.2,hn.2⟩

end
end ListEFL.Weave
end WeaveChoices

section WeaveMove
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

omit [Fintype I] in
theorem fire (hx : Request P x s a b) (hxz : x ≠ z)
    (hz : z ∈ possible H W P x (paint s a b))
    (ha : a ∈ P.D s z) (hb : b ∈ P.D (!s) z)
    (hu : a ∈ P.D (!s) z → 24 ≤ k) (hl : b ∈ P.D s z → 24 ≤ m) :
    ∃ i, H i = {x,z} ∧ Step H W P i (paint s a b) ∧
      Change P (P.take H i (paint s a b)) x z a b k m := by
  obtain ⟨i,hi,he,hg⟩ := (mem_filter.mp hz).2
  refine ⟨i,he,⟨hi,?_,hg,?_⟩,effect hx hxz he ha hb hu hl⟩
  · rw [he,card_insert_of_notMem (by simp [hxz]),card_singleton]
  · intro q v hv
    simp only [he,mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact can_use hx q
    · by_cases hh : q = s
      · subst q;simpa using ha
      · have : q = !s := by cases q <;> cases s <;> simp_all
        subst q
        simpa using hb

omit [Fintype I] [Fintype V] [Fintype C] in
theorem arrive (P : State I V C) (he : H i = {x,z})
    (ha : Free P z a) (hb : Free P z b) (hab : a ≠ b) (s : Bool) :
    Request (P.take H i (paint s a b)) z (!s) a b := by
  constructor <;> simp [Half,State.take,he,hab,hab.symm,ha _,hb _]

omit [Fintype I] [Fintype V] [Fintype C] in
theorem untouched (he : H i = {x,z}) (hy : y ≠ x) (hy' : y ≠ z)
    (h : Request P y s a b) (f : Bool → C) : Request (P.take H i f) y s a b := by
  have hh (q : Bool) : (P.take H i f).D q y = P.D q y := by simp [State.take,he,hy,hy']
  exact ⟨by simpa only [Half,hh] using h.left,by simpa only [Half,hh] using h.right⟩

omit [Fintype I] [Fintype C] in
theorem remains (he : H i = {x,z}) (hy : y ≠ x) (hy' : y ≠ z)
    (h : z ∈ possible H W P y g) (f : Bool → C) :
    z ∈ possible H W (P.take H i f) y g := by
  obtain ⟨j,hj,hj',hg⟩ := (mem_filter.mp h).2
  have hji : j ≠ i := by
    intro hh
    have ht : y ∈ H i := by rw [← hh,hj'];simp
    simp [he,hy,hy'] at ht
  exact mem_filter.mpr ⟨mem_univ _,j,mem_erase.mpr ⟨hji,hj⟩,hj',hg⟩

omit [Fintype I] in
theorem move (hs : Size V w k) (h : Live H W P w) (hr : Room P k)
    (hx : Request P x s a b) (hy : Request P y s a c) (hd : y ≠ x) :
    ∃ z Q, Reach H W P Q ∧ Live H W Q w ∧ Change P Q x z a b 24 24 ∧
      load P z + 40 ≤ k ∧ Request Q z (!s) a b ∧ Request Q y s a c ∧ y ≠ z := by
  obtain ⟨z,hz,ha,hb,_,hz',_⟩ :=
    choose hs h hr (can_use hx) (can_use hx) a b b
  obtain ⟨i,he,ht,hc⟩ := fire hx (hx.block ha) hz' (ha _) (hb _)
    (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨z,_,.step ht (.refl _),ht.live h,hc,hz,arrive P he ha hb hx.ne s,
    untouched he hd (hy.block ha) hy _,hy.block ha⟩

end
end ListEFL.Weave
end WeaveMove

section WeaveJoin
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

omit [Fintype I] [Fintype V] [Fintype C] in
theorem cross {j : I} (P : State I V C) (he : H i = {x,z}) (he' : H j = {y,z})
    (hb : Free P z b) (hc : Free P z c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : Bool) :
    Request ((P.take H i (paint s a b)).take H j (paint (!s) a c)) z s b c := by
  have hn : paint (!s) a c s = c := by cases s <;> rfl
  constructor <;> simp [Half,State.take,he,he',hn,hb _,hc _,hab.symm,hac.symm,hbc,hbc.symm]

omit [Fintype I] in
theorem join (hs : Size V w k) (h : Live H W P w) (hr : Room P k)
    (hx : Request P x s a b) (hy : Request P y (!s) a c) (hd : y ≠ x) :
    ∃ z Q R, Reach H W P R ∧ Live H W R w ∧ Change P Q x z a b 24 24 ∧
      Change Q R y z a c 0 (if b = c then 0 else 24) ∧
      load P z + 40 ≤ k ∧ (b ≠ c → Request R z s b c) := by
  obtain ⟨z,hz,ha,hb,hc,hx',hy'⟩ := choose hs h hr (can_use hx) (can_use hy) a b c
  obtain ⟨i,he,hi,hm⟩ := fire hx (hx.block ha) hx' (ha _) (hb _)
    (fun _ => le_rfl) (fun _ => le_rfl)
  have ht := untouched he hd (hy.block ha) hy (paint s a b)
  have hu := remains he hd (hy.block ha) hy' (paint s a b)
  have hw := arrive P he ha hb hx.ne s
  have hc' : c ∈ (P.take H i (paint s a b)).D (!(!s)) z := by
    simp [State.take,he,hy.ne.symm,hc _]
  have hbad : c ∈ (P.take H i (paint s a b)).D (!s) z → 24 ≤
      (if b = c then 0 else 24) := by
    intro hh
    split
    · rename_i heq
      subst c
      simp [State.take,he] at hh
    · exact le_rfl
  obtain ⟨j,he',hj,hm'⟩ := fire ht (hy.block ha) hu hw.left.1 hc'
    (k := 0) (fun hh => (hw.left.2 hh).elim) hbad
  exact ⟨z,_,_,.step hi (.step hj (.refl _)),hj.live (hi.live h),hm,hm',hz,
    fun hn => cross P he he' hb hc hx.ne hy.ne hn s⟩

end
end ListEFL.Weave
end WeaveJoin

section WeaveLedger
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

def Lead (P : State I V C) (k : ℕ) (a b : C) :=
  (∀ v, load P v ≤ k) ∧
  (∀ d, weight P d ≤ k+(if a = d then 10 else 0)+(if b = d then 6 else 0)) ∧ cost P ≤ k*k+4

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem Lead.room (hl : Lead P k a b) (hs : Size V w k) : Room P k := by
  refine ⟨hl.1,?_,?_⟩
  · intro d
    have := hl.2.1 d
    split_ifs at this <;> omega
  · have := Nat.mul_le_mul hs.low hs.low
    have := hl.2.2
    omega

omit [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem leading (hv : ∀ v, load P v ≤ k) (hw : Priority P k a b)
    (ht : cost P ≤ k*k) : Lead P k a b := by
  refine ⟨hv,?_,by omega⟩
  intro d
  have := hw d
  split_ifs at * <;> omega

omit [Fintype I] [DecidableEq I] in
theorem Change.leading (h : Change P Q x z a b 24 24) (hz : load P z + 40 ≤ k)
    (hv : ∀ v, load P v ≤ k) (hw : Priority P k a b)
    (ht : cost P ≤ k*k) : Lead Q k a b := by
  refine ⟨?_,?_,by have := h.total;omega⟩
  · intro v
    have hh := h.vertex v
    by_cases he : z = v
    · subst v
      rw [ite_eq_left rfl,ite_eq_left rfl] at hh
      omega
    · have := hv v
      simp only [ite_eq_right he] at hh
      omega
  · intro d
    have := hw d
    have := h.colour d
    split_ifs at * <;> omega

omit [Fintype I] [DecidableEq I] in
theorem after_join
    (h₁ : Change P Q x z a b 24 24)
    (h₂ : Change Q R y z a c 0 (if b = c then 0 else 24))
    (hl : Lead P k a b) (hz : load P z + 40 ≤ k)
    (hn : b ≠ c → Request R z s b c) :
    Marked R k ∧ cost R + 16 ≤ cost P := by
  have ht : cost R + 16 ≤ cost P := by
    have := h₁.total
    have := h₂.total
    split_ifs at * <;> omega
  refine ⟨⟨?_,?_⟩,ht⟩
  · intro v
    have h₃ := h₁.vertex v
    have h₄ := h₂.vertex v
    by_cases he : z = v
    · subst v
      simp only [ite_true] at h₃ h₄
      split_ifs at h₃ h₄ <;> omega
    · have := hl.1 v
      simp only [ite_eq_right he] at h₃ h₄
      omega
  · by_cases he : b = c
    · subst c
      left
      intro d
      have := h₁.colour d
      have := h₂.colour d
      have := hl.2.1 d
      simp only [ite_true] at *
      split_ifs at * <;> omega
    · right
      refine ⟨z,s,b,c,hn he,?_⟩
      intro d
      have h₄ := h₁.colour d
      have h₃ := h₂.colour d
      have h₅ := hl.2.1 d
      by_cases ha : a = d <;> by_cases hb : b = d <;> by_cases hc : c = d <;>
        simp only [ha,hb,hc,he,ite_true,ite_false] at h₃ h₄ h₅ ⊢ <;> omega

end
end ListEFL.Weave
end WeaveLedger

section WeaveFinish
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

omit [Fintype I] in
theorem advance (hs : Size V w k) (h : Live H W P w)
    (hp : Marked P k) (ht : cost P ≤ k*k) (hh : ¬ Agreed P) :
    ∃ Q, Reach H W P Q ∧ Live H W Q w ∧ Marked Q k ∧ cost Q < cost P := by
  obtain ⟨x,s,a,b,hx,hw⟩ := h.start hp hh
  obtain ⟨y,hd,q,c,hy⟩ := h.partner hx.left
  have hl := leading hp.1 hw ht
  by_cases he : q = s
  · subst q
    obtain ⟨z,R,hr,hr',hc,hz,hrx,hry,hdy⟩ :=
      move hs h (hl.room hs) hx hy hd
    have hy' : Request R y (!(!s)) a c := by simpa using hry
    have hr₀ := hc.leading hz hp.1 hw ht
    obtain ⟨u,U,Q,hu,hq,h₁,h₂,h₃,h₄⟩ := join hs hr' (hr₀.room hs) hrx hy' hdy
    obtain ⟨hm,hd'⟩ := after_join h₁ h₂ hr₀ h₃ h₄
    exact ⟨Q,hr.trans hu,hq,hm,by have := hc.total;omega⟩
  · have he' : q = !s := by cases q <;> cases s <;> simp_all
    subst q
    obtain ⟨u,U,Q,hu,hq,h₁,h₂,h₃,h₄⟩ := join hs h (hl.room hs) hx hy hd
    obtain ⟨hm,hd'⟩ := after_join h₁ h₂ hl h₃ h₄
    exact ⟨Q,hu,hq,hm,by omega⟩

omit [Fintype I] in
theorem converge (hs : Size V w k) (h : Live H W P w)
    (hp : Marked P k) (ht : cost P ≤ k*k) :
    ∃ Q, Reach H W P Q ∧ Agreed Q ∧ (∀ x, load Q x ≤ k) ∧
      (∀ a, weight Q a ≤ k+12) ∧ cost Q ≤ cost P := by
  induction P using (measure (fun P : State I V C => cost P)).wf.induction with
  | h P ih =>
    by_cases hh : Agreed P
    · refine ⟨P,.refl _,hh,hp.1,?_,le_rfl⟩
      intro a
      rcases hp.2 with hw|⟨x,s,b,c,_,hw⟩
      · have := hw a;omega
      · have := hw a;split_ifs at this <;> omega
    · obtain ⟨R,hr,hr',hm,hc⟩ := advance hs h hp ht hh
      obtain ⟨Q,hq,hq',hv,hw,ht'⟩ := ih R hc hr' hm (hc.le.trans ht)
      exact ⟨Q,hr.trans hq,hq',hv,hw,ht'.trans hc.le⟩

end
end ListEFL.Weave
end WeaveFinish

section WeaveExtract
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

omit [Fintype I] [Fintype V] [Fintype C] in
theorem Reach.sub (h : Reach H W P Q) : Q.keep ⊆ P.keep := by
  induction h with
  | refl => exact Subset.rfl
  | step _ _ ih => exact Subset.trans ih (erase_subset _ _)

omit [Fintype I] [Fintype V] [Fintype C] in
theorem Reach.extract (h : Reach H W P Q) (s : Bool) (d : C) :
    ∃ p : I → C, Legal H (P.D s) (W s) (P.keep \ Q.keep) p ∧
      rest H (P.D s) (P.keep \ Q.keep) p = Q.D s := by
  induction h with
  | refl =>
    refine ⟨fun _ => d,⟨?_,?_,?_⟩,?_⟩ <;> simp
    funext x
    simp [rest,used]
  | @step P Q i f ht hu ih =>
    obtain ⟨p,hp,hd⟩ := ih
    let U := (P.take H i f).keep \ Q.keep
    let g j := if i = j then f s else p j
    have h₀ : i ∉ Q.keep := fun hq => (mem_erase.mp (hu.sub hq)).1 rfl
    have h₁ : P.keep \ Q.keep = insert i U := by
      ext j
      by_cases he : j = i
      · subst j;simp [ht.here,h₀]
      · simp [U,State.take,he]
    have hg (j) (hj : j ∈ U) : g j = p j :=
      ite_eq_right (mem_erase.mp (mem_sdiff.mp hj).1).1.symm
    have hne (j) (hj : j ∈ U) (hi : (H i ∩ H j).Nonempty) : g i ≠ g j := by
      obtain ⟨x,hx⟩ := hi
      obtain ⟨hix,hjx⟩ := mem_inter.mp hx
      have hh := hp.valid _ hj x hjx
      simp only [State.take,ite_eq_left hix] at hh
      rw [hg j hj,show g i = f s from ite_eq_left rfl]
      exact (mem_erase.mp hh).1.symm
    rw [h₁]
    refine ⟨g,⟨?_,?_,?_⟩,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp [g,ht.listed]
      · rw [hg _ hj]
        exact hp.row _ hj
    · intro j hj x hx
      rcases mem_insert.mp hj with rfl|hj
      · simpa [g] using ht.atEnd s _ hx
      · rw [hg _ hj]
        exact take_sub P H i f s x (hp.valid _ hj _ hx)
    · intro j hj l hl hn he
      rcases mem_insert.mp hj with rfl|hj <;> rcases mem_insert.mp hl with rfl|hl
      · exact (hn rfl).elim
      · exact hne _ hl he
      · exact (hne _ hj (by rwa [inter_comm])).symm
      · rw [hg j hj,hg l hl]
        exact hp.proper _ hj _ hl hn he
    · rw [← hd]
      funext x
      have he : used H (insert i U) g x =
          if x ∈ H i then insert (f s) (used H U p x) else used H U p x := by
        have hh : used H U g x = used H U p x :=
          image_congr fun j hj => hg j (mem_filter.mp hj).1
        rw [← hh]
        by_cases hx : x ∈ H i <;> simp [used,filter_insert,hx,show g i = f s from ite_eq_left rfl]
      change P.D s x \ used H (insert i U) g x = (P.take H i f).D s x \ used H U p x
      rw [he]
      ext v
      by_cases hx : x ∈ H i <;> simp [State.take,hx,and_assoc,and_left_comm]

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem missing_column (P : State I V C) (s a) :
    (column (P.D s) a)ᶜ.card ≤ weight P a := by
  rw [← univ_inter (column (P.D s) a)ᶜ,← filter_mem_eq_inter,card_filter]
  apply sum_le_sum
  intro x _
  cases s <;> simp only [mem_compl,mem_column,fee] <;> split_ifs <;> omega

omit [Fintype I] in
theorem Reach.extract_sparse (h : Reach H W P Q) (s : Bool) (d : C)
    (hh : ∀ i, (H i).card = 2)
    (hv : ∀ v, load Q v ≤ k) (hc : ∀ a, weight Q a ≤ k+12) (hk : 12 ≤ k) :
    ∃ p : I → C, Legal H (P.D s) (W s) (P.keep \ Q.keep) p ∧
      rest H (P.D s) (P.keep \ Q.keep) p = Q.D s ∧
      (∀ x, degree H (P.keep \ Q.keep) x ≤ k) ∧
      ∀ a, (uses (P.keep \ Q.keep) p a).card ≤ k := by
  obtain ⟨p,hp,he⟩ := h.extract s d
  refine ⟨p,hp,he,?_,?_⟩
  · intro x
    rw [← used_degree H _ _ _ _ hp]
    refine le_trans (card_le_card ?_) ((missing Q s x).trans (hv x))
    rw [← he]
    exact fun _ ha => mem_compl.mpr fun hr => (mem_sdiff.mp hr).2 ha
  · intro a
    have hg := column_split H _ _ _ _ hh hp a
    rw [he] at hg
    have hm := (missing_column Q s a).trans (hc a)
    rw [card_compl] at hm
    have := card_le_univ (column (P.D s) a)
    omega

end
end ListEFL.Weave
end WeaveExtract

section WeaveAgreement
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] in
theorem charge (P : State I V C) (x a) : fee P x a ≤
    (if a ∈ P.D true x then 0 else 13) + (if a ∈ P.D false x then 0 else 13) := by
  unfold fee
  split_ifs <;> decide

theorem absent {A : Type} [Fintype A] [DecidableEq A] (T : Finset A) :
    (∑ x, if x ∈ T then 0 else 13 : ℕ) = Tᶜ.card*13 := by
  have he (x) : (if x ∈ T then 0 else 13 : ℕ) = (if x ∈ Tᶜ then 13 else 0) := by
    by_cases hx : x ∈ T <;> simp [hx]
  simp_rw [he]
  rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul]

omit [Fintype I] [DecidableEq I] in
theorem small (hv : ∀ s v, (P.D s v)ᶜ.card ≤ m)
    (hc : ∀ s a, (column (P.D s) a)ᶜ.card ≤ n)
    (h₁ : 26*m ≤ k) (h₂ : 26*n ≤ k) (h₃ : nv*(26*m) ≤ k*k) :
    Marked P k ∧ cost P ≤ k*k := by
  have hl (v) : load P v ≤ 26*m := by
    have he := sum_le_sum (s := univ) (fun a _ => charge P v a)
    rw [sum_add_distrib,absent,absent] at he
    unfold load
    have := hv true v
    have := hv false v
    omega
  refine ⟨⟨fun v => (hl v).trans h₁,Or.inl ?_⟩,?_⟩
  · intro a
    have he := sum_le_sum (s := univ) (fun v _ => show fee P v a ≤
        (if v ∈ column (P.D true) a then 0 else 13) +
        (if v ∈ column (P.D false) a then 0 else 13) by
      simpa only [mem_column] using charge P v a)
    rw [sum_add_distrib,absent,absent] at he
    have := hc true a
    have := hc false a
    unfold weight
    omega
  · have he := sum_le_sum (s := univ) (fun v _ => hl v)
    rw [sum_const,card_univ,smul_eq_mul] at he
    exact he.trans h₃

omit [Fintype I] in
/-- Sparse synchronisation of two systems of colour demands. Both
partial colourings have the same edge domain and identical residual
demands. No colouring extension theorem is used here. -/
theorem agreement (hs : Size V w k) (h : Live H W P w)
    (hh : ∀ i, (H i).card = 2) (d : C)
    (hv : ∀ s v, (P.D s v)ᶜ.card ≤ m)
    (hc : ∀ s a, (column (P.D s) a)ᶜ.card ≤ n)
    (h₁ : 26*m ≤ k) (h₂ : 26*n ≤ k) (h₃ : nv*(26*m) ≤ k*k) :
    ∃ (S : Finset I) (p q : I → C), S ⊆ P.keep ∧
      Legal H (P.D true) (W true) S p ∧ Legal H (P.D false) (W false) S q ∧
      rest H (P.D true) S p = rest H (P.D false) S q ∧
      (∀ x, degree H S x ≤ k) ∧
      (∀ a, (uses S p a).card ≤ k) ∧ (∀ a, (uses S q a).card ≤ k) := by
  obtain ⟨hm,ht⟩ := small hv hc h₁ h₂ h₃
  obtain ⟨Q,hr,he,hl,hw,_⟩ := converge hs h hm ht
  have hk : 12 ≤ k := by have := hs.low;omega
  obtain ⟨p,hp,hep,hd,hp'⟩ := hr.extract_sparse true d hh hl hw hk
  obtain ⟨q,hq,heq,_,hq'⟩ := hr.extract_sparse false d hh hl hw hk
  exact ⟨_,p,q,sdiff_subset,hp,hq,hep.trans ((funext he).trans heq.symm),hd,hp',hq'⟩

end
end ListEFL.Weave
end WeaveAgreement
