module

public import ListEFL.DesignConclusion
public import ListEFL.CompleteHoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section RepairAvailable
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}
variable (hb : Board H side n) (hf : Proper H S f) (hv : Sparse H S f k) (hw : Few H W k)
variable (hm : Mirror H side W S f R E g d) (hr : R ⊆ S)
    (hd : 0 < d) (hl : 2*((n+n)*k) ≤ d*d) (hn : d+4*k+(2*(d+k)+1) < n)

def saturated (H : I → Finset V) (E : Finset I) (g : I → C) (d : ℕ) (c : C) :=
  (univ.filter fun v => d ≤ degree H E v) ∪ column (used H E g) c

def excluded (H : I → Finset V) (E : Finset I) (W : I → Finset C) (c : C) (x : V) :=
  insert x (cover H ((E.filter fun i => x ∈ H i) ∪ (univ.filter fun i => x ∈ H i ∧ c ∉ W i)))

include hb hv hm hr hd hl in
omit [Fintype I] [DecidableEq I] in
theorem Mirror.saturated (c : C) :
    (Repair.saturated H E g d c).card ≤ d+4*k := by
  have ht := Sparse.total hb hv
  rw [hb.order] at ht
  have hz : 2*E.card ≤ d*d := by have := hm.total;have := card_le_card hr;omega
  have hh : (univ.filter fun v => d ≤ degree H E v).card ≤ d := by
    let A := univ.filter fun v => d ≤ degree H E v
    have ha := sum_le_sum (s := A) fun v h => show d ≤ degree H E v from (mem_filter.mp h).2
    rw [sum_const,smul_eq_mul] at ha
    have hh := sum_le_sum_of_subset (f := degree H E) (subset_univ A)
    rw [remaining_size H E hb.pair] at hh
    exact Nat.le_of_mul_le_mul_right ((ha.trans hh).trans hz) hd
  refine (card_union_le _ _).trans (Nat.add_le_add hh ?_)
  rw [used_column H _ _ _ _ hb.pair hm.legal,hm.names]
  have he : uses R f c ⊆ uses S f c := filter_subset_filter _ hr
  have := card_le_card he
  have := hv.2 c
  omega

include hb hm hw in
theorem Mirror.excluded (x : V) (c : C) : (Repair.excluded H E W c x).card ≤ 2*(d+k)+1 := by
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((cover_size hb _).trans
    (Nat.mul_le_mul_left _ ((card_union_le _ _).trans (Nat.add_le_add (hm.bound x) (hw.2 x c))))) _)

include hb hv hm hr hd hl hn hw in
theorem Mirror.offer (i : I) :
    ∃ j ∉ E, f i ∈ W j ∧ (∀ v ∈ H j, f i ∉ used H E g v ∧ degree H E v < d) ∧
      ∀ e, (H j ∩ bank side e).card = (H i ∩ bank side (!e)).card := by
  obtain ⟨a,b,hab,hi⟩ := card_eq_two.mp (hb.pair i)
  let Z := Repair.saturated H E g d (f i)
  have hz : Z.card ≤ d+4*k := hm.saturated hb hv hr hd hl _
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show Z.card < (bank side (!(side a))).card by rw [hb.banks];omega)
  let Y := Repair.excluded H E W (f i) x
  have hy : (Z ∪ Y).card < (bank side (!(side b))).card := by
    rw [hb.banks]
    exact ((card_union_le _ _).trans (Nat.add_le_add hz (hm.excluded hb hw x _))).trans_lt hn
  obtain ⟨y,hy,hy'⟩ := exists_mem_notMem_of_card_lt_card hy
  obtain ⟨hy₁,hy₂⟩ := notMem_union.mp hy'
  have hxy : x ≠ y := by rintro rfl; exact hy₂ (mem_insert_self _ _)
  obtain ⟨j,hj⟩ := hb.full _ _ hxy
  have hxj : x ∈ H j := by simp [hj]
  have hyj : y ∈ H j := by simp [hj]
  have hgood : j ∉ (E.filter fun i => x ∈ H i) ∪ (univ.filter fun t => x ∈ H t ∧ f i ∉ W t) :=
    fun h => hy₂ (mem_insert_of_mem (mem_cover.mpr ⟨j,h,hyj⟩))
  refine ⟨j,fun h => hgood (mem_union_left _ (mem_filter.mpr ⟨h,hxj⟩)),?_,?_,?_⟩
  · by_contra h
    exact hgood (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hxj,h⟩))
  · intro v hv
    have h : v ∉ Z := by rw [hj] at hv;rcases mem_insert.mp hv with rfl|h;exact hx';rwa [mem_singleton.mp h]
    simp only [Z,Repair.saturated,mem_union,mem_column,mem_filter,mem_univ,true_and,not_or,not_le] at h
    exact h.symm
  · intro e
    rw [hi,hj,pair_order hxy,pair_order hab,mem_bank.mp hx,mem_bank.mp hy]
    cases e <;> cases side a <;> cases side b <;> decide

end
end ListEFL.Repair
end RepairAvailable

section RepairBalanced
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}
variable (hb : Board H side n) (hf : Proper H S f) (hv : Sparse H S f k) (hw : Few H W k)
variable (hm : Mirror H side W S f R E g d) (hr : R ⊆ S)
    (hd : 0 < d) (hl : 2*((n+n)*k) ≤ d*d) (hn : d+4*k+(2*(d+k)+1) < n)

def EqualSides (H : I → Finset V) (side : V → Bool) (S : Finset I) (f : I → C) :=
  ∀ c, Fair side (column (used H S f) c)

include hb hv hf hw hd hl hn

theorem mirror (hk : 2*k ≤ d) (hR : R ⊆ S) : ∃ E g, Mirror H side W S f R E g d := by
  induction R using Finset.induction_on with
  | empty => exact ⟨_,_,Mirror.empty hf hv (by omega)⟩
  | @insert i R hi ih =>
    obtain ⟨_,hR⟩ := insert_subset_iff.mp hR
    obtain ⟨E,g,hm⟩ := ih hR
    obtain ⟨j,hj,hc,hu,hp⟩ := hm.offer hb hv hw hR hd hl hn i
    obtain ⟨q,hq⟩ := hm.step hj hi hc hu hp
    exact ⟨_,_,hq⟩

theorem balance (hk : 2*k ≤ d) :
    ∃ E g, Extends H W S f E g ∧ Sparse H E g d ∧ EqualSides H side E g := by
  obtain ⟨E,g,hm⟩ := mirror hb hf hv hw hd hl hn hk Subset.rfl
  refine ⟨E,g,hm.toExtends,⟨hm.bound,?_⟩,?_⟩
  · intro c
    rw [hm.names]
    have := hv.2 c
    omega
  · intro c e
    rw [column_bank hm.legal,column_bank hm.legal]
    change mass H side E g c e = mass H side E g c (!e)
    rw [hm.equal,hm.equal,Bool.not_not,Nat.add_comm]

end
end ListEFL.Repair
end RepairBalanced

section RepairStars
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}

def internal (H : I → Finset V) (side : V → Bool) (E : Finset I) :=
  E.filter fun i => inside H side i

def withinPart (H : I → Finset V) (side : V → Bool) (E : Finset I) (e : Bool) :=
  E.filter fun i => ∀ v ∈ H i, side v = e

variable (hb : Board H side n)
section
omit [Fintype I] [DecidableEq I]
include hb
theorem Board.neighbour (hi : x ∈ H i) : ∃ y, x ≠ y ∧ H i = {x,y} := by
  obtain ⟨u,v,h,h'⟩ := card_eq_two.mp (hb.pair i)
  rw [h'] at hi
  rcases mem_insert.mp hi with rfl|he
  · exact ⟨_,h,h'⟩
  · exact ⟨u,by rw [mem_singleton.mp he]; exact h.symm,h'.trans (by rw [mem_singleton.mp he]; exact pair_comm _ _)⟩

theorem Board.at_most (hx : ∀ i ∈ S, x ∈ H i)
    (hy : ∀ i ∈ S, ∀ y ∈ H i, y ≠ x → y ∈ U) : S.card ≤ U.card := by
  have ht (i : S) : ∃ y, x ≠ y ∧ H i.val = {x,y} := hb.neighbour (hx _ i.property)
  choose f hf using ht
  have h₁ : univ.image f ⊆ U := by
    intro y h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hy _ i.property _ (by rw [(hf i).2]; simp) (hf i).1.symm
  have h₂ : Function.Injective f := by
    intro i j he
    exact Subtype.ext (hb.unique (by rw [(hf i).2,(hf j).2,he]))
  have h₃ := card_le_card h₁
  rwa [card_image_of_injective _ h₂,card_univ,Fintype.card_coe] at h₃

theorem Board.internal_bound (x : V) : degree H (internal H side E) x ≤ n-1 := by
  have hh : ((bank side (side x)).erase x).card = n-1 := by
    rw [card_erase_of_mem (mem_bank.mpr rfl),hb.banks]
  rw [← hh]
  apply hb.at_most (fun i hi => (mem_filter.mp hi).2)
  intro i hi y hy h
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  exact mem_erase.mpr ⟨h,mem_bank.mpr ((mem_filter.mp hi).2 y hy x hx)⟩
end

include hb in
theorem Board.regular (x : V) : deg H x = nv-1 := by
  have hh : (univ.erase x).card = nv-1 := by simp
  rw [← hh]
  apply Nat.le_antisymm
  · exact hb.at_most (fun _ hi => (mem_filter.mp hi).2) (fun _ _ _ _ h => mem_erase.mpr ⟨h,mem_univ _⟩)
  let U := univ.erase x
  have he (y : U) := hb.full x y.val (mem_erase.mp y.property).1.symm
  choose f hf using he
  have hi : Function.Injective f := by
    intro y z h
    have hy := hf y
    rw [h,hf] at hy
    have hz : y.val ∈ ({x,z.val} : Finset V) := by rw [hy];simp
    exact Subtype.ext (mem_singleton.mp ((mem_insert.mp hz).resolve_left (mem_erase.mp y.property).1))
  have hu : univ.image f ⊆ univ.filter fun i => x ∈ H i := by
    intro i h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    simp [hf]
  have hh' := card_le_card hu
  rwa [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at hh'

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem degree_parts (side : V → Bool) (x : V) (E : Finset I) :
    degree H (internal H side E) x + degree H (outside H side E) x = degree H E x := by
  simp only [degree,internal,outside,filter_filter,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : inside H side i <;> simp [hi]

end
end ListEFL.Repair
end RepairStars

section RepairHoles
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}

variable (hb : Board H side n)
omit [Fintype I] [DecidableEq I] in
theorem sum_edges (side : V → Bool) (e : Bool) (H : I → Finset V) (E : Finset I) :
    ∑ i ∈ E, (H i ∩ bank side e).card = ∑ v ∈ bank side e, degree H E v := by
  simp only [inter_comm (H _),← filter_mem_eq_inter,degree,card_filter]
  rw [sum_comm]

omit [Fintype I] [DecidableEq I] in
theorem total_mass (side : V → Bool) (e : Bool) (H : I → Finset V) (E : Finset I) (g : I → C) :
    ∑ c, mass H side E g c e = ∑ i ∈ E, (H i ∩ bank side e).card := by
  unfold mass uses
  simp only [sum_filter]
  rw [sum_comm]
  simp

include hb in
theorem blank_sums (hg : Proper H E g) (he : EqualSides H side E g) (e : Bool) :
    ∑ i ∈ Eᶜ, (H i ∩ bank side e).card = ∑ i ∈ Eᶜ, (H i ∩ bank side (!e)).card := by
  have ht (s : Bool) : (∑ c, mass H side E g c s) + (∑ i ∈ Eᶜ, (H i ∩ bank side s).card)
      = n*(nv-1) := by
    rw [total_mass,sum_add_sum_compl,sum_edges]
    change ∑ v ∈ bank side s, deg H v = _
    simp only [hb.regular,sum_const,smul_eq_mul,hb.banks]
  have hh : ∑ c, mass H side E g c e = ∑ c, mass H side E g c (!e) := by
    refine sum_congr rfl ?_
    intro c _
    have hx := he c e
    rw [column_bank hg,column_bank hg] at hx
    exact hx
  have := ht e
  have := ht (!e)
  omega

include hb in
omit [Fintype I] [DecidableEq I] in
theorem sum_parts (e : Bool) (R : Finset I) :
    ∑ i ∈ R, (H i ∩ bank side e).card =
      2*(withinPart H side R e).card + (outside H side R).card := by
  simp only [withinPart,outside,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  obtain ⟨x,y,hxy,hi⟩ := card_eq_two.mp (hb.pair i)
  simp only [inside_pair hi,hi,pair_order hxy,forall_mem_insert,mem_singleton,forall_eq]
  cases e <;> cases side x <;> cases side y <;> decide

include hb in
theorem blanks (hg : Proper H E g) (he : EqualSides H side E g) :
    (withinPart H side Eᶜ true).card = (withinPart H side Eᶜ false).card := by
  have ht := blank_sums hb hg he true
  rw [sum_parts hb,sum_parts hb] at ht
  simp only [Bool.not_true] at ht
  omega

end
end ListEFL.Repair
end RepairHoles

section RepairInterior
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}

def second (E : Finset I) (g : I → C) (A : Finset C) := E.filter fun i => g i ∉ A

structure Interior (H : I → Finset V) (side : V → Bool) (A : Finset C)
    (E : Finset I) (g : I → C) (w d : ℕ) : Prop where
  legal : Proper H E g
  full : ∀ x, A ⊆ used H E g x
  equal : EqualSides H side E g
  across : ∀ x, degree H (outside H side E) x ≤ w
  quota : ∀ c ∉ A, (uses E g c).card ≤ d+1

variable (hb : Board H side n) (hA : n = A.card+1)
    (hi : Interior H side A E g w d)

section
omit [Fintype I]
include hb
omit [DecidableEq I] in
theorem Board.fair_all : Fair side univ := by
  intro e
  rw [univ_inter,univ_inter,hb.banks,hb.banks]

include hA hi
omit [DecidableEq I] in
theorem Interior.bound (x : V) : (used H E g x \ A).card ≤ w := by
  rw [card_sdiff_of_subset (hi.full x),used_degree H _ _ _ _ hi.legal]
  have := degree_parts (H := H) side x E
  have := hb.internal_bound (E := E) x
  have := hi.across x
  omega

omit [DecidableEq I] in
theorem Interior.degree (x : V) : Reserve.degree H (second E g A) x ≤ w := by
  have hq : used H (second E g A) g x = used H E g x \ A := by
    ext c
    simp only [mem_used,second,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨i,⟨ht,hn⟩,hv,rfl⟩
      exact ⟨⟨i,ht,hv,rfl⟩,hn⟩
    · rintro ⟨⟨i,ht,hv,rfl⟩,hn⟩
      exact ⟨i,⟨ht,hn⟩,hv,rfl⟩
  have hs : second E g A ⊆ E := filter_subset _ _
  have he : Proper H (second E g A) g := ⟨fun _ _ => mem_univ _,fun _ _ _ _ => mem_univ _,
    fun i h j h' => hi.legal.proper i (hs h) j (hs h')⟩
  rw [← used_degree H _ _ _ _ he,hq]
  exact hi.bound hb hA x

omit [DecidableEq I] in
theorem Interior.high (hd : 0 < d) (hq : n*w ≤ d*d) :
    (univ.filter fun c => d ≤ (uses (second E g A) g c).card).card ≤ d := by
  have hh := sum_le_sum (s := univ) fun x _ => hi.degree hb hA x
  rw [remaining_size H _ hb.pair,sum_const,card_univ,smul_eq_mul,hb.order,add_mul] at hh
  exact full_bound _ _ hd (by omega)
end

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem second_uses (hc : c ∉ A) : uses (second E g A) g c = uses E g c := by
  ext i
  simp only [uses,second,mem_filter]
  grind

include hb in
omit [Fintype I] in
theorem interior_start (hp : Built H side W S f L A E g k h s)
    (hl : Base H side A W S f L h) (hv : Sparse H S f k) (he : EqualSides H side S f)
    (hk : k ≤ d) :
    Interior H side A E g (s+k+h) d := by
  refine ⟨hp.legal,fun x c hc => hp.complete _ hc _,?_,hp.degree hl Subset.rfl,?_⟩
  · intro c
    by_cases hc : c ∈ A
    · rw [show column (used H E g) c = univ by ext v; simp [hp.complete _ hc v]]
      exact hb.fair_all
    · have hh : column (used H E g) c = column (used H S f) c := by
        ext v; rw [mem_column,mem_column,hp.used_before hc]
      rw [hh]
      exact he _
  · intro c hc
    have hh : uses E g c ⊆ uses S f c := by
      intro i h
      obtain ⟨hi,hg⟩ := mem_filter.mp h
      have ht : i ∈ S := by by_contra hn;exact hc (hg ▸ hp.extra i hi hn)
      exact mem_filter.mpr ⟨ht,(hp.agree i ht).symm.trans hg⟩
    exact (card_le_card hh).trans ((hv.2 _).trans (by omega))

end
end ListEFL.Repair
end RepairInterior

section RepairColours
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}
variable (hb : Board H side n) (hA : n = A.card+1)
    (hi : Interior H side A E g w d) (hw : Few H W k)
    (hd : 0 < d) (hq : n*w ≤ d*d) (hc : Aᶜ.card = n) (hn : d+(2*w+k)+(2*w+k) < n)

def blockedNames (H : I → Finset V) (W : I → Finset C) (E : Finset I)
    (g : I → C) (A : Finset C) (i : I) :=
  ((H i).biUnion fun v => used H E g v \ A) ∪ (W i)ᶜ

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem available_name (hc : c ∉ A) (hx : c ∉ blockedNames H W E g A i) :
    c ∈ W i ∧ ∀ v ∈ H i, c ∉ used H E g v := by
  obtain ⟨hh,hw⟩ := notMem_union.mp hx
  exact ⟨not_not.mp (fun h => hw (mem_compl.mpr h)),fun v hv hu =>
    hh (mem_biUnion.mpr ⟨v,hv,mem_sdiff.mpr ⟨hu,hc⟩⟩)⟩

include hb hA hi hw
omit [DecidableEq I] in
theorem Interior.blocked (i : I) : (blockedNames H W E g A i).card ≤ 2*w+k := by
  refine (card_union_le _ _).trans (Nat.add_le_add (card_biUnion_le.trans ?_) (hw.1 i))
  have he := sum_le_sum (s := H i) fun v _ => hi.bound hb hA v
  rwa [sum_const,hb.pair,smul_eq_mul] at he

include hd hq hc hn in
omit [DecidableEq I] in
theorem Interior.choose (i j : I) :
    ∃ c ∉ A, (uses E g c).card < d ∧
      (c ∈ W i ∧ ∀ v ∈ H i, c ∉ used H E g v) ∧
      (c ∈ W j ∧ ∀ v ∈ H j, c ∉ used H E g v) := by
  let Z := univ.filter fun c => d ≤ (uses (second E g A) g c).card
  let B := blockedNames H W E g A
  have hh : (Z ∪ B i ∪ B j).card < Aᶜ.card := by
    rw [hc]
    exact ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (hi.high hb hA hd hq) (hi.blocked hb hA hw i)))
      (hi.blocked hb hA hw j))).trans_lt hn
  obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card hh
  have ha := mem_compl.mp hc
  obtain ⟨ht,hj⟩ := notMem_union.mp hc'
  obtain ⟨hz,hi'⟩ := notMem_union.mp ht
  refine ⟨c,ha,?_,available_name ha hi',available_name ha hj⟩
  rw [← second_uses ha]
  exact lt_of_not_ge fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩)

end
end ListEFL.Repair
end RepairColours

section RepairPair
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}
variable (hb : Board H side n) (hA : n = A.card+1)
    (hi : Interior H side A E g w d) (hw : Few H W k)
    (hd : 0 < d) (hq : n*w ≤ d*d) (hc : Aᶜ.card = n) (hn : d+(2*w+k)+(2*w+k) < n)

section
omit [Fintype I] [DecidableEq I] in
theorem within_inside (h : i ∈ withinPart H side S e) : inside H side i :=
  fun x hx y hy => ((mem_filter.mp h).2 x hx).trans ((mem_filter.mp h).2 y hy).symm

omit [Fintype I] [Fintype V]
omit [DecidableEq V] in
theorem internal_add (hi : inside H side i) :
    outside H side (insert i E) = outside H side E := by
  unfold outside;rw [filter_insert,ite_eq_right (not_not.mpr hi)]

omit [DecidableEq I] in
theorem used_grows (h : Extends H W E g S f) (x : V) : used H E g x ⊆ used H S f x := by
  intro c hc
  obtain ⟨j,hj,hv,he⟩ := (mem_used H).mp hc
  exact (mem_used H).mpr ⟨j,h.sub hj,hv,(h.agree j hj).trans he⟩

theorem add_pair (hg : Proper H E g) (h : i ∉ E) (h' : j ∉ E) (hne : i ≠ j)
    (ha : c ∈ W i ∧ ∀ v ∈ H i, c ∉ used H E g v)
    (hb : c ∈ W j ∧ ∀ v ∈ H j, c ∉ used H E g v)
    (he : Disjoint (H i) (H j)) :
    ∃ p q, Extends H W E g (insert i E) p ∧ Extends H W (insert i E) p (insert j (insert i E)) q ∧
      p i = c ∧ q j = c := by
  obtain ⟨p,hp,hp'⟩ := extend_one hg h ha.1 ha.2
  have hu (v) (hv : v ∈ H j) : c ∉ used H (insert i E) p v := by
    intro hh
    obtain ⟨o,ho,hv',hoc⟩ := (mem_used H).mp hh
    rcases mem_insert.mp ho with rfl|ho'
    · exact disjoint_left.mp he hv' hv
    · exact hb.2 v hv ((mem_used H).mpr ⟨o,ho',hv',(hp.agree o ho').symm.trans hoc⟩)
  obtain ⟨q,hq,hq'⟩ := extend_one hp.legal (show j ∉ insert i E by simp [hne.symm,h']) hb.1 hu
  exact ⟨p,q,hp,hq,hp',hq'⟩
end

include hb in
omit [Fintype I] [DecidableEq I] in
theorem within_size (h : i ∈ withinPart H side S e) (b : Bool) :
    (H i ∩ bank side b).card = if e = b then 2 else 0 := by
  split
  · rename_i he
    have hs : H i ⊆ bank side b := fun v hv => mem_bank.mpr (((mem_filter.mp h).2 v hv).trans he)
    rw [inter_eq_left.mpr hs,hb.pair]
  · rename_i he
    have hh : Disjoint (H i) (bank side b) :=
      disjoint_left.mpr fun v hv hv' => he (((mem_filter.mp h).2 v hv).symm.trans (mem_bank.mp hv'))
    rw [disjoint_iff_inter_eq_empty.mp hh,card_empty]

include hb in
omit [Fintype I] [DecidableEq I] in
theorem within_disjoint (hu : i ∈ withinPart H side S true)
    (hv : j ∈ withinPart H side S false) : i ≠ j ∧ Disjoint (H i) (H j) := by
  have hh : Disjoint (H i) (H j) := by
    refine disjoint_left.mpr ?_
    intro x hx hx'
    exact (by decide : true ≠ false) (((mem_filter.mp hu).2 x hx).symm.trans ((mem_filter.mp hv).2 x hx'))
  refine ⟨?_,hh⟩
  rintro rfl
  rw [disjoint_self] at hh
  have := hb.pair i
  simp [hh] at this

end
end ListEFL.Repair
end RepairPair

section RepairNext
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}
variable (hb : Board H side n) (hA : n = A.card+1)
    (hi : Interior H side A E g w d) (hw : Few H W k)
    (hd : 0 < d) (hq : n*w ≤ d*d) (hc : Aᶜ.card = n) (hn : d+(2*w+k)+(2*w+k) < n)

include hb hA hi hw hd hq hc hn

theorem Interior.step (hu : i ∈ withinPart H side Eᶜ true)
    (hv : j ∈ withinPart H side Eᶜ false) :
    ∃ q, Extends H W E g (insert j (insert i E)) q ∧
      Interior H side A (insert j (insert i E)) q w d := by
  obtain ⟨c,ha,hu',h₁,h₂⟩ := hi.choose hb hA hw hd hq hc hn i j
  obtain ⟨hne,he⟩ := within_disjoint hb hu hv
  have hij := mem_compl.mp (mem_filter.mp hu).1
  have hji := mem_compl.mp (mem_filter.mp hv).1
  have hj : j ∉ insert i E := by simp [hji,hne.symm]
  obtain ⟨p,q,hp,hq,hpc,hqc⟩ := add_pair hi.legal hij hji hne h₁ h₂ he
  have hh := hp.trans hq
  refine ⟨q,hh,hq.legal,fun x => (hi.full x).trans (used_grows hh x),?_,?_,?_⟩
  · intro a e
    rw [column_bank hq.legal,column_bank hq.legal]
    change mass H side (insert j (insert i E)) q a e =
      mass H side (insert j (insert i E)) q a (!e)
    have hmass : mass H side E g a e = mass H side E g a (!e) := by
      have hm := hi.equal a e
      rw [column_bank hi.legal,column_bank hi.legal] at hm
      exact hm
    simp only [mass_step hj hq.agree hqc,mass_step hij hp.agree hpc,within_size hb hu,
      within_size hb hv,hmass]
    cases e <;> by_cases h : c = a <;> simp [h]
  · intro x
    rw [internal_add (within_inside hv),internal_add (within_inside hu)]
    exact hi.across x
  · intro a h'
    rw [use_step hj hq.agree hqc,use_step hij hp.agree hpc]
    by_cases hca : c = a
    · subst a; simp; omega
    · simp [hca,hi.quota a h']

theorem Interior.finish :
    ∃ R q, Extends H W E g R q ∧ Interior H side A R q w d ∧
      ∀ i, inside H side i → i ∈ R := by
  induction E using (measure (fun E : Finset I => Eᶜ.card)).wf.induction generalizing g with
  | h E ih =>
    by_cases hall : ∀ i, inside H side i → i ∈ E
    · exact ⟨E,g,Extends.same W hi.legal,hi,hall⟩
    have hh := blanks hb hi.legal hi.equal
    have ht : (withinPart H side Eᶜ true).Nonempty := by
      push Not at hall
      obtain ⟨j,hj,hj'⟩ := hall
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (H j).card by rw [hb.pair];decide)
      have hu : j ∈ withinPart H side Eᶜ (side x) :=
        mem_filter.mpr ⟨mem_compl.mpr hj',fun y hy => hj y hy x hx⟩
      cases he : side x <;> rw [he] at hu
      · rw [← card_pos,hh]
        exact card_pos.mpr ⟨_,hu⟩
      · exact ⟨_,hu⟩
    have hv : (withinPart H side Eᶜ false).Nonempty := by rwa [← card_pos,← hh,card_pos]
    obtain ⟨i,hu⟩ := ht
    obtain ⟨j,hv⟩ := hv
    obtain ⟨q,he,hq'⟩ := hi.step hb hA hw hd hq hc hn hu hv
    have hs : (insert j (insert i E))ᶜ.card < Eᶜ.card := by
      apply card_lt_card
      refine ⟨fun a ha => mem_compl.mpr (fun h => mem_compl.mp ha (he.sub h)),?_⟩
      intro h
      exact mem_compl.mp (h (mem_filter.mp hu).1) (by simp)
    obtain ⟨R,p,hp,hp',hp''⟩ := ih _ hs hq'
    exact ⟨_,_,he.trans hp,hp',hp''⟩

end
end ListEFL.Repair
end RepairNext

section RepairStreet
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}
variable (hb : Board H side n) (hA : n = A.card+1)
    (hi : Interior H side A E g w d) (hw : Few H W k)
    (hd : 0 < d) (hq : n*w ≤ d*d) (hc : Aᶜ.card = n) (hn : d+(2*w+k)+(2*w+k) < n)
open ListEFL.Near
variable (hC : Fintype.card C = Fintype.card V - 1)
    (hall : ∀ i, inside H side i → i ∈ E)
local notation "X₀" => outside H side univ

def street (H : I → Finset V) (side : V → Bool) (i : ↥(outside H side univ)) := H i.val

def desires (H : I → Finset V) (E : Finset I) (g : I → C) (A : Finset C) (x : V) :=
  pull Aᶜ (used H E g x)ᶜ

def options (H : I → Finset V) (side : V → Bool) (W : I → Finset C) (A : Finset C)
    (i : ↥(outside H side univ)) := pull Aᶜ (W i.val)

include hb in
omit [DecidableEq I] in
theorem Board.grid : Nonempty (Grid (street H side) side n) := by
  refine grid_exists hb.banks ?_ (fun i j h => Subtype.ext (hb.unique h)) ?_
  · intro i
    obtain ⟨x,y,_,he⟩ := card_eq_two.mp (hb.pair i.val)
    exact ⟨x,y,he,mt (inside_pair he).mpr (mem_outside.mp i.property).2⟩
  · intro x y h
    obtain ⟨i,he⟩ := hb.full x y (fun he => h (congrArg _ he))
    exact ⟨⟨i,mem_outside.mpr ⟨mem_univ _,mt (inside_pair he).mp h⟩⟩,he⟩

include hall in
omit [Fintype V] in
theorem degree_street (x : V) :
    degree (street H side) (pull (X₀) Eᶜ) x = degree H Eᶜ x := by
  have hsub : Eᶜ ⊆ (X₀) :=
    fun i hi => mem_outside.mpr ⟨mem_univ _,fun h => mem_compl.mp hi (hall i h)⟩
  have he : (pull (X₀) Eᶜ).filter (fun i => x ∈ street H side i) =
      pull (X₀) (Eᶜ.filter fun i => x ∈ H i) := by
    ext i
    rw [mem_filter,pull_mem,pull_mem,mem_filter]
    rfl
  rw [degree,he,pull_eq _ _ ((filter_subset _ _).trans hsub)]
  rfl

include hb hi hall hC in
theorem degrees_right (x : V) :
    degree (street H side) (pull (X₀) Eᶜ) x = (desires H E g A x).card := by
  have hs : (used H E g x)ᶜ ⊆ Aᶜ := compl_subset_compl.mpr (hi.full _)
  rw [degree_street hall,desires,pull_eq _ _ hs,card_compl,used_degree H _ _ _ _ hi.legal]
  have hh := degree_split H E x
  rw [hb.regular] at hh
  omega

omit [Fintype I] [DecidableEq I] in
theorem desires_column (c : ↥(Aᶜ)) :
    column (desires H E g A) c = (column (used H E g) c.val)ᶜ := by
  ext v
  simp only [mem_column,mem_compl,desires,pull_mem]

include hb hi in
omit [Fintype I] [DecidableEq I] in
theorem desires_fair (c : ↥(Aᶜ)) : Fair side (column (desires H E g A) c) := by
  rw [desires_column,show (column (used H E g) c.val)ᶜ = univ \ column (used H E g) c.val by ext; simp]
  exact hb.fair_all.remove (hi.equal _) (subset_univ _)

omit [DecidableEq I] [Fintype V] in
theorem options_few (hw : Few H W k) :
    Few (street H side) (options H side W A) k := by
  constructor
  · intro i
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn))
      (hw.1 i.val)
    intro c hc
    exact mem_compl.mpr fun he => mem_compl.mp hc ((pull_mem _ _).mpr he)
  · intro x c
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn))
      (hw.2 x c.val)
    intro i hi
    obtain ⟨hx,hn⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,hx,fun he => hn ((pull_mem _ _).mpr he)⟩

end
end ListEFL.Repair
end RepairStreet

section RepairPhysical
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}
variable (hb : Board H side n) (hA : n = A.card+1)
    (hi : Interior H side A E g w d) (hw : Few H W k)
    (hd : 0 < d) (hq : n*w ≤ d*d) (hc : Aᶜ.card = n) (hn : d+(2*w+k)+(2*w+k) < n)
open ListEFL.Near
variable (hC : Fintype.card C = Fintype.card V - 1)
    (hall : ∀ i, inside H side i → i ∈ E)
local notation "X₀" => outside H side univ

include hb hi hw hC hall hA in
theorem Interior.physical :
    Physical (street H side) (pull (X₀) Eᶜ) (desires H E g A)
      (options H side W A) (2*(d+1)) (w+k) := by
  have ho := options_few (side := side) (A := A) hw
  refine ⟨degrees_right hb hi hC hall,fun c => (desires_fair hb hi c).even,?_,?_,
    fun i _ => (ho.1 i).trans (by omega),?_⟩
  · intro c
    rw [desires_column,compl_compl,used_column H _ _ _ _ hb.pair hi.legal]
    exact Nat.mul_le_mul_left 2 (hi.quota _ (mem_compl.mp c.property))
  · intro x
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
      ((hi.bound hb hA x).trans (Nat.le_add_right w k))
    intro a ha
    refine mem_sdiff.mpr ⟨?_,mem_compl.mp a.property⟩
    by_contra h
    exact mem_compl.mp ha ((pull_mem _ _).mpr (mem_compl.mpr h))
  · intro x c _
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans
      ((ho.2 x c).trans (Nat.le_add_left _ _))

include hb hi hw hC hall hA hc in
theorem Interior.cross (he : n = 2*m) (ht : crossLimit ≤ n)
    (hu : crossLimit*(2*(d+1)+2*(w+k)) ≤ n) :
    ∃ p, Legal (street H side) (desires H E g A) (options H side W A) (pull (X₀) Eᶜ) p := by
  obtain ⟨G⟩ := hb.grid
  exact G.complete (by rw [Fintype.card_coe,hc])
    (hi.physical hb hA hw hC hall) (desires_fair hb hi) he ht hu

include hall in
omit [Fintype V] in
theorem street_lift
    {p : ↥(outside H side univ) → ↥(Aᶜ)}
    (hp : Legal (street H side) (desires H E g A) (options H side W A) (pull (X₀) Eᶜ) p) :
    ∃ f, Legal H (rest H (allNames V C) E g) W Eᶜ f := by
  have he (i : I) (hi : i ∉ E) : i ∈ (X₀) :=
    mem_outside.mpr ⟨mem_univ _,fun h => hi (hall i h)⟩
  let f (i) := if h : i ∈ E then g i else (p ⟨i,he i h⟩).val
  have hf (i : I) (hi : i ∈ Eᶜ) :
      f i = (p ⟨i,he i (mem_compl.mp hi)⟩).val := dite_eq_right (mem_compl.mp hi)
  have hh (i : I) (hi : i ∈ Eᶜ) :
      (⟨i,he i (mem_compl.mp hi)⟩ : ↥(X₀)) ∈ pull (X₀) Eᶜ := (pull_mem _ _).mpr hi
  refine ⟨f,?_,?_,?_⟩
  · intro i hi
    rw [hf i hi]
    exact (pull_mem _ _).mp (hp.row _ (hh i hi))
  · intro i hi v hv
    rw [hf i hi]
    exact mem_sdiff.mpr ⟨mem_univ _,mem_compl.mp ((pull_mem _ _).mp (hp.valid _ (hh i hi) v hv))⟩
  · intro i hi j hj hn ht
    rw [hf i hi,hf j hj]
    exact fun h => hp.proper _ (hh i hi) _ (hh j hj)
      (fun he => hn (congrArg Subtype.val he)) ht (Subtype.ext h)

include hb hi hw hC hall hA hc in
theorem Interior.all (he : n = 2*m) (ht : crossLimit ≤ n)
    (hu : crossLimit*(2*(d+1)+2*(w+k)) ≤ n) :
    ∃ f, Extends H W E g univ f := by
  obtain ⟨p,hp⟩ := hi.cross hb hA hw hc hC hall he ht hu
  obtain ⟨q,hq⟩ := street_lift hall hp
  have hq' : Legal H (rest H (allNames V C) E g) (fun _ => univ) Eᶜ q :=
    ⟨fun _ _ => mem_univ _,hq.valid,hq.proper⟩
  obtain ⟨f,hf,hg,hf'⟩ := combine hi.legal hq' disjoint_compl_right
  rw [union_compl] at hf
  refine ⟨f,hf,subset_univ _,hg,?_⟩
  intro i _ hi
  rw [hf' i (mem_compl.mpr hi)]
  exact hq.row _ (mem_compl.mpr hi)

end
end ListEFL.Repair
end RepairPhysical

section RepairAssemble
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}

def loadCap (u s : ℕ) := s+u+losses u u

structure Fit (n k u s d : ℕ) : Prop where
  start : 10 ≤ u
  sparse : 2*k ≤ u
  size : n ≤ u^2
  mirror : 2*((n+n)*k) ≤ u*u
  avoid : u+4*k+(2*(u+k)+1) < n
  scale : Scale n u (losses u u) s
  quota : u ≤ d
  count : n*loadCap u s ≤ d*d
  room : d+(2*loadCap u s+k)+(2*loadCap u s+k) < n
  large : crossLimit ≤ n
  last : crossLimit*(2*(d+1)+2*(loadCap u s+k)) ≤ n

theorem assemble (hb : Board H side n) (he : n = 2*m) (hA : n = A.card+1)
    (hc : Aᶜ.card = n) (hC : nc = nv-1) (hs : Fit n k u s d)
    (hf : Proper H S f) (hv : Sparse H S f k) (hw : Few H W k) :
    ∃ q, Extends H W S f univ q := by
  have ht := hs.start
  have hk := hs.sparse
  have hu := hs.quota
  obtain ⟨R,p,hR,hr,heq⟩ := balance hb hf hv hw (by omega : 0 < u) hs.mirror hs.avoid hk
  have hw' : Few H W u := ⟨fun i => (hw.1 i).trans (by omega),
    fun x c => (hw.2 x c).trans (by omega)⟩
  obtain ⟨L,E,g,hl,hg⟩ :=
    start_and_repair hb hR.legal hr hw' hA he ht hs.size hs.scale
  have hi : Interior H side A E g (loadCap u s) d :=
    interior_start hb hg hl hr heq hu
  obtain ⟨T,q,hq,hq',hall⟩ := hi.finish hb hA hw (by omega : 0 < d) hs.count hc hs.room
  obtain ⟨p',hp'⟩ := hq'.all hb hA hw hc hC hall he hs.large hs.last
  exact ⟨_,((hR.trans hg.toExtends).trans hq).trans hp'⟩

end
end ListEFL.Repair
end RepairAssemble

section RepairSizes
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}

set_option exponentiation.threshold 1000

/-- A sufficient threshold for the sparse precolouring extension. -/
def limit : ℕ := 10^802

theorem parameters (h₁ : 10^400*u ≤ n) (h₂ : n ≤ 2*10^400*u)
    (h₃ : 2*10^400 ≤ u) (h₄ : 10^401*k ≤ u) :
    Fit n k u (10^202*u) (10^302*u) := by
  have h₅ : n ≤ u^2 := h₂.trans (by rw [sq];exact Nat.mul_le_mul_right _ h₃)
  have h₆ : losses u u ≤ 60*u := by unfold losses;omega
  have h₇ : loadCap u (10^202*u) ≤ (10^202+61)*u := by unfold loadCap;omega
  have hl : crossLimit ≤ 10^90 := by decide
  have hz := Nat.zero_le (u*u)
  refine ⟨by omega,by omega,h₅,?_,by omega,⟨by omega,?_,by omega⟩,by omega,?_,
    by omega,by omega,?_⟩
  · linarith only [Nat.mul_le_mul_right k h₂,Nat.mul_le_mul_left u h₄,Nat.zero_le (u*k)]
  · linarith only [Nat.mul_le_mul_right u h₂,Nat.mul_le_mul h₆ h₂,hz]
  · exact (Nat.mul_le_mul h₂ h₇).trans (by linarith only [hz])
  · apply (Nat.mul_le_mul_right _ hl).trans
    omega

theorem fit (ht : limit ≤ n+n) (hk : limit*k ≤ n+n) :
    ∃ u s d, Fit n k u s d := by
  let u := n/10^400
  have h₁ : 10^400*u ≤ n := Nat.mul_div_le _ _
  have h₂ : n < 10^400*(u+1) := Nat.lt_mul_div_succ _ (by decide)
  unfold limit at ht hk
  exact ⟨_,_,_,parameters h₁ (by omega) (by omega) (by omega)⟩

end
end ListEFL.Repair
end RepairSizes

section RepairComplete
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave Layer
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {T N M : Finset I} {U Z B F : Finset V} {side : V → Bool}
    {e : Bool} {j o : I} {p₁ p₂ v r : V} {h d : ℕ}
variable {A J Q : Finset C} {L : C → Finset I} {s b₀ : ℕ} {a₁ a₂ : C}

omit [DecidableEq V] in
theorem sides (hn : nv = n+n) : ∃ side : V → Bool, ∀ e, (bank side e).card = n := by
  classical
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq
    (show n ≤ (univ : Finset V).card by rw [card_univ];omega)
  let side (x : V) := decide (x ∈ S)
  have he : bank side true = S := by ext; simp [side]
  have he' : bank side false = Sᶜ := by ext; simp [side]
  refine ⟨side,?_⟩
  intro e
  cases e
  · rw [he',card_compl,hs,hn];omega
  · rwa [he]

/-- Sparse precolouring extension on simple complete graphs with a sparse
    family of forbidden colours, for sufficiently large orders divisible by four. -/
theorem extension : Layer.Extension := by
  refine ⟨limit,by unfold limit;positivity,?_⟩
  intro V I C _ _ _ _ _ _ H k he ht hk hC hpair hinj hfull
  obtain ⟨m,hm⟩ := he
  let n := 2*m
  have heq : Fintype.card V = n+n := by unfold n;omega
  obtain ⟨side,hside⟩ := sides heq
  have hb : Board H side n := ⟨hpair,hside,hfull,hinj⟩
  rw [heq] at ht hk
  obtain ⟨u,s,d,hp⟩ := fit ht hk
  have hn := hp.avoid
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show n-1 ≤ (univ : Finset C).card by rw [card_univ];omega)
  have hA : n = A.card+1 := by omega
  have hAc : Aᶜ.card = n := by rw [card_compl];omega
  intro S f W hf hv hw
  obtain ⟨q,hq⟩ := assemble hb (m := m) rfl hA hAc hC hp hf hv hw
  exact ⟨q,hq.legal,hq.agree,fun i hi => hq.lists i (mem_univ _) hi⟩

/-- The fixed-multiplicity nonnegative design input is a theorem. -/
theorem designs : ListEFL.Scale.Designs := Layer.designs extension

theorem common : CommonCompletion := Layer.common extension

theorem final_iff : BoundedCodegree ↔ FractionalCompletion :=
  bounded_iff_fractional designs

theorem reduce (hf : FractionalCompletion) : BoundedCodegree := Layer.sufficient extension hf

end
end ListEFL.Repair
end RepairComplete
