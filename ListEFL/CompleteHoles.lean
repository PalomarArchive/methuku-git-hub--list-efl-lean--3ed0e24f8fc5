module

public import ListEFL.BipartiteExtension
public import ListEFL.RoundRobin
public import ListEFL.CompleteMatchings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section RepairBoard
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

structure Board (H : I → Finset V) (side : V → Bool) (n : ℕ) : Prop where
  pair : ∀ i, (H i).card = 2
  banks : ∀ e, (bank side e).card = n
  full : ∀ x y, x ≠ y → ∃ i, H i = {x,y}
  unique : Function.Injective H

abbrev Proper (H : I → Finset V) (S : Finset I) (f : I → C) :=
  Legal H (allNames V C) (fun _ => univ) S f

def outside (H : I → Finset V) (side : V → Bool) (E : Finset I) :=
  E.filter fun i => ¬ inside H side i

def gap (H : I → Finset V) (L : C → Finset I) (x : V) (J : Finset C) :=
  J.filter fun c => x ∉ cover H (L c)

structure Base (H : I → Finset V) (side : V → Bool) (A : Finset C)
    (W : I → Finset C) (S : Finset I) (f : I → C) (L : C → Finset I) (h : ℕ) : Prop where
  mat : ∀ c ∈ A, Matching H (L c)
  separate : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Disjoint (L a) (L b)
  within : ∀ c ∈ A, ∀ i ∈ L c, inside H side i
  fresh : ∀ c ∈ A, Disjoint (L c) S
  valid : ∀ c ∈ A, ∀ i ∈ L c, c ∈ W i
  openEnd : ∀ c ∈ A, ∀ x ∈ cover H (L c), c ∉ used H S f x
  miss : ∀ c ∈ A, (cover H (L c))ᶜ.card ≤ h
  few : ∀ x, (gap H L x A).card ≤ h

structure Extends (H : I → Finset V) (W : I → Finset C) (S : Finset I) (f : I → C)
    (E : Finset I) (g : I → C) : Prop where
  legal : Proper H E g
  sub : S ⊆ E
  agree : ∀ i ∈ S, g i = f i
  lists : ∀ i ∈ E, i ∉ S → g i ∈ W i

structure Built (H : I → Finset V) (side : V → Bool) (W : I → Finset C)
    (S : Finset I) (f : I → C) (L : C → Finset I) (J : Finset C)
    (E : Finset I) (g : I → C) (k h d : ℕ) : Prop extends Extends H W S f E g where
  extra : ∀ i ∈ E, i ∉ S → g i ∈ J
  origin : ∀ i ∈ E, i ∉ S → inside H side i → i ∈ L (g i)
  complete : ∀ c ∈ J, ∀ v, c ∈ used H E g v
  total : 2*(outside H side E).card ≤ Fintype.card V*k+4*h*J.card
  localBound : ∀ v, degree H (outside H side E) v ≤ d+k+(gap H L v J).card

structure Scale (n k h d : ℕ) : Prop where
  positive : 0 < d
  heavy : (n+n)*k+4*h*n ≤ d*d
  room : h+2*(2*h+1)+2*(d+(d+k+h+k)+(d+k+h+k)) < n

variable (hb : Board H side n)

include hb in
omit [Fintype I] [DecidableEq I] in
theorem Board.order : nv = n+n := by
  have he := split_size side univ true
  rw [univ_inter,univ_inter,hb.banks,hb.banks,card_univ] at he
  exact he.symm

section
omit [Fintype I] [Fintype V]
omit [DecidableEq I] in
theorem inside_pair (hi : H i = {x,y}) : inside H side i ↔ side x = side y := by
  simp only [inside,hi,mem_insert,mem_singleton]
  grind

omit [DecidableEq I] in
omit [DecidableEq V] in
theorem mem_outside : i ∈ outside H side E ↔ i ∈ E ∧ ¬ inside H side i := mem_filter

omit [DecidableEq V] in
theorem outside_union :
    outside H side (E ∪ N) = outside H side E ∪ outside H side N := filter_union _ _ _

omit [DecidableEq I] in
omit [Fintype C] in
theorem used_cover : x ∈ cover H (uses S f c) ↔ c ∈ used H S f x := by
  simp only [mem_cover,uses,mem_filter,mem_used]
  grind

omit [DecidableEq I] in
theorem Proper.matching (hf : Proper H S f) (c : C) : Matching H (uses S f c) := by
  intro i hi j hj v hv hv'
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  by_contra he
  exact hf.proper i hi j hj he ⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩ (hi'.trans hj'.symm)
end

end
end ListEFL.Repair
end RepairBoard

section RepairBound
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
variable (hb : Board H side n) (hl : Base H side A W S f L h) (hw : Few H W k)
    (hA : A.card ≤ n) (hs : Scale n k h d)
    (hp : Built H side W S f L J E g k h d)

def ready (H : I → Finset V) (side : V → Bool) (W : I → Finset C) (E : Finset I) (c : C) :=
  (outside H side Eᶜ).filter fun i => c ∈ W i

def heavy (H : I → Finset V) (side : V → Bool) (E : Finset I) (d : ℕ) :=
  univ.filter fun v => d ≤ degree H (outside H side E) v

def need (H : I → Finset V) (S : Finset I) (f : I → C) (L : C → Finset I) (c : C) :=
  (cover H (uses S f c ∪ L c))ᶜ

omit [Fintype V] [Fintype C] in
omit [DecidableEq V] in
theorem mem_ready : i ∈ ready H side W E c ↔ i ∉ E ∧ ¬ inside H side i ∧ c ∈ W i := by
  simp only [ready,mem_filter,mem_outside,mem_compl,and_assoc]

include hb hw in
theorem denied_bound (hd : degree H (outside H side E) x ≤ m) :
    (denied H side (ready H side W E c) x).card ≤ m+k := by
  let D := ((outside H side E).filter fun i => x ∈ H i) ∪
    (univ.filter fun i => x ∈ H i ∧ c ∉ W i)
  have he : D.card ≤ m+k := (card_union_le _ _).trans (Nat.add_le_add hd (hw.2 x c))
  let Y := D.biUnion fun i => (H i).erase x
  have hy : Y.card ≤ D.card := by
    refine card_biUnion_le.trans ?_
    have hh := sum_le_sum (s := D) (fun i hi => show ((H i).erase x).card ≤ 1 by
      have hx : x ∈ H i := (mem_union.mp hi).elim
        (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2.1)
      rw [card_erase_of_mem hx,hb.pair])
    simpa using hh
  refine le_trans (card_le_card ?_) (hy.trans he)
  intro y hv
  obtain ⟨hne,hn⟩ := (mem_filter.mp hv).2
  have hxy : x ≠ y := fun h => hne (congrArg _ h)
  obtain ⟨i,hi⟩ := hb.full x y hxy
  have hx : x ∈ H i := by simp [hi]
  have ho : ¬ inside H side i := mt (inside_pair hi).mp hne
  refine mem_biUnion.mpr ⟨i,?_,mem_erase.mpr ⟨hxy.symm,by simp [hi]⟩⟩
  by_cases ht : i ∈ E
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_outside.mpr ⟨ht,ho⟩,hx⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hx,
      fun h => hn ⟨i,mem_ready.mpr ⟨ht,ho,h⟩,hi⟩⟩)

include hb in
omit [Fintype I] [DecidableEq I] in
theorem heavy_card (ht : 2*(outside H side E).card ≤ d*d) (hd : 0 < d) :
    (heavy H side E d).card ≤ d := by
  let R := outside H side E
  let Z := heavy H side E d
  have hh := sum_le_sum (s := Z) fun v hv => show d ≤ degree H R v from (mem_filter.mp hv).2
  rw [sum_const,smul_eq_mul] at hh
  have hh' := sum_le_sum_of_subset (f := degree H R) (subset_univ Z)
  rw [remaining_size H R hb.pair] at hh'
  exact Nat.le_of_mul_le_mul_right ((hh.trans hh').trans ht) hd

include hp hl in
omit [Fintype I] [DecidableEq I] in
theorem Built.degree (hj : J ⊆ A) (x : V) :
    Reserve.degree H (outside H side E) x ≤ d+k+h := by
  have he : gap H L x J ⊆ gap H L x A := filter_subset_filter _ hj
  exact (hp.localBound x).trans (Nat.add_le_add_left ((card_le_card he).trans (hl.few x)) _)

include hb hp hl hw hs hA in
theorem Built.supplies (hj : J ⊆ A) (hc : c ∈ A) :
    Supplies H side (L c) (ready H side W E c) (heavy H side E d) n h (d+k+h+k) := by
  have ht := hp.total.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left (4*h) ((card_le_card hj).trans hA)) _)
  rw [hb.order] at ht
  have he := heavy_card hb (ht.trans hs.heavy) hs.positive
  exact ⟨hb.pair,hb.banks,hl.within c hc,hl.mat c hc,hl.miss c hc,
    fun x => denied_bound hb hw (hp.degree hl hj x),by have := hs.room;omega⟩

end
end ListEFL.Repair
end RepairBound

section RepairVacancies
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
variable (hb : Board H side n) (hl : Base H side A W S f L h) (hw : Few H W k)
    (hA : A.card ≤ n) (hs : Scale n k h d)
    (hp : Built H side W S f L J E g k h d)

section
omit [Fintype I]
include hp
omit [DecidableEq I] in
theorem Built.used_before (hn : c ∉ J) : c ∈ used H E g x ↔ c ∈ used H S f x := by
  simp only [mem_used]
  constructor
  · rintro ⟨i,hi,hx,he⟩
    have hh : i ∈ S := by by_contra h;exact hn (he ▸ hp.extra _ hi h)
    exact ⟨i,hh,hx,(hp.agree _ hh).symm.trans he⟩
  · rintro ⟨i,hi,hx,he⟩
    exact ⟨i,hp.sub hi,hx,(hp.agree _ hi).trans he⟩

omit [DecidableEq I] in
theorem Built.start : Proper H S f := by
  refine ⟨fun _ _ => mem_univ _,fun _ _ _ _ => mem_univ _,?_⟩
  intro i hi j hj he h
  rw [← hp.agree i hi,← hp.agree j hj]
  exact hp.legal.proper _ (hp.sub hi) _ (hp.sub hj) he h

include hl
omit [DecidableEq I] in
theorem Built.clear (hj : J ⊆ A) (hc : c ∈ A) (hn : c ∉ J) :
    Disjoint (L c) E := by
  refine disjoint_left.mpr ?_
  intro i hi he
  have hf := disjoint_left.mp (hl.fresh c hc) hi
  have hg := hp.extra _ he hf
  have hne : c ≠ g i := by rintro rfl;contradiction
  exact disjoint_left.mp (hl.separate c hc _ (hj hg) hne) hi
    (hp.origin _ he hf (hl.within c hc _ hi))

include hb in
theorem Built.even (hc : c ∈ A) : (need H S f L c).card%2 = 0 := by
  have hh : Matching H (uses S f c ∪ L c) := by
    apply (Proper.matching hp.start c).join (hl.mat c hc)
    exact disjoint_left.mpr fun v hv hv' => hl.openEnd c hc v hv' (used_cover.mp hv)
  rw [need,card_compl,hb.order,hh.size hb.pair]
  omega
end

section
omit [Fintype I] [Fintype C]
theorem mem_need : x ∈ need H S f L c ↔ c ∉ used H S f x ∧ x ∉ cover H (L c) := by
  rw [need,mem_compl,cover_union,mem_union,used_cover,not_or]

theorem need_sub : need H S f L c ⊆ (cover H (L c))ᶜ :=
  fun _ hx => mem_compl.mpr (mem_need.mp hx).2

theorem completes (he : cover H N = need H S f L c ∪ cover H (L c))
    (hl : ∀ x ∈ cover H (L c), c ∉ used H S f x) :
    x ∈ cover H N ↔ c ∉ used H S f x := by
  rw [he,mem_union,mem_need]
  have := hl x
  tauto
end

def New (H : I → Finset V) (side : V → Bool) (S : Finset I) (f : I → C) (L : C → Finset I)
    (W : I → Finset C) (E : Finset I) (c : C) (N : Finset I) (h d : ℕ) :=
  Plan H (L c) (ready H side W E c) (need H S f L c) (heavy H side E d) N h (2*h) ∧
  cover H N = need H S f L c ∪ cover H (L c)

include hb hp hl hw hs hA in
theorem Built.obtain_new (hj : J ⊆ A) (hc : c ∈ A) :
    ∃ N, New H side S f L W E c N h d :=
  repair (hp.supplies hb hl hw hA hs hj hc) need_sub (hp.even hb hl hc)

end
end ListEFL.Repair
end RepairVacancies

section RepairCharge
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
variable (hb : Board H side n) (hl : Base H side A W S f L h) (hw : Few H W k)
    (hA : A.card ≤ n) (hs : Scale n k h d)
    (hp : Built H side W S f L J E g k h d)
variable (hn : New H side S f L W E c N h d)

include hl in
omit [Fintype I] [Fintype C] in
theorem Base.outer (hc : c ∈ A) : outside H side N ⊆ N \ L c := by
  intro i hi
  obtain ⟨hm,hd⟩ := mem_outside.mp hi
  exact mem_sdiff.mpr ⟨hm,fun hl' => hd (hl.within c hc i hl')⟩

include hn
omit [Fintype C] in
theorem New.origin (hi : i ∈ N) (ht : inside H side i) : i ∈ L c := by
  by_contra h
  exact (mem_ready.mp (hn.1.fresh (mem_sdiff.mpr ⟨hi,h⟩))).2.1 ht

include hp hl

theorem New.apart (hj : J ⊆ A) (hc : c ∈ A) (hnot : c ∉ J) : Disjoint N E := by
  apply disjoint_left.mpr
  intro i hi
  by_cases he : i ∈ L c
  · exact disjoint_left.mp (hp.clear hl hj hc hnot) he
  · exact (mem_ready.mp (hn.1.fresh (mem_sdiff.mpr ⟨hi,he⟩))).1

theorem New.legal (hc : c ∈ A) (hnot : c ∉ J) :
    Legal H (rest H (allNames V C) E g) (fun _ => univ) N (fun _ => c) := by
  refine ⟨fun _ _ => mem_univ _,?_,?_⟩
  · intro i hi v hv
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rw [hp.used_before hnot]
    exact (completes hn.2 (hl.openEnd c hc)).mp (mem_cover.mpr ⟨i,hi,hv⟩)
  · rintro i hi j hj h ⟨v,hv⟩
    exact (h (hn.1.mat _ hi _ hj _ (mem_inter.mp hv).1 (mem_inter.mp hv).2)).elim

theorem New.charge (hc : c ∈ A) (hnot : c ∉ J) (x : V) :
    degree H (outside H side (E ∪ N)) x ≤ d+k+(gap H L x (insert c J)).card := by
  rw [outside_union]
  apply (Schedule.degree_union H _ _ _).trans
  have hh := hp.localBound x
  have he := (hn.1.mat.sub (show outside H side N ⊆ N from filter_subset _ _)).degree x
  by_cases hx : x ∈ cover H (outside H side N)
  · have h' := hn.1.endpoints x (cover_sub (hl.outer hc) hx)
    rcases h' with h'|h'
    · have hg : c ∉ gap H L x J := fun h => hnot (mem_filter.mp h).1
      have hF : gap H L x (insert c J) = insert c (gap H L x J) := by
        unfold gap
        rw [filter_insert,ite_eq_left (mem_need.mp h').2]
      rw [hF,card_insert_of_notMem hg]
      omega
    · have : ¬ d ≤ degree H (outside H side E) x :=
        fun h => h' (mem_filter.mpr ⟨mem_univ _,h⟩)
      omega
  · have hz : degree H (outside H side N) x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hx (mem_cover.mpr ⟨i,mem_filter.mp hi⟩)
    have ht : gap H L x J ⊆ gap H L x (insert c J) := filter_subset_filter _ (subset_insert _ _)
    have := card_le_card ht
    omega

theorem New.count (hc : c ∈ A) (hnot : c ∉ J) :
    2*(outside H side (E ∪ N)).card ≤ nv*k+4*h*(insert c J).card := by
  rw [outside_union,card_insert_of_notMem hnot,Nat.mul_succ]
  have he := (card_le_card (hl.outer hc)).trans hn.1.gain
  have := hp.total
  have := card_union_le (outside H side E) (outside H side N)
  omega

end
end ListEFL.Repair
end RepairCharge

section RepairExtend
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
variable (hb : Board H side n) (hl : Base H side A W S f L h) (hw : Few H W k)
    (hA : A.card ≤ n) (hs : Scale n k h d)
    (hp : Built H side W S f L J E g k h d)
variable (hn : New H side S f L W E c N h d)

include hn hl in
omit [Fintype C] in
theorem New.lists (hc : c ∈ A) (hi : i ∈ N) : c ∈ W i := by
  by_cases he : i ∈ L c
  · exact hl.valid c hc i he
  · exact (mem_ready.mp (hn.1.fresh (mem_sdiff.mpr ⟨hi,he⟩))).2.2

include hn hl hp in
theorem New.extend (hj : J ⊆ A) (hc : c ∈ A) (hnot : c ∉ J) :
    ∃ q, Built H side W S f L (insert c J) (E ∪ N) q k h d := by
  obtain ⟨q,hq,hE,hN⟩ := combine hp.legal (hn.legal hl hp hc hnot)
    (hn.apart hl hp hj hc hnot).symm
  refine ⟨q,⟨hq,hp.sub.trans subset_union_left,fun i hi =>
    (hE i (hp.sub hi)).trans (hp.agree i hi),?_⟩,?_,?_,?_,
    hn.count hl hp hc hnot,hn.charge hl hp hc hnot⟩
  · intro i hi h
    rcases mem_union.mp hi with he|he
    · rw [hE i he];exact hp.lists i he h
    · rw [hN i he];exact hn.lists hl hc he
  · intro i hi h
    rcases mem_union.mp hi with he|he
    · rw [hE i he];exact mem_insert_of_mem (hp.extra i he h)
    · rw [hN i he];exact mem_insert_self _ _
  · intro i hi h ht
    rcases mem_union.mp hi with he|he
    · rw [hE i he];exact hp.origin i he h ht
    · rw [hN i he];exact hn.origin he ht
  · intro b hb' v
    have hh (a) (ha : a ∈ used H E g v) : a ∈ used H (E ∪ N) q v := by
      obtain ⟨i,hi,hv,he⟩ := (mem_used H).mp ha
      exact (mem_used H).mpr ⟨i,mem_union_left _ hi,hv,(hE i hi).trans he⟩
    rcases mem_insert.mp hb' with rfl|hh'
    · by_cases he : b ∈ used H E g v
      · exact hh b he
      rw [hp.used_before hnot] at he
      obtain ⟨i,hi,hv⟩ := mem_cover.mp ((completes hn.2 (hl.openEnd _ hc)).mpr he)
      exact (mem_used H).mpr ⟨i,mem_union_right _ hi,hv,hN _ hi⟩
    · exact hh _ (hp.complete _ hh' _)

include hb in
omit [Fintype I] [DecidableEq I] in
omit [Fintype C] in
theorem Sparse.total (hv : Sparse H S f k) : 2*S.card ≤ nv*k := by
  have ht := sum_le_sum (s := univ) fun v _ => hv.1 v
  rwa [remaining_size H S hb.pair,sum_const,card_univ,smul_eq_mul] at ht

include hb in
omit [Fintype I] [DecidableEq I] in
theorem Built.empty (hv : Sparse H S f k) (hf : Proper H S f) :
    Built H side W S f L ∅ S f k h d := by
  refine ⟨⟨hf,Subset.rfl,fun _ _ => rfl,fun _ hi h => (h hi).elim⟩,
    fun _ hi h => (h hi).elim,fun _ hi h => (h hi).elim,by simp,?_,?_⟩
  · have he := Nat.mul_le_mul_left 2 (show (outside H side S).card ≤ S.card from card_filter_le _ _)
    exact (he.trans (Sparse.total hb hv)).trans (Nat.le_add_right _ _)
  · intro v
    have ht : Reserve.degree H (outside H side S) v ≤ Reserve.degree H S v :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    exact (ht.trans (hv.1 v)).trans (by omega)

include hb hl hw hs hA in
theorem build_all (hv : Sparse H S f k) (hf : Proper H S f) (hj : J ⊆ A) :
    ∃ E g, Built H side W S f L J E g k h d := by
  induction J using Finset.induction_on with
  | empty => exact ⟨_,_,Built.empty hb hv hf⟩
  | @insert c J hnot ih =>
    obtain ⟨hc,hj⟩ := insert_subset_iff.mp hj
    obtain ⟨E,g,hp⟩ := ih hj
    obtain ⟨N,hn⟩ := hp.obtain_new hb hl hw hA hs hj hc
    obtain ⟨q,hq⟩ := hn.extend hl hp hj hc hnot
    exact ⟨_,_,hq⟩

end
end ListEFL.Repair
end RepairExtend

section RepairTests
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

def forbid (H : I → Finset V) (W : I → Finset C) (x y : V) (c : C) :=
  ∃ i, H i = {x,y} ∧ c ∉ W i

def fixed (H : I → Finset V) (S : Finset I) (x y : V) :=
  ∃ i, H i = {x,y} ∧ i ∈ S

def conflict (H : I → Finset V) (S : Finset I) (f : I → C) (W : I → Finset C) :=
  Round.clash (forbid H W) (fixed H S) (fun v c => c ∈ used H S f v)

omit [Fintype I] [Fintype V] [Fintype C] [DecidableEq I] in
theorem conflict_flip :
    conflict H S f W x y c ↔ conflict H S f W y x c := by
  unfold conflict Round.clash forbid fixed
  rw [pair_comm y x]
  exact or_congr Iff.rfl or_comm

theorem few_of_set {X Y : Type} [Fintype X] {P : X → Prop} (g : X → Y)
    (hg : Function.Injective g) {R : Finset Y} (hr : R.card ≤ m) (hp : ∀ x, P x → g x ∈ R) :
    Latin.Small P m := by
  apply le_trans _ hr
  exact card_le_card_of_injOn g (fun x hx => hp x (Latin.holds P x hx)) hg.injOn

include hb in
omit [Fintype I] [DecidableEq I] in
theorem cover_size (S : Finset I) : (cover H S).card ≤ 2*S.card := by
  apply card_biUnion_le.trans
  simp [hb.pair,Nat.mul_comm]

include hb hw in
omit [DecidableEq I] in
theorem few_forbid (x y : V) :
    Latin.Small (fun c : A => forbid H W x y c.val) (2*k) := by
  by_cases hh : ∃ i, H i = {x,y}
  · obtain ⟨i,hi⟩ := hh
    apply few_of_set Subtype.val Subtype.val_injective ((hw.1 i).trans (show k ≤ 2*k by omega))
    rintro a ⟨j,hj,hc⟩
    rw [← hb.unique (hj.trans hi.symm)]
    exact mem_compl.mpr hc
  · apply few_of_set Subtype.val Subtype.val_injective
      (show (∅ : Finset C).card ≤ 2*k by simp)
    rintro a ⟨j,hj,_⟩
    exact (hh ⟨j,hj⟩).elim

include hb hw hv hf in
omit [DecidableEq I] in
theorem limits (A : Finset C) (e : Bool) :
    Round.Limits
      (fun x y : Bank side e => fun c : A => forbid H W x.val y.val c.val)
      (fun x y : Bank side e => fixed H S x.val y.val)
      (fun x : Bank side e => fun c : A => c.val ∈ used H S f x.val) (2*k) := by
  refine ⟨fun _ _ => few_forbid hb hw _ _,?_,?_,⟨?_,?_⟩⟩
  · intro x a
    apply few_of_set Subtype.val Subtype.val_injective
      ((cover_size hb _).trans (Nat.mul_le_mul_left 2 (hw.2 x.val a.val)))
    rintro y ⟨i,hi,ha⟩
    exact mem_cover.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [hi],ha⟩,by simp [hi]⟩
  · intro x
    apply few_of_set Subtype.val Subtype.val_injective
      ((cover_size hb _).trans (Nat.mul_le_mul_left 2 (hv.1 x.val)))
    rintro y ⟨i,hi,ha⟩
    exact mem_cover.mpr ⟨i,mem_filter.mpr ⟨ha,by simp [hi]⟩,by simp [hi]⟩
  · intro x
    have hu := (used_degree H _ _ _ _ hf x.val).le.trans (hv.1 x.val)
    exact few_of_set Subtype.val Subtype.val_injective (hu.trans (by omega)) (fun _ h => h)
  · intro c
    have hu := (used_column H _ _ _ _ hb.pair hf c.val).le.trans
      (Nat.mul_le_mul_left 2 (hv.2 c.val))
    exact few_of_set Subtype.val Subtype.val_injective hu (fun _ h => mem_column.mpr h)

end
end ListEFL.Repair
end RepairTests

section RepairRoster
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

abbrev Tables (side : V → Bool) (A : Finset C) :=
  ∀ e, Round.Schedule (Bank side e) ↥A

variable (M₀ : Tables side A)

def mate (c : A) (x : V) :=
  ((M₀ (side x)).mate c ⟨x,mem_bank.mpr rfl⟩).val

omit [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem mate_bank (c : A) (v : Bank side e) :
    mate M₀ c v.val = ((M₀ e).mate c v).val := by
  obtain ⟨x,hx⟩ := v
  obtain rfl := (mem_bank.mp hx).symm
  rfl

omit [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem mate_same (c : A) (x : V) : side (mate M₀ c x) = side x :=
  mem_bank.mp ((M₀ (side x)).mate c ⟨x,mem_bank.mpr rfl⟩).property

omit [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem mate_diff (c : A) (x : V) : mate M₀ c x ≠ x :=
  fun he => (M₀ (side x)).diff c ⟨x,mem_bank.mpr rfl⟩ (Subtype.ext he)

omit [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem mate_flip (c : A) (x : V) : mate M₀ c (mate M₀ c x) = x := by
  let p : Bank side (side x) := ⟨x,mem_bank.mpr rfl⟩
  change mate M₀ c (((M₀ (side x)).mate c p).val) = x
  rw [mate_bank,Round.Schedule.flip]

omit [Fintype C] [DecidableEq C] [DecidableEq V] in
theorem mate_inj (x : V) : Function.Injective (fun c => mate M₀ c x) := by
  intro a b he
  exact (M₀ (side x)).sep ⟨x,mem_bank.mpr rfl⟩ (Subtype.ext he)

def Suitable (H : I → Finset V) (side : V → Bool) (W : I → Finset C)
    (S : Finset I) (f : I → C) (A : Finset C) (M₀ : Tables side A) (h : ℕ) :=
  ∀ e, Round.Good
    (fun x y : Bank side e => fun c : A => forbid H W x.val y.val c.val)
    (fun x y : Bank side e => fixed H S x.val y.val)
    (fun x : Bank side e => fun c : A => c.val ∈ used H S f x.val) (M₀ e) h

include hb hf hv hw in
omit [DecidableEq I] in
theorem roster (hA : n = A.card+1) (hn : n = 2*m) (hd : 10 ≤ d) (ht : n ≤ d^2) :
    ∃ M₀, Suitable H side W S f A M₀ (6*(2*k)+16*d+2) := by
  have he (e) : Fintype.card (Bank side e) = n := (Bank.card _ _).trans (hb.banks e)
  have hh (e) := Round.arrange (limits hb hf hv hw A e) (by rw [he,Fintype.card_coe,hA])
    ((he e).trans hn) hd (by rwa [he])
  choose M₀ hM using hh
  exact ⟨M₀,hM⟩

end
end ListEFL.Repair
end RepairRoster

section RepairInitial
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
variable {M₀ : Tables side A} {a' b' c' : ↥A}
    (hM : Suitable H side W S f A M₀ h)

def baseline (H : I → Finset V) (W : I → Finset C) (S : Finset I) (f : I → C)
    (M₀ : Tables side A) (c : C) :=
  univ.filter fun i => ∃ a : A, a.val = c ∧ ∃ x, H i = {x,mate M₀ a x} ∧
    ¬ conflict H S f W x (mate M₀ a x) c

section
omit [DecidableEq I] [Fintype C]
theorem start_here (hi : i ∈ baseline H W S f M₀ c'.val) :
    ∃ x, H i = {x,mate M₀ c' x} ∧ ¬ conflict H S f W x (mate M₀ c' x) c'.val := by
  obtain ⟨a,ha,h⟩ := (mem_filter.mp hi).2
  have he : a = c' := Subtype.ext ha
  rwa [he] at h

theorem start_at (hi : i ∈ baseline H W S f M₀ c'.val) (hv : v ∈ H i) :
    H i = {v,mate M₀ c' v} ∧ ¬ conflict H S f W v (mate M₀ c' v) c'.val := by
  obtain ⟨x,hx,he⟩ := start_here hi
  rw [hx] at hv
  rcases mem_insert.mp hv with rfl|hv
  · exact ⟨hx,he⟩
  · rw [mem_singleton.mp hv,mate_flip]
    exact ⟨hx.trans (pair_comm _ _),mt conflict_flip.mp he⟩

include hb in
theorem start_mat (c' : A) : Matching H (baseline H W S f M₀ c'.val) := by
  intro i hi j hj v hv hv'
  exact hb.unique ((start_at hi hv).1.trans (start_at hj hv').1.symm)

theorem start_separate (hne : a'.val ≠ b'.val) :
    Disjoint (baseline H W S f M₀ a'.val) (baseline H W S f M₀ b'.val) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨x,hx,_⟩ := start_here hi
  have he : H i = {x,mate M₀ b' x} := (start_at hj (by simp [hx])).1
  have hm : mate M₀ a' x ∈ ({x,mate M₀ b' x} : Finset V) := by rw [← he,hx];simp
  have hh := mem_singleton.mp ((mem_insert.mp hm).resolve_left (mate_diff M₀ a' x))
  exact hne (congrArg Subtype.val (mate_inj M₀ x hh))

theorem start_inside (hi : i ∈ baseline H W S f M₀ c'.val) : inside H side i := by
  obtain ⟨x,hx,_⟩ := start_here hi
  exact (inside_pair hx).mpr (mate_same _ _ _).symm

theorem start_available (hi : i ∈ baseline H W S f M₀ c'.val) :
    i ∉ S ∧ c'.val ∈ W i := by
  obtain ⟨x,hx,he⟩ := start_here hi
  rw [pair_comm] at hx
  refine ⟨fun h => he (.inl (.inr ⟨i,hx,h⟩)),?_⟩
  by_contra h
  exact he (.inl (.inl ⟨i,hx,h⟩))

theorem start_open (hv : v ∈ cover H (baseline H W S f M₀ c'.val)) : c'.val ∉ used H S f v := by
  obtain ⟨i,hi,hv⟩ := mem_cover.mp hv
  exact fun h => (start_at hi hv).2 (.inr (.inl h))

include hb in
theorem start_miss (hv : v ∉ cover H (baseline H W S f M₀ c'.val)) :
    conflict H S f W v (mate M₀ c' v) c'.val := by
  by_contra hh
  obtain ⟨i,hi⟩ := hb.full v _ (mate_diff M₀ c' v).symm
  exact hv (mem_cover.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,c',rfl,v,hi,hh⟩,by simp [hi]⟩)
end

end
end ListEFL.Repair
end RepairInitial

section RepairBase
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
variable {M₀ : Tables side A} {a' b' c' : ↥A}
    (hM : Suitable H side W S f A M₀ h)

theorem count_by {X Y : Type} [Fintype X] [DecidableEq Y] {P : X → Prop}
    (g : X → Y) (hp : Latin.Small P h) {R : Finset Y}
    (he : ∀ y ∈ R, ∃ x, P x ∧ g x = y) : R.card ≤ h := by
  let S := univ.filter P
  have hs : R ⊆ S.image g := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := he y hy
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,hxy⟩
  exact (card_le_card hs).trans (card_image_le.trans hp)

section
omit [DecidableEq I] [Fintype C]
include hb hM
theorem baseline_few (x : V) :
    (gap H (baseline H W S f M₀) x A).card ≤ h := by
  let v : Bank side (side x) := ⟨x,mem_bank.mpr rfl⟩
  apply count_by Subtype.val ((hM _).1 v)
  intro c hc
  obtain ⟨hc,hm⟩ := mem_filter.mp hc
  refine ⟨⟨c,hc⟩,?_,rfl⟩
  exact start_miss (c' := ⟨c,hc⟩) hb hm

theorem baseline_bank (a : A) (e : Bool) :
    ((cover H (baseline H W S f M₀ a.val))ᶜ ∩ bank side e).card ≤ h := by
  apply count_by Subtype.val ((hM e).2 a)
  intro x hx
  obtain ⟨hm,hx⟩ := mem_inter.mp hx
  let v : Bank side e := ⟨x,hx⟩
  refine ⟨v,?_,rfl⟩
  have hh := start_miss (v := v.val) hb (mem_compl.mp hm)
  rw [mate_bank] at hh
  exact hh

theorem baseline_base :
    Base H side A W S f (baseline H W S f M₀) (2*h) := by
  refine ⟨fun c hc => start_mat hb ⟨c,hc⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro a ha b hb hne
    exact start_separate (a' := ⟨a,ha⟩) (b' := ⟨b,hb⟩) hne
  · exact fun c hc _ hi => start_inside (c' := ⟨c,hc⟩) hi
  · exact fun c hc => disjoint_left.mpr fun _ hi => (start_available (c' := ⟨c,hc⟩) hi).1
  · exact fun c hc _ hi => (start_available (c' := ⟨c,hc⟩) hi).2
  · exact fun c hc _ hv => start_open (c' := ⟨c,hc⟩) hv
  · intro c hc
    rw [← split_size side _ true,two_mul]
    exact Nat.add_le_add (baseline_bank hb hM ⟨c,hc⟩ _) (baseline_bank hb hM ⟨c,hc⟩ _)
  · exact fun x => (baseline_few hb hM x).trans (by omega)
end

def losses (k d : ℕ) := 2*(6*(2*k)+16*d+2)

include hb hf hv hw in
theorem start_and_repair (hA : n = A.card+1) (hn : n = 2*m) (hd : 10 ≤ d)
    (ht : n ≤ d^2) (hs : Scale n k (losses k d) s) :
    ∃ L E g, Base H side A W S f L (losses k d) ∧ Built H side W S f L A E g k (losses k d) s := by
  obtain ⟨M₀,hm⟩ := roster hb hf hv hw hA hn hd ht
  have hl := baseline_base hb hm
  obtain ⟨E,g,hg⟩ := build_all hb hl hw (by omega) hs hv hf Subset.rfl
  exact ⟨_,E,g,hl,hg⟩

end
end ListEFL.Repair
end RepairBase

section RepairMore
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

variable {g' : I → C}
section
omit [Fintype I] [Fintype V]
omit [DecidableEq I] [DecidableEq C] in
theorem Extends.trans (hh : Extends H W S f E g) (hg : Extends H W E g R g') :
    Extends H W S f R g' := by
  refine ⟨hg.legal,hh.sub.trans hg.sub,
    fun i hi => (hg.agree i (hh.sub hi)).trans (hh.agree i hi),?_⟩
  intro i hi hs
  by_cases h : i ∈ E
  · rw [hg.agree i h];exact hh.lists i h hs
  · exact hg.lists i hi h

omit [DecidableEq I] [DecidableEq C] in
theorem Extends.same (W : I → Finset C) (hf : Proper H S f) : Extends H W S f S f :=
  ⟨hf,Subset.rfl,fun _ _ => rfl,fun _ hi h => (h hi).elim⟩

theorem extend_one (hg : Proper H E g) (hi : i ∉ E)
    (hc : c ∈ W i) (hu : ∀ v ∈ H i, c ∉ used H E g v) :
    ∃ p, Extends H W E g (insert i E) p ∧ p i = c := by
  have hl : Legal H (rest H (allNames V C) E g) (fun _ => univ) {i} (fun _ => c) := by
    refine ⟨fun _ _ => mem_univ _,?_,?_⟩
    · intro j hj v hv
      rw [mem_singleton.mp hj] at hv
      exact mem_sdiff.mpr ⟨mem_univ _,hu v hv⟩
    · intro j hj l hl hn
      exact (hn ((mem_singleton.mp hj).trans (mem_singleton.mp hl).symm)).elim
  obtain ⟨p,hp,hE,hp'⟩ :=
    combine hg hl (disjoint_singleton_right.mpr hi)
  rw [union_comm,singleton_union] at hp
  have he := hp' i (mem_singleton_self _)
  refine ⟨p,⟨hp,subset_insert _ _,hE,?_⟩,he⟩
  intro j hj hn
  rw [(mem_insert.mp hj).resolve_right hn,he]
  exact hc

omit [Fintype C] in
theorem more_uses (he : ∀ j ∈ E, p j = g j) (hp : p i = c) (a : C) :
    uses (insert i E) p a = if c = a then insert i (uses E g a) else uses E g a := by
  have hh : E.filter (fun j => p j = a) = E.filter (fun j => g j = a) :=
    filter_congr (fun j hj => by rw [he _ hj])
  unfold uses
  rw [filter_insert,hp,hh]
end

theorem pair_order (hxy : x ≠ y) (e : Bool) :
    (({x,y} : Finset V) ∩ bank side e).card =
      (if side x = e then 1 else 0) + (if side y = e then 1 else 0) := by
  rw [← filter_mem_eq_inter,card_filter,sum_pair hxy]
  simp [mem_bank]

end
end ListEFL.Repair
end RepairMore

section RepairMirror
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

def mass (H : I → Finset V) (side : V → Bool) (E : Finset I) (g : I → C) (c : C) (e : Bool) :=
  ∑ i ∈ uses E g c, (H i ∩ bank side e).card

structure Mirror (H : I → Finset V) (side : V → Bool) (W : I → Finset C)
    (S : Finset I) (f : I → C) (R E : Finset I) (g : I → C) (d : ℕ) : Prop
    extends Extends H W S f E g where
  total : E.card = S.card+R.card
  bound : ∀ x, degree H E x ≤ d
  names : ∀ c, (uses E g c).card = (uses S f c).card+(uses R f c).card
  equal : ∀ c e, mass H side E g c e = mass H side S f c e + mass H side R f c (!e)

include hf hv in
omit [Fintype I] [DecidableEq I] in
theorem Mirror.empty (hd : k ≤ d) : Mirror H side W S f ∅ S f d := by
  refine ⟨Extends.same W hf,by simp,fun x => (hv.1 x).trans hd,?_,?_⟩
  · simp [uses]
  · simp [mass,uses]

section
omit [Fintype I] [Fintype C]
theorem mass_step (hi : i ∉ E) (he : ∀ j ∈ E, p j = g j) (hp : p i = c) (a : C) (e : Bool) :
    mass H side (insert i E) p a e = (if c = a then (H i ∩ bank side e).card else 0) +
      mass H side E g a e := by
  unfold mass
  rw [more_uses he hp]
  split
  · rw [sum_insert (show i ∉ uses E g a from fun hh => hi (mem_filter.mp hh).1)]
  · simp

theorem use_step (hi : i ∉ E) (he : ∀ j ∈ E, p j = g j) (hp : p i = c) (a : C) :
    (uses (insert i E) p a).card = (if c = a then 1 else 0) + (uses E g a).card := by
  rw [more_uses he hp]
  split
  · rw [card_insert_of_notMem (show i ∉ uses E g a from fun hh => hi (mem_filter.mp hh).1),Nat.add_comm]
  · simp
end

variable (hm : Mirror H side W S f R E g d)
include hm

omit [Fintype I] in
theorem Mirror.step (hj : j ∉ E) (hi : i ∉ R) (hc : f i ∈ W j)
    (hu : ∀ v ∈ H j, f i ∉ used H E g v ∧ degree H E v < d)
    (hp : ∀ e, (H j ∩ bank side e).card = (H i ∩ bank side (!e)).card) :
    ∃ q, Mirror H side W S f (insert i R) (insert j E) q d := by
  obtain ⟨q,hq,hq'⟩ := extend_one hm.legal hj hc (fun v hv => (hu v hv).1)
  refine ⟨q,hm.toExtends.trans hq,?_,?_,?_,?_⟩
  · rw [card_insert_of_notMem hj,card_insert_of_notMem hi,hm.total,Nat.add_assoc]
  · intro x
    rw [degree_add H hj]
    split
    · rename_i hx; exact (hu _ hx).2
    · exact hm.bound _
  · intro c
    rw [use_step hj hq.agree hq',use_step hi (fun _ _ => rfl) rfl,hm.names]
    omega
  · intro c e
    rw [mass_step hj hq.agree hq',mass_step hi (fun _ _ => rfl) rfl,hm.equal,hp]
    omega

end
end ListEFL.Repair
end RepairMirror
