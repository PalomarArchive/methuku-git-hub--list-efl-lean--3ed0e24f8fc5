module

public import ListEFL.LatinPreparation
public import ListEFL.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section RepairDonor
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave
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
variable {A : Finset I}

def inside (H : I → Finset V) (side : V → Bool) (i : I) :=
  ∀ x ∈ H i, ∀ y ∈ H i, side x = side y

def denied (H : I → Finset V) (side : V → Bool) (A : Finset I) (x : V) :=
  univ.filter fun y => side x ≠ side y ∧ ¬ ∃ i ∈ A, H i = {x,y}

structure Supplies (H : I → Finset V) (side : V → Bool)
    (T A : Finset I) (Z : Finset V) (n h d : ℕ) : Prop where
  pair : ∀ i, (H i).card = 2
  banks : ∀ e, (bank side e).card = n
  within : ∀ i ∈ T, inside H side i
  disj : Matching H T
  few : (cover H T)ᶜ.card ≤ h
  rich : ∀ x, (denied H side A x).card ≤ d
  room : h+2*(2*h+1)+2*(Z.card+d+d) < n

omit [Fintype I] [Fintype V] in
omit [DecidableEq I] in
theorem Matching.hit (ht : Matching H T) (B : Finset V) :
    (T.filter fun i => (H i ∩ B).Nonempty).card ≤ B.card := by
  let D := T.filter fun i => (H i ∩ B).Nonempty
  have he (i : D) : ∃ x, x ∈ H i.val ∧ x ∈ B :=
    (mem_filter.mp i.property).2.imp fun _ hx => mem_inter.mp hx
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    exact ht _ (mem_filter.mp i.property).1 _ (mem_filter.mp j.property).1 _
      (hf i).1 (hij.symm ▸ (hf j).1)
  have hh : univ.image f ⊆ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hf i).2
  have h := card_le_card hh
  rwa [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at h

variable (hs : Supplies H side T A Z n h d)
include hs in
omit [Fintype I] in
theorem donor (hc : (T \ N).card ≤ 2*h+1) (x y : V) (he : side x = side y) :
    ∃ i ∈ N ∩ T, ∃ p q, H i = {p,q} ∧ p ≠ q ∧ p ∉ Z ∧ q ∉ Z ∧
      side x ≠ side q ∧ (∃ j ∈ A, H j = {x,p}) ∧ ∃ j ∈ A, H j = {y,q} := by
  let B := Z ∪ denied H side A x ∪ denied H side A y
  let R := T.filter fun i => (H i ∩ B).Nonempty
  have hb : B.card ≤ Z.card+d+d := (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left (hs.rich x) _)) (hs.rich y))
  have hr : R.card ≤ Z.card+d+d := (hs.disj.hit B).trans hb
  have h₁ := (hs.disj.sub (show T \ N ⊆ T from sdiff_subset)).size hs.pair
  have h₂ := (hs.disj.sub (show R ⊆ T from filter_subset _ _)).size hs.pair
  have hh : ((cover H T)ᶜ ∪ cover H (T \ N) ∪ cover H R).card < (bank side (!(side x))).card := by
    rw [hs.banks]
    refine (card_union_le _ _).trans_lt (lt_of_le_of_lt
      (Nat.add_le_add_right (card_union_le _ _) _) ?_)
    have := hs.few
    have := hs.room
    omega
  obtain ⟨v,hv,hv'⟩ := exists_mem_notMem_of_card_lt_card hh
  simp only [mem_union,mem_compl,not_or,not_not] at hv'
  obtain ⟨i,hi,hvi⟩ := mem_cover.mp hv'.1.1
  have hn : i ∈ N := by
    by_contra hu
    exact hv'.1.2 (mem_cover.mpr ⟨i,mem_sdiff.mpr ⟨hi,hu⟩,hvi⟩)
  have hgood (p) (hp : p ∈ H i) : p ∉ B := fun h =>
    hv'.2 (mem_cover.mpr ⟨i,mem_filter.mpr ⟨hi,⟨p,mem_inter.mpr ⟨hp,h⟩⟩⟩,hvi⟩)
  have hop (p) (hp : p ∈ H i) : side x ≠ side p := by
    rw [hs.within _ hi p hp v hvi,mem_bank.mp hv]
    cases side x <;> decide
  obtain ⟨p,q,hpq,hi'⟩ := card_eq_two.mp (hs.pair i)
  have hp : p ∈ H i := by simp [hi']
  have hq : q ∈ H i := by simp [hi']
  have hp' := hgood _ hp
  have hq' := hgood _ hq
  simp only [B,mem_union,not_or] at hp' hq'
  refine ⟨i,mem_inter.mpr ⟨hn,hi⟩,p,q,hi',hpq,hp'.1.1,hq'.1.1,hop _ hq,?_,?_⟩
  · by_contra h
    exact hp'.1.2 (mem_filter.mpr ⟨mem_univ _,hop _ hp,h⟩)
  · by_contra h
    exact hq'.2 (mem_filter.mpr ⟨mem_univ _,he ▸ hop _ hq,h⟩)

end
end ListEFL.Repair
end RepairDonor

section RepairCosts
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave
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
variable {A : Finset I}

def usable (U Z : Finset V) (v : V) := v ∈ U ∨ v ∉ Z

structure Plan (H : I → Finset V) (T A : Finset I) (U Z : Finset V)
    (N : Finset I) (k m : ℕ) : Prop where
  mat : Matching H N
  missed : (T \ N).card ≤ k
  gain : (N \ T).card ≤ m
  fresh : N \ T ⊆ A
  endpoints : ∀ v ∈ cover H (N \ T), usable U Z v

variable (hp : Plan H T A U Z N k m)
section
omit [Fintype I] [Fintype V]

theorem Plan.init (ht : Matching H T) : Plan H T A U Z T 0 0 :=
  ⟨ht,by simp,by simp,by simp,by simp [cover]⟩

include hp
theorem Plan.raise (hk : k ≤ n) (hm : m ≤ d) : Plan H T A U Z N n d :=
  ⟨hp.mat,hp.missed.trans hk,hp.gain.trans hm,hp.fresh,hp.endpoints⟩

theorem Plan.erase (i : I) : Plan H T A U Z (N.erase i) (k+1) m := by
  have he : N.erase i \ T ⊆ N \ T := sdiff_subset_sdiff (erase_subset _ _) Subset.rfl
  refine ⟨hp.mat.sub (erase_subset _ _),?_,(card_le_card he).trans hp.gain,he.trans hp.fresh,
    fun x hx => hp.endpoints x (cover_sub he hx)⟩
  have hh : T \ N.erase i ⊆ insert i (T \ N) := by
    intro j hj
    simp only [mem_sdiff,mem_erase,mem_insert] at hj ⊢
    tauto
  exact (card_le_card hh).trans ((card_insert_le _ _).trans (Nat.add_le_add_right hp.missed _))

theorem Plan.add (hi : i ∈ A) (he : H i = {x,y})
    (hx : x ∉ cover H N) (hy : y ∉ cover H N) (hu : usable U Z x) (hv : usable U Z y) :
    Plan H T A U Z (insert i N) k (m+1) := by
  have hh : insert i N \ T ⊆ insert i (N \ T) := by
    intro j hj
    simp only [mem_sdiff,mem_insert] at hj ⊢
    tauto
  refine ⟨hp.mat.add he hx hy,?_,(card_le_card hh).trans
    ((card_insert_le _ _).trans (Nat.add_le_add_right hp.gain _)),
    hh.trans (insert_subset_iff.mpr ⟨hi,hp.fresh⟩),?_⟩
  · exact (card_le_card (sdiff_subset_sdiff Subset.rfl (subset_insert _ _))).trans hp.missed
  · intro v h
    have h' := cover_sub (H := H) hh h
    rw [cover_insert,he] at h'
    rcases mem_union.mp h' with h'|h'
    · rcases mem_insert.mp h' with rfl|h''
      · exact hu
      · rwa [mem_singleton.mp h'']
    · exact hp.endpoints _ h'
end

end
end ListEFL.Repair
end RepairCosts

section RepairMoves
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave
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
variable {A : Finset I}
variable (hs : Supplies H side T A Z n h d) (hp : Plan H T A U Z N k m)

omit [Fintype I]
include hs hp

theorem shift (hk : k ≤ 2*h+1) (hx : x ∉ cover H N) (hu : usable U Z x) :
    ∃ q N', side x ≠ side q ∧ q ∉ Z ∧ q ∈ cover H N ∧
      Plan H T A U Z N' (k+1) (m+1) ∧ cover H N' = insert x (cover H N \ {q}) := by
  obtain ⟨i,hi,p,q,he,hpq,hp',hq',hd,⟨j,hj,hj'⟩,_⟩ :=
    donor hs (hp.missed.trans hk) x x rfl
  have hi' := (mem_inter.mp hi).1
  have ha : p ∈ cover H N := mem_cover.mpr ⟨i,hi',by simp [he]⟩
  have hb : q ∈ cover H N := mem_cover.mpr ⟨i,hi',by simp [he]⟩
  have hv : cover H (N.erase i) = cover H N \ {p,q} := by rw [hp.mat.pop hi',he]
  have h₁ : x ∉ cover H (N.erase i) := fun h => hx (cover_sub (erase_subset _ _) h)
  have h₂ : p ∉ cover H (N.erase i) := by rw [hv]; simp
  have hnew := (hp.erase i).add hj hj' h₁ h₂ hu (Or.inr hp')
  refine ⟨q,_,hd,hq',hb,hnew,?_⟩
  rw [cover_insert,hj',hv]
  ext v
  simp only [mem_union,mem_insert,mem_singleton,mem_sdiff]
  grind

theorem connect (hk : k ≤ 2*h+1) (hx : x ∉ cover H N) (hy : y ∉ cover H N)
    (hu : usable U Z x) (hv : usable U Z y) (hne : x ≠ y) (heq : side x = side y) :
    ∃ N', Plan H T A U Z N' (k+1) (m+2) ∧ cover H N' = insert x (insert y (cover H N)) := by
  obtain ⟨i,hi,p,q,he,hpq,hp',hq',_,⟨j,hj,hj'⟩,⟨o,ho,ho'⟩⟩ :=
    donor hs (hp.missed.trans hk) x y heq
  have hi' := (mem_inter.mp hi).1
  have ha : p ∈ cover H N := mem_cover.mpr ⟨i,hi',by simp [he]⟩
  have hb : q ∈ cover H N := mem_cover.mpr ⟨i,hi',by simp [he]⟩
  have ht : cover H (N.erase i) = cover H N \ {p,q} := by rw [hp.mat.pop hi',he]
  have h₁ : x ∉ cover H (N.erase i) := fun h => hx (cover_sub (erase_subset _ _) h)
  have h₂ : p ∉ cover H (N.erase i) := by rw [ht]; simp
  have hnew := (hp.erase i).add hj hj' h₁ h₂ hu (Or.inr hp')
  have h₃ : y ∉ cover H (insert j (N.erase i)) := by
    rw [cover_insert,hj',ht]
    simp only [mem_union,mem_insert,mem_singleton,mem_sdiff]
    grind
  have h₄ : q ∉ cover H (insert j (N.erase i)) := by
    rw [cover_insert,hj',ht]
    simp only [mem_union,mem_insert,mem_singleton,mem_sdiff]
    grind
  refine ⟨_,hnew.add ho ho' h₃ h₄ hv (Or.inr hq'),?_⟩
  rw [cover_insert,ho',cover_insert,hj',ht]
  ext v
  simp only [mem_union,mem_insert,mem_singleton,mem_sdiff]
  grind

end
end ListEFL.Repair
end RepairMoves

section RepairTwo
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave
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
variable {A : Finset I}
variable (hs : Supplies H side T A Z n h d) (hp : Plan H T A U Z N k m)

include hs hp in
omit [Fintype I] in
theorem two (hk : k ≤ 2*h) (hx : x ∉ cover H N) (hy : y ∉ cover H N)
    (hu : usable U Z x) (hv : usable U Z y) (hne : x ≠ y) :
    ∃ N', Plan H T A U Z N' (k+2) (m+3) ∧ cover H N' = insert x (insert y (cover H N)) := by
  by_cases he : side x = side y
  · obtain ⟨N',hh,hh'⟩ := connect hs hp (by omega) hx hy hu hv hne he
    exact ⟨N',hh.raise (by omega) (by omega),hh'⟩
  obtain ⟨q,N',hd,hq,hq',hn,hn'⟩ := shift hs hp (by omega) hx hu
  have ht : side q = side y := by
    cases hx : side x <;> cases hq : side q <;> cases hy : side y <;> grind
  have h₁ : q ∉ cover H N' := by rw [hn'];simp [show q ≠ x by grind]
  have h₂ : y ∉ cover H N' := by rw [hn'];simp [hne.symm,hy]
  obtain ⟨N'',hh,hh'⟩ :=
    connect hs hn (by omega) h₁ h₂ (.inr hq) hv (by grind) ht
  refine ⟨N'',hh,?_⟩
  rw [hh',hn']
  ext v
  simp only [mem_insert,mem_sdiff,mem_singleton]
  grind

omit [Fintype V] in
theorem peel {F : Finset V} (hf : F.Nonempty) (he : F.card%2 = 0) :
    ∃ (x y : V) (R : Finset V), x ≠ y ∧ x ∉ R ∧ y ∉ R ∧ F = insert x (insert y R) ∧
      F.card = R.card+2 := by
  obtain ⟨x,hx⟩ := hf
  have hh := card_pos.mpr (show F.Nonempty from ⟨x,hx⟩)
  have hx' := card_erase_of_mem hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (F.erase x).card by omega)
  refine ⟨x,y,(F.erase x).erase y,Ne.symm (mem_erase.mp hy).1,by simp,by simp,?_,?_⟩
  · rw [insert_erase hy,insert_erase hx]
  · rw [card_erase_of_mem hy];omega

end
end ListEFL.Repair
end RepairTwo

section RepairAll
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation Weave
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
variable {A : Finset I}
variable (hs : Supplies H side T A Z n h d) (hp : Plan H T A U Z N k m)

include hs
omit [Fintype I]
theorem build (hu : U ⊆ (cover H T)ᶜ) (hf : F ⊆ U) (he : F.card%2 = 0) :
    ∃ N, Plan H T A U Z N F.card (2*F.card) ∧ cover H N = F ∪ cover H T := by
  induction F using (measure (fun F : Finset V => F.card)).wf.induction with
  | h F ih =>
    by_cases h₀ : F.Nonempty
    · obtain ⟨x,y,R,hxy,hx,hy,heq,hsize⟩ := peel h₀ he
      rw [heq,insert_subset_iff,insert_subset_iff] at hf
      obtain ⟨hx',hy',hr⟩ := hf
      obtain ⟨N,hN,hN'⟩ := ih R (by change R.card < F.card;omega) hr (by omega)
      have hx₁ : x ∉ cover H N := by rw [hN'];exact notMem_union.mpr ⟨hx,mem_compl.mp (hu hx')⟩
      have hy₁ : y ∉ cover H N := by rw [hN'];exact notMem_union.mpr ⟨hy,mem_compl.mp (hu hy')⟩
      have hh := (card_le_card (hr.trans hu)).trans hs.few
      obtain ⟨M,hM,hM'⟩ :=
        two hs hN (by omega) hx₁ hy₁ (.inl hx') (.inl hy') hxy
      refine ⟨M,hM.raise (by omega) (by omega),?_⟩
      rw [hM',hN',heq,insert_union,insert_union]
    · rw [not_nonempty_iff_eq_empty.mp h₀,card_empty,mul_zero,empty_union]
      exact ⟨T,Plan.init hs.disj,rfl⟩

theorem repair (hu : U ⊆ (cover H T)ᶜ) (he : U.card%2 = 0) :
    ∃ N, Plan H T A U Z N h (2*h) ∧ cover H N = U ∪ cover H T := by
  obtain ⟨N,hN,hN'⟩ := build hs hu Subset.rfl he
  have ht := (card_le_card hu).trans hs.few
  exact ⟨N,hN.raise ht (Nat.mul_le_mul_left _ ht),hN'⟩

end
end ListEFL.Repair
end RepairAll
