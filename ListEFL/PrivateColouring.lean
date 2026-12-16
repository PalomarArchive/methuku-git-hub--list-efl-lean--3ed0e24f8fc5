module

public import ListEFL.Reduction
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.NatInt
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section PairOmissions
/-! # Pairing residual omissions under column quotas -/
namespace ListEFL.Parity
open Finset
variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]

def column (R : V → Finset C) (c : C) : Finset V := univ.filter fun x => c ∈ R x

omit [DecidableEq V] in
@[simp] theorem mem_column {R : V → Finset C} {x : V} {c : C} :
    x ∈ column R c ↔ c ∈ R x := by simp [column]

omit [DecidableEq V] in
theorem total_columns [Fintype C] (R : V → Finset C) :
    (∑ c, (column R c).card) = ∑ x, (R x).card :=
  (sum_cards_by_columns univ R univ (fun _ _ => subset_univ _)).symm

/-- Remove one unit at each of the two largest nonzero coordinates.
The largest remaining coordinate is at most half the remaining sum. -/
theorem reduce_pair (d : V → ℕ) (p : ℕ) (he : (∑ x, d x) = 2*(p+1))
    (hb : ∀ x, d x ≤ p+1) :
    ∃ (x y : V) (a : V → ℕ), x ≠ y ∧ (∀ z, d z = a z + if z = x ∨ z = y then 1 else 0) ∧
      (∑ z, a z) = 2*p ∧ ∀ z, a z ≤ p := by
  have hu : (univ : Finset V).Nonempty := by
    by_contra! h
    rw [h, sum_empty] at he
    omega
  obtain ⟨x,_,hx⟩ := exists_max_image univ d hu
  have hxs := sum_erase_add univ d (mem_univ x)
  have hn : 0 < ∑ z ∈ univ.erase x, d z := by
    have := hb x
    omega
  obtain ⟨u,hu,hu'⟩ := exists_ne_zero_of_sum_ne_zero hn.ne'
  obtain ⟨y,hy,hy'⟩ := exists_max_image _ d (show (univ.erase x).Nonempty from ⟨u,hu⟩)
  have hxy := (mem_erase.mp hy).1.symm
  have hp : 0 < d y := lt_of_lt_of_le (Nat.pos_of_ne_zero hu') (hy' u hu)
  have hx' : 0 < d x := hp.trans_le (hx y (mem_univ _))
  let a := fun z => d z - if z = x ∨ z = y then 1 else 0
  have ha (z) : d z = a z + if z = x ∨ z = y then 1 else 0 := by
    unfold a
    split
    next h => rcases h with rfl|rfl <;> omega
    · omega
  refine ⟨x,y,a,hxy,ha,?_,?_⟩
  · have h := sum_congr (s₁ := univ) rfl (fun z _ => ha z)
    have hw : univ.filter (fun z => z = x ∨ z = y) = ({x,y} : Finset V) := by ext; simp
    rw [sum_add_distrib, ← sum_filter, hw, sum_const, card_pair hxy, Nat.nsmul_eq_mul] at h
    have hs : (∑ z, a z) + 2 * 1 = 2 * (p+1) := h.symm.trans he
    omega
  · intro z
    have := hb z
    by_cases hz : z = x ∨ z = y
    · rw [ha z, ite_eq_left hz] at this
      omega
    have hzx := not_or.mp hz
    have h₁ := hx z (mem_univ _)
    have h₂ := hy' z (mem_erase.mpr ⟨hzx.1,mem_univ _⟩)
    have h₃ := sum_erase_add _ d hy
    have h₄ : z ∈ (univ.erase x).erase y :=
      mem_erase.mpr ⟨hzx.2,mem_erase.mpr ⟨hzx.1,mem_univ _⟩⟩
    have h₅ := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) h₄
    unfold a
    omega

def addPair (R : V → Finset C) (x y : V) (c : C) (v : V) : Finset C :=
  if v = x ∨ v = y then insert c (R v) else R v

theorem column_add (R : V → Finset C) (x y : V) (c b : C) :
    column (addPair R x y c) b =
      if b = c then insert x (insert y (column R b)) else column R b := by
  ext v
  by_cases h : b = c <;> by_cases hv : v = x ∨ v = y <;>
    simp [addPair,h,hv] <;> tauto

omit [DecidableEq V] in
/-- Pick the same available colour at two distinct vertices. A colour
already at quota cannot be used. -/
theorem shared_colour [Fintype C] (A R : V → Finset C) (x y : V) {p L q : ℕ}
    (hs : (∑ z, (R z).card) = 2*p) (hq : p < L*q)
    (ha : (R x).card + (R y).card + L ≤ (A x ∩ A y).card) :
    ∃ c, c ∈ A x ∧ c ∈ A y ∧ c ∉ R x ∧ c ∉ R y ∧ (column R c).card < 2*q := by
  let S := (A x ∩ A y) \ (R x ∪ R y)
  have hL : L ≤ S.card := by
    have h := le_card_sdiff (R x ∪ R y) (A x ∩ A y)
    have h' := card_union_le (R x) (R y)
    unfold S
    omega
  by_contra! h
  have hb : ∀ c ∈ S, 2*q ≤ (column R c).card := by
    intro c hc
    simp only [S,mem_sdiff,mem_inter,mem_union,not_or] at hc
    exact h c hc.1.1 hc.1.2 hc.2.1 hc.2.2
  have ht := (sum_le_sum hb).trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_const, Nat.nsmul_eq_mul, total_columns, hs] at ht
  nlinarith only [ht, hq,Nat.mul_le_mul_right q hL]

/-- Assign the residual deletions. Every colour is deleted an even number
of times at pairwise distinct vertices, at most 2q times in total. -/
theorem pair_omissions [Fintype C] (A : V → Finset C) {d : V → ℕ} {p L q : ℕ}
    (ht : (∑ x, d x) = 2*p) (hb : ∀ x, d x ≤ p)
    (ha : ∀ x y, x ≠ y → d x + d y + L ≤ (A x ∩ A y).card) (hq : p ≤ L*q) :
    ∃ R : V → Finset C, (∀ x, R x ⊆ A x ∧ (R x).card = d x) ∧
      ∀ c, (column R c).card % 2 = 0 ∧ (column R c).card ≤ 2*q := by
  induction p generalizing d with
  | zero =>
    refine ⟨fun _ => ∅,fun x => ⟨empty_subset _, by simpa using (Nat.eq_zero_of_le_zero (hb x)).symm⟩,?_⟩
    simp [column]
  | succ p ih =>
    obtain ⟨x,y,a,hxy,he,he',hb'⟩ := reduce_pair d p ht hb
    have hle (z) : a z ≤ d z := (he z).symm ▸ Nat.le_add_right _ _
    have ha' (v w) (hne : v ≠ w) : a v + a w + L ≤ (A v ∩ A w).card :=
      le_trans (Nat.add_le_add_right (Nat.add_le_add (hle _) (hle _)) _) (ha v w hne)
    obtain ⟨R,hR,hc⟩ := ih he' hb' ha' (by omega)
    have hs : (∑ z, (R z).card) = 2*p := (sum_congr rfl (fun z _ => (hR z).2)).trans he'
    obtain ⟨c,hx,hy,hx',hy',hlim⟩ := shared_colour A R x y hs (show p < L*q from hq)
      (by rw [(hR x).2,(hR y).2]; exact ha' x y hxy)
    refine ⟨addPair R x y c,?_,?_⟩
    · intro z
      rw [he z]
      by_cases hz : z = x ∨ z = y
      · have hm : c ∈ A z ∧ c ∉ R z := by
          rcases hz with rfl|rfl
          · exact ⟨hx,hx'⟩
          · exact ⟨hy,hy'⟩
        simp only [addPair,ite_eq_left hz,card_insert_of_notMem hm.2,(hR z).2]
        exact ⟨insert_subset hm.1 (hR z).1,trivial⟩
      · simpa only [addPair,ite_eq_right hz,Nat.add_zero] using hR z
    · intro b
      rw [column_add]
      split
      next h =>
        subst b
        have h₀ := (hc c).1
        rw [card_insert_of_notMem (by simp [hxy,hx']),card_insert_of_notMem (by simp [hy'])]
        omega
      · exact hc b

end ListEFL.Parity
end PairOmissions

section OddColumns
/-! # One omission in every odd column, with vertex capacities -/
namespace ListEFL.Parity
open Finset
variable {V C : Type} [Fintype V] [DecidableEq V] [DecidableEq C]

omit [DecidableEq V] in
theorem fill (b : V → ℕ) (r : ℕ) (h : r ≤ ∑ x, b x) :
    ∃ a : V → ℕ, (∀ x, a x ≤ b x) ∧ (∑ x, a x) = r := by
  classical
  induction r with
  | zero => exact ⟨fun _ => 0,fun _ => Nat.zero_le _, by simp⟩
  | succ r ih =>
    obtain ⟨a,ha,he⟩ := ih (by omega)
    have hlt : ∃ v, a v < b v := by
      by_contra! h'
      have := sum_le_sum (s := univ) fun v _ => h' v
      omega
    obtain ⟨v,hv⟩ := hlt
    refine ⟨fun x => a x + if x = v then 1 else 0,?_,?_⟩
    · intro x
      by_cases hx : x = v
      · subst x; simp only; exact hv
      · simpa [hx] using ha x
    · rw [sum_add_distrib,he,sum_ite_eq',ite_eq_left (mem_univ _)]

def slots (X : Finset V) (b : V → ℕ) :=
  X.biUnion fun x => ({x} : Finset V) ×ˢ range (b x)

omit [Fintype V] in
@[simp] theorem mem_slots {X : Finset V} {b : V → ℕ} {z : V × ℕ} :
    z ∈ slots X b ↔ z.1 ∈ X ∧ z.2 < b z.1 := by
  rcases z with ⟨v,i⟩; simp [slots]

omit [Fintype V] in
theorem slots_card (X : Finset V) (b : V → ℕ) : (slots X b).card = ∑ x ∈ X, b x := by
  unfold slots
  rw [card_biUnion]
  · simp
  · intro x _ y _ hxy
    exact disjoint_left.mpr fun z hx hy => hxy
      ((mem_singleton.mp (mem_product.mp hx).1).symm.trans (mem_singleton.mp (mem_product.mp hy).1))

variable {A : V → Finset C} {O : Finset C} {k : ℕ}

/-- Columns with at least k slots, when at most k colours are unavailable
at any vertex. A small group of columns sees k slots and a larger group
sees all slots. -/
theorem one_per_column (b : V → ℕ) (hk : ∀ v, (O \ A v).card ≤ k)
    (hs : ∀ c ∈ O, k ≤ ∑ v ∈ column A c, b v) (ht : O.card ≤ ∑ v, b v) :
    ∃ Z : V → Finset C, (∀ v, Z v ⊆ A v ∧ (Z v).card ≤ b v) ∧
      ∀ c, (column Z c).card = if c ∈ O then 1 else 0 := by
  let T : ↥O → Finset (V × ℕ) := fun c => slots (column A c.val) b
  have hall (S : Finset ↥O) : S.card ≤ (S.biUnion T).card := by
    rcases S.eq_empty_or_nonempty with rfl | ⟨c,hc⟩
    · simp
    by_cases h : S.card ≤ k
    · have h₁ : T c ⊆ S.biUnion T := fun z hz => mem_biUnion.mpr ⟨c,hc,hz⟩
      refine (h.trans ?_).trans (card_le_card h₁)
      rw [show T c = slots (column A c.val) b from rfl,slots_card]
      exact hs _ c.property
    · have h₁ : slots univ b ⊆ S.biUnion T := by
        intro z hz
        have hw : ∃ d ∈ S, d.val ∈ A z.1 := by
          by_contra! hn
          have hsub : S.image Subtype.val ⊆ O \ A z.1 := by
            intro i hi
            obtain ⟨d,hd,rfl⟩ := mem_image.mp hi
            exact mem_sdiff.mpr ⟨d.property,hn d hd⟩
          have hle := (card_le_card hsub).trans (hk z.1)
          rw [card_image_of_injective _ Subtype.val_injective] at hle
          exact h hle
        obtain ⟨d,hd,ha⟩ := hw
        exact mem_biUnion.mpr ⟨d,hd,mem_slots.mpr ⟨mem_column.mpr ha,(mem_slots.mp hz).2⟩⟩
      have h₂ : S.card ≤ O.card := by simpa using card_le_univ S
      refine h₂.trans ((ht.trans_eq (slots_card _ _).symm).trans (card_le_card h₁))
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have hvalid (c : ↥O) : c.val ∈ A (g c).1 ∧ (g c).2 < b (g c).1 := by
    simpa [T] using hg' c
  let S := fun v => univ.filter (fun c : ↥O => (g c).1 = v)
  let Z := fun v => (S v).image Subtype.val
  have hz (v c) : c ∈ Z v ↔ ∃ d : ↥O, (g d).1 = v ∧ d.val = c := by simp [Z,S]
  refine ⟨Z,fun v => ⟨?_,?_⟩,?_⟩
  · intro c hc
    obtain ⟨d,rfl,rfl⟩ := (hz _ _).mp hc
    exact (hvalid d).1
  · have hsub : (S v).image g ⊆ ({v} : Finset V) ×ˢ range (b v) := by
      intro z hh
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hh
      have he := (mem_filter.mp hd).2
      exact mem_product.mpr ⟨mem_singleton.mpr he,
        mem_range.mpr (by rw [← he]; exact (hvalid d).2)⟩
    have hh := card_le_card hsub
    rw [card_image_of_injective _ hg,card_product,card_singleton,card_range,one_mul] at hh
    exact card_image_le.trans hh
  · intro c
    by_cases hc : c ∈ O
    · let d : ↥O := ⟨c,hc⟩
      have he : column Z c = {(g d).1} := by
        ext v
        rw [mem_column,hz,mem_singleton]
        constructor
        · rintro ⟨e,he,he'⟩
          have hd : e = d := Subtype.ext he'
          rw [← hd,he]
        · exact fun hv => ⟨d,hv.symm,rfl⟩
      rw [he,card_singleton,ite_eq_left hc]
    · rw [ite_eq_right hc,card_eq_zero]
      refine eq_empty_of_forall_notMem fun v hv => ?_
      obtain ⟨d,_,rfl⟩ := (hz v c).mp (mem_column.mp hv)
      exact hc d.property

end ListEFL.Parity
end OddColumns

section Orientation
/-! # Endpoint quotas and cut bounds

Rows are labelled, so neither the incidence matching nor the cut count
identifies parallel copies. A vertex with quota zero contributes no slots.
-/
namespace ListEFL.Orientation
open Finset Parity
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  (H : I → Finset V) (b : V → ℕ)

def inside (X : Finset V) := (univ.filter fun i => H i ⊆ X).card

def cut (X : Finset V) := (univ.filter fun i => (H i ∩ X).card = 1).card

def deg (v : V) := (univ.filter fun i => v ∈ H i).card

omit [Fintype V] in
/-- The slot matching may leave capacity unused. -/
theorem capacities (hX : ∀ X : Finset V, inside H X ≤ ∑ v ∈ X, b v) :
    ∃ o : I → V, (∀ i, o i ∈ H i) ∧
      ∀ v, (univ.filter fun i => o i = v).card ≤ b v := by
  classical
  let T := fun i => slots (H i) b
  have hall (s : Finset I) : s.card ≤ (s.biUnion T).card := by
    let X := s.biUnion H
    have hsub : s ⊆ univ.filter fun i => H i ⊆ X := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,fun _ hv => mem_biUnion.mpr ⟨i,hi,hv⟩⟩
    have hslots : slots X b ⊆ s.biUnion T := by
      intro z hz
      obtain ⟨hz,hz'⟩ := mem_slots.mp hz
      obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨i,hi,mem_slots.mpr ⟨hv,hz'⟩⟩
    have he := card_le_card hslots
    rw [slots_card] at he
    exact (card_le_card hsub).trans ((hX X).trans he)
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  refine ⟨fun i => (f i).1,fun i => (mem_slots.mp (hs i)).1,fun v => ?_⟩
  have hsub : (univ.filter fun i => (f i).1 = v).image f ⊆ ({v} : Finset V) ×ˢ range (b v) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have he : (f i).1 = v := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨mem_singleton.mpr he,mem_range.mpr
      (by rw [← he]; exact (mem_slots.mp (hs i)).2)⟩
  have hh := card_le_card hsub
  rwa [card_image_of_injective _ hf,card_product,card_singleton,card_range,one_mul] at hh

/-- The Hall cut condition suffices for exact quotas, also for rows
with more than two endpoints. -/
theorem quotas (ht : ∑ v, b v = Fintype.card I)
    (hX : ∀ X : Finset V, inside H X ≤ ∑ v ∈ X, b v) :
    ∃ o : I → V, (∀ i, o i ∈ H i) ∧
      ∀ v, (univ.filter fun i => o i = v).card = b v := by
  obtain ⟨o,ho,hb⟩ := capacities H b hX
  have he : (∑ v, (univ.filter fun i => o i = v).card) = ∑ v, b v := by
    rw [sum_card_fiberwise_eq_card_filter,ht]; simp
  refine ⟨o,ho,fun v => ?_⟩
  exact (sum_eq_sum_iff_of_le (fun v _ => hb v)).mp he v (mem_univ _)

omit [Fintype V] in
theorem incidence_sum (X : Finset V) : ∑ v ∈ X, deg H v = ∑ i, (H i ∩ X).card := by
  unfold deg
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter,filter_mem_eq_inter,inter_comm]

theorem handshake (hH : ∀ i, (H i).card = 2) :
    ∑ v, deg H v = 2 * Fintype.card I := by
  rw [incidence_sum]
  simp [hH,mul_comm]

omit [Fintype V] in
theorem cut_identity (hH : ∀ i, (H i).card = 2) (X : Finset V) :
    ∑ v ∈ X, deg H v = 2 * inside H X + cut H X := by
  unfold inside cut
  rw [incidence_sum,card_filter,card_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hl : (H i ∩ X).card ≤ 2 := (card_le_card inter_subset_left).trans_eq (hH i)
  by_cases h : H i ⊆ X
  · rw [ite_eq_left h,inter_eq_left.mpr h,hH]; decide
  · have hne : (H i ∩ X).card ≠ 2 := by
      intro he
      exact h (inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by rw [he,hH])))
    rw [ite_eq_right h]
    split <;> omega

/-- A uniform bound on degree minus twice the quota, in both directions,
and lower bounds on the small sides of cuts suffice. -/
theorem expanding {d : ℕ} (hH : ∀ i, (H i).card = 2)
    (ht : ∑ v, b v = Fintype.card I)
    (hb : ∀ v, deg H v ≤ 2 * b v + d ∧ 2 * b v ≤ deg H v + d)
    (hc : ∀ X : Finset V, min X.card Xᶜ.card * d ≤ cut H X) :
    ∃ o : I → V, (∀ i, o i ∈ H i) ∧
      ∀ v, (univ.filter fun i => o i = v).card = b v := by
  apply quotas H b ht
  intro X
  have he := cut_identity H hH X
  have hh := hc X
  rcases le_total X.card Xᶜ.card with h | h
  · rw [min_eq_left h] at hh
    have hu := sum_le_sum (s := X) fun v _ => (hb v).1
    rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at hu
    omega
  · rw [min_eq_right h] at hh
    have hl := sum_le_sum (s := Xᶜ) fun v _ => (hb v).2
    rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hl
    have h1 := sum_add_sum_compl X b
    have h2 := sum_add_sum_compl X (deg H)
    rw [ht] at h1
    rw [handshake H hH] at h2
    omega

omit [DecidableEq V] in
/-- Lower each capacity by at most z, distributing exactly the surplus.
The capacity sets themselves are unchanged. -/
theorem trim {m z : ℕ} (hz : ∀ v, z ≤ b v)
    (hl : m ≤ ∑ v, b v) (hu : ∑ v, b v ≤ m + Fintype.card V * z) :
    ∃ q : V → ℕ, (∑ v, q v) = m ∧ ∀ v, q v ≤ b v ∧ b v ≤ q v + z := by
  obtain ⟨a,ha,he⟩ := fill (fun _ : V => z) ((∑ v, b v) - m)
    (by rw [sum_const,smul_eq_mul,card_univ]; omega)
  refine ⟨fun v => b v - a v,?_,fun v => ⟨Nat.sub_le _ _,by change b v ≤ b v - a v + z; have := ha v; omega⟩⟩
  have h : ∑ v, (b v - a v + a v) = ∑ v, b v :=
    sum_congr rfl fun v _ => Nat.sub_add_cancel ((ha v).trans (hz v))
  change (∑ v, (b v - a v)) = m
  rw [sum_add_distrib,he] at h
  omega

omit [Fintype V] in
/-- Capacities of half the degree suffice without expansion. -/
theorem half_degree (hH : ∀ i, (H i).card = 2) (hb : ∀ v, deg H v ≤ 2 * b v) :
    ∃ o : I → V, (∀ i, o i ∈ H i) ∧
      ∀ v, (univ.filter fun i => o i = v).card ≤ b v := by
  apply capacities H b
  intro X
  have hu := sum_le_sum (s := X) fun v _ => hb v
  rw [cut_identity H hH,← mul_sum] at hu
  omega

/-- Given enough total capacity, near balance and expansion allow us
to reduce the capacities only in the matching step. -/
theorem with_surplus {z d : ℕ} (hH : ∀ i, (H i).card = 2)
    (hz : ∀ v, z ≤ b v)
    (hl : Fintype.card I ≤ ∑ v, b v) (hu : ∑ v, b v ≤ Fintype.card I + Fintype.card V * z)
    (hb : ∀ v, deg H v + 2*z ≤ 2 * b v + d ∧ 2 * b v ≤ deg H v + d)
    (hc : ∀ X : Finset V, min X.card Xᶜ.card * d ≤ cut H X) :
    ∃ o : I → V, (∀ i, o i ∈ H i) ∧
      ∀ v, (univ.filter fun i => o i = v).card ≤ b v := by
  obtain ⟨q,hq,hq'⟩ := trim b hz hl hu
  have he (v) : deg H v ≤ 2 * q v + d ∧ 2 * q v ≤ deg H v + d := by
    obtain ⟨h1,h2⟩ := hq' v
    obtain ⟨h3,h4⟩ := hb v
    omega
  obtain ⟨o,ho,ho'⟩ := expanding H q hH hq he hc
  exact ⟨o,ho,fun v => (ho' v).le.trans (hq' v).1⟩

end ListEFL.Orientation
end Orientation

section Grid
/-! # A deterministic grid for reserving rows

A balanced partition into r by r cells supplies short paths between all
vertices. Retain pairs that agree in at least one coordinate. This costs
a factor of order r in the cut bound compared to independent sampling.
-/

namespace ListEFL.Reserve
open Finset

theorem partition (V B : Type) [Fintype V] [Fintype B] [DecidableEq B]
    (hb : 0 < Fintype.card B) :
    ∃ f : V → B, ∀ w, Fintype.card V / Fintype.card B ≤ (univ.filter fun v => f v = w).card ∧
      (univ.filter fun v => f v = w).card ≤ Fintype.card V / Fintype.card B + 1 := by
  classical
  let e := Fintype.equivFin V
  let g := Fintype.equivFin B
  let n := Fintype.card V
  let m := Fintype.card B
  let f (v) := g.symm ⟨(e v).val % m,Nat.mod_lt _ hb⟩
  refine ⟨f,fun w => ?_⟩
  let W := univ.filter fun v => f v = w
  have val (v) (hv : v ∈ W) : (e v).val % m = (g w).val := by
    rw [← (mem_filter.mp hv).2]
    simp only [f,Equiv.apply_symm_apply]
  have lt (i : Fin (n/m)) : m * i.val + (g w).val < n := by
    have h : m * (i.val + 1) ≤ n :=
      (Nat.mul_le_mul_left _ i.isLt).trans (Nat.mul_div_le _ _)
    rw [Nat.mul_succ] at h
    exact (Nat.add_lt_add_left (g w).isLt _).trans_le h
  let a (i : Fin (n/m)) := e.symm ⟨_,lt i⟩
  have ha (i) : (e (a i)).val = m * i.val + (g w).val := by simp [a]
  constructor
  · have hai : Function.Injective a := by
      intro i j hij
      have he := congrArg (fun v => (e v).val) hij
      simp only [ha] at he
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel he))
    have hsub : univ.image a ⊆ W := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      refine mem_filter.mpr ⟨mem_univ _,g.injective ?_⟩
      unfold f
      rw [Equiv.apply_symm_apply]
      exact Fin.ext (by simp only [ha,Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (g w).isLt)
    have h := card_le_card hsub
    rwa [card_image_of_injective _ hai,card_univ,Fintype.card_fin] at h
  · have h : W.card ≤ (range (n/m+1)).card := by
      apply card_le_card_of_injOn (fun v => (e v).val / m)
      · intro v _
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (e v).isLt.le))
      · intro v hv u hu he
        apply e.injective
        apply Fin.ext
        have eq := (val v hv).trans (val u hu).symm
        change (e v).val / m = (e u).val / m at he
        have h1 := Nat.mod_add_div (e v).val m
        rw [eq,he,Nat.mod_add_div] at h1
        exact h1.symm
    rwa [card_range] at h

/-- Every two neighbourhoods share a full cell. -/
theorem grid (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (hr : 0 < r) :
    ∃ A : V → Finset V, (∀ x, x ∈ A x) ∧ (∀ x y, y ∈ A x → x ∈ A y) ∧
      (∀ x, (A x).card ≤ 2 * r * (Fintype.card V / (r*r) + 1)) ∧
      ∀ x y, Fintype.card V / (r*r) ≤ (A x ∩ A y).card := by
  obtain ⟨f,hf⟩ := partition V (Fin r × Fin r) (by
    rw [Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_pos hr hr)
  simp only [Fintype.card_prod,Fintype.card_fin] at hf
  let Q (p) := univ.filter fun v => f v = p
  let T (x : V) := univ.filter fun y => (f x).1 = (f y).1
  let U (x : V) := univ.filter fun y => (f x).2 = (f y).2
  let A x := T x ∪ U x
  refine ⟨A,fun x => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,rfl⟩),?_,?_,?_⟩
  · intro x y hy
    simp only [A,T,U,mem_union,mem_filter,mem_univ,true_and] at *
    exact hy.imp Eq.symm Eq.symm
  · have cap (g : Fin r → Fin r × Fin r) :
        (univ.biUnion fun j => Q (g j)).card ≤ r * (Fintype.card V / (r*r) + 1) := by
      refine card_biUnion_le.trans ((sum_le_sum fun j _ => (hf (g j)).2).trans ?_)
      rw [sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin]
    intro x
    have ht : T x ⊆ univ.biUnion fun j => Q ((f x).1,j) := by
      intro y hy
      exact mem_biUnion.mpr ⟨(f y).2,mem_univ _,mem_filter.mpr
        ⟨mem_univ _,Prod.ext (mem_filter.mp hy).2.symm rfl⟩⟩
    have hu : U x ⊆ univ.biUnion fun j => Q (j,(f x).2) := by
      intro y hy
      exact mem_biUnion.mpr ⟨(f y).1,mem_univ _,mem_filter.mpr
        ⟨mem_univ _,Prod.ext rfl (mem_filter.mp hy).2.symm⟩⟩
    rw [Nat.mul_assoc,Nat.two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_le_card ht).trans (cap _))
      ((card_le_card hu).trans (cap _)))
  · intro x y
    refine (hf ((f x).1,(f y).2)).1.trans (card_le_card ?_)
    intro z hz
    have he := (mem_filter.mp hz).2
    simp [A,T,U,he]

end ListEFL.Reserve
end Grid

section Cuts
/-! # From common neighbours to cut expansion in a multigraph -/
namespace ListEFL.Reserve
open Finset Orientation
variable {I V : Type} [DecidableEq V] (H : I → Finset V) (R : Finset I)

def degree (x : V) := (R.filter fun i => x ∈ H i).card

def crossing (X : Finset V) := (R.filter fun i => (H i ∩ X).card = 1).card

def mult (x y : V) := (R.filter fun i => x ≠ y ∧ x ∈ H i ∧ y ∈ H i).card

theorem symm (x y : V) : mult H R x y = mult H R y x := by
  unfold mult
  congr 1
  ext i
  simp only [mem_filter]
  exact and_congr_right fun _ => and_congr (ne_comm) (and_comm)

theorem restricted_card (p : I → Prop) [DecidablePred p] :
    (univ.filter fun i : ↥R => p i.val).card = (R.filter p).card := by
  classical
  rw [← card_image_of_injective _ Subtype.val_injective]
  congr 1
  ext i
  simp only [mem_image,mem_filter,mem_univ,true_and]
  exact ⟨by rintro ⟨j,hj,rfl⟩; exact ⟨j.property,hj⟩,
    fun h => ⟨⟨i,h.1⟩,h.2,rfl⟩⟩

theorem restricted_degree (x : V) :
    deg (fun i : ↥R => H i.val) x = degree H R x :=
  restricted_card R (fun i => x ∈ H i)

theorem restricted_cut (X : Finset V) :
    cut (fun i : ↥R => H i.val) X = crossing H R X :=
  restricted_card R (fun i => (H i ∩ X).card = 1)

theorem mult_sum (x : V) (S : Finset V) :
    ∑ y ∈ S, mult H R x y =
      ∑ i ∈ R, if x ∈ H i then ((H i).erase x ∩ S).card else 0 := by
  unfold mult
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ H i
  · rw [ite_eq_left hx,← card_filter]
    congr 1
    ext y
    simp only [mem_filter,mem_inter,mem_erase,hx,true_and,ne_comm]
    tauto
  · simp [hx]

variable [Fintype V]

theorem degree_sum (hH : ∀ i, (H i).card = 2) (x : V) :
    ∑ y, mult H R x y = degree H R x := by
  rw [mult_sum,degree,card_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ H i
  · rw [ite_eq_left hx,ite_eq_left hx,inter_univ,card_erase_of_mem hx,hH]
  · simp [hx]

theorem cut_sum (hH : ∀ i, (H i).card = 2) (X : Finset V) :
    ∑ x ∈ X, ∑ y ∈ Xᶜ, mult H R x y = crossing H R X := by
  simp_rw [mult_sum]
  rw [sum_comm,crossing,card_filter]
  refine sum_congr rfl fun i _ => ?_
  have eq (x) (hx : x ∈ X) : (H i).erase x ∩ Xᶜ = H i ∩ Xᶜ := by
    ext z
    simp only [mem_inter,mem_erase,mem_compl]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun hz => h.2 (hz.symm ▸ hx),h.1⟩,h.2⟩⟩
  rw [← sum_filter]
  have he : ∑ x ∈ X.filter (fun x => x ∈ H i), ((H i).erase x ∩ Xᶜ).card =
      (X.filter fun x => x ∈ H i).card * (H i ∩ Xᶜ).card :=
    sum_const_nat fun x hx => congrArg card (eq x (mem_filter.mp hx).1)
  rw [he,filter_mem_eq_inter,inter_comm X,← sdiff_eq_inter_compl]
  have hc := card_inter_add_card_sdiff (H i) X
  rw [hH] at hc
  have h : (H i ∩ X).card = 0 ∨ (H i ∩ X).card = 1 ∨ (H i ∩ X).card = 2 := by omega
  rcases h with h|h|h
  · rw [h,Nat.zero_mul]; decide
  · have hd : (H i \ X).card = 1 := by omega
    rw [h,hd]; decide
  · have hd : (H i \ X).card = 0 := by omega
    rw [h,hd]; decide

theorem crossing_compl (hH : ∀ i, (H i).card = 2) (X : Finset V) :
    crossing H R Xᶜ = crossing H R X := by
  rw [← cut_sum H R hH,compl_compl,← cut_sum H R hH X,sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => symm H R _ _

/-- For each ordered pair separated by the cut, sum the possible
two-step paths through the two sides. An edge crossing the cut is
charged at most once for each choice of a free endpoint. -/
theorem expansion {d : ℕ} (hH : ∀ i, (H i).card = 2)
    (hm : ∀ x y, 2*d ≤ ∑ z, min (mult H R x z) (mult H R y z)) (X : Finset V) :
    min X.card Xᶜ.card * d ≤ crossing H R X := by
  let f (x) := ∑ z ∈ Xᶜ, mult H R x z
  let g (y) := ∑ z ∈ X, mult H R y z
  have he (x y) : 2*d ≤ f x + g y := by
    have h := hm x y
    rw [← sum_compl_add_sum X] at h
    exact h.trans (Nat.add_le_add (sum_le_sum fun _ _ => min_le_left _ _)
      (sum_le_sum fun _ _ => min_le_right _ _))
  have h := sum_le_sum (s := X) fun x _ => sum_le_sum (s := Xᶜ) fun y _ => he x y
  have hf : ∑ x ∈ X, f x = crossing H R X := cut_sum H R hH X
  have hg : ∑ y ∈ Xᶜ, g y = crossing H R X := by
    simpa only [compl_compl,g,crossing_compl H R hH] using cut_sum H R hH Xᶜ
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← mul_sum,hf,hg] at h
  by_cases h0 : X.card + Xᶜ.card = 0
  · rw [show X.card = 0 by omega,min_eq_left (by omega),Nat.zero_mul]
    exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < X.card + Xᶜ.card by omega)
  calc
    _ = X.card * (min X.card Xᶜ.card * d) + Xᶜ.card * (min X.card Xᶜ.card * d) := by ring
    _ ≤ X.card * (Xᶜ.card * d) + Xᶜ.card * (X.card * d) := Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (min_le_right _ _)))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (min_le_left _ _)))
    _ = X.card * (Xᶜ.card * (2*d)) := by ring
    _ ≤ _ := by rw [Nat.add_mul,Nat.add_comm (X.card * _)]; exact h

end ListEFL.Reserve
end Cuts

section Reserve
/-! # A reserved subgraph with simultaneous cut bounds

The loss parameter includes t for the diagonal, as in a comparison to
t times the order. The fixed grid size can be chosen before the loss.
-/
namespace ListEFL.Reserve
open Finset Orientation
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  (H : I → Finset V) {t D r d : ℕ}

omit [Fintype V] in
theorem cap (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (R : Finset I) (x y : V) : mult H R x y ≤ t := by
  by_cases h : x = y
  · simp [mult,h]
  · refine le_trans (card_le_card ?_) (ht x y h)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.2⟩

theorem deficit (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hD : ∀ x, t * Fintype.card V ≤ deg H x + D) (x) :
    ∑ y, (t - mult H univ x y) ≤ D := by
  have he : (∑ y, (t - mult H univ x y)) + (∑ y, mult H univ x y) =
      t * Fintype.card V := by
    rw [← sum_add_distrib]
    have h (y) := Nat.sub_add_cancel (cap H ht univ x y)
    simp_rw [h,sum_const,card_univ,Nat.nsmul_eq_mul,Nat.mul_comm]
  rw [degree_sum H univ hH] at he
  have hd : t * Fintype.card V ≤ degree H univ x + D := hD x
  omega

private theorem full_pair (hH : ∀ i, (H i).card = 2) (A : V → Finset V)
    (ha : ∀ x, x ∈ A x) (hs : ∀ x y, y ∈ A x → x ∈ A y)
    {x y} (hy : y ∈ A x) :
    mult H (univ.filter fun i => ∀ v ∈ H i, ∀ w ∈ H i, w ∈ A v) x y = mult H univ x y := by
  unfold mult
  congr 1
  ext i
  refine ⟨fun h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,fun h => ?_⟩
  obtain ⟨hi,hne,hx,hy'⟩ := mem_filter.mp h
  have he : ({x,y} : Finset V) = H i :=
    eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy')) (by rw [hH,card_pair hne])
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,hne,hx,hy'⟩
  rw [← he]
  intro v hv w hw
  simp only [mem_insert,mem_singleton] at hv hw
  rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> first | exact ha _ | exact hy | exact hs _ _ hy

/-- A finite replacement for the random selection of reserved rows.
The cut conclusion is precisely the one needed by Orientation.expanding.
The same cut bound holds on every supergraph of the selected rows. -/
theorem select (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hD : ∀ x, t * Fintype.card V ≤ deg H x + D)
    (hr : 0 < r) (hd : 2*d + 2*D ≤ (Fintype.card V / (r*r)) * t) :
    ∃ R : Finset I, (∀ v, 2*d ≤ degree H R v ∧
      degree H R v ≤ 2 * r * (Fintype.card V / (r*r) + 1) * t) ∧
      ∀ S : Finset I, R ⊆ S → ∀ X : Finset V,
        min X.card Xᶜ.card * d ≤ crossing H S X := by
  obtain ⟨A,ha,hs,hu,hl⟩ := grid V r hr
  let R := univ.filter fun i => ∀ v ∈ H i, ∀ w ∈ H i, w ∈ A v
  let loss (x y) := t - mult H univ x y
  have hm (x y) : 2*d ≤ ∑ z, min (mult H R x z) (mult H R y z) := by
    let Z := A x ∩ A y
    let m z := min (mult H R x z) (mult H R y z)
    have h (z) (hz : z ∈ Z) : t ≤ m z + loss x z + loss y z := by
      unfold m loss R
      obtain ⟨hx,hy⟩ := mem_inter.mp hz
      rw [full_pair H hH A ha hs hx,full_pair H hH A ha hs hy]
      omega
    have hh := sum_le_sum h
    rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at hh
    have h1 : (∑ z ∈ Z, loss x z) ≤ D :=
      (sum_le_sum_of_subset (subset_univ Z)).trans (deficit H hH ht hD x)
    have h2 : (∑ z ∈ Z, loss y z) ≤ D :=
      (sum_le_sum_of_subset (subset_univ Z)).trans (deficit H hH ht hD y)
    have h3 : 2*d + 2*D ≤ Z.card * t := hd.trans (Nat.mul_le_mul_right _ (hl x y))
    refine le_trans (b := ∑ z ∈ Z, m z) ?_ (sum_le_sum_of_subset (subset_univ Z))
    omega
  refine ⟨R,fun x => ⟨?_,?_⟩,?_⟩
  · simpa only [min_self,degree_sum H R hH] using hm x x
  · rw [← degree_sum H R hH]
    have he : ∑ y, mult H R x y = ∑ y ∈ A x, mult H R x y := by
      symm
      apply sum_subset (subset_univ _)
      intro y _ hy
      unfold mult
      rw [card_eq_zero]
      refine eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨hi,_,hx,hy'⟩ := mem_filter.mp hi
      exact hy ((mem_filter.mp hi).2 x hx y hy')
    rw [he]
    have h := sum_le_sum (s := A x) fun y _ => cap H ht R x y
    rw [sum_const,Nat.nsmul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (hu x))
  · intro S hS X
    exact (expansion H R hH hm X).trans (card_le_card (filter_subset_filter _ hS))

end ListEFL.Reserve
end Reserve

section Parity
/-! # Finite parity adjustment for colour supports -/
namespace ListEFL.Parity
open Finset
variable {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
  {b : V → ℕ} {t M k p L q : ℕ}

def odds (A : V → Finset C) := univ.filter fun c => (column A c).card % 2 = 1

omit [DecidableEq V] in
theorem odd_total (A : V → Finset C) :
    (odds A).card % 2 = (∑ c, (column A c).card) % 2 := by
  have h : (odds A).card = ∑ c, (column A c).card % 2 := by
    unfold odds
    rw [← Nat.mul_one (univ.filter (fun c => (column A c).card % 2 = 1)).card, ← Nat.nsmul_eq_mul, ← sum_const, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    split <;> omega
  rw [h]
  exact (sum_nat_mod _ _ _).symm

omit [DecidableEq V] in
private theorem reserve (hm : 2 ≤ Fintype.card V) (ht : 2*M ≤ t * Fintype.card V)
    (hb : ∀ v, t ≤ b v ∧ b v ≤ M) (p : ℕ) :
    ∃ r : V → ℕ, (∀ v, r v ≤ b v ∧ r v ≤ p) ∧
      (∑ v, r v) ≤ 2*M ∧ (∑ v, r v) ≤ 2*p ∧ (M ≤ p ∨ (∑ v, r v) = 2*p) := by
  by_cases h : M ≤ p
  · exact ⟨fun _ => 0,fun _ => ⟨Nat.zero_le _,Nat.zero_le _⟩,by simp,by simp,Or.inl h⟩
  have hc : 2*p ≤ ∑ v, min (b v) p := by
    refine le_trans (b := ∑ _ : V, min t p) ?_
      (sum_le_sum fun v _ => min_le_min_right _ (hb v).1)
    rw [sum_const,card_univ,Nat.nsmul_eq_mul]
    rcases le_total t p with h'|h'
    · rw [min_eq_left h', Nat.mul_comm (Fintype.card V) t]
      omega
    · rw [min_eq_right h']
      exact Nat.mul_le_mul_right _ hm
  obtain ⟨r,hr,he⟩ := fill _ _ hc
  exact ⟨r,fun v => le_min_iff.mp (hr v),by omega,he.le,Or.inr he⟩

private theorem seed (A : V → Finset C) (hm : 2 ≤ Fintype.card V)
    (ht : 2*M ≤ t * Fintype.card V) (hb : ∀ v, t ≤ b v ∧ b v ≤ M)
    (hk : ∀ v, (univ \ A v).card ≤ k)
    (hs : ∀ c ∈ odds A, k + 2*M ≤ t * (column A c).card)
    (he : (∑ v, b v) = (odds A).card + 2*p) :
    ∃ Z : V → Finset C, (∀ v, Z v ⊆ A v ∧ (Z v).card ≤ b v) ∧
      (∀ c, (column Z c).card = (column A c).card % 2) ∧
      (∑ v, (b v - (Z v).card)) = 2*p ∧ (∀ v, b v - (Z v).card ≤ p) := by
  obtain ⟨r,hr,hM,hp,hcase⟩ := reserve hm ht hb p
  let cap := fun v => b v - r v
  have hcap (v) : cap v + r v = b v := Nat.sub_add_cancel (hr v).1
  have hc (S : Finset V) : (∑ v ∈ S, cap v) + (∑ v ∈ S, r v) = ∑ v ∈ S, b v := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => hcap v
  have h₁ : ∀ c ∈ odds A, k ≤ ∑ v ∈ column A c, cap v := by
    intro c h
    have hv := sum_le_sum (s := column A c) fun v _ => (hb v).1
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hv
    have ha := (hs c h).trans hv
    have h' := (sum_le_sum_of_subset (subset_univ (column A c))).trans hM
    have := hc (column A c)
    omega
  have h₂ : (odds A).card ≤ ∑ v, cap v := by have := hc univ; omega
  have hk' (v) : (odds A \ A v).card ≤ k :=
    (card_le_card (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))).trans (hk v)
  obtain ⟨Z,hZ,hcol⟩ := one_per_column cap hk' h₁ h₂
  have hz (v) : (Z v).card ≤ b v := (hZ v).2.trans (Nat.sub_le _ _)
  have hzsum : (∑ v, (Z v).card) = (odds A).card := by
    rw [← total_columns]
    simp_rw [hcol]
    rw [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  have hsum : (∑ v, (b v - (Z v).card)) = 2*p := by
    rw [sum_tsub_distrib univ (fun v _ => hz v),hzsum,he,Nat.add_sub_cancel_left]
  refine ⟨Z,fun v => ⟨(hZ v).1,hz v⟩,?_,hsum,?_⟩
  · intro c
    rw [hcol]
    simp only [odds,mem_filter,mem_univ,true_and]
    split <;> omega
  · intro v
    rcases hcase with h|h
    · exact (Nat.sub_le _ _).trans ((hb v).2.trans h)
    have hres (x) : r x ≤ b x - (Z x).card := by
      have := (hZ x).2
      have := hcap x
      omega
    have h₃ := sum_le_sum (s := univ.erase v) fun x _ => hres x
    have h₄ := sum_erase_add _ r (mem_univ v)
    have h₅ := sum_erase_add _ (fun x => b x - (Z x).card) (mem_univ v)
    have := (hr v).2
    omega

/-- Finite form of the parity lemma. M bounds the omission demands,
k bounds absent colours per vertex, L is a lower bound on the remaining
common choices per pair, and q is the quota of pairs per colour. -/
theorem adjust (A : V → Finset C) (hm : 2 ≤ Fintype.card V)
    (ht : 2*M ≤ t * Fintype.card V) (hb : ∀ v, t ≤ b v ∧ b v ≤ M)
    (hk : ∀ v, (univ \ A v).card ≤ k)
    (hs : ∀ c ∈ odds A, k + 2*M ≤ t * (column A c).card)
    (he : (∑ v, b v) = (odds A).card + 2*p)
    (hl : L + 2*k + 2*M ≤ Fintype.card C) (hq : p ≤ L*q) :
    ∃ D : V → Finset C, (∀ v, D v ⊆ A v ∧ (D v).card + b v = (A v).card) ∧
      ∀ c, (column D c).card % 2 = 0 ∧
        (column A c).card ≤ (column D c).card + (2*q+1) := by
  obtain ⟨Z,hZ,hcol,hsum,hb'⟩ := seed A hm ht hb hk hs he
  let T := fun v => A v \ Z v
  let d := fun v => b v - (Z v).card
  have ht' (v) : (univ \ T v).card ≤ k + (Z v).card := by
    have h : univ \ T v ⊆ (univ \ A v) ∪ Z v := by
      intro c hc
      simp only [T,mem_sdiff,mem_union] at *
      tauto
    exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_right (hk v) _))
  have ha (v w) (_ : v ≠ w) : d v + d w + L ≤ (T v ∩ T w).card := by
    have hsub : univ \ (T v ∩ T w) ⊆ (univ \ T v) ∪ (univ \ T w) := by
      intro c hc
      simp only [mem_sdiff,mem_inter,mem_union] at *
      tauto
    have h₁ := (card_le_card hsub).trans (card_union_le _ _)
    have h₂ := card_sdiff_of_subset (subset_univ (T v ∩ T w))
    rw [card_univ] at h₂
    have h₃ := ht' v
    have h₄ := ht' w
    have h₅ := (hb v).2
    have h₆ := (hb w).2
    have h₇ := (hZ v).2
    have h₈ := (hZ w).2
    unfold d
    omega
  obtain ⟨R,hR,hRc⟩ := pair_omissions T hsum hb' ha hq
  have hdiff (U B : V → Finset C) (h : ∀ v, B v ⊆ U v) (c : C) :
      (column (fun v => U v \ B v) c).card + (column B c).card = (column U c).card := by
    have h₁ : column B c ⊆ column U c :=
      fun x hx => mem_column.mpr (h x (mem_column.mp hx))
    have h₂ : column (fun v => U v \ B v) c = column U c \ column B c := by ext; simp
    rw [h₂,card_sdiff_of_subset h₁,Nat.sub_add_cancel (card_le_card h₁)]
  refine ⟨fun v => T v \ R v,fun v => ⟨sdiff_subset.trans sdiff_subset,?_⟩,?_⟩
  · have hu := card_le_card (hR v).1
    rw [card_sdiff_of_subset (hR v).1]
    have hh : (T v).card = (A v).card - (Z v).card := card_sdiff_of_subset (hZ v).1
    have hh₁ := card_le_card (hZ v).1
    have hh₂ := (hZ v).2
    have hh₃ := (hR v).2
    omega
  · intro c
    have hh : (column T c).card + (column Z c).card = (column A c).card :=
      hdiff A Z (fun v => (hZ v).1) c
    have h := hdiff T R (fun v => (hR v).1) c
    have := hcol c
    obtain ⟨h₁,h₂⟩ := hRc c
    omega

/-- The same assertion with the parity condition on the original incidence count. -/
theorem adjust_of_even (A : V → Finset C) (hm : 2 ≤ Fintype.card V)
    (ht : 2*M ≤ t * Fintype.card V) (hb : ∀ v, t ≤ b v ∧ b v ≤ M)
    (hk : ∀ v, (univ \ A v).card ≤ k)
    (hs : ∀ c ∈ odds A, k + 2*M ≤ t * (column A c).card)
    (hb' : (odds A).card ≤ ∑ v, b v)
    (hpar : (∑ v, b v) % 2 = (∑ c, (column A c).card) % 2)
    (hl : L + 2*k + 2*M ≤ Fintype.card C)
    (hq : (∑ v, b v) - (odds A).card ≤ 2*(L*q)) :
    ∃ D : V → Finset C, (∀ v, D v ⊆ A v ∧ (D v).card + b v = (A v).card) ∧
      ∀ c, (column D c).card % 2 = 0 ∧
        (column A c).card ≤ (column D c).card + (2*q+1) := by
  let r := ((∑ v, b v) - (odds A).card) / 2
  have he : (∑ v, b v) = (odds A).card + 2*r := by
    have := odd_total A
    unfold r
    omega
  exact adjust A hm ht hb hk hs he hl (by unfold r; omega)

end ListEFL.Parity
end Parity

section Demands
/-! # Exact demands and temporary colours

Here D v is the set of colours demanded at v. Its columns are the sets
D_c of the manuscript. Temporary colours belong to a separate type.
-/

namespace ListEFL.Demands
open Finset Orientation Parity Reserve

variable {I V B : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] (H : I → Finset V) (D : V → Finset B) (W : I → Finset B)

def Exact : Prop :=
  ∃ f : I → B, (∀ i, f i ∈ W i) ∧
    (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
    ∀ v c, c ∈ D v ↔ ∃ i, v ∈ H i ∧ f i = c

/-- A finite instance of the conclusion needed from Theorem 8.2,
specialised to exactly N colours. The vertex and incidence tolerances
are integers. The proposition is an input to the reduction below. -/
def Dense (V : Type) [Fintype V] [DecidableEq V] (t N u w : ℕ) : Prop :=
  ∀ (I B : Type) [Fintype I] [Fintype B] [DecidableEq B]
    (H : I → Finset V) (D : V → Finset B) (W : I → Finset B),
    Fintype.card B = N → (∀ i, (H i).card = 2) →
    (∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
    (∀ v, deg H v = (D v).card) →
    (∀ c, (column D c).card % 2 = 0 ∧ Fintype.card V ≤ (column D c).card + u) →
    (∀ v, N ≤ (D v).card + w) →
    (∀ i, N ≤ (W i).card + w) →
    (∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w) →
    Exact H D W

variable {k E M L q : ℕ}

/-- Supply all remaining demands with temporary colours. The parity
of the omissions follows from the handshake identity and the even
columns of the original demands. -/
theorem augment (hH : ∀ i, (H i).card = 2)
    (he : ∀ c, (column D c).card % 2 = 0)
    (hm : 2 ≤ Fintype.card V) (hM : 2*M ≤ E * Fintype.card V)
    (hk : k ≤ E * Fintype.card V)
    (hb : ∀ v, deg H v + E ≤ (D v).card + k ∧ (D v).card + k ≤ deg H v + M)
    (hl : L + 2*M ≤ k) (hq : Fintype.card V * M ≤ 2*(L*q)) :
    ∃ Z : V → Finset (Fin k), (∀ v, (D v).card + (Z v).card = deg H v) ∧
      ∀ c, (column Z c).card % 2 = 0 ∧
        Fintype.card V ≤ (column Z c).card + (2*q+1) := by
  let A : V → Finset (Fin k) := fun _ => univ
  let b (v) := (D v).card + k - deg H v
  have hb' (v) : E ≤ b v ∧ b v ≤ M := by
    obtain ⟨h1,h2⟩ := hb v
    unfold b
    omega
  have hcol (c) : (column A c).card = Fintype.card V := by simp [column,A]
  have hne : (odds A).card ≤ ∑ v, b v := by
    have hh := sum_le_sum (s := univ) fun v _ => (hb' v).1
    rw [sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm] at hh
    exact (card_le_univ _).trans ((Fintype.card_fin k).le.trans (hk.trans hh))
  have hp : (∑ v, b v) % 2 = (∑ c, (column A c).card) % 2 := by
    have hd : 2 ∣ ∑ v, (D v).card := by
      rw [← total_columns]
      exact dvd_sum fun c _ => Nat.dvd_iff_mod_eq_zero.mpr (he c)
    have hh : ∑ v, (b v + deg H v) = ∑ v, ((D v).card + (A v).card) := by
      refine sum_congr rfl fun v _ => ?_
      have := (hb v).1
      simp only [b,A,card_univ,Fintype.card_fin]
      omega
    rw [sum_add_distrib,sum_add_distrib,handshake H hH] at hh
    rw [total_columns]
    omega
  have hquota : (∑ v, b v) - (odds A).card ≤ 2*(L*q) := by
    have hh := sum_le_sum (s := univ) fun v _ => (hb' v).2
    rw [sum_const,Nat.nsmul_eq_mul,card_univ] at hh
    exact (Nat.sub_le _ _).trans (hh.trans hq)
  obtain ⟨Z,hZ,hz⟩ := adjust_of_even (k := 0) A hm hM hb' (by simp [A])
    (fun c _ => by rw [hcol,Nat.zero_add]; exact hM)
    hne hp (L := L) (by simpa using hl) hquota
  refine ⟨Z,fun v => ?_,fun c => by simpa only [hcol] using hz c⟩
  have hv := (hZ v).2
  simp only [A,card_univ,Fintype.card_fin,b] at hv
  have := (hb v).1
  omega

/-- The remaining rows form S, including all previously reserved rows.
Only original colours occur outside S. -/
def Partial [DecidableEq I] (R : Finset I) : Prop :=
  ∃ S : Finset I, R ⊆ S ∧ ∃ f : ∀ i, i ∉ S → B,
    (∀ i hi, f i hi ∈ W i) ∧
    (∀ i hi j hj, i ≠ j → (H i ∩ H j).Nonempty → f i hi ≠ f j hj) ∧
    ∀ v c, c ∈ D v ↔ ∃ i, ∃ hi : i ∉ S, v ∈ H i ∧ f i hi = c

variable [DecidableEq I] (R : Finset I)

omit [Fintype V] [Fintype B] [DecidableEq B] in
theorem discard (Z : V → Finset (Fin k))
    (h : Exact (fun i : ↥Rᶜ => H i.val) (fun v => (D v).disjSum (Z v))
      (fun i => (W i.val).disjSum univ)) : Partial H D W R := by
  classical
  obtain ⟨g,hg,hg',hd⟩ := h
  let used (i : I) := ∃ hi : i ∈ Rᶜ, ∃ c, g ⟨i,hi⟩ = Sum.inl c
  let S := univ.filter fun i => ¬ used i
  have hs (i) : i ∉ S ↔ used i := by simp [S]
  have hsub : R ⊆ S := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun ⟨h,_,_⟩ => mem_compl.mp h hi⟩
  have hmem (i) (hi : i ∉ S) : i ∈ Rᶜ := mem_compl.mpr fun h => hi (hsub h)
  let a (i) (hi : i ∉ S) : ↥Rᶜ := ⟨i,hmem i hi⟩
  have he (i) (hi : i ∉ S) : ∃ c, g (a i hi) = Sum.inl c := ((hs i).mp hi).choose_spec
  choose f hf using he
  refine ⟨S,hsub,f,?_,?_,?_⟩
  · intro i hi
    have := hg (a i hi)
    rw [hf,inl_mem_disjSum] at this
    exact this
  · intro i hi j hj hne hmeet h'
    apply hg' (a i hi) (a j hj) (fun e => hne (congrArg Subtype.val e)) hmeet
    rw [hf i hi,hf j hj,h']
  · intro v c
    rw [← inl_mem_disjSum (t := Z v),hd]
    constructor
    · rintro ⟨i,hi,heq⟩
      have hh := (hs i.val).mpr ⟨i.property,c,heq⟩
      exact ⟨i.val,hh,hi,Sum.inl.inj ((hf _ hh).symm.trans heq)⟩
    · rintro ⟨i,hi,hv,rfl⟩
      exact ⟨a _ hi,hv,hf _ hi⟩

variable {t N u w : ℕ}

/-- Apply the dense demand theorem only to the nonreserved graph. -/
theorem select_common (ha : Dense V t N u w)
    (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hn : Fintype.card B + k = N)
    (he : ∀ c, (column D c).card % 2 = 0 ∧ Fintype.card V ≤ (column D c).card + u)
    (hw : ∀ i, Fintype.card B ≤ (W i).card + w)
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (hm : 2 ≤ Fintype.card V) (hM : 2*M ≤ E * Fintype.card V)
    (hk : k ≤ E * Fintype.card V)
    (hb : ∀ v, degree H Rᶜ v + E ≤ (D v).card + k ∧
      (D v).card + k ≤ degree H Rᶜ v + M ∧ N ≤ degree H Rᶜ v + w)
    (hl : L + 2*M ≤ k) (hq : Fintype.card V * M ≤ 2*(L*q)) (hu : 2*q+1 ≤ u) :
    Partial H D W R := by
  let G := fun i : ↥Rᶜ => H i.val
  have hG (i) : (G i).card = 2 := hH _
  have hd (v) : deg G v = degree H Rᶜ v := restricted_degree H _ v
  obtain ⟨Z,hZ,hz⟩ := augment G D hG (fun c => (he c).1) hm hM hk
    (fun v => by rw [hd]; exact ⟨(hb v).1,(hb v).2.1⟩) hl hq
  apply discard H D W R Z
  apply ha _ _ _ _ _
  · rw [Fintype.card_sum,Fintype.card_fin,hn]
  · exact hG
  · intro x y hxy
    rw [restricted_card Rᶜ (fun i => x ∈ H i ∧ y ∈ H i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ Rᶜ))).trans (ht x y hxy)
  · intro v
    rw [card_disjSum,hZ]
  · intro c
    cases c with
    | inl c => simpa [column] using he c
    | inr c =>
      have ht' := (hz c).2.trans (Nat.add_le_add_left hu _)
      simpa [column] using And.intro (hz c).1 ht'
  · intro v
    rw [card_disjSum,hZ,hd]
    exact (hb v).2.2
  · intro i
    rw [card_disjSum,card_univ,Fintype.card_fin]
    have := hw i.val
    omega
  · intro v c hc
    cases c with
    | inl c =>
      simp only [inl_mem_disjSum] at hc ⊢
      rw [restricted_card Rᶜ (fun i => v ∈ H i ∧ c ∉ W i)]
      exact (card_le_card (filter_subset_filter _ (subset_univ Rᶜ))).trans (hx v c hc)
    | inr c => simp

end ListEFL.Demands
end Demands

section Exclusions
/-! # Simultaneous control of future exclusion sets

We weight each suffix estimate by its own blocked fraction. This
avoids rounding the length of an initial segment.
-/
namespace ListEFL.Exclusions
open Finset

variable {I C : Type} [DecidableEq C]

/-- Ordered double counting on suffixes, with equal ranks allowed. -/
theorem suffix_square (s : Finset I) (p : I → ℕ) (h : I → ℝ) (hh : ∀ e ∈ s, 0 ≤ h e) :
    (∑ e ∈ s, h e)^2 ≤
      2 * ∑ f ∈ s, h f * ∑ e ∈ s.filter (fun i => p f ≤ p i), h e := by
  let a (f e : I) := h f * if p f ≤ p e then h e else 0
  have hb (f : I) (hf : f ∈ s) (e : I) (he : e ∈ s) :
      h f * h e ≤ a f e + a e f := by
    unfold a
    have h₀ := mul_nonneg (hh e he) (hh f hf)
    split <;> split <;> first | omega | linarith
  have H := sum_le_sum (s := s) fun f hf => sum_le_sum (s := s) fun e he => hb f hf e he
  simp only [← mul_sum, ← sum_mul, sum_add_distrib] at H
  rw [sum_comm (f := fun f e => a e f)] at H
  simp only [sum_filter, sq, two_mul]
  simpa only [a, ← mul_sum] using H

/-- Fraction of a finite palette blocked at a specified receiver. -/
noncomputable def blocked (U T : Finset C) : ℝ :=
  ((U ∩ T).card : ℝ) / (U.card : ℝ)

theorem blocked_nonneg (U T : Finset C) : 0 ≤ blocked U T := by
  unfold blocked
  positivity

theorem blocked_le (U T : Finset C) : blocked U T ≤ 1 := by
  by_cases h : U.card = 0
  · simp [blocked,h]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))).mpr
    (by rw [one_mul]; exact_mod_cast card_le_card (inter_subset_left (s₁ := U) (s₂ := T)))

private theorem diff_bound (A F B : Finset C) (hb : B.card ≤ F.card)
    (hp : (F \ B).card ≤ (A \ B).card) :
    (A \ F).card ≤ 2 * (A \ B).card := by
  have h : A \ F ⊆ (A \ B) ∪ (B \ F) := by
    intro c hc
    simp only [mem_sdiff,mem_union] at *
    tauto
  have h₁ := (card_le_card h).trans (card_union_le _ _)
  have h₂ := card_sdiff_add_card_inter B F
  have h₃ := card_sdiff_add_card_inter F B
  rw [inter_comm F B] at h₃
  omega

private theorem compare (A F B T : Finset C) (hb : B.card < F.card)
    (hp : (F \ B).card ≤ (A \ B).card) :
    blocked (A \ B) T ≤ blocked (F \ B) T + 2 * blocked (A \ F) T := by
  have hF : 0 < (F \ B).card := lt_of_lt_of_le (Nat.sub_pos_of_lt hb) (le_card_sdiff _ _)
  have hA := lt_of_lt_of_le hF hp
  have hsub : (A \ B) ∩ T ⊆ ((F \ B) ∩ T) ∪ ((A \ F) ∩ T) := by
    intro c hc
    simp only [mem_sdiff,mem_union,mem_inter] at *
    tauto
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have h₁ : (↑((A \ B) ∩ T).card : ℝ) ≤ ↑((F \ B) ∩ T).card + ↑((A \ F) ∩ T).card := by
    exact_mod_cast hc
  unfold blocked
  have ha : (0 : ℝ) < (A \ B).card := by positivity
  refine (div_le_div_of_nonneg_right h₁ ha.le).trans ?_
  rw [add_div]
  refine add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast hp)) ?_
  by_cases hd : (A \ F).card = 0
  · simp [card_eq_zero.mp hd]
  have hd' := Nat.pos_of_ne_zero hd
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ ha (by positivity)).mpr
  have h₂ : (↑(A \ F).card : ℝ) ≤ 2 * ↑(A \ B).card := by
    exact_mod_cast diff_bound A F B hb.le hp
  linarith only [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) ((A \ F) ∩ T).card)]

variable {s : Finset I} {P T O : I → Finset C} {k q : ℕ}

theorem column_bound (hk : ∀ c, (s.filter fun e => c ∈ T e).card ≤ k)
    (U : Finset C) : (∑ e ∈ s, blocked U (T e)) ≤ ↑k := by
  have h := sum_cards_le s (fun e => U ∩ T e) U (fun e _ => inter_subset_left) (k := k)
    (fun c _ => le_trans (card_le_card (fun _ h => mem_filter.mpr
      ⟨(mem_filter.mp h).1,(mem_inter.mp (mem_filter.mp h).2).2⟩)) (hk c))
  by_cases hz : U.card = 0
  · simp [blocked,hz]
  have hp := Nat.pos_of_ne_zero hz
  unfold blocked
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h)

/-- The comparison test depends on the candidate and occupied sets alone. -/
noncomputable def test (s : Finset I) (P T : I → Finset C) : ℝ :=
  ∑ f ∈ s, ∑ e ∈ s, blocked (P e \ P f) (T e)

theorem simultaneous (hp : ∀ e ∈ s, (P e).card = q)
    (hk : ∀ c, (s.filter fun e => c ∈ T e).card ≤ k)
    (B : Finset C) (hb : B.card < q) :
    let H := ∑ e ∈ s, blocked (P e \ B) (T e)
    H ^ 2 ≤ 2 * k * H + 4 * test s P T := by
  let p := fun e => (P e \ B).card
  let h := fun e => blocked (P e \ B) (T e)
  have hs (f : I) (hf : f ∈ s) :
      h f * (∑ e ∈ s.filter (fun i => p f ≤ p i), h e) ≤
        h f * k + 2 * (∑ e ∈ s, blocked (P e \ P f) (T e)) := by
    have a : (∑ e ∈ s.filter (fun i => p f ≤ p i), h e) ≤ ↑k +
        2 * (∑ e ∈ s, blocked (P e \ P f) (T e)) := by
      refine le_trans ?_ (add_le_add_left (column_bound hk (P f \ B)) _)
      rw [mul_sum, ← sum_add_distrib]
      refine le_trans (sum_le_sum (s := s.filter (fun i => p f ≤ p i)) fun e he =>
        compare (P e) (P f) B (T e) (by rw [hp f hf]; exact hb) (mem_filter.mp he).2) ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e _ _ =>
        add_nonneg (blocked_nonneg _ _) (mul_nonneg (by norm_num) (blocked_nonneg _ _))
    refine (mul_le_mul_of_nonneg_left a (blocked_nonneg _ _)).trans ?_
    rw [mul_add]
    exact add_le_add_right (mul_le_of_le_one_left
      (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => blocked_nonneg _ _)) (blocked_le _ _)) _
  have hsum := sum_le_sum hs
  rw [sum_add_distrib, ← sum_mul, ← mul_sum] at hsum
  dsimp only
  refine (suffix_square s p h (fun e _ => blocked_nonneg _ _)).trans ?_
  unfold test
  unfold h at *
  linarith only [hsum]

private theorem one_deficit (P O B T : Finset C) (hs : P ⊆ O) (hb : B.card < P.card) :
    (↑(P.card - B.card - (O \ (B ∪ T)).card : ℕ) : ℝ) ≤
      (↑(P.card - B.card : ℕ) : ℝ) * blocked (P \ B) T := by
  have h := le_card_sdiff B P
  have hp : 0 < (P \ B).card := lt_of_lt_of_le (Nat.sub_pos_of_lt hb) h
  have h₁ : (P \ B) \ T ⊆ O \ (B ∪ T) := by
    intro c hc
    simp only [mem_sdiff,mem_union] at *
    exact ⟨hs hc.1.1, not_or.mpr ⟨hc.1.2,hc.2⟩⟩
  have hc := card_sdiff_add_card_inter (P \ B) T
  have hh := card_le_card h₁
  unfold blocked
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  norm_cast
  by_cases hz : P.card - B.card ≤ (O \ (B ∪ T)).card
  · rw [Nat.sub_eq_zero_of_le hz, zero_mul]
    exact Nat.zero_le _
  let r := P.card - B.card
  let d := (O \ (B ∪ T)).card
  change (r - d) * (P \ B).card ≤ r * ((P \ B) ∩ T).card
  have hd : d ≤ r := (lt_of_not_ge hz).le
  have he : r - d + d = r := Nat.sub_add_cancel hd
  have he' : (P \ B).card ≤ d + ((P \ B) ∩ T).card := by unfold d; omega
  nlinarith only [congrArg (fun z => z * (P \ B).card) he, Nat.mul_le_mul_left r he',
    Nat.mul_le_mul_right d h]

/-- If the total test is at most u² and each colour is blocked on at most
k rows, the shortfall is at most (2k + 2u) times the remaining demand.
The same hypothesis works for every later choice of B. -/
theorem future_exclusions (hp : ∀ e ∈ s, (P e).card = q) (ho : ∀ e ∈ s, P e ⊆ O e)
    (hk : ∀ c, (s.filter fun e => c ∈ T e).card ≤ k)
    {u : ℝ} (hu : 0 ≤ u) (ha : test s P T ≤ u^2)
    (B : Finset C) (hb : B.card < q) :
    (∑ e ∈ s, (↑(q - B.card - (O e \ (B ∪ T e)).card : ℕ) : ℝ)) ≤
      (↑(q - B.card : ℕ) : ℝ) * (2 * k + 2 * u) := by
  let H := ∑ e ∈ s, blocked (P e \ B) (T e)
  have hH : H^2 ≤ 2 * k * H + 4 * test s P T := simultaneous hp hk B hb
  have h : H ≤ 2 * k + 2 * u := by
    by_contra! h
    have hk' := Nat.cast_nonneg (α := ℝ) k
    have h' : 2 * u < H - 2 * k := by linarith
    have hh : 2 * u < H := by linarith
    nlinarith only [hH,ha,mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hh.le h'
      (by positivity) (by linarith : 0 < H)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  unfold H
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  simpa only [hp e he] using one_deficit (P e) (O e) B (T e) (ho e he)
    (by rw [hp e he]; exact hb)

end ListEFL.Exclusions
end Exclusions

section LocalLemma
/-! # A counting form of the lopsided local lemma -/
namespace ListEFL.Events
open Finset
variable {I Ω : Type} [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

def avoid (B : I → Finset Ω) (S : Finset I) : Finset Ω :=
  univ.filter fun x => ∀ i ∈ S, x ∉ B i

omit [DecidableEq I] in
private theorem avoid_mono (B : I → Finset Ω) {S T : Finset I} (h : T ⊆ S) :
    avoid B S ⊆ avoid B T := fun _ hx => mem_filter.mpr
      ⟨mem_univ _,fun i hi => (mem_filter.mp hx).2 i (h hi)⟩

private theorem avoid_add (B : I → Finset Ω) (S : Finset I) (i : I) :
    ((avoid B (insert i S)).card : ℝ) + ((avoid B S ∩ B i).card : ℝ) =
      (avoid B S).card := by
  have he : avoid B (insert i S) = avoid B S \ B i := by
    ext x
    simp [avoid,and_comm]
  rw [he,← Nat.cast_add,card_sdiff_add_card_inter]

/-- The hypothesis is the conditional bound after clearing denominators.
It also holds when the conditioning set is empty. -/
theorem avoidance (B : I → Finset Ω) (Γ : I → Finset I) (p w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i < 1)
    (hb : ∀ i, p i ≤ w i * ∏ j ∈ Γ i, (1 - w j))
    (hd : ∀ i S, i ∉ S → Disjoint S (Γ i) →
      ((avoid B S ∩ B i).card : ℝ) ≤ p i * (avoid B S).card)
    (S T : Finset I) (ht : T ⊆ S) :
    (∏ j ∈ S \ T, (1 - w j)) * (avoid B T).card ≤ ((avoid B S).card : ℝ) := by
  induction S using Finset.strongInductionOn generalizing T with
  | _ S ih =>
    by_cases hs : S ⊆ T
    · simp [Subset.antisymm hs ht]
    obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hs
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    let R := S.erase i
    let U := R \ Γ i
    have hu : U ⊆ R := sdiff_subset
    have hr : R ⊂ S := erase_ssubset hi
    have ht' : T ⊆ R := by
      intro j hj
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,ht hj⟩
    have hni : i ∉ R := notMem_erase _ _
    have hp : R \ U ⊆ Γ i := by
      intro j hj
      have := mem_sdiff.mp hj
      exact by_contra fun hn => this.2 (mem_sdiff.mpr ⟨this.1,hn⟩)
    have hprod : (∏ j ∈ Γ i, (1 - w j)) ≤ ∏ j ∈ R \ U, (1 - w j) :=
      prod_le_prod_of_subset_of_le_one₀ hp (fun j _ => sub_nonneg.mpr (hw j).2.le)
        (fun j _ _ => sub_le_self _ (hw j).1)
    have hbad : ((avoid B R ∩ B i).card : ℝ) ≤ w i * ((avoid B R).card : ℝ) := by
      have had := card_le_card (inter_subset_inter (avoid_mono B hu) (Subset.refl (B i)))
      calc
        _ ≤ ((avoid B U ∩ B i).card : ℝ) := by exact_mod_cast had
        _ ≤ _ := hd i U (fun h => hni (hu h)) disjoint_sdiff_self_left
        _ ≤ (w i * ∏ j ∈ R \ U, (1 - w j)) * (avoid B U).card :=
          mul_le_mul_of_nonneg_right ((hb i).trans (mul_le_mul_of_nonneg_left hprod
            (hw i).1)) (Nat.cast_nonneg _)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih R hr U hu) (hw i).1
    have hsum := avoid_add B R i
    have hinsert : insert i R = S := insert_erase hi
    rw [hinsert] at hsum
    have he : S \ T = insert i (R \ T) := by
      rw [← hinsert]
      ext x
      simp only [mem_sdiff,mem_insert]
      by_cases h : x = i
      · simp [h,hi']
      · simp [h]
    rw [he,prod_insert (fun h => hni (mem_sdiff.mp h).1),mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_left (ih R hr T ht') (sub_nonneg.mpr (hw i).2.le))
    linarith

theorem local_lemma [Fintype I] [Nonempty Ω] (B : I → Finset Ω) (Γ : I → Finset I)
    (p w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i < 1)
    (hb : ∀ i, p i ≤ w i * ∏ j ∈ Γ i, (1 - w j))
    (hd : ∀ i S, i ∉ S → Disjoint S (Γ i) →
      ((avoid B S ∩ B i).card : ℝ) ≤ p i * (avoid B S).card) :
    ∃ x, ∀ i, x ∉ B i := by
  have h := avoidance B Γ p w hw hb hd univ ∅ (empty_subset _)
  have he : avoid B ∅ = univ := by ext; simp [avoid]
  rw [he,card_univ,sdiff_empty] at h
  have hp := lt_of_lt_of_le (mul_pos (prod_pos (fun i _ => sub_pos.mpr (hw i).2))
    (Nat.cast_pos.mpr (Fintype.card_pos (α := Ω)))) h
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact ⟨x,by simpa [avoid] using hx⟩

end ListEFL.Events
end LocalLemma

section Permutation
/-! # Avoiding specified images in products of permutations

An event prescribes at most one position in each permutation. The alphabets
may have different sizes. We count fibres by undoing the forced swaps.
-/
namespace ListEFL.Permutations
open Finset
variable {I A : Type} [DecidableEq I] [Fintype A] [DecidableEq A]
  {X : A → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

abbrev Outcome (X : A → Type) := ∀ a, Equiv.Perm (X a)

def bad (S : I → Finset A) (u v : I → ∀ a, X a) (i : I) : Finset (Outcome X) :=
  univ.filter fun σ => ∀ a ∈ S i, σ a (u i a) = v i a

private def choices (S : Finset A) (u : ∀ a, X a) :=
  Fintype.piFinset fun a => if a ∈ S then univ else {u a}

private def switch (u z : ∀ a, X a) (σ : Outcome X) : Outcome X :=
  fun a => (Equiv.swap (u a) (z a)).trans (σ a)

omit [∀ a, Fintype (X a)] [Fintype A] [DecidableEq A] in
private theorem undo (u z : ∀ a, X a) (σ : Outcome X) :
    switch u z (switch u z σ) = σ := by
  funext a
  ext x
  simp only [switch,Equiv.trans_apply,Equiv.swap_apply_self]

omit [∀ a, DecidableEq (X a)] in
private theorem pos {S : Finset A} {u z : ∀ a, X a} (h : z ∈ choices S u)
    {a : A} (ha : a ∉ S) : z a = u a := by
  simpa [ha] using Fintype.mem_piFinset.mp h a

variable (S : I → Finset A) (u v : I → ∀ a, X a) (Γ : I → Finset I)

omit [DecidableEq I] in
private theorem recover (i : I) {σ τ : Outcome X} {z z' : ∀ a, X a}
    (hσ : σ ∈ bad S u v i) (hτ : τ ∈ bad S u v i)
    (hz : z ∈ choices (S i) (u i)) (hz' : z' ∈ choices (S i) (u i))
    (he : switch (u i) z σ = switch (u i) z' τ) : σ = τ ∧ z = z' := by
  have h : z = z' := by
    funext a
    by_cases ha : a ∈ S i
    · apply (switch (u i) z σ a).injective
      have h₁ : switch (u i) z σ a (z a) = v i a := by
        simpa only [switch,Equiv.trans_apply,Equiv.swap_apply_right] using
          (mem_filter.mp hσ).2 a ha
      rw [h₁,he]
      simpa only [switch,Equiv.trans_apply,Equiv.swap_apply_right] using
        ((mem_filter.mp hτ).2 a ha).symm
    · exact (pos hz ha).trans (pos hz' ha).symm
  subst z'
  have := congrArg (switch (u i) z) he
  rw [undo,undo] at this
  exact ⟨this,rfl⟩

omit [DecidableEq I] in
theorem count (hΓ : ∀ i j, j ≠ i → j ∉ Γ i → ∀ a ∈ S i, a ∈ S j →
      u j a ≠ u i a ∧ v j a ≠ v i a)
    (i : I) (T : Finset I) (hi : i ∉ T) (ht : Disjoint T (Γ i)) :
    (Events.avoid (bad S u v) T ∩ bad S u v i).card * (∏ a ∈ S i, Fintype.card (X a)) ≤
      (Events.avoid (bad S u v) T).card := by
  let Z := choices (S i) (u i)
  have hz : Z.card = ∏ a ∈ S i, Fintype.card (X a) := by
    unfold Z choices
    rw [Fintype.card_piFinset]
    have he (a : A) : (if a ∈ S i then (univ : Finset (X a)) else {u i a}).card =
        if a ∈ S i then Fintype.card (X a) else 1 := by split <;> simp
    simp_rw [he]
    rw [prod_ite_mem,univ_inter]
  rw [← hz,← card_product]
  refine card_le_card_of_injOn (fun p => switch (u i) p.2 p.1) ?_ ?_
  · rintro ⟨σ,z⟩ hp
    obtain ⟨hσ,hz⟩ := mem_product.mp hp
    obtain ⟨havoid,hB⟩ := mem_inter.mp hσ
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj hb
    apply (mem_filter.mp havoid).2 j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a ha
    have he : σ a (Equiv.swap (u i a) (z a) (u j a)) = v j a :=
      (mem_filter.mp hb).2 a ha
    by_cases h : a ∈ S i
    · obtain ⟨hu,hv⟩ := hΓ i j (by rintro rfl; contradiction)
        (disjoint_left.mp ht hj) a h ha
      have hne : u j a ≠ z a := by
        intro h'
        rw [h',Equiv.swap_apply_right] at he
        exact hv (he.symm.trans ((mem_filter.mp hB).2 a h))
      rwa [Equiv.swap_apply_of_ne_of_ne hu hne] at he
    · have heq : z a = u i a := pos hz h
      rw [heq] at he
      simpa using he
  · rintro ⟨σ,z⟩ hσ ⟨τ,z'⟩ hτ he
    obtain ⟨hσ,hz⟩ := mem_product.mp hσ
    obtain ⟨hτ,hz'⟩ := mem_product.mp hτ
    obtain ⟨h₁,h₂⟩ := recover S u v i (mem_inter.mp hσ).2 (mem_inter.mp hτ).2 hz hz' he
    exact Prod.ext h₁ h₂

/-- The local lemma for specified images on different coordinates, with
an alphabet depending on the coordinate and no bound on the family size. -/
theorem exists_permutations [Fintype I] (w : I → ℝ)
    (hΓ : ∀ i j, j ≠ i → j ∉ Γ i → ∀ a ∈ S i, a ∈ S j →
      u j a ≠ u i a ∧ v j a ≠ v i a)
    (hw : ∀ i, 0 ≤ w i ∧ w i < 1)
    (hb : ∀ i, (↑(∏ a ∈ S i, Fintype.card (X a)) : ℝ)⁻¹ ≤
      w i * ∏ j ∈ Γ i, (1 - w j)) :
    ∃ σ : ∀ a, Equiv.Perm (X a), ∀ i, ∃ a ∈ S i, σ a (u i a) ≠ v i a := by
  have hd (i : I) (T : Finset I) (hi : i ∉ T) (ht : Disjoint T (Γ i)) :
      ((Events.avoid (bad S u v) T ∩ bad S u v i).card : ℝ) ≤
        (↑(∏ a ∈ S i, Fintype.card (X a)) : ℝ)⁻¹ *
          (Events.avoid (bad S u v) T).card := by
    have hp : 0 < (↑(∏ a ∈ S i, Fintype.card (X a)) : ℝ) :=
      Nat.cast_pos.mpr (prod_pos fun a _ => Fintype.card_pos_iff.mpr ⟨u i a⟩)
    rw [le_inv_mul_iff₀ hp,mul_comm]
    exact_mod_cast count S u v Γ hΓ i T hi ht
  obtain ⟨σ,hσ⟩ := Events.local_lemma (bad S u v) Γ _ w hw hb hd
  exact ⟨σ,fun i => by simpa [bad] using hσ i⟩

end ListEFL.Permutations
end Permutation

section Loads
/-! # The permutation estimate in the proof of Lemma 10.2

The alphabets can have different sizes. Each forbidden event uses one or
two coordinates. At each position and each symbol we count forbidden
single images. At each specified image we count two-coordinate events.
-/

namespace ListEFL.Permutations
open Finset

variable {I A : Type} [DecidableEq I] [Fintype I] [DecidableEq A]
  {X : A → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]

omit [Fintype I] in
theorem product_bound (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i < 1) (s : Finset I) :
    1 - ∑ i ∈ s, w i ≤ ∏ i ∈ s, (1 - w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    have hp := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hw i).2.le)
    have hq := mul_nonneg (hw i).1 (sum_nonneg (s := s) fun j _ => (hw j).1)
    linarith

omit [Fintype I] [DecidableEq I] in
private theorem cover {B : Type} (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset I) (T : Finset B) (f : B → Finset I)
    (hf : ∀ i ∈ s, ∃ b ∈ T, i ∈ f b) :
    ∑ i ∈ s, w i ≤ ∑ b ∈ T, ∑ i ∈ f b, w i := by
  classical
  have h (i) (hi : i ∈ s) : w i ≤ ∑ b ∈ T, if i ∈ f b then w i else 0 := by
    obtain ⟨b,hb,hi⟩ := hf i hi
    simpa only [ite_eq_left hi] using (single_le_sum
      (f := fun b => if i ∈ f b then w i else 0) (fun b _ => by split <;> simp [hw]) hb)
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2) (fun i _ _ => hw i)

variable (S : I → Finset A) (u v : I → ∀ a, X a)

def loads (S : I → Finset A) (u : I → ∀ a, X a) (a : A) (x : X a) :=
  univ.filter fun i => a ∈ S i ∧ u i a = x

def singles (S : I → Finset A) (u : I → ∀ a, X a) (a : A) (x : X a) :=
  (loads S u a x).filter fun i => (S i).card = 1

def doubles (S : I → Finset A) (u v : I → ∀ a, X a) (a : A) (x y : X a) :=
  (loads S u a x).filter fun i => (S i).card ≠ 1 ∧ v i a = y

private def size (X : A → Type) [∀ a, Fintype (X a)] (s : Finset A) :=
  ∏ a ∈ s, Fintype.card (X a)

private noncomputable def wt (X : A → Type) [∀ a, Fintype (X a)] (s : Finset A) : ℝ :=
  2 / size X s

variable {K r d : ℕ}

omit [DecidableEq I] [∀ a, DecidableEq (X a)] in
private theorem size_ge (hK : 1 ≤ K) (hX : ∀ a, K ≤ Fintype.card (X a))
    {s : Finset A} {a : A} (ha : a ∈ s) :
    Fintype.card (X a) ≤ size X s ∧
    (s.card ≠ 1 → Fintype.card (X a) * K ≤ size X s) := by
  have hp (T : Finset A) : 0 < size X T := by
    unfold size
    exact prod_pos fun b _ => Nat.lt_of_succ_le (hK.trans (hX b))
  have lower (T : Finset A) (b) (hb : b ∈ T) : Fintype.card (X b) ≤ size X T := by
    unfold size
    rw [← mul_prod_erase T _ hb]
    exact Nat.le_mul_of_pos_right _ (hp _)
  refine ⟨lower s a ha, fun h => ?_⟩
  obtain ⟨b,hb⟩ : (s.erase a).Nonempty := by
    rw [← card_pos,card_erase_of_mem ha]
    have := card_pos.mpr ⟨a,ha⟩
    omega
  unfold size
  rw [← mul_prod_erase s _ ha]
  exact Nat.mul_le_mul_left _ ((hX b).trans (lower _ b hb))

omit [DecidableEq I] in
private theorem mass (hK : 4 ≤ K) (hX : ∀ a, K ≤ Fintype.card (X a))
    (a : A) (x : X a) (h1 : (singles S u a x).card ≤ r)
    (h2 : ∀ y, (doubles S u v a x y).card ≤ d) :
    ∑ i ∈ loads S u a x, wt X (S i) ≤ 2 * (r + (d : ℝ)) / K := by
  let w (i : I) := wt X (S i)
  let n := Fintype.card (X a)
  have kp : 0 < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hn : (K : ℝ) ≤ n := by exact_mod_cast hX a
  have np := kp.trans_le hn
  have hpos (i : I) : 0 ≤ w i := by unfold w wt; positivity
  have hl (i) (hi : i ∈ loads S u a x) :=
    size_ge (show 1 ≤ K by omega) hX (mem_filter.mp hi).2.1
  have hs : ∑ i ∈ singles S u a x, w i ≤ r * (2 / (K : ℝ)) := by
    refine (sum_le_card_nsmul _ _ (2 / (K : ℝ)) ?_).trans ?_
    · intro i hi
      have h := (hl i (mem_filter.mp hi).1).1
      exact div_le_div_of_nonneg_left (by norm_num) kp (hn.trans (by exact_mod_cast h))
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)
  have ht (y : X a) : ∑ i ∈ doubles S u v a x y, w i ≤ d * (2 / ((n : ℝ) * K)) := by
    refine (sum_le_card_nsmul _ _ (2 / ((n : ℝ) * K)) ?_).trans ?_
    · intro i hi
      obtain ⟨hi,he,_⟩ := mem_filter.mp hi
      have h := (hl i hi).2 he
      exact div_le_div_of_nonneg_left (by norm_num) (mul_pos np kp) (by exact_mod_cast h)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h2 y) (by positivity)
  let D := (loads S u a x).filter fun i => (S i).card ≠ 1
  have hd : ∑ i ∈ D, w i ≤ ∑ y : X a, ∑ i ∈ doubles S u v a x y, w i := by
    apply cover w hpos
    intro i hi
    exact ⟨v i a,mem_univ _,mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,rfl⟩⟩
  change ∑ i ∈ loads S u a x, w i ≤ _
  rw [← sum_filter_add_sum_filter_not (loads S u a x) (fun i => (S i).card = 1)]
  refine (add_le_add hs (hd.trans (sum_le_sum fun y _ => ht y))).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  change (r : ℝ) * (2 / K) + n * (d * (2 / ((n : ℝ) * K))) ≤ _
  apply le_of_eq
  field_simp


/-- For a family of permutations, avoid single images and pairs of images.
The bounds on the number of forbidden positions and symbols can differ. -/
theorem sparse_images [Fintype A] {s : ℕ}
    (hK : 4 ≤ K) (hX : ∀ a, K ≤ Fintype.card (X a))
    (hbudget : 8 * (r + s + 2*d) ≤ K)
    (hS : ∀ i, (S i).Nonempty ∧ (S i).card ≤ 2)
    (hr : ∀ a x, (singles S u a x).card ≤ r)
    (hs : ∀ a y, (singles S v a y).card ≤ s)
    (hd : ∀ a x y, (doubles S u v a x y).card ≤ d) :
    ∃ σ : ∀ a, Equiv.Perm (X a), ∀ i, ∃ a ∈ S i, σ a (u i a) ≠ v i a := by
  let w (i : I) := wt X (S i)
  have hw (i : I) : 0 ≤ w i ∧ w i < 1 := by
    obtain ⟨a,ha⟩ := (hS i).1
    have h : (4 : ℝ) ≤ size X (S i) := by
      exact_mod_cast hK.trans ((hX a).trans (size_ge (by omega : 1 ≤ K) hX ha).1)
    unfold w wt
    exact ⟨by positivity,(div_lt_iff₀ (by linarith : (0 : ℝ) < size X (S i))).mpr (by linarith)⟩
  have hd' (a) (y x : X a) : (doubles S v u a y x).card ≤ d := by
    refine (card_le_card ?_).trans (hd a x y)
    intro i hi
    obtain ⟨hi,h1,h2⟩ := mem_filter.mp hi
    obtain ⟨hu,ha,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,ha,h2⟩,h1,he⟩
  let F (i : I) (a : A) := loads S u a (u i a) ∪ loads S v a (v i a)
  let Γ (i : I) := (S i).biUnion (F i)
  have hp (i) := (hw i).1
  have hF (i) (a) : ∑ j ∈ F i a, w j ≤ 1/4 := by
    let R := loads S u a (u i a)
    let T := loads S v a (v i a)
    have hun : ∑ j ∈ R ∪ T, w j + ∑ j ∈ R ∩ T, w j = ∑ j ∈ R, w j + ∑ j ∈ T, w j :=
      sum_union_inter
    have hnn := sum_nonneg (s := R ∩ T) fun j _ => hp j
    have hr' : ∑ j ∈ R, w j ≤ 2 * (r + (d : ℝ)) / K :=
      mass S u v hK hX a _ (hr a _) (hd a _)
    have hs' : ∑ j ∈ T, w j ≤ 2 * (s + (d : ℝ)) / K :=
      mass S v u hK hX a _ (hs a _) (hd' a _)
    have hu : ∑ j ∈ F i a, w j ≤ ∑ j ∈ R, w j + ∑ j ∈ T, w j :=
      le_trans (le_add_of_nonneg_right hnn) hun.le
    refine (hu.trans (add_le_add hr' hs')).trans ?_
    rw [← add_div,div_le_iff₀ (by exact_mod_cast (show 0 < K by omega) : (0 : ℝ) < K)]
    have ht : (8 : ℝ) * (r + s + 2*(d : ℝ)) ≤ K := by exact_mod_cast hbudget
    linarith
  have hΓ (i) : ∑ j ∈ Γ i, w j ≤ 1/2 := by
    refine (cover w hp (Γ i) (S i) (F i) fun _ hj => mem_biUnion.mp hj).trans ?_
    refine (sum_le_card_nsmul _ _ (1/4 : ℝ) fun a _ => hF i a).trans ?_
    rw [nsmul_eq_mul]
    have ht : ((S i).card : ℝ) ≤ 2 := by exact_mod_cast (hS i).2
    linarith
  apply exists_permutations S u v Γ w _ hw
  · intro i
    have hhalf : (1 : ℝ)/2 ≤ ∏ j ∈ Γ i, (1 - w j) := by
      refine le_trans ?_ (product_bound w hw (Γ i))
      linarith [hΓ i]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hhalf (hp i))
    change (↑(size X (S i)) : ℝ)⁻¹ ≤ 2 / size X (S i) * (1/2)
    rw [div_eq_mul_inv]
    linarith
  · intro i j _ hj a ha hb
    constructor
    · intro he
      exact hj (mem_biUnion.mpr ⟨a,ha,mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hb,he⟩)⟩)
    · intro he
      exact hj (mem_biUnion.mpr ⟨a,ha,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hb,he⟩)⟩)

end ListEFL.Permutations
end Loads

section Conflicts
/-! # List assignments with forbidden pairs

Represent a conflict by an unordered pair of rows and one colour.
Using a set of rows counts each forbidden pair just once, including
when the second row is the row at which we are estimating a load.
-/

namespace ListEFL.Private
open Finset Permutations

variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [DecidableEq C] (o : I → V) (P : V → Finset C) (U : I → Finset C)
  (M : I → I → Prop)

private def issue (F : Finset I) (c : C) : Prop :=
  (∃ i, F = {i} ∧ c ∈ P (o i) ∧ c ∉ U i) ∨
  ∃ i j, F = {i,j} ∧ o i ≠ o j ∧ M i j ∧ c ∈ U i ∧ c ∈ U j

private noncomputable def events : Finset (Finset I × C) := by
  classical
  exact (univ ×ˢ (univ.biUnion P)).filter fun z => issue o P U M z.1 z.2

omit [DecidableEq V] in
private theorem mem_events {F : Finset I} {c : C} (hU : ∀ i, U i ⊆ P (o i)) :
    (F,c) ∈ events o P U M ↔ issue o P U M F c := by
  classical
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  refine mem_product.mpr ⟨mem_univ _,mem_biUnion.mpr ?_⟩
  rcases h with ⟨i,_,hc,_⟩ | ⟨i,_,_,_,_,hc,_⟩
  · exact ⟨o i,mem_univ _,hc⟩
  · exact ⟨o i,mem_univ _,hU i hc⟩

omit [Fintype I] [Fintype V] [DecidableEq C] in
private theorem classify (hm : ∀ i j, M i j → M j i)
    {F : Finset I} {c : C} (h : issue o P U M F c) {i} (hi : i ∈ F) :
    (F = {i} ∧ c ∈ P (o i) ∧ c ∉ U i ∧ (F.image o).card = 1) ∨
    ∃ j, F = {i,j} ∧ o i ≠ o j ∧ M i j ∧ c ∈ U i ∧ c ∈ U j ∧ (F.image o).card = 2 := by
  rcases h with ⟨k,rfl,hc,hn⟩ | ⟨k,j,rfl,hne,hkj,hc,hd⟩
  · obtain rfl := mem_singleton.mp hi
    exact Or.inl ⟨rfl,hc,hn,by simp⟩
  · have he : (({k,j} : Finset I).image o).card = 2 := by
      rw [image_insert,image_singleton,card_pair hne]
    rcases mem_insert.mp hi with rfl | hi
    · exact Or.inr ⟨j,rfl,hne,hkj,hc,hd,he⟩
    · obtain rfl := mem_singleton.mp hi
      exact Or.inr ⟨k,pair_comm _ _,hne.symm,hm _ _ hkj,hd,hc,he⟩

omit [Fintype I] [Fintype V] [DecidableEq C] [DecidableEq V] in
private theorem unique_row {F : Finset I} {c : C} (h : issue o P U M F c)
    {i j} (hi : i ∈ F) (hj : j ∈ F) (he : o i = o j) : i = j := by
  rcases h with ⟨k,rfl,_⟩ | ⟨k,l,rfl,hne,_⟩
  · exact (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm
  · simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | exact (hne he).elim | exact (hne he.symm).elim

omit [Fintype I] [Fintype V] [DecidableEq C] in
private theorem shape {F : Finset I} {c : C} (h : issue o P U M F c) :
    (F.image o).Nonempty ∧ (F.image o).card ≤ 2 := by
  rcases h with ⟨k,rfl,_⟩ | ⟨k,l,rfl,hne,_⟩
  · simp
  · rw [image_insert,image_singleton,card_pair hne]
    exact ⟨⟨o k,mem_insert_self _ _⟩,le_rfl⟩

omit [Fintype V] [DecidableEq I] [DecidableEq C] in
private theorem positions (hP : ∀ a, (P a).Nonempty)
    (hc : ∀ a, (univ.filter fun i => o i = a).card ≤ (P a).card) :
    ∃ p : ∀ a, I → ↥(P a), ∀ a i j, o i = a → o j = a → p a i = p a j → i = j := by
  classical
  let rows a := univ.filter fun i => o i = a
  have h (a) : Nonempty (↥(rows a) ↪ ↥(P a)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_coe]; exact hc a)
  let f a := (h a).some
  let g (a) : ↥(P a) := ⟨(hP a).choose,(hP a).choose_spec⟩
  refine ⟨fun a i => if hi : i ∈ rows a then f a ⟨i,hi⟩ else g a,?_⟩
  intro a i j hi hj he
  have hi' : i ∈ rows a := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hj' : j ∈ rows a := mem_filter.mpr ⟨mem_univ _,hj⟩
  simp only [dite_eq_left hi',dite_eq_left hj'] at he
  exact congrArg Subtype.val ((f a).injective he)

variable [DecidableRel M] {K r s d : ℕ}

set_option maxHeartbeats 1500000 in
/-- Choose one permitted colour per row, injectively within each owner
and avoiding equal colours across all pairs in the relation M. Unused
positions have no forbidden assignments. -/
theorem assign
    (hU : ∀ i, U i ⊆ P (o i)) (hm : ∀ i j, M i j → M j i)
    (hq : ∀ a, (univ.filter fun i => o i = a).card ≤ (P a).card)
    (hK : 4 ≤ K) (hP : ∀ a, K ≤ (P a).card)
    (hbudget : 8 * (r + s + 2*d) ≤ K)
    (hr : ∀ i, (P (o i) \ U i).card ≤ r)
    (hs : ∀ a, ∀ c ∈ P a, (univ.filter fun i => o i = a ∧ c ∉ U i).card ≤ s)
    (hd : ∀ i, ∀ c ∈ U i,
      (univ.filter fun j => o i ≠ o j ∧ M i j ∧ c ∈ U j).card ≤ d) :
    ∃ f : I → C, (∀ i, f i ∈ U i) ∧ ∀ i j, i ≠ j → o i = o j ∨ M i j → f i ≠ f j := by
  classical
  have hn (a) : (P a).Nonempty := card_pos.mp (lt_of_lt_of_le (by omega) (hP a))
  obtain ⟨p,hp⟩ := positions o P hn hq
  let E := events o P U M
  let S (z : ↥E) := z.val.1.image o
  have hi (z : ↥E) := (mem_events o P U M hU (F := z.val.1) (c := z.val.2)).mp z.property
  have H (z : ↥E) (a : V) : ∃ w : ↥(P a) × ↥(P a),
      ∀ i ∈ z.val.1, o i = a → w.1 = p a i ∧ w.2.val = z.val.2 := by
    by_cases ha : a ∈ S z
    · obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
      have hc : z.val.2 ∈ P (o i) := by
        rcases classify o P U M hm (hi z) hi' with ⟨_,hc,_⟩ | ⟨_,_,_,_,hc,_⟩
        · exact hc
        · exact hU i hc
      refine ⟨(p (o i) i,⟨z.val.2,hc⟩),fun j hj he => ?_⟩
      obtain rfl := unique_row o P U M (hi z) hj hi' he
      exact ⟨rfl,rfl⟩
    · let b : ↥(P a) := ⟨(hn a).choose,(hn a).choose_spec⟩
      exact ⟨(b,b),fun i h he => (ha (mem_image.mpr ⟨i,h,he⟩)).elim⟩
  choose w hw using H
  let u (z : ↥E) (a) := (w z a).1
  let v (z : ↥E) (a) := (w z a).2
  have hrow (a) (x : ↥(P a)) (z : ↥E) (hz : z ∈ loads S u a x) :
      ∃ i ∈ z.val.1, o i = a ∧ p a i = x := by
    obtain ⟨ha,he⟩ := (mem_filter.mp hz).2
    obtain ⟨i,h,h'⟩ := mem_image.mp ha
    exact ⟨i,h,h',((hw z a i h h').1.symm.trans he)⟩
  have onex (a) (x : ↥(P a)) : (singles S u a x).card ≤ r := by
    let T := singles S u a x
    rcases T.eq_empty_or_nonempty with h | ⟨z,hz⟩
    · exact (card_eq_zero.mpr h).le.trans (Nat.zero_le _)
    obtain ⟨i,_,ho,he⟩ := hrow a x z (mem_filter.mp hz).1
    have hx (z' : ↥E) (hz' : z' ∈ T) : z'.val.1 = {i} ∧ z'.val.2 ∈ P (o i) \ U i := by
      obtain ⟨h1,h2⟩ := mem_filter.mp hz'
      obtain ⟨j,hj,ho',he'⟩ := hrow a x z' h1
      obtain rfl := hp a i j ho ho' (he.trans he'.symm)
      rcases classify o P U M hm (hi z') hj with ⟨hf,hc,hc',_⟩ | ⟨_,_,_,_,_,_,hc⟩
      · exact ⟨hf,mem_sdiff.mpr ⟨hc,hc'⟩⟩
      · change (S z').card = 2 at hc
        omega
    refine (card_le_card_of_injOn (fun z' : ↥E => z'.val.2)
      (fun z' h => (hx z' h).2) ?_).trans (hr i)
    intro y hy y' hy' heq
    exact Subtype.ext (Prod.ext ((hx y hy).1.trans (hx y' hy').1.symm) heq)
  have oney (a) (y : ↥(P a)) : (singles S v a y).card ≤ s := by
    let T := univ.filter fun i => o i = a ∧ y.val ∉ U i
    have hh : (singles S v a y).image Subtype.val ⊆ T.image (fun i => ({i},y.val)) := by
      intro z hz
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
      obtain ⟨h1,h2⟩ := mem_filter.mp hz'
      obtain ⟨ha,he⟩ := (mem_filter.mp h1).2
      obtain ⟨i,h,h'⟩ := mem_image.mp ha
      have hc : y.val = z.val.2 := (congrArg Subtype.val he.symm).trans (hw z a i h h').2
      rcases classify o P U M hm (hi z) h with ⟨hf,_,hn',_⟩ | ⟨_,_,_,_,_,_,ht⟩
      · exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h',hc.symm ▸ hn'⟩,Prod.ext hf.symm hc⟩
      · change (S z).card = 2 at ht
        omega
    have := card_le_card hh
    rw [card_image_of_injective _ Subtype.val_injective] at this
    exact this.trans (card_image_le.trans (hs a _ y.property))
  have two (a) (x y : ↥(P a)) : (doubles S u v a x y).card ≤ d := by
    let T := doubles S u v a x y
    rcases T.eq_empty_or_nonempty with h | ⟨z,hz⟩
    · exact (card_eq_zero.mpr h).le.trans (Nat.zero_le _)
    obtain ⟨i,_,ho,he⟩ := hrow a x z (mem_filter.mp hz).1
    let B := univ.filter fun j => o i ≠ o j ∧ M i j ∧ y.val ∈ U j
    have hh (e : ↥E) (h : e ∈ T) :
        y.val ∈ U i ∧ e.val ∈ B.image (fun j => ({i,j},y.val)) := by
      obtain ⟨h1,h2,h3⟩ := mem_filter.mp h
      obtain ⟨i',hi',ho',he'⟩ := hrow a x e h1
      obtain rfl := hp a i i' ho ho' (he.trans he'.symm)
      have hc : y.val = e.val.2 := (congrArg Subtype.val h3.symm).trans (hw e a i hi' ho).2
      rcases classify o P U M hm (hi e) hi' with ⟨_,_,_,h4⟩ | ⟨j,hf,hne,hM,hu,hv,_⟩
      · exact (h2 h4).elim
      · refine ⟨hc.symm ▸ hu,mem_image.mpr ⟨j,?_,Prod.ext hf.symm hc⟩⟩
        exact mem_filter.mpr ⟨mem_univ _,hne,hM,hc.symm ▸ hv⟩
    have hsub : T.image Subtype.val ⊆ B.image (fun j => ({i,j},y.val)) := by
      intro e h
      obtain ⟨e,he',rfl⟩ := mem_image.mp h
      exact (hh e he').2
    have := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective] at this
    exact this.trans (card_image_le.trans (hd i _ (hh z hz).1))
  have hx (a) : K ≤ Fintype.card ↥(P a) := by rw [Fintype.card_coe]; exact hP a
  obtain ⟨σ,hσ⟩ := sparse_images S u v hK hx hbudget
    (fun z => shape o P U M (hi z)) onex oney two
  let f (i) := (σ (o i) (p (o i) i)).val
  have avoid (F : Finset I) (c : C) (h : issue o P U M F c) (hf : ∀ i ∈ F, f i = c) :
      False := by
    let z : ↥E := ⟨(F,c),(mem_events o P U M hU).mpr h⟩
    obtain ⟨a,ha,hn'⟩ := hσ z
    obtain ⟨i,h',rfl⟩ := mem_image.mp ha
    obtain ⟨h1,h2⟩ := hw z _ i h' rfl
    apply hn'
    apply Subtype.ext
    change (σ (o i) (w z (o i)).1).val = (w z (o i)).2.val
    rw [h1,h2]
    exact hf i h'
  have hf (i) : f i ∈ U i := by
    by_contra h
    exact avoid {i} (f i) (.inl ⟨i,rfl,(σ _ (p _ i)).property,h⟩) (by simp)
  refine ⟨f,hf,fun i j hne hj he => ?_⟩
  by_cases ho : o i = o j
  · unfold f at he
    rw [ho] at he
    exact hne (hp _ i j ho rfl ((σ _).injective (Subtype.ext he)))
  · apply avoid {i,j} (f i) (.inr ⟨i,j,rfl,ho,hj.resolve_left ho,hf i,he.symm ▸ hf j⟩)
    simp [he]

end ListEFL.Private
end Conflicts

section Private
/-! # Colouring the rows after the endpoint assignment in Lemma 10.2 -/
namespace ListEFL.Private
open Finset

variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [DecidableEq C] (H : I → Finset V) (P : V → Finset C) (L : I → Finset C)
  {t h a b l K : ℕ}

omit [DecidableEq I] in
private theorem other_owners
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hh : ∀ c, (univ.filter fun v => c ∈ P v).card ≤ h)
    {x : V} {c : C} (hc : c ∈ P x) (y : V) (T : Finset I)
    (hT : ∀ i ∈ T, y ∈ H i ∧ ∃ v ∈ H i, v ≠ y ∧ v ≠ x ∧ c ∈ P v) :
    T.card ≤ t * (h - 1) := by
  classical
  let W := (univ.filter fun v => c ∈ P v).erase x
  let F := fun v => univ.filter fun i => v ≠ y ∧ v ∈ H i ∧ y ∈ H i
  have hw : W.card ≤ h - 1 := by
    unfold W
    have hx : x ∈ univ.filter fun v => c ∈ P v := mem_filter.mpr ⟨mem_univ _,hc⟩
    rw [card_erase_of_mem hx]
    exact Nat.sub_le_sub_right (hh c) 1
  have hf (v) : (F v).card ≤ t := by
    by_cases he : v = y
    · simp [F,he]
    · exact (card_le_card fun i hi => mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hi).2.2⟩).trans (ht v y he)
  have hs : T ⊆ W.biUnion F := by
    intro i hi
    obtain ⟨hy,v,hv,hvy,hvx,hm⟩ := hT i hi
    exact mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨hvx,mem_filter.mpr ⟨mem_univ _,hm⟩⟩,
      mem_filter.mpr ⟨mem_univ _,hvy,hv,hy⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  refine (sum_le_sum fun v _ => hf v).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ hw

omit [Fintype I] [DecidableEq I] [Fintype V] in
private theorem receiver (o : I → V) (hH : ∀ i, (H i).card = 2)
    (ho : ∀ i, o i ∈ H i) : ∃ y : I → V, ∀ i, o i ≠ y i ∧ H i = {o i,y i} := by
  have h (i : I) : ∃ v, o i ≠ v ∧ H i = {o i,v} := by
    obtain ⟨v,w,hne,he⟩ := card_eq_two.mp (hH i)
    have hm := ho i
    rw [he,mem_insert,mem_singleton] at hm
    rcases hm with h | h
    · exact ⟨w,by rwa [h],by rw [he,h]⟩
    · exact ⟨v,by rw [h]; exact hne.symm,by rw [he,h,pair_comm]⟩
  exact Classical.axiomOfChoice h

/-- There may be several copies of the same pair and a colour can have
several owners. A row never receives a colour private at its receiver. -/
theorem colour (o : I → V)
    (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (ho : ∀ i, o i ∈ H i)
    (hq : ∀ v, (univ.filter fun i => o i = v).card ≤ (P v).card)
    (hK : 4 ≤ K) (hP : ∀ v, K ≤ (P v).card)
    (hh : ∀ c, (univ.filter fun v => c ∈ P v).card ≤ h)
    (hr : ∀ i, ∀ v ∈ H i, (P v \ L i).card ≤ a)
    (hs : ∀ v, ∀ c ∈ P v, (univ.filter fun i => v ∈ H i ∧ c ∉ L i).card ≤ b)
    (hl : ∀ i, ∀ v ∈ H i, ∀ w ∈ H i, v ≠ w → (P v ∩ P w).card ≤ l)
    (hbudget : 8 * (a + b + l + 3 * (t * (h - 1))) ≤ K) :
    ∃ f : I → C, (∀ i, f i ∈ L i ∧ f i ∈ P (o i) ∧
      ∀ v ∈ H i, v ≠ o i → f i ∉ P v) ∧
      ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  obtain ⟨y,hy⟩ := receiver H o hH ho
  have hm (i) : y i ∈ H i := by rw [(hy i).2]; simp
  let U (i) := (P (o i) ∩ L i) \ P (y i)
  let M (i j) := (H i ∩ H j).Nonempty
  have hU (i) : U i ⊆ P (o i) :=
    fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1
  have hM (i j) : M i j → M j i := by unfold M; rw [inter_comm]; exact id
  have hrow (i) : (P (o i) \ U i).card ≤ a + l := by
    have hsub : P (o i) \ U i ⊆ (P (o i) \ L i) ∪ (P (o i) ∩ P (y i)) := by
      intro c hc
      obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
      by_cases h : c ∈ L i
      · exact mem_union_right _ (mem_inter.mpr ⟨hc,by
          by_contra hf; exact hn (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hc,h⟩,hf⟩)⟩)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,h⟩)
    exact ((card_le_card hsub).trans (card_union_le _ _)).trans
      (Nat.add_le_add (hr _ _ (ho i)) (hl i _ (ho i) _ (hm i) (hy i).1))
  have hcol (v) (c) (hc : c ∈ P v) :
      (univ.filter fun i => o i = v ∧ c ∉ U i).card ≤ b + t * (h-1) := by
    let T := univ.filter fun i => o i = v ∧ c ∈ P (y i)
    have hT : T.card ≤ t * (h-1) := by
      apply other_owners H P ht hh hc v
      intro i hi
      obtain ⟨he,hc'⟩ := (mem_filter.mp hi).2
      rw [← he]
      exact ⟨ho i,y i,hm i,(hy i).1.symm,(hy i).1.symm,hc'⟩
    refine le_trans ?_ (Nat.add_le_add (hs v c hc) hT)
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro i hi
    obtain ⟨he,hn⟩ := (mem_filter.mp hi).2
    by_cases h : c ∈ P (y i)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he,h⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,he ▸ ho i,fun h' =>
        hn (mem_sdiff.mpr ⟨mem_inter.mpr ⟨he.symm ▸ hc,h'⟩,h⟩)⟩)
  have hconf (i) (c) (hc : c ∈ U i) :
      (univ.filter fun j => o i ≠ o j ∧ M i j ∧ c ∈ U j).card ≤ t * (h-1) := by
    apply other_owners H P ht hh (hU i hc) (y i)
    intro j hj
    obtain ⟨hne,⟨z,hz⟩,hc'⟩ := (mem_filter.mp hj).2
    obtain ⟨hi,hj'⟩ := mem_inter.mp hz
    have hne' : o j ≠ y i := by
      intro he
      exact (mem_sdiff.mp hc).2 (he ▸ hU j hc')
    refine ⟨?_,o j,ho j,hne',hne.symm,hU j hc'⟩
    rw [(hy i).2,mem_insert,mem_singleton] at hi
    rcases hi with rfl | h
    · rw [(hy j).2,mem_insert,mem_singleton] at hj'
      rcases hj' with h | h
      · exact (hne h).elim
      · exact ((mem_sdiff.mp hc').2 (h ▸ hU i hc)).elim
    · exact h ▸ hj'
  obtain ⟨f,hf,hf'⟩ := assign o P U M hU hM hq hK hP (by omega) hrow hcol hconf
  refine ⟨f,fun i => ⟨(mem_inter.mp (mem_sdiff.mp (hf i)).1).2,hU i (hf i),?_⟩,
    fun i j h h' => hf' i j h (.inr h')⟩
  intro v hv hne
  rw [(hy i).2,mem_insert,mem_singleton] at hv
  rw [hv.resolve_left hne]
  exact (mem_sdiff.mp (hf i)).2

end ListEFL.Private
end Private

section Finish
/-! # Completing a private list colouring

The hypotheses concern the actual remaining lists. Previously used names
may still occur on rows which are disjoint from their earlier uses.
-/

namespace ListEFL.Private
open Finset Orientation

variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq C]
  (H : I → Finset V) (P : V → Finset C) (L : I → Finset C)
  {t h a b l K : ℕ}

/-- The finite hypotheses used after deletion of all common assignments.
The endpoints are free to share private colours. -/
structure Bounds (H : I → Finset V) (P : V → Finset C) (L : I → Finset C)
    (t h a b l K : ℕ) : Prop where
  pairs : ∀ i, (H i).card = 2
  copies : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  lower : 4 ≤ K
  sizes : ∀ v, K ≤ (P v).card
  owners : ∀ c, (univ.filter fun v => c ∈ P v).card ≤ h
  row : ∀ i, ∀ v ∈ H i, (P v \ L i).card ≤ a
  column : ∀ v, ∀ c ∈ P v, (univ.filter fun i => v ∈ H i ∧ c ∉ L i).card ≤ b
  overlap : ∀ i, ∀ v ∈ H i, ∀ w ∈ H i, v ≠ w → (P v ∩ P w).card ≤ l
  budget : 8 * (a + b + l + 3 * (t * (h - 1))) ≤ K

/-- Besides the colouring, keep the assigned endpoint of every row. -/
def Finished (H : I → Finset V) (P : V → Finset C) (L : I → Finset C) : Prop :=
  ∃ (o : I → V) (f : I → C), (∀ i, o i ∈ H i ∧ f i ∈ L i ∧ f i ∈ P (o i) ∧
    ∀ v ∈ H i, v ≠ o i → f i ∉ P v) ∧
    ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j

variable {H P L}

theorem Bounds.of_owners (B : Bounds H P L t h a b l K)
    (hO : ∃ o : I → V, (∀ i, o i ∈ H i) ∧
      ∀ v, (univ.filter fun i => o i = v).card ≤ (P v).card) :
    Finished H P L := by
  classical
  obtain ⟨o,ho,hq⟩ := hO
  obtain ⟨f,hf,hf'⟩ := colour H P L o B.pairs B.copies ho hq B.lower B.sizes
    B.owners B.row B.column B.overlap B.budget
  exact ⟨o,f,fun i => ⟨ho i,hf i⟩,hf'⟩

theorem Bounds.hall (B : Bounds H P L t h a b l K)
    (hX : ∀ X : Finset V, inside H X ≤ ∑ v ∈ X, (P v).card) :
    Finished H P L :=
  B.of_owners (capacities H (fun v => (P v).card) hX)

theorem Bounds.half (B : Bounds H P L t h a b l K)
    (hb : ∀ v, deg H v ≤ 2 * (P v).card) : Finished H P L :=
  B.of_owners (half_degree H (fun v => (P v).card) B.pairs hb)

theorem Bounds.expand (B : Bounds H P L t h a b l K) {z d : ℕ}
    (hz : z ≤ K)
    (hl : Fintype.card I ≤ ∑ v, (P v).card)
    (hu : ∑ v, (P v).card ≤ Fintype.card I + Fintype.card V * z)
    (hb : ∀ v, deg H v + 2*z ≤ 2 * (P v).card + d ∧ 2 * (P v).card ≤ deg H v + d)
    (hc : ∀ X : Finset V, min X.card Xᶜ.card * d ≤ cut H X) :
    Finished H P L :=
  B.of_owners (with_surplus H (fun v => (P v).card) B.pairs
    (fun v => hz.trans (B.sizes v)) hl hu hb hc)

omit [Fintype V] [DecidableEq C] in
/-- The earlier rows need not be pairs. The remaining vertex set can be
smaller, provided incidence between remaining rows is respected. -/
theorem extend {J W : Type} [DecidableEq J] [DecidableEq W]
    (G : J → Finset W) (A : J → Finset C) (R : Finset J)
    (g : ∀ j, j ∉ R → C)
    (hg : ∀ j hj, g j hj ∈ A j)
    (hg' : ∀ i hi j hj, i ≠ j → (G i ∩ G j).Nonempty → g i hi ≠ g j hj)
    {F : ↥R → Finset V} {U : ↥R → Finset C}
    (hF : ∀ i j : ↥R, (G i.val ∩ G j.val).Nonempty → (F i ∩ F j).Nonempty)
    (hU : ∀ i : ↥R, U i ⊆ A i.val)
    (havoid : ∀ i : ↥R, ∀ j hj, (G i.val ∩ G j).Nonempty → g j hj ∉ U i)
    (hR : Finished F P U) :
    ∃ f : J → C, (∀ i, f i ∈ A i) ∧
      (∀ i j, i ≠ j → (G i ∩ G j).Nonempty → f i ≠ f j) ∧
      (∀ i hi, f i = g i hi) ∧ ∀ i : ↥R, ∃ v ∈ F i, f i.val ∈ P v := by
  obtain ⟨o,p,hp,hp'⟩ := hR
  let f (j : J) := if h : j ∈ R then p ⟨j,h⟩ else g j h
  have keep (j) (hj : j ∉ R) : f j = g j hj := dite_eq_right hj
  have use (i : ↥R) : f i.val = p i := dite_eq_left i.property
  have mix (i : ↥R) (j) (hj : j ∉ R) (he : (G i.val ∩ G j).Nonempty) :
      f i.val ≠ f j := by
    rw [use,keep _ hj]
    exact fun h => havoid i j hj he (h ▸ (hp i).2.1)
  refine ⟨f,?_,?_,keep,fun i => ⟨o i,(hp i).1,by rw [use]; exact (hp i).2.2.1⟩⟩
  · intro j
    by_cases hj : j ∈ R
    · rw [use ⟨j,hj⟩]
      exact hU _ (hp _).2.1
    · rw [keep _ hj]
      exact hg _ _
  · intro i j hne he
    by_cases hi : i ∈ R
    · by_cases hj : j ∈ R
      · rw [use ⟨i,hi⟩,use ⟨j,hj⟩]
        exact hp' _ _ (fun h => hne (congrArg Subtype.val h)) (hF _ _ he)
      · exact mix ⟨i,hi⟩ j hj he
    · by_cases hj : j ∈ R
      · exact (mix ⟨j,hj⟩ i hi (by rw [inter_comm]; exact he)).symm
      · rw [keep _ hi,keep _ hj]
        exact hg' _ _ _ _ hne he

end ListEFL.Private
end Finish
