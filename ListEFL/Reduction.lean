module

public import ListEFL.Statement
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

section Greedy
/-! # Extending partial colourings and reducing to critical lists -/

namespace ListEFL
open Finset
variable {n k t : ℕ} {ι C : Type} {H : ι → Finset (Fin n)}
  {s u : Finset ι} {L M : ι → Finset C}

theorem DegreeLE.mono (hs : DegreeLE H s k) (hu : u ⊆ s) : DegreeLE H u k :=
  fun x => le_trans (card_le_card (filter_subset_filter _ hu)) (hs x)

theorem CodegreeLE.mono (hs : CodegreeLE H s t) (hu : u ⊆ s) : CodegreeLE H u t :=
  fun x y hxy => le_trans (card_le_card (filter_subset_filter _ hu)) (hs x y hxy)

theorem Colourable.enlarge (hf : Colourable H s M) (hm : ∀ e ∈ s, M e ⊆ L e) :
    Colourable H s L := by
  obtain ⟨f, h, h'⟩ := hf
  exact ⟨f, fun i => hm _ i.property (h i), h'⟩

theorem Colourable.restrict (hf : Colourable H s L) (hu : u ⊆ s) :
    Colourable H u L := by
  obtain ⟨f, h, h'⟩ := hf
  let inc : ↥u → ↥s := fun i => ⟨i.val, hu i.property⟩
  exact ⟨fun i => f (inc i), fun i => h (inc i), fun i j hij =>
    h' (inc i) (inc j) (fun heq => hij (Subtype.ext (congrArg (fun z : ↥s => z.val) heq)))⟩

theorem colourable_empty (H : ι → Finset (Fin n)) (L : ι → Finset C) :
    Colourable H ∅ L := by
  refine ⟨fun i => False.elim (notMem_empty _ i.property), ?_, ?_⟩
  · exact fun i => False.elim (notMem_empty _ i.property)
  · exact fun i => False.elim (notMem_empty _ i.property)

/-- Lists can be truncated independently, even at parallel copies. -/
theorem truncate_lists (hl : ∀ e ∈ s, k ≤ (L e).card) :
    ∃ M : ι → Finset C, (∀ e, M e ⊆ L e) ∧ ∀ e ∈ s, (M e).card = k := by
  classical
  have aux : ∀ e, ∃ a ⊆ L e, e ∈ s → a.card = k := by
    intro e
    by_cases he : e ∈ s
    · obtain ⟨a, ha, h⟩ := exists_subset_card_eq (hl e he)
      exact ⟨a, ha, fun _ => h⟩
    · exact ⟨∅, empty_subset _, by simp [he]⟩
  choose M hM h using aux
  exact ⟨M, hM, h⟩

theorem choosable_iff_exact :
    Choosable H s k ↔ ∀ (D : Type) (A : ι → Finset D),
      (∀ e ∈ s, (A e).card = k) → Colourable H s A := by
  constructor
  · exact fun h D A hA => h D A fun e he => (hA e he).ge
  · intro h D A hA
    obtain ⟨B, hB, hcard⟩ := truncate_lists hA
    exact (h D B hcard).enlarge (fun e _ => hB e)

section
variable [DecidableEq ι]

/-- The other copies in `s` meeting a specified copy. -/
def neighbours (H : ι → Finset (Fin n)) (s : Finset ι) (e : ι) : Finset ι :=
  s.filter fun j => j ≠ e ∧ (H e ∩ H j).Nonempty

@[simp] theorem mem_neighbours {e j : ι} :
    j ∈ neighbours H s e ↔ j ∈ s ∧ j ≠ e ∧ (H e ∩ H j).Nonempty :=
  mem_filter

theorem neighbours_subset (H : ι → Finset (Fin n)) (s : Finset ι) (e : ι) :
    neighbours H s e ⊆ s.erase e := by
  intro j hj
  obtain ⟨h, hne, _⟩ := mem_neighbours.mp hj
  exact mem_erase.mpr ⟨hne, h⟩

/-- Reinsert one edge copy when fewer neighbours than list entries are present. -/
theorem Colourable.insert_of_lt {e : ι} (hc : Colourable H (s.erase e) L)
    (hlt : (neighbours H s e).card < (L e).card) : Colourable H s L := by
  classical
  obtain ⟨f, hlist, hproper⟩ := hc
  obtain ⟨d, _⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hlt)
  let g : ι → C := fun i => if hi : i ∈ s.erase e then f ⟨i, hi⟩ else d
  obtain ⟨c, hc, hfresh⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_image_le (f := g)) hlt)
  have fresh : ∀ i ∈ neighbours H s e, c ≠ g i := by
    intro i hi heq
    exact hfresh (mem_image.mpr ⟨i, hi, heq.symm⟩)
  refine ⟨fun i => if i.val = e then c else g i.val, ?_, ?_⟩
  · rintro ⟨i, hi⟩
    by_cases hie : i = e
    · simpa [hie] using hc
    · have hi' := mem_erase.mpr ⟨hie, hi⟩
      simpa [hie, g, hi] using hlist ⟨i, hi'⟩
  · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij hmeet
    have hne : i ≠ j := fun h => hij (Subtype.ext h)
    change (H i ∩ H j).Nonempty at hmeet
    change (if i = e then c else g i) ≠ (if j = e then c else g j)
    by_cases hie : i = e
    · subst i
      simpa [Ne.symm hne] using fresh j (mem_neighbours.mpr ⟨hj, Ne.symm hne, hmeet⟩)
    by_cases hje : j = e
    · subst j
      rw [inter_comm] at hmeet
      simpa [hie] using (fresh i (mem_neighbours.mpr ⟨hi, hie, hmeet⟩)).symm
    have hi' := mem_erase.mpr ⟨hie, hi⟩
    have hj' := mem_erase.mpr ⟨hje, hj⟩
    have h := hproper ⟨i, hi'⟩ ⟨j, hj'⟩ (fun h => hne (congrArg Subtype.val h)) hmeet
    simpa [hie, hje, g, hi, hj] using h

/-- In a minimal counterexample every proper subfamily is colourable. -/
def Critical (H : ι → Finset (Fin n)) (s : Finset ι) (L : ι → Finset C) : Prop :=
  ¬ Colourable H s L ∧ ∀ u ⊂ s, Colourable H u L

omit [DecidableEq ι] in
theorem exists_critical (h : ¬ Colourable H s L) : ∃ u ⊆ s, Critical H u L := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hmin : ∀ u ⊂ s, Colourable H u L
    · exact ⟨s, Subset.rfl, h, hmin⟩
    push Not at hmin
    obtain ⟨u, hu, hbad⟩ := hmin
    obtain ⟨a, ha, hc⟩ := ih u hu hbad
    exact ⟨a, ha.trans hu.1, hc⟩

omit [DecidableEq ι] in
theorem Critical.nonempty (h : Critical H s L) : s.Nonempty := by
  exact nonempty_iff_ne_empty.mpr fun he => h.1 (he.symm ▸ colourable_empty H L)

theorem Critical.many_neighbours (h : Critical H s L) {e : ι} (he : e ∈ s) :
    (L e).card ≤ (neighbours H s e).card := by
  exact le_of_not_gt fun hlt => h.1 ((h.2 _ (erase_ssubset he)).insert_of_lt hlt)

theorem Critical.many_edges (h : Critical H s L) (hl : ∀ e ∈ s, k ≤ (L e).card) :
    k < s.card := by
  obtain ⟨e, he⟩ := h.nonempty
  exact lt_of_le_of_lt ((hl e he).trans ((h.many_neighbours he).trans
    (card_le_card (neighbours_subset _ _ _)))) (card_lt_card (erase_ssubset he))

end

theorem choosable_of_card_le (h : s.card ≤ k) : Choosable H s k := by
  classical
  intro D A hA
  by_contra bad
  obtain ⟨u, hu, hc⟩ := exists_critical bad
  exact (not_lt_of_ge ((card_le_card hu).trans h))
    (hc.many_edges fun e he => hA e (hu he))

end ListEFL
end Greedy

section Counting
/-! # Pair capacity and the local and global deficits in Section 5 -/

namespace ListEFL
open Finset
variable {n t k : ℕ} {ι C : Type} {H : ι → Finset (Fin n)}
  {s : Finset ι} {L : ι → Finset C}

/-- Count incidences between rows and elements of a finite ground set in two ways. -/
theorem sum_cards_by_columns {α : Type} [DecidableEq α] (s : Finset ι)
    (A : ι → Finset α) (U : Finset α) (h : ∀ i ∈ s, A i ⊆ U) :
    ∑ i ∈ s, (A i).card = ∑ x ∈ U, (s.filter fun i => x ∈ A i).card := by
  calc
    _ = ∑ i ∈ s, ∑ x ∈ U, if x ∈ A i then 1 else 0 := by
      refine sum_congr rfl ?_
      intro i hi
      rw [sum_ite_mem, inter_eq_right.mpr (h i hi)]
      simp
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl ?_
      intro x _
      rw [← sum_filter]
      simp

theorem sum_cards_le {α : Type} [DecidableEq α] (s : Finset ι)
    (A : ι → Finset α) (U : Finset α) (h : ∀ i ∈ s, A i ⊆ U)
    (hc : ∀ x ∈ U, (s.filter fun i => x ∈ A i).card ≤ k) :
    ∑ i ∈ s, (A i).card ≤ k * U.card := by
  rw [sum_cards_by_columns s A U h]
  simpa [mul_comm] using sum_le_card_nsmul U (fun x => (s.filter fun i => x ∈ A i).card) k hc

/-- Edge indices incident with a vertex, including all copies. -/
def star (H : ι → Finset (Fin n)) (s : Finset ι) (x : Fin n) : Finset ι :=
  s.filter (fun e => x ∈ H e)

@[simp] theorem mem_star {e : ι} {x : Fin n} :
    e ∈ star H s x ↔ e ∈ s ∧ x ∈ H e := mem_filter

/-- Local pair capacity counts one unit per other vertex on each incident row. -/
theorem CodegreeLE.star_capacity (hc : CodegreeLE H s t) (x : Fin n) :
    ∑ i ∈ star H s x, ((H i).card - 1) ≤ t * (n - 1) := by
  have hcap := sum_cards_le (k := t) (star H s x) (fun i => (H i).erase x)
    (univ.erase x) (fun i _ => erase_subset_erase _ (subset_univ _)) (by
      intro y hy
      have hyx := (mem_erase.mp hy).1
      simpa [star, filter_filter, hyx] using hc x y (Ne.symm hyx))
  rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at hcap
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hcap
  intro i hi
  exact (card_erase_of_mem (mem_star.mp hi).2).symm

/-- A lower bound on edge sizes yields a degree bound. -/
theorem CodegreeLE.star_mul_le (hc : CodegreeLE H s t)
    (hr : ∀ i ∈ s, k + 1 ≤ (H i).card) (x : Fin n) :
    (star H s x).card * k ≤ t * (n - 1) := by
  calc
    _ = ∑ _i ∈ star H s x, k := by simp
    _ ≤ ∑ i ∈ star H s x, ((H i).card - 1) := by
      refine sum_le_sum fun i hi => ?_
      exact Nat.le_sub_one_of_lt (hr i (mem_star.mp hi).1)
    _ ≤ _ := hc.star_capacity x

theorem CodegreeLE.degree (hc : CodegreeLE H s t) (hr : ∀ i ∈ s, 2 ≤ (H i).card) :
    DegreeLE H s (t * (n - 1)) := by
  intro x
  simpa [star] using hc.star_mul_le (k := 1) hr x

/-- Every unordered pair in an edge uses one unit of the global capacity. -/
theorem CodegreeLE.pair_capacity (hc : CodegreeLE H s t) :
    ∑ i ∈ s, (H i).card.choose 2 ≤ t * n.choose 2 := by
  let U := (univ : Finset (Fin n)).powersetCard 2
  have hsum := sum_cards_le (k := t) s (fun i => (H i).powersetCard 2) U
    (fun i _ p hp => mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hp).2⟩)
    (by
      intro p hp
      have hp2 := (mem_powersetCard.mp hp).2
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < p.card by omega)
      refine le_trans (card_le_card ?_) (hc x y hxy)
      intro i hi
      obtain ⟨hi, hsub⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_powersetCard.mp hsub).1 hx, (mem_powersetCard.mp hsub).1 hy⟩)
  simpa [U, card_powersetCard] using hsum

theorem CodegreeLE.size_bound (hc : CodegreeLE H s t) (hr : ∀ i ∈ s, k ≤ (H i).card) :
    s.card * k.choose 2 ≤ t * n.choose 2 := by
  calc
    _ = ∑ _i ∈ s, k.choose 2 := by simp
    _ ≤ ∑ i ∈ s, (H i).card.choose 2 :=
      sum_le_sum fun i hi => Nat.choose_le_choose 2 (hr i hi)
    _ ≤ _ := hc.pair_capacity

theorem CodegreeLE.edge_bound (hc : CodegreeLE H s t) (hr : ∀ i ∈ s, 2 ≤ (H i).card) :
    s.card ≤ t * n.choose 2 := by
  simpa using hc.size_bound hr

/-- The palette after truncation has size at most the number of entries. -/
theorem palette_bound [DecidableEq C] (hc : CodegreeLE H s t)
    (hr : ∀ i ∈ s, 2 ≤ (H i).card) (hl : ∀ i ∈ s, (L i).card = k) :
    (s.biUnion L).card ≤ t * n.choose 2 * k := by
  calc
    _ ≤ ∑ i ∈ s, (L i).card := card_biUnion_le
    _ = ∑ _i ∈ s, k := sum_congr rfl hl
    _ = s.card * k := by simp
    _ ≤ _ := Nat.mul_le_mul_right k (hc.edge_bound hr)

end ListEFL
end Counting

section Reduction
/-! # Equivalence of the two formulations and the linear specialisation -/

namespace ListEFL
open Finset
variable {n t k : ℕ} {ι C : Type} {H : ι → Finset (Fin n)}
  {s : Finset ι} {L : ι → Finset C}

theorem linear_iff_codegree_one : Linear H s ↔ CodegreeLE H s 1 := by
  constructor
  · intro h x y hxy
    apply card_le_one_iff.mpr
    intro i j hi hj
    obtain ⟨hi, hix, hiy⟩ := mem_filter.mp hi
    obtain ⟨hj, hjx, hjy⟩ := mem_filter.mp hj
    by_contra hij
    exact hxy (card_le_one_iff.mp (h i hi j hj hij)
      (mem_inter.mpr ⟨hix, hjx⟩) (mem_inter.mpr ⟨hiy, hjy⟩))
  · intro h i hi j hj hij
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hix, hjx⟩ := mem_inter.mp hx
    obtain ⟨hiy, hjy⟩ := mem_inter.mp hy
    by_contra hxy
    exact hij (card_le_one_iff.mp (h x y hxy)
      (mem_filter.mpr ⟨hi, hix, hiy⟩) (mem_filter.mpr ⟨hj, hjx, hjy⟩))

/-- A critical copy cannot be empty or a singleton when the lists are at least
as large as the maximum degree and contain at least one colour. -/
theorem Critical.min_size (h : Critical H s L) (hk : 0 < k) (hd : DegreeLE H s k)
    (hl : ∀ i ∈ s, k ≤ (L i).card) : ∀ e ∈ s, 2 ≤ (H e).card := by
  classical
  intro e he
  have hdeg := (hl e he).trans (h.many_neighbours he)
  obtain ⟨i, hi⟩ := card_pos.mp (hk.trans_le hdeg)
  obtain ⟨x, hx⟩ := (mem_neighbours.mp hi).2.2
  have hxe := (mem_inter.mp hx).1
  by_contra hsmall
  have hsub : neighbours H s e ⊆ (star H s x).erase e := by
    intro j hj
    obtain ⟨hj, hne, y, hy⟩ := mem_neighbours.mp hj
    obtain ⟨hye, hyj⟩ := mem_inter.mp hy
    have heq : x = y := card_le_one_iff.mp (show (H e).card ≤ 1 by omega) hxe hye
    exact mem_erase.mpr ⟨hne, mem_star.mpr ⟨hj, heq.symm ▸ hyj⟩⟩
  have hes : e ∈ star H s x := mem_star.mpr ⟨he, hxe⟩
  exact (not_lt_of_ge (hd x)) (lt_of_le_of_lt (hdeg.trans (card_le_card hsub))
    (card_lt_card (erase_ssubset hes)))

/-- It suffices to colour the rows of size at least two. This also applies
when arbitrarily many copies of a singleton are present, subject to the degree bound. -/
theorem colourable_of_core (hk : 0 < k) (hd : DegreeLE H s k)
    (hl : ∀ i ∈ s, k ≤ (L i).card)
    (h : Colourable H (s.filter fun e => 2 ≤ (H e).card) L) : Colourable H s L := by
  by_contra hbad
  obtain ⟨u, hu, hc⟩ := exists_critical hbad
  have hmin := hc.min_size hk (hd.mono hu) (fun e he => hl e (hu he))
  exact hc.1 (h.restrict fun e he => mem_filter.mpr ⟨hu he, hmin e he⟩)

/-- At each positive order and multiplicity the two statements are equivalent. -/
theorem abstract_iff_core (hn : 0 < n) (ht : 0 < t) : AbstractAt n t ↔ CoreAt n t := by
  constructor
  · intro h I A r hr hc
    have hd := hc.degree hr
    exact h I A r (fun x => (hd x).trans (Nat.mul_le_mul_left t (Nat.sub_le _ _))) hc
  · intro h I A r hd hc D M hl
    apply colourable_of_core (Nat.mul_pos ht hn) hd hl
    exact h I A _ (fun _ he => (mem_filter.mp he).2) (hc.mono (filter_subset _ _))
      D M (fun e he => hl e (mem_filter.mp he).1)

/-- No dependence of the order threshold on the multiplicity is introduced. -/
theorem uniform_iff_core : BoundedCodegree ↔ UniformCore := by
  constructor
  · rintro ⟨N, h⟩
    exact ⟨max N 1, fun n hn t ht =>
      (abstract_iff_core (le_trans (le_max_right _ _) hn) ht).mp
        (h n (le_trans (le_max_left _ _) hn) t ht)⟩
  · rintro ⟨N, h⟩
    exact ⟨max N 1, fun n hn t ht =>
      (abstract_iff_core (le_trans (le_max_right _ _) hn) ht).mpr
        (h n (le_trans (le_max_left _ _) hn) t ht)⟩

theorem core_one_iff_faber : CoreAt n 1 ↔ FaberAt n := by
  unfold CoreAt FaberAt
  simp only [linear_iff_codegree_one, one_mul]

/-- This is an implication. It does not supply the bounded-codegree hypothesis. -/
theorem faber_of_bounded (h : BoundedCodegree) : LargeFaber := by
  obtain ⟨N, hN⟩ := uniform_iff_core.mp h
  exact ⟨N, fun n hn => core_one_iff_faber.mp (hN n hn 1 le_rfl)⟩

end ListEFL
end Reduction
