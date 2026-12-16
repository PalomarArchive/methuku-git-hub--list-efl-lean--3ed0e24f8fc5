module

public import ListEFL.Reduction
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.Order.Compact
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section Deficits
/-! # The local and global counting inequalities in (5.2) -/

namespace ListEFL
open Finset
variable {n t : ℕ} {ι C : Type} {H : ι → Finset (Fin n)}
  {s : Finset ι} {L : ι → Finset C}

/-- Graph rows, distinguished by their copy labels. -/
def graphRows (H : ι → Finset (Fin n)) (s : Finset ι) : Finset ι :=
  s.filter fun i => (H i).card = 2

/-- The number of rows with more than two vertices at a vertex. -/
def largeDegree (H : ι → Finset (Fin n)) (s : Finset ι) (x : Fin n) : ℕ :=
  ((star H s x).filter fun i => 2 < (H i).card).card

/-- The local slack `a(v)`. -/
def slack (H : ι → Finset (Fin n)) (s : Finset ι) (t : ℕ) (x : Fin n) : ℕ :=
  t * (n - 1) - (star H s x).card

/-- The global deficit Δ_* in the total number of edge copies. -/
def deficit (n t : ℕ) (s : Finset ι) : ℕ := t * n.choose 2 - s.card

/-- Missing two-edge copies, called D_miss in the paper. -/
def missing (H : ι → Finset (Fin n)) (s : Finset ι) (t : ℕ) : ℕ :=
  t * n.choose 2 - (graphRows H s).card

private theorem partition_rows (hr : ∀ i ∈ s, 2 ≤ (H i).card) :
    (graphRows H s).card + (s.filter fun i => 2 < (H i).card).card = s.card := by
  have h : s.filter (fun i => (H i).card ≠ 2) = s.filter (fun i => 2 < (H i).card) := by
    apply filter_congr
    intro i hi
    have := hr i hi
    omega
  unfold graphRows
  rw [← h]
  exact card_filter_add_card_filter_not _

private theorem weighted_rows (r : Finset ι) (d a : ℕ) (f : ι → ℕ) (P : ι → Prop)
    [DecidablePred P] (h : ∀ i ∈ r, a + (if P i then d else 0) ≤ f i) :
    r.card * a + (r.filter P).card * d ≤ ∑ i ∈ r, f i := by
  have h' := sum_le_sum h
  rw [sum_add_distrib, ← sum_filter] at h'
  simpa using h'

theorem local_slack (hc : CodegreeLE H s t) (hr : ∀ i ∈ s, 2 ≤ (H i).card) (x : Fin n) :
    largeDegree H s x ≤ slack H s t x ∧
    t * (n - 1) - (star H (graphRows H s) x).card = slack H s t x + largeDegree H s x := by
  have h := (weighted_rows (star H s x) 1 1 (fun i => (H i).card - 1)
    (fun i => 2 < (H i).card) (by
      intro i hi
      have hi' := hr i (mem_star.mp hi).1
      split <;> omega)).trans (hc.star_capacity x)
  simp only [Nat.mul_one] at h
  have he : graphRows H (star H s x) = star H (graphRows H s) x := by
    simp [graphRows, star, filter_filter, and_comm]
  have hpart := partition_rows (s := star H s x) (H := H) (fun i hi => hr i (mem_star.mp hi).1)
  rw [he] at hpart
  unfold largeDegree slack
  omega

/-- The factor 3/2 is expressed without division, so the statement includes odd deficits. -/
theorem global_deficit (hc : CodegreeLE H s t) (hr : ∀ i ∈ s, 2 ≤ (H i).card) :
    deficit n t s ≤ missing H s t ∧ 2 * missing H s t ≤ 3 * deficit n t s := by
  have h := (weighted_rows s 2 1 (fun i => (H i).card.choose 2)
    (fun i => 2 < (H i).card) (by
      intro i hi
      split
      · exact Nat.choose_le_choose 2 (show 3 ≤ (H i).card by omega)
      · simpa using Nat.choose_le_choose 2 (hr i hi))).trans hc.pair_capacity
  have hpart := partition_rows hr
  unfold deficit missing
  omega

/-- The graph positions lost at a vertex for a fixed colour are bounded
by twice the load deficit, as used after the duality step of Theorem 5.1. -/
theorem listed_deficit [DecidableEq C] (hc : CodegreeLE H s t)
    (hr : ∀ i ∈ s, 2 ≤ (H i).card) (L : ι → Finset C) (x : Fin n) (c : C) :
    t * (n - 1) - ((star H (graphRows H s) x).filter fun i => c ∈ L i).card ≤
      2 * (t * n - ((star H s x).filter fun i => c ∈ L i).card) := by
  have ⟨h, _⟩ := local_slack hc hr x
  let u := (star H s x).filter fun i => c ∈ L i
  have hu : u ⊆ star H s x := filter_subset _ _
  have hpart := partition_rows (H := H) (s := u) (fun i hi => hr i (mem_star.mp (hu hi)).1)
  have he : graphRows H u = (star H (graphRows H s) x).filter fun i => c ∈ L i := by
    ext i
    simp [graphRows, u, and_assoc, and_left_comm, and_comm]
  rw [he] at hpart
  have hle : (u.filter fun i => 2 < (H i).card).card ≤ largeDegree H s x :=
    card_le_card (filter_subset_filter _ hu)
  have hu' := card_le_card hu
  have hn := Nat.mul_le_mul_left t (Nat.sub_le n 1)
  unfold slack at h
  change _ ≤ 2 * (t * n - u.card)
  omega

end ListEFL
end Deficits

section Palette
/-! # A Hall reduction to a small palette in every critical instance -/

namespace ListEFL
open Finset
variable {n : ℕ} {ι C : Type} {H : ι → Finset (Fin n)}
  {s u : Finset ι} {L : ι → Finset C}
variable [DecidableEq ι] [DecidableEq C]

/-- If the remaining rows have distinct representatives outside the entire
palette of the coloured rows, the two assignments can be combined. -/
theorem Colourable.extend_sdr (h : Colourable H u L)
    (g : ↥(s \ u) → C) (hinj : Function.Injective g)
    (hg : ∀ e, g e ∈ L e.val \ u.biUnion L) : Colourable H s L := by
  obtain ⟨f, hlist, hproper⟩ := h
  have hf : ∀ i : ↥u, f i ∈ u.biUnion L :=
    fun i => mem_biUnion.mpr ⟨i.val, i.property, hlist i⟩
  refine ⟨fun i => if hi : i.val ∈ u then f ⟨_, hi⟩ else
    g ⟨i.val, mem_sdiff.mpr ⟨i.property, hi⟩⟩, ?_, ?_⟩
  · intro i
    dsimp only
    split
    next hi => exact hlist ⟨_, hi⟩
    next hi => exact (mem_sdiff.mp (hg ⟨i.val, mem_sdiff.mpr ⟨i.property, hi⟩⟩)).1
  · intro i j hij hmeet
    dsimp only
    split
    next hi =>
      split
      next hj =>
        exact hproper ⟨i.val, hi⟩ ⟨j.val, hj⟩
          (fun h => hij (Subtype.ext (congrArg (fun z : ↥u => z.val) h))) hmeet
      next hj =>
        exact fun heq =>
          (mem_sdiff.mp (hg ⟨j.val, mem_sdiff.mpr ⟨j.property, hj⟩⟩)).2
            (heq ▸ hf ⟨i.val, hi⟩)
    next hi =>
      split
      next hj =>
        exact fun heq =>
          (mem_sdiff.mp (hg ⟨i.val, mem_sdiff.mpr ⟨i.property, hi⟩⟩)).2
            (heq.symm ▸ hf ⟨j.val, hj⟩)
      next hj =>
        exact fun heq => hij (Subtype.ext (congrArg
          (fun z : ↥(s \ u) => z.val) (hinj heq)))

/-- A subset of maximum Hall deficiency can be coloured first. -/
theorem Colourable.extend_max_deficiency (hu : u ⊆ s) (h : Colourable H u L)
    (hmax : ∀ r ⊆ s, r.card + (u.biUnion L).card ≤ u.card + (r.biUnion L).card) :
    Colourable H s L := by
  suffices hall : ∀ w : Finset ↥(s \ u),
      w.card ≤ (w.biUnion fun i => L i.val \ u.biUnion L).card by
    obtain ⟨g, hinj, hg⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hall
    exact h.extend_sdr g hinj hg
  intro w
  let v := w.image Subtype.val
  have hv : v ⊆ s \ u := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    exact j.property
  have hd : Disjoint u v := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hv hi')).2 hi
  have he : v.card = w.card := card_image_of_injective w Subtype.val_injective
  have hbound := hmax (u ∪ v) (union_subset hu (fun _ hi => (mem_sdiff.mp (hv hi)).1))
  rw [card_union_eq_card_add_card.mpr hd, he] at hbound
  have hsub : (u ∪ v).biUnion L ⊆
      u.biUnion L ∪ (w.biUnion fun i => L i.val \ u.biUnion L) := by
    intro c hc
    by_cases hcu : c ∈ u.biUnion L
    · exact mem_union_left _ hcu
    obtain ⟨i, hi, hic⟩ := mem_biUnion.mp hc
    rcases mem_union.mp hi with hi | hi
    · exact (hcu (mem_biUnion.mpr ⟨i, hi, hic⟩)).elim
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_union_right _ (mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨hic, hcu⟩⟩)
  have := (card_le_card hsub).trans (card_union_le _ _)
  omega

/-- The whole family is the unique maximizer of Hall deficiency in a critical instance. -/
theorem Critical.strict_deficiency (h : Critical H s L) (hu : u ⊂ s) :
    u.card + (s.biUnion L).card < s.card + (u.biUnion L).card := by
  by_contra! hle
  let P := s.powerset.filter fun r => r ≠ s
  let d := fun r : Finset ι => (r.card : ℤ) - (r.biUnion L).card
  have hum : u ∈ P := mem_filter.mpr ⟨mem_powerset.mpr hu.1, hu.ne⟩
  obtain ⟨v, hv, hmax⟩ := exists_max_image P d ⟨u, hum⟩
  obtain ⟨hvs, hne⟩ := mem_filter.mp hv
  have hsub := mem_powerset.mp hvs
  apply h.1
  apply (h.2 _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)).extend_max_deficiency hsub
  intro r hr
  have hrv : d r ≤ d v := by
    by_cases hrs : r = s
    · subst r
      apply le_trans _ (hmax u hum)
      unfold d
      omega
    · exact hmax r (mem_filter.mpr ⟨mem_powerset.mpr hr, hrs⟩)
  unfold d at hrv
  omega

omit [DecidableEq ι] in
/-- A minimal counterexample for the actual lists uses fewer colours than rows. -/
theorem Critical.small_palette (h : Critical H s L) : (s.biUnion L).card < s.card := by
  classical
  have he : (∅ : Finset ι) ⊂ s := empty_ssubset.mpr h.nonempty
  simpa using h.strict_deficiency he

end ListEFL
end Palette

section SpecialCases
/-! # Unconditional list-colouring results and necessary conditions for failure -/

namespace ListEFL
open Finset

variable {n t k r d : ℕ} {ι C : Type} {H : ι → Finset (Fin n)}
  {s u : Finset ι} {L : ι → Finset C}

/-- The number of ordered pairs of different copies through a common vertex,
counted with one contribution for each vertex of intersection. -/
def degreeMoment (H : ι → Finset (Fin n)) (s : Finset ι) : ℕ :=
  ∑ x : Fin n, (star H s x).card * ((star H s x).card - 1)

theorem degreeMoment_mono (H : ι → Finset (Fin n)) (hu : u ⊆ s) :
    degreeMoment H u ≤ degreeMoment H s := by
  apply sum_le_sum
  intro x _
  have h : (star H u x).card ≤ (star H s x).card :=
    card_le_card (filter_subset_filter _ hu)
  exact Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

theorem sum_over_incident_vertices (H : ι → Finset (Fin n)) (s : Finset ι) (w : Fin n → ℕ) :
    ∑ i ∈ s, ∑ x ∈ H i, w x = ∑ x : Fin n, (star H s x).card * w x := by
  calc
    _ = ∑ i ∈ s, ∑ x : Fin n, if x ∈ H i then w x else 0 := by
      exact sum_congr rfl fun i _ => by rw [sum_ite_mem, univ_inter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter]
      simp [star]

theorem neighbours_le_stars [DecidableEq ι] {i : ι} (hi : i ∈ s) :
    (neighbours H s i).card ≤ ∑ x ∈ H i, ((star H s x).card - 1) := by
  have hsub : neighbours H s i ⊆ (H i).biUnion (fun x => (star H s x).erase i) := by
    intro j hj
    obtain ⟨hj, hne, x, hx⟩ := mem_neighbours.mp hj
    obtain ⟨hxi, hxj⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x, hxi, mem_erase.mpr ⟨hne, mem_star.mpr ⟨hj, hxj⟩⟩⟩
  refine le_trans ((card_le_card hsub).trans card_biUnion_le) (le_of_eq ?_)
  exact sum_congr rfl fun x hx => card_erase_of_mem (mem_star.mpr ⟨hi, hx⟩)

theorem Critical.moment (h : Critical H s L) :
    ∑ i ∈ s, (L i).card ≤ degreeMoment H s := by
  classical
  unfold degreeMoment
  rw [← sum_over_incident_vertices H s (fun x => (star H s x).card - 1)]
  exact sum_le_sum fun i hi => (h.many_neighbours hi).trans (neighbours_le_stars hi)

theorem Critical.moment_ge (h : Critical H s L) (hl : ∀ i ∈ s, k ≤ (L i).card) :
    (k + 1) * k ≤ degreeMoment H s := by
  classical
  calc
    _ ≤ s.card * k := Nat.mul_le_mul_right _ (h.many_edges hl)
    _ = ∑ _i ∈ s, k := by simp
    _ ≤ ∑ i ∈ s, (L i).card := sum_le_sum hl
    _ ≤ _ := h.moment

/-- A degree-sequence criterion that needs no assumption on codegrees. -/
theorem choosable_of_moment (h : degreeMoment H s < (k + 1) * k) :
    Choosable H s k := by
  intro D A hA
  by_contra hbad
  obtain ⟨u, hu, hc⟩ := exists_critical hbad
  have hm := hc.moment_ge (k := k) (fun i hi => hA i (hu hi))
  exact (not_le_of_gt h) (hm.trans (degreeMoment_mono H hu))

/-- In particular, the desired list bound holds if Δ(Δ − 1) ≤ t²n. -/
theorem choosable_of_degree (hn : 0 < n) (ht : 0 < t)
    (hd : DegreeLE H s d) (h : d * (d - 1) ≤ t * t * n) :
    Choosable H s (t * n) := by
  apply choosable_of_moment
  calc
    _ ≤ ∑ _x : Fin n, t * t * n := by
      exact sum_le_sum fun x _ =>
        (Nat.mul_le_mul (hd x) (Nat.sub_le_sub_right (hd x) 1)).trans h
    _ = t * n * (t * n) := by simp; ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos ht hn)

/-- Pair counting proves the full list bound when every edge has size at
least r, with r(r − 1) ≥ n − 1. -/
theorem choosable_of_min_size (hr : ∀ i ∈ s, r ≤ (H i).card)
    (hr2 : 2 ≤ r) (hc : CodegreeLE H s t) (h : n - 1 ≤ r * (r - 1)) :
    Choosable H s (t * n) := by
  have hp : 0 < r.choose 2 := Nat.choose_pos hr2
  apply choosable_of_card_le
  apply Nat.le_of_mul_le_mul_right _ hp
  refine (hc.size_bound hr).trans ?_
  have eq (a : ℕ) : a.choose 2 * 2 = a * (a - 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.two_dvd_mul_sub_one _)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 by decide)
  rw [Nat.mul_assoc, eq, Nat.mul_assoc (t * n), eq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ h

/-- Exact lists on a critical subfamily suffice. All properties below are
necessary consequences of failure, including the small palette. -/
theorem critical_reduction [DecidableEq C] (hn : 0 < n) (ht : 0 < t)
    (hd : DegreeLE H s (t * n)) (hc : CodegreeLE H s t)
    (hl : ∀ i ∈ s, t * n ≤ (L i).card) (hb : ¬ Colourable H s L) :
    ∃ u ⊆ s, ∃ M : ι → Finset C, (∀ i, M i ⊆ L i) ∧
      (∀ i ∈ u, (M i).card = t * n) ∧ Critical H u M ∧
      (∀ i ∈ u, 2 ≤ (H i).card) ∧ CodegreeLE H u t ∧
      t * n < u.card ∧ u.card ≤ t * n.choose 2 ∧
      (u.biUnion M).card < u.card ∧
      (t * n + 1) * (t * n) ≤ degreeMoment H u ∧
      ∃ i ∈ u, (H i).card * ((H i).card - 1) < n - 1 := by
  classical
  obtain ⟨M, hsub, hM⟩ := truncate_lists hl
  obtain ⟨u, hu, hcrit⟩ := exists_critical
    (show ¬ Colourable H s M from fun h => hb (h.enlarge fun i _ => hsub i))
  have hsize : ∀ i ∈ u, t * n ≤ (M i).card := fun i hi => (hM i (hu hi)).ge
  have hmin := hcrit.min_size (Nat.mul_pos ht hn) (hd.mono hu) hsize
  have hcu := hc.mono hu
  refine ⟨u, hu, M, hsub, fun i hi => hM i (hu hi), hcrit, hmin, hcu,
    hcrit.many_edges hsize, hcu.edge_bound hmin, hcrit.small_palette, hcrit.moment_ge hsize, ?_⟩
  obtain ⟨i, hi, hr⟩ := u.exists_min_image (fun j => (H j).card) hcrit.nonempty
  exact ⟨i, hi, lt_of_not_ge (fun h =>
    hcrit.1 (choosable_of_min_size hr (hmin i hi) hcu h C M hsize))⟩

end ListEFL
end SpecialCases

section Separation
/-!
# Separation with inequality and equality constraints

The first coordinates represent loads, and the second coordinates
represent deviations of row sums from the required values. Separating
both kinds of constraints simultaneously produces the row prices directly.
-/

namespace ListEFL.Fractional
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

private theorem basis_expansion [DecidableEq I] (v : I → ℝ) :
    (∑ i : I, v i • (Pi.single i 1 : I → ℝ)) = v := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- A strict separating functional with nonnegative prices on upper bounds
and arbitrary real prices on equalities. -/
theorem separate_loads (b : J → ℝ) (X : Set ((J → ℝ) × (I → ℝ)))
    (hconv : Convex ℝ X) (hcompact : IsCompact X)
    (hbad : ∀ p ∈ X, p.1 ≤ b → p.2 = 0 → False) :
    ∃ (z : J → ℝ) (y : I → ℝ), (∀ j, 0 ≤ z j) ∧
      ∀ p ∈ X, ∑ j, b j * z j < (∑ j, p.1 j * z j) + ∑ i, p.2 i * y i := by
  classical
  let Y : Set ((J → ℝ) × (I → ℝ)) := Set.Iic b ×ˢ {0}
  have hY : Convex ℝ Y := (convex_Iic b).prod (convex_singleton _)
  have hcl : IsClosed Y := isClosed_Iic.prod isClosed_singleton
  have hdis : Disjoint Y X :=
    Set.disjoint_left.mpr fun p hp hp' => hbad p hp' hp.1 hp.2
  obtain ⟨f, a, d, hfa, had, hfd⟩ :=
    geometric_hahn_banach_closed_compact hY hcl hconv hcompact hdis
  let z : J → ℝ := fun j => f (Pi.single j 1, 0)
  let y : I → ℝ := fun i => f (0, Pi.single i 1)
  have hb : f (b, 0) < a := hfa (b, 0) ⟨Set.mem_Iic.mpr le_rfl, rfl⟩
  have hz (j : J) : 0 ≤ z j := by
    by_contra! hneg
    let r := (f (b, 0) - a) / z j
    have hr : 0 < r := div_pos_of_neg_of_neg (sub_neg.mpr hb) hneg
    have hy : (b, (0 : I → ℝ)) - r • ((Pi.single j 1 : J → ℝ), (0 : I → ℝ)) ∈ Y := by
      constructor
      · intro k
        change b k - r * ((Pi.single j 1 : J → ℝ) k) ≤ b k
        apply sub_le_self
        apply mul_nonneg hr.le
        simp only [Pi.single_apply]
        split <;> simp
      · change (0 : I → ℝ) - r • (0 : I → ℝ) = 0
        simp
    have hf := hfa _ hy
    rw [map_sub, map_smul, smul_eq_mul] at hf
    change f (b, 0) - r * z j < a at hf
    have he : r * z j = f (b, 0) - a := div_mul_cancel₀ _ hneg.ne
    linarith only [he, hf]
  have expand (u : J → ℝ) (v : I → ℝ) :
      f (u, v) = (∑ j, u j * z j) + ∑ i, v i * y i := by
    let inc₁ : (J → ℝ) →ₗ[ℝ] ((J → ℝ) × (I → ℝ)) := LinearMap.inl ℝ _ _
    let inc₂ : (I → ℝ) →ₗ[ℝ] ((J → ℝ) × (I → ℝ)) := LinearMap.inr ℝ _ _
    have he : (u, v) = inc₁ u + inc₂ v := by simp [inc₁, inc₂]
    rw [he, map_add]
    congr 1
    · conv_lhs => rw [← basis_expansion u, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
    · conv_lhs => rw [← basis_expansion v, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl
  refine ⟨z, y, hz, ?_⟩
  rintro ⟨u, v⟩ hp
  have h := hb.trans (had.trans (hfd (u, v) hp))
  rw [expand, expand] at h
  simpa using h

end ListEFL.Fractional
end Separation

section Box
/-! # The exact dual certificate for bounded list-entry weights -/

namespace ListEFL.Fractional
open Finset
variable {I C J : Type} [Fintype I] [Fintype J]

/-- Entry deviations in [-1,1], with zero sum on each list. -/
def Balanced (L : I → Finset C) (w : I → C → ℝ) : Prop :=
  (∀ i c, |w i c| ≤ 1) ∧ ∀ i, ∑ c ∈ L i, w i c = 0

/-- Change of load at each resource. Unlisted colours make no contribution. -/
noncomputable def load (L : I → Finset C) (A : I → C → J → ℝ)
    (w : I → C → ℝ) (j : J) : ℝ :=
  ∑ i, ∑ c ∈ L i, w i c * A i c j

private noncomputable def values (L : I → Finset C) (A : I → C → J → ℝ) :
    (I → C → ℝ) →ₗ[ℝ] ((J → ℝ) × (I → ℝ)) where
  toFun w := (load L A w, fun i => ∑ c ∈ L i, w i c)
  map_add' u v := by
    ext <;> simp [load, add_mul, sum_add_distrib]
  map_smul' a u := by
    ext <;> simp [load, mul_sum, mul_assoc]

omit [Fintype J] in
private theorem values_continuous (L : I → Finset C) (A : I → C → J → ℝ) :
    Continuous (values L A) := by
  change Continuous (fun w : I → C → ℝ =>
    ((fun j => ∑ i, ∑ c ∈ L i, w i c * A i c j), fun i => ∑ c ∈ L i, w i c))
  fun_prop

/-- Uncouple the dual objective into one linear function per listed entry. -/
theorem pairing (L : I → Finset C) (A : I → C → J → ℝ) (w : I → C → ℝ)
    (z : J → ℝ) (v : I → ℝ) :
    (∑ j, load L A w j * z j) + (∑ i, (∑ c ∈ L i, w i c) * v i) =
    ∑ i, ∑ c ∈ L i, w i c * ((∑ j, A i c j * z j) + v i) := by
  unfold load
  simp only [sum_mul]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  simp only [mul_add, mul_sum, mul_assoc]

/-- Exact box duality. The multipliers on the equality constraints are the
row centres. Minimizing independently in the box gives the absolute values,
without a separate choice of a median or an even-list-size assumption. -/
theorem box_dual [Fintype C] (L : I → Finset C) (A : I → C → J → ℝ) (b : J → ℝ)
    (hfail : ¬ ∃ w, Balanced L w ∧ load L A w ≤ b) :
    ∃ (z : J → ℝ) (y : I → ℝ), (∀ j, 0 ≤ z j) ∧
      (∑ j, b j * z j) +
        (∑ i, ∑ c ∈ L i, |(∑ j, A i c j * z j) - y i|) < 0 := by
  let W : Set (I → C → ℝ) := Set.Icc (fun _ _ => -1) (fun _ _ => 1)
  have hW : Convex ℝ W := convex_Icc _ _
  have hc : IsCompact W := isCompact_Icc
  have hbad : ∀ p ∈ values L A '' W, p.1 ≤ b → p.2 = 0 → False := by
    rintro _ ⟨w, hw, rfl⟩ hl hs
    exact hfail ⟨w, ⟨fun i c => abs_le.mpr ⟨hw.1 i c, hw.2 i c⟩,
      fun i => congrFun hs i⟩, hl⟩
  obtain ⟨z, v, hz, hsep⟩ := separate_loads b _ (hW.linear_image (values L A))
    (hc.image (values_continuous L A)) hbad
  let cost : I → C → ℝ := fun i c => (∑ j, A i c j * z j) + v i
  let w : I → C → ℝ := fun i c => if 0 ≤ cost i c then -1 else 1
  have hw : w ∈ W := by
    constructor <;> intro i c <;> simp only [w] <;> split <;> norm_num
  have he (i : I) (c : C) :
      w i c * ((∑ j, A i c j * z j) + v i) = -|(∑ j, A i c j * z j) - (-v i)| := by
    rw [sub_neg_eq_add]
    change w i c * cost i c = -|cost i c|
    unfold w
    split
    next h => rw [abs_of_nonneg h]; ring
    next h => rw [abs_of_neg (lt_of_not_ge h)]; ring
  have h := hsep _ ⟨w, hw, rfl⟩
  change (∑ j, b j * z j) <
    (∑ j, load L A w j * z j) + (∑ i, (∑ c ∈ L i, w i c) * v i) at h
  rw [pairing] at h
  simp only [he, sum_neg_distrib] at h
  exact ⟨z, fun i => -v i, hz, lt_neg_iff_add_neg.mp h⟩

end ListEFL.Fractional
end Box

section Fractional
/-! # Fractional alternative for actual lists, as in (5.3) -/

namespace ListEFL.Fractional
open Finset

variable {n N : ℕ} {I C : Type} [Fintype I] [DecidableEq C]
  {H : I → Finset (Fin n)} {L : I → Finset C}

/-- Incidence of a listed entry with the resource consisting of a vertex and name. -/
noncomputable def incidence (H : I → Finset (Fin n)) (i : I) (c : C) (p : Fin n × C) : ℝ :=
  if p.1 ∈ H i ∧ c = p.2 then 1 else 0

/-- Number of incident rows at a vertex listing the colour. -/
def frequency (H : I → Finset (Fin n)) (L : I → Finset C) (p : Fin n × C) : ℕ :=
  ((star H univ p.1).filter fun i => p.2 ∈ L i).card

/-- The load bound and entrywise estimates in (5.3). -/
def Weights (H : I → Finset (Fin n)) (L : I → Finset C)
    (N : ℕ) (δ γ : ℝ) (R : Fin n → ℝ) (w : I → C → ℝ) : Prop :=
  (∀ i c, c ∉ L i → w i c = 0) ∧
  (∀ i, ∑ c ∈ L i, w i c = 1) ∧
  (∀ i, ∀ c ∈ L i, (1 - δ) / N ≤ w i c ∧ w i c ≤ (1 + δ) / N) ∧
  (∀ x c, ∑ i ∈ star H univ x, w i c ≤ 1 - γ * R x)

theorem incidence_load (H : I → Finset (Fin n)) (L : I → Finset C)
    (w : I → C → ℝ) (p : Fin n × C) :
    load L (incidence H) w p =
      ∑ i ∈ (star H univ p.1).filter (fun i => p.2 ∈ L i), w i p.2 := by
  unfold load star
  rw [sum_filter, sum_filter]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : p.1 ∈ H i
  · simp [incidence, h, mul_ite]
  · simp [incidence, h]

omit [Fintype I] in
theorem incidence_price [Fintype C] (H : I → Finset (Fin n)) (z : Fin n × C → ℝ)
    (i : I) (c : C) :
    (∑ p, incidence H i c p * z p) = ∑ x ∈ H i, z (x, c) := by
  rw [Fintype.sum_prod_type]
  have he (x : Fin n) : (∑ d : C, incidence H i c (x,d) * z (x,d)) =
      if x ∈ H i then z (x,c) else 0 := by
    by_cases h : x ∈ H i <;> simp [incidence, h, ite_mul]
  simp_rw [he]
  rw [sum_ite_mem, univ_inter]

theorem frequency_le (hd : DegreeLE H univ N) (L : I → Finset C) (p : Fin n × C) :
    frequency H L p ≤ N := (card_filter_le _ _).trans (hd p.1)

/-- A feasible scaled deviation is mixed with uniform weights. -/
theorem mix {δ τ : ℝ} (hN : 0 < N) (hd : DegreeLE H univ N)
    (hL : ∀ i, (L i).card = N) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (R : Fin n → ℝ) (w : I → C → ℝ) (hw : Balanced L w)
    (hcap : ∀ p : Fin n × C, load L (incidence H) w p ≤
      N - (frequency H L p : ℝ) - N * τ * R p.1) :
    ∃ f, Weights H L N δ (δ * τ) R f := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let f : I → C → ℝ := fun i c => if c ∈ L i then (1 + δ * w i c) / N else 0
  refine ⟨f, fun i c h => ite_eq_right h, ?_, ?_, ?_⟩
  · intro i
    calc
      ∑ c ∈ L i, f i c = ∑ c ∈ L i, (1 + δ * w i c) / N :=
        sum_congr rfl (fun c hc => ite_eq_left hc)
      _ = 1 := by
        rw [← sum_div, sum_add_distrib, ← mul_sum, hw.2]
        simp [hL, hn.ne']
  · intro i c hc
    simp only [f, ite_eq_left hc]
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hw.1 i c)
    constructor
    · exact div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hlo hδ]) hn.le
    · exact div_le_div_of_nonneg_right
        (by linarith [mul_le_mul_of_nonneg_left hhi hδ]) hn.le
  · intro x c
    have hbase : (frequency H L (x,c) : ℝ) ≤ N := by exact_mod_cast frequency_le hd L (x,c)
    have hmul := mul_le_mul_of_nonneg_left (hcap (x,c)) hδ
    have hslack := mul_nonneg (sub_nonneg.mpr hδ') (sub_nonneg.mpr hbase)
    calc
      ∑ i ∈ star H univ x, f i c =
          ∑ i ∈ (star H univ x).filter (fun i => c ∈ L i), (1 + δ * w i c) / N := by
        rw [sum_filter]
      _ = ((frequency H L (x,c) : ℝ) + δ * load L (incidence H) w (x,c)) / N := by
        rw [← sum_div, sum_add_distrib, ← mul_sum, incidence_load]
        simp [frequency]
      _ ≤ 1 - δ * τ * R x := by
        apply (div_le_iff₀ hn).mpr
        dsimp only at hmul
        linarith only [hmul, hslack]

/-- F is the cost of omitted incidences. -/
noncomputable def omitted [Fintype C] (H : I → Finset (Fin n)) (L : I → Finset C)
    (N : ℕ) (z : Fin n × C → ℝ) : ℝ :=
  ∑ p, ((N : ℝ) - frequency H L p) * z p

/-- D is the total absolute deviation of entry prices from their row centres. -/
noncomputable def deviation (H : I → Finset (Fin n)) (L : I → Finset C)
    (z : Fin n × C → ℝ) (y : I → ℝ) : ℝ :=
  ∑ i, ∑ c ∈ L i, |(∑ x ∈ H i, z (x,c)) - y i|

/-- Before normalization, either (5.3) holds or the prices have F+D strictly
less than Nτ times the variation-weighted sum of prices. -/
theorem weights_or_certificate [Fintype C] {δ : ℝ}
    (hN : 0 < N) (hd : DegreeLE H univ N) (hL : ∀ i, (L i).card = N)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (τ : ℝ) (R : Fin n → ℝ) :
    (∃ f, Weights H L N δ (δ * τ) R f) ∨
    ∃ (z : Fin n × C → ℝ) (y : I → ℝ), (∀ p, 0 ≤ z p) ∧
        omitted H L N z + deviation H L z y < N * τ * ∑ p, R p.1 * z p := by
  let b := fun p : Fin n × C => (N : ℝ) - frequency H L p - N * τ * R p.1
  by_cases h : ∃ w, Balanced L w ∧ load L (incidence H) w ≤ b
  · obtain ⟨w, hw, hcap⟩ := h
    exact Or.inl (mix hN hd hL hδ hδ' R w hw hcap)
  obtain ⟨z, y, hz, hlt⟩ := box_dual L (incidence H) b h
  refine Or.inr ⟨z, y, hz, ?_⟩
  have he : (∑ p, b p * z p) = omitted H L N z - N * τ * ∑ p, R p.1 * z p := by
    unfold omitted b
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [incidence_price] at hlt
  rw [he] at hlt
  unfold deviation
  linarith only [hlt]

end ListEFL.Fractional
end Fractional

section Finite
/-! # Finite instances with exact lists and an explicit obstruction sequence -/

namespace ListEFL
open Finset
variable {n t : ℕ} {ι C : Type} {H : ι → Finset (Fin n)} {s : Finset ι}
  {L : ι → Finset C}

/-- Data left to consider after greedily removing small edges, truncating
the lists and applying Hall's theorem. The sizes of both index types are
bounded in terms of the original parameters. -/
structure Instance (n t : ℕ) where
  Row : Type
  Colour : Type
  [rows : Fintype Row]
  [colours : Fintype Colour]
  [dec : DecidableEq Colour]
  edges : Row → Finset (Fin n)
  lists : Row → Finset Colour
  size : ∀ i, 2 ≤ (edges i).card
  codeg : CodegreeLE edges univ t
  exactLists : ∀ i, (lists i).card = t * n
  many : t * n < Fintype.card Row
  few : Fintype.card Row ≤ t * n.choose 2
  smallPalette : Fintype.card Colour < Fintype.card Row
  used : ∀ c, ∃ i, c ∈ lists i
  shortEdge : ∃ i, (edges i).card * ((edges i).card - 1) < n - 1

attribute [instance] Instance.rows Instance.colours Instance.dec

/-- Colourability with the actual list assignment of a finite instance. -/
def Instance.Solved (P : Instance n t) : Prop := Colourable P.edges univ P.lists

theorem Instance.degree (P : Instance n t) : DegreeLE P.edges univ (t * n) := by
  have h := P.codeg.degree (fun i _ => P.size i)
  exact fun x => (h x).trans (Nat.mul_le_mul_left _ (Nat.sub_le n 1))

theorem codegree_subtype (hc : CodegreeLE H s t) :
    CodegreeLE (fun i : ↥s => H i.val) univ t := by
  classical
  intro x y hxy
  let a := (univ : Finset ↥s).filter fun i => x ∈ H i.val ∧ y ∈ H i.val
  change a.card ≤ t
  rw [← card_image_of_injective a Subtype.val_injective]
  refine le_trans (card_le_card ?_) (hc x y hxy)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact mem_filter.mpr ⟨i.property, (mem_filter.mp hi).2⟩

section
variable [DecidableEq C]

/-- Restrict the palette to exactly the union of the selected lists. -/
def finiteList (s : Finset ι) (L : ι → Finset C)
    (i : ↥s) : Finset ↥(s.biUnion L) :=
  (L i.val).subtype (· ∈ s.biUnion L)

@[simp] theorem mem_finiteList {i : ↥s} {c : ↥(s.biUnion L)} :
    c ∈ finiteList s L i ↔ c.val ∈ L i.val := by simp [finiteList]

theorem finiteList_card (i : ↥s) : (finiteList s L i).card = (L i.val).card := by
  unfold finiteList
  rw [card_subtype, card_filter_eq_iff]
  exact fun c hc => mem_biUnion.mpr ⟨i.val, i.property, hc⟩

theorem finiteList_used (c : ↥(s.biUnion L)) : ∃ i, c ∈ finiteList s L i := by
  obtain ⟨i, hi, hci⟩ := mem_biUnion.mp c.property
  exact ⟨⟨i, hi⟩, mem_finiteList.mpr hci⟩

theorem lift_finite_colouring
    (h : Colourable (fun i : ↥s => H i.val) univ (finiteList s L)) : Colourable H s L := by
  obtain ⟨f, hf, hp⟩ := h
  let inc := fun i : ↥s => (⟨i, mem_univ i⟩ : ↥(univ : Finset ↥s))
  refine ⟨fun i => (f (inc i)).val, fun i => mem_finiteList.mp (hf (inc i)), ?_⟩
  intro i j hij hmeet heq
  have hne : inc i ≠ inc j := fun he => hij (congrArg Subtype.val he)
  exact hp (inc i) (inc j) hne hmeet (Subtype.ext heq)

end

/-- Every failed instance of the abstract produces a failed finite instance
of exactly the same order and multiplicity, even for an infinite colour type. -/
theorem finite_obstruction (hn : 0 < n) (ht : 0 < t)
    (hd : DegreeLE H s (t * n)) (hc : CodegreeLE H s t)
    (hl : ∀ i ∈ s, t * n ≤ (L i).card) (hb : ¬ Colourable H s L) :
    ∃ P : Instance n t, ¬ P.Solved := by
  classical
  obtain ⟨u, _, M, _, hM, hcrit, hsize, hcu, hmany, hfew, hpot, _, i, hi, hshort⟩ :=
    critical_reduction hn ht hd hc hl hb
  let P : Instance n t := {
    Row := ↥u
    Colour := ↥(u.biUnion M)
    edges := fun e => H e.val
    lists := finiteList u M
    size := fun e => hsize e.val e.property
    codeg := codegree_subtype hcu
    exactLists := fun e => (finiteList_card e).trans (hM _ e.property)
    many := by simpa using hmany
    few := by simpa using hfew
    smallPalette := by simpa using hpot
    used := finiteList_used
    shortEdge := ⟨⟨i, hi⟩, hshort⟩ }
  exact ⟨P, fun h => hcrit.1 (lift_finite_colouring h)⟩

/-- Reduction at fixed parameters, in both directions. -/
theorem abstract_iff_finite (hn : 0 < n) (ht : 0 < t) :
    AbstractAt n t ↔ ∀ P : Instance n t, P.Solved := by
  constructor
  · intro h P
    exact h _ _ _ P.degree P.codeg _ _ (fun i _ => (P.exactLists i).ge)
  · intro h I A s hd hc D M hl
    by_contra hb
    obtain ⟨P, hp⟩ := finite_obstruction hn ht hd hc hl hb
    exact hp (h P)

/-- The exact counterexample sequence needed for a proof by subsequences.
The parameter t varies freely. -/
theorem obstruction_sequence_iff :
    ¬ BoundedCodegree ↔
      ∃ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
        ∀ j, j + 1 ≤ m j ∧ 1 ≤ b j ∧ ¬ (P j).Solved := by
  constructor
  · intro h
    have aux (j : ℕ) : ∃ m b, ∃ P : Instance m b, j + 1 ≤ m ∧ 1 ≤ b ∧ ¬ P.Solved := by
      by_contra! hbad
      exact h ⟨j+1, fun n hn t ht => (abstract_iff_finite (by omega) ht).mpr
        (fun P => hbad n t P hn ht)⟩
    choose m b P hp using aux
    exact ⟨m, b, P, hp⟩
  · rintro ⟨m, b, P, hp⟩ ⟨N, hN⟩
    obtain ⟨hm, hb, h⟩ := hp N
    exact h ((abstract_iff_finite (by omega : 0 < m N) hb).mp (hN (m N) (by omega) _ hb) (P N))

end ListEFL
end Finite
