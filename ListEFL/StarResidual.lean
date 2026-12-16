module

public import ListEFL.StarSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowStarGraph
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)

/-- A graph of rows meeting the centres, oriented with the first endpoint
a centre. Blocks record the colours previously used on higher rows. -/
structure StarGraph (H : I → Finset V) (C : Type) extends Ends H where
  centres : Finset V
  fromCentre : ∀ i, left i ∈ centres
  original : I → Finset C
  blocks : V → Finset C
  reference : V → Finset C
  frequent : V → Finset C
  excluded : Finset C
  unusual : Finset I

namespace StarGraph
variable (G : StarGraph H C)

def internal := univ.filter fun i => G.right i ∈ G.centres
def exceptional := G.unusual \ G.internal
def normal := univ \ (G.internal ∪ G.unusual)
def available (i : I) :=
  G.original i \ (G.blocks (G.left i) ∪ G.blocks (G.right i))
def outside (i : I) := G.available i \ G.reference (G.left i)
def receivers (c : C) := univ.filter fun v => v ∉ G.centres ∧ c ∉ G.blocks v
def bearing (v : V) (c : C) :=
  (through H v).filter fun i => c ∈ G.original i
def queries := (G.normal ×ˢ (univ : Finset C)).filter
  fun j => j.2 ∈ G.frequent (G.left j.1) \ G.blocks (G.left j.1)
def penalty (v : V) :=
  ∑ i ∈ through H v, ((G.original i \ G.reference v).card : ℝ)
def clashes (M T : Finset (I × C)) (v : V) :=
  offers (through H v) (fun i => taken H M (G.other v i)) ∩ T

omit [Fintype V] [Fintype C] [DecidableEq I] [Fintype I] in
theorem available_iff (i : I) (c : C) :
    c ∈ G.available i ↔ c ∈ G.original i ∧ ∀ v ∈ H i, c ∉ G.blocks v := by
  simp [available,G.shape]

omit [Fintype V] [Fintype C] [DecidableEq I] [Fintype I] [DecidableEq C] in
theorem ends (hv : v ∈ H i) : H i = {v,G.other v i} := by
  have ha := G.swap hv
  rw [G.shape]
  rcases ha with ⟨h₀,h₁⟩|⟨h₀,h₁⟩
  · rw [h₀,h₁]
  rw [h₀,h₁,pair_comm]

omit [Fintype V] [Fintype C] [DecidableEq I] [Fintype I] in
theorem available_at (hv : v ∈ H i) :
    G.available i = G.original i \ (G.blocks v ∪ G.blocks (G.other v i)) := by
  ext c
  simp [G.available_iff,G.ends hv]

omit [Fintype V] [Fintype C] [DecidableEq C] [DecidableEq I] in
theorem right_out (hi : i ∉ G.internal) : G.right i ∉ G.centres :=
  fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem cases (i : I) : i ∈ G.internal ∨ i ∈ G.exceptional ∨ i ∈ G.normal := by
  by_cases h : i ∈ G.internal
  · exact .inl h
  by_cases he : i ∈ G.unusual
  · exact .inr (.inl (mem_sdiff.mpr ⟨he,h⟩))
  exact .inr (.inr (mem_sdiff.mpr ⟨mem_univ _,fun hu => (mem_union.mp hu).elim h he⟩))
end StarGraph

end
end ListEFL.Flow.Matrix
end FlowStarGraph

section FlowStarData
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
namespace StarGraph
variable {G : StarGraph H C}

structure Tolerances (κ θ d n N : ℝ) : Prop where
  gap : 0 < κ
  pos : 0 < d
  small : d ≤ 1/4
  scarcity : N/n ≤ θ*N
  first : 1500*θ ≤ κ^2
  second : 1200*θ ≤ κ
  names : 60*d ≤ κ^2/80
  routes : 128*d ≤ κ^3/100000
  both : 64*d ≤ κ^2/100
  single : 64*d ≤ κ/240

structure Premises (G : StarGraph H C) (W : I → C → ℝ) (κ θ d n N : ℝ) : Prop where
  weights : Weights H W 8 N
  rows : ∀ i, 1-d ≤ ∑ c, W i c
  support : ∀ i c, 0 < W i c → c ∈ G.available i
  lower : ∀ i, ∀ c ∈ G.available i, (4:ℝ)/5 ≤ W i c*N
  slack : ∀ v ∉ G.centres, ∀ c, κ/4 ≤ margin H W v c
  slack_in : ∀ v ∈ G.centres, ∀ c, κ/4 ≤ free H (weight W) G.internal v c
  lists : ∀ i, ((G.original i).card : ℝ) ≤ N
  inside : ∀ i ∈ G.internal, 4*N/5 ≤ ((G.available i).card : ℝ)
  outside : ∀ i ∈ G.exceptional, N/12 ≤ ((G.outside i).card : ℝ)
  normal : ∀ i ∈ G.normal, ∀ u ∉ G.centres, u ≠ G.right i →
    N/20 ≤ (((G.available i ∩ G.reference (G.left i)) \ G.blocks u).card : ℝ)
  receivers : ∀ c ∉ G.excluded, κ/4*n ≤ ((G.receivers c).card : ℝ)
  active : ∀ v ∈ G.centres, Disjoint (G.frequent v) G.excluded
  many : ∀ v ∈ G.centres, ∀ c ∈ G.frequent v,
    N-N/n-θ*N ≤ ((G.bearing v c).card : ℝ)
  overlap : ∀ v ∈ G.centres,
    ∑ i ∈ through H v, ((G.reference v \ G.original i).card : ℝ) ≤ θ*N^2

variable (h : Premises G W κ θ d n N)
include h
theorem Premises.sizes (i : I) : ((G.available i).card : ℝ) ≤ N :=
  (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (h.lists i)

theorem Premises.crossing (hi : i ∈ G.normal) (hc : c ∈ G.frequent (G.left i) \ G.blocks (G.left i)) :
    Crossing H W G.original n N κ θ (G.left i) (G.right i) (G.bearing (G.left i) c)
      (G.other (G.left i)) (G.receivers c) (G.reference (G.left i)) (G.available i) G.blocks c := by
  have hv := G.fromCentre i
  have hu := G.right_out (fun hh => (mem_sdiff.mp hi).2 (mem_union_left _ hh))
  have hf := (mem_sdiff.mp hc).1
  have ha := disjoint_left.mp (h.active _ hv) hf
  have hx : ∀ j ∈ G.bearing (G.left i) c, G.left i ∈ H j :=
    fun _ hj => through_iff.mp (mem_filter.mp hj).1
  refine ⟨fun hh => (mem_filter.mp hh).2.1 hv,G.diff i,h.receivers _ ha,
    fun _ hh => h.slack _ (mem_filter.mp hh).2.1 c,h.slack _ hu,hx,
    fun _ hj => (G.both (hx _ hj)).1,fun _ hj => (G.both (hx _ hj)).2.symm,
    ?_,h.many _ hv c hf,?_,?_,fun _ hj => (mem_filter.mp hj).2,(mem_sdiff.mp hc).2,
    fun _ hh => (mem_filter.mp hh).2.2,?_,?_⟩
  · intro j hj u hu
    rwa [G.ends (hx j hj),mem_insert,mem_singleton] at hu
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (h.overlap _ hv)
  · exact fun _ hh => h.normal i hi _ (mem_filter.mp hh).2.1
  · exact disjoint_left.mpr fun a hh => ((G.available_iff _ _).mp hh).2 _ (G.at_left _)
  · intro j hj a hl hf hg
    apply h.lower j a
    rw [G.available_at (hx j hj)]
    exact mem_sdiff.mpr ⟨hl,fun hu => (mem_union.mp hu).elim hf hg⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowStarData

section FlowStarRoutes
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
namespace StarGraph
variable {G : StarGraph H C}

def Routes (G : StarGraph H C) (T : Finset (I × C)) (κ n N : ℝ) :=
  ∀ i ∈ G.normal, ∀ c ∈ G.frequent (G.left i) \ G.blocks (G.left i), ∃ E,
    Switches H G.available T E n N κ (G.left i) (G.right i)
      (G.other (G.left i)) c (G.receivers c) (G.available i)

theorem query_count (G : StarGraph H C) (D : Geometry H 2 n N)
    (hC : (Fintype.card C : ℝ) ≤ n*N) :
    (G.queries.card : ℝ) ≤ N^17 := by
  apply le_trans (Nat.cast_le.mpr (card_le_univ _))
  rw [Fintype.card_prod,Nat.cast_mul]
  have hn : 1 ≤ N := by linarith only [D.order,D.size]
  have hh := hC.trans (mul_le_mul_of_nonneg_right D.size D.Np.le)
  rw [← sq] at hh
  apply le_trans (mul_le_mul D.rows_sq hh (Nat.cast_nonneg _) (sq_nonneg _))
  rw [← pow_add]
  exact pow_le_pow_right₀ hn (by decide)

omit [DecidableEq I] [Fintype I] [Fintype V] [Fintype C] in
theorem switches_available {E : Finset (I × C)} {v w : V} {Y : Finset V} {P : Finset C}
    (hh : Switches H (fun j => G.original j \ (G.blocks v ∪ G.blocks (G.other v j)))
      T E n N κ v w (G.other v) c Y P) :
    Switches H G.available T E n N κ v w (G.other v) c Y P := by
  refine ⟨hh.size,hh.row,hh.name,hh.receiver,?_⟩
  intro e he
  obtain ⟨ht,hv,hz,hw,hc,hrest⟩ := hh.witnesses e he
  have ha : v ∈ H e.1 := by rw [hv]; simp
  exact ⟨ht,hv,hz,hw,by rw [G.available_at ha]; exact hc,hrest⟩

theorem test_routes [Nontrivial V] (D : Geometry H 2 n N) (hr : Room H)
    (hC : (Fintype.card C : ℝ) ≤ n*N) (h : Premises G W κ θ d n N)
    (ht : Tolerances κ θ d n N) :
    Task H W n N d 19 (fun T _ => G.Routes T κ n N) := by
  let x := fun j : I × C => G.left j.1
  have hu := test_crossings (a₀ := x) (w₀ := fun j => G.right j.1) (b := fun j => G.other (x j))
    (c₀ := Prod.snd) (Y₀ := G.receivers) (L := G.original)
    D hr (le_refl 17) (query_count G D hC) hC (by norm_num) ht.gap h.weights.nonneg ht.pos.le
    (by linarith only [ht.names]) (by linarith only [ht.routes]) ht.scarcity ht.first ht.second
    (fun j => G.bearing (x j) j.2) (fun j => G.reference (x j)) (fun j => G.available j.1)
    G.blocks (by
      intro j hj
      obtain ⟨ha,hc⟩ := mem_filter.mp hj
      exact h.crossing (mem_product.mp ha).1 hc)
  apply hu.map
  intro T Z hx i hi c hc
  obtain ⟨E,he⟩ := hx (i,c) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_univ _⟩,hc⟩)
  exact ⟨E,switches_available (G := G) he⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowStarRoutes

section FlowStarSupply
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
namespace StarGraph
variable {G : StarGraph H C}

structure Supply (G : StarGraph H C) (T : Finset (I × C)) (κ n N : ℝ) : Prop where
  both : ∀ i ∈ G.internal, κ^2/25*N ≤
    ((spare H T G.internal G.internal (G.left i) (G.right i) (G.available i)).card : ℝ)
  outside : ∀ i ∈ G.exceptional, κ/60*N ≤
    (((G.outside i).filter (unused H T univ (G.right i))).card : ℝ)
  receivers : ∀ c ∉ G.excluded, κ^2/20*n ≤ ((vacant H T (G.receivers c) c).card : ℝ)
  routes : G.Routes T κ n N

theorem test_supply [Nontrivial V] (D : Geometry H 2 n N) (hr : Room H)
    (hC : (Fintype.card C : ℝ) ≤ n*N) (h : Premises G W κ θ d n N)
    (ht : Tolerances κ θ d n N) :
    Task H W n N d 20 (fun T _ => G.Supply T κ n N) := by
  have hn : 1 ≤ n := by linarith only [D.order]
  have ha : ∀ A : Finset I, (A.card : ℝ) ≤ N^2 :=
    fun A => (Nat.cast_le.mpr (card_le_univ A)).trans D.rows_sq
  have h₁ := test_internal (H := H) W hn D.size (by decide : 1 ≤ 2) (ha G.internal)
    G.left G.right (fun i _ => G.diff i) G.internal G.available
    (fun i _ => h.sizes i) ht.gap ht.both h.inside
    (fun i _ c _ => h.slack_in _ (G.fromCentre i) c)
    (fun _ hi c _ => h.slack_in _ (mem_filter.mp hi).2 c)
  have h₂ := test_exceptional (H := H) W hn D.size (by decide : 1 ≤ 2) (ha G.exceptional)
    G.left G.right (fun i _ => G.diff i) G.outside
    (fun i _ => (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (h.sizes i)) ht.gap
    ht.single h.outside (fun _ hi c _ => h.slack _ (G.right_out (mem_sdiff.mp hi).2) c)
  have h₃ := test_receivers D hC (by norm_num) (by decide : 1 ≤ 3)
    h.weights.nonneg G.receivers ht.pos.le ht.gap (by linarith only [ht.names])
    (univ \ G.excluded) (fun c hc => h.receivers c (mem_sdiff.mp hc).2)
    (fun c _ _ hh => h.slack _ (mem_filter.mp hh).2.1 c)
  have h₄ := test_routes D hr hC h ht
  have hh := ((h₁.join h₂ D.order D.size).join h₃ D.order D.size).add h₄ D.order D.size
  apply hh.map
  rintro T Z ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  exact ⟨h₁,h₂,fun c hc => h₃ c (mem_sdiff.mpr ⟨mem_univ _,hc⟩),h₄⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowStarSupply

section FlowStarErrors
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
namespace StarGraph
variable {G : StarGraph H C}

structure Errors (G : StarGraph H C) (M T : Finset (I × C)) (d n N : ℝ) : Prop where
  holes : ∀ v, ((through H v ∩ missed T).card : ℝ) ≤ 33*d*N
  outside : ∀ v, ((taken H T v \ G.reference v).card : ℝ) ≤ G.penalty v*(8/N)+32*d*N
  clashes : ∀ v, ((G.clashes M T v).card : ℝ) ≤ (M.card : ℝ)*16/n+32*d*N
  absent : ∀ v, ((G.frequent v \ taken H T v).card : ℝ) ≤ ((G.frequent v).card : ℝ) -
    (through H v).card + G.penalty v*(8/N) + (G.reference v \ G.frequent v).card + 65*d*N

structure Initial (G : StarGraph H C) (M T : Finset (I × C)) (κ d n N : ℝ) : Prop where
  matching : Repair.Matching (edge H) T
  listed : ∀ e ∈ T, e.2 ∈ G.available e.1
  errors : G.Errors M T d n N
  supply : G.Supply T κ n N

theorem test_errors (D : Geometry H 2 n N) (hr : Room H)
    (h : Premises G W κ θ d n N) (hd : 0 ≤ d) (M : Finset (I × C)) :
    Task H W n N d 5 (fun T _ => G.Errors M T d n N) := by
  have hn : 1 ≤ n := by linarith only [D.order]
  have h₁ := test_stars W hn D.size (by decide : 1 ≤ 3) hr D.cardV D.degree h.rows hd
  have h₂ := test_outside (d := d) (L := G.original) D hr (by decide : 1 ≤ 3) h.weights.bound
    (fun i c hc => (mem_sdiff.mp (h.support i c hc)).1) G.reference
  have h₃ := test_conflicts (d := d) D hr (by decide : 1 ≤ 4) h.weights.bound (by norm_num)
    G.other (fun _ _ hi => (G.both (through_iff.mp hi)).1)
    (fun _ _ hi => (G.both (through_iff.mp hi)).2.symm) M
  apply ((h₁.join h₂ D.order D.size).join h₃ D.order D.size).with_matching.map
  rintro T Z ⟨ht,_,⟨ha,hb⟩,hc⟩
  refine ⟨ha,hb,fun v => (hc v).trans_eq (by ring),?_⟩
  intro v
  unfold penalty
  linarith only [unmet ht v (G.reference v) (G.frequent v),ha v,hb v]

theorem test_initial [Nontrivial V] (D : Geometry H 2 n N) (hr : Room H)
    (hC : (Fintype.card C : ℝ) ≤ n*N) (h : Premises G W κ θ d n N)
    (ht : Tolerances κ θ d n N) (M : Finset (I × C)) :
    Task H W n N d 21 (fun T _ => G.Initial M T κ d n N) := by
  have hu := (test_errors D hr h ht.pos.le M).add (test_supply D hr hC h ht) D.order D.size
  apply hu.with_matching.map
  rintro T Z ⟨ha,he,hb,hc⟩
  exact ⟨ha,fun _ hh => h.support _ _ (he _ hh).1,hb,hc⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowStarErrors

section FlowStarFinish
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
namespace StarGraph
variable {G : StarGraph H C}

variable {X : Type} [Fintype X] [DecidableEq X] {D₀ : X → Finset V} {p : X → C → ℝ}
    {L₀ : X → Finset C}

def maxWeight (κ : ℝ) := 128/κ^2

/-- The untreated graph consists of rows with two endpoints outside the centres. -/
structure Remainder (G : StarGraph H C) (W : I → C → ℝ)
    (D : X → Finset V) (L : X → Finset C) (p : X → C → ℝ)
    (κ d ε n N : ℝ) : Prop where
  geometry : Geometry D 2 n N
  outside : ∀ i, ∀ v ∈ D i, v ∉ G.centres
  nonneg : ∀ i c, 0 ≤ p i c
  bound : ∀ i c, p i c ≤ 8/N
  support : ∀ i c, c ∉ L i → p i c = 0
  lists : ∀ i, ((L i).card : ℝ) ≤ N
  rows : ∀ i, 1-d ≤ (∑ c, p i c) ∧ (∑ c, p i c) ≤ 1
  load : ∀ v c, (through D v).Nonempty →
    column H W v c + column D p v c ≤ 1-20*ε-60*d*maxWeight κ

omit [DecidableEq C] [DecidableEq I] in
theorem Remainder.input (h : Remainder G W D₀ L₀ p κ d ε n N)
    (hp : 0 < κ) (hw : ∀ i c, 0 ≤ W i c)
    (hs : ∀ v ∉ G.centres, ∀ c, κ/4 ≤ margin H W v c) :
    Input D₀ L₀ p (margin H W) (κ/4) (maxWeight κ) N := by
  refine ⟨fun i v hv => hs v (h.outside i v hv),?_,h.nonneg,?_,h.support,h.lists⟩
  · intro i v _ c
    exact sub_le_self _ (sum_nonneg fun j _ => hw j c)
  intro i c
  have hN := h.geometry.Np
  apply le_trans (h.bound i c)
  unfold maxWeight
  exact le_of_eq (by field_simp; ring)

theorem test_all [Nontrivial V] (D : Geometry H 2 n N) (hr : Room H)
    (hC : (Fintype.card C : ℝ) ≤ n*N) (h : Premises G W κ θ d n N)
    (ht : Tolerances κ θ d n N) (M : Finset (I × C))
    (A : Ends D₀) (hs : Remainder G W D₀ L₀ p κ d ε n N)
    (he : 0 < ε) (he' : ε ≤ 1/20) (hη : 0 ≤ η)
    (herr : d+65*d*maxWeight κ+2*η*maxWeight κ ≤ ε/2) :
    Task H W n N d 22 (fun T Z => G.Initial M T κ d n N ∧
      ((Z.card : ℝ) ≤ d*N → Stable D₀ L₀ (taken H T) η N (maxWeight κ) ε)) := by
  have hk : 0 < maxWeight κ := by unfold maxWeight; have := ht.gap; positivity
  have h₁ := test_initial D hr hC h ht M
  have h₂ := test_stable D (by norm_num) hC A hs.geometry
    (hs.input ht.gap h.weights.nonneg h.slack) (div_pos ht.gap (by norm_num)) hk ht.pos.le
    he.le he' hs.rows ht.pos.le hη herr (fun v c hv => by
      linarith only [hs.load v c hv])
  exact h₁.add h₂ D.order D.size

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowStarFinish

section FlowStarRound
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {κ θ : ℝ} {Z : Finset C} {M : Finset (I × C)}
local notation "aux" => (edge (C := C) H)
namespace StarGraph
variable {G : StarGraph H C}

/-- A single matching for all four requirements in Section 7.6. All future
sets of occupied colours meeting the change bound are allowed. -/
theorem round_centres (hκ : 0 < κ) (hd : 0 < d) (hd' : d ≤ 1/4)
    (he : 0 < ε) (he' : ε ≤ 1/20) :
    ∃ n₀ : ℝ, ∀ n N θ η : ℝ, n₀ ≤ n →
      ∀ (I X V C : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
        [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype C] [DecidableEq C]
        (H : I → Finset V) (G : StarGraph H C) (W : I → C → ℝ) (M : Finset (I × C))
        (D : X → Finset V) (_ : Ends D) (L : X → Finset C) (p : X → C → ℝ),
        Geometry H 2 n N → 4 ≤ Fintype.card V → (Fintype.card C : ℝ) ≤ n*N →
        Premises G W κ θ d n N → Tolerances κ θ d n N → Remainder G W D L p κ d ε n N →
        0 ≤ η → d+65*d*maxWeight κ+2*η*maxWeight κ ≤ ε/2 →
        ∃ T, G.Initial M T κ d n N ∧ CanFinish D L (taken H T) η N := by
  obtain ⟨n₁,h₁⟩ := execute (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 8)
    hd hd' 22 1 (by decide)
  have hk : 0 < maxWeight κ := by unfold maxWeight; positivity
  obtain ⟨n₂,h₂⟩ := stable_finish hk he he'
  refine ⟨max (max n₁ n₂) (1/d),?_⟩
  intro n N θ η hn I X V C _ _ _ _ _ _ _ _ _ H G W M D A L p hg hv hc hw ht hs hη herr
  obtain ⟨h₀,h₃⟩ := max_le_iff.mp hn
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp h₀
  have hr : Room H := by
    refine room_of_size fun i => ?_
    have ha : (H i).card ≤ 2 := by exact_mod_cast hg.rank i
    omega
  have hh := test_all hg hr hc hw ht M A hs he he' hη herr
  obtain ⟨T,Z,_,_,hz,hi,hf⟩ := h₁ n N h₄ _ _ _ H W _ hg
    (fun i => ⟨_,G.at_left i⟩) hc hw.weights hh
  rw [pow_one] at hz
  have ha : (Z.card : ℝ) ≤ d*N := by
    apply hz.trans
    apply (div_le_iff₀ hg.np).mpr
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h₃) hg.Np.le]
  exact ⟨T,hi,h₂ n N η h₅ _ _ _ D L (taken H T) hs.geometry hc (hf ha)⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowStarRound

section FlowUses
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

def rows (T : Finset (I × C)) := T.image Prod.fst

section
omit [Fintype I] [Fintype V] [Fintype C]
omit [DecidableEq C] in
@[simp] theorem row_iff : i ∈ rows T ↔ ∃ a, (i,a) ∈ T := by simp [rows]

theorem matching_of (hr : Set.InjOn Prod.fst (T : Set (I × C)))
    (hc : ∀ e ∈ T, ∀ b ∈ T, e.2 = b.2 → ∀ v ∈ H e.1, v ∈ H b.1 → e = b) :
    Matching (edge H) T := by
  rintro ⟨i,a⟩ hi ⟨j,c⟩ hj (k|⟨v,d⟩) hu hv
  · exact hr hi hj ((tag.mp hu).symm.trans (tag.mp hv))
  obtain ⟨hi',rfl⟩ := occ.mp hu
  obtain ⟨hj',h⟩ := occ.mp hv
  exact hc _ hi _ hj h _ hi' hj'

omit [DecidableEq C] in
theorem rows_sub (hs : S ⊆ T) : rows S ⊆ rows T := image_mono _ hs

theorem rows_card (ht : Matching (edge H) T) : (rows T).card = T.card :=
  card_image_of_injOn (unique ht)

@[simp] theorem rows_union : rows (T ∪ M) = rows T ∪ rows M := image_union _ _
end

section
omit [Fintype V]
theorem taken_mem (he : e ∈ T) (hv : v ∈ H e.1) : e.2 ∈ taken H T v :=
  taken_iff.mpr ⟨e.1,hv,he⟩

theorem at_sub (hs : S ⊆ T) (v : V) : atVertex H S v ⊆ atVertex H T v :=
  fun _ hx => atVertex_iff.mpr ⟨(atVertex_iff.mp hx).1,hs (atVertex_iff.mp hx).2⟩

theorem taken_sub (hs : S ⊆ T) (v : V) : taken H S v ⊆ taken H T v :=
  image_mono _ (at_sub hs v)

@[simp] theorem at_union : atVertex H (T ∪ M) v = atVertex H T v ∪ atVertex H M v := by
  ext
  simp [and_or_left]

@[simp] theorem at_diff : atVertex H (T \ M) v = atVertex H T v \ atVertex H M v := by
  ext
  simp only [atVertex_iff,mem_sdiff]
  tauto

@[simp] theorem taken_union : taken H (T ∪ M) v = taken H T v ∪ taken H M v := by
  rw [taken,at_union,image_union]
  rfl

theorem at_card (ht : Matching (edge H) T) (v : V) :
    (taken H T v).card = (atVertex H T v).card :=
  card_image_of_injOn (name_inj ht (fun _ he => (atVertex_iff.mp he).2)
    (fun _ he => (atVertex_iff.mp he).1))

theorem star_card (ht : Matching (edge H) T) (v : V) :
    (through H v ∩ rows T).card = (atVertex H T v).card := by
  have hh : through H v ∩ rows T = rows (atVertex H T v) := by
    ext i
    simp
  rw [hh,rows_card (ht.sub (fun _ he => (atVertex_iff.mp he).2))]

theorem at_most (v : V) : (atVertex H T v).card ≤ T.card :=
  card_le_card (fun _ he => (atVertex_iff.mp he).2)
end

end
end ListEFL.Flow.Matrix
end FlowUses

section FlowLegal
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

def Compatible (H : I → Finset V) (T M : Finset (I × C)) :=
  ∀ e ∈ T, e.1 ∉ rows M ∧ ∀ v ∈ H e.1, e.2 ∉ taken H M v

def survivors (H : I → Finset V) (T M : Finset (I × C)) :=
  T.filter fun e => e.1 ∉ rows M ∧ ∀ v ∈ H e.1, e.2 ∉ taken H M v

structure Legal (G : StarGraph H C) (T : Finset (I × C)) : Prop where
  match_rows : Matching (edge H) T
  allowed : ∀ e ∈ T, e.2 ∈ G.available e.1

section
omit [Fintype I] [Fintype V] [Fintype C]
theorem Legal.sub (h : Legal G T) (hs : S ⊆ T) : Legal G S :=
  ⟨h.match_rows.sub hs,fun _ he => h.allowed _ (hs he)⟩

theorem Legal.single (h : c ∈ G.available i) : Legal G {(i,c)} :=
  ⟨fun _ he _ hf _ _ _ => (mem_singleton.mp he).trans (mem_singleton.mp hf).symm,
    fun e he => by rw [mem_singleton.mp he]; exact h⟩

theorem Legal.empty (G : StarGraph H C) : Legal G ∅ :=
  ⟨fun _ he => (notMem_empty _ he).elim,fun _ he => (notMem_empty _ he).elim⟩

end

section
omit [Fintype V]
theorem Compatible.disjoint (h : Compatible H T M) :
    Disjoint (Repair.cover (edge H) T) (Repair.cover (edge H) M) := by
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨⟨i,a⟩,hi,hx⟩ := Repair.mem_cover.mp hu
  obtain ⟨⟨j,b⟩,hj,hy⟩ := Repair.mem_cover.mp hv
  obtain ⟨hr,hc⟩ := h _ hi
  rcases u with k|⟨v,c⟩
  · obtain rfl := tag.mp hx
    obtain rfl := tag.mp hy
    exact hr (row_iff.mpr ⟨b,hj⟩)
  obtain ⟨ha,rfl⟩ := occ.mp hx
  obtain ⟨hb,rfl⟩ := occ.mp hy
  exact hc v ha (taken_iff.mpr ⟨j,hb,hj⟩)

theorem Legal.join (h : Legal G T) (hh : Legal G M) (hc : Compatible H T M) :
    Legal G (T ∪ M) :=
  ⟨h.match_rows.join hh.match_rows hc.disjoint,
   fun e he => (mem_union.mp he).elim (h.allowed e) (hh.allowed e)⟩

theorem Legal.add (h : Legal G T) (hi : i ∉ rows T)
    (hc : c ∈ G.available i) (hf : ∀ v ∈ H i, c ∉ taken H T v) :
    Legal G (insert (i,c) T) := by
  rw [← singleton_union]
  apply (Legal.single hc).join h
  intro e he
  rw [mem_singleton.mp he]
  exact ⟨hi,hf⟩
end

end
end ListEFL.Flow.Matrix
end FlowLegal

section FlowSurvivors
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

def overlay (H : I → Finset V) (T M : Finset (I × C)) := survivors H T M ∪ M

omit [Fintype V] in
theorem row_removals (ht : Matching (edge H) T) (hm : Matching (edge H) M) (v : V) :
    ((atVertex H T v).filter fun e => e.1 ∈ rows M).card ≤ (atVertex H M v).card := by
  rw [← star_card hm]
  apply card_le_card_of_injOn Prod.fst
  · intro e he
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    exact mem_inter.mpr ⟨through_iff.mpr (atVertex_iff.mp ha).1,hb⟩
  exact (unique ht).mono fun _ he => (atVertex_iff.mp (mem_filter.mp he).1).2

omit [Fintype V] in
theorem name_removals (ht : Matching (edge H) T) (hm : Matching (edge H) M) (v : V) :
    ((atVertex H T v).filter fun e => e.2 ∈ taken H M v).card ≤ (atVertex H M v).card := by
  rw [← at_card hm]
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ he => (mem_filter.mp he).2
  exact name_inj ht (fun _ he => (atVertex_iff.mp (mem_filter.mp he).1).2)
    (fun _ he => (atVertex_iff.mp (mem_filter.mp he).1).1)

theorem removal_bound (G : StarGraph H C) (ht : Matching (edge H) T) (hm : Matching (edge H) M)
    (v : V) : (atVertex H (T \ survivors H T M) v).card ≤
      2*(atVertex H M v).card + (G.clashes M T v).card := by
  let A := (atVertex H T v).filter fun e => e.1 ∈ rows M
  let B := (atVertex H T v).filter fun e => e.2 ∈ taken H M v
  have hh : atVertex H (T \ survivors H T M) v ⊆ (A ∪ B) ∪ G.clashes M T v := by
    intro e he
    obtain ⟨hv,ha⟩ := atVertex_iff.mp he
    obtain ⟨he,hn⟩ := mem_sdiff.mp ha
    have hh : e ∈ atVertex H T v := atVertex_iff.mpr ⟨hv,he⟩
    by_cases hr : e.1 ∈ rows M
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hh,hr⟩))
    by_cases hc : e.2 ∈ taken H M v
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hh,hc⟩))
    apply mem_union_right
    refine mem_inter.mpr ⟨offer_iff.mpr ⟨through_iff.mpr hv,?_⟩,he⟩
    by_contra h
    apply hn
    refine mem_filter.mpr ⟨he,hr,?_⟩
    intro u hu
    rw [G.ends hv,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact hc
    exact h
  apply le_trans (card_le_card hh)
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (row_removals ht hm v) (name_removals ht hm v))) le_rfl)

theorem Legal.overlay (ht : Legal G T) (hm : Legal G M) : Legal G (Matrix.overlay H T M) :=
  (ht.sub (filter_subset _ _)).join hm fun _ he => (mem_filter.mp he).2

theorem kept : M ⊆ overlay H T M := subset_union_right

end
end ListEFL.Flow.Matrix
end FlowSurvivors

section FlowLoss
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

def loss (H : I → Finset V) (T S : Finset (I × C)) (v : V) : ℝ :=
  (atVertex H (T \ S) v).card

def holesAt (H : I → Finset V) (T : Finset (I × C)) (v : V) : ℝ :=
  (through H v ∩ missed T).card

omit [Fintype V] in
theorem taken_difference : taken H T v \ taken H S v ⊆ taken H (T \ S) v := by
  intro c hc
  obtain ⟨ht,hs⟩ := mem_sdiff.mp hc
  obtain ⟨i,hv,he⟩ := taken_iff.mp ht
  exact taken_iff.mpr ⟨i,hv,mem_sdiff.mpr ⟨he,fun hi => hs (taken_iff.mpr ⟨i,hv,hi⟩)⟩⟩

omit [Fintype V] in
theorem lost_names : ((taken H T v \ taken H S v).card : ℝ) ≤ loss H T S v :=
  Nat.cast_le.mpr ((card_le_card taken_difference).trans card_image_le)

omit [Fintype V] in
theorem loss_triangle (H : I → Finset V) (T S R : Finset (I × C)) (v : V) :
    loss H T R v ≤ loss H T S v + loss H S R v := by
  have ha : T \ R ⊆ (T \ S) ∪ (S \ R) := by
    intro e he
    obtain ⟨ht,hr⟩ := mem_sdiff.mp he
    by_cases hs : e ∈ S
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hs,hr⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨ht,hs⟩)
  have hh := at_sub (H := H) ha v
  rw [at_union] at hh
  unfold loss
  exact_mod_cast (card_le_card hh).trans (card_union_le _ _)

omit [Fintype V] in
theorem lost_holes (ht : Matching (edge H) T) (hs : Matching (edge H) S) (v : V) :
    holesAt H S v ≤ holesAt H T v + loss H T S v := by
  have hh := card_le_card_sdiff_add_card (s := taken H T v) (t := taken H S v)
  have hx := (Nat.cast_le (α := ℝ)).mpr hh
  have h₀ := congrArg (Nat.cast : ℕ → ℝ) (taken_count ht v)
  have h₁ := congrArg (Nat.cast : ℕ → ℝ) (taken_count hs v)
  push_cast at hx h₀ h₁
  unfold holesAt
  linarith only [hx,h₀,h₁,lost_names (H := H) (T := T) (S := S) (v := v)]

omit [Fintype V] in
theorem added_loss (S : Finset (I × C)) (h : T \ M ⊆ S) :
    loss H T M v ≤ (atVertex H S v).card :=
  Nat.cast_le.mpr (card_le_card (at_sub h _))

theorem overlay_loss (G : StarGraph H C) (ht : Matching (edge H) T)
    (hm : Matching (edge H) M) (v : V) :
    loss H T (overlay H T M) v ≤
      2*((atVertex H M v).card : ℝ) + (G.clashes M T v).card := by
  have hs : T \ overlay H T M ⊆ T \ survivors H T M :=
    fun _ he => mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,
      fun hx => (mem_sdiff.mp he).2 (mem_union_left _ hx)⟩
  exact (added_loss _ hs).trans (by exact_mod_cast removal_bound G ht hm v)

theorem overlay_gain (H : I → Finset V) (T M : Finset (I × C)) (v : V) :
    loss H (overlay H T M) T v ≤ (atVertex H M v).card := by
  apply added_loss
  intro e he
  obtain ⟨ha,hb⟩ := mem_sdiff.mp he
  exact (mem_union.mp ha).resolve_left (fun hx => hb (mem_filter.mp hx).1)

end
end ListEFL.Flow.Matrix
end FlowLoss

section FlowTally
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

def popular {X Y : Type} [Fintype Y] [DecidableEq Y] (A : Finset X) (f : X → Finset Y) (b : ℝ) :=
  univ.filter fun y => b ≤ ((A.filter fun x => y ∈ f x).card : ℝ)

section
variable {X Y : Type} [Fintype Y] [DecidableEq Y] {A : Finset X} {f : X → Finset Y}

theorem count_columns (A : Finset X) (f : X → Finset Y) :
    (∑ y, (((A.filter fun x => y ∈ f x).card : ℝ))) = ∑ x ∈ A, ((f x).card : ℝ) := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_boole,show univ.filter (fun y => y ∈ f x) = f x by ext; simp]

theorem popular_bound (A : Finset X) (f : X → Finset Y) (b : ℝ) :
    ((popular A f b).card : ℝ)*b ≤ ∑ x ∈ A, ((f x).card : ℝ) := by
  rw [← count_columns,← nsmul_eq_mul,← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (popular A f b))
    (fun _ _ _ => Nat.cast_nonneg _))
  exact sum_le_sum fun _ h => (mem_filter.mp h).2

theorem unpopular (y : Y) (h : y ∉ popular A f β) :
    ((A.filter fun x => y ∈ f x).card : ℝ) < β :=
  lt_of_not_ge fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
end

theorem at_total (D : Geometry H r n N) (ht : Matching (edge H) T) :
    (∑ v, ((atVertex H T v).card : ℝ)) ≤ (T.card : ℝ)*r := by
  simp_rw [← at_card ht]
  exact occupied_total D T

theorem overlay_total (D : Geometry H 2 n N) (h : G.Initial M T κ d n N)
    (hm : Legal G M) (hd : 0 ≤ d) :
    (∑ v, loss H T (overlay H T M) v) ≤ 20*(M.card : ℝ)+32*d*n*N := by
  have hp := D.Np
  have hn := D.np
  have hc := h.errors.clashes
  have hh := sum_le_sum (s := univ) fun v _ =>
    (overlay_loss G h.matching hm.match_rows v).trans (add_le_add le_rfl (hc v))
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at hh
  have hv := mul_le_mul_of_nonneg_right D.vertices
    (by positivity : 0 ≤ (M.card : ℝ)*16/n+32*d*N)
  have he : n*((M.card : ℝ)*16/n+32*d*N) = (M.card : ℝ)*16+32*d*n*N := by
    field_simp
  linarith only [hh,hv,he,at_total D hm.match_rows]

end
end ListEFL.Flow.Matrix
end FlowTally

section FlowSpecial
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

def demand (G : StarGraph H C) (v : V) := G.frequent v \ G.blocks v
def need (G : StarGraph H C) (S : Finset (I × C)) (v : V) := G.demand v \ taken H S v
def unserved (G : StarGraph H C) (S : Finset (I × C)) (c : C) :=
  G.centres.filter fun v => c ∈ G.need S v
def newlyUsed (G : StarGraph H C) (T S : Finset (I × C)) (c : C) :=
  G.centresᶜ.filter fun v => c ∈ taken H S v \ taken H T v
def special (G : StarGraph H C) (M T : Finset (I × C)) (b : ℝ) :=
  popular G.centres (G.need (overlay H T M)) b ∪ popular G.centresᶜ (taken H M) b

omit [Fintype V] in
theorem need_loss (G : StarGraph H C) (T S : Finset (I × C)) (v : V) :
    ((G.need S v).card : ℝ) ≤ ((G.frequent v \ taken H T v).card : ℝ) + loss H T S v := by
  have hs : G.need S v ⊆ (G.frequent v \ taken H T v) ∪ (taken H T v \ taken H S v) := by
    intro a ha
    obtain ⟨hh,hn⟩ := mem_sdiff.mp ha
    by_cases hx : a ∈ taken H T v
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hn⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hh).1,hx⟩)
  apply le_trans _ (add_le_add le_rfl lost_names)
  exact_mod_cast (card_le_card hs).trans (card_union_le _ _)

def shortage (G : StarGraph H C) (N : ℝ) (v : V) :=
  ((G.frequent v).card : ℝ) - (through H v).card + G.penalty v*(8/N) +
    (G.reference v \ G.frequent v).card

theorem special_cost (D : Geometry H 2 n N) (h : G.Initial M T κ d n N)
    (hm : Legal G M) (hd : 0 ≤ d) (hb : 0 ≤ β) :
    ((G.special M T β).card : ℝ)*β ≤
      (∑ v ∈ G.centres, G.shortage N v) + 22*(M.card : ℝ)+97*d*n*N := by
  have hp := D.Np
  have hx := sum_le_sum (s := G.centres) fun v _ =>
    (G.need_loss T (overlay H T M) v).trans (add_le_add (h.errors.absent v) le_rfl)
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at hx
  have hl := (sum_le_sum_of_subset_of_nonneg (subset_univ G.centres)
    (f := loss H T (overlay H T M)) (fun _ _ _ => Nat.cast_nonneg _)).trans
    (overlay_total D h hm hd)
  have hu := popular_bound G.centres (G.need (overlay H T M)) β
  have hv := (popular_bound G.centresᶜ (taken H M) β).trans
    ((sum_le_sum_of_subset_of_nonneg (subset_univ G.centresᶜ)
      (fun _ _ _ => Nat.cast_nonneg _)).trans (occupied_total D M))
  have hw := (Nat.cast_le (α := ℝ)).mpr (card_union_le (popular G.centres
    (G.need (overlay H T M)) β) (popular G.centresᶜ (taken H M) β))
  rw [Nat.cast_add] at hw
  have he := (Nat.cast_le.mpr (card_le_univ G.centres)).trans D.vertices
  unfold special shortage
  linarith only [hx,hl,hu,hv,mul_le_mul_of_nonneg_right hw hb,
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 65*d*N)]

theorem ordinary (h : c ∉ G.special M T β) :
    ((G.unserved (overlay H T M) c).card : ℝ) < β ∧
      ((G.centresᶜ.filter fun v => c ∈ taken H M v).card : ℝ) < β :=
  ⟨unpopular c (fun hx => h (mem_union_left _ hx)),unpopular c (fun hx => h (mem_union_right _ hx))⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSpecial

section FlowPartner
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

def Partners (H : I → Finset V) (A : Finset I) (D Y : Finset V) (τ : ℝ) :=
  ∀ v ∈ D, ∀ B ⊆ D ∪ Y, τ ≤ (B.card : ℝ) →
    ∃ i ∈ A, ∃ u ∈ B, H i = {v,u}

def EnoughPartners (D Y : Finset V) (τ : ℝ) :=
  2*τ ≤ (Y.card : ℝ) ∨ D.card + τ ≤ (Y.card : ℝ)

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem Partners.next (h : Partners H A D Y τ) (he : EnoughPartners D Y τ)
    (hd : Disjoint D Y) (hv : v ∈ D) :
    ∃ i ∈ A, ∃ u ∈ D ∪ Y, H i = {v,u} ∧
      EnoughPartners (D \ {v,u}) (Y \ {v,u}) τ := by
  have hn := disjoint_left.mp hd hv
  have ha : ∀ u, ((D \ {v,u}).card : ℝ)+1 ≤ D.card := by
    intro u
    have hs : D \ {v,u} ⊆ D.erase v := by
      intro x hx
      obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
      exact mem_erase.mpr ⟨fun he => hh (mem_insert.mpr (.inl he)),hx⟩
    exact_mod_cast (Nat.add_le_add_right (card_le_card hs) 1).trans_eq (card_erase_add_one hv)
  by_cases hh : τ ≤ D.card
  · obtain ⟨i,hi,u,hu,hx⟩ := h v hv D subset_union_left hh
    refine ⟨i,hi,u,mem_union_left _ hu,hx,?_⟩
    have hy : Y \ {v,u} = Y := by
      ext x
      rw [mem_sdiff]
      exact ⟨And.left,fun hy => ⟨hy,fun hm => by
        rw [mem_insert,mem_singleton] at hm
        rcases hm with rfl|rfl
        · exact hn hy
        exact disjoint_left.mp hd hu hy⟩⟩
    rw [hy]
    exact he.imp id fun hx => by linarith only [hx,ha u]
  have hy : D.card + τ ≤ (Y.card : ℝ) := he.elim (fun hx => by linarith only [hx,hh]) id
  obtain ⟨i,hi,u,hu,hx⟩ := h v hv Y subset_union_right
    (by linarith only [hy,Nat.cast_nonneg (α := ℝ) D.card])
  refine ⟨i,hi,u,mem_union_right _ hu,hx,Or.inr ?_⟩
  have hz : Y \ {v,u} = Y.erase u := by
    ext x
    rw [mem_sdiff,mem_insert,mem_singleton,mem_erase]
    exact ⟨fun h => ⟨fun he => h.2 (.inr he),h.1⟩,fun h =>
      ⟨h.2,fun hx => hx.elim (fun he => hn (he ▸ h.2)) h.1⟩⟩
  rw [hz]
  linarith only [ha u,hy,erase_cost Y u]

end
end ListEFL.Flow.Matrix
end FlowPartner

section FlowPairOff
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

omit [Fintype V] [Fintype I] in
theorem Partners.pair (h : Partners H A D Y τ) (he : EnoughPartners D Y τ)
    (hd : Disjoint D Y) :
    ∃ S ⊆ A, Matching H S ∧ D ⊆ Repair.cover H S ∧ Repair.cover H S ⊆ D ∪ Y := by
  induction D using Finset.strongInductionOn generalizing Y with
  | _ D ih =>
    obtain hD|⟨v,hv⟩ := D.eq_empty_or_nonempty
    · subst D
      exact ⟨∅,empty_subset _,by simp [Matching],empty_subset _,by simp [Repair.cover]⟩
    obtain ⟨i,hi,u,hu,hx,hy⟩ := h.next he hd hv
    let B : Finset V := {v,u}
    have ha : D \ B ⊂ D :=
      ⟨sdiff_subset,fun hs => (mem_sdiff.mp (hs hv)).2 (mem_insert_self _ _)⟩
    have hb : (D \ B) ∪ (Y \ B) ⊆ D ∪ Y := union_subset_union sdiff_subset sdiff_subset
    have hp : Partners H A (D \ B) (Y \ B) τ :=
      fun x hx R hr => h x (mem_sdiff.mp hx).1 R (hr.trans hb)
    obtain ⟨S,hs,ht,hd',hc⟩ := ih (D \ B) ha hp hy (hd.mono sdiff_subset sdiff_subset)
    have hn : ∀ x ∈ B, x ∉ Repair.cover H S := by
      intro x hx hh
      exact (mem_union.mp (hc hh)).elim (fun he => (mem_sdiff.mp he).2 hx)
        (fun he => (mem_sdiff.mp he).2 hx)
    refine ⟨insert i S,insert_subset hi hs,ht.add hx (hn v (mem_insert_self _ _))
      (hn u (mem_insert_of_mem (mem_singleton_self _))),?_,?_⟩
    · rw [Repair.cover_insert,hx]
      intro x h
      by_cases hh : x ∈ B
      · exact mem_union_left _ hh
      exact mem_union_right _ (hd' (mem_sdiff.mpr ⟨h,hh⟩))
    rw [Repair.cover_insert,hx]
    exact union_subset (insert_subset (mem_union_left _ hv) (singleton_subset_iff.mpr hu))
      (hc.trans hb)

end
end ListEFL.Flow.Matrix
end FlowPairOff
