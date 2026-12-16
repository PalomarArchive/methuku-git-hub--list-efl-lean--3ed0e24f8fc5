module

public import ListEFL.PrivateColouring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace ListEFL.Repair
open Finset Demands Parity Reserve Orientation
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

def Matching (H : I → Finset V) (T : Finset I) :=
  ∀ i ∈ T, ∀ j ∈ T, ∀ v ∈ H i, v ∈ H j → i = j

def cover (H : I → Finset V) (T : Finset I) := T.biUnion H

section
omit [Fintype I] [Fintype V]
omit [DecidableEq I] in
@[simp] theorem mem_cover : x ∈ cover H T ↔ ∃ i ∈ T, x ∈ H i := mem_biUnion

omit [DecidableEq I] in
theorem cover_sub (h : S ⊆ T) : cover H S ⊆ cover H T :=
  fun _ hx => by
    obtain ⟨i,hi,he⟩ := mem_cover.mp hx
    exact mem_cover.mpr ⟨i,h hi,he⟩

omit [DecidableEq I] [DecidableEq V] in
theorem Matching.sub (ht : Matching H T) (hs : S ⊆ T) : Matching H S :=
  fun i hi j hj => ht i (hs hi) j (hs hj)

theorem Matching.join (ht : Matching H T) (hs : Matching H S)
    (hd : Disjoint (cover H T) (cover H S)) : Matching H (T ∪ S) := by
  intro i hi j hj v hvi hvj
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · exact ht i hi j hj v hvi hvj
  · exact (disjoint_left.mp hd (mem_cover.mpr ⟨i,hi,hvi⟩) (mem_cover.mpr ⟨j,hj,hvj⟩)).elim
  · exact (disjoint_left.mp hd (mem_cover.mpr ⟨j,hj,hvj⟩) (mem_cover.mpr ⟨i,hi,hvi⟩)).elim
  · exact hs i hi j hj v hvi hvj

theorem Matching.pop (ht : Matching H T) (hi : i ∈ T) :
    cover H (T.erase i) = cover H T \ H i := by
  ext v
  rw [mem_sdiff,mem_cover,mem_cover]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact ⟨⟨j,hj,h⟩,fun he => hne (ht _ hj _ hi _ h he)⟩
  · rintro ⟨⟨j,hj,h⟩,hn⟩
    exact ⟨j,mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩,h⟩

theorem Matching.add (ht : Matching H T) (hi : H i = {x,y})
    (hx : x ∉ cover H T) (hy : y ∉ cover H T) : Matching H (insert i T) := by
  have he : Matching H {i} := by simp [Matching]
  rw [← singleton_union]
  refine he.join ht ?_
  simp only [cover,singleton_biUnion,hi]
  exact disjoint_left.mpr (by intro v hv;rcases mem_insert.mp hv with rfl|h;exact hx;exact mem_singleton.mp h ▸ hy)

@[simp] theorem cover_insert : cover H (insert i S) = H i ∪ cover H S := biUnion_insert
@[simp] theorem cover_union : cover H (S ∪ T) = cover H S ∪ cover H T := union_biUnion

omit [DecidableEq I] in
theorem Matching.size (ht : Matching H T) (hh : ∀ i, (H i).card = 2) :
    (cover H T).card = 2*T.card := by
  have hd : (T : Set I).PairwiseDisjoint H := fun i hi j hj hn =>
    disjoint_left.mpr fun v hv hv' => hn (ht i hi j hj v hv hv')
  rw [cover,card_biUnion hd]
  simp [hh,Nat.mul_comm]

omit [DecidableEq I] in
theorem Matching.degree (ht : Matching H T) (v : V) :
    Reserve.degree H T v ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  obtain ⟨hj,hv'⟩ := mem_filter.mp hj
  exact ht i hi j hj v hv hv'
end

end
end ListEFL.Repair
