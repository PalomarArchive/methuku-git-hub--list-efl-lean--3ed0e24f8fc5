module

public import ListEFL.CommonCompletion
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section BalanceStar
namespace ListEFL.Balance
open Finset Demands Orientation Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) {t u w z : ℕ}
    (h : Demands.Near H D W t u w)
    (v : V)
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

def eligible (i : I) := (W i).filter fun c => ∀ x ∈ H i, c ∈ D x
def spokes := univ.filter fun i => v ∈ H i
local notation "E" => eligible H D W
local notation "S" => spokes H v

include h in
theorem eligible_lower (i : I) : nc ≤ (E i).card + 3*w := by
  obtain ⟨x,y,_,he⟩ := card_eq_two.mp (h.pair i)
  have hc : (W i) ⊆ E i ∪ ((D x)ᶜ ∪ (D y)ᶜ) := by
    intro c hc
    by_cases hx : c ∈ D x
    · by_cases hy : c ∈ D y
      · exact mem_union_left _ (mem_filter.mpr ⟨hc,by simp [he,hx,hy]⟩)
      exact mem_union_right _ (mem_union_right _ (mem_compl.mpr hy))
    exact mem_union_right _ (mem_union_left _ (mem_compl.mpr hx))
  have h₁ := (card_le_card hc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [card_compl,card_compl] at h₁
  have := h.vertex x
  have := h.vertex y
  have := h.row i
  omega

include h in
theorem eligible_column (c : C) (hc : c ∈ D v) :
    ((S).filter fun i => c ∉ E i).card ≤ w+t*u := by
  let B := (column D c)ᶜ
  let F (x : V) := univ.filter fun i => v ∈ H i ∧ x ∈ H i
  have he : ((S).filter fun i => c ∉ E i) ⊆
      (univ.filter fun i => v ∈ H i ∧ c ∉ W i) ∪ B.biUnion F := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    have hv := (mem_filter.mp hi).2
    by_cases ha : c ∈ W i
    · refine mem_union_right _ ?_
      by_contra hf
      exact hn (mem_filter.mpr ⟨ha,fun x hx => by
        by_contra hm
        exact hf (mem_biUnion.mpr ⟨x,mem_compl.mpr (fun h' => hm (mem_column.mp h')),
          mem_filter.mpr ⟨mem_univ _,hv,hx⟩⟩)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv,ha⟩)
  refine (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add (h.incidence _ _ hc) (card_biUnion_le.trans ?_)))
  have hh (x) (hx : x ∈ B) : (F x).card ≤ t :=
    h.cap v x (by rintro rfl;exact mem_compl.mp hx (mem_column.mpr hc))
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left t (by unfold B; rw [card_compl]; have := (h.supply c).2;omega)

include h in
theorem star_hall (hroom : 4*w+t*u ≤ nc) (T : Finset ↥(S)) :
    T.card ≤ (T.biUnion (fun i => E i.val)).card := by
  rcases T.eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]
  by_cases hd : D v ⊆ T.biUnion (fun i => E i.val)
  · refine (card_le_univ _).trans ?_
    rw [Fintype.card_coe,show (S).card = deg H v from rfl,h.balance]
    exact card_le_card hd
  obtain ⟨c,hc,hf⟩ := not_subset.mp hd
  have hh : T.card ≤ w+t*u := by
    refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
      (eligible_column H D W h v _ hc)
    exact fun j hj => mem_filter.mpr ⟨j.2,fun he => hf (mem_biUnion.mpr ⟨j,hj,he⟩)⟩
  have := eligible_lower H D W h i.val
  exact (show T.card ≤ (E i.val).card by omega).trans
    (card_le_card (subset_biUnion_of_mem (fun i : ↥(S) => E i.val) hi))

include h in
theorem star_colour (ht : 0 < nc) (hroom : 4*w+t*u ≤ nc) :
    ∃ f, Legal H D W (S) f ∧ ∀ c, (uses (S) f c).card ≤ 1 := by
  obtain ⟨g,hg,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun i : ↥(S) => E i.val)).mp (star_hall H D W h v hroom)
  obtain ⟨c₀⟩ := Fintype.card_pos_iff.mp ht
  let f (i : I) := if hi : i ∈ S then g ⟨i,hi⟩ else c₀
  have hh (i) (hi : i ∈ S) : f i ∈ E i := by
    rw [show f i = g ⟨i,hi⟩ from dite_eq_left hi]
    exact hs ⟨i,hi⟩
  have hi (i) (hi : i ∈ S) (j) (hj : j ∈ S) (he : f i = f j) : i = j := by
    unfold f at he
    rw [dite_eq_left hi,dite_eq_left hj] at he
    exact congrArg Subtype.val (hg he)
  refine ⟨f,⟨fun i h => (mem_filter.mp (hh i h)).1,
    fun i h => (mem_filter.mp (hh i h)).2,fun i h j h' hn _ he => hn (hi i h j h' he)⟩,?_⟩
  intro c
  exact card_le_one.mpr fun i h j h' => hi i (mem_filter.mp h).1 j (mem_filter.mp h').1
    ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)

end
end ListEFL.Balance
end BalanceStar

section BalanceStarRest
namespace ListEFL.Balance
open Finset Demands Orientation Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) {t u w z : ℕ}
    (h : Demands.Near H D W t u w)
    (v : V)
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable [DecidableEq I] (f : I → C)
    (hf : Legal H D W (spokes H v) f)
local notation "S" => spokes H v
local notation "U" => univ.erase v
local notation "R" => (S)ᶜ
local notation "D₁" => rest H D (S) f

def trim (i : ↥(R)) := ListEFL.Near.pull (U) (H i.val)
local notation "H₁" => trim H v

theorem trim_sub (i : ↥(R)) : H i.val ⊆ U := by
  intro x hx
  refine mem_erase.mpr ⟨?_,mem_univ _⟩
  rintro rfl
  exact mem_compl.mp i.2 (mem_filter.mpr ⟨mem_univ _,hx⟩)

include hf in
omit [Fintype V] [Fintype C] [DecidableEq I] in
theorem rest_size (x : V) :
    (D₁ x).card + degree H (S) x = (D x).card := by
  have hs := used_sub H D W (S) f hf x
  rw [rest,← used_degree H D W _ _ hf,card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)]

include h hf in
omit [DecidableEq I] in
theorem rest_zero : D₁ v = ∅ := by
  apply card_eq_zero.mp
  have he := rest_size H D W v f hf v
  have hu : degree H (S) v = deg H v := by
    simp [degree,spokes,filter_filter,deg]
  rw [hu,h.balance] at he
  omega

include h hf in
theorem trim_near (hq : ∀ c, (uses (S) f c).card ≤ 1) :
    Demands.Near (H₁) (fun x : ↥(U) => D₁ x) (fun i => W i.val) t (u+2) (w+t) := by
  refine ⟨fun i => (ListEFL.Near.pull_eq _ _ (trim_sub H v i)).trans (h.pair _),
    ?_,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    simp only [trim,ListEFL.Near.pull_mem]
    rw [restricted_card (R) (fun i => x.val ∈ H i ∧ y.val ∈ H i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans
      (h.cap _ _ fun he => hxy (Subtype.ext he))
  · intro x
    have hd := rest_size H D W v f hf x
    have he := degree_split H (S) x
    rw [h.balance] at he
    simp only [deg,trim,ListEFL.Near.pull_mem]
    rw [restricted_card (R) (fun i => x.val ∈ H i)]
    change degree H (R) x = _
    omega
  · intro c
    have he : column (fun x : ↥(U) => D₁ x) c = ListEFL.Near.pull (U) (column (D₁) c) := by
      ext x
      simp only [mem_column,ListEFL.Near.pull_mem]
    have hs : column (D₁) c ⊆ U := by
      intro x hx
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      have hc := mem_column.mp hx
      rw [rest_zero H D W h x f hf] at hc
      exact notMem_empty _ hc
    rw [he,ListEFL.Near.pull_eq _ _ hs,Fintype.card_coe]
    have := column_split H D W (S) f h.pair hf c
    have := card_le_univ (U)
    have := hq c
    obtain ⟨he,hc⟩ := h.supply c
    constructor <;> omega
  · intro x
    have hd := rest_size H D W v f hf x
    have ht : degree H (S) x ≤ t := by
      unfold degree spokes
      rw [filter_filter]
      exact h.cap v x (mem_erase.mp x.2).1.symm
    have := h.vertex x
    omega
  · intro i
    exact (h.row i.val).trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  · intro x c hc
    simp only [trim,ListEFL.Near.pull_mem]
    rw [restricted_card (R) (fun i => x.val ∈ H i ∧ c ∉ W i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans
      ((h.incidence _ _ (mem_sdiff.mp hc).1).trans (Nat.le_add_right _ _))

include h hf in
theorem trim_restore (h₁ : Exact (H₁) (fun x : ↥(U) => D₁ x) (fun i => W i.val)) :
    Exact H D W := by
  apply Demands.restore H D W (S) f hf
  obtain ⟨g,hg,hp,hd⟩ := h₁
  refine ⟨g,hg,?_,?_⟩
  · rintro i j hn ⟨x,hx⟩
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    exact hp i j hn ⟨⟨x,trim_sub H v i hx⟩,mem_inter.mpr
      ⟨(ListEFL.Near.pull_mem _ _).mpr hx,(ListEFL.Near.pull_mem _ _).mpr hy⟩⟩
  · intro x c
    by_cases hx : x = v
    · subst x
      rw [rest_zero H D W h v f hf]
      exact ⟨fun h => (notMem_empty _ h).elim,fun ⟨i,hi,_⟩ =>
        (mem_compl.mp i.2 (mem_filter.mpr ⟨mem_univ _,hi⟩)).elim⟩
    have hv : x ∈ U := mem_erase.mpr ⟨hx,mem_univ _⟩
    simpa only [trim,ListEFL.Near.pull_mem] using hd ⟨x,hv⟩ c

end
end ListEFL.Balance
end BalanceStarRest

section BalanceVertex
namespace ListEFL.Balance
open Finset Demands Orientation Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) {t u w z : ℕ}
    (h : Demands.Near H D W t u w)
    (v : V)
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

def Complete (n m t u w : ℕ) :=
  ∀ (I V C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C),
    Fintype.card V = n → Fintype.card C = m → Demands.Near H D W t u w → Exact H D W

variable {n m k : ℕ}

theorem vertex_step (hm : 0 < m) (ha : 4*w+t*u ≤ m)
    (hc : Complete n m t (u+2) (w+t)) : Complete (n+1) m t u w := by
  intro I V C _ _ _ _ _ H D W hv he h
  have ht : 0 < Fintype.card V := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp ht
  obtain ⟨f,hf,hq⟩ := star_colour H D W h v (by omega) (by omega)
  refine trim_restore H D W h v f hf (hc _ _ _ _ _ _ ?_ he
    (trim_near H D W h v f hf hq))
  rw [Fintype.card_coe,card_erase_of_mem (mem_univ v),card_univ,hv]
  omega

theorem trim_many (hm : 0 < m) (ha : 4*(w+k*t)+t*(u+2*k) ≤ m)
    (hc : Complete n m t (u+2*k) (w+k*t)) : Complete (n+k) m t u w := by
  induction k generalizing u w with
  | zero => simpa using hc
  | succ k ih =>
    rw [Nat.succ_mul k t] at ha hc
    have he : u+2*k.succ = u+2+2*k := by omega
    have h' : w+(k*t+t) = w+t+k*t := by omega
    rw [he,h'] at ha hc
    refine vertex_step hm ?_ (ih ha hc)
    have h₁ := Nat.mul_le_mul_left t (show u ≤ u+2+2*k by omega)
    omega

end
end ListEFL.Balance
end BalanceVertex

section BalanceColour
namespace ListEFL.Balance
open Finset Demands Orientation Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) {t u w z : ℕ}
    (h : Demands.Near H D W t u w)
    (v : V)
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

variable [DecidableEq I] (c : C) (S : Finset I)
variable (hs : ∀ x, degree H S x = if c ∈ D x then 1 else 0)
local notation "B" => univ.erase c
local notation "R" => Sᶜ
local notation "D₁" => fun x => ListEFL.Near.pull (B) (D x)
local notation "W₁" => fun i : ↥(R) => ListEFL.Near.pull (B) (W (Subtype.val i))
local notation "H₁" => fun i : ↥(R) => H (Subtype.val i)

include h in
theorem choose_name (ht : 0 < t) (hz : t*nv ≤ nc+z)
    (hb : 2*(z+2*w)+t*u ≤ t*nv) :
    ∃ S, (∀ i ∈ S, c ∈ W i) ∧ ∀ x, degree H S x = if c ∈ D x then 1 else 0 := by
  let T := univ.filter (fun i => c ∈ W i)
  have he (x) (hx : x ∈ column D c) : t*nv ≤ degree H T x + (z+2*w) := by
    have hh : degree H T x + (univ.filter fun i => x ∈ H i ∧ c ∉ W i).card = deg H x := by
      have hh := card_filter_add_card_filter_not
        (s := univ.filter fun i => x ∈ H i) (fun i => c ∈ W i)
      simp only [filter_filter] at hh
      simpa only [degree,T,filter_filter,deg,and_comm] using hh
    have := h.incidence x c (mem_column.mp hx)
    have := h.vertex x
    rw [h.balance] at hh
    omega
  have hh := Nat.mul_le_mul_left t (h.supply c).2
  rw [mul_add] at hh
  obtain ⟨A,ha,hA⟩ := Reserve.perfect H T (column D c) h.pair ht h.cap (h.supply c).1 he (by omega)
  exact ⟨A,fun _ hi => (mem_filter.mp (ha hi)).2,fun x => by simpa only [mem_column] using hA x⟩

omit [DecidableEq I] [Fintype V] [Fintype I] [Fintype C] in
include hs in
theorem one_legal (h : ∀ i ∈ S, c ∈ W i) : Legal H D W S (fun _ => c) := by
  have he (x) : degree H S x ≤ 1 := by rw [hs];split <;> omega
  refine ⟨h,?_,?_⟩
  · intro i hi x hx
    have hh : 0 < degree H S x := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩⟩
    by_contra hn
    rw [hs,ite_eq_right hn] at hh
    omega
  · rintro i hi j hj hn ⟨x,hx⟩ _
    exact hn (card_le_one.mp (he x) _ (mem_filter.mpr ⟨hi,(mem_inter.mp hx).1⟩) _
      (mem_filter.mpr ⟨hj,(mem_inter.mp hx).2⟩))

omit [DecidableEq I] [Fintype V] [Fintype I] [DecidableEq V] in
theorem erased_size (A : Finset C) :
    (ListEFL.Near.pull (B) A).card + (if c ∈ A then 1 else 0) = A.card := by
  have he : ListEFL.Near.pull (B) A = ListEFL.Near.pull (B) (A.erase c) := by
    ext x
    rw [ListEFL.Near.pull_mem,ListEFL.Near.pull_mem,mem_erase]
    exact (and_iff_right (mem_erase.mp x.2).1).symm
  rw [he,ListEFL.Near.pull_eq _ _ (erase_subset_erase _ (subset_univ _))]
  split
  next h => exact card_erase_add_one h
  next h => simp [h]

end
end ListEFL.Balance
end BalanceColour

section BalanceColourRest
namespace ListEFL.Balance
open Finset Demands Orientation Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) {t u w z : ℕ}
    (h : Demands.Near H D W t u w)
    (v : V)
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

variable [DecidableEq I] (c : C) (S : Finset I)
variable (hs : ∀ x, degree H S x = if c ∈ D x then 1 else 0)
local notation "B" => univ.erase c
local notation "R" => Sᶜ
local notation "D₁" => fun x => ListEFL.Near.pull (B) (D x)
local notation "W₁" => fun i : ↥(R) => ListEFL.Near.pull (B) (W (Subtype.val i))
local notation "H₁" => fun i : ↥(R) => H (Subtype.val i)

include h hs in
theorem erase_near : Demands.Near (H₁) (D₁) (W₁) t u w := by
  refine ⟨fun _ => h.pair _,?_,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    rw [restricted_card (R) (fun i => x ∈ H i ∧ y ∈ H i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (h.cap x y hxy)
  · intro x
    rw [restricted_degree]
    have he := degree_split H S x
    rw [h.balance,hs] at he
    have := erased_size c (D x)
    omega
  · intro b
    have he : column (D₁) b = column D b.val := by
      ext x
      simp only [mem_column,ListEFL.Near.pull_mem]
    rw [he];exact h.supply _
  · intro x
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ c),card_univ]
    have hh := erased_size c (D x)
    have := h.vertex x
    split at hh <;> omega
  · intro i
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ c),card_univ]
    have hh := erased_size c (W i.val)
    have := h.row i.val
    split at hh <;> omega
  · intro x b hc
    simp only [ListEFL.Near.pull_mem] at hc ⊢
    rw [restricted_card (R) (fun i => x ∈ H i ∧ b.val ∉ W i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (h.incidence _ _ hc)

include hs in
omit [Fintype V] in
theorem erase_restore (hl : ∀ i ∈ S, c ∈ W i) (he : Exact (H₁) (D₁) (W₁)) : Exact H D W := by
  have h' := one_legal H D W c S hs hl
  apply Demands.restore H D W S _ h'
  obtain ⟨g,hg,hp,hd⟩ := he
  refine ⟨fun i => (g i).val,fun i => (ListEFL.Near.pull_mem _ _).mp (hg i),
    fun i j hn hi h => hp i j hn hi (Subtype.ext h),?_⟩
  intro x d
  constructor
  · intro hx
    obtain ⟨hdx,hn⟩ := mem_sdiff.mp hx
    have hdc : d ≠ c := by
      rintro rfl
      have hq : 0 < degree H S x := by rw [hs,ite_eq_left hdx];decide
      obtain ⟨i,hi⟩ := card_pos.mp hq
      exact hn ((mem_used H).mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2,rfl⟩)
    let b : ↥(B) := ⟨d,mem_erase.mpr ⟨hdc,mem_univ _⟩⟩
    obtain ⟨i,hi,hi'⟩ := (hd x b).mp ((ListEFL.Near.pull_mem _ _).mpr hdx)
    exact ⟨i,hi,congrArg Subtype.val hi'⟩
  · rintro ⟨i,hi,rfl⟩
    refine mem_sdiff.mpr ⟨(ListEFL.Near.pull_mem _ _).mp ((hd x (g i)).mpr ⟨i,hi,rfl⟩),?_⟩
    intro hu
    obtain ⟨_,_,_,hh⟩ := (mem_used H).mp hu
    exact (mem_erase.mp (g i).2).1 hh.symm

variable {n m k : ℕ}

theorem colour_step (ht : 0 < t) (hz : t*n ≤ m+z)
    (hb : 2*(z+2*w)+t*u ≤ t*n) (h₀ : Complete n m t u w) :
    Complete n (m+1) t u w := by
  intro I V C _ _ _ _ _ H D W hv he h
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  obtain ⟨A,ha,hs⟩ := choose_name H D W h c ht (z := z) (by rw [he,hv];omega) (by rwa [hv])
  refine erase_restore H D W c A hs ha (h₀ _ _ _ _ _ _ hv ?_ (erase_near H D W h c A hs))
  rw [Fintype.card_coe,card_erase_of_mem (mem_univ c),card_univ,he]
  omega

theorem remove_colours (ht : 0 < t) (hz : t*n ≤ m+z)
    (hb : 2*(z+2*w)+t*u ≤ t*n) (h₀ : Complete n m t u w) (k : ℕ) :
    Complete n (m+k) t u w := by
  induction k with
  | zero => exact h₀
  | succ k ih => exact colour_step (m := m+k) ht (by omega) hb ih

end
end ListEFL.Balance
end BalanceColourRest

section BalanceSize
namespace ListEFL.Balance
open Finset Demands Orientation Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) {t u w z : ℕ}
    (h : Demands.Near H D W t u w)
    (v : V)
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

/-- Orders divisible by four and an exact palette of t(n-1) colours. -/
def Normalized : Prop :=
  ∀ t : ℕ, 0 < t → ∃ K : ℕ, 0 < K ∧ ∀ n u w : ℕ, 4 ∣ n → K ≤ n →
    K*(u+w) ≤ n → Complete n (t*(n-1)) t u w

variable {n m K d e : ℕ}

theorem bound (hn : 100*(K+1)*(t+1) ≤ n)
    (he : 100*(K+1)*(t+1)*e ≤ n) (hd : d ≤ e+3) :
    K+2+d+e+2*t+4*(t*e+d*t)+t*(e+2*d)+K*((e+2*d)+(t*e+d*t)) ≤ n := by
  have hl := Nat.mul_le_mul_left (1+6*t+2*K+K*t) hd
  linarith only [hl,hn,he,Nat.zero_le (K*t*e),Nat.zero_le (K*e),Nat.zero_le (t*e),
    Nat.zero_le (K*t),Nat.zero_le e,Nat.zero_le K,Nat.zero_le t]

theorem sized (ht : 0 < t)
    (hc : ∀ n u w : ℕ, 4 ∣ n → K ≤ n → K*(u+w) ≤ n → Complete n (t*(n-1)) t u w)
    (hn : 100*(K+1)*(t+1) ≤ n) (he : 100*(K+1)*(t+1)*e ≤ n)
    (hm : t*n ≤ m+e) : Complete n m t e (t*e) := by
  let d := e+(n-e)%4
  have hd : d ≤ e+3 := by unfold d;omega
  have hb := bound hn he hd
  let a := n-d
  have han : n = a+d := by unfold a;omega
  have ha : 4 ∣ a := by unfold a d;omega
  have hz : t*a = t*(a-1)+t := by
    rw [← Nat.mul_succ,show (a-1).succ = a by omega]
  have hla : a ≤ t*a := Nat.le_mul_of_pos_left _ ht
  have hld : d ≤ t*d := Nat.le_mul_of_pos_left _ ht
  have hm' : t*a ≤ m := by
    rw [han,Nat.mul_add] at hm
    have : e ≤ d := Nat.le_add_right _ _
    omega
  rw [han]
  refine trim_many (by omega) (by omega) ?_
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show t*(a-1) ≤ m by omega)
  rw [hk]
  exact remove_colours ht hz.le (by omega) (hc a _ _ ha (by omega) (by omega)) k

end
end ListEFL.Balance
end BalanceSize

section BalanceInput
namespace ListEFL.Balance
open Finset Demands Orientation Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) {t u w z : ℕ}
    (h : Demands.Near H D W t u w)
    (v : V)
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

variable {e : ℕ} (hi : Demands.Input H D W t e)
local notation "P" => fun j : I × Fin t => H (Prod.fst j)
local notation "L" => fun j : I × Fin t => W (Prod.fst j)

include hi in
theorem rows : deg H v * t = (D v).card := by
  obtain ⟨a,_,hr,hc⟩ := hi.lattice
  have he := sum_congr (s₁ := univ.filter fun i => v ∈ H i) rfl (fun i _ => hr i)
  rw [sum_comm,sum_const,nsmul_eq_mul] at he
  simp_rw [hc,mem_column] at he
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one] at he
  unfold deg
  exact_mod_cast he.symm

include hi in
theorem even (c : C) : (column D c).card % 2 = 0 := by
  obtain ⟨a,_,_,hc⟩ := hi.lattice
  have he := sum_congr (s₁ := univ) rfl (fun v _ => hc v c)
  simp_rw [sum_filter] at he
  rw [sum_comm,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_one] at he
  simp_rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,hi.pair] at he
  rw [← mul_sum] at he
  norm_num at he
  omega

include hi in
theorem missing (c : C) (hc : c ∈ D v) :
    (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ e := by
  obtain ⟨f,hf,hf'⟩ := opposite_end H hi.pair hi.inj v
  refine le_trans (card_le_card_of_injOn f ?_ ?_) (hi.flag v c hc)
  · intro i hu
    obtain ⟨hv,hw⟩ := (mem_filter.mp hu).2
    apply mem_compl.mpr
    intro hl
    obtain ⟨j,hj,hc'⟩ := (mem_link H D W).mp hl
    have : i = j := hi.inj ((hf i hv).1.trans hj.symm)
    exact hw (this.symm ▸ (mem_filter.mp hc').1)
  · intro i hi' j hj'
    exact hf' i j (mem_filter.mp hi').2.1 (mem_filter.mp hj').2.1

include hi in
theorem simple (y : V) (hne : v ≠ y) :
    (univ.filter fun i => v ∈ H i ∧ y ∈ H i).card ≤ 1 := by
  have he (i) (hu : v ∈ H i ∧ y ∈ H i) : {v,y} = H i :=
    eq_of_subset_of_card_le (insert_subset hu.1 (singleton_subset_iff.mpr hu.2))
      (by rw [hi.pair,card_insert_of_notMem (by simp [hne]),card_singleton])
  exact card_le_one.mpr (fun i hi' j hj' => hi.inj
    ((he i (mem_filter.mp hi').2).symm.trans (he j (mem_filter.mp hj').2)))

theorem copy_count (p : I → Prop) [DecidablePred p] :
    (univ.filter fun i : I × Fin t => p i.1).card = (univ.filter p).card * t := by
  rw [card_filter,Fintype.sum_prod_type,card_filter,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hp : p i <;> simp [hp]

include hi in
theorem copies (ht : 0 < t) : Demands.Near (P) D (L) t e (t*e) := by
  have het : e ≤ t*e := Nat.le_mul_of_pos_left _ ht
  refine ⟨fun _ => hi.pair _,?_,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    rw [copy_count (fun i => x ∈ H i ∧ y ∈ H i)]
    simpa using Nat.mul_le_mul_right t (simple H D W x hi y hxy)
  · intro x
    unfold deg
    rw [copy_count (fun i => x ∈ H i)]
    exact rows H D W x hi
  · intro c
    refine ⟨even H D W hi c,?_⟩
    have := hi.colour c
    rw [card_compl] at this
    omega
  · intro x
    have := hi.vertex x
    rw [card_compl] at this
    omega
  · intro i
    have := hi.physical i.1
    rw [card_compl] at this
    have hx : (names H D W i.1).card ≤ (W i.1).card := card_le_card (filter_subset _ _)
    omega
  · intro x c hc
    rw [copy_count (fun i => x ∈ H i ∧ c ∉ W i),Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (missing H D W x hi c hc)

end
end ListEFL.Balance
end BalanceInput

section BalanceDesign
namespace ListEFL.Balance
open Finset Demands Orientation Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) {t u w z : ℕ}
    (h : Demands.Near H D W t u w)
    (v : V)
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

variable {e : ℕ} (hi : Demands.Input H D W t e)
local notation "P" => fun j : I × Fin t => H (Prod.fst j)
local notation "L" => fun j : I × Fin t => W (Prod.fst j)

omit [Fintype V] [Fintype C] in
theorem flags (f : I × Fin t → C) (c : C) :
    (∑ i ∈ univ.filter (fun i => v ∈ H i), (univ.filter fun j => f (i,j) = c).card) =
      (univ.filter fun j => v ∈ H j.1 ∧ f j = c).card := by
  rw [sum_filter,card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl ?_
  intro i _
  by_cases h' : v ∈ H i <;> simp [h']

theorem recover (hc : Exact (P) D (L)) :
    ∃ a, Design.Decomposition H W (column D) (fun _ => t) a := by
  obtain ⟨f,hf,hp,hd⟩ := hc
  refine ⟨fun i c => (univ.filter fun j => f (i,j) = c).card,?_,?_,?_⟩
  · intro i c hh
    obtain ⟨j,hj⟩ := card_pos.mp hh
    rw [← (mem_filter.mp hj).2]
    exact hf (i,j)
  · intro i
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  · intro x c
    rw [flags]
    simp only [mem_column]
    let S := univ.filter fun j : I × Fin t => x ∈ H j.1 ∧ f j = c
    have ha : S.card ≤ 1 := by
      apply card_le_one.mpr
      intro j hj k hk
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
      obtain ⟨h₃,h₄⟩ := (mem_filter.mp hk).2
      by_contra hn
      exact hp j k hn ⟨x,mem_inter.mpr ⟨h₁,h₃⟩⟩ (h₂.trans h₄.symm)
    have hb : 0 < S.card ↔ c ∈ D x := by
      rw [hd,card_pos]
      simp [Finset.Nonempty,S]
    change S.card = _
    split <;> rename_i h
    · have := hb.mpr h
      exact Nat.le_antisymm ha this
    · exact Nat.eq_zero_of_not_pos (mt hb.mp h)

theorem designs (h₀ : Normalized) : Scale.Designs := by
  intro t ht
  obtain ⟨K,_,hc⟩ := h₀ t ht
  refine ⟨100*(K+1)*(t+1),by positivity,?_⟩
  intro V _ _ N e hn he I C _ _ _ H D W _ hi
  exact recover H D W (sized ht hc hn he hi.lower _ _ _ _ _ _ rfl rfl (copies H D W hi ht))

theorem sufficient (h₀ : Normalized) (hF : FractionalCompletion) : BoundedCodegree :=
  of_designs_and_fractional (designs h₀) hF

end
end ListEFL.Balance
end BalanceDesign

section Cyclic
/-! # Cyclic labelling of an arbitrary multigraph -/
namespace ListEFL
open Finset
variable {ι C : Type} {n t : ℕ} {H : ι → Finset (Fin n)} {s : Finset ι}

private theorem distinguish (hc : CodegreeLE H s t) (hh : ∀ i ∈ s, (H i).card = 2) :
    ∃ m : ↥s → Fin t, ∀ i j : ↥s, H i.val = H j.val → m i = m j → i = j := by
  classical
  let R (A : Finset (Fin n)) := s.filter (fun i => H i = A)
  have hr (A : Finset (Fin n)) : (R A).card ≤ t := by
    by_cases h : A.card = 2
    · obtain ⟨x,y,hxy,hA⟩ := card_eq_two.mp h
      apply le_trans (card_le_card _) (hc x y hxy)
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,by simp [he,hA]⟩
    · have he : R A = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        obtain ⟨hi,hi'⟩ := mem_filter.mp hi
        exact h (hi' ▸ hh i hi)
      simp [he]
  let f (A) : ↥(R A) ↪ Fin t :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hr A))
  let m (i : ↥s) := f (H i.val) ⟨i.val,mem_filter.mpr ⟨i.property,rfl⟩⟩
  have aux (A) (i : ↥s) (hi : H i.val = A) :
      m i = f A ⟨i.val,mem_filter.mpr ⟨i.property,hi⟩⟩ := by subst A; rfl
  refine ⟨m,fun i j h he => ?_⟩
  rw [aux _ i h,aux _ j rfl] at he
  exact Subtype.ext (congrArg (fun z : ↥(R (H j.val)) => z.val) ((f _).injective he))

/-- Give each copy its label within its pair, and the sum of its
endpoints modulo n. Together they specify one of tn slots. -/
theorem cyclic_slots (hn : 0 < n) (hc : CodegreeLE H s t)
    (hh : ∀ i ∈ s, (H i).card = 2) :
    ∃ f : ↥s → Fin (t*n), ∀ i j : ↥s,
      (H i.val ∩ H j.val).Nonempty → f i = f j → i = j := by
  let _ : NeZero n := ⟨hn.ne'⟩
  obtain ⟨m,hm⟩ := distinguish hc hh
  let e : (Fin t × Fin n) ≃ Fin (t*n) := Fintype.equivOfCardEq (by simp)
  refine ⟨fun i => e (m i,∑ x ∈ H i.val, x),?_⟩
  rintro i j ⟨x,hx⟩ he
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  have h := e.injective he
  have he' : (∑ y ∈ H i.val, y) = ∑ y ∈ H j.val, y := congrArg Prod.snd h
  rw [← sum_erase_add _ _ hx,← sum_erase_add _ _ hy] at he'
  have h₁ := card_erase_of_mem hx
  have h₂ := card_erase_of_mem hy
  rw [hh _ i.property] at h₁
  rw [hh _ j.property] at h₂
  obtain ⟨y,hy'⟩ := card_eq_one.mp h₁
  obtain ⟨z,hz'⟩ := card_eq_one.mp h₂
  rw [hy',hz',sum_singleton,sum_singleton] at he'
  have heq : y = z := add_right_cancel he'
  apply hm _ _ _ (congrArg Prod.fst h)
  rw [← insert_erase hx,← insert_erase hy,hy',hz',heq]

end ListEFL
end Cyclic

section Transfer
/-! # Actual list colourings near a common palette

An ordinary proper colouring provides N slots. A translation makes every
slot assigned to a common colour valid on all its rows. Hall's theorem
handles all other slots from colours whose candidate rows pairwise meet.
-/
namespace ListEFL.Slots
open Finset
variable {I C : Type} [DecidableEq C] {N k : ℕ}

/-- A cyclic shift avoids every omitted common entry if there are fewer
than N omissions altogether. -/
theorem translate [Fintype I] (hn : 0 < N) (T : Finset C) (L : I → Finset C)
    (hs : T.card + k = N) (f : I → Fin N) (hm : (∑ i, (T \ L i).card) < N) :
    ∃ g : I → ↥T ⊕ Fin k, (∀ i j, g i = g j → f i = f j) ∧
      ∀ i a, g i = .inl a → a.val ∈ L i := by
  let _ : NeZero N := ⟨hn.ne'⟩
  let e : Fin N ≃ (↥T ⊕ Fin k) := Fintype.equivOfCardEq (by simpa using hs.symm)
  let c (i : I) (a : ↥(T \ L i)) : ↥T := ⟨a.val,(mem_sdiff.mp a.property).1⟩
  let B (i : I) := (T \ L i).attach.image fun a => e.symm (.inl (c i a)) - f i
  have hB : (univ.biUnion B).card < (univ : Finset (Fin N)).card := by
    rw [card_univ,Fintype.card_fin]
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun i _ => ?_)) hm
    exact card_image_le.trans card_attach.le
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card hB
  refine ⟨fun i => e (d + f i),fun i j hij => add_left_cancel (e.injective hij),?_⟩
  intro i a ha
  by_contra h
  let x : ↥(T \ L i) := ⟨a.val,mem_sdiff.mpr ⟨a.property,h⟩⟩
  apply hd
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨x,mem_attach _ _,?_⟩⟩
  change e.symm (.inl a) - f i = d
  rw [← ha,e.symm_apply_apply,add_sub_cancel_right]

/-- Rows with the same private candidate must have distinct residual
slots. Each colour therefore occurs on at most k such rows. -/
theorem representatives [Fintype I] (P : I → Finset C) (r : I → Fin k)
    (hp : ∀ i, k ≤ (P i).card)
    (hc : ∀ i j c, c ∈ P i → c ∈ P j → r i = r j → i = j) :
    ∃ g : I → C, Function.Injective g ∧ ∀ i, g i ∈ P i := by
  apply (all_card_le_biUnion_card_iff_existsInjective' P).mp
  intro W
  by_cases h : W.Nonempty
  · obtain ⟨i,_⟩ := h
    have hk : 0 < k := (r i).pos
    have hup := sum_cards_le (k := k) W P (W.biUnion P)
      (fun i hi => subset_biUnion_of_mem P hi) (by
        intro c _
        have hinj : Set.InjOn r ↑(W.filter fun i => c ∈ P i) :=
          fun x hx y hy he => hc x y c (mem_filter.mp hx).2 (mem_filter.mp hy).2 he
        simpa using card_le_card_of_injOn r (fun _ _ => mem_univ _) hinj)
    have hlo := sum_le_sum (s := W) fun j _ => hp j
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hlo
    exact Nat.le_of_mul_le_mul_left (hlo.trans hup) hk
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- The common colours have a small total deficit. Each row also has k
private candidates outside the common set, with a pairwise intersection
condition on the rows of each such candidate. -/
theorem transfer [Fintype I] (hn : 0 < N) (T : Finset C) (L P : I → Finset C)
    (hs : T.card + k = N) (f : I → Fin N) (hm : (∑ i, (T \ L i).card) < N)
    (hp : ∀ i, P i ⊆ L i \ T ∧ k ≤ (P i).card)
    (hc : ∀ i j c, c ∈ P i → c ∈ P j → f i = f j → i = j) :
    ∃ g : I → C, (∀ i, g i ∈ L i) ∧ ∀ i j, g i = g j → f i = f j := by
  classical
  obtain ⟨a,ha,hl⟩ := translate hn T L hs f hm
  let R := univ.filter (fun i => ∃ j, a i = .inr j)
  have hr (i : ↥R) : ∃ j, a i.val = .inr j := (mem_filter.mp i.property).2
  choose r hr' using hr
  obtain ⟨g,hg,hg'⟩ := representatives (fun i : ↥R => P i.val) r (fun i => (hp i.val).2)
    (fun i j c hi hj he => Subtype.ext (hc _ _ c hi hj
      (ha _ _ (by rw [hr' i,hr' j,he]))))
  have hx (i : ↥R) : g i ∈ L i.val ∧ g i ∉ T := mem_sdiff.mp ((hp _).1 (hg' i))
  have h (i : I) : ∃ b : C, b ∈ L i ∧
      ((∃ x, a i = .inl x ∧ b = x.val) ∨ (∃ y : ↥R, y.val = i ∧ b = g y)) := by
    cases he : a i with
    | inl x => exact ⟨x.val,hl i x he,Or.inl ⟨x,rfl,rfl⟩⟩
    | inr j =>
      let y : ↥R := ⟨i,mem_filter.mpr ⟨mem_univ _,j,he⟩⟩
      exact ⟨g y,(hx y).1,Or.inr ⟨y,rfl,rfl⟩⟩
  choose b hb hb' using h
  refine ⟨b,hb,fun i j he => ?_⟩
  rcases hb' i with ⟨x,hxi,hx'⟩|⟨x,hxi,hx'⟩ <;>
    rcases hb' j with ⟨y,hyj,hy'⟩|⟨y,hyj,hy'⟩ <;> rw [hx',hy'] at he
  · exact ha _ _ (by rw [hxi,hyj,Subtype.ext he])
  · exact False.elim ((hx y).2 (he ▸ x.property))
  · exact False.elim ((hx x).2 (he.symm ▸ y.property))
  · rw [← hxi,← hyj,hg he]

end ListEFL.Slots

namespace ListEFL
open Finset
variable {ι C : Type} [DecidableEq C] {n t k : ℕ} {H : ι → Finset (Fin n)}
  {s : Finset ι} {L P : ι → Finset C} {T : Finset C}

/-- Integral colouring of multigraphs with a shared palette and private
candidates whose rows pairwise meet. The conclusion is for the actual lists. -/
theorem mixed_graph (hn : 0 < n) (ht : 0 < t) (hc : CodegreeLE H s t)
    (hh : ∀ i ∈ s, (H i).card = 2) (hs : T.card + k = t*n)
    (hm : (∑ i ∈ s, (T \ L i).card) < t*n)
    (hp : ∀ i ∈ s, P i ⊆ L i \ T ∧ k ≤ (P i).card)
    (hi : ∀ i ∈ s, ∀ j ∈ s, ∀ c ∈ P i, c ∈ P j → (H i ∩ H j).Nonempty) :
    Colourable H s L := by
  obtain ⟨f,hf⟩ := cyclic_slots hn hc hh
  obtain ⟨g,hg,hg'⟩ := Slots.transfer (Nat.mul_pos ht hn) T (fun i : ↥s => L i.val)
    (fun i => P i.val) hs f (by rwa [sum_coe_sort s (fun i => (T \ L i).card)]) (fun i => hp _ i.property)
    (fun i j c hi' hj => hf i j (hi _ i.property _ j.property c hi' hj))
  exact ⟨g,hg,fun i j h hmeet he => h (hf i j hmeet (hg' i j he))⟩

theorem common_graph (hn : 0 < n) (ht : 0 < t) (hc : CodegreeLE H s t)
    (hh : ∀ i ∈ s, (H i).card = 2) (hs : T.card = t*n)
    (hm : (∑ i ∈ s, (T \ L i).card) < t*n) : Colourable H s L :=
  mixed_graph (P := fun _ => ∅) (k := 0) hn ht hc hh hs hm (fun _ _ => by simp)
    (fun _ _ _ _ _ h => False.elim (notMem_empty _ h))

end ListEFL
end Transfer

section ExactCases
/-! # Integral subcases of the structural alternatives -/
namespace ListEFL.Instance
open Finset
variable {n t : ℕ} (P : Instance n t)

theorem all_graph (hm : missing P.edges univ t = 0) : graphRows P.edges univ = univ := by
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ]
  exact P.few.trans (Nat.sub_eq_zero_iff_le.mp hm)

theorem pair_size (hm : missing P.edges univ t = 0) (i : P.Row) : (P.edges i).card = 2 := by
  have h : i ∈ graphRows P.edges univ := by rw [P.all_graph hm]; exact mem_univ _
  exact (mem_filter.mp h).2

/-- In the units of the structural theorem, cost below two times tn
already forces an actual list colouring. -/
theorem common_small (hn : 0 < n) (ht : 0 < t) {A : Finset P.Colour}
    (ha : A.card = t*n) (hs : P.commonCost A < 2*((t*n : ℕ) : ℝ)) : P.Solved := by
  rw [P.commonCost_split hn] at hs
  have hmiss : missing P.edges univ t = 0 := by
    by_contra h
    have h₁ : (1 : ℝ) ≤ (missing P.edges univ t : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h₂ := mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (t*n))
    have h₃ : (0 : ℝ) ≤ ∑ i ∈ graphRows P.edges univ, (distance (P.lists i) A : ℝ) := by
      positivity
    linarith
  rw [P.all_graph hmiss] at hs
  apply common_graph hn ht P.codeg (fun i _ => P.pair_size hmiss i) ha
  have hle : (∑ i, (↑(A \ P.lists i).card : ℝ)) ≤ ∑ i, (distance (P.lists i) A : ℝ) :=
    sum_le_sum fun i _ => Nat.cast_le.mpr (Nat.le_add_left _ _)
  have h₀ : (∑ i, (↑(A \ P.lists i).card : ℝ)) < ((t*n : ℕ) : ℝ) := by
    rw [hmiss,Nat.cast_zero] at hs
    linarith
  rw [← Nat.cast_sum] at h₀
  exact Nat.cast_lt.mp h₀

theorem zero_common (hn : 0 < n) (ht : 0 < t) (h : P.Common 0) : P.Solved := by
  obtain ⟨A,ha,hs⟩ := h
  exact P.common_small hn ht ha (hs.trans_lt (by simp; positivity))

private theorem zero_entries {A : Finset P.Colour} {V : Fin n → Finset P.Colour}
    (hs : P.templateCost A V ≤ 0) {x y : Fin n} (h : x ≠ y) :
    (∀ i ∈ P.pairRows x y, P.lists i = A ∪ V x ∪ V y) ∧
      (0 < t → Disjoint (V x) (V y)) := by
  rw [P.templateCost_split] at hs
  let F (a b : Fin n) := (∑ i ∈ P.pairRows a b, (distance (P.lists i) (A ∪ V a ∪ V b) : ℝ)) +
      (↑(t - (P.pairRows a b).card : ℕ) : ℝ) * (A ∪ V a ∪ V b).card +
        (t : ℝ) * (V a ∩ V b).card
  have hf (a b : Fin n) : 0 ≤ F a b := by unfold F; positivity
  have zero : F x y ≤ 0 := by
    have h₁ := single_le_sum (f := F x) (fun b _ => hf x b)
      (show y ∈ univ.erase x from mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)
    have h₂ := single_le_sum (f := fun a => ∑ b ∈ univ.erase a, F a b)
      (fun a _ => sum_nonneg fun b _ => hf a b) (mem_univ x)
    exact h₁.trans (h₂.trans hs)
  unfold F at zero
  have hn : (0:ℝ) ≤ ∑ i ∈ P.pairRows x y,
      (distance (P.lists i) (A ∪ V x ∪ V y) : ℝ) := by positivity
  have hn' : (0:ℝ) ≤ (↑(t - (P.pairRows x y).card : ℕ) : ℝ) *
      (A ∪ V x ∪ V y).card := by positivity
  constructor
  · intro i hi
    have hle : (distance (P.lists i) (A ∪ V x ∪ V y) : ℝ) ≤ ∑ j ∈ P.pairRows x y,
        (distance (P.lists j) (A ∪ V x ∪ V y) : ℝ) :=
      single_le_sum (f := fun j => (distance (P.lists j) (A ∪ V x ∪ V y) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hi
    have hnn : (0:ℝ) ≤ (t : ℝ) * (V x ∩ V y).card := by positivity
    have hzero : distance (P.lists i) (A ∪ V x ∪ V y) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.cast_le.mp (by rw [Nat.cast_zero]; linarith : (↑(distance (P.lists i)
        (A ∪ V x ∪ V y)) : ℝ) ≤ ↑(0 : ℕ))
    unfold distance at hzero
    simp only [Nat.add_eq_zero_iff,card_eq_zero,sdiff_eq_empty_iff_subset] at hzero
    exact Subset.antisymm hzero.1 hzero.2
  · intro ht
    by_contra hd
    have ha : 0 < (V x ∩ V y).card := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
    have hp : (0:ℝ) < (t : ℝ) * (V x ∩ V y).card := by positivity
    linarith

/-- The mixed alternative with zero error, allowing private sets of
different sizes at different vertices. -/
theorem zero_mixed (hn : 0 < n) (ht : 0 < t) {ε : ℝ} (h : P.Mixed ε 0) : P.Solved := by
  obtain ⟨hm,A,V,_,_,hs⟩ := h
  simp only [zero_mul] at hm hs
  have hm' : missing P.edges univ t = 0 := by simpa using hm
  have hrow (i : P.Row) : A ⊆ P.lists i ∧ ∀ c ∈ P.lists i \ A, ∃ x ∈ P.edges i, c ∈ V x := by
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (P.pair_size hm' i)
    have hi : i ∈ P.pairRows x y := by
      simp [pairRows,hxy,graphStar,P.all_graph hm',he]
    rw [(P.zero_entries hs hxy).1 i hi,he]
    constructor
    · intro c hc
      simp [hc]
    · intro c hc
      simp only [mem_sdiff,mem_union] at hc
      rcases hc with ⟨(hc|hc)|hc,hh⟩
      · contradiction
      · exact ⟨x,by simp,hc⟩
      · exact ⟨y,by simp,hc⟩
  have hall (i : P.Row) : A.card + (P.lists i \ A).card = t*n := by
    rw [card_sdiff_of_subset (hrow i).1,Nat.add_sub_of_le (card_le_card (hrow i).1),P.exactLists]
  obtain ⟨i₀,_⟩ := P.shortEdge
  refine mixed_graph (P := fun i => P.lists i \ A) hn ht P.codeg
    (fun i _ => P.pair_size hm' i) (hall i₀) ?_ ?_ ?_
  · have he (i : P.Row) : A \ P.lists i = ∅ := sdiff_eq_empty_iff_subset.mpr (hrow i).1
    simp only [he,card_empty,sum_const_zero]
    exact Nat.mul_pos ht hn
  · intro i _
    exact ⟨Subset.refl _,(Nat.add_left_cancel ((hall i₀).trans (hall i).symm)).le⟩
  · intro i _ j _ c hi hj
    obtain ⟨x,hx,hcx⟩ := (hrow i).2 c hi
    obtain ⟨y,hy,hcy⟩ := (hrow j).2 c hj
    have hxy : x = y := by
      by_contra h
      exact disjoint_left.mp ((P.zero_entries hs h).2 ht) hcx hcy
    exact ⟨x,mem_inter.mpr ⟨hx,hxy.symm ▸ hy⟩⟩

end ListEFL.Instance
end ExactCases
