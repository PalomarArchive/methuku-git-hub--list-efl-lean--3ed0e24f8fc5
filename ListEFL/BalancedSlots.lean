module

public import ListEFL.SmallPalettes
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

section SlotEnergy
/-! # Balancing the uncovered vertices of an injection into slots -/
namespace ListEFL.SlotEnergy
open Finset
variable {B Y V : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
  [Fintype V] [DecidableEq V] (U : B → Y → Finset V) (A : B → Finset Y)
  {K p E : ℕ}

def count (f : B → Y) (v : V) := (univ.filter fun c => v ∈ U c (f c)).card
def cost (K : ℕ) (f : B → Y) := ∑ v, (count U f v - K)^2

omit [Fintype B] [Fintype V] [Fintype Y] [DecidableEq B] [DecidableEq Y] [DecidableEq V] in
private theorem square (n m i j k : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) (he : m+i = n+j) :
    (m-k)^2 + i*(n-k) ≤ (n-k)^2 + j*(2*(n-k)+1) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl|rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl|rfl
  · simp [show m = n by omega]
  · have hh : m-k ≤ (n-k)+1 := by omega
    nlinarith only [Nat.pow_le_pow_left hh 2]
  · by_cases h : n ≤ k
    · simp [show m-k = 0 by omega,show n-k = 0 by omega]
    have hh : n-k = m-k+1 := by omega
    rw [hh]
    nlinarith only [Nat.zero_le (m-k)]
  · rw [show m = n by omega]
    omega

omit [Fintype V] [Fintype Y] [DecidableEq Y] in
private theorem change (f : B → Y) (c : B) (y : Y) (v : V) :
    count U (Function.update f c y) v + (if v ∈ U c (f c) then 1 else 0) =
    count U f v + (if v ∈ U c y then 1 else 0) := by
  have he : ((univ.erase c).filter fun b => v ∈ U b (Function.update f c y b)) =
      ((univ.erase c).filter fun b => v ∈ U b (f b)) := by
    exact filter_congr fun b hb => by rw [Function.update_of_ne (mem_erase.mp hb).1]
  unfold count
  conv_lhs => enter [1]; rw [← insert_erase (mem_univ c),filter_insert,he,Function.update_self]
  conv_rhs => enter [1]; rw [← insert_erase (mem_univ c),filter_insert]
  have hn : c ∉ (univ.erase c).filter (fun b => v ∈ U b (f b)) := by simp
  split_ifs <;> simp only [card_insert_of_notMem hn]

omit [Fintype Y] [DecidableEq Y] in
private theorem swap_cost (f : B → Y) (c : B) (y : Y)
    (h : cost U K f ≤ cost U K (Function.update f c y)) :
    (∑ v ∈ U c (f c), (count U f v-K)) ≤
      ∑ v ∈ U c y, (2*(count U f v-K)+1) := by
  have hs := sum_le_sum (s := univ) fun v _ =>
    square _ _ _ _ K (by split <;> decide) (by split <;> decide) (change U f c y v)
  rw [sum_add_distrib,sum_add_distrib] at hs
  simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter] at hs
  unfold cost at h
  omega

omit [Fintype Y] [Fintype V] [DecidableEq V] [DecidableEq B] in
private theorem eligible (ha : ∀ c, Fintype.card B+p ≤ (A c).card) :
    ∃ f : B → Y, Function.Injective f ∧ ∀ c, f c ∈ A c := by
  apply (all_card_le_biUnion_card_iff_existsInjective' A).mp
  intro S
  by_cases h : S.Nonempty
  · obtain ⟨c,hc⟩ := h
    exact (card_le_univ _).trans ((Nat.le_add_right _ p).trans ((ha c).trans
      (card_le_card (subset_biUnion_of_mem A hc))))
  · simp [not_nonempty_iff_eq_empty.mp h]

omit [Fintype Y] in
theorem minimise (ha : ∀ c, Fintype.card B+p ≤ (A c).card) (K : ℕ) :
    ∃ f : B → Y, Function.Injective f ∧ (∀ c, f c ∈ A c) ∧
      ∀ c, p*(∑ v ∈ U c (f c), (count U f v-K)) ≤
        ∑ y ∈ A c, ∑ v ∈ U c y, (2*(count U f v-K)+1) := by
  classical
  obtain ⟨g,hi,hg⟩ := eligible A ha
  let T := (univ.pi A).image fun f => fun c => f c (mem_univ _)
  let S := T.filter Function.Injective
  have good (f : B → Y) : f ∈ S ↔ Function.Injective f ∧ ∀ c, f c ∈ A c := by
    constructor
    · intro hf
      obtain ⟨hf,hi⟩ := mem_filter.mp hf
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
      exact ⟨hi,fun c => mem_pi.mp ha c (mem_univ _)⟩
    · rintro ⟨hi,hf⟩
      exact mem_filter.mpr ⟨mem_image.mpr ⟨fun c _ => f c,mem_pi.mpr (fun c _ => hf c),rfl⟩,hi⟩
  obtain ⟨f,hf,hmin⟩ := exists_min_image S (cost U K) ⟨g,(good _).mpr ⟨hi,hg⟩⟩
  obtain ⟨hinj,hf'⟩ := (good _).mp hf
  refine ⟨f,hinj,hf',fun c => ?_⟩
  let J := A c \ univ.image f
  have hp : p ≤ J.card := by
    have hh := le_card_sdiff (univ.image f) (A c)
    rw [card_image_of_injective _ hinj,card_univ] at hh
    have := ha c
    unfold J
    omega
  have step (y) (hy : y ∈ J) : Function.update f c y ∈ S := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have hne (b) : f b ≠ y := fun h => hn (mem_image.mpr ⟨b,mem_univ _,h⟩)
    apply (good _).mpr
    constructor
    · intro i j h
      by_cases hi : i = c <;> by_cases hj : j = c
      · exact hi.trans hj.symm
      · rw [hi,Function.update_self,Function.update_of_ne hj] at h
        exact False.elim (hne _ h.symm)
      · rw [hj,Function.update_self,Function.update_of_ne hi] at h
        exact False.elim (hne _ h)
      · rw [Function.update_of_ne hi,Function.update_of_ne hj] at h
        exact hinj h
    · intro i
      by_cases hi : i = c
      · rwa [hi,Function.update_self]
      · rw [Function.update_of_ne hi]; exact hf' _
  have hb := sum_le_sum (s := J) fun y hy => swap_cost U f c y (hmin _ (step y hy))
  rw [sum_const,Nat.nsmul_eq_mul] at hb
  exact (Nat.mul_le_mul_right _ hp).trans (hb.trans (sum_le_sum_of_subset sdiff_subset))

end ListEFL.SlotEnergy
end SlotEnergy

section SlotBalance
/-! # The simultaneous per-vertex bound for an arbitrary number of slots -/
namespace ListEFL.SlotEnergy
open Finset
variable {B Y V : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
  [Fintype V] [DecidableEq V] (U : B → Y → Finset V) (A : B → Finset Y)
  {K p E : ℕ}

omit [Fintype B] [DecidableEq B] in
theorem swap_sum (J : Finset B) (Z : B → Finset V) (w : V → ℕ) :
    (∑ c ∈ J, ∑ v ∈ Z c, w v) = ∑ v, (J.filter fun c => v ∈ Z c).card * w v := by
  have h (c) : ∑ v ∈ Z c, w v = ∑ v, if v ∈ Z c then w v else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => by rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]

omit [Fintype Y] in
theorem assign (ha : ∀ c, Fintype.card B+p ≤ (A c).card)
    (he : ∀ v, (∑ c, ((A c).filter fun y => v ∈ U c y).card) ≤ E)
    (hp : 0 < p) (hk : 0 < K)
    (h₁ : 4*E ≤ p*K) (h₂ : 2*E*Fintype.card V ≤ p*K*K) :
    ∃ f : B → Y, Function.Injective f ∧ (∀ c, f c ∈ A c) ∧
      ∀ v, count U f v ≤ 2*K := by
  obtain ⟨f,hi,hf,hs⟩ := minimise U A ha K
  let q (v) := count U f v - K
  let w (v) := 2*q v + 1
  have h := sum_le_sum (s := univ) fun c _ => hs c
  rw [← mul_sum,swap_sum univ (fun c => U c (f c)) q] at h
  have hr : (∑ c, ∑ y ∈ A c, ∑ v ∈ U c y, w v) ≤ E*(2*(∑ v, q v)+Fintype.card V) := by
    simp_rw [fun c => swap_sum (A c) (U c) w]
    rw [sum_comm]
    have h' := sum_le_sum (s := univ) fun v _ => Nat.mul_le_mul_right (w v) (he v)
    simp_rw [sum_mul] at h'
    rw [← mul_sum] at h'
    refine h'.trans ?_
    simp [w,sum_add_distrib,mul_sum]
  have hl : p*(K*(∑ v, q v)) ≤ E*(2*(∑ v, q v)+Fintype.card V) := by
    refine le_trans (Nat.mul_le_mul_left p ?_) (h.trans hr)
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    change K*q v ≤ count U f v * q v
    rcases le_total K (count U f v) with h'|h'
    · exact Nat.mul_le_mul_right _ h'
    · simp [q,Nat.sub_eq_zero_of_le h']
  have hb : ∑ v, q v ≤ K := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hp hk)
    linarith only [hl,h₂,Nat.mul_le_mul_right (∑ v, q v) h₁]
  refine ⟨f,hi,hf,fun v => ?_⟩
  have := (single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans hb
  unfold q at this
  omega

end ListEFL.SlotEnergy
end SlotBalance

section OpenSlots
/-! # Starting the common matchings from a system of labelled slots -/
namespace ListEFL.OpenSlots
open Finset Orientation Reserve Parity SlotEnergy
variable {I V B Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
  (H : I → Finset V) (D : V → Finset B) (W : I → Finset B) (s : I → Y)
  {t z j a p K w : ℕ}

def valid (c : B) := univ.filter fun i => c ∈ W i ∧ H i ⊆ column D c
def rows (c : B) (y : Y) := (valid H D W c).filter fun i => s i = y
def gaps (c : B) (y : Y) := (column D c).filter fun v => degree H (rows H D W s c y) v = 0
def scarce (j : ℕ) (c : B) := univ.filter fun y => j < (gaps H D W s c y).card

omit [Fintype Y] [Fintype B] [DecidableEq I] in
theorem degree_one (hs : ∀ i j, (H i ∩ H j).Nonempty → s i = s j → i = j)
    (v : V) (c : B) (y : Y) : degree H (rows H D W s c y) v ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  obtain ⟨hj,hv'⟩ := mem_filter.mp hj
  exact hs i j ⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩
    ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

omit [Fintype B] [DecidableEq I] in
theorem at_vertex (hs : ∀ i j, (H i ∩ H j).Nonempty → s i = s j → i = j)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, Fintype.card Y ≤ deg H v + z)
    (hc : ∀ c, t*(column D c)ᶜ.card ≤ w)
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (v : V) (c : B) :
    (univ.filter fun y => v ∈ gaps H D W s c y).card ≤ z+2*w := by
  classical
  by_cases hv : c ∈ D v
  · let F := (valid H D W c).filter fun i => v ∈ H i
    let E := (column D c)ᶜ.biUnion fun x => univ.filter fun i => x ≠ v ∧ x ∈ H i ∧ v ∈ H i
    have he : E.card ≤ w := by
      have hh := sum_le_sum (s := (column D c)ᶜ) fun x _ => cap H ht univ x v
      rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
      exact card_biUnion_le.trans (hh.trans (hc c))
    have hd' : deg H v ≤ F.card+w+w := by
      let A := univ.filter fun i => v ∈ H i ∧ c ∉ W i
      have hh : univ.filter (fun i => v ∈ H i) ⊆ F ∪ E ∪ A := by
        intro i hi
        have hv' := (mem_filter.mp hi).2
        by_cases hw : c ∈ W i
        · by_cases h : H i ⊆ column D c
          · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
              ⟨mem_filter.mpr ⟨mem_univ _,hw,h⟩,hv'⟩))
          obtain ⟨x,hx,hx'⟩ := not_subset.mp h
          have hne : x ≠ v := fun e => hx' (e.symm ▸ mem_column.mpr hv)
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
            ⟨x,mem_compl.mpr hx',mem_filter.mpr ⟨mem_univ _,hne,hx,hv'⟩⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv',hw⟩)
      exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add_left he _)) (hx v c hv)))
    have hinj : Set.InjOn s F := fun i hi j hj =>
      hs i j ⟨v,mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩⟩
    have hsub : (univ.filter fun y => v ∈ gaps H D W s c y) ⊆ (F.image s)ᶜ := by
      intro y hy
      apply mem_compl.mpr
      intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hm⟩ := mem_filter.mp hi
      have hz := (mem_filter.mp (mem_filter.mp hy).2).2
      exact (Nat.ne_of_gt (show 0 < degree H (rows H D W s c (s i)) v from card_pos.mpr
        ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,rfl⟩,hm⟩⟩)) hz
    have h := card_le_card hsub
    rw [card_compl,card_image_of_injOn hinj] at h
    have := hd v
    omega
  · simp [gaps,hv]

omit [DecidableEq I] in
theorem choose (T : Finset Y)
    (hs : ∀ i j, (H i ∩ H j).Nonempty → s i = s j → i = j)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, Fintype.card Y ≤ deg H v + z)
    (hc : ∀ c, t*(column D c)ᶜ.card ≤ w)
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (ha : Fintype.card B+p+a+T.card ≤ Fintype.card Y)
    (hj : Fintype.card V*(z+2*w) ≤ (j+1)*a)
    (hp : 0 < p) (hk : 0 < K)
    (h₁ : 4*(Fintype.card B*(z+2*w)) ≤ p*K)
    (h₂ : 2*(Fintype.card B*(z+2*w))*Fintype.card V ≤ p*K*K) :
    ∃ f : B → Y, Function.Injective f ∧ (∀ c, f c ∉ T) ∧
      (∀ c, (gaps H D W s c (f c)).card ≤ j) ∧
      ∀ v, count (gaps H D W s) f v ≤ 2*K := by
  classical
  have hg := at_vertex H D W s hs ht hd hc hx
  let A (c) := (T ∪ scarce H D W s j c)ᶜ
  have hA (c) : Fintype.card B+p ≤ (A c).card := by
    let J := scarce H D W s j c
    have hh := sum_le_sum (s := J) fun y hy => Nat.succ_le_of_lt
      (show j < (gaps H D W s c y).card from (mem_filter.mp hy).2)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
    have h₀ : (∑ y, (gaps H D W s c y).card) ≤ Fintype.card V*(z+2*w) := by
      have h := swap_sum univ (gaps H D W s c) (fun _ => 1)
      simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at h
      rw [h]
      exact (sum_le_sum fun v _ => hg v c).trans (by rw [sum_const,card_univ,Nat.nsmul_eq_mul])
    have hj' := Nat.le_of_mul_le_mul_left (hh.trans
      ((sum_le_sum_of_subset (subset_univ J)).trans (h₀.trans hj))) (Nat.succ_pos _)
    change Fintype.card B+p ≤ (T ∪ J)ᶜ.card
    rw [card_compl]
    have := card_union_le T J
    omega
  have he (v) : (∑ c, ((A c).filter fun y => v ∈ gaps H D W s c y).card) ≤
      Fintype.card B*(z+2*w) := by
    exact (sum_le_sum fun c _ => (card_le_card (filter_subset_filter _ (subset_univ _))).trans
      (hg v c)).trans (by rw [sum_const,card_univ,Nat.nsmul_eq_mul])
  obtain ⟨f,hi,hf,hv⟩ := assign (gaps H D W s) A hA he hp hk h₁ h₂
  refine ⟨f,hi,fun c h => mem_compl.mp (hf c) (mem_union_left _ h),fun c => ?_,hv⟩
  exact le_of_not_gt fun h => mem_compl.mp (hf c) (mem_union_right T
    (mem_filter.mpr ⟨mem_univ _,h⟩))

end ListEFL.OpenSlots
end OpenSlots

section SlotGrid
/-! # A cyclic colouring with two reserved coordinates -/
namespace ListEFL.SlotGrid
open Finset Orientation Reserve
variable {I V Y : Type} [Fintype I] [Fintype V] [DecidableEq V]
  (H : I → Finset V) {t r l : ℕ}

/-- All copies of the pair belong to the specified set. -/
def full (R : Finset I) (x y : V) := ∀ i, H i = {x,y} → i ∈ R

/-- A reserved family has many common neighbours. Moreover, for any two
holes and any label there are many ways to start an alternating path of
length three, with the given label on the middle edge. -/
structure Frame (s : I → Y) (R : Finset I) (l : ℕ) : Prop where
  cross : ∀ x y, ∃ Z : Finset V, l ≤ Z.card ∧
    ∀ z ∈ Z, full H R x z ∧ full H R y z
  turn : ∀ x y d, ∃ Z : Finset V, l ≤ Z.card ∧
    ∀ z ∈ Z, full H R x z ∧ ∀ w i, H i = {z,w} → s i = d → full H R y w

omit [Fintype V] in
theorem label_copies (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) :
    ∃ m : I → Fin t, ∀ i j, H i = H j → m i = m j → i = j := by
  classical
  let R (A : Finset V) := univ.filter fun i => H i = A
  have hr (A : Finset V) : (R A).card ≤ t := by
    by_cases h : A.card = 2
    · obtain ⟨x,y,hxy,hA⟩ := card_eq_two.mp h
      refine le_trans (card_le_card ?_) (ht x y hxy)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp hi).2,hA]⟩
    · have he : R A = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
        h ((mem_filter.mp hi).2 ▸ hp i)
      simp [he]
  let f (A) : ↥(R A) ↪ Fin t := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa using hr A))
  let m (i : I) := f (H i) ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have aux (i : I) (A) (hi : H i = A) :
      m i = f A ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩ := by subst A; rfl
  refine ⟨m,fun i j h he => ?_⟩
  rw [aux _ _ h,aux j _ rfl] at he
  exact congrArg Subtype.val ((f _).injective he)

abbrev Group (r l : ℕ) := Fin r × Fin r × Fin l
abbrev Label (t r l : ℕ) := Fin t × Group r l
variable [NeZero r] [NeZero l] (π : V ↪ Group r l) (m : I → Fin t)

def slot (i : I) : Label t r l := (m i,∑ x ∈ H i, π x)
def spare (t r l : ℕ) [NeZero r] :=
  univ.filter fun d : Label t r l => d.2.1 = 0 ∨ d.2.2.1 = 0

omit [Fintype I] [Fintype V] in
theorem slot_pair (hp : ∀ i, (H i).card = 2) {i x y} (h : H i = {x,y}) :
    (slot H π m i).2 = π x + π y := by
  have hne : x ≠ y := by
    intro he
    have := hp i
    simp [h,he] at this
  simp [slot,h,hne]

omit [Fintype V] [Fintype I] in
theorem proper (hp : ∀ i, (H i).card = 2)
    (hm : ∀ i j, H i = H j → m i = m j → i = j)
    (i j) (hi : (H i ∩ H j).Nonempty) (he : slot H π m i = slot H π m j) : i = j := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨y,hy⟩ := card_eq_one.mp (show ((H i).erase x).card = 1 by
    rw [card_erase_of_mem hx,hp])
  obtain ⟨z,hz⟩ := card_eq_one.mp (show ((H j).erase x).card = 1 by
    rw [card_erase_of_mem hx',hp])
  have hi' : H i = {x,y} := by rw [← hy,insert_erase hx]
  have hj' : H j = {x,z} := by rw [← hz,insert_erase hx']
  have h := congrArg Prod.snd he
  rw [slot_pair H π m hp hi',slot_pair H π m hp hj'] at h
  have hyz := π.injective (add_left_cancel h)
  exact hm _ _ (by rw [hi',hj',hyz]) (congrArg Prod.fst he)

end ListEFL.SlotGrid
end SlotGrid

section SlotFrame
/-! # The two kinds of reserved cells -/
namespace ListEFL.SlotGrid
open Finset
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
  (H : I → Finset V) {t r l a : ℕ} [NeZero r] [NeZero l] (π : V ↪ Group r l) (m : I → Fin t)

omit [NeZero l] in
theorem spare_size : (spare t r l).card ≤ 2*r*l*t := by
  let f (p : Fin t × Fin r × Fin l) : Label t r l := (p.1,0,p.2)
  let g (p : Fin t × Fin r × Fin l) : Label t r l := (p.1,p.2.1,0,p.2.2)
  have hh : spare t r l ⊆ univ.image f ∪ univ.image g := by
    intro p hp
    rcases (mem_filter.mp hp).2 with h|h
    · exact mem_union_left _ (mem_image.mpr
        ⟨(p.1,p.2.2),mem_univ _,Prod.ext rfl (Prod.ext h.symm rfl)⟩)
    · exact mem_union_right _ (mem_image.mpr
        ⟨(p.1,p.2.1,p.2.2.2),mem_univ _,Prod.ext rfl (Prod.ext rfl (Prod.ext h.symm rfl))⟩)
  refine (card_le_card hh).trans ((card_union_le _ _).trans
    ((Nat.add_le_add card_image_le card_image_le).trans ?_))
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
  exact le_of_eq (by ring)

omit [NeZero r] [NeZero l] [DecidableEq V] in
theorem cells (ha : r*r*l+a ≤ Fintype.card V+l) (x y : Fin r) :
    ∃ Z : Finset V, a ≤ Z.card ∧ ∀ z ∈ Z, (π z).1 = x ∧ (π z).2.1 = y := by
  classical
  let Z := univ.filter fun z => (π z).1 = x ∧ (π z).2.1 = y
  let T := univ.image fun i : Fin l => (x,y,i)
  have hh : T ⊆ Z.image π ∪ (univ.image π)ᶜ := by
    intro p hp
    by_cases h : p ∈ univ.image π
    · obtain ⟨z,_,rfl⟩ := mem_image.mp h
      obtain ⟨i,_,hi⟩ := mem_image.mp hp
      exact mem_union_left _ (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,by rw [← hi]; simp⟩,rfl⟩)
    · exact mem_union_right _ (mem_compl.mpr h)
  have ht : T.card = l := by
    rw [show T = _ from rfl,card_image_of_injective _ (by intro i j h; simpa using h),
      card_univ,Fintype.card_fin]
  have hc : Fintype.card V ≤ r*r*l := by
    simpa [Group,Nat.mul_assoc] using Fintype.card_le_of_injective π π.injective
  have h := (card_le_card hh).trans (card_union_le _ _)
  rw [ht,card_compl,card_image_of_injective _ π.injective,card_image_of_injective _ π.injective,
    card_univ] at h
  simp only [Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc] at h
  exact ⟨Z,by omega,fun z hz => (mem_filter.mp hz).2⟩

theorem frame (hp : ∀ i, (H i).card = 2) (ha : r*r*l+a ≤ Fintype.card V+l) :
    Frame H (slot H π m) (univ.filter fun i => slot H π m i ∈ spare t r l) a := by
  let R := univ.filter fun i => slot H π m i ∈ spare t r l
  have h₁ (x z) (h : (π z).1 = -(π x).1) : full H R x z := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,Or.inl ?_⟩⟩
    rw [slot_pair H π m hp hi]
    simp [h]
  have h₂ (x z) (h : (π z).2.1 = -(π x).2.1) : full H R x z := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,Or.inr ?_⟩⟩
    rw [slot_pair H π m hp hi]
    simp [h]
  constructor
  · intro x y
    obtain ⟨Z,hZ,h⟩ := cells π ha (-(π x).1) (-(π y).2.1)
    exact ⟨Z,hZ,fun z hz => ⟨h₁ _ _ (h _ hz).1,h₂ _ _ (h _ hz).2⟩⟩
  · intro x y d
    obtain ⟨Z,hZ,h⟩ := cells π ha (-(π x).1) (d.2.2.1+(π y).2.1)
    refine ⟨Z,hZ,fun z hz => ⟨h₁ _ _ (h _ hz).1,?_⟩⟩
    intro w i hi he
    have h' := (slot_pair H π m hp hi).symm.trans (congrArg Prod.snd he)
    have hh : (π z).2.1 + (π w).2.1 = d.2.2.1 := congrArg (fun p => p.2.1) h'
    rw [(h _ hz).2,add_assoc] at hh
    apply h₂
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans (add_left_cancel
      (hh.trans (add_zero _).symm)))

end ListEFL.SlotGrid
end SlotFrame

section SlotState
/-! # Matching invariants during the repairs -/
namespace ListEFL.Repair
open Finset Orientation Reserve Parity SlotGrid OpenSlots
variable {I V B Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [DecidableEq Y]
  (H : I → Finset V) (D : V → Finset B) (W : I → Finset B) (s : I → Y)
  (R : Finset I) (f : B → Y) {t l z j b K : ℕ}

def load (G : B → Finset V) (v : V) := (univ.filter fun c => v ∈ G c).card

/-- G c is the set of uncovered demands of c. U consists of the
reserved rows already spent. Each repair spends two of them. -/
structure State (M : B → Finset I) (G : B → Finset V) (U : Finset I)
    (j b K : ℕ) : Prop where
  legal : ∀ c, ∀ i ∈ M c, c ∈ W i ∧ (i ∈ R ∨ s i = f c)
  disjoint : ∀ c d, ∀ i ∈ M c, i ∈ M d → c = d
  paid : ∀ c, ∀ i ∈ M c, i ∈ R → i ∈ U
  cover : ∀ c v, degree H (M c) v + (if v ∈ G c then 1 else 0) =
    if c ∈ D v then 1 else 0
  cost : ∀ c, (M c ∩ R).card + (G c).card ≤ j
  bound : ∀ v, load G v ≤ 2*K
  budget : ∀ v, degree H U v + load G v ≤ b+1+2*K
  total : U.card + (∑ c, (G c).card) ≤ Fintype.card V*(2*K)

theorem initial (T : Finset Y)
    (hs : ∀ i j, (H i ∩ H j).Nonempty → s i = s j → i = j)
    (hT : ∀ i, i ∈ R ↔ s i ∈ T)
    (hi : Function.Injective f) (hf : ∀ c, f c ∉ T)
    (hc : ∀ c, (gaps H D W s c (f c)).card ≤ j)
    (hv : ∀ v, SlotEnergy.count (gaps H D W s) f v ≤ 2*K) (b : ℕ) :
    State H D W s R f (fun c => rows H D W s c (f c))
      (fun c => gaps H D W s c (f c)) ∅ j b K := by
  let M c := rows H D W s c (f c)
  have hn (c) (i) (h : i ∈ M c) : i ∉ R := by
    rw [hT,(mem_filter.mp h).2]
    exact hf c
  refine ⟨fun c i h => ⟨(mem_filter.mp (mem_filter.mp h).1).2.1,Or.inr (mem_filter.mp h).2⟩,
    fun c d i h h' => hi ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2),
    fun c i h h' => False.elim (hn c i h h'),?_,?_,hv,?_,?_⟩
  · intro c v
    have h₁ := degree_one H D W s hs v c (f c)
    have hx : 0 < degree H (M c) v → c ∈ D v := by
      intro hh
      obtain ⟨i,h⟩ := card_pos.mp hh
      obtain ⟨hi,hv⟩ := mem_filter.mp h
      exact mem_column.mp ((mem_filter.mp (mem_filter.mp hi).1).2.2 hv)
    simp only [gaps,mem_filter,mem_column]
    unfold M at hx
    split_ifs <;> grind
  · intro c
    have h : M c ∩ R = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
      hn c i (mem_inter.mp hi).1 (mem_inter.mp hi).2
    change (M c ∩ R).card + _ ≤ _
    rw [h,card_empty,zero_add]
    exact hc c
  · intro v
    rw [show degree H ∅ v = 0 by simp [degree],zero_add]
    exact (hv v).trans (Nat.le_add_left _ _)
  · have hh := SlotEnergy.swap_sum univ (fun c => gaps H D W s c (f c)) (fun _ => 1)
    simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at hh
    rw [card_empty,zero_add,hh]
    exact (sum_le_sum fun v _ => hv v).trans (by rw [sum_const,card_univ,Nat.nsmul_eq_mul])

variable {H D W s R f} {M : B → Finset I} {G : B → Finset V} {U : Finset I}

omit [Fintype I] [DecidableEq Y] in
theorem State.one (h : State H D W s R f M G U j b K) (c v) : degree H (M c) v ≤ 1 := by
  have := h.cover c v
  split_ifs at this <;> omega

omit [Fintype I] [DecidableEq Y] in
theorem State.hole (h : State H D W s R f M G U j b K) (c v) (hv : v ∈ G c) :
    c ∈ D v ∧ v ∉ (M c).biUnion H := by
  have h₁ := h.cover c v
  rw [ite_eq_left hv] at h₁
  split at h₁
  next hd =>
    refine ⟨hd,fun hn => ?_⟩
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hn
    have : 0 < degree H (M c) v := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hv⟩⟩
    omega
  next => omega

omit [Fintype I] [DecidableEq Y] in
theorem State.even (h : State H D W s R f M G U j b K)
    (hp : ∀ i, (H i).card = 2) (c) (he : (column D c).card % 2 = 0) :
    (G c).card % 2 = 0 := by
  have hh := sum_congr (s₁ := univ) rfl fun v _ => h.cover c v
  rw [sum_add_distrib,Demands.remaining_size H _ hp] at hh
  simp only [sum_boole,Nat.cast_id,filter_mem_eq_inter,univ_inter] at hh
  unfold column at he
  omega

end ListEFL.Repair
end SlotState

section SlotMove
/-! # A single three-edge repair of one common matching -/
namespace ListEFL.Repair
open Finset Orientation Reserve Parity SlotGrid
variable {I V B Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] {H : I → Finset V} {D : V → Finset B} {W : I → Finset B}
  {s : I → Y} {R : Finset I} {f : B → Y} {M : B → Finset I} {G : B → Finset V}
  {U : Finset I} {t l j b K e a w : ℕ} {c : B}

structure Move (H : I → Finset V) (W : I → Finset B) (R U : Finset I)
    (M : B → Finset I) (G : B → Finset V) (b : ℕ) (c : B) where
  x : V
  y : V
  z : V
  u : V
  i : I
  p : I
  q : I
  holes : x ∈ G c ∧ y ∈ G c ∧ x ≠ y
  old : i ∈ M c ∧ i ∉ R ∧ H i = {z,u} ∧ z ≠ u
  left : p ∈ R ∧ p ∉ U ∧ c ∈ W p ∧ H p = {x,z}
  right : q ∈ R ∧ q ∉ U ∧ c ∈ W q ∧ H q = {y,u}
  low : degree H U z ≤ b ∧ degree H U u ≤ b

omit [Fintype I] [Fintype V] in
theorem degree_add (H : I → Finset V) {p : I} (h : p ∉ U) (v : V) :
    degree H (insert p U) v = degree H U v + if v ∈ H p then 1 else 0 := by
  unfold degree
  rw [filter_insert]
  have hn : p ∉ U.filter fun i => v ∈ H i := fun h' => h (mem_filter.mp h').1
  split <;> simp [hn]

omit [Fintype I] [Fintype V] in
theorem lose_two (G : B → Finset V) (c : B) {x y : V}
    (hx : x ∈ G c) (hy : y ∈ G c) (hne : x ≠ y) :
    let T := Function.update G c (((G c).erase x).erase y)
    (∑ d, (T d).card)+2 = ∑ d, (G d).card ∧
      ∀ v, load T v + (if v = x ∨ v = y then 1 else 0) = load G v := by
  intro T
  have ht : T c = ((G c).erase x).erase y := Function.update_self ..
  have h' (d) (hd : d ∈ univ.erase c) : T d = G d :=
    Function.update_of_ne (mem_erase.mp hd).1 _ _
  constructor
  · have hm := sum_congr (s₁ := univ.erase c) rfl fun d hd => congrArg card (h' d hd)
    rw [← sum_erase_add _ (fun d => (T d).card) (mem_univ c),
      ← sum_erase_add _ (fun d => (G d).card) (mem_univ c),hm,ht]
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩),card_erase_of_mem hx]
    have := one_lt_card_iff.mpr ⟨x,y,hx,hy,hne⟩
    omega
  · intro v
    have hf : ((univ.erase c).filter fun d => v ∈ T d) =
        ((univ.erase c).filter fun d => v ∈ G d) :=
      filter_congr fun d hd => by rw [h' d hd]
    have hn : c ∉ ((univ.erase c).filter fun d => v ∈ G d) := by simp
    unfold load
    rw [← insert_erase (mem_univ c),filter_insert,filter_insert,hf,ht]
    by_cases h₁ : v = x
    · subst v; simp [hx,hn]
    by_cases h₂ : v = y
    · subst v; simp [hy,hn]
    simp [h₁,h₂]

end ListEFL.Repair
end SlotMove

section SlotStep
/-! # Verification of one switching step -/
namespace ListEFL.Repair
open Finset Orientation Reserve Parity SlotGrid
variable {I V B Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] {H : I → Finset V} {D : V → Finset B} {W : I → Finset B}
  {s : I → Y} {R : Finset I} {f : B → Y} {M : B → Finset I} {G : B → Finset V}
  {U : Finset I} {t l j b K e a w : ℕ} {c : B}

omit [Fintype I] in
set_option maxHeartbeats 1800000 in
theorem State.step (h : State H D W s R f M G U j b K) (m : Move H W R U M G b c) :
    ∃ M' G' U', State H D W s R f M' G' U' j b K ∧
      (∑ d, (G' d).card)+2 = ∑ d, (G d).card := by
  obtain ⟨x,y,z,u,i,p,q,⟨hx,hy,hxy⟩,⟨hi,hR,hi',hzu⟩,
    ⟨hp,hp₁,hp₂,hp'⟩,⟨hq,hq₁,hq₂,hq'⟩,hz,hu⟩ := m
  have hsep (v) (hv : v ∈ G c) : v ≠ z ∧ v ≠ u := by
    have hn : v ∉ H i := fun h' => (h.hole c v hv).2 (mem_biUnion.mpr ⟨i,hi,h'⟩)
    simpa [hi'] using hn
  obtain ⟨hxz,hxu⟩ := hsep x hx
  obtain ⟨hyz,hyu⟩ := hsep y hy
  have hpq : p ≠ q := by
    intro he
    have h' : x ∈ H p := by simp [hp']
    simp [he,hq',hxy,hxu] at h'
  have hp₀ (d) : p ∉ M d := fun h' => hp₁ (h.paid d p h' hp)
  have hq₀ (d) : q ∉ M d := fun h' => hq₁ (h.paid d q h' hq)
  let T := Function.update G c (((G c).erase x).erase y)
  let A := Function.update M c (insert p (insert q ((M c).erase i)))
  have hT : T c = ((G c).erase x).erase y := Function.update_self ..
  have hA : A c = insert p (insert q ((M c).erase i)) := Function.update_self ..
  have hmem (d) (k) (hk : k ∈ A d) : (d = c ∧ (k = p ∨ k = q)) ∨ k ∈ M d := by
    by_cases hd : d = c
    · subst d
      rw [hA] at hk
      simp only [mem_insert,mem_erase] at hk
      tauto
    · exact Or.inr ((Function.update_of_ne hd _ _ : A d = M d) ▸ hk)
  obtain ⟨hsum,hload⟩ := lose_two G c hx hy hxy
  have hpU : p ∉ insert q U := fun h' => hp₁ ((mem_insert.mp h').resolve_left hpq)
  refine ⟨A,T,insert p (insert q U),⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,hsum⟩
  · intro d k hk
    rcases hmem d k hk with ⟨rfl,rfl|rfl⟩|h'
    · exact ⟨hp₂,Or.inl hp⟩
    · exact ⟨hq₂,Or.inl hq⟩
    · exact h.legal _ _ h'
  · intro d e k hd he
    rcases hmem d k hd with ⟨rfl,hd'⟩|hd' <;> rcases hmem e k he with ⟨he',he''⟩|he'
    · exact he'.symm
    · rcases hd' with rfl|rfl
      · exact False.elim (hp₀ _ he')
      · exact False.elim (hq₀ _ he')
    · rcases he'' with rfl|rfl
      · exact False.elim (hp₀ _ hd')
      · exact False.elim (hq₀ _ hd')
    · exact h.disjoint d e k hd' he'
  · intro d k hk hkr
    rcases hmem d k hk with ⟨_,rfl|rfl⟩|h'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (h.paid d k h' hkr))
  · intro d v
    by_cases hd : d = c
    · subst d
      have hq'₀ : q ∉ (M c).erase i := fun h' => hq₀ _ (mem_erase.mp h').2
      have hp'₀ : p ∉ insert q ((M c).erase i) := by
        simp [hpq,hp₀]
      have he := degree_add H (notMem_erase i (M c)) v
      rw [insert_erase hi,hi'] at he
      rw [hA,hT,degree_add H hp'₀,degree_add H hq'₀,hp',hq']
      have hv := h.cover c v
      simp only [mem_erase,mem_insert,mem_singleton] at he ⊢
      grind
    · rw [show A d = M d from Function.update_of_ne hd _ _,
        show T d = G d from Function.update_of_ne hd _ _]
      exact h.cover d v
  · intro d
    by_cases hd : d = c
    · subst d
      have hsub : A c ∩ R ⊆ insert p (insert q (M c ∩ R)) := by
        intro k hk
        obtain ⟨hk,hr⟩ := mem_inter.mp hk
        rcases hmem c k hk with ⟨_,rfl|rfl⟩|hk'
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨hk',hr⟩))
      have := (card_le_card hsub).trans (card_insert_le _ _)
      have := card_insert_le q (M c ∩ R)
      have := h.cost c
      rw [hT,card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hy⟩),card_erase_of_mem hx]
      have := one_lt_card_iff.mpr ⟨x,y,hx,hy,hxy⟩
      omega
    · rw [show A d = M d from Function.update_of_ne hd _ _,
        show T d = G d from Function.update_of_ne hd _ _]
      exact h.cost d
  · intro v
    exact (Nat.le_add_right _ _).trans ((hload v).le.trans (h.bound v))
  · intro v
    rw [degree_add H hpU,degree_add H hq₁,hp',hq']
    have hl := hload v
    change load T v + _ = _ at hl
    have hv := h.budget v
    have hG := h.bound v
    simp only [mem_insert,mem_singleton]
    grind
  · rw [card_insert_of_notMem hpU,card_insert_of_notMem hq₁]
    change (∑ d, (T d).card)+2 = _ at hsum
    have := h.total
    omega

end ListEFL.Repair
end SlotStep

section SlotBlocked
/-! # Number of unavailable partners at a hole -/
namespace ListEFL.Repair
open Finset Orientation Reserve Parity SlotGrid
variable {I V B Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] {H : I → Finset V} {D : V → Finset B} {W : I → Finset B}
  {s : I → Y} {R : Finset I} {f : B → Y} {M : B → Finset I} {G : B → Finset V}
  {U : Finset I} {t l j b K e a w : ℕ} {c : B}

omit [Fintype I] [Fintype B] [DecidableEq B] [DecidableEq I] in
theorem high_degree (U : Finset I) (hp : ∀ i, (H i).card = 2)
    (hr : 2*U.card ≤ (b+1)*a) : (univ.filter fun v => b < degree H U v).card ≤ a := by
  let X := univ.filter fun v => b < degree H U v
  have hh := sum_le_sum (s := X) fun v hv =>
    show b+1 ≤ degree H U v from (mem_filter.mp hv).2
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
  have h' := hh.trans (sum_le_sum_of_subset (subset_univ _))
  rw [Demands.remaining_size H U hp] at h'
  exact Nat.le_of_mul_le_mul_left (h'.trans hr) (Nat.succ_pos _)

def free (W : I → Finset B) (U : Finset I) (c : B) := univ.filter fun i => i ∉ U ∧ c ∈ W i

def blocked (H : I → Finset V) (W : I → Finset B) (U : Finset I) (b : ℕ) (c : B) (x : V) :=
  (univ.filter fun z => b < degree H U z) ∪
  univ.filter fun z => mult H (free W U c) x z = 0

omit [Fintype B] in
theorem allowed (hp : ∀ i, (H i).card = 2) {x z : V}
    (hz : z ∉ blocked H W U b c x) (hr : full H R x z) :
    degree H U z ≤ b ∧ ∃ i ∈ R, i ∉ U ∧ c ∈ W i ∧ H i = {x,z} := by
  simp only [blocked,mem_union,mem_filter,mem_univ,true_and,not_or,not_lt] at hz
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hz.2)
  obtain ⟨hi,hne,hx,hz'⟩ := mem_filter.mp hi
  have he := (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hz'))
    (by rw [hp,card_pair hne])).symm
  exact ⟨hz.1,i,hr _ he,(mem_filter.mp hi).2.1,(mem_filter.mp hi).2.2,he⟩

theorem State.block (h : State H D W s R f M G U j b K)
    (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, t*Fintype.card V ≤ deg H v + e)
    (hw : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (ha : 2*(Fintype.card V*(2*K)) ≤ (b+1)*a)
    {x : V} (hx : x ∈ G c) :
    t*(blocked H W U b c x).card ≤ t*a + (e+(b+1+2*K)+w) := by
  have hu : 2*U.card ≤ (b+1)*a := by have := h.total; omega
  have hc := (h.hole c x hx).1
  have hh : t*Fintype.card V ≤ degree H (free W U c) x + (e+(b+1+2*K)+w) := by
    let A := (free W U c).filter fun i => x ∈ H i
    let P := U.filter fun i => x ∈ H i
    let Q := univ.filter fun i => x ∈ H i ∧ c ∉ W i
    have he : univ.filter (fun i => x ∈ H i) ⊆ A ∪ P ∪ Q := by
      intro i hi
      simp only [A,P,Q,free,mem_union,mem_filter,mem_univ,true_and] at *
      tauto
    have h₁ : deg H x ≤ degree H (free W U c) x + degree H U x + w :=
      (card_le_card he).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) (hw x c hc)))
    have := h.budget x
    have := hd x
    omega
  have hh' := missing_neighbours H _ hp ht hh
  refine (Nat.mul_le_mul_left t (card_union_le _ _)).trans ?_
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left t (high_degree _ hp hu)) hh'

omit [Fintype I] [Fintype V] [Fintype B] [DecidableEq B] [DecidableEq I] in
theorem endpoints (hp : ∀ i, (H i).card = 2) (P : Finset I) :
    (P.biUnion H).card ≤ 2*P.card := by
  exact card_biUnion_le.trans (by simp [hp,Nat.mul_comm])

omit [Fintype I] in
theorem State.touch (h : State H D W s R f M G U j b K) (c : B) (P : Finset V) :
    (P.biUnion fun v => (M c).filter fun i => v ∈ H i).card ≤ P.card :=
  card_biUnion_le.trans ((sum_le_sum fun v _ => h.one c v).trans (by simp))

end ListEFL.Repair
end SlotBlocked

section SlotPath
/-! # Existence of an admissible repair -/
namespace ListEFL.Repair
open Finset Orientation Reserve Parity SlotGrid
variable {I V B Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] {H : I → Finset V} {D : V → Finset B} {W : I → Finset B}
  {s : I → Y} {R : Finset I} {f : B → Y} {M : B → Finset I} {G : B → Finset V}
  {U : Finset I} {t l j b K e a w : ℕ} {c : B}

theorem State.move (h : State H D W s R f M G U j b K)
    (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, t*Fintype.card V ≤ deg H v + e)
    (hw : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (hc : ∀ c, (column D c).card % 2 = 0 ∧ t*(column D c)ᶜ.card ≤ w)
    (ha : 2*(Fintype.card V*(2*K)) ≤ (b+1)*a)
    (hl : 3*(t*a + (e+(b+1+2*K)+w)) + w + 2*t*j < t*l)
    (hframe : Frame H s R l) (hg : (G c).Nonempty) :
    Nonempty (Move H W R U M G b c) := by
  classical
  have h₀ := h.even hp c (hc c).1
  have h₁ := card_pos.mpr hg
  obtain ⟨x,y,hx,hy,hxy⟩ := one_lt_card_iff.mp (by omega : 1 < (G c).card)
  obtain ⟨Z,hZ,hturn⟩ := hframe.turn x y (f c)
  let X := blocked H W U b c x
  let Y' := blocked H W U b c y
  let P := Y'.biUnion fun v => (M c).filter fun i => v ∈ H i
  let A := (column D c)ᶜ ∪ G c ∪ ((M c ∩ R).biUnion H) ∪ X ∪ P.biUnion H
  have hA : A.card < Z.card := by
    have h' : A.card ≤ (column D c)ᶜ.card + (G c).card + 2*(M c ∩ R).card + X.card +
        2*Y'.card := by
      refine (card_union_le _ _).trans (Nat.add_le_add ?_
        ((endpoints hp P).trans (Nat.mul_le_mul_left 2 (h.touch c Y'))))
      exact (card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) (endpoints hp _))) _)
    have hX : t*X.card ≤ _ := h.block hp ht hd hw ha hx
    have hY : t*Y'.card ≤ _ := h.block hp ht hd hw ha hy
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    linarith only [Nat.mul_le_mul_left t h',hX,hY,(hc c).2,
      Nat.mul_le_mul_left t (h.cost c),Nat.zero_le (t*(G c).card),hl,Nat.mul_le_mul_left t hZ]
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card hA
  simp only [A,mem_union,not_or,mem_compl,not_not] at hn
  obtain ⟨⟨⟨⟨hdz,hgz⟩,hrz⟩,hxz⟩,hpz⟩ := hn
  have hv := h.cover c z
  rw [ite_eq_right hgz,ite_eq_left (mem_column.mp hdz)] at hv
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < degree H (M c) z)
  obtain ⟨hi,hiz⟩ := mem_filter.mp hi
  have hri : i ∉ R := fun h' => hrz (mem_biUnion.mpr ⟨i,mem_inter.mpr ⟨hi,h'⟩,hiz⟩)
  have hsi := (h.legal c i hi).2.resolve_left hri
  obtain ⟨u,hu⟩ := card_eq_one.mp (by rw [card_erase_of_mem hiz,hp] :
    ((H i).erase z).card = 1)
  have hiu := mem_erase.mp (show u ∈ (H i).erase z by simp [hu])
  have hi' : H i = {z,u} := by rw [← hu,insert_erase hiz]
  have hny : u ∉ Y' := fun hu' => hpz (mem_biUnion.mpr
    ⟨i,mem_biUnion.mpr ⟨u,hu',mem_filter.mpr ⟨hi,hiu.2⟩⟩,hiz⟩)
  obtain ⟨hl,hr⟩ := hturn z hz
  obtain ⟨hz',p,hp'⟩ := allowed hp hxz hl
  obtain ⟨hu',q,hq'⟩ := allowed hp hny (hr u i hi' hsi)
  exact ⟨⟨x,y,z,u,i,p,q,⟨hx,hy,hxy⟩,⟨hi,hri,hi',hiu.1.symm⟩,hp',hq',hz',hu'⟩⟩

theorem State.repair {M : B → Finset I} {G : B → Finset V} {U : Finset I}
    (h : State H D W s R f M G U j b K)
    (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, t*Fintype.card V ≤ deg H v + e)
    (hw : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (hc : ∀ c, (column D c).card % 2 = 0 ∧ t*(column D c)ᶜ.card ≤ w)
    (ha : 2*(Fintype.card V*(2*K)) ≤ (b+1)*a)
    (hl : 3*(t*a + (e+(b+1+2*K)+w)) + w + 2*t*j < t*l)
    (hframe : Frame H s R l) :
    ∃ M' U', State H D W s R f M' (fun _ => ∅) U' j b K := by
  classical
  by_cases hg : ∃ c, (G c).Nonempty
  · obtain ⟨c,hg⟩ := hg
    obtain ⟨m⟩ := h.move hp ht hd hw hc ha hl hframe hg
    obtain ⟨M',G',U',h',hdec⟩ := h.step m
    exact State.repair h' hp ht hd hw hc ha hl hframe
  · have he : G = fun _ => ∅ := funext fun c =>
      not_nonempty_iff_eq_empty.mp fun h' => hg ⟨c,h'⟩
    exact ⟨M,U,he ▸ h⟩
termination_by ∑ c, (G c).card
decreasing_by omega

end ListEFL.Repair
end SlotPath

section SlotEnd
/-! # The residual graph still expands after all switches -/
namespace ListEFL.Repair
open Finset Orientation Reserve Parity SlotGrid
variable {I V B Y : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] {H : I → Finset V} {D : V → Finset B} {W : I → Finset B}
  {s : I → Y} {R : Finset I} {f : B → Y} {M : B → Finset I} {G : B → Finset V}
  {U : Finset I} {t l j b K e a w : ℕ} {c : B}

theorem State.partial (h : State H D W s R f M (fun _ => ∅) U j b K) :
    Demands.Partial H D W (R \ U) := by
  classical
  let S := (univ.biUnion M)ᶜ
  have hmem (i) : i ∉ S ↔ ∃ c, i ∈ M c := by simp [S]
  have hsub : R \ U ⊆ S := by
    intro i hi
    by_contra hn
    obtain ⟨c,hc⟩ := (hmem i).mp hn
    exact (mem_sdiff.mp hi).2 (h.paid _ _ hc (mem_sdiff.mp hi).1)
  have hchoice (i) (hi : i ∉ S) : ∃ c, i ∈ M c := (hmem i).mp hi
  choose g hg using hchoice
  refine ⟨S,hsub,g,fun i hi => (h.legal _ _ (hg i hi)).1,?_,?_⟩
  · rintro i hi j hj hne ⟨v,hv⟩ heq
    apply hne
    exact card_le_one.mp (h.one (g i hi) v)
      _ (mem_filter.mpr ⟨hg i hi,(mem_inter.mp hv).1⟩)
      _ (mem_filter.mpr ⟨heq.symm ▸ hg j hj,(mem_inter.mp hv).2⟩)
  · intro v c
    have hdeg := h.cover c v
    simp only [notMem_empty,ite_false,Nat.add_zero] at hdeg
    constructor
    · intro hc
      rw [ite_eq_left hc] at hdeg
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < degree H (M c) v by omega)
      obtain ⟨hi',hv⟩ := mem_filter.mp hi
      have hs := (hmem i).mpr ⟨c,hi'⟩
      exact ⟨i,hs,hv,h.disjoint _ _ _ (hg i hs) hi'⟩
    · rintro ⟨i,hi,hv,rfl⟩
      have hp : 0 < degree H (M (g i hi)) v :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hg i hi,hv⟩⟩
      rw [hdeg] at hp
      split at hp
      · assumption
      · omega

theorem loss (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, t*Fintype.card V ≤ deg H v + e)
    (hu : ∀ v, degree H U v ≤ b) (x) :
    ∑ y, (t - mult H Uᶜ x y) ≤ e+b := by
  have he : (∑ y, (t - mult H Uᶜ x y)) + (∑ y, mult H Uᶜ x y) =
      t * Fintype.card V := by
    rw [← sum_add_distrib]
    simp_rw [fun y => Nat.sub_add_cancel (cap H ht Uᶜ x y),sum_const,card_univ,
      Nat.nsmul_eq_mul,Nat.mul_comm]
  rw [degree_sum H Uᶜ hp] at he
  have := Demands.degree_split H U x
  have := hd x
  have := hu x
  omega

omit [Fintype V] in
theorem intact (hp : ∀ i, (H i).card = 2) {x z : V} (h : full H R x z) :
    mult H (R \ U) x z = mult H Uᶜ x z := by
  unfold mult
  congr 1
  ext i
  simp only [mem_filter,mem_sdiff,mem_compl]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,?_⟩
  rintro ⟨hi,hne,hx,hz⟩
  have he := (eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hz))
    (by rw [hp,card_pair hne])).symm
  exact ⟨⟨h _ he,hi⟩,hne,hx,hz⟩

theorem cuts (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, t*Fintype.card V ≤ deg H v + e)
    (hu : ∀ v, degree H U v ≤ b)
    (hframe : Frame H s R l) (hl : 2*a + 2*(e+b) ≤ t*l) :
    ∀ S : Finset I, R \ U ⊆ S → ∀ X : Finset V,
      min X.card Xᶜ.card * a ≤ crossing H S X := by
  have hm (x y) : 2*a ≤ ∑ z, min (mult H (R \ U) x z) (mult H (R \ U) y z) := by
    obtain ⟨Z,hZ,h⟩ := hframe.cross x y
    let m z := min (mult H (R \ U) x z) (mult H (R \ U) y z)
    let L x z := t - mult H Uᶜ x z
    have h' (z) (hz : z ∈ Z) : t ≤ m z + L x z + L y z := by
      unfold m L
      rw [intact hp (h _ hz).1,intact hp (h _ hz).2]
      omega
    have hh := sum_le_sum h'
    rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_add_distrib,Nat.mul_comm] at hh
    have h1 := (sum_le_sum_of_subset (f := L x) (subset_univ Z)).trans (loss hp ht hd hu x)
    have h2 := (sum_le_sum_of_subset (f := L y) (subset_univ Z)).trans (loss hp ht hd hu y)
    have h3 := hl.trans (Nat.mul_le_mul_left t hZ)
    refine le_trans (b := ∑ z ∈ Z, m z) ?_ (sum_le_sum_of_subset (subset_univ Z))
    omega
  intro S hS X
  exact (expansion H (R \ U) hp hm X).trans (card_le_card (filter_subset_filter _ hS))

end ListEFL.Repair
end SlotEnd
