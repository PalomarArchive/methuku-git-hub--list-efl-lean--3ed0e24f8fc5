module

public import ListEFL.MixedPreparation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

section Trim
/-! # Accounting for assignments before the last common and private graph -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}


/-- A common assignment pays for two common incidences. Any other
assignment costs at most one private incidence. -/
structure Compatible : Prop where
  legal : Legal H (fun _ => univ) L R f
  demand : ∀ i ∈ R, ∀ c, f i = e c → ∀ v ∈ H i, c ∈ D v
  unique : ∀ i ∈ R, ∀ v ∈ H i, ∀ u ∈ H i, f i ∈ P v → f i ∈ P u → v = u

def common (v : V) := (D v).filter fun c => e c ∉ used H R f v
def privateSet (v : V) := P v \ used H R f v
def lists (i : I) := L i \ (H i).biUnion (used H R f)

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype C] in
theorem common_size (v : V) :
    (D v).card ≤ (common H D e R f v).card + degree H R v := by
  let S := (D v).filter fun c => e c ∈ used H R f v
  have hs : S.image e ⊆ used H R f v := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hx).2
  have hb := (card_le_card hs).trans (show (used H R f v).card ≤ degree H R v from card_image_le)
  rw [card_image_of_injective _ e.injective] at hb
  have he : S.card + (common H D e R f v).card = (D v).card :=
    card_filter_add_card_filter_not _
  omega

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype C] in
theorem private_size (v : V) :
    (P v).card ≤ (privateSet H P R f v).card + degree H R v := by
  have he : (P v \ used H R f v).card + (P v ∩ used H R f v).card = (P v).card :=
    card_sdiff_add_card_inter _ _
  have h := (card_le_card (inter_subset_right (s₁ := P v) (s₂ := used H R f v))).trans
    (show (used H R f v).card ≤ degree H R v from card_image_le)
  unfold privateSet
  omega

omit [Fintype I] [DecidableEq I] [Fintype B] in
theorem column_eq (hp : ∀ i, (H i).card = 2) (hc : Compatible H D P L e R f) (c : B) :
    (column (common H D e R f) c).card + 2*(uses R f (e c)).card = (column D c).card := by
  have he : column (common H D e R f) c = column D c \ column (used H R f) (e c) := by
    ext
    simp [common]
  have hs : column (used H R f) (e c) ⊆ column D c := by
    intro v hv
    obtain ⟨i,hi,hv,he⟩ := (mem_used H).mp (mem_column.mp hv)
    exact mem_column.mpr (hc.demand i hi c he v hv)
  rw [he,← used_column H (fun _ => univ) L R f hp hc.legal,card_sdiff_of_subset hs,
      Nat.sub_add_cancel (card_le_card hs)]

omit [Fintype I] [DecidableEq I] [Fintype V] [Fintype B] [DecidableEq B] [Fintype C] in
@[simp] theorem mem_lists {i : I} {c : C} :
    c ∈ lists H L R f i ↔ c ∈ L i ∧ ∀ v ∈ H i, c ∉ used H R f v := by
  simp [lists]

end ListEFL.Trim
end Trim

section Surplus
/-! # The mixed surplus survives the preliminary colouring -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

def commonRows := R.filter fun i => f i ∈ univ.image e

omit [Fintype I] [DecidableEq I] in
theorem common_total (hp : ∀ i, (H i).card = 2) (hc : Compatible H D P L e R f) :
    (∑ v, (common H D e R f v).card) + 2*(commonRows e R f).card = ∑ v, (D v).card := by
  have hh := sum_congr (s₁ := univ) rfl fun c _ => column_eq H D P L e R f hp hc c
  rw [sum_add_distrib,← mul_sum,total_columns,total_columns] at hh
  have hs : (∑ c, (uses R f (e c)).card) = (commonRows e R f).card := by
    unfold commonRows uses
    rw [← sum_card_fiberwise_eq_card_filter,sum_image (Function.Injective.injOn e.injective)]
  rwa [hs] at hh

omit [Fintype I] [DecidableEq I] [DecidableEq B] in
theorem private_loss (hc : Compatible H D P L e R f)
    (hdis : ∀ v c, e c ∉ P v) :
    (∑ v, (P v ∩ used H R f v).card) + (commonRows e R f).card ≤ R.card := by
  let outside := R.filter fun i => f i ∉ univ.image e
  have hs (v) : (P v ∩ used H R f v).card ≤
      (outside.filter fun i => v ∈ H i ∧ f i ∈ P v).card := by
    refine le_trans (card_le_card (t := (outside.filter fun i => v ∈ H i ∧ f i ∈ P v).image f)
      ?_) card_image_le
    intro c h
    obtain ⟨hP,hc⟩ := mem_inter.mp h
    obtain ⟨i,hi,hv,rfl⟩ := (mem_used H).mp hc
    have hn : f i ∉ univ.image e := by
      intro hh
      obtain ⟨c,_,he⟩ := mem_image.mp hh
      exact hdis v c (he.symm ▸ hP)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨hi,hn⟩,hv,hP⟩,rfl⟩
  have hd : (∑ v, (outside.filter fun i => v ∈ H i ∧ f i ∈ P v).card) ≤ outside.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    have h (i) (hi : i ∈ outside) :
        (univ.filter fun v => v ∈ H i ∧ f i ∈ P v).card ≤ 1 := by
      apply card_le_one.mpr
      intro v hv u hu
      obtain ⟨hv,hv'⟩ := (mem_filter.mp hv).2
      obtain ⟨hu,hu'⟩ := (mem_filter.mp hu).2
      exact hc.unique i (mem_filter.mp hi).1 v hv u hu hv' hu'
    have hh := sum_le_sum h
    simp only [card_filter,sum_const,Nat.nsmul_eq_mul,mul_one] at hh
    exact hh
  have he : (commonRows e R f).card + outside.card = R.card :=
    card_filter_add_card_filter_not _
  exact (Nat.add_le_add_right ((sum_le_sum (fun v _ => hs v)).trans hd) _).trans
    (by omega)

theorem surplus (hp : ∀ i, (H i).card = 2) (hc : Compatible H D P L e R f)
    (hdis : ∀ v c, e c ∉ P v)
    (hs : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card)) :
    2 * Fintype.card ↥Rᶜ ≤
      ∑ v, ((common H D e R f v).card + 2 * (privateSet H P R f v).card) := by
  have h₁ := common_total H D P L e R f hp hc
  have h₂ := private_loss H D P L e R f hc hdis
  have h₃ : (∑ v, (privateSet H P R f v).card) +
      (∑ v, (P v ∩ used H R f v).card) = ∑ v, (P v).card := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => card_sdiff_add_card_inter _ _
  rw [sum_add_distrib,← mul_sum] at hs ⊢
  rw [Fintype.card_coe,card_compl]
  have := card_le_univ R
  omega

end ListEFL.Trim
end Surplus

section TrimLists
/-! # New omissions in the actual remaining lists -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype C] in
theorem list_loss (hp : ∀ i, (H i).card = 2)
    (hb : ∀ v, degree H R v ≤ b) (i : I) :
    ((H i).biUnion (used H R f)).card ≤ 2*b := by
  refine card_biUnion_le.trans ?_
  have h := sum_le_sum (s := H i) fun v _ =>
    (show (used H R f v).card ≤ degree H R v from card_image_le).trans (hb v)
  rwa [sum_const,Nat.nsmul_eq_mul,hp] at h

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype C] in
theorem private_row (hp : ∀ i, (H i).card = 2)
    (hb : ∀ v, degree H R v ≤ b) (i : I) (v : V)
    (h : (P v \ L i).card ≤ w) :
    (privateSet H P R f v \ lists H L R f i).card ≤ w+2*b := by
  have hs : privateSet H P R f v \ lists H L R f i ⊆
      (P v \ L i) ∪ (H i).biUnion (used H R f) := by
    intro x hx
    simp only [privateSet,lists,mem_sdiff,mem_union] at *
    tauto
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add h (list_loss H R f hp hb i)))

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype C] in
theorem common_row (hp : ∀ i, (H i).card = 2)
    (hb : ∀ v, degree H R v ≤ b) (i : I)
    (h : Fintype.card B ≤ (LastGraph.common L e i).card+w) :
    Fintype.card B ≤ (LastGraph.common (lists H L R f) e i).card+(w+2*b) := by
  let A := LastGraph.common L e i
  let T := LastGraph.common (lists H L R f) e i
  have hs : (A \ T).image e ⊆ (H i).biUnion (used H R f) := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hc
    by_contra hn
    exact (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr
      ⟨(mem_filter.mp (mem_sdiff.mp hd).1).2,hn⟩⟩)
  have h' := (card_le_card hs).trans (list_loss H R f hp hb i)
  rw [card_image_of_injective _ e.injective] at h'
  have := le_card_sdiff T A
  change Fintype.card B ≤ A.card+w at h
  change Fintype.card B ≤ T.card+(w+2*b)
  omega

theorem incidence (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hf : Legal H (fun _ => univ) L R f)
    (hq : ∀ c, t*(uses R f c).card ≤ b) (v : V) (c : C)
    (hn : c ∉ used H R f v) (hm : Immediate.misses H L v c ≤ w) :
    (univ.filter fun i : ↥Rᶜ => v ∈ H i.val ∧ c ∉ lists H L R f i.val).card ≤ w+2*b := by
  let S := column (used H R f) c
  have hh : t*S.card ≤ 2*b := by
    unfold S
    rw [used_column H (fun _ => univ) L R f hp hf,Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (hq c)
  rw [restricted_card Rᶜ (fun i => v ∈ H i ∧ c ∉ lists H L R f i)]
  have hs : Rᶜ.filter (fun i => v ∈ H i ∧ c ∉ lists H L R f i) ⊆
      (univ.filter fun i => v ∈ H i ∧ c ∉ L i) ∪ Immediate.fan H v S := by
    intro i hi
    obtain ⟨_,hv,hc⟩ := mem_filter.mp hi
    by_cases h : c ∈ L i
    · have hh' := (not_and.mp (mt (mem_lists H L R f).mpr hc)) h
      push Not at hh'
      obtain ⟨y,hy,hy'⟩ := hh'
      have hne : v ≠ y := fun e => hn (e.symm ▸ hy')
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨y,mem_column.mpr hy',mem_filter.mpr ⟨mem_univ _,hne,hv,hy⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv,h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add hm ((Immediate.fan_bound H ht v S).trans hh)))

end ListEFL.Trim
end TrimLists

section TrimConditions
/-! # Verification of the hypotheses needed for the last graph -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

/-- The degree, demand and surplus conditions before the final
incidence requests and marked rows in Section 10.6. -/
structure Initial (t N d k F : ℕ) : Prop where
  pairs : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  order : t*Fintype.card V ≤ N
  order' : N ≤ t*Fintype.card V+F
  small : t ≤ F
  size : Fintype.card B+2*k ≤ N
  size' : N ≤ Fintype.card B+2*k+F
  gap : N ≤ d*k
  degree : ∀ v, t*(Fintype.card V-1) ≤ deg H v+F
  owners : ∀ c, t*(univ.filter fun v => c ∈ P v).card ≤ F
  privateSize : ∀ v, k ≤ (P v).card+F ∧ (P v).card ≤ k+F
  disjoint : ∀ v c, e c ∉ P v
  column : ∀ c, (column D c).card % 2 = 0 ∧ t*(column D c)ᶜ.card ≤ F
  vertex : ∀ v, Fintype.card B ≤ (D v).card+F
  surplus : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card)

/-- Bounds on the original lists for still unresolved rows and
incidences. The extra losses in the remaining lists are derived. -/
structure Served (t F : ℕ) : Prop where
  valid : Compatible H D P L e R f
  load : ∀ v, degree H R v ≤ F
  quota : ∀ c, t*(uses R f c).card ≤ F
  overlap : ∀ i ∉ R, ∀ v ∈ H i, ∀ u ∈ H i, v ≠ u → (P v ∩ P u).card ≤ F
  privateRow : ∀ i ∉ R, ∀ v ∈ H i, (P v \ L i).card ≤ F
  commonRow : ∀ i ∉ R, Fintype.card B ≤ (LastGraph.common L e i).card+F
  privateInc : ∀ v, ∀ c ∈ privateSet H P R f v, Immediate.misses H L v c ≤ F
  commonInc : ∀ v, ∀ c ∈ common H D e R f v, Immediate.misses H L v (e c) ≤ F

theorem conditions (h : Initial H D P e t N d k F) (hs : Served H D P L e R f t F) :
    LastGraph.Conditions (fun i : ↥Rᶜ => H i.val) (common H D e R f) (privateSet H P R f)
      (fun i => lists H L R f i.val) e t N d k (3*F) := by
  have hw : F+2*F = 3*F := by omega
  refine ⟨fun _ => h.pairs _,?_,h.order,h.order'.trans (by omega),h.small.trans (by omega),
    h.size,h.size'.trans (by omega),h.gap,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    surplus H D P L e R f h.pairs hs.valid h.disjoint h.surplus⟩
  · intro x y hxy
    rw [restricted_card Rᶜ (fun i => x ∈ H i ∧ y ∈ H i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (h.cap x y hxy)
  · intro v
    rw [restricted_degree]
    have := degree_split H R v
    have := hs.load v
    have := h.degree v
    omega
  · intro c
    have hh : univ.filter (fun v => c ∈ privateSet H P R f v) ⊆ univ.filter fun v => c ∈ P v :=
      filter_subset_filter _ (subset_univ _) |>.trans (by
        intro v hv
        exact mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp hv).2).1⟩)
    exact (Nat.mul_le_mul_left _ (card_le_card hh)).trans ((h.owners c).trans (by omega))
  · intro v
    obtain ⟨h₁,h₂⟩ := h.privateSize v
    have := private_size H P R f v
    have := hs.load v
    have h' : (privateSet H P R f v).card ≤ (P v).card := card_le_card sdiff_subset
    constructor <;> omega
  · intro v c hc
    exact h.disjoint v c (mem_sdiff.mp hc).1
  · intro i v hv u hu hne
    have hi := hs.overlap i.val (mem_compl.mp i.property) v hv u hu hne
    exact (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans (hi.trans (by omega))
  · intro c
    have he := column_eq H D P L e R f h.pairs hs.valid c
    obtain ⟨h₁,h₂⟩ := h.column c
    rw [card_compl] at h₂ ⊢
    have h' : Fintype.card V - (column (common H D e R f) c).card ≤
        (Fintype.card V - (column D c).card) + 2*(uses R f (e c)).card := by omega
    refine ⟨by omega,(Nat.mul_le_mul_left _ h').trans ?_⟩
    linarith only [hs.quota (e c),h₂]
  · intro v
    have := h.vertex v
    have := common_size H D e R f v
    have := hs.load v
    omega
  · intro i v hv
    rw [← hw]
    exact private_row H P L R f h.pairs hs.load _ _ (hs.privateRow _ (mem_compl.mp i.property) v hv)
  · intro i
    rw [← hw]
    exact common_row H L e R f h.pairs hs.load _ (hs.commonRow _ (mem_compl.mp i.property))
  · intro v c hc
    rw [← hw]
    exact incidence H L R f h.pairs h.cap hs.valid.legal hs.quota v c
      (mem_sdiff.mp hc).2 (hs.privateInc _ _ hc)
  · intro v c hc
    rw [← hw]
    exact incidence H L R f h.pairs h.cap hs.valid.legal hs.quota v (e c)
      (mem_filter.mp hc).2 (hs.commonInc _ _ hc)

end ListEFL.Trim
end TrimConditions

section Claim
/-! # Simultaneous exceptional common and private requests -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

def target (v : V) := P v ∪ (D v).image e

def pool (v : V) := univ.filter fun c => ∀ x, c = e x → x ∈ D v

def safe (i : I) := (L i).filter fun c =>
  ∀ x ∈ H i, ∀ y ∈ H i, c ∈ P x → c ∈ P y → x = y

omit [Fintype V] [DecidableEq V] in
theorem pool_mem (hdis : ∀ v c, e c ∉ P v) (v : V) {c : C}
    (hc : c ∈ target D P e v) : c ∈ pool D e v := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro x rfl
  obtain ⟨y,hy,he⟩ := mem_image.mp ((mem_union.mp hc).resolve_left (hdis v x))
  exact e.injective he ▸ hy

theorem pool_size (ht : 0 < t) (h : ∀ c, t*(column D c)ᶜ.card ≤ F) (c : C) :
    Fintype.card V ≤ (column (pool D e) c).card + F/t := by
  by_cases hmem : ∃ x, c = e x
  · obtain ⟨x,rfl⟩ := hmem
    have he : column (pool D e) (e x) = column D x := by ext; simp [pool]
    have hh := (Nat.le_div_iff_mul_le ht).mpr ((Nat.mul_comm _ _).le.trans (h x))
    rw [card_compl] at hh
    rw [he]; omega
  · push Not at hmem
    simp [column,pool,hmem]

omit [Fintype C] in
theorem safe_listed (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (ho : ∀ c, t*(column P c).card ≤ F) (v : V) (c : C) :
    (Immediate.listed H L v c).card ≤ (Immediate.listed H (safe H P L) v c).card + F := by
  have hs : Immediate.listed H L v c ⊆
      Immediate.listed H (safe H P L) v c ∪ Immediate.fan H v (column P c) := by
    intro i hi
    obtain ⟨hv,hc⟩ := (mem_filter.mp hi).2
    by_cases h : i ∈ Immediate.fan H v (column P c)
    · exact mem_union_right _ h
    apply mem_union_left
    refine mem_filter.mpr ⟨mem_univ _,hv,mem_filter.mpr ⟨hc,?_⟩⟩
    have hx (x) (hi : x ∈ H i) (hc : c ∈ P x) : x = v := by
      by_contra hne
      exact h (mem_biUnion.mpr
        ⟨x,mem_column.mpr hc,mem_filter.mpr ⟨mem_univ _,Ne.symm hne,hv,hi⟩⟩)
    intro x h₁ y h₂ hx' hy'
    exact (hx x h₁ hx').trans (hx y h₂ hy').symm
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((Immediate.fan_bound H ht v _).trans (ho c)) _))

omit [Fintype I] [DecidableEq I] in
theorem compatible
    (hl : Legal H (pool D e) (safe H P L) R f) : Compatible H D P L e R f := by
  refine ⟨⟨fun i hi => (mem_filter.mp (hl.row _ hi)).1,fun _ _ _ _ => mem_univ _,
    hl.proper⟩,?_,fun i hi => (mem_filter.mp (hl.row i hi)).2⟩
  intro i hi c he v hv
  exact (mem_filter.mp (hl.valid i hi v hv)).2 c he

def claims (w : ℕ) := Immediate.requests H (target D P e) L w

theorem resolve [Nonempty C] {a l : ℕ}
    (h : Initial H D P e t N d k F) (ht : 0 < t)
    (ha : ∀ v, Immediate.byVertex (claims H D P L e w) v ≤ a)
    (hh : ∀ c, Immediate.byName (claims H D P L e w) c ≤ F/t)
    (hl : 2*(Fintype.card V*a) ≤ (b+1)*l)
    (hn : ∀ v, ∀ c ∈ target D P e v, w < Immediate.misses H L v c →
      b+1+a + t*(F/t+2*(F/t)+l) + F < (Immediate.listed H L v c).card) :
    ∃ R f, Compatible H D P L e R f ∧ (∀ v, degree H R v ≤ b+1+a) ∧
      (∀ c, (uses R f c).card ≤ F/t) ∧
      ∀ p ∈ claims H D P L e w, p.2 ∈ used H R f p.1 := by
  let S := claims H D P L e w
  have hu := pool_size D e ht (fun c => (h.column c).2)
  have hm (p : V × C) (hp : p ∈ S) : p.2 ∈ pool D e p.1 ∧
      b+1+a + t*(F/t+2*(F/t)+l) < (Immediate.listed H (safe H P L) p.1 p.2).card := by
    obtain ⟨hc,hm⟩ := (Immediate.mem_requests H (target D P e) L).mp hp
    have := hn p.1 p.2 hc hm
    have := safe_listed H P L h.cap h.owners p.1 p.2
    exact ⟨pool_mem D P e h.disjoint p.1 hc,by omega⟩
  obtain ⟨R,f,hs⟩ := Immediate.serve H (pool D e) (safe H P L) h.pairs h.cap hu S ha hh
    ((Nat.mul_le_mul_left _ (Immediate.total_bound _ ha)).trans hl) hm
  exact ⟨R,f,compatible H D P L e R f hs.legal,
    fun v => (hs.load v).trans (Nat.add_le_add_left (ha v) _),
    fun c => (hs.quota c).trans (hh c),hs.served⟩

end ListEFL.Trim
end Claim

section Mark
/-! # Colouring a marked row outside both private palettes and the common colours -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

def outside (i : I) := L i \ (univ.image e ∪ (H i).biUnion P)

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq B] in
theorem find {q s : ℕ}
    (hp : ∀ i, (H i).card = 2)
    (hb : ∀ v, degree H R v ≤ b) (hq : 0 < q) (hsize : R.card ≤ q*s)
    (i : I) (hi : 2*b+s < (outside H P L e i).card) :
    ∃ c ∈ outside H P L e i, (∀ v ∈ H i, c ∉ used H R f v) ∧ (uses R f c).card < q := by
  let T := univ.filter fun c => q ≤ (uses R f c).card
  have h := (card_union_le ((H i).biUnion (used H R f)) T).trans
    (Nat.add_le_add (list_loss H R f hp hb i) (full_bound R f hq hsize))
  obtain ⟨c,hc,hn⟩ := exists_mem_notMem_of_card_lt_card (h.trans_lt hi)
  simp only [T,mem_union,mem_filter,mem_univ,true_and,not_or,not_le] at hn
  exact ⟨c,hc,fun v hv hh => hn.1 (mem_biUnion.mpr ⟨v,hv,hh⟩),hn.2⟩

omit [Fintype I] [Fintype V] [DecidableEq B] in
theorem add {i : I} {c : C} {q : ℕ}
    (hi : i ∉ R) (hc : c ∈ outside H P L e i) (hv : ∀ v ∈ H i, c ∉ used H R f v)
    (h : Compatible H D P L e R f)
    (hq : ∀ x, (uses R f x).card ≤ q) (hu : (uses R f c).card < q) :
    let g := Function.update f i c
    Compatible H D P L e (insert i R) g ∧
      (∀ x, (uses (insert i R) g x).card ≤ q) ∧
      ∀ v, used H R f v ⊆ used H (insert i R) g v := by
  intro g
  have hgi : g i = c := Function.update_self ..
  have hgj (j) (hj : j ∈ R) : g j = f j :=
    Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  have sep (j) (hj : j ∈ R) (v) (hvi : v ∈ H i) (hvj : v ∈ H j) : g i ≠ g j := by
    rw [hgi,hgj _ hj]
    exact fun e => hv v hvi ((mem_used H).mpr ⟨j,hj,hvj,e.symm⟩)
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
  refine ⟨⟨⟨?_,fun _ _ _ _ => mem_univ _,?_⟩,?_,?_⟩,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [hgi]; exact hc
    · rw [hgj _ hj]; exact h.legal.row _ hj
  · rintro j hj k hk hne ⟨v,hh⟩
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hh
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
    · exact False.elim (hne rfl)
    · exact sep _ hk' v h₁ h₂
    · exact (sep _ hj' v h₂ h₁).symm
    · rw [hgj _ hj',hgj _ hk']
      exact h.legal.proper _ hj' _ hk' hne ⟨v,hh⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [hgi]
      intro x he
      exact False.elim (hn (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,he.symm⟩)))
    · rw [hgj _ hj]
      exact h.demand _ hj
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rw [hgi]
      intro v hv u _ h'
      exact False.elim (hn (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,h'⟩)))
    · rw [hgj _ hj]
      exact h.unique _ hj
  · intro x
    have he : uses R g x = uses R f x := filter_congr fun j hj => by rw [hgj _ hj]
    unfold uses at he ⊢
    rw [filter_insert,he,hgi]
    split
    · subst x; exact (card_insert_le _ _).trans hu
    · exact hq x
  · intro v x hx
    obtain ⟨j,hj,hv',he⟩ := (mem_used H).mp hx
    exact (mem_used H).mpr ⟨j,mem_insert_of_mem hj,hv',(hgj _ hj).trans he⟩

omit [Fintype I] [Fintype V] [DecidableEq B] in
theorem mark {q s : ℕ} (Z : Finset I)
    (hp : ∀ i, (H i).card = 2)
    (h : Compatible H D P L e R f) (hf : ∀ c, (uses R f c).card ≤ q)
    (hb : ∀ v, degree H (Z ∪ R) v ≤ b) (hq : 0 < q) (hsize : (Z ∪ R).card ≤ q*s)
    (hz : ∀ i ∈ Z, 2*b+s < (outside H P L e i).card) :
    ∃ g, Compatible H D P L e (Z ∪ R) g ∧
      (∀ x, (uses (Z ∪ R) g x).card ≤ q) ∧
      ∀ v, used H R f v ⊆ used H (Z ∪ R) g v := by
  induction Z using Finset.induction_on with
  | empty => rw [empty_union]; exact ⟨f,h,hf,fun _ => Subset.refl _⟩
  | @insert i Z hi ih =>
    have hsub : Z ∪ R ⊆ insert i Z ∪ R := union_subset_union (subset_insert _ _) (Subset.refl _)
    have hb' (v) : degree H (Z ∪ R) v ≤ b :=
      (card_le_card (filter_subset_filter _ hsub)).trans (hb v)
    have hs' := (card_le_card hsub).trans hsize
    obtain ⟨g,hg,hg',hm⟩ := ih hb' hs' (fun j hj => hz _ (mem_insert_of_mem hj))
    rw [insert_union]
    by_cases hmem : i ∈ Z ∪ R
    · rw [insert_eq_of_mem hmem]; exact ⟨g,hg,hg',hm⟩
    obtain ⟨c,hc,hv,hu⟩ := find H P L e _ g hp hb' hq hs' i (hz i (mem_insert_self _ _))
    obtain ⟨h₁,h₂,h₃⟩ := add H D P L e _ g hmem hc hv hg hg' hu
    exact ⟨_,h₁,h₂,fun v => (hm v).trans (h₃ v)⟩

end ListEFL.Trim
end Mark

section ClaimCounts
/-! # From aggregate errors to the counts in Section 10.6 -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

open Immediate

omit [DecidableEq I] [DecidableEq B] [Fintype B] in
theorem claim_star {a : ℕ} (v : V)
    (ha : (∑ i ∈ univ.filter (fun i => v ∈ H i), (target D P e v \ L i).card) ≤ (w+1)*a) :
    byVertex (claims H D P L e w) v ≤ a := by
  let T := target D P e v
  let S := (claims H D P L e w).filter fun p => p.1 = v
  have he : (∑ c ∈ T, misses H L v c) =
      ∑ i ∈ univ.filter (fun i => v ∈ H i), (T \ L i).card := by
    simp_rw [misses,← filter_filter]
    trans ∑ c ∈ T, ∑ i ∈ univ.filter (fun i => v ∈ H i), if c ∉ L i then 1 else 0
    · simp only [sum_boole,Nat.cast_id]
    rw [sum_comm]
    refine sum_congr rfl fun i hi => ?_
    simp only [sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext c
    simp
  have hsub : S.image Prod.snd ⊆ T := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    unfold T
    rw [← he]
    exact ((mem_requests H (target D P e) L).mp hp').1
  have hinj : Set.InjOn Prod.snd (↑S : Set (V × C)) := by
    intro p hp q hq he
    change p ∈ S at hp
    change q ∈ S at hq
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  have hh (p) (hp : p ∈ S) : w+1 ≤ misses H L v p.2 := by
    obtain ⟨hp',he⟩ := mem_filter.mp hp
    rw [← he]
    exact ((mem_requests H (target D P e) L).mp hp').2
  have h := sum_le_sum hh
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,← sum_image hinj] at h
  exact Nat.le_of_mul_le_mul_left (h.trans ((sum_le_sum_of_subset hsub).trans
    (he.le.trans ha))) (Nat.succ_pos _)

omit [DecidableEq I] in
theorem claim_name (h : Initial H D P e t N d k F) (ht : 0 < t)
    (hc : ∀ x, 2*(univ.filter fun i => e x ∉ L i).card ≤ (w+1)*(F/t))
    (c : C) : byName (claims H D P L e w) c ≤ F/t := by
  by_cases hn : ∃ x, e x = c
  · obtain ⟨x,rfl⟩ := hn
    exact name_bound H (target D P e) L h.pairs (e x) (hc x)
  have h₀ : byName (claims H D P L e w) c ≤ (column P c).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hp',he⟩ := mem_filter.mp hp
      have hh := ((mem_requests H (target D P e) L).mp hp').1
      rw [he] at hh
      refine mem_column.mpr ((mem_union.mp hh).resolve_right fun h' => ?_)
      obtain ⟨x,_,hx⟩ := mem_image.mp h'
      exact hn ⟨x,hx⟩
    · intro p hp q hq h
      exact Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact h₀.trans ((Nat.le_div_iff_mul_le ht).mpr ((Nat.mul_comm _ _).le.trans (h.owners c)))

end ListEFL.Trim
end ClaimCounts

section MarkWeight
/-! # One row discrepancy counts both omissions and private overlap -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

def template (i : I) := univ.image e ∪ (H i).biUnion P

/-- Every private entry is counted once at each endpoint where it is
private, whereas a listed entry of the union is credited only once. -/
def weight (i : I) :=
  Fintype.card B + (∑ v ∈ H i, (P v).card) - (L i ∩ template H P e i).card

def marked (w : ℕ) := univ.filter fun i => w < weight H P L e i

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq B] in
theorem template_bound (i : I) :
    (template H P e i).card ≤ Fintype.card B + (∑ v ∈ H i, (P v).card) := by
  exact (card_union_le _ _).trans (Nat.add_le_add
    (card_image_le.trans card_univ.le) card_biUnion_le)

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq B] in
theorem missing (i : I) :
    (template H P e i \ L i).card ≤ weight H P L e i := by
  unfold weight
  rw [inter_comm (L i)]
  have := template_bound H P e i
  have := card_sdiff_add_card_inter (template H P e i) (L i)
  omega

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq B] in
theorem outside_eq (i : I) :
    (L i).card + weight H P L e i =
      Fintype.card B + (∑ v ∈ H i, (P v).card) + (outside H P L e i).card := by
  have hh := card_sdiff_add_card_inter (L i) (template H P e i)
  have h₀ := (card_le_card (inter_subset_right (s₁ := L i))).trans (template_bound H P e i)
  change _ = _ + (L i \ template H P e i).card
  unfold weight
  omega

omit [Fintype I] [DecidableEq I] [Fintype V] [Fintype C] [DecidableEq B] in
theorem overlap (hp : ∀ i, (H i).card = 2) (i : I) (v : V) (hv : v ∈ H i)
    (u : V) (hu : u ∈ H i) (hne : v ≠ u) :
    (P v ∩ P u).card ≤ weight H P L e i := by
  have he : H i = {v,u} := (eq_of_subset_of_card_le (insert_subset hv (singleton_subset_iff.mpr hu))
    (by rw [hp,card_pair hne])).symm
  have h' : template H P e i = univ.image e ∪ (P v ∪ P u) := by
    simp [template,he]
  have hh := card_le_card (inter_subset_right (s₁ := L i) (s₂ := template H P e i))
  rw [h'] at hh
  have h₁ := hh.trans (card_union_le _ _)
  rw [card_image_of_injective _ e.injective,card_univ] at h₁
  have h₂ := card_union_add_card_inter (P v) (P u)
  unfold weight
  rw [h',he,sum_pair hne]
  omega

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] in
theorem common_bound (i : I) :
    Fintype.card B ≤ (LastGraph.common L e i).card + weight H P L e i := by
  have hh : (LastGraph.common L e i)ᶜ.image e ⊆ template H P e i \ L i := by
    intro c hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
      fun hn => mem_compl.mp hx (mem_filter.mpr ⟨mem_univ _,hn⟩)⟩
  have h := (card_le_card hh).trans (missing H P L e i)
  rw [card_image_of_injective _ e.injective,card_compl] at h
  omega

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq B] in
theorem target_bound (i : I) (v : V) (hv : v ∈ H i) :
    (target D P e v \ L i).card ≤ weight H P L e i := by
  apply le_trans _ (missing H P L e i)
  apply card_le_card
  refine sdiff_subset_sdiff ?_ (Subset.refl _)
  intro c hc
  rcases mem_union.mp hc with hc|hc
  · exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,hc⟩)
  · exact mem_union_left _ (image_mono e (subset_univ _) hc)

omit [Fintype V] [DecidableEq I] [DecidableEq B] [Fintype C] in
theorem marked_degree (v : V) {a : ℕ}
    (h : (∑ i ∈ univ.filter (fun i => v ∈ H i), weight H P L e i) ≤ (w+1)*a) :
    degree H (marked H P L e w) v ≤ a := by
  let Z := (marked H P L e w).filter fun i => v ∈ H i
  have hs : Z ⊆ univ.filter (fun i => v ∈ H i) := filter_subset_filter _ (subset_univ _)
  have hh := sum_le_sum (s := Z) fun i hi =>
    show w+1 ≤ weight H P L e i from (mem_filter.mp (mem_filter.mp hi).1).2
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
  exact Nat.le_of_mul_le_mul_left (hh.trans ((sum_le_sum_of_subset hs).trans h)) (Nat.succ_pos _)

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq B] [Fintype C] in
theorem marked_outside {δ : ℕ} (hp : ∀ i, (H i).card = 2)
    (hs : Fintype.card B+2*k ≤ N) (hP : ∀ v, (P v).card ≤ k+δ)
    (hL : ∀ i, N ≤ (L i).card+δ) (i : I) (hi : i ∈ marked H P L e w) :
    w < 3*δ + (outside H P L e i).card := by
  have hh := sum_le_sum (s := H i) fun v _ => hP v
  rw [sum_const,Nat.nsmul_eq_mul,hp] at hh
  have := outside_eq H P L e i
  have := hL i
  have := (mem_filter.mp hi).2
  omega

end ListEFL.Trim
end MarkWeight

section Aggregate
/-! # Producing the final graph from sums of discrepancies -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

variable {δ a l s : ℕ}

/-- The aggregate conditions immediately before requests are assigned.
The supplementary lists at a vertex need only have a small total error. -/
structure Aggregate (t N d k F δ a b l s : ℕ) : Prop where
  initial : Initial H D P e t N d k F
  sizes : ∀ v, (P v).card ≤ k+δ
  length : ∀ i, N ≤ (L i).card+δ
  stars : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), weight H P L e i) ≤ (F+1)*a
  names : ∀ x, 2*(univ.filter fun i => e x ∉ L i).card ≤ (F+1)*(F/t)
  supply : ∀ v, ∀ c ∈ target D P e v, F < Immediate.misses H L v c →
    b+1+a + t*(F/t+2*(F/t)+l) + F < (Immediate.listed H L v c).card
  receiver : 2*(Fintype.card V*a) ≤ (b+1)*l
  quota : Fintype.card V*(b+1+a+a) ≤ 2*((F/t)*s)
  room : 3*δ+2*(b+1+a+a)+s ≤ F

theorem prepare [Nonempty C] (ht : 0 < t) (h : Aggregate H D P L e t N d k F δ a b l s) :
    ∃ R f, Served H D P L e R f t F := by
  have h₀ := h.initial
  have hc (v) := claim_star H D P L e v ((sum_le_sum (fun i hi =>
    target_bound H D P L e i v (mem_filter.mp hi).2)).trans (h.stars v))
  have hn := claim_name H D P L e h₀ ht h.names
  obtain ⟨R,f,hf,hb,hq,hs⟩ := resolve H D P L e h₀ ht hc hn h.receiver h.supply
  let Z := marked H P L e F
  have hd (v) : degree H (Z ∪ R) v ≤ b+1+a+a := by
    have hx : degree H Z v ≤ a := marked_degree H P L e v (h.stars v)
    have hy := hb v
    unfold degree at *
    rw [filter_union]
    exact (card_union_le _ _).trans (by omega)
  have hsize : (Z ∪ R).card ≤ (F/t)*s := by
    have hh := sum_le_sum (s := univ) fun v _ => hd v
    rw [remaining_size H _ h₀.pairs,sum_const,Nat.nsmul_eq_mul,card_univ] at hh
    exact Nat.le_of_mul_le_mul_left (hh.trans h.quota) (by decide)
  have hr := h.room
  have hz (i) (hi : i ∈ Z) : 2*(b+1+a+a)+s < (outside H P L e i).card := by
    have := marked_outside H P L e h₀.pairs h₀.size h.sizes h.length i hi
    omega
  obtain ⟨g,hg,hg',hu⟩ := mark H D P L e R f Z h₀.pairs hf hq hd
    (Nat.div_pos h₀.small ht) hsize hz
  have hgood (i) (hi : i ∉ Z ∪ R) : weight H P L e i ≤ F := by
    by_contra! h'
    exact hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h'⟩))
  have hleft (v) (c) (hc : c ∈ target D P e v) (hn : c ∉ used H (Z ∪ R) g v) :
      Immediate.misses H L v c ≤ F := by
    by_contra! hm
    exact hn (hu v (hs (v,c) ((Immediate.mem_requests H (target D P e) L).mpr ⟨hc,hm⟩)))
  refine ⟨_,_,hg,fun v => (hd v).trans (by omega),fun c =>
    (Nat.mul_le_mul_left t (hg' c)).trans (Nat.mul_div_le _ _),?_,?_,?_,?_,?_⟩
  · intro i hi v hv u hu hne
    exact (overlap H P L e h₀.pairs i v hv u hu hne).trans (hgood i hi)
  · intro i hi v hv
    exact (card_le_card (sdiff_subset_sdiff (show P v ⊆ target D P e v from subset_union_left)
      (Subset.refl (L i)))).trans ((target_bound H D P L e i v hv).trans (hgood i hi))
  · intro i hi
    exact (common_bound H P L e i).trans (Nat.add_le_add_left (hgood i hi) _)
  · intro v c hc
    exact hleft v c (mem_union_left _ (mem_sdiff.mp hc).1) (mem_sdiff.mp hc).2
  · intro v c hc
    exact hleft v (e c) (mem_union_right _ (mem_image_of_mem _ (mem_filter.mp hc).1))
      (mem_filter.mp hc).2

end ListEFL.Trim
end Aggregate

section TrimScale
/-! # Simultaneous integer parameters for the exceptional incidences and rows -/
namespace ListEFL.Trim
variable {p d r E m N t X Y F : ℕ}

theorem units (hp : 32 ≤ p) (ht : 0 < t) (ht' : t ≤ E)
    (h₁ : t*m ≤ N) (h₂ : N ≤ t*m+E) (he : 16*p^6*E ≤ N) :
    0 < m/p^5 ∧ m ≤ 2*(p^5*(m/p^5)) ∧
    p^5*(t*(m/p^5)) ≤ N ∧ N ≤ 4*p^5*(t*(m/p^5)) ∧ 4*p*E ≤ t*(m/p^5) := by
  have hp' : 0 < p := by omega
  have hp₅ : 0 < p^5 := by positivity
  have hh : p^5 ≤ p^6 := Nat.pow_le_pow_right hp' (by decide)
  have he' := (Nat.mul_le_mul_right E hh).trans (le_refl _)
  have hf := Nat.le_mul_of_pos_left E hp₅
  have hm : p^5 ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ ht
    linarith only [he,he',hf,h₂,Nat.mul_le_mul_left (p^5) ht',Nat.zero_le E]
  obtain ⟨hx,hy⟩ := Scale.split_scale hp₅ hm
  have h₃ : N ≤ 4*p^5*(t*(m/p^5)) := by
    linarith only [h₂,Nat.mul_le_mul_left t hy,he,he',hf,Nat.zero_le E]
  refine ⟨Nat.div_pos hm hp₅,hy,?_,h₃,?_⟩
  · linarith only [h₁,Nat.mul_le_mul_left t hx]
  · apply Nat.le_of_mul_le_mul_left _ hp₅
    linarith only [he,h₃]

theorem payments (hp : 32 ≤ p) (ht : 0 < t) (hx : 0 < X)
    (hm : m ≤ 2*(p^5*X)) (hy : Y = t*X) (hf : F = p^4*Y)
    (hN : N ≤ 4*p^5*Y) (he : 4*p*E ≤ Y) :
    E ≤ F ∧ E*N ≤ (F+1)*Y ∧ E*N ≤ t*((F+1)*(F/t)) ∧
    2*(m*Y) ≤ (p^2*Y+1)*(p^4*X) ∧
    m*(p^2*Y+1+Y+Y) ≤ 2*((F/t)*(4*p^3*Y)) ∧
    3*E+2*(p^2*Y+1+Y+Y)+4*p^3*Y ≤ F ∧
    p^2*Y+1+Y+t*(F/t+2*(F/t)+p^4*X)+F ≤ 6*F := by
  have hp' : 0 < p := by omega
  have hy' : 1 ≤ Y := hy.symm ▸ Nat.mul_pos ht hx
  have hdiv : F/t = p^4*X := by
    have h' : F = t*(p^4*X) := by rw [hf,hy]; ring
    rw [h',Nat.mul_div_cancel_left _ ht]
  have h₂ := Nat.le_mul_of_pos_left Y (show 0 < p^2 by positivity)
  have h₃ := Nat.mul_le_mul_right (p^2*Y) hp
  have h₄ := Nat.mul_le_mul_right (p^3*Y) hp
  have h₅ := Nat.le_mul_of_pos_left E (show 0 < 4*p by omega)
  have h₆ : Y ≤ F := hf.symm ▸ Nat.le_mul_of_pos_left Y (show 0 < p^4 by positivity)
  have h₇ : E*N ≤ F*Y := by
    rw [hf]
    linarith only [Nat.mul_le_mul_left E hN,Nat.mul_le_mul_right (p^4*Y) he]
  have hb : p^2*Y+1+Y+Y ≤ 4*(p^2*Y) := by omega
  rw [hdiv]
  refine ⟨by omega,by linarith only [h₇,Nat.zero_le Y],?_,?_,?_,?_,?_⟩
  · have h' : F*Y ≤ t*((F+1)*(p^4*X)) := by
      rw [hf,hy]
      linarith only [Nat.le_mul_of_pos_left (p^4*(t*X)*(t*X)) (show 0 < p^4 by positivity),
        Nat.zero_le (t*p^4*X)]
    exact h₇.trans h'
  · linarith only [Nat.mul_le_mul_right Y hm,Nat.mul_le_mul_right (p^5*X*Y) hp,
      Nat.zero_le (p^5*X*Y),Nat.zero_le (p^4*X)]
  · linarith only [Nat.mul_le_mul hm hb]
  · rw [hf]
    linarith only [h₂,h₃,h₄,h₅,he,hb,Nat.zero_le Y]
  · rw [hf]
    have h' : t*(p^4*X) = p^4*Y := by rw [hy]; ring
    linarith only [h₂,h₃,h₄,hb,h',Nat.zero_le Y]

end ListEFL.Trim
end TrimScale

section FromTotals
/-! # A single tolerance for the bounds preceding the last graph -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

variable {E r p : ℕ}

/-- The remaining rows, after the private additions and the surplus
adjustment. Large list errors can be concentrated on individual rows
or individual requested incidences. -/
structure Totals (t N d k E : ℕ) : Prop where
  initial : Initial H D P e t N d k E
  length : ∀ i, N ≤ (L i).card+E
  stars : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), weight H P L e i) ≤ E*N
  names : ∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ E*N
  supply : ∀ v, ∀ c ∈ target D P e v, N ≤ d*(Immediate.listed H L v c).card

omit [DecidableEq I] [Fintype C] in
theorem enlarge (h : Initial H D P e t N d k E) (he : E ≤ F) :
    Initial H D P e t N d k F := by
  refine ⟨h.pairs,h.cap,h.order,h.order'.trans (by omega),h.small.trans he,h.size,
    h.size'.trans (by omega),h.gap,fun v => (h.degree v).trans (by omega),
    fun c => (h.owners c).trans he,?_,h.disjoint,
    fun c => ⟨(h.column c).1,(h.column c).2.trans he⟩,
    fun v => (h.vertex v).trans (by omega),h.surplus⟩
  intro v
  obtain ⟨h₁,h₂⟩ := h.privateSize v
  constructor <;> omega

omit [DecidableEq I] [Fintype C] in
theorem aggregate (hp : 32 ≤ p) (hd : 6*d < p) (hr : 3*r ≤ p)
    (ht : 0 < t) (he : 16*p^6*E ≤ N)
    (h : Totals H D P L e t N d k E) :
    ∃ F a b l s, r*(3*F) ≤ N ∧ Aggregate H D P L e t N d k F E a b l s := by
  let X := Fintype.card V / p^5
  let Y := t*X
  let F := p^4*Y
  have h₀ := h.initial
  obtain ⟨hx,hm,hn,hn',hy⟩ := units hp ht h₀.small h₀.order h₀.order' he
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := payments hp ht hx hm (show Y = t*X from rfl)
    (show F = p^4*Y from rfl) hn' hy
  have hF : p*F ≤ N := by
    change p^5*Y ≤ N at hn
    unfold F
    linarith only [hn]
  refine ⟨F,Y,p^2*Y,p^4*X,4*p^3*Y,?_,enlarge H D P e h₀ h₁,fun v =>
    (h₀.privateSize v).2,h.length,fun v => (h.stars v).trans h₂,
    fun c => Nat.le_of_mul_le_mul_left ((h.names c).trans h₃) ht,?_,h₄,h₅,h₆⟩
  · linarith only [hF,Nat.mul_le_mul_right F hr]
  · intro v c hc _
    have hpos : 0 < F := ht.trans_le (h₀.small.trans h₁)
    have hh := hF.trans (h.supply v c hc)
    refine lt_of_le_of_lt h₇ ?_
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    linarith only [Nat.mul_lt_mul_of_pos_right hd hpos,hh]

omit [DecidableEq B] [Fintype B] [Fintype V] in
theorem restore_plain (hc : Compatible H D P L e R f)
    (g : ↥Rᶜ → C) (hg : ∀ i, g i ∈ lists H L R f i.val)
    (hp : ∀ i j, i ≠ j → (H i.val ∩ H j.val).Nonempty → g i ≠ g j) :
    ∃ g : I → C, (∀ i, g i ∈ L i) ∧
      ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → g i ≠ g j := by
  let G i := if hi : i ∈ R then f i else g ⟨i,mem_compl.mpr hi⟩
  have hl (i) (hi : i ∈ R) : G i = f i := dite_eq_left hi
  have hr (i : ↥Rᶜ) : G i.val = g i := dite_eq_right (mem_compl.mp i.property)
  have hsep (i) (hi : i ∈ R) (j : ↥Rᶜ) (v) (hv : v ∈ H i) (hv' : v ∈ H j.val) :
      G i ≠ G j.val := by
    rw [hl i hi,hr]
    exact fun he => ((mem_lists H L R f).mp (hg j)).2 _ hv' ((mem_used H).mpr ⟨i,hi,hv,he⟩)
  refine ⟨G,?_,?_⟩
  · intro i
    by_cases hi : i ∈ R
    · rw [hl i hi]; exact hc.legal.row _ hi
    · let a : ↥Rᶜ := ⟨i,mem_compl.mpr hi⟩
      change G a.val ∈ L a.val
      rw [hr]; exact ((mem_lists H L R f).mp (hg a)).1
  · rintro i j hij ⟨v,hv⟩
    obtain ⟨hvi,hvj⟩ := mem_inter.mp hv
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · rw [hl i hi,hl j hj]; exact hc.legal.proper i hi j hj hij ⟨v,hv⟩
    · exact hsep _ hi ⟨j,mem_compl.mpr hj⟩ v hvi hvj
    · exact (hsep _ hj ⟨i,mem_compl.mpr hi⟩ v hvj hvi).symm
    · let a : ↥Rᶜ := ⟨i,mem_compl.mpr hi⟩
      let b : ↥Rᶜ := ⟨j,mem_compl.mpr hj⟩
      change G a.val ≠ G b.val
      rw [hr,hr]
      exact hp a b (fun he => hij (congrArg Subtype.val he)) ⟨v,hv⟩

omit [DecidableEq B] [Fintype B] [Fintype V] in
theorem restore (hc : Compatible H D P L e R f)
    (h : Result (fun i : ↥Rᶜ => H i.val) (common H D e R f) (privateSet H P R f)
      (fun i => lists H L R f i.val) e) :
    ∃ g : I → C, (∀ i, g i ∈ L i) ∧
      ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → g i ≠ g j := by
  obtain ⟨g,hg,hp,_⟩ := h
  exact restore_plain H D P L e R f hc g hg hp

/-- Section 10.6 after the additions. Only aggregate discrepancies at stars
and common colours, the incidence supply and the initial degree, capacity
and size conditions are assumed. -/
theorem from_totals (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (t N k E : ℕ), 0 < t → Q*E ≤ N →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V]
      [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      (H : I → Finset V) (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C),
      Totals H D P L e t N d k E →
      ∃ g : I → C, (∀ i, g i ∈ L i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → g i ≠ g j := by
  classical
  obtain ⟨r,hr,hh⟩ := LastGraph.private_gap d hd
  let p := 32+6*d+3*r
  have hp : 32 ≤ p := by unfold p; omega
  have hp' : 0 < p := by omega
  refine ⟨16*p^6,by positivity,?_⟩
  intro t N k E ht he I V B C _ _ _ _ _ _ _ H D P L e h
  obtain ⟨F,a,b,l,s,hF,hA⟩ := aggregate H D P L e hp (by unfold p; omega)
    (by omega : 3*r ≤ p) ht he h
  cases isEmpty_or_nonempty I with
  | inl hI => exact ⟨isEmptyElim,fun i => isEmptyElim i,fun i => isEmptyElim i⟩
  | inr hI =>
    obtain ⟨i⟩ := hI
    have hE := h.initial.small
    have hb := (Nat.mul_le_mul_right E (show 2 ≤ 16*p^6 from
      by have : 0 < p^6 := by positivity
         omega)).trans he
    have : Nonempty C := (card_pos.mp (show 0 < (L i).card by
      have := h.length i
      omega)).to_subtype |>.map Subtype.val
    obtain ⟨R,f,hs⟩ := prepare H D P L e ht hA
    have hc := conditions H D P L e R f hA.initial hs
    exact restore H D P L e R f hs.valid (hh t N k _ ht hF _ _ _ _ _ _ _ _ _ hc)

end ListEFL.Trim
end FromTotals

section TotalsStage
/-! # Reduction to the aggregate estimates before the final requests -/
namespace ListEFL

namespace Instance
open Finset
variable {n t : ℕ} (J : Instance n t)

/-- An earlier assignment and the data immediately before the final
requests. There are no bounds on the error of each individual row. -/
structure TotalsStage (d Q : ℕ) where
  F : Front J
  k : ℕ
  error : ℕ
  small : Q*error ≤ t*n
  D : F.V → Finset F.B
  P : F.V → Finset J.Colour
  L : ↥F.S → Finset J.Colour
  sub : ∀ i, L i ⊆ J.lists i.val
  avoid : ∀ i : ↥F.S, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty → F.g j hj ∉ L i
  data : Trim.Totals F.H D P L F.e t (t*n) d k error

theorem totals_stage (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (n t : ℕ) (J : Instance n t), 0 < t → TotalsStage J d Q → J.Solved := by
  classical
  obtain ⟨Q,hq,h⟩ := Trim.from_totals d hd
  refine ⟨Q,hq,?_⟩
  intro n t J ht X
  obtain ⟨p,hp,hp'⟩ := h t (t*n) X.k X.error ht X.small _ _ _ _ _ _ _ _ _ X.data
  exact J.extend_plain X.F.S X.F.g X.F.listed X.F.proper X.F.meet X.sub X.avoid p hp hp'

end Instance

/-- The remaining initial part of Theorem 10.1. In particular the
surplus, availability and totals here do not follow from a bound on
the single grand total without additional work. -/
def MixedTotals : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    ∀ ε : ℝ, 0 < ε → (∀ j, (P j).Mixed ε (tolerance j)) →
    ∃ d : ℕ, 0 < d ∧ ∀ Q : ℕ, 0 < Q → ∃ j, Nonempty ((P j).TotalsStage d Q)

theorem mixed_of_totals (h : MixedTotals) : MixedCompletion := by
  intro m b P hn ε he hm
  obtain ⟨d,hd,hp⟩ := h m b P hn ε he hm
  obtain ⟨Q,hq,hQ⟩ := Instance.totals_stage d hd
  obtain ⟨j,⟨X⟩⟩ := hp Q hq
  exact ⟨j,hQ _ _ _ (hn j).2 X⟩

theorem of_totals (hD : Scale.Designs) (hC : CommonPreparation)
    (hM : MixedTotals) (hF : FractionalCompletion) : BoundedCodegree :=
  bounded_iff_completions.mpr
    ⟨common_of_preparation hD hC,mixed_of_totals hM,hF⟩

end ListEFL
end TotalsStage

section Shared
/-! # Bounding the extra cost of shared private colours -/
namespace ListEFL.Trim
open Finset Parity Orientation Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b h w : ℕ}

def shared (v : V) (i : I) :=
  (P v).filter fun c => ∃ u ∈ H i, v ≠ u ∧ c ∈ P u

omit [Fintype I] [DecidableEq I] [DecidableEq B] [Fintype C] [Fintype V] in
theorem row_identity (hp : ∀ i, (H i).card = 2) (hdis : ∀ v c, e c ∉ P v)
    (i : I) (v : V) (hv : v ∈ H i) :
    weight H P L e i = (template H P e i \ L i).card + (shared H P v i).card := by
  obtain ⟨u,hu⟩ := card_eq_one.mp (by rw [card_erase_of_mem hv,hp] :
    ((H i).erase v).card = 1)
  have hne : v ≠ u := Ne.symm (mem_erase.mp (show u ∈ (H i).erase v by simp [hu])).1
  have he : H i = {v,u} := by rw [← hu,insert_erase hv]
  have ho : shared H P v i = P v ∩ P u := by ext; simp [shared,he,hne]
  have hd : Disjoint (univ.image e) (P v ∪ P u) := by
    refine disjoint_left.mpr ?_
    intro c hc hc'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hc
    exact (mem_union.mp hc').elim (hdis v x) (hdis u x)
  have hc : (template H P e i).card = Fintype.card B + (P v ∪ P u).card := by
    rw [show template H P e i = univ.image e ∪ (P v ∪ P u) by simp [template,he],
      card_union_of_disjoint hd,card_image_of_injective _ e.injective,card_univ]
  have hh := card_sdiff_add_card_inter (template H P e i) (L i)
  rw [inter_comm (template H P e i),hc] at hh
  have := card_union_add_card_inter (P v) (P u)
  unfold weight
  rw [he,sum_pair hne,ho]
  omega

omit [Fintype C] in
theorem shared_bound (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (ho : ∀ c, t*(column P c).card ≤ F) (v : V) :
    (∑ i ∈ univ.filter (fun i => v ∈ H i), (shared H P v i).card) ≤ F*(P v).card := by
  let J := univ.filter (fun i => v ∈ H i)
  let Z (c : C) := J.filter fun i => ∃ u ∈ H i, v ≠ u ∧ c ∈ P u
  have hz (c) : (Z c).card ≤ F := by
    have hs : Z c ⊆ Immediate.fan H v (column P c) := by
      intro i hi
      obtain ⟨hi',u,hu,hne,hc⟩ := mem_filter.mp hi
      exact mem_biUnion.mpr ⟨u,mem_column.mpr hc,
        mem_filter.mpr ⟨mem_univ _,hne,(mem_filter.mp hi').2,hu⟩⟩
    exact (card_le_card hs).trans ((Immediate.fan_bound H ht v _).trans (ho c))
  have h := sum_le_sum (s := P v) fun c _ => hz c
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h
  unfold shared
  conv_lhs => arg 2; ext; rw [card_filter]
  rw [sum_comm]
  exact le_trans (le_of_eq (sum_congr rfl fun c _ => (card_filter _ _).symm)) h

omit [Fintype C] in
theorem to_totals (hi : Initial H D P e t N d k F) (hf : 2*F ≤ N)
    (hL : ∀ i, N ≤ (L i).card+F)
    (hv : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (template H P e i \ L i).card) ≤ F*N)
    (hc : ∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N)
    (hs : ∀ v, ∀ c ∈ target D P e v, N ≤ d*(Immediate.listed H L v c).card) :
    Totals H D P L e t N d k (2*F) := by
  refine ⟨enlarge H D P e hi (by omega),fun i => (hL i).trans (by omega),?_,
    fun c => (hc c).trans (Nat.mul_le_mul_right _ (by omega)),hs⟩
  intro v
  have he := sum_congr (s₁ := univ.filter (fun i => v ∈ H i)) rfl fun i hi' =>
    row_identity H P L e hi.pairs hi.disjoint i v (mem_filter.mp hi').2
  rw [he,sum_add_distrib]
  have hpv : (P v).card ≤ N := by
    have := (hi.privateSize v).2
    have := hi.size
    omega
  have hh := (shared_bound H P hi.cap hi.owners v).trans (Nat.mul_le_mul_left _ hpv)
  exact (Nat.add_le_add (hv v) hh).trans (by rw [Nat.mul_assoc,Nat.two_mul])

/-- A graph with few omitted entries in each star and for each common
colour can have large individual defects. The private overlap need not
be bounded on any particular pair. -/
theorem from_stars (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (t N k F : ℕ), 0 < t → Q*F ≤ N →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V]
      [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      (H : I → Finset V) (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C),
      Initial H D P e t N d k F → (∀ i, N ≤ (L i).card+F) →
      (∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (template H P e i \ L i).card) ≤ F*N) →
      (∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N) →
      (∀ v, ∀ c ∈ target D P e v, N ≤ d*(Immediate.listed H L v c).card) →
      ∃ g : I → C, (∀ i, g i ∈ L i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → g i ≠ g j := by
  classical
  obtain ⟨Q,hq,h⟩ := from_totals d hd
  refine ⟨Q*2,by omega,?_⟩
  intro t N k F ht hf I V B C _ _ _ _ _ _ _ H D P L e hi hL hv hc hs
  rw [Nat.mul_assoc] at hf
  have hF := (Nat.le_mul_of_pos_left (2*F) hq).trans hf
  exact h _ _ _ _ ht hf _ _ _ _ H D P L e (to_totals H D P L e hi hF hL hv hc hs)

end ListEFL.Trim
end Shared

section LocalQuota
/-! # Receiver quotas with different availability scales at the sources -/
namespace ListEFL.Immediate
open Finset Orientation Demands Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t b h l u : ℕ}

omit [Fintype C] in
theorem local_quota [Nonempty C] {a : V → ℕ} (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hu : ∀ c, Fintype.card V ≤ (column D c).card + u)
    (S : Finset (V × C))
    (ha : ∀ v, byVertex S v ≤ a v) (hh : ∀ c, byName S c ≤ h)
    (hl : 2*S.card ≤ (b+1)*l)
    (hm : ∀ p ∈ S, p.2 ∈ D p.1 ∧ b+1+a p.1 + t*(u+2*h+l) < (listed H W p.1 p.2).card) :
    ∃ R f, State H D W S R f b := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨∅,fun _ => c,⟨by constructor <;> simp,by simp,by simp,
      by simp [degree],by simp [uses]⟩⟩
  | @insert p S hp' ih =>
    obtain ⟨x,c⟩ := p
    have hsub := subset_insert (x,c) S
    have hv (v) : byVertex S v ≤ byVertex (insert (x,c) S) v :=
      card_le_card (filter_subset_filter _ hsub)
    have hn (d) : byName S d ≤ byName (insert (x,c) S) d :=
      card_le_card (filter_subset_filter _ hsub)
    have hl' := (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans hl
    obtain ⟨R,f,hs⟩ := ih (fun v => (hv v).trans (ha v)) (fun d => (hn d).trans (hh d))
      hl' (fun p h => hm p (hsub h))
    by_cases h : c ∈ used H R f x
    · refine ⟨R,f,hs.legal,?_,hs.total.trans (card_le_card hsub),
        fun v => (hs.load v).trans (Nat.add_le_add_left (hv v) _),
        fun d => (hs.quota d).trans (hn d)⟩
      intro p h'
      rcases mem_insert.mp h' with rfl|h'
      · exact h
      · exact hs.served _ h'
    obtain ⟨hd,hN⟩ := hm (x,c) (mem_insert_self _ _)
    obtain ⟨i,hi,y,he,hw,hy,hy',hb⟩ := pick H D W hp ht hs x c (hu c)
      ((hv x).trans (ha x)) ((hn c).trans (hh c)) hl' hN
    exact ⟨_,_,add H D W hs hp' hi he hw hd hy h hy' hb⟩

end ListEFL.Immediate
end LocalQuota

section Additions
/-! # Processing unused private additions in Section 10.6 -/
namespace ListEFL.Extras
open Finset Orientation Parity Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b l h : ℕ}

def enlarged (v : V) := P v ∪ A v

def jobs := univ.filter fun p : V × C => p.2 ∈ A p.1

/-- The admissible list deletes common colours and colours in the old
private palettes at either endpoint. A new colour can have at most
one owner on the assigned row. -/
def eligible := Trim.safe H A (Trim.outside H P L e)

structure Selected (t F : ℕ) : Prop where
  valid : Trim.Compatible H D (enlarged P A) L e R f
  served : ∀ v, A v ⊆ used H R f v
  keep : ∀ v c, c ∈ P v → c ∉ used H R f v
  keepCommon : ∀ v c, e c ∉ used H R f v
  load : ∀ v, degree H R v ≤ F
  quota : ∀ c, t*(uses R f c).card ≤ F

omit [DecidableEq B] [Fintype B] in
theorem jobs_vertex (v : V) : Immediate.byVertex (jobs A) v ≤ (A v).card := by
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hp',hx⟩ := mem_filter.mp hp
    rw [← hx]
    exact (mem_filter.mp hp').2
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

omit [DecidableEq B] [Fintype B] [DecidableEq V] in
theorem jobs_name (c : C) : Immediate.byName (jobs A) c ≤ (column A c).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    obtain ⟨hp',hx⟩ := mem_filter.mp hp
    rw [← hx]
    exact mem_column.mpr (mem_filter.mp hp').2
  · intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

omit [DecidableEq B] in
theorem select [Nonempty C] (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hv : ∀ v, b+1+(A v).card ≤ F)
    (hc : ∀ c, (column A c).card ≤ h) (hh : t*h ≤ F)
    (hs : 2*(∑ v, (A v).card) ≤ (b+1)*l)
    (hn : ∀ v, ∀ c ∈ A v, b+1+(A v).card + t*(2*h+l) <
      (Immediate.listed H (eligible H P A L e) v c).card) :
    ∃ R f, Selected H D P A L e R f t F := by
  have hu (c : C) : Fintype.card V ≤ (column (fun _ : V => univ) c).card + 0 := by simp [column]
  have hJ : (jobs A).card ≤ ∑ v, (A v).card := by
    have hh := sum_le_sum (s := univ) fun v _ => jobs_vertex A v
    unfold Immediate.byVertex at hh
    rw [sum_card_fiberwise_eq_card_filter] at hh
    simpa using hh
  obtain ⟨R,f,hf⟩ := Immediate.local_quota H (fun _ => univ) (eligible H P A L e)
    hp ht hu (jobs A) (jobs_vertex A) (fun c => (jobs_name A c).trans (hc c))
    ((Nat.mul_le_mul_left 2 hJ).trans hs) (fun p hp =>
      ⟨mem_univ _,by rw [zero_add]; exact hn _ _ (mem_filter.mp hp).2⟩)
  have hout (i) (hi : i ∈ R) := mem_sdiff.mp (mem_filter.mp (hf.legal.row i hi)).1
  have he (i) (hi : i ∈ R) (c : B) : f i ≠ e c :=
    fun h' => (hout i hi).2 (mem_union_left _ (mem_image.mpr ⟨c,mem_univ _,h'.symm⟩))
  have hk (i) (hi : i ∈ R) (v) (hv : v ∈ H i) : f i ∉ P v :=
    fun h' => (hout i hi).2 (mem_union_right _ (mem_biUnion.mpr ⟨v,hv,h'⟩))
  refine ⟨R,f,⟨⟨fun i hi => (hout i hi).1,hf.legal.valid,hf.legal.proper⟩,
    fun i hi c he' => (he i hi c he').elim,?_⟩,?_,?_,?_,?_,?_⟩
  · intro i hi v hv u hu h₁ h₂
    exact (mem_filter.mp (hf.legal.row i hi)).2 v hv u hu
      ((mem_union.mp h₁).resolve_left (hk i hi v hv)) ((mem_union.mp h₂).resolve_left (hk i hi u hu))
  · intro v c hc
    exact hf.served (v,c) (mem_filter.mpr ⟨mem_univ _,hc⟩)
  · intro v c hc hn
    obtain ⟨i,hi,hv,rfl⟩ := (mem_used H).mp hn
    exact hk i hi v hv hc
  · intro v c hn
    obtain ⟨i,hi,_,hh⟩ := (mem_used H).mp hn
    exact he _ hi c hh
  · intro v
    exact (hf.load v).trans ((Nat.add_le_add_left (jobs_vertex A v) _).trans (hv v))
  · intro c
    exact (Nat.mul_le_mul_left t ((hf.quota c).trans ((jobs_name A c).trans (hc c)))).trans hh

end ListEFL.Extras
end Additions

section AddedLists
/-! # Losses when deleting the assignments of the private additions -/
namespace ListEFL.Extras
open Finset Orientation Parity Reserve Demands
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (R : Finset I) (f : I → C) {t N d k F b l h : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype V] [Fintype B] [DecidableEq B] in
theorem same_sets (h : Selected H D P A L e R f t F) :
    Trim.common H D e R f = D ∧ Trim.privateSet H (enlarged P A) R f = P := by
  constructor
  · funext v
    exact filter_true_of_mem fun c _ => h.keepCommon v c
  · funext v
    ext c
    simp only [Trim.privateSet,enlarged,mem_sdiff,mem_union]
    exact ⟨fun h' => h'.1.resolve_right fun hc => h'.2 (h.served v hc),
      fun hc => ⟨Or.inl hc,h.keep v c hc⟩⟩

omit [DecidableEq B] [Fintype V] [Fintype B] in
theorem name_bound (h : Selected H D P A L e R f t F) (x : B)
    (hc : t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N) :
    t*(2*(univ.filter fun i : ↥Rᶜ => e x ∉ Trim.lists H L R f i.val).card) ≤ (3*F)*N := by
  rw [restricted_card Rᶜ (fun i => e x ∉ Trim.lists H L R f i)]
  have hsub : Rᶜ.filter (fun i => e x ∉ Trim.lists H L R f i) ⊆ univ.filter fun i => e x ∉ L i :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,fun he => (mem_filter.mp hi).2
      ((Trim.mem_lists H L R f).mpr ⟨he,fun v _ => h.keepCommon v x⟩)⟩
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card hsub))).trans
    (hc.trans (Nat.mul_le_mul_right _ (by omega)))

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype C] in
theorem row_bound (hp : ∀ i, (H i).card = 2) (hu : ∀ v, degree H R v ≤ F) (i : I)
    (hl : N ≤ (L i).card+F) : N ≤ (Trim.lists H L R f i).card+3*F := by
  have hh := Trim.list_loss H R f hp hu i
  have := le_card_sdiff ((H i).biUnion (used H R f)) (L i)
  unfold Trim.lists
  omega

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq B] in
theorem extra_bound (hp : ∀ i, (H i).card = 2) (hu : ∀ v, degree H R v ≤ F) (i : I) :
    (Trim.template H P e i \ Trim.lists H L R f i).card ≤
      (Trim.template H P e i \ L i).card + 2*F := by
  have hh : Trim.template H P e i \ Trim.lists H L R f i ⊆
      (Trim.template H P e i \ L i) ∪ (H i).biUnion (used H R f) := by
    intro c hc
    simp only [Trim.lists,mem_sdiff,mem_union] at *
    tauto
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (Trim.list_loss H R f hp hu i) _))

omit [Fintype V] [Fintype C] [DecidableEq B] in
theorem star_bound (hp : ∀ i, (H i).card = 2) (hu : ∀ v, degree H R v ≤ F)
    (v : V) (hd : deg H v ≤ N)
    (hs : (∑ i ∈ univ.filter (fun i => v ∈ H i), (Trim.template H P e i \ L i).card) ≤ F*N) :
    (∑ i ∈ univ.filter (fun i : ↥Rᶜ => v ∈ H i.val),
      (Trim.template H P e i.val \ Trim.lists H L R f i.val).card) ≤ (3*F)*N := by
  let W i := (Trim.template H P e i \ Trim.lists H L R f i).card
  let Z := univ.filter (fun i : ↥Rᶜ => v ∈ H i.val)
  have hsub : Z.image Subtype.val ⊆ univ.filter (fun i => v ∈ H i) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  change (∑ i ∈ Z, W i.val) ≤ _
  rw [← sum_image Subtype.val_injective.injOn]
  refine (sum_le_sum_of_subset hsub).trans ?_
  have hh := sum_le_sum (s := univ.filter fun i => v ∈ H i)
    fun i _ => extra_bound H P L e R f hp hu i
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at hh
  unfold deg at hd
  exact hh.trans (by linarith only [hs,Nat.mul_le_mul_right (2*F) hd])

omit [Fintype V] [DecidableEq I] [Fintype C] in
theorem split (v : V) (c : C) :
    (Immediate.listed H L v c).card + Immediate.misses H L v c = deg H v := by
  unfold Immediate.listed Immediate.misses deg
  rw [← filter_filter,← filter_filter]
  exact card_filter_add_card_filter_not _

omit [DecidableEq B] [Fintype B] in
theorem supply (h : Selected H D P A L e R f t F)
    (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (v : V) (c : C) (hc : c ∈ Trim.target D P e v) :
    (Immediate.listed H L v c).card ≤
      (Immediate.listed (fun i : ↥Rᶜ => H i.val) (fun i => Trim.lists H L R f i.val) v c).card +
        3*F := by
  have hm : c ∉ used H R f v := by
    rcases mem_union.mp hc with h'|h'
    · exact h.keep v c h'
    obtain ⟨x,_,rfl⟩ := mem_image.mp h'
    exact h.keepCommon v x
  have h₁ := split H L v c
  have h₂ := split (fun i : ↥Rᶜ => H i.val) (fun i => Trim.lists H L R f i.val) v c
  rw [restricted_degree] at h₂
  have h₃ := Trim.incidence H L R f hp ht h.valid.legal h.quota v c hm (le_refl _)
  have := degree_split H R v
  have := h.load v
  unfold Immediate.misses at h₁ h₂ h₃
  dsimp only at h₂
  omega

end ListEFL.Extras
end AddedLists
