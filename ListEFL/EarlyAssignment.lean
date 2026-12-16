module

public import ListEFL.ReferenceSets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section EarlierStars
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

def gap (x : Fin n) := t*(n-1) - (P.graphStar x).card
def height (x : Fin n) := largeDegree P.edges univ x
def load (x : Fin n) := ∑ i ∈ star P.edges J x, ((P.edges i).card-1)
def used (x : Fin n) := (star P.edges J x).image f

structure Valid : Prop where
  listed : ∀ i ∈ J, f i ∈ L i
  proper : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (P.edges i ∩ P.edges j).Nonempty → f i ≠ f j

theorem scarcity (x : Fin n) :
    2*height P x ≤ gap P x ∧ height P x + (P.graphStar x).card ≤ t*(n-1) := by
  obtain ⟨hh,he⟩ := local_slack P.codeg (fun i _ => P.size i) x
  change gap P x = _ at he
  have := P.graphStar_bound x
  unfold height gap at *
  omega

theorem bound_heavy (x : Fin n) : height P x + (P.graphStar x).card =
    (star P.edges univ x).card := by
  have h' : (star P.edges univ x).filter (fun i => ¬ 2 < (P.edges i).card) = P.graphStar x := by
    ext i
    simp only [Instance.graphStar,graphRows,mem_star,mem_filter,mem_univ,true_and]
    have := P.size i
    grind
  unfold height largeDegree
  rw [← h']
  exact card_filter_add_card_filter_not _

theorem gap_sum : (∑ x, gap P x) = 2*missing P.edges univ t := by
  have hh : (∑ x, (P.graphStar x).card) = 2*(graphRows P.edges univ).card := by
    unfold Instance.graphStar star
    rw [← sum_cards_by_columns (graphRows P.edges univ) P.edges univ (fun _ _ => subset_univ _)]
    rw [sum_congr rfl (show ∀ i ∈ graphRows P.edges univ, (P.edges i).card = 2 from
      fun _ hi => (mem_filter.mp hi).2),sum_const,smul_eq_mul,mul_comm]
  have hc : 2*n.choose 2 = n*(n-1) := by
    rw [mul_comm,Nat.choose_two_right,Nat.div_mul_cancel (Nat.two_dvd_mul_sub_one _)]
  have he : (∑ x, gap P x) + (∑ x, (P.graphStar x).card) = 2*(t*n.choose 2) := by
    unfold gap
    rw [← sum_add_distrib,sum_congr rfl (fun x _ => Nat.sub_add_cancel (P.graphStar_bound x)),
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_left_comm 2,hc]
    ring
  unfold missing
  omega

theorem high_load (x : Fin n) (hh : ∀ i ∈ star P.edges J x, 2 < (P.edges i).card) :
    load P J x ≤ gap P x := by
  have hd : Disjoint (star P.edges J x) (P.graphStar x) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact (hh i hi).ne (mem_filter.mp (mem_star.mp hj).1).2.symm
  have hs : star P.edges J x ∪ P.graphStar x ⊆ star P.edges univ x := by
    intro i hi
    exact mem_star.mpr ⟨mem_univ _, (mem_union.mp hi).elim
      (fun h => (mem_star.mp h).2) (fun h => (mem_star.mp h).2)⟩
  have hb := (sum_le_sum_of_subset hs).trans (P.codeg.star_capacity x)
  have hg (i) (hi : i ∈ P.graphStar x) : (P.edges i).card-1 = 1 := by
    rw [(mem_filter.mp (mem_star.mp hi).1).2]
  rw [sum_union hd,sum_congr (s₂ := P.graphStar x) rfl hg,sum_const,smul_eq_mul,mul_one] at hb
  unfold load gap
  omega

theorem deep_count (hm : ∀ x ∈ X, d ≤ gap P x) :
    X.card*d ≤ 2*missing P.edges univ t := by
  rw [← gap_sum,← smul_eq_mul,← sum_const]
  exact (sum_le_sum hm).trans (sum_le_sum_of_subset (subset_univ X))

theorem local_iff {x : Fin n} (hx : x ∈ A) {i : P.Row} :
    i ∈ localRows P A x ↔ i ∈ P.graphStar x ∧ ¬P.edges i ⊆ A := by
  constructor
  · intro hi
    obtain ⟨hj,han⟩ := mem_sdiff.mp hi
    obtain ⟨y,_,hy⟩ := other P hj
    exact ⟨hj,fun hs => han (mem_biUnion.mpr ⟨y,hs (by rw [P.edge_eq_pair hy]; simp),hy⟩)⟩
  · rintro ⟨hi,h⟩
    refine mem_sdiff.mpr ⟨hi,fun hn => ?_⟩
    obtain ⟨y,hy,he⟩ := mem_biUnion.mp hn
    exact h (by rw [P.edge_eq_pair he];exact insert_subset hx (singleton_subset_iff.mpr hy))

theorem part_card {x : Fin n} (hx : x ∈ A)
    (hj : ∀ i ∈ J, 2 < (P.edges i).card ∨ P.edges i ⊆ A) :
    (star P.edges J x).card + (localRows P A x).card ≤ height P x + (P.graphStar x).card := by
  have hd : Disjoint (star P.edges J x) (localRows P A x) := by
    refine disjoint_left.mpr fun i hi he => ?_
    obtain ⟨hg,hn⟩ := (local_iff P A hx).mp he
    have h₂ := (mem_filter.mp (mem_star.mp hg).1).2
    have := (hj i (mem_star.mp hi).1).resolve_right hn
    omega
  rw [bound_heavy,← card_union_of_disjoint hd]
  refine card_le_card (fun i hi => mem_star.mpr ⟨mem_univ _,?_⟩)
  exact (mem_union.mp hi).elim (fun h => (mem_star.mp h).2)
    (fun h => (mem_star.mp (mem_sdiff.mp h).1).2)

end
end ListEFL.Earlier
end EarlierStars

section EarlierFamilies
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

def main (b : ℕ) := univ.filter fun i => (P.edges i).card ≤ b ∧
  (2 < (P.edges i).card ∨ P.edges i ⊆ X)
def links := (graphRows P.edges univ).filter fun i =>
  P.edges i ⊆ A ∧ ¬ P.edges i ⊆ X ∧ (P.edges i ∩ X).Nonempty
def prior (b : ℕ) := main P X b ∪ links P A X

theorem both_ends {i : P.Row} (hi : i ∈ links P A X) :
    ∃ x ∈ X, ∃ y ∈ A \ X, P.edges i = {x,y} := by
  obtain ⟨hg,ha,hn,x,hx⟩ := mem_filter.mp hi
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  obtain ⟨y,_,he⟩ := other P (x := x) (mem_star.mpr ⟨hg,hx⟩)
  have he' := P.edge_eq_pair he
  refine ⟨x,hx',y,mem_sdiff.mpr ⟨ha (by rw [he'];simp),?_⟩,he'⟩
  intro hy
  exact hn (by rw [he'];exact insert_subset hx' (singleton_subset_iff.mpr hy))

theorem prior_size (ha : X ⊆ A) (i) (hi : i ∈ prior P A X b) :
    2 < (P.edges i).card ∨ P.edges i ⊆ A := by
  rcases mem_union.mp hi with hi|hi
  · exact ((mem_filter.mp hi).2.2).imp_right (fun h => h.trans ha)
  · exact Or.inr (mem_filter.mp hi).2.1

theorem links_out : Disjoint (main P X b) (links P A X) := by
  refine disjoint_left.mpr fun i hi hi' => ?_
  have hh := ((mem_filter.mp hi).2.2).resolve_right (mem_filter.mp hi').2.2.1
  exact hh.ne ((mem_filter.mp (mem_filter.mp hi').1).2.symm)

theorem prior_graph {x : Fin n} (ha : X ⊆ A)
    {i : P.Row} (hi : i ∈ star P.edges (prior P A X b) x) (he : (P.edges i).card = 2) :
    i ∈ A.biUnion (P.pairRows x) := by
  obtain ⟨hj,hx'⟩ := mem_star.mp hi
  have hs := (prior_size P A X ha i hj).resolve_left (by omega)
  obtain ⟨y,_,hy⟩ := other P (x := x) (i := i)
    (mem_star.mpr ⟨mem_filter.mpr ⟨mem_univ _,he⟩,hx'⟩)
  exact mem_biUnion.mpr ⟨y,hs (by rw [P.edge_eq_pair hy];simp),hy⟩

theorem prior_count (ha : X ⊆ A) (x : Fin n) :
    (star P.edges (prior P A X b) x).card ≤ height P x + A.card*t := by
  have hs : star P.edges (prior P A X b) x ⊆
      ((star P.edges univ x).filter fun i => 2 < (P.edges i).card) ∪ A.biUnion (P.pairRows x) := by
    intro i hi
    obtain ⟨hj,hx⟩ := mem_star.mp hi
    rcases prior_size P A X ha i hj with hh|hh
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_star.mpr ⟨mem_univ _,hx⟩,hh⟩)
    by_cases hn : 2 < (P.edges i).card
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_star.mpr ⟨mem_univ _,hx⟩,hn⟩)
    exact mem_union_right _ (prior_graph P A X ha hi (le_antisymm (le_of_not_gt hn) (P.size i)))
  have hh := sum_le_sum (s := A) fun y _ => P.pairRows_card x y
  rw [sum_const,smul_eq_mul] at hh
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans hh) _))

theorem outside_same {x : Fin n} (hx : x ∉ A) :
    star P.edges (prior P A X b) x = star P.edges (main P X b) x := by
  ext i
  simp only [prior,mem_star,mem_union]
  constructor
  · rintro ⟨h,hx'⟩
    exact ⟨h.resolve_right (fun h' => hx ((mem_filter.mp h').2.1 hx')),hx'⟩
  · exact fun h => ⟨Or.inl h.1,h.2⟩

end
end ListEFL.Earlier
end EarlierFamilies

section EarlierExtend
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

structure Split (M a d : ℕ) : Prop where
  sub : X ⊆ A
  light : Y ⊆ X
  outer : ∀ x ∉ A, gap P x ≤ a
  small : a ≤ d
  middle : ∀ x ∈ A \ X, gap P x ≤ d
  low : ∀ x ∈ Y, gap P x ≤ d
  high : ∀ x ∈ X \ Y, d < gap P x
  working : t*(n-1) ≤ M
  length : ∀ i, (L i).card = M
  size : 100*(A.card*t) ≤ t*n
  near : 1000*d ≤ t*n
  greedy : t*(n-1)+d+4*(A.card*t) < 2*M

theorem small_order (p : Split P A X Y L M a d) :
    Higher.Order P.edges X (main P X b) t (t*n) d := by
  refine ⟨?_,fun i hi => ?_,?_,(mul_comm _ _).le,?_,p.near⟩
  · intro x y hxy
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (P.codeg x y hxy)
  · rcases (mem_filter.mp hi).2.2 with hh|hh
    · exact Or.inl hh
    · by_cases hn : 2 < (P.edges i).card
      · exact Or.inl hn
      · exact Or.inr ⟨le_antisymm (le_of_not_gt hn) (P.size i),hh⟩
  · intro x hx
    have he : gap P x ≤ d := by
      by_cases ha : x ∈ A
      · exact p.middle x (mem_sdiff.mpr ⟨ha,hx⟩)
      · exact (p.outer x ha).trans p.small
    refine (high_load P (main P X b) x ?_).trans he
    intro i hi
    obtain ⟨hj,hx'⟩ := mem_star.mp hi
    exact ((mem_filter.mp hj).2.2).resolve_right (fun h => hx (h hx'))
  · exact (Nat.mul_le_mul_left 100 (Nat.mul_le_mul_right t (card_le_card p.sub))).trans p.size

theorem low_link (p : Split P A X Y L M a d) (hs : S ⊆ prior P A X b)
    {i : P.Row} (hi : i ∈ links P A X) :
    ∃ c ∈ L i, ∀ j ∈ S, (P.edges i ∩ P.edges j).Nonempty → c ≠ f j := by
  obtain ⟨x,hx,y,hy,he⟩ := both_ends P A X hi
  have h₁ (z) : (used P S f z).card ≤ height P z + A.card*t :=
    card_image_le.trans ((card_le_card (filter_subset_filter _ hs)).trans (prior_count P A X p.sub z))
  have h₂ := h₁ x
  have h₃ := h₁ y
  have h₄ := (scarcity P x).1
  have h₅ := (scarcity P y).1.trans (p.middle y hy)
  have h₆ : gap P x ≤ t*(n-1) := Nat.sub_le _ _
  have ht : (used P S f x ∪ used P S f y).card < (L i).card := by
    have := p.greedy
    have := card_union_le (used P S f x) (used P S f y)
    rw [p.length];omega
  obtain ⟨c,hc⟩ := card_pos.mp ((Nat.sub_pos_of_lt ht).trans_le (le_card_sdiff _ _))
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
  refine ⟨c,hc,?_⟩
  rintro j hj ⟨z,hz⟩ rfl
  obtain ⟨hz,hz'⟩ := mem_inter.mp hz
  rw [he] at hz
  rcases mem_insert.mp hz with rfl|hy'
  · exact hn (mem_union_left _ (mem_image.mpr ⟨j,mem_star.mpr ⟨hj,hz'⟩,rfl⟩))
  · obtain rfl := mem_singleton.mp hy'
    exact hn (mem_union_right _ (mem_image.mpr ⟨j,mem_star.mpr ⟨hj,hz'⟩,rfl⟩))

theorem update_valid (hf : Valid P L J f) {i : P.Row} (hi : i ∉ J) {c : P.Colour}
    (hc : c ∈ L i) (hn : ∀ j ∈ J, (P.edges i ∩ P.edges j).Nonempty → c ≠ f j) :
    Valid P L (insert i J) (Function.update f i c) := by
  refine ⟨?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj₀
    · rwa [Function.update_self]
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact hf.listed j hj₀
  · intro j hj k hk hjk hs
    rcases mem_insert.mp hj with rfl|hj₀
    · rw [Function.update_self,Function.update_of_ne hjk.symm]
      exact hn k ((mem_insert.mp hk).resolve_left hjk.symm) hs
    have hji : j ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne hji]
    rcases mem_insert.mp hk with rfl|hk
    · rw [Function.update_self]
      rw [inter_comm] at hs
      exact (hn j hj₀ hs).symm
    rw [Function.update_of_ne (show k ≠ i by rintro rfl; contradiction)]
    exact hf.proper j hj₀ k hk hjk hs

theorem extend (p : Split P A X Y L M a d) (hf : Valid P L (main P X b) f) :
    ∃ g, Valid P L (prior P A X b) g ∧ ∀ i ∈ main P X b, g i = f i := by
  suffices h : ∀ S ⊆ links P A X,
      ∃ g, Valid P L (main P X b ∪ S) g ∧ ∀ i ∈ main P X b, g i = f i from h _ (Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => ⟨f,by simpa using hf,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    intro hs
    obtain ⟨hi',hs'⟩ := insert_subset_iff.mp hs
    obtain ⟨g,hg,hg'⟩ := ih hs'
    have hn : i ∉ main P X b :=
      fun h => disjoint_left.mp (links_out P A X) h hi'
    obtain ⟨c,hc,ha⟩ := low_link P A X Y L _ g p
      (union_subset_union (Subset.refl (main P X b)) hs') hi'
    rw [union_insert]
    refine ⟨_,update_valid P L _ g hg (by simp [hi,hn]) hc ha,fun j hj => ?_⟩
    rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
    exact hg' j hj

end
end ListEFL.Earlier
end EarlierExtend

section EarlierPlan
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

theorem shrink_fit {m m' k' : ℕ} (hf : Cross.Fit m M q k r z)
    (hm : m' ≤ m) (hk : k' ≤ k) : Cross.Fit m' M q k' r z := by
  have hm' : (m':ℝ) ≤ m := by exact_mod_cast hm
  have hk' : (k':ℝ) ≤ k := by exact_mod_cast hk
  have hz := hf.lo
  refine ⟨hf.pos,by have := hf.small; omega,hf.lo,hf.hi,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hk' (Nat.cast_nonneg _)).trans
      (hf.slack.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm' _) (by positivity)))
  · refine le_trans (add_le_add ?_ ?_) hf.loss
    · gcongr
    · gcongr

def receive (y : ↥(base A)) := used P J f y

theorem ends_room (p : Split P A X Y L M a d) {x : Fin n} (hx : x ∈ X) :
    (used P (prior P A X b) f x).card + (localRows P A x).card ≤ M ∧
    2*(used P (prior P A X b) f x).card + (localRows P A x).card ≤ M + A.card*t ∧
    2*((used P (prior P A X b) f x).card + (localRows P A x).card) + gap P x ≤ 2*M := by
  have ht : (used P (prior P A X b) f x).card ≤ (star P.edges (prior P A X b) x).card :=
    card_image_le
  have hp := part_card P A (prior P A X b) (p.sub hx) (prior_size P A X p.sub)
  have hh := prior_count P A X (b := b) p.sub x
  have hl := (scarcity P x).1
  have := P.graphStar_bound x
  have := p.working
  unfold gap at *
  omega

theorem recv_count (p : Split P A X Y L M a d) (y : ↥(base A)) :
    (receive P A (prior P A X b) f y).card ≤ a := by
  have hy := (mem_sdiff.mp y.2).2
  have hx : y.val ∉ X := fun h => hy (p.sub h)
  unfold receive used
  rw [outside_same P A X hy]
  have hs : star P.edges (main P X b) y ⊆
      ((star P.edges univ y).filter fun i => 2 < (P.edges i).card) := by
    intro i hi
    obtain ⟨hj,hx'⟩ := mem_star.mp hi
    exact mem_filter.mpr ⟨mem_star.mpr ⟨mem_univ _,hx'⟩,
      ((mem_filter.mp hj).2.2).resolve_right (fun h => hx (h hx'))⟩
  have hb : (star P.edges (main P X b) y).card ≤ height P y := card_le_card hs
  have := (scarcity P y).1.trans (p.outer y hy)
  exact card_image_le.trans (by omega)

end
end ListEFL.Earlier
end EarlierPlan

section EarlierCosts
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

structure Costs (M a d u e l q r : ℕ) (z : ℝ) : Prop where
  endpoints : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)
  cheap : ∀ x ∈ Y, Hold.Cheap G (unheld P A v x B) L (across P R A v x) M q r
  held : ∀ x ∈ Y, l ≤ (holds P A v x B).card
  upper : ∀ y ∉ A, G.card + 2*(R y).card ≤ M
  bounded : ∀ y c, W y c ≤ 2
  dominates : ∀ y ∉ A, ∀ c ∉ D y, W y c ≤ Stars.weight G R y c
  loss : ∀ y ∉ A, a + (D y).card + X.card*t ≤ u
  small : Cross.Fit (M-l) M q (d+A.card*t+u) r z
  big : 2*(u+2) ≤ d
  excess : A.card*t+2*u+2 ≤ e

theorem stars_plan (b : ℕ) (p : Split P A X Y L M a d)
    (h : Costs P A X Y L v B G R D W M a d u e l q r z) :
    Cross.Plan L G X Y (localRows P A) v B (used P (prior P A X b) f)
      (receive P A (prior P A X b) f) (fun y => D y) (fun y => R y) (fun y => W y) M t u q r e z := by
  refine ⟨p.light,fun x _ => receiver_bound P A x (v x) (h.endpoints x),?_,
    fun _ _ i _ => p.length i,fun y => h.upper y (mem_sdiff.mp y.2).2,
    fun y => h.dominates y (mem_sdiff.mp y.2).2,fun y => h.bounded y,h.cheap,?_,
    fun x hx => (ends_room P A X Y L f (b := b) p (p.light hx)).1,?_,?_⟩
  · intro y
    have := recv_count P A X Y L f (b := b) p y
    have := h.loss y (mem_sdiff.mp y.2).2
    omega
  · intro x hx
    apply shrink_fit h.small
    · have hh : l ≤ (Cross.fixed (localRows P A) v B x).card := h.held x hx
      have := Cross.count_parts (localRows P A) v B x
      have := (ends_room P A X Y L f (b := b) p (p.light hx)).1
      omega
    · have hh : (used P (prior P A X b) f x).card ≤ height P x + A.card*t :=
        card_image_le.trans (prior_count P A X p.sub x)
      have := (scarcity P x).1.trans (p.low x hx)
      omega
  · intro x hx
    have := (ends_room P A X Y L f (b := b) p (mem_sdiff.mp hx).1).2.2
    have := p.high x hx
    have := h.big
    omega
  · intro x hx
    have := (ends_room P A X Y L f (b := b) p (mem_sdiff.mp hx).1).2.1
    have := h.excess
    omega

end
end ListEFL.Earlier
end EarlierCosts

section EarlierHeld
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

def incl : ↥(base A) ↪ Fin n := ⟨Subtype.val,Subtype.val_injective⟩

def rules (N : ℕ) (S : Finset P.Row) := Higher.prevent P.edges X S R' N

def tariff := Stars.weight G' R'

structure Budget (M b h g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ) : Prop where
  protect : ∀ y ∉ X, 100*(R' y).card ≤ 51*(t*n)
  threshold : 0 < h
  mass : (∑ i ∈ main P X b, (P.edges i).card) ≤ g₀*h
  slack : 5*(q₀+g₀)+4*(t*n) ≤ 5*M
  positive : 0 < q₀
  held : Higher.Reserve P.edges (main P X b) (incl A) Y (Cross.fixed (localRows P A) v B)
    v (fun _ => L) t M b h q₀ a₀ d₀ r₀ l₀ w₀

theorem choose_held [Nonempty P.Colour] (p : Split P A X Y L M a d)
    (hb : Budget P A X Y L v B R' M b h g₀ q₀ a₀ d₀ r₀ l₀ w₀) :
    ∃ f, Higher.Good P.edges (main P X b) L f (rules P X R' (t*n)) h b ∧
      Cross.Finish L Y (localRows P A) v B (receive P A (main P X b) f) M := by
  have ha : Higher.Agenda P.edges X (main P X b) L (rules P X R' (t*n)) t (t*n) d M b h g₀ q₀ :=
    ⟨small_order P A X Y L p,Higher.prevention _ _ _ _ hb.protect,fun i _ => (p.length i).ge,
      fun _ hi => (mem_filter.mp hi).2.1,hb.threshold,hb.mass,hb.slack,hb.positive⟩
  obtain ⟨f,hf,he⟩ := Higher.with_held P.edges X (main P X b) L _ (incl A) Y
    (Cross.fixed (localRows P A) v B) v (fun _ => L) ha hb.held
  refine ⟨f,hf,?_⟩
  intro U hu
  obtain ⟨F,hF,hl,hj⟩ := he U hu
  refine ⟨F,hF,fun x hx i hi => ?_,hj⟩
  have hh (y : ↥(base A)) : (main P X b).filter (fun i => y ∈ Higher.receivers P.edges (incl A) i) =
      star P.edges (main P X b) y := by
    apply filter_congr
    intro j _
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  simpa only [Held.uses,hh,receive,used] using hl x hx i hi

theorem transfer (hf : Higher.Good P.edges (main P X b) L f (rules P X R' (t*n)) h b)
    (he : ∀ i ∈ main P X b, g i = f i) :
    Higher.Good P.edges (main P X b) L g (rules P X R' (t*n)) h b := by
  refine ⟨fun i hi => by rw [he i hi];exact hf.listed i hi,?_,?_,?_⟩
  · intro i hi j hj hn hs
    rw [he i hi,he j hj]
    exact hf.proper i hi j hj hn hs
  · intro c
    exact le_trans (le_of_eq (sum_congr rfl (fun i hi => by rw [he i hi]))) (hf.cap c)
  · intro T ht
    obtain ⟨i,hi,hh,S,hs,hS,hc⟩ := hf.history T ht
    exact ⟨i,hi,hh,S,hs,hS,by rw [he i hi];exact hc⟩

theorem same_uses (he : ∀ i ∈ main P X b, g i = f i) :
    receive P A (prior P A X b) g = receive P A (main P X b) f := by
  funext y
  unfold receive used
  rw [outside_same P A X (mem_sdiff.mp y.2).2]
  exact image_congr (fun i hi => he i (mem_star.mp hi).1)

end
end ListEFL.Earlier
end EarlierHeld

section EarlierArrange
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

def starPrice (x : Fin n) :=
  Cross.cost (localRows P A) v F (fun y => tariff P G' R' y) x

structure Arrangement (b h M r e : ℕ) : Prop where
  prior_valid : Valid P L (prior P A X b) f
  higher : Higher.Good P.edges (main P X b) L f (rules P X R' (t*n)) h b
  ends : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)
  stars : Cross.Placed L X (localRows P A) v (used P (prior P A X b) f)
    (receive P A (prior P A X b) f) F
  cheap : ∀ x ∈ Y, starPrice P A v G' R' F x + M + r < 2*(localRows P A x).card
  other : ∀ x ∈ X \ Y, starPrice P A v G' R' F x ≤ (localRows P A x).card + e

theorem arrange [Nonempty P.Colour] (p : Split P A X Y L M a d)
    (hb : Budget P A X Y L v B R' M b h g₀ q₀ a₀ d₀ r₀ l₀ w₀)
    (hc : Costs P A X Y L v B G R D (tariff P G' R') M a d u e l q r z) :
    ∃ f F, Arrangement P A X Y L f v G' R' F b h M r e := by
  obtain ⟨f,hf,he⟩ := choose_held P A X Y L v B R' p hb
  obtain ⟨g,hg,hs⟩ := extend P A X Y L f (b := b) p ⟨hf.listed,hf.proper⟩
  have ht := transfer P X L f g R' hf hs
  rw [← same_uses P A X f g hs] at he
  have hplan := stars_plan P A X Y L g v B G R D (tariff P G' R') b p hc
  obtain ⟨F,hF,h₁,h₂⟩ := Cross.together L G X Y (localRows P A) v B _ _ _ _ _ hplan he
  exact ⟨g,F,hg,ht,hc.endpoints,hF,h₁,h₂⟩

end
end ListEFL.Earlier
end EarlierArrange

section EarlierBoundary
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

def boundary := X.biUnion (localRows P A)
def doneRows (b : ℕ) := prior P A X b ∪ boundary P A X
def remaining := (graphRows P.edges univ).filter fun i => Disjoint (P.edges i) X

theorem unique_centre {x y : Fin n} (_hx : x ∈ A) (hy : y ∈ A)
    {i : P.Row} (hi : i ∈ localRows P A x) (hj : i ∈ localRows P A y) : x = y := by
  obtain ⟨z,hz⟩ := has_receiver P A hi
  have hm := (mem_star.mp (mem_sdiff.mp hj).1).2
  rw [P.edge_eq_pair hz] at hm
  exact ((mem_insert.mp hm).resolve_right (fun h =>
    (mem_sdiff.mp z.2).2 ((mem_singleton.mp h) ▸ hy))).symm

theorem prior_disjoint (ha : X ⊆ A) : Disjoint (prior P A X b) (boundary P A X) := by
  refine disjoint_left.mpr fun i hi hj => ?_
  obtain ⟨x,hx,hi'⟩ := mem_biUnion.mp hj
  obtain ⟨hg,hn⟩ := (local_iff P A (ha hx)).mp hi'
  have hh := (prior_size P A X ha i hi).resolve_right hn
  exact hh.ne (mem_filter.mp (mem_star.mp hg).1).2.symm

theorem to_centres (ha : X ⊆ A) (p : P.Row → ℕ) :
    (∑ i ∈ boundary P A X, p i) = ∑ x ∈ X, ∑ i ∈ localRows P A x, p i := by
  apply sum_biUnion
  intro x hx y hy hne
  exact disjoint_left.mpr fun _ hi hj => hne (unique_centre P A (ha hx) (ha hy) hi hj)

theorem total_boundary (ha : X ⊆ A) :
    (boundary P A X).card = ∑ x ∈ X, (localRows P A x).card := by
  simpa using to_centres P A X ha (fun _ => 1)

theorem links_size : (links P A X).card ≤ X.card*(A.card*t) := by
  have hs : links P A X ⊆ X.biUnion (fun x => A.biUnion (P.pairRows x)) := by
    intro i hi
    obtain ⟨x,hx,y,hy,he⟩ := both_ends P A X hi
    have hn : x ≠ y := fun h => (mem_sdiff.mp hy).2 (h ▸ hx)
    refine mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨y,(mem_sdiff.mp hy).1,?_⟩⟩
    rw [Instance.pairRows,ite_eq_right hn]
    exact mem_filter.mpr ⟨mem_star.mpr ⟨(mem_filter.mp hi).1,by rw [he];simp⟩,by rw [he];simp⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun x _ => card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun y _ => P.pairRows_card x y

structure Agrees (b : ℕ) : Prop where
  onPrior : ∀ i ∈ prior P A X b, g i = f i
  onStar : ∀ x ∈ X, ∀ i ∈ localRows P A x, g i = F x i

theorem glue (b : ℕ) (ha : X ⊆ A) : ∃ g, Agrees P A X f g F b := by
  have h (i : P.Row) : ∃ c, (i ∈ prior P A X b → c = f i) ∧
      ∀ x ∈ X, i ∈ localRows P A x → c = F x i := by
    by_cases hi : i ∈ boundary P A X
    · obtain ⟨x,hx,hx'⟩ := mem_biUnion.mp hi
      refine ⟨F x i,fun hn => (disjoint_left.mp (prior_disjoint P A X ha) hn hi).elim,?_⟩
      intro y hy hy'
      rw [unique_centre P A (ha hx) (ha hy) hx' hy']
    · exact ⟨f i,fun _ => rfl,fun x hx h => (hi (mem_biUnion.mpr ⟨x,hx,h⟩)).elim⟩
  choose g hg hg' using h
  exact ⟨g,hg,fun x hx i hi => hg' i x hx hi⟩

end
end ListEFL.Earlier
end EarlierBoundary

section EarlierJoin
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

structure PlacedRows (b : ℕ) : Prop where
  prior_valid : Valid P L (prior P A X b) f
  ends : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)
  stars : Cross.Placed L X (localRows P A) v (used P (prior P A X b) f)
    (receive P A (prior P A X b) f) F

variable (ar : Arrangement P A X Y L f v G' R' F b h M r e)
variable (hr : PlacedRows P A X L f v F b)
  (hc : Agrees P A X f g F b)

include hr in
theorem prior_meet {x : Fin n} (hx : x ∈ X) {i : P.Row} (hi : i ∈ localRows P A x)
    {j : P.Row} (hj : j ∈ prior P A X b) (hs : (P.edges i ∩ P.edges j).Nonempty) :
    F x i ≠ f j := by
  obtain ⟨_,hn,hy⟩ := hr.stars.listed x hx i hi
  obtain ⟨z,hz⟩ := hs
  obtain ⟨hz,hj'⟩ := mem_inter.mp hz
  rw [P.edge_eq_pair (hr.ends x i hi)] at hz
  intro he
  rcases mem_insert.mp hz with rfl|hz
  · exact hn (mem_image.mpr ⟨j,mem_star.mpr ⟨hj,hj'⟩,he.symm⟩)
  · rw [mem_singleton.mp hz] at hj'
    exact hy (mem_image.mpr ⟨j,mem_star.mpr ⟨hj,hj'⟩,he.symm⟩)

include hr in
theorem meet_stars (ha : X ⊆ A)
    {x y : Fin n} (hx : x ∈ X) (hy : y ∈ X)
    {i j : P.Row} (hi : i ∈ localRows P A x) (hj : j ∈ localRows P A y)
    (hne : i ≠ j) (hs : (P.edges i ∩ P.edges j).Nonempty) :
    F x i ≠ F y j := by
  by_cases hxy : x = y
  · subst y
    exact fun he => hne (hr.stars.one x hx hi hj he)
  refine hr.stars.joint x hx y hy hxy i hi j hj ?_
  obtain ⟨z,hz⟩ := hs
  rw [P.edge_eq_pair (hr.ends x i hi),P.edge_eq_pair (hr.ends y j hj),
    mem_inter,mem_insert,mem_singleton,mem_insert,mem_singleton] at hz
  obtain ⟨h₁,h₂⟩ := hz
  have h₃ := (mem_sdiff.mp (v x i).2).2
  have h₄ := (mem_sdiff.mp (v y j).2).2
  apply Subtype.ext
  rcases h₁ with rfl|rfl <;> rcases h₂ with h₂|h₂
  · exact (hxy h₂).elim
  · exact (h₄ (h₂ ▸ ha hx)).elim
  · exact (h₃ (h₂.symm ▸ ha hy)).elim
  · exact h₂

include hr hc in
theorem join_placed (ha : X ⊆ A) : Valid P L (doneRows P A X b) g := by
  have h₀ {i j : P.Row} (hi : i ∈ boundary P A X) (hj : j ∈ prior P A X b)
      (hs : (P.edges i ∩ P.edges j).Nonempty) : g i ≠ g j := by
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
    rw [hc.onStar x hx i hi,hc.onPrior j hj]
    exact prior_meet P A X L f v F hr hx hi hj hs
  refine ⟨?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [hc.onPrior i hi];exact hr.prior_valid.listed i hi
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
    rw [hc.onStar x hx i hi]
    exact (hr.stars.listed x hx i hi).1
  · intro i hi j hj hij hs
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [hc.onPrior i hi,hc.onPrior j hj]
      exact hr.prior_valid.proper i hi j hj hij hs
    · rw [inter_comm] at hs
      exact (h₀ hj hi hs).symm
    · exact h₀ hi hj hs
    · obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
      obtain ⟨y,hy,hj⟩ := mem_biUnion.mp hj
      rw [hc.onStar x hx i hi,hc.onStar y hy j hj]
      exact meet_stars P A X L f v F hr ha hx hy hi hj hij hs

include ar hc in
theorem join (ha : X ⊆ A) : Valid P L (doneRows P A X b) g :=
  join_placed P A X L f g v F ⟨ar.prior_valid,ar.ends,ar.stars⟩ hc ha

end
end ListEFL.Earlier
end EarlierJoin

section EarlierPartition
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

variable (hr : Arrangement P A X Y L f v G' R' F b h M r e)
  (hc : Agrees P A X f g F b)

def retained (b : ℕ) := (univ : Finset P.Row).filter fun i => (P.edges i).card ≤ b

theorem cross_iff (ha : X ⊆ A) {i : P.Row} :
    i ∈ boundary P A X ↔ i ∈ graphRows P.edges univ ∧ ¬ P.edges i ⊆ A ∧
      (P.edges i ∩ X).Nonempty := by
  constructor
  · intro hi
    obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
    obtain ⟨hg,hn⟩ := (local_iff P A (ha hx)).mp hi
    exact ⟨(mem_star.mp hg).1,hn,x,mem_inter.mpr ⟨(mem_star.mp hg).2,hx⟩⟩
  · rintro ⟨hg,hn,x,hx⟩
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,hx',(local_iff P A (ha hx')).mpr ⟨mem_star.mpr ⟨hg,hx⟩,hn⟩⟩

theorem graph_parts (ha : X ⊆ A) {i : P.Row} (hi : i ∈ graphRows P.edges univ) :
    (P.edges i ⊆ X ∧ i ∉ links P A X ∧ i ∉ boundary P A X ∧ i ∉ remaining P X) ∨
    (i ∈ remaining P X ∧ ¬ P.edges i ⊆ X ∧ Disjoint (P.edges i) X ∧ i ∉ links P A X ∧ i ∉ boundary P A X) ∨
    (¬ P.edges i ⊆ X ∧ (P.edges i ∩ X).Nonempty ∧ i ∉ remaining P X ∧
      ((i ∈ links P A X ∧ i ∉ boundary P A X) ∨
        (i ∈ boundary P A X ∧ i ∉ links P A X))) := by
  have hc : (P.edges i).card = 2 := (mem_filter.mp hi).2
  have hne : (P.edges i).Nonempty := card_pos.mp (by omega)
  have he : Disjoint (P.edges i) X ↔ ¬ (P.edges i ∩ X).Nonempty := by
    rw [not_nonempty_iff_eq_empty,disjoint_iff_inter_eq_empty]
  have hR : i ∈ remaining P X ↔ Disjoint (P.edges i) X :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hi,h⟩⟩
  have hL : i ∈ links P A X ↔ P.edges i ⊆ A ∧ ¬ P.edges i ⊆ X ∧ (P.edges i ∩ X).Nonempty :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hi,h⟩⟩
  have hB := cross_iff P A X ha (i := i)
  by_cases hx : P.edges i ⊆ X
  · have hh : (P.edges i ∩ X).Nonempty := by rw [inter_eq_left.mpr hx]; exact hne
    exact Or.inl ⟨hx,fun h => (hL.mp h).2.1 hx,fun h => (hB.mp h).2.1 (hx.trans ha),
      fun h => he.mp (hR.mp h) hh⟩
  right
  by_cases hh : (P.edges i ∩ X).Nonempty
  · right
    refine ⟨hx,hh,fun h => he.mp (hR.mp h) hh,?_⟩
    by_cases hs : P.edges i ⊆ A
    · exact Or.inl ⟨hL.mpr ⟨hs,hx,hh⟩,fun h => (hB.mp h).2.1 hs⟩
    · exact Or.inr ⟨hB.mpr ⟨hi,hs,hh⟩,fun h => hs (hL.mp h).1⟩
  exact Or.inl ⟨hR.mpr (he.mpr hh),hx,he.mpr hh,fun h => hh (hL.mp h).2.2,
    fun h => hh (hB.mp h).2.2⟩

theorem done_iff (ha : X ⊆ A) (hb : 2 ≤ b) {i : P.Row} :
    i ∈ doneRows P A X b ↔ i ∈ retained P b ∧ i ∉ remaining P X := by
  by_cases hg : (P.edges i).card = 2
  · have hi : i ∈ graphRows P.edges univ := mem_filter.mpr ⟨mem_univ _,hg⟩
    have hs := graph_parts P A X ha hi
    simp only [doneRows,prior,main,mem_union,mem_filter,retained,mem_univ,true_and,hg,
      hb,lt_self_iff_false,false_or]
    rcases hs with ⟨h,_,_,hn⟩|⟨hm,hx,_,hl,hb⟩|⟨_,_,hn,h⟩
    · simp [h,hn]
    · simp [hm,hx,hl,hb]
    · rcases h with h|h <;> simp [h.1,hn]
  have hgt : 2 < (P.edges i).card := by have := P.size i;omega
  simp [doneRows,prior,main,retained,cross_iff P A X ha,remaining,links,hgt,graphRows,hg]

end
end ListEFL.Earlier
end EarlierPartition

section EarlierGraphSum
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

variable (hr : Arrangement P A X Y L f v G' R' F b h M r e)
  (hc : Agrees P A X f g F b)

theorem cross_size {i : P.Row} (hi : i ∈ graphRows P.edges univ)
    (hx : ¬ P.edges i ⊆ X) (hn : (P.edges i ∩ X).Nonempty) :
    Higher.outside P.edges X i = 1 := by
  have h₁ : 0 < Higher.inside P.edges X i := card_pos.mpr hn
  have h₂ : 0 < Higher.outside P.edges X i :=
    card_pos.mpr (sdiff_nonempty.mpr hx)
  have hh := Higher.partition P.edges X i
  have := (mem_filter.mp hi).2
  omega

theorem graph_budget (ha : X ⊆ A) :
    ∑ i ∈ graphRows P.edges univ, Higher.outside P.edges X i =
      2*(remaining P X).card + (links P A X).card + (boundary P A X).card := by
  have hh (i) (hi : i ∈ graphRows P.edges univ) : Higher.outside P.edges X i =
      (if i ∈ remaining P X then 2 else 0) + (if i ∈ links P A X then 1 else 0) +
      (if i ∈ boundary P A X then 1 else 0) := by
    rcases graph_parts P A X ha hi with ⟨h,hl,hb,hr⟩|⟨hr,_,hd,hl,hb⟩|⟨hx,hn,hr,hh⟩
    · simp [Higher.outside,sdiff_eq_empty_iff_subset.mpr h,hl,hb,hr]
    · simp [Higher.outside,sdiff_eq_self_of_disjoint hd,(mem_filter.mp hi).2,hr,hl,hb]
    · rw [cross_size P X hi hx hn]
      rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> simp [h₁,h₂,hr]
  have hr : remaining P X ⊆ graphRows P.edges univ := filter_subset _ _
  have hl : links P A X ⊆ graphRows P.edges univ := filter_subset _ _
  have hb : boundary P A X ⊆ graphRows P.edges univ :=
    fun _ hi => ((cross_iff P A X ha).mp hi).1
  rw [sum_congr rfl hh]
  simp only [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr hr,inter_eq_right.mpr hl,
    inter_eq_right.mpr hb,sum_const,smul_eq_mul,mul_one,mul_comm 2]

def bill (i : P.Row) := Higher.charge P.edges X G' R' i (g i)

theorem link_bill :
    (∑ i ∈ links P A X, bill P X g G' R' i) ≤ 2*(links P A X).card := by
  have hh (i) (hi : i ∈ links P A X) : bill P X g G' R' i ≤ 2 := by
    obtain ⟨hg,_,hx,hn⟩ := mem_filter.mp hi
    exact (Higher.price P.edges X G' R' _ _).trans (by rw [cross_size P X hg hx hn,mul_one])
  simpa [mul_comm] using sum_le_sum hh

end
end ListEFL.Earlier
end EarlierGraphSum

section EarlierTotal
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

variable (hr : Arrangement P A X Y L f v G' R' F b h M r e)
  (hc : Agrees P A X f g F b)

include hr hc in
theorem bill_stars (ha : X ⊆ A) :
    (∑ i ∈ boundary P A X, bill P X g G' R' i) = ∑ x ∈ X, starPrice P A v G' R' F x := by
  rw [to_centres P A X ha]
  refine sum_congr rfl fun x hx => sum_congr rfl fun i hi => ?_
  have hn : (v x i).val ∉ X := fun h => (mem_sdiff.mp (v x i).2).2 (ha h)
  have hs : P.edges i \ X = {(v x i).val} := by
    rw [P.edge_eq_pair (hr.ends x i hi)]
    ext y
    simp only [mem_sdiff,mem_insert,mem_singleton]
    grind
  rw [bill,Higher.charge,hs,sum_singleton,hc.onStar x hx i hi]
  rfl

include hr hc in
theorem star_total (p : Split P A X Y L M a d) :
    (∑ i ∈ boundary P A X, bill P X g G' R' i) + Y.card*r ≤
    (boundary P A X).card + (X \ Y).card*e := by
  have hh := sum_le_sum (s := Y) fun x hx =>
    (show starPrice P A v G' R' F x + r ≤ (localRows P A x).card by
      have := hr.cheap x hx
      have := (ends_room P A X Y L f (b := b) p (p.light hx)).1
      omega)
  have ho := sum_le_sum (s := X \ Y) fun x hx => hr.other x hx
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hh ho
  rw [bill_stars P A X Y L f g v G' R' F hr hc p.sub,total_boundary P A X p.sub,
    ← sum_sdiff p.light (f := starPrice P A v G' R' F),
    ← sum_sdiff p.light (f := fun x => (localRows P A x).card)]
  omega

include hr hc in
theorem combined (p : Split P A X Y L M a d) :
    20*(∑ i ∈ doneRows P A X b, bill P X g G' R' i) + 40*(remaining P X).card +
      2*missing P.edges univ t + 20*(Y.card*r) ≤
      20*(Xᶜ.card*(t*(n-1))) + 11*(X.card*(X.card-1)*t) +
      20*(X.card*(A.card*t)+(X \ Y).card*e) := by
  have hs := star_total P A X Y L f g v G' R' F hr hc p
  have hl := link_bill P A X g G' R'
  have he := links_size P A X
  have hg := Higher.missing_bound P.edges X (main P X b) univ L f G' R' P.codeg
    (small_order P A X Y L p) hr.higher (subset_univ _)
  have hm : (∑ i ∈ main P X b, bill P X g G' R' i) =
      ∑ i ∈ main P X b, Higher.charge P.edges X G' R' i (f i) :=
    sum_congr rfl fun i hi => by rw [bill,hc.onPrior i (mem_union_left _ hi)]
  rw [graph_budget P A X p.sub,← hm] at hg
  rw [doneRows,sum_union (prior_disjoint P A X p.sub),prior,sum_union (links_out P A X)]
  omega

theorem absorb (p : Split P A X Y L M a d)
    (he : 2*(31*(A.card*t)+20*e) ≤ d) (hy : 31*(A.card*t) ≤ 10*r) :
    11*(X.card*(X.card-1)*t)+20*(X.card*(A.card*t)+(X \ Y).card*e) ≤
      missing P.edges univ t + 10*(Y.card*r) := by
  have h₁ : X.card*(X.card-1)*t ≤ X.card*(A.card*t) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (card_le_card p.sub)))
  have h₂ := (Nat.mul_le_mul_left (X \ Y).card he).trans
    (deep_count P (X \ Y) (fun x hx => (p.high x hx).le))
  have h₃ := Nat.mul_le_mul_left Y.card hy
  have h₄ := congrArg (· * (A.card*t)) (card_sdiff_add_card_eq_card p.light)
  linarith only [h₁,h₂,h₃,h₄]

theorem used_bound (hv : Valid P L J g) (x : Fin n) : (∑ c ∈ used P J g x, tariff P G' R' x c) ≤
    ∑ i ∈ star P.edges J x, tariff P G' R' x (g i) := by
  refine le_of_eq (sum_image ?_)
  intro i hi j hj hij
  by_contra hn
  obtain ⟨hi,hx⟩ := mem_star.mp hi
  obtain ⟨hj,hx'⟩ := mem_star.mp hj
  exact hv.proper i hi j hj hn ⟨x,mem_inter.mpr ⟨hx,hx'⟩⟩ hij

theorem used_total (hv : Valid P L J g) :
    (∑ x ∈ Xᶜ, ∑ c ∈ used P J g x, tariff P G' R' x c) ≤ ∑ i ∈ J, bill P X g G' R' i := by
  have hh := sum_le_sum (s := Xᶜ) fun x _ => used_bound P L J g G' R' hv x
  simp only [star,sum_filter] at hh
  rw [sum_comm] at hh
  refine le_trans hh (le_of_eq (sum_congr rfl ?_))
  intro i _
  rw [sum_ite_mem,inter_comm,← sdiff_eq_inter_compl]
  rfl

include hr hc in
theorem total (p : Split P A X Y L M a d)
    (he : 2*(31*(A.card*t)+20*e) ≤ d) (hy : 31*(A.card*t) ≤ 10*r) :
    20*(∑ x ∈ Xᶜ, ∑ c ∈ used P (doneRows P A X b) g x, tariff P G' R' x c) +
      40*(remaining P X).card + missing P.edges univ t + 10*(Y.card*r) ≤
      20*(Xᶜ.card*(t*(n-1))) := by
  have := combined P A X Y L f g v G' R' F hr hc p
  have := absorb P A X Y L p he hy
  have := used_total P X L (doneRows P A X b) g G' R' (join P A X Y L f g v G' R' F hr hc p.sub)
  omega

end
end ListEFL.Earlier
end EarlierTotal

section EarlierSupport
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

variable (hr : Arrangement P A X Y L f v G' R' F b h M r e)
  (hc : Agrees P A X f g F b)

theorem nonmain {i : P.Row} (hi : i ∈ doneRows P A X b) (hn : i ∉ main P X b) :
    i ∈ graphRows P.edges univ ∧ (P.edges i ∩ X).Nonempty := by
  rcases mem_union.mp hi with hi|hi
  · obtain ⟨hg,_,_,hx⟩ := mem_filter.mp ((mem_union.mp hi).resolve_left hn)
    exact ⟨hg,hx⟩
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
  obtain ⟨hg,hx'⟩ := mem_star.mp (mem_sdiff.mp hi).1
  exact ⟨hg,x,mem_inter.mpr ⟨hx',hx⟩⟩

theorem point {x : Fin n} (hx : x ∉ X) :
    (used P (doneRows P A X b) g x).card ≤ height P x + X.card*t := by
  have hs : star P.edges (doneRows P A X b) x ⊆
      ((star P.edges univ x).filter fun i => 2 < (P.edges i).card) ∪ X.biUnion (P.pairRows x) := by
    intro i hi
    obtain ⟨hi,hx'⟩ := mem_star.mp hi
    by_cases hm : i ∈ main P X b
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_star.mpr ⟨mem_univ _,hx'⟩,
        ((mem_filter.mp hm).2.2).resolve_right (fun h => hx (h hx'))⟩)
    obtain ⟨hg,y,hy⟩ := nonmain P A X hi hm
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    have hxy : x ≠ y := fun h => hx (h.symm ▸ hy')
    refine mem_union_right _ (mem_biUnion.mpr ⟨y,hy',?_⟩)
    rw [Instance.pairRows,ite_eq_right hxy]
    exact mem_filter.mpr ⟨mem_star.mpr ⟨hg,hx'⟩,hy⟩
  have hh := sum_le_sum (s := X) fun y _ => P.pairRows_card x y
  rw [sum_const,smul_eq_mul] at hh
  exact card_image_le.trans ((card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans hh) _)))

def names (c : P.Colour) := Xᶜ.filter fun x => c ∈ used P J g x
def col (c : P.Colour) := J.filter fun i => g i = c

theorem column (c : P.Colour) :
    (names P X J g c).card ≤ ∑ i ∈ col P J g c, Higher.outside P.edges X i := by
  have hs : names P X J g c ⊆ (col P J g c).biUnion (fun i => P.edges i \ X) := by
    intro x hx
    obtain ⟨hx,hc⟩ := mem_filter.mp hx
    obtain ⟨i,hi,hg⟩ := mem_image.mp hc
    obtain ⟨hi,hx'⟩ := mem_star.mp hi
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hg⟩,mem_sdiff.mpr ⟨hx',mem_compl.mp hx⟩⟩
  exact (card_le_card hs).trans card_biUnion_le

theorem at_most_one (hv : Valid P L J g) (c : P.Colour) (x : Fin n) :
    (star P.edges (col P J g c) x).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  obtain ⟨hi,hx⟩ := mem_star.mp hi
  obtain ⟨hj,hy⟩ := mem_star.mp hj
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  obtain ⟨hj,he'⟩ := mem_filter.mp hj
  by_contra hn
  exact hv.proper i hi j hj hn ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ (he.trans he'.symm)

end
end ListEFL.Earlier
end EarlierSupport

section EarlierFinish
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}

variable (hr : Arrangement P A X Y L f v G' R' F b h M r e)
  (hc : Agrees P A X f g F b)

theorem outside_support (hv : Valid P L (doneRows P A X b) g) (c : P.Colour) :
    (names P X (doneRows P A X b) g c).card ≤ Higher.use P.edges (main P X b) g c + X.card := by
  let J := doneRows P A X b
  let K := col P (main P X b) g c
  let S := col P J g c \ K
  have hs : K ⊆ col P J g c := filter_subset_filter _ (fun i hi =>
    mem_union_left _ (mem_union_left _ hi))
  have ht (i) (hi : i ∈ S) : i ∈ graphRows P.edges univ ∧ (P.edges i ∩ X).Nonempty := by
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    exact nonmain P A X hi (fun h => hn (mem_filter.mpr ⟨h,hg⟩))
  have hm : S ⊆ X.biUnion (star P.edges (col P J g c)) := by
    intro i hi
    obtain ⟨x,hx⟩ := (ht i hi).2
    obtain ⟨h,hx⟩ := mem_inter.mp hx
    exact mem_biUnion.mpr ⟨x,hx,mem_star.mpr ⟨(mem_sdiff.mp hi).1,h⟩⟩
  have hb : S.card ≤ X.card := by
    have hh := sum_le_sum (s := X) fun x _ => at_most_one P L J g hv c x
    rw [sum_const,smul_eq_mul,mul_one] at hh
    exact (card_le_card hm).trans (card_biUnion_le.trans hh)
  have hw (i) (hi : i ∈ S) : Higher.outside P.edges X i ≤ 1 := by
    have hi' := (mem_filter.mp (ht i hi).1).2
    have hx : 0 < Higher.inside P.edges X i := card_pos.mpr (ht i hi).2
    have := Higher.partition P.edges X i
    omega
  have hu := sum_le_sum hw
  rw [sum_const,smul_eq_mul,mul_one] at hu
  refine (column P X J g c).trans ?_
  rw [← sum_sdiff hs,add_comm,Higher.use,← sum_filter]
  exact Nat.add_le_add (sum_le_sum fun _ _ => card_le_card sdiff_subset) (hu.trans hb)

structure Paid (b h r : ℕ) : Prop where
  proper : Valid P L (doneRows P A X b) g
  pointwise : ∀ x ∉ X, (used P (doneRows P A X b) g x).card ≤ height P x + X.card*t
  support : ∀ c, (names P X (doneRows P A X b) g c).card ≤ h+b+X.card
  cost : 20*(∑ x ∈ Xᶜ, ∑ c ∈ used P (doneRows P A X b) g x, tariff P G' R' x c) +
      40*(remaining P X).card + missing P.edges univ t + 10*(Y.card*r) ≤
      20*(Xᶜ.card*(t*(n-1)))

theorem finish [Nonempty P.Colour] (p : Split P A X Y L M a d)
    (hb : Budget P A X Y L v B R' M b h g₀ q₀ a₀ d₀ r₀ l₀ w₀)
    (hs : Costs P A X Y L v B G R D (tariff P G' R') M a d u e l q r z)
    (he : 2*(31*(A.card*t)+20*e) ≤ d) (hy : 31*(A.card*t) ≤ 10*r) :
    ∃ g, Paid P A X Y L g G' R' b h r := by
  obtain ⟨f,F,hh⟩ := arrange P A X Y L v B G R D G' R' p hb hs
  obtain ⟨g,hg⟩ := glue P A X f F b p.sub
  have hv := join P A X Y L f g v G' R' F hh hg p.sub
  have ht := transfer P X L f g R' hh.higher (fun i hi => hg.onPrior i (mem_union_left _ hi))
  exact ⟨g,hv,fun _ hx => point P A X g hx,fun c =>
    (outside_support P A X L g hv c).trans (Nat.add_le_add_right (ht.cap c) _),
    total P A X Y L f g v G' R' F hh hg p he hy⟩

end
end ListEFL.Earlier
end EarlierFinish
