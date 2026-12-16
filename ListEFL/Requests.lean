module

public import ListEFL.CommonReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section NearCapacitySizes
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

def sites := s.cut 0 1 (13*s.K)

end ListEFL.Sizing.Size
end NearCapacitySizes

section NearCapacityNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem sites_min : 16 ≤ s.sites :=
  ((s.num 16).lt (s.lower 0 1 (13*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem sites_small : (s.sites + s.sigma) ≤ s.n :=
  ((((s.upper 0 1 (13*s.K)).shift 0 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem large_n : 2000 ≤ s.n :=
  ((s.num 2000).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem inactive_scale : ((2000 * s.popularGap) * s.t) ≤ ((s.t * s.n) ^ 2) :=
  ((((s.num 2000).times (s.upper 1 2 1)).times s.tU).lt (s.tL.times s.nL).sq
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem vacancy_scale : (100 * (s.t + s.irregular)) ≤ (s.t * s.n) :=
  (((s.num 100).times ((s.tU.shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem internal_scale : (2 * (s.sigma * s.t)) ≤ s.dark :=
  (((s.num 2).times ((s.upper 0 1 (155*s.K)).times s.tU)).lt (s.lower 1 1 (10*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pay_scale : ((40 * s.n) * (s.deviation + s.t)) ≤ (s.sites * s.dark) :=
  ((((s.num 40).times s.nU).times (((s.upper 1 1 (300*s.K)).shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.lower 0 1 (13*s.K) (by have := s.depth; omega)).times (s.lower 1 1 (10*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearCapacityNumbers

section NearIncoming
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

theorem far_bound (x : Fin s.n) (y : Fin s.n) :
    ((P.graphStar x).filter fun i => far s P x i = y).card ≤ s.t := by
  refine (card_le_card ?_).trans (P.pairRows_card x y)
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  rw [← he]
  exact (far_pair s P hi).2

theorem far_count (x : Fin s.n) (W : Finset (Fin s.n)) :
    ((P.graphStar x).filter fun i => far s P x i ∈ W).card ≤ W.card*s.t :=
  Hold.card_held W (P.graphStar x) (far s P x) (far_bound s P x)

def inactive_set (c : P.Colour) := univ.filter fun x => c ∈ dead s P J x

theorem inactive_size {c : P.Colour} (hc : c ∈ J.C) :
    1000*((inactive_set s P J c).card*s.t) ≤ s.t*s.n := by
  let h := s.t*s.n/1000+1
  have hi : (inactive_set s P J c).card*(s.t*s.n-h) < s.popularGap :=
    inactive_column P J.L J.C (h := h) J.palette hc
  have hn := s.large_order
  have hh : s.t*s.n ≤ 2*(s.t*s.n-h) := by unfold h; omega
  have hl := Nat.mul_le_mul_left (inactive_set s P J c).card hh
  rw [mul_left_comm _ 2] at hl
  have hw := hl.trans (Nat.mul_le_mul_left 2 hi.le)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos s.mul s.vertices)
  linarith only [Nat.mul_le_mul_right s.t hw, s.inactive_scale]

def wasted (x : Fin s.n) (i : P.Row) :=
  dead s P J x \ (live s P J (far s P x i) \ J.L i)

theorem wasted_count (x : Fin s.n) {c : P.Colour} (hc : c ∈ dead s P J x) :
    500*((P.graphStar x).filter fun i => c ∈ wasted s P J x i).card ≤ s.t*s.n := by
  have hc' := (mem_sdiff.mp hc).1
  have hs : ((P.graphStar x).filter fun i => c ∈ wasted s P J x i) ⊆
      ((P.graphStar x).filter fun i => c ∈ J.L i) ∪
        ((P.graphStar x).filter fun i => far s P x i ∈ inactive_set s P J c) := by
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    by_cases ha : c ∈ J.L i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,
        mem_sdiff.mpr ⟨hc',fun hl => (mem_sdiff.mp h).2 (mem_sdiff.mpr ⟨hl,ha⟩)⟩⟩⟩)
  have h₁ := ((inactive_iff P J.L J.C c x).mp hc).2
  unfold visits at h₁
  have h₂ := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (far_count s P x (inactive_set s P J c)) _))
  have := inactive_size s P J hc'
  omega

end
end ListEFL.Near
end NearIncoming

section NearBadRows
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

def margin := J.C.card-J.M
def eighth := max 1 (margin s P J / 8)
def badRows (x : Fin s.n) := (P.graphStar x).filter fun i =>
  short s P J (far s P x i) i < eighth s P J

theorem live_dead (x : Fin s.n) :
    (live s P J x).card + (dead s P J x).card = J.C.card :=
  (add_comm _ _).trans (card_sdiff_add_card_eq_card (filter_subset _ _))

theorem many_dead (x : Fin s.n) (hm : 0 < margin s P J)
    (hx : (live s P J x).card < J.M + eighth s P J) :
    2*eighth s P J ≤ (dead s P J x).card+1 := by
  have := live_dead s P J x
  unfold eighth margin at *
  omega

theorem wasted_total (x : Fin s.n) :
    500*(∑ i ∈ P.graphStar x, (wasted s P J x i).card) ≤
      (dead s P J x).card*(s.t*s.n) := by
  rw [sum_cards_by_columns _ (wasted s P J x) (dead s P J x) (fun _ _ => sdiff_subset),mul_sum]
  have hs := sum_le_sum (s := dead s P J x) fun c hc => wasted_count s P J x hc
  rw [sum_const,smul_eq_mul] at hs
  exact hs

theorem bad_bound (x : Fin s.n) (hm : 0 < margin s P J)
    (hx : (live s P J x).card < J.M + eighth s P J) :
    250*(badRows s P J x).card ≤ s.t*s.n := by
  have hd := many_dead s P J x hm hx
  have he : 1 ≤ eighth s P J := le_max_left _ _
  have hi (i) (hi : i ∈ badRows s P J x) :
      (dead s P J x).card ≤ 2*(wasted s P J x i).card := by
    have h₁ := (mem_filter.mp hi).2
    have h₂ : (dead s P J x).card - short s P J (far s P x i) i ≤
        (wasted s P J x i).card := le_card_sdiff _ _
    omega
  have hs := sum_le_sum hi
  rw [sum_const,smul_eq_mul,← mul_sum] at hs
  have ht := hs.trans (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (filter_subset _ _)))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < (dead s P J x).card)
  linarith only [ht,wasted_total s P J x]

def incoming (x : Fin s.n) := (P.graphStar x).filter fun i =>
  eighth s P J ≤ short s P J (far s P x i) i

theorem incoming_bound (x : Fin s.n) (hm : 0 < margin s P J)
    (hx : (live s P J x).card < J.M + eighth s P J) (hn : x ∉ J.X) :
    9*(s.t*s.n) ≤ 10*(incoming s P J x).card := by
  have hc : (incoming s P J x).card + (badRows s P J x).card = (P.graphStar x).card := by
    simpa only [incoming,badRows,not_le] using card_filter_add_card_filter_not
      (s := P.graphStar x) (fun i => eighth s P J ≤ short s P J (far s P x i) i)
  have hi := bad_bound s P J x hm hx
  rw [J.exceptional_eq] at hn
  have hg := (regular P J.L J.C hn).1
  have h₁ : s.t*(s.n-1)+s.t = s.t*s.n := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel s.vertices]
  have := s.vacancy_scale
  unfold gap at hg
  omega

end
end ListEFL.Near
end NearBadRows

section NearQualified
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

def qualified := univ.filter fun x =>
  J.M + eighth s P J ≤ (live s P J x).card ∨
  4*(s.t*s.n) ≤ 5*(rows s P J (eighth s P J) x).card

theorem incoming_total :
    ∑ x, (incoming s P J x).card = ∑ x, (rows s P J (eighth s P J) x).card := by
  have h := reverse s P (fun x i => if eighth s P J ≤ short s P J x i then 1 else 0)
  simpa only [incoming,rows,← sum_filter,sum_const,smul_eq_mul,mul_one] using h

theorem many_sites (hm : 0 < margin s P J) (hx : J.X = ∅) :
    16 ≤ (qualified s P J).card := by
  let G := qualified s P J
  let T x := (rows s P J (eighth s P J) x).card
  let V x := (incoming s P J x).card
  have hl (x : Fin s.n) (_ : x ∈ univ) :
      9*(s.t*s.n) ≤ 10*V x + if x ∈ G then 9*(s.t*s.n) else 0 := by
    split
    · exact Nat.le_add_left _ _
    next hn =>
      have hu : (live s P J x).card < J.M + eighth s P J := lt_of_not_ge
        fun h => hn (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
      exact (incoming_bound s P J x hm hu (by simp [hx])).trans (Nat.le_add_right _ _)
  have hr (x : Fin s.n) (_ : x ∈ univ) :
      10*T x ≤ 8*(s.t*s.n) + if x ∈ G then 2*(s.t*s.n) else 0 := by
    split
    · have hu : T x ≤ s.t*s.n := (card_filter_le _ _).trans (graph_bound P x)
      omega
    next hn =>
      have hu : 5*T x < 4*(s.t*s.n) := lt_of_not_ge
        fun h => hn (mem_filter.mpr ⟨mem_univ _,Or.inr h⟩)
      omega
  have h₁ := sum_le_sum hl
  have h₂ := sum_le_sum hr
  have he : (∑ x, V x) = ∑ x, T x := incoming_total s P J
  simp only [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, ← mul_sum, he] at h₁ h₂
  have hg : s.n ≤ 11*G.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos s.mul s.vertices)
    linarith only [h₁,h₂]
  have := s.large_n
  change 16 ≤ G.card
  omega

theorem eighth_room : margin s P J ≤ 16*eighth s P J := by
  unfold eighth
  omega

end
end ListEFL.Near
end NearQualified

section NearFill
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

variable {V : Type} [DecidableEq V] (S : Finset V) (w : V → ℕ)

theorem top_subset (hk : q ≤ S.card) :
    ∃ U ⊆ S, U.card = q ∧ q*(∑ x ∈ S, w x) ≤ S.card*(∑ x ∈ U, w x) := by
  obtain ⟨A,hA,ha⟩ := exists_subset_card_eq hk
  obtain ⟨U,hu,hmax⟩ := exists_max_image (S.powersetCard q) (fun U => ∑ i ∈ U, w i)
    ⟨A,mem_powersetCard.mpr ⟨hA,ha⟩⟩
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
  refine ⟨U,hs,hc,?_⟩
  have hh (y) (hy : y ∈ S \ U) (x) (hx : x ∈ U) : w y ≤ w x := by
    have he : y ∉ U.erase x := fun h => (mem_sdiff.mp hy).2 (mem_of_mem_erase h)
    have ht : insert y (U.erase x) ∈ S.powersetCard q := by
      refine mem_powersetCard.mpr ⟨insert_subset (mem_sdiff.mp hy).1
        ((erase_subset _ _).trans hs),?_⟩
      rw [card_insert_of_notMem he, card_erase_add_one hx,hc]
    have hl := hmax _ ht
    rw [sum_insert he] at hl
    have := sum_erase_add U w hx
    omega
  have h₁ (y) (hy : y ∈ S \ U) : q*w y ≤ ∑ x ∈ U, w x := by
    have := sum_le_sum (hh y hy)
    rwa [sum_const,smul_eq_mul,hc] at this
  have h₂ := sum_le_sum h₁
  rw [← mul_sum,sum_const,smul_eq_mul] at h₂
  have he := card_sdiff_add_card_eq_card hs
  rw [← sum_sdiff hs,← he,hc,mul_add,add_mul]
  exact Nat.add_le_add_right h₂ _

theorem deliver [Fintype V] (hk : E ≤ ∑ x ∈ S, w x) :
    ∃ a : V → ℕ, (∀ x, a x ≤ w x) ∧ (∑ x, a x) = E ∧
      (univ.filter fun x => 0 < a x) ⊆ S := by
  let b (x : V) := if x ∈ S then w x else 0
  have he : E ≤ ∑ x, b x := by
    simp only [b,sum_ite_mem,univ_inter]
    exact hk
  obtain ⟨a,ha,hb⟩ := Parity.fill b E he
  refine ⟨a,fun x => (ha x).trans ?_,hb,?_⟩
  · unfold b
    split <;> omega
  · intro x hx
    by_contra hn
    have h₁ := (mem_filter.mp hx).2
    have h₂ := ha x
    simp only [b,ite_eq_right hn] at h₂
    omega

theorem top_deliver [Fintype V] (hs : 0 < S.card) (hk : q ≤ S.card)
    (he : S.card*E ≤ q*(∑ x ∈ S, w x)) :
    ∃ a : V → ℕ, (∀ x, a x ≤ w x) ∧ (∑ x, a x) = E ∧
      (univ.filter fun x => 0 < a x) ⊆ S ∧ (univ.filter fun x => 0 < a x).card ≤ q := by
  obtain ⟨U,hu,hq,hw⟩ := top_subset S w hk
  obtain ⟨a,ha,hb,hc⟩ := deliver U w (Nat.le_of_mul_le_mul_left (he.trans hw) hs)
  exact ⟨a,ha,hb,hc.trans hu,(card_le_card hc).trans_eq hq⟩

end
end ListEFL.Near
end NearFill

section NearMarked
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)
def shift (_ : Fin s.n) := eighth s P J
def marked := (light s P J).biUnion R
def saved (x : Fin s.n) := used P (marked s P J R) g x
def earlier (x : Fin s.n) := used P (initial s P J H) g x

variable (hc : Coloured s P J H (shift s P J) g R)

include hc in
theorem mark_star {x : Fin s.n} (hx : x ∈ light s P J)
    {i : P.Row} (hi : i ∈ R x) : i ∈ localRows P H.A x :=
  (mem_filter.mp (hc.placed.first.sub x hx hi)).1

include hc in
theorem mark_sub : marked s P J R ⊆ initial s P J H := by
  intro i hi
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
  exact mem_union_right _ (mem_biUnion.mpr ⟨x,(mem_filter.mp hx).1,mark_star s P J H g R hc hx hi⟩)

include hc in
theorem mark_count : (marked s P J R).card = (light s P J).card*s.priority := by
  have hh : ∑ x ∈ light s P J, (R x).card = (light s P J).card*s.priority := by
    rw [sum_congr rfl hc.placed.first.many, sum_const, smul_eq_mul]
  refine (card_biUnion ?_).trans hh
  intro x hx y hy hne
  apply disjoint_left.mpr
  intro i hi hj
  exact hne (unique_centre P H.A (H.split.sub (mem_filter.mp hx).1)
    (H.split.sub (mem_filter.mp hy).1)
    (mark_star s P J H g R hc hx hi) (mark_star s P J H g R hc hy hj))

include hc in
theorem mark_end {i : P.Row} (hi : i ∈ marked s P J R) :
    ∃ x ∈ J.X, ∃ y ∉ J.X, P.edges i = {x,y} ∧ g i ∉ avoid s P J y ∧ g i ∉ J.C := by
  obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
  exact ⟨x,(mem_filter.mp hx).1,H.v x i,
    fun h => (mem_sdiff.mp (H.v x i).2).2 (H.split.sub h),
    P.edge_eq_pair (H.ends x i (mark_star s P J H g R hc hx hi)),
    hc.placed.priority x hx i hi⟩

include hc in
theorem saved_sub (x : Fin s.n) : saved s P J g R x ⊆ earlier s P J H g x :=
  image_mono g (show star P.edges (marked s P J R) x ⊆ star P.edges (initial s P J H) x from
    filter_subset_filter _ (mark_sub s P J H g R hc))

include hc in
theorem saved_rare {x : Fin s.n} (hx : x ∉ J.X) {c : P.Colour} (h : c ∈ saved s P J g R x) :
    c ∉ J.C ∧ 10*visits P J.L x c ≤ s.t*s.n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  obtain ⟨hi,he⟩ := mem_star.mp hi
  obtain ⟨u,hu,y,_,he',ha,hb⟩ := mark_end s P J H g R hc hi
  rw [he'] at he
  have hxy := mem_singleton.mp ((mem_insert.mp he).resolve_left fun h => hx (h.symm ▸ hu))
  subst y
  have hl : visits P J.L x (g i) < s.t*s.n/10+1 :=
    lt_of_not_ge fun hv => ha (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hb⟩,hv⟩)
  exact ⟨hb,by omega⟩

end
end ListEFL.Near
end NearMarked

section NearSupply
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)

include hc in
theorem saved_card (x : Fin s.n) :
    (saved s P J g R x).card = (star P.edges (marked s P J R) x).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  obtain ⟨hi,hx⟩ := mem_star.mp hi
  obtain ⟨hj,hy⟩ := mem_star.mp hj
  by_contra h
  have hs := mark_sub s P J H g R hc
  exact hc.placed.valid.proper i (hs hi) j (hs hj) h ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ he

include hc in
theorem saved_mass :
    (light s P J).card*s.priority ≤ ∑ x ∈ J.Xᶜ, (saved s P J g R x).card := by
  have hi (i) (hi : i ∈ marked s P J R) : 1 ≤ (P.edges i \ J.X).card := by
    obtain ⟨x,_,y,hy,he,_⟩ := mark_end s P J H g R hc hi
    exact card_pos.mpr ⟨y,mem_sdiff.mpr ⟨by rw [he];simp,hy⟩⟩
  have hs := sum_le_sum hi
  rw [sum_const,smul_eq_mul,mul_one,mark_count s P J H g R hc,
    sum_cards_by_columns _ _ J.Xᶜ (fun _ _ => fun _ h => mem_compl.mpr (mem_sdiff.mp h).2)] at hs
  refine hs.trans_eq (sum_congr rfl fun x hx => ?_)
  rw [saved_card s P J H g R hc]
  simp only [star,mem_sdiff,mem_compl.mp hx,not_false_eq_true,and_true]

include hc in
theorem saved_height {x : Fin s.n} (hx : x ∉ J.X) :
    (saved s P J g R x).card ≤ J.X.card*s.t := by
  have hs : star P.edges (marked s P J R) x ⊆ J.X.biUnion (P.pairRows x) := by
    intro i hi
    obtain ⟨hi,hx'⟩ := mem_star.mp hi
    obtain ⟨u,hu,y,hy,he,_⟩ := mark_end s P J H g R hc hi
    have hn : x ≠ u := by rintro rfl; contradiction
    have hu' : u ≠ y := fun h => hy (h ▸ hu)
    refine mem_biUnion.mpr ⟨u,hu,?_⟩
    rw [Instance.pairRows,ite_eq_right hn]
    exact mem_filter.mpr ⟨mem_star.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [he,card_pair hu']⟩,
      hx'⟩,by rw [he]; simp⟩
  refine card_image_le.trans ((card_le_card hs).trans (card_biUnion_le.trans ?_))
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => P.pairRows_card _ _

include hc in
theorem total_gap_saved :
    J.X.card*s.dark ≤ 2*((∑ x ∈ J.Xᶜ, gap P x) +
      ∑ x ∈ J.Xᶜ, (saved s P J g R x).card) := by
  have hp (x) (_ : x ∈ J.X) : s.dark ≤ gap P x +
      (if gap P x ≤ s.dark then s.dark else 0) := by split <;> omega
  have hh := sum_le_sum hp
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at hh
  have hs : (J.X.filter fun x => gap P x ≤ s.dark).card*s.dark ≤
      ∑ x ∈ J.Xᶜ, (saved s P J g R x).card := saved_mass s P J H g R hc
  have hv := vacant_balance s P J.X
  have he : 2*(J.X.card*s.t) ≤ s.dark :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ J.small)).trans s.internal_scale
  linarith only [hh,hs,hv,Nat.mul_le_mul_left J.X.card he]

end
end ListEFL.Near
end NearSupply

section NearCapacity
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)

def spare (x : Fin s.n) := slack P.edges univ s.t x

def credit (x : Fin s.n) := if h : x ∈ J.Xᶜ then J.a ⟨x,h⟩ else 0

def capacity (x : Fin s.n) :=
  max (spare s P x - credit s P J x) (((saved s P J g R x).card+9)/10)

def excess := J.C.card-s.t*J.Xᶜ.card

theorem credit_limit (x : Fin s.n) : 10*credit s P J x ≤ spare s P x := by
  unfold credit
  split
  next h => exact J.local_payment ⟨x,h⟩
  · simp

theorem credit_total : ∑ x ∈ J.Xᶜ, credit s P J x = J.j * J.Xᶜ.card := by
  rw [← sum_attach J.Xᶜ (credit s P J)]
  have hh : ∑ x : ↥J.Xᶜ, credit s P J x = ∑ x, J.a x := by
    refine sum_congr rfl fun x _ => ?_
    rw [credit,dite_eq_left x.2]
  exact hh.trans J.total_payment

theorem capacity_point (x : Fin s.n) :
    gap P x + (saved s P J g R x).card ≤ 20*capacity s P J g R x := by
  obtain ⟨hh,he⟩ := local_slack P.codeg (fun i _ => P.size i) x
  change gap P x = spare s P x + _ at he
  change _ ≤ spare s P x at hh
  have := credit_limit s P J x
  unfold capacity
  omega

include hc in
theorem capacity_total :
    J.X.card*s.dark ≤ 40*∑ x ∈ J.Xᶜ, capacity s P J g R x := by
  have ht := sum_le_sum (s := J.Xᶜ) fun x _ => capacity_point s P J g R x
  rw [sum_add_distrib,← mul_sum] at ht
  linarith only [ht,total_gap_saved s P J H g R hc]

theorem excess_le : excess s P J ≤ s.deviation+J.X.card*s.t := by
  have he := congrArg (s.t * ·) (card_add_card_compl J.X)
  rw [Fintype.card_fin,mul_add,mul_comm s.t J.X.card] at he
  have := J.palette.upper
  unfold excess
  omega

include hc in
theorem excess_capacity (hx : J.X.Nonempty) :
    J.Xᶜ.card*excess s P J ≤ s.sites*(∑ x ∈ J.Xᶜ, capacity s P J g R x) := by
  have hv : J.Xᶜ.card ≤ s.n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hh : excess s P J ≤ J.X.card*(s.deviation+s.t) := by
    rw [mul_add]
    exact (excess_le s P J).trans (Nat.add_le_add_right
      (Nat.le_mul_of_pos_left _ (card_pos.mpr hx)) _)
  have hu := Nat.mul_le_mul hv hh
  have hd := Nat.mul_le_mul_left J.X.card s.pay_scale
  have ht := Nat.mul_le_mul_left s.sites (capacity_total s P J H g R hc)
  linarith only [hu,hd,ht]

end
end ListEFL.Near
end NearCapacity

section NearExtras
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)

def sites (e : Fin s.n → ℕ) := univ.filter fun x => 0 < e x

structure Extras (e : Fin s.n → ℕ) : Prop where
  total : (∑ x, e x) = excess s P J
  area : sites s e ⊆ J.Xᶜ
  small : (sites s e).card ≤ s.sites
  some : J.X.Nonempty → ∀ x, e x ≤ capacity s P J g R x
  none : J.X = ∅ → ∀ x ∈ sites s e, e x ≤ eighth s P J ∧ x ∈ qualified s P J

theorem all_regular (hx : J.X = ∅) :
    excess s P J ≤ margin s P J := by
  have he : J.Xᶜ.card = s.n := by simp [hx]
  have := J.length
  rw [excess,he,margin]
  omega

theorem extra_empty (hx : J.X = ∅) : ∃ e, Extras s P J g R e := by
  by_cases he : excess s P J = 0
  · refine ⟨fun _ => 0, ?_⟩
    constructor <;> simp [sites,he,hx]
  have hm : 0 < margin s P J := lt_of_lt_of_le (Nat.pos_of_ne_zero he) (all_regular s P J hx)
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (many_sites s P J hm hx)
  have hi : excess s P J ≤ ∑ _x ∈ S, eighth s P J := by
    rw [sum_const,smul_eq_mul,hc]
    exact (all_regular s P J hx).trans (eighth_room s P J)
  obtain ⟨e,ha,hb,hd⟩ := deliver S (fun _ => eighth s P J) hi
  exact ⟨e,hb,by simp [hx],(card_le_card hd).trans (hc.le.trans s.sites_min),
    fun h => (h.ne_empty hx).elim,fun _ x h => ⟨ha x,hS (hd h)⟩⟩

include hc in
theorem distribute : ∃ e, Extras s P J g R e := by
  rcases J.X.eq_empty_or_nonempty with hx|hx
  · exact extra_empty s P J g R hx
  have hh : s.sites ≤ J.Xᶜ.card := by
    have := J.small
    have := s.sites_small
    have he := card_add_card_compl J.X
    rw [Fintype.card_fin] at he
    omega
  have hs : 0 < J.Xᶜ.card := by have := s.sites_min; omega
  obtain ⟨e,ha,hb,hd,he⟩ := top_deliver J.Xᶜ (capacity s P J g R) hs hh
    (excess_capacity s P J H g R hc hx)
  exact ⟨e,hb,hd,he,fun _ => ha,fun h => (hx.ne_empty h).elim⟩

end
end ListEFL.Near
end NearExtras

section NearRequestSizes
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

def peak := s.cut 1 1 (7*s.K)
def totalNeed := s.cut 1 2 (280*s.K)

end ListEFL.Sizing.Size
end NearRequestSizes

section NearRequestNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem peak_bound : (((2 * (s.irregular + (s.deviation + s.del0))) + s.deviation) + (((((s.irregular + (s.sigma * s.t)) + 1) + s.deviation) + s.del0) + 1)) ≤ s.peak :=
  (((((((s.num 2).times (((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((s.upper 1 1 (300*s.K)).shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (300*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((((((((((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (300*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (7*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem total_bound : ((2 * (s.incident + (s.n * ((s.t * s.n) * (s.deviation + s.del0))))) + (((s.n * s.deviation) + (s.deviation + (s.sigma * s.t))) * (s.t * s.n))) ≤ (s.totalNeed * (s.t * s.n)) :=
  (((((s.num 2).times (((s.upper 2 3 (290*s.K)).shift 2 3 0 (290*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.nU.times ((s.tU.times s.nU).times (((s.upper 1 1 (300*s.K)).shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega))))).shift 2 3 0 (290*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 2 3 0 (290*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((((s.nU.times (s.upper 1 1 (300*s.K))).shift 1 2 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((s.upper 1 1 (300*s.K)).shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega))).times (s.tU.times s.nU)).shift 2 3 0 (290*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 1 2 (280*s.K) (by have := s.depth; omega)).times (s.tL.times s.nL))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearRequestNumbers

section NearRequest
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

def bonus (x : Fin s.n) := credit s P J x + e x
def priorOutside (x : Fin s.n) := earlier s P J H g x \ live s P J x
def need (x : Fin s.n) :=
  if x ∈ J.X then 0 else
    J.M + bonus s P J e x -
      ((live s P J x).card + spare s P x + (priorOutside s P J H g x).card)

theorem need_eq {x : Fin s.n} (hx : 0 < need s P J H g e x) :
    x ∉ J.X ∧ need s P J H g e x + (live s P J x).card + spare s P x +
      (priorOutside s P J H g x).card = J.M + bonus s P J e x := by
  unfold need at *
  split at hx
  · omega
  next h =>
    rw [ite_eq_right h]
    exact ⟨h,by omega⟩

theorem need_upper (x : Fin s.n) :
    need s P J H g e x ≤ (dead s P J x).card + s.deviation + e x := by
  have h₁ := live_dead s P J x
  have h₂ := J.palette.lower
  have h₃ := J.length
  have h₄ := credit_limit s P J x
  unfold need bonus
  split <;> omega

theorem active_scale :
    2*(s.t+s.irregular+(s.t*s.n/1000+1)) ≤ s.t*s.n := by
  have := s.vacancy_scale
  have := s.large_order
  omega

theorem spare_limit {x : Fin s.n} (hx : x ∉ J.X) : spare s P x ≤ s.irregular := by
  obtain ⟨_,ha⟩ := local_slack P.codeg (fun i _ => P.size i) x
  change gap P x = spare s P x + _ at ha
  rw [J.exceptional_eq] at hx
  have := (regular P J.L J.C hx).1
  omega

theorem eighth_limit : eighth s P J ≤ s.deviation+s.del0+1 := by
  have := J.length
  have := J.few
  have := J.palette.upper
  unfold eighth margin
  omega

include hc he in
theorem extra_limit {x : Fin s.n} (hx : x ∉ J.X) :
    e x ≤ s.irregular+s.sigma*s.t+1+s.deviation+s.del0+1 := by
  rcases J.X.eq_empty_or_nonempty with hn|hn
  · by_cases h : 0 < e x
    · have := (he.none hn x (mem_filter.mpr ⟨mem_univ _,h⟩)).1.trans (eighth_limit s P J)
      omega
    · omega
  · have ha := he.some hn x
    have hb := spare_limit s P J hx
    have hd := (saved_height s P J H g R hc hx).trans (Nat.mul_le_mul_right s.t J.small)
    unfold capacity at ha
    omega

include hc he in
theorem need_peak (x : Fin s.n) : need s P J H g e x ≤ s.peak := by
  by_cases h : x ∈ J.X
  · simp [need,h]
  have hx := h
  rw [J.exceptional_eq] at hx
  have hl : (dead s P J x).card ≤ 2*(s.irregular+(s.deviation+J.j)) :=
    inactive_upper P J.L J.C J.W s.vertices (active_scale s) s.mul J.palette J.retired J.length hx
  have := need_upper s P J H g e x
  have := extra_limit s P J H g R hc e he h
  have := J.few
  have := s.peak_bound
  omega

end
end ListEFL.Near
end NearRequest

section NearRequestSum
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

theorem dead_sum :
    (∑ x ∈ J.Xᶜ, (dead s P J x).card)*(s.t*s.n) ≤
      2*(s.incident+s.n*(s.t*s.n*(s.deviation+s.del0))) := by
  have h := inactive_sum P J.L J.C J.W s.vertices (active_scale s) J.palette J.retired J.length
  rw [← J.exceptional_eq] at h
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left J.few _))) _))

include he in
theorem bonus_sum :
    (∑ x ∈ J.Xᶜ, bonus s P J e x) = J.j*J.Xᶜ.card + excess s P J := by
  unfold bonus
  rw [sum_add_distrib,credit_total,← he.total]
  refine congrArg (_ + ·) (sum_subset (subset_univ _) ?_)
  intro x hx hn
  exact Nat.eq_zero_of_not_pos fun h => hn (he.area (mem_filter.mpr ⟨hx,h⟩))

include he in
theorem need_total : ∑ x, need s P J H g e x ≤ s.totalNeed := by
  have hk : (∑ x, need s P J H g e x) = ∑ x ∈ J.Xᶜ, need s P J H g e x := by
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    exact ite_eq_left (not_not.mp (fun h => hx (mem_compl.mpr h)))
  have ht := sum_le_sum (s := J.Xᶜ) fun x _ => need_upper s P J H g e x
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at ht
  have h₁ : ∑ x ∈ J.Xᶜ, e x ≤ s.deviation+s.sigma*s.t := by
    refine (sum_le_sum_of_subset (subset_univ _)).trans ?_
    rw [he.total]
    exact (excess_le s P J).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ J.small) _)
  have h₂ := Nat.mul_le_mul_right s.deviation
    (show J.Xᶜ.card ≤ s.n from (card_le_univ _).trans_eq (Fintype.card_fin _))
  rw [hk]
  have h₃ := ht.trans (Nat.add_le_add (Nat.add_le_add_left h₂ _) h₁)
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos s.mul s.vertices)
  refine (Nat.mul_le_mul_right _ h₃).trans ?_
  rw [add_assoc,add_mul]
  exact (Nat.add_le_add_right (dead_sum s P J) _).trans s.total_bound

structure Required : Prop where
  colour : Coloured s P J H (shift s P J) g R
  extras : Extras s P J g R e
  peak : ∀ x, need s P J H g e x ≤ s.peak
  total : (∑ x, need s P J H g e x) ≤ s.totalNeed
  vacantSlots : missing P.edges univ s.t ≤ s.miss
  paid : (∑ x ∈ J.Xᶜ, bonus s P J e x) = J.j*J.Xᶜ.card + excess s P J

theorem requirements {i : ℕ} (hi : s.limit ≤ i) (h : P.Common (tolerance i)) :
    ∃ (J : s.Start P) (H : Layout s P J), ∃ g R e, Required s P J H g R e := by
  obtain ⟨J,H,hh⟩ := prepare_common s P hi h
  obtain ⟨g,R,hg⟩ := hh (shift s P J)
  obtain ⟨e,he⟩ := distribute s P J H g R hg
  exact ⟨J,H,g,R,e,hg,he,need_peak s P J H g R hg e he,need_total s P J H g R e he,
    (s.near_start hi P h).1,bonus_sum s P J g R e he⟩

end
end ListEFL.Near
end NearRequestSum
