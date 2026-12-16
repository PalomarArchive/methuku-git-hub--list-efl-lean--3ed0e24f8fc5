module

public import ListEFL.MixedAccounting
public import ListEFL.EarlyAssignment
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section EarlierSquare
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


def oversize (b : ℕ) := (retained P b)ᶜ

def mass (σ t D : ℕ) := 3*D + 2*(σ*σ*t)

theorem one_square (i : P.Row) (hi : i ∈ J → (P.edges i).card = 2 → P.edges i ⊆ X) :
    (if i ∈ J then (P.edges i).card^2 else 0) + (if (P.edges i).card = 2 then 3 else 0) ≤
      3*((P.edges i).card.choose 2) + 2*(Higher.inside P.edges X i*(Higher.inside P.edges X i-1)) := by
  by_cases hg : (P.edges i).card = 2
  · rw [hg]
    by_cases hj : i ∈ J
    · rw [Higher.inside,inter_eq_left.mpr (hi hj hg),hg,ite_eq_left hj]
      decide
    · simp [hj,Nat.choose_self]
  have hs : 3 ≤ (P.edges i).card := by have := P.size i;omega
  have hh : (P.edges i).card^2 ≤ 3*((P.edges i).card.choose 2) := by
    have he : 2*((P.edges i).card.choose 2) = (P.edges i).card*((P.edges i).card-1) := by
      rw [mul_comm,Nat.choose_two_right,Nat.div_mul_cancel (Nat.two_dvd_mul_sub_one _)]
    linarith only [he,Higher.pred_square (P.edges i).card,Nat.mul_le_mul_left (P.edges i).card hs]
  rw [ite_eq_right hg]
  split <;> omega

theorem squares (ha : X.card ≤ σ)
    (hs : ∀ i ∈ J, (P.edges i).card = 2 → P.edges i ⊆ X) :
    (∑ i ∈ J, (P.edges i).card^2) ≤ mass σ t (missing P.edges univ t) := by
  have hh := sum_le_sum (s := univ) fun i _ => one_square P X J i (hs i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,smul_eq_mul,
    ← mul_sum,← mul_sum] at hh
  have he : (univ.filter fun i => i ∈ J) = J := by ext; simp
  rw [he] at hh
  have hg : X.card*(X.card-1)*t ≤ σ*σ*t :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul ha ((Nat.sub_le _ _).trans ha))
  have hi := (Higher.internal P.edges X univ P.codeg).trans hg
  have := P.codeg.pair_capacity
  unfold mass missing graphRows
  omega

theorem main_squares (ha : X.card ≤ σ) :
    (∑ i ∈ main P X b, (P.edges i).card^2) ≤ mass σ t (missing P.edges univ t) :=
  squares P X _ ha fun _ hi he => ((mem_filter.mp hi).2.2).resolve_left (by omega)

theorem main_size (ha : X.card ≤ σ) :
    (∑ i ∈ main P X b, (P.edges i).card) ≤ mass σ t (missing P.edges univ t) := by
  refine (sum_le_sum ?_).trans (main_squares P X ha)
  intro i _
  have := P.size i
  nlinarith

theorem oversize_iff {i : P.Row} : i ∈ oversize P b ↔ b < (P.edges i).card := by
  simp [oversize,retained]

theorem oversize_bound (hb : 2 ≤ b) :
    (oversize P b).card*(b+1)^2 ≤ 3*missing P.edges univ t := by
  have hs := squares P ∅ (oversize P b) (σ := 0) (by simp) (fun i hi h => by
    have := (oversize_iff P).mp hi; omega)
  simp only [mass,zero_mul,mul_zero,add_zero] at hs
  rw [← smul_eq_mul,← sum_const]
  exact (sum_le_sum fun i hi => Nat.pow_le_pow_left ((oversize_iff P).mp hi) 2).trans hs

end
end ListEFL.Earlier
end EarlierSquare

section EarlierBalance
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


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


def lost (c : P.Colour) :=
  J.filter fun i => c ∈ (P.lists i \ W₀) \ L i

def protect (k : ℕ) := univ.filter fun c => k ≤ (lost P L J W₀ c).card

theorem protect_size (hm : M+j = t*n) (hk : 0 < k)
    (hn : Fintype.card P.Row*j ≤ M*k) (hl : ∀ i ∈ J, L i ⊆ P.lists i ∧ (L i).card = M) :
    (protect P L J W₀ k).card ≤ M := by
  have h₁ := sum_le_sum (s := protect P L J W₀ k) fun c hc =>
    (show k ≤ (lost P L J W₀ c).card from (mem_filter.mp hc).2)
  rw [sum_const,smul_eq_mul] at h₁
  have h₂ (i) (hi : i ∈ J) : ((P.lists i \ W₀) \ L i).card ≤ j := by
    refine (card_le_card (sdiff_subset_sdiff (sdiff_subset (s := P.lists i) (t := W₀))
      (Subset.refl (L i)))).trans ?_
    rw [card_sdiff_of_subset (hl i hi).1,P.exactLists,(hl i hi).2]
    omega
  have he := sum_le_sum h₂
  rw [sum_cards_by_columns J _ univ (fun _ _ => subset_univ _),sum_const,smul_eq_mul] at he
  refine Nat.le_of_mul_le_mul_right (h₁.trans ?_) hk
  exact (sum_le_sum_of_subset (subset_univ _)).trans (he.trans
    ((Nat.mul_le_mul_right j (card_le_univ J)).trans hn))

theorem balanced (hm : M+j = t*n) (hw : W₀.card ≤ j) (hk : 0 < k)
    (hn : Fintype.card P.Row*j ≤ M*k) :
    ∃ L, (∀ i ∈ J, L i ⊆ P.lists i \ W₀ ∧ (L i).card = M) ∧
      ∀ c, (lost P L J W₀ c).card ≤ k := by
  induction J using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp [lost]⟩
  | @insert i J hi ih =>
    obtain ⟨L,hl,hc⟩ := ih
    let U := P.lists i \ W₀
    let B := U ∩ protect P L J W₀ k
    have h₁ : B.card ≤ M := (card_le_card inter_subset_right).trans
      (protect_size P L J W₀ hm hk hn (fun i hi => ⟨(hl i hi).1.trans sdiff_subset,(hl i hi).2⟩))
    have h₂ : M ≤ U.card := by
      have h := le_card_sdiff W₀ (P.lists i)
      rw [P.exactLists] at h
      unfold U;omega
    obtain ⟨R,hB,hR,he⟩ := exists_subsuperset_card_eq (show B ⊆ U from inter_subset_left) h₁ h₂
    let L' := Function.update L i R
    have hu (j) (hj : j ∈ J) : L' j = L j :=
      Function.update_of_ne (show j ≠ i by rintro rfl;contradiction) _ _
    refine ⟨L',?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simp only [L',Function.update_self];exact ⟨hR,he⟩
      rw [hu j hj];exact hl j hj
    · intro c
      have hs : lost P L' J W₀ c = lost P L J W₀ c := by
        exact filter_congr fun j hj => by rw [hu j hj]
      unfold lost at hs ⊢
      rw [filter_insert,hs]
      split
      next h =>
        have hn' : c ∉ protect P L J W₀ k := by
          intro hp
          exact (mem_sdiff.mp h).2 (by rw [show L' i = R from Function.update_self _ _ _]
                                       exact hB (mem_inter.mpr ⟨(mem_sdiff.mp h).1,hp⟩))
        have ht : (lost P L J W₀ c).card < k :=
          lt_of_not_ge fun h => hn' (mem_filter.mpr ⟨mem_univ _,h⟩)
        exact (card_insert_le _ _).trans ht
      next => exact hc c

end
end ListEFL.Earlier
end EarlierBalance

section EarlierRelease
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


structure Released (W : Finset P.Colour) (b j M : ℕ) : Prop where
  cost : W.card ≤ j
  small : ∀ i, L i ⊆ P.lists i
  length : ∀ i, (L i).card = M
  free : ∀ i, Disjoint (L i) W
  balanced_loss : ∀ c, (lost P L univ W c).card ≤ 2*n*j+1
  close : ∀ i, distance (P.lists i) (L i) ≤ j
  assigned : ∃ f : ↥(oversize P b) → P.Colour, Function.Injective f ∧
    ∀ i : ↥(oversize P b), f i ∈ P.lists i ∧ f i ∈ W

theorem release_card (hm : M+j = t*n) (hM : t*n ≤ 2*M)
    (hc : (oversize P b).card ≤ j) :
    ∃ L W, Released P L W b j M := by
  let K := oversize P b
  have hk : K.card ≤ j := hc
  have hh (T : Finset ↥K) : T.card ≤ (T.biUnion fun i => P.lists i).card := by
    by_cases ht : T.Nonempty
    · obtain ⟨i,hi⟩ := ht
      have hs : P.lists i ⊆ T.biUnion (fun i => P.lists i) :=
        fun c h => mem_biUnion.mpr ⟨i,hi,h⟩
      have ht' : T.card ≤ K.card := (card_le_univ T).trans_eq (Fintype.card_coe K)
      exact (show T.card ≤ (P.lists i).card by rw [P.exactLists];omega).trans (card_le_card hs)
    · simp [not_nonempty_iff_eq_empty.mp ht]
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' _).mp hh
  let W := univ.image f
  have hw : W.card ≤ j := card_image_le.trans (by rw [card_univ,Fintype.card_coe];exact hk)
  have hbound : Fintype.card P.Row*j ≤ M*(2*n*j+1) := by
    have hh : n.choose 2 ≤ n*n := by rw [Nat.choose_two_right];exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hv : Fintype.card P.Row ≤ t*n*n := P.few.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hh)
    linarith only [Nat.mul_le_mul_right j (hv.trans (Nat.mul_le_mul_right n hM)),Nat.zero_le M]
  obtain ⟨L,hL,hc'⟩ := balanced P univ W hm hw (by omega : 0 < 2*n*j+1) hbound
  have hsub (i) : L i ⊆ P.lists i := (hL i (mem_univ _)).1.trans sdiff_subset
  have he (i) : (L i).card = M := (hL i (mem_univ _)).2
  refine ⟨L,W,hw,hsub,he,?_,hc',?_,f,hf,fun i => ⟨hs i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩⟩
  · exact fun i => disjoint_left.mpr fun c h => (mem_sdiff.mp ((hL i (mem_univ _)).1 h)).2
  · intro i
    rw [distance,sdiff_eq_empty_iff_subset.mpr (hsub i),card_empty,
      card_sdiff_of_subset (hsub i),P.exactLists,he]
    omega

theorem release (hb : 2 ≤ b) (hm : M+j = t*n) (hM : t*n ≤ 2*M)
    (hc : 3*missing P.edges univ t < (j+1)*(b+1)^2) :
    ∃ L W, Released P L W b j M :=
  release_card P hm hM (Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
    ((oversize_bound P hb).trans_lt hc)))

theorem colour_type (h : 0 < t*n) : Nonempty P.Colour := by
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt P.many)
  obtain ⟨c,_⟩ := card_pos.mp (show 0 < (P.lists i).card by rw [P.exactLists];exact h)
  exact ⟨c⟩

end
end ListEFL.Earlier
end EarlierRelease

section EarlierMargins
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


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)

structure Scales (n t M a d σ b j Δ h g₀ q₀ a₀ d₀ r₀ l₀ w₀ l : ℕ) : Prop where
  multiply : 0 < t
  vertices : 0 < n
  cutoff : 2 ≤ b
  length : M+j = t*n
  deleted : 3*Δ < (j+1)*(b+1)^2
  room : t*(n-1) ≤ M
  light : a ≤ d
  small : 100*(σ*t) ≤ t*n
  near : 1000*d ≤ t*n
  greedy : t*(n-1)+d+4*(σ*t) < 2*M
  positive : 0 < h
  choices : 0 < q₀
  enough : 5*(q₀+g₀)+4*(t*n) ≤ 5*M
  mass_bound : mass σ t Δ ≤ g₀*h
  mean : 2*mass σ t Δ ≤ q₀*a₀
  variance : 8*σ*mass σ t Δ ≤ q₀*a₀^2
  local_bound : a+2*σ*t ≤ l₀
  column : t*((h+b)+2*σ) ≤ w₀
  held : d₀+w₀+l₀+r₀ ≤ l
  thin : r₀+t*a₀+t*σ < d₀
  large : 2*M*l₀+l₀*d₀ ≤ r₀*d₀

structure Savings (M t σ q r d l u e : ℕ) (z : ℝ) : Prop where
  light : Cross.Fit (M-l) M q (d+σ*t+u) r z
  spare : 2*(u+2) ≤ d
  loss : σ*t+2*u+2 ≤ e
  high : 2*(31*(σ*t)+20*e) ≤ d
  low : 31*(σ*t) ≤ 10*r

def eligible (d : ℕ) := A.filter fun x => gap P x ≤ d

structure Selected (M a d σ l q r : ℕ) : Prop where
  size : A.card ≤ σ
  ends : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)
  split : Split P A X Y L M a d
  held : ∀ x ∈ Y, l ≤ (holds P A v x B).card
  cheap : ∀ x ∈ Y, Hold.Cheap G (unheld P A v x B) L (across P R A v x) M q r
  upper : ∀ y, G.card + 2*(R y).card ≤ M

structure Change (a u σ : ℕ) : Prop where
  small : ∀ y ∉ X, 100*(R' y).card ≤ 51*(t*n)
  weight : ∀ y ∉ A, ∀ c ∉ D y, tariff P G' R' y c ≤ Stars.weight G R y c
  count : ∀ y ∉ A, a+(D y).card+σ*t ≤ u

theorem main_point (ps : Split P A X Y L M a d) (y : ↥(base A)) :
    (star P.edges (main P X b) y).card ≤ a := by
  have hy := (mem_sdiff.mp y.2).2
  have hx : y.val ∉ X := fun h => hy (ps.sub h)
  have hs : star P.edges (main P X b) y ⊆
      ((star P.edges univ y).filter fun i => 2 < (P.edges i).card) := by
    intro i hi
    obtain ⟨hj,hx'⟩ := mem_star.mp hi
    exact mem_filter.mpr ⟨mem_star.mpr ⟨mem_univ _,hx'⟩,
      ((mem_filter.mp hj).2.2).resolve_right (fun h => hx (h hx'))⟩
  have hb : (star P.edges (main P X b) y).card ≤ height P y := card_le_card hs
  have := (scarcity P y).1.trans (ps.outer y hy)
  omega

end
end ListEFL.Earlier
end EarlierMargins

section EarlierApply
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


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)

variable (sc : Scales n t M a d σ b j Δ h g₀ q₀ a₀ d₀ r₀ l₀ w₀ l)
  (sv : Savings M t σ q r d l u e z)
  (sd : Selected P A X Y L v B G R M a d σ l q r)
  (ch : Change P A X G R D G' R' a u σ)

include sc sd ch in
theorem budget (hm : missing P.edges univ t ≤ Δ) :
    Budget P A X Y L v B R' M b h g₀ q₀ a₀ d₀ r₀ l₀ w₀ := by
  have hx : X.card ≤ σ := (card_le_card sd.split.sub).trans sd.size
  have hy : Y.card ≤ σ := (card_le_card sd.split.light).trans hx
  have hmass : mass σ t (missing P.edges univ t) ≤ mass σ t Δ :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _
  have h₁ := (main_size P X (b := b) hx).trans hmass
  have h₂ := (main_squares P X (b := b) hx).trans hmass
  refine ⟨ch.small,sc.positive,h₁.trans sc.mass_bound,sc.enough,sc.choices,
    fun _ _ i _ => sd.split.length i,?_,(Nat.mul_le_mul_left _ h₁).trans sc.mean,
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hy) h₂).trans sc.variance,?_,?_,
    fun x h => sc.held.trans (sd.held x h),?_,sc.large⟩
  · intro x _ y
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (receiver_bound P A x _ (sd.ends x) y)
  · intro y
    exact (Nat.add_le_add (main_point P A X Y L sd.split y)
      (Nat.mul_le_mul_right t (Nat.mul_le_mul_left _ hy))).trans sc.local_bound
  · exact (Nat.mul_le_mul_left t (Nat.add_le_add_left (Nat.mul_le_mul_left _ hy) _)).trans sc.column
  · exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left t hy) _) sc.thin

include sd sv ch in
theorem costs : Costs P A X Y L v B G R D (tariff P G' R') M a d u e l q r z := by
  have hx := Nat.mul_le_mul_right t ((card_le_card sd.split.sub).trans sd.size)
  have ha := Nat.mul_le_mul_right t sd.size
  refine ⟨sd.ends,sd.cheap,sd.held,fun _ _ => sd.upper _,Stars.weight_small G' R',ch.weight,
    fun y hy => (Nat.add_le_add_left hx _).trans (ch.count y hy),
    shrink_fit sv.light (le_refl _) (by omega),sv.spare,?_⟩
  have := sv.loss
  omega

include sc sd sv ch in
theorem apply_scales (hm : missing P.edges univ t ≤ Δ) :
    ∃ g, Paid P A X Y L g G' R' b h r := by
  let := colour_type P (Nat.mul_pos sc.multiply sc.vertices)
  have hh := budget P A X Y L v B G R D G' R' sc sd ch hm
  have hc := costs P A X Y L v B G R D G' R' sv sd ch
  have ha := Nat.mul_le_mul_right t sd.size
  exact finish P A X Y L v B G R D G' R' sd.split hh hc
    (by have := sv.high; omega) (by have := sv.low; omega)

end
end ListEFL.Earlier
end EarlierApply

section EarlierSelect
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


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)

variable (sc : Scales n t M a d σ b j Δ h g₀ q₀ a₀ d₀ r₀ l₀ w₀ l)
  (sv : Savings M t σ q r d l u e z)
  (sd : Selected P A X Y L v B G R M a d σ l q r)
  (ch : Change P A X G R D G' R' a u σ)

variable (H : Finset (Fin n)) {e₁ : ℕ}
  (mr : Reference.Margins n t M g₁ σ a j p s o m β d e₁ q r ε η)

include sc in
theorem to_split (ha : A.card ≤ σ) (ho : ∀ x ∉ A, t*(n-1) ≤ (P.graphStar x).card+a)
    (hs : H ⊆ eligible P A d) (hl : ∀ i, (L i).card = M) :
    Split P A (A \ H) (eligible P A d \ H) L M a d := by
  have hh := Nat.mul_le_mul_right t ha
  refine ⟨sdiff_subset,sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _),
    fun x hx => by unfold gap; have := ho x hx;omega,sc.light,?_,?_,?_,sc.room,hl,
    (Nat.mul_le_mul_left 100 hh).trans sc.small,sc.near,by have := sc.greedy; omega⟩
  · intro x hx
    obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
    have hm : x ∈ H := by
      by_contra h
      exact hn (mem_sdiff.mpr ⟨ha,h⟩)
    exact (mem_filter.mp (hs hm)).2
  · intro x hx; exact (mem_filter.mp (mem_sdiff.mp hx).1).2
  · intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨ha,hh⟩ := mem_sdiff.mp hx
    exact lt_of_not_ge fun h => hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,h⟩,hh⟩)

def Ready (M a d σ l q r b j p s o m : ℕ) (ε : ℝ) :=
  H ⊆ eligible P A d ∧ (G.card:ℝ) ≤ (1-ε)*(t*n:ℕ) ∧
    Released P L W₀ b j M ∧ Prepared P G U L A W₀ M a j p s o m ∧
    Updated P G U L A W₀ H R M a j p o m σ q r ∧
    Selected P A (A \ H) (eligible P A d \ H) L v B G R M a d σ l q r

include sc mr in
theorem prepare (hm : P.Mixed ε η) (hΔ : missing P.edges univ t ≤ Δ)
    (hβ : 16*β+σ ≤ n) (hl : l+(t+d) ≤ β*t) :
    ∃ A L v B G R U W₀ H, Ready P A L v B G R U W₀ H M a d σ l q r b j p s o m ε := by
  obtain ⟨L,W₀,hw⟩ := release P sc.cutoff sc.length (by have := sc.enough;omega)
    ((Nat.mul_le_mul_left 3 hΔ).trans_lt sc.deleted)
  obtain ⟨A,ha,ho,v,hv,hrest⟩ := Reference.from_mixed P hm mr
  obtain ⟨G,U,hG,hprep,hstart⟩ := hrest W₀ L hw.cost hw.close hw.length hw.free
  have hcard : (univ : Finset ↥(base A)).card = (base A).card := by
    rw [card_univ,Fintype.card_coe]
  have hA := base_card A
  have hs := mr.small
  have ht (x) (hx : x ∈ eligible P A d) : t*(n-1) ≤ (P.graphStar x).card+d := by
    have := (mem_filter.mp hx).2
    unfold gap at this; omega
  obtain ⟨B,_,_,H,hH,R,hup,hheld,hcheap⟩ := hstart (eligible P A d)
    (filter_subset _ _) ht univ (by omega) (by omega)
  refine ⟨A,L,v,B,G,R,U,W₀,H,hH,hG,hw,hprep,hup,ha,hv,
    to_split P A L sc H ha ho hH hw.length,?_,hcheap,hup.upper⟩
  intro x hx
  have := hheld x (mem_sdiff.mp hx).1
  omega

include sc sv mr in
theorem paid_of_mixed (hm : P.Mixed ε η) (hΔ : missing P.edges univ t ≤ Δ)
    (hβ : 16*β+σ ≤ n) (hl : l+(t+d) ≤ β*t) :
    ∃ A L v B G R U W₀ H, Ready P A L v B G R U W₀ H M a d σ l q r b j p s o m ε ∧
      ∀ D G' R', Change P A (A \ H) G R D G' R' a u σ →
      ∃ g, Paid P A (A \ H) (eligible P A d \ H) L g G' R' b h r := by
  obtain ⟨A,L,v,B,G,R,U,W₀,H,hready⟩ := prepare P sc mr hm hΔ hβ hl
  refine ⟨A,L,v,B,G,R,U,W₀,H,hready,?_⟩
  intro D G' R' hch
  exact apply_scales P A _ _ L v B G R D G' R' sc sv hready.2.2.2.2.2 hch hΔ

end
end ListEFL.Earlier
end EarlierSelect

section EarlierTail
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


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)

variable (sc : Scales n t M a d σ b j Δ h g₀ q₀ a₀ d₀ r₀ l₀ w₀ l)
  (sv : Savings M t σ q r d l u e z)
  (sd : Selected P A X Y L v B G R M a d σ l q r)
  (ch : Change P A X G R D G' R' a u σ)

variable (H : Finset (Fin n)) {e₁ : ℕ}
  (mr : Reference.Margins n t M g₁ σ a j p s o m β d e₁ q r ε η)

def view (i : ↥(remaining P X)) := univ.filter fun x : ↥Xᶜ => x.val ∈ P.edges i

def lists (i : ↥(remaining P X)) := L i

def past (b : ℕ) (x : ↥Xᶜ) := used P (doneRows P A X b) g x

theorem view_lift {x : Fin n} (i : ↥(remaining P X)) (hx : x ∈ P.edges i) : x ∈ Xᶜ :=
  mem_compl.mpr fun h => disjoint_left.mp (mem_filter.mp i.2).2 hx h

theorem view_mem (i : ↥(remaining P X)) (x : ↥Xᶜ) : x ∈ view P X i ↔ x.val ∈ P.edges i :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem view_meet (i j : ↥(remaining P X)) (h : (P.edges i ∩ P.edges j).Nonempty) :
    (view P X i ∩ view P X j).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨hi,hj⟩ := mem_inter.mp hx
  exact ⟨⟨x,view_lift P X i hi⟩,mem_inter.mpr
    ⟨(view_mem P X _ _).mpr hi,(view_mem P X _ _).mpr hj⟩⟩

theorem restore (ha : X ⊆ A) (hb : 2 ≤ b) (hw : Released P L W₀ b j M)
    (hv : Valid P L (doneRows P A X b) g)
    (p : ↥(remaining P X) → P.Colour)
    (hp : ∀ i, p i ∈ lists P X L i ∧ ∀ x ∈ view P X i, p i ∉ past P A X g b x)
    (hj : ∀ i j, i ≠ j → (view P X i ∩ view P X j).Nonempty → p i ≠ p j) :
    P.Solved := by
  obtain ⟨f,hf,hf'⟩ := hw.assigned
  let hfront (i : P.Row) (_ : i ∉ remaining P X) :=
    if hi : i ∈ oversize P b then f ⟨i,hi⟩ else g i
  have hdone (i) (hi : i ∉ remaining P X) (hn : i ∉ oversize P b) :
      i ∈ doneRows P A X b :=
    (done_iff P A X ha hb).mpr ⟨by simpa [oversize] using hn,hi⟩
  have hd (i) (hi : i ∉ remaining P X) (hn : i ∉ oversize P b) :
      g i ∉ W₀ := disjoint_left.mp (hw.free i) (hv.listed i (hdone i hi hn))
  let U := fun i : ↥(remaining P X) => lists P X L i \ (view P X i).biUnion (past P A X g b)
  refine P.extend_plain (remaining P X) hfront ?_ ?_ (L := U) (view_meet P X)
    (fun i => sdiff_subset.trans (hw.small i)) ?_ p ?_ hj
  · intro i hi
    unfold hfront
    split
    next hn => exact (hf' ⟨i,hn⟩).1
    next hn => exact hw.small i (hv.listed _ (hdone i hi hn))
  · intro i hi k hk hn hs
    unfold hfront
    split <;> split
    next h₁ h₂ => exact fun he => hn (congrArg Subtype.val (hf he))
    next h₁ h₂ => exact fun he => hd k hk h₂ (he ▸ (hf' ⟨i,h₁⟩).2)
    next h₁ h₂ => exact fun he => hd i hi h₁ (he.symm ▸ (hf' ⟨k,h₂⟩).2)
    next h₁ h₂ => exact hv.proper _ (hdone i hi h₁) _ (hdone k hk h₂) hn hs
  · rintro i k hk ⟨x,hx⟩ hc
    obtain ⟨hi,hy⟩ := mem_inter.mp hx
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hc
    by_cases hn : k ∈ oversize P b
    · rw [show hfront k hk = f ⟨k,hn⟩ from dite_eq_left hn] at hl
      exact disjoint_left.mp (hw.free i) hl (hf' ⟨k,hn⟩).2
    · rw [show hfront k hk = g k from dite_eq_right hn] at hu
      exact hu (mem_biUnion.mpr ⟨⟨x,view_lift P X i hi⟩,(view_mem P X _ _).mpr hi,
        mem_image.mpr ⟨k,mem_star.mpr ⟨hdone k hk hn,hy⟩,rfl⟩⟩)
  · intro i
    refine mem_sdiff.mpr ⟨(hp i).1,fun h => ?_⟩
    obtain ⟨x,hx,hu⟩ := mem_biUnion.mp h
    exact (hp i).2 x hx hu

end
end ListEFL.Earlier
end EarlierTail

section FromCharges
namespace ListEFL.Mass
open Finset Reserve Orientation Parity Demands Matching Extras
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (T : V → Finset C) (Q : Finset C) (R : C → Finset I)
  {t N d k F b l h q m n g U j : ℕ}

/-- From the charge and local estimates at the end of Section 10.3.
The proof assigns the retired colours, adjusts parity, counts and
selects outside colours, serves the private additions, and restores
the full assignment. All multiplicities have the same thresholds. -/
theorem finish (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q n t k F b l h : ℕ), 0 < q → Sampling.threshold q ≤ n →
    0 < t → 2 ≤ n → 8 ≤ t*n → Q*F ≤ t*n →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C]
      (H : I → Finset V) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
      (Y : I → Finset C), Starting H P A L e Y t n (t*n) d k F b l h q →
      ∃ f : I → C, (∀ i, f i ∈ Y i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  classical
  obtain ⟨Q,hQ,hfin⟩ := Deficit.finish d hd
  refine ⟨Q,hQ,?_⟩
  intro q n t k F b l h hq hn ht hn' hN hF I V B C _ _ _ _ _ _ _ H P A L e Y s
  let O := Trim.outside H s.ref s.raw e
  obtain ⟨R,hr⟩ := Matching.collect H (occurrences O) s.prev s.retiredNames (price s.ref (t*n) s.g)
    s.pairs s.cap (Nat.le_of_mul_le_mul_left s.order ht) hn' ht s.margins
    s.retiredNames (Subset.refl _)
  obtain ⟨X⟩ := after H P A L e R Y ht s hr
  obtain ⟨D,m,h₀,h₁⟩ := prepare _ P A _ e X
  obtain ⟨Z,hZ,hm,hs⟩ := candidates _ (enlarged P A) _ e X.pairs X.cap h₁
  obtain ⟨p,hp,hp'⟩ := hfin q n t (t*n) k F b l h m hq hn ht rfl hN hF
    _ V B C ↥(choices Z) _ D P A _ e (fun x => x.val.1) (fun x => x.val.2)
    h₀ hs (fun x => hZ _ (mem_filter.mp x.property).2) hm
  exact restore H s.ref L O s.prev s.retiredNames R hr Y s.earlier s.valid p hp hp'

end ListEFL.Mass
end FromCharges

section ChargeStage
namespace ListEFL

namespace Instance
open Finset
variable {n t : ℕ} (J : Instance n t)

/-- Data before the matching assignments in Section 10.4. -/
structure ChargeStage (d Q : ℕ) where
  F : Front J
  k : ℕ
  error : ℕ
  small : Q*error ≤ t*n
  q : ℕ
  big : 0 < q
  growth : Sampling.threshold q ≤ n
  size : 8 ≤ t*n
  b : ℕ
  l : ℕ
  h : ℕ
  order : 2 ≤ n
  working : ↥F.S → Finset J.Colour
  P : F.V → Finset J.Colour
  A : F.V → Finset J.Colour
  L : ↥F.S → Finset J.Colour
  sub : ∀ i, L i ⊆ J.lists i.val
  avoid : ∀ i : ↥F.S, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty → F.g j hj ∉ L i
  data : Mass.Starting F.H P A working F.e L t n (t*n) d k error b l h q

theorem charge_stage (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (n t : ℕ) (J : Instance n t), 0 < t → ChargeStage J d Q → J.Solved := by
  classical
  obtain ⟨Q,hq,h⟩ := Mass.finish d hd
  refine ⟨Q,hq,?_⟩
  intro n t J ht X
  obtain ⟨p,hp,hp'⟩ := h X.q n t X.k X.error X.b X.l X.h X.big X.growth
    ht X.order X.size X.small _ _ _ _ _ _ _ _ _ _ X.data
  exact J.extend_plain X.F.S X.F.g X.F.listed X.F.proper X.F.meet X.sub X.avoid p hp hp'

end Instance

/-- The earlier colouring and quantitative estimates prior to the
matching assignments. These must still be deduced from the hypotheses
of the mixed branch of Theorem 5.1. -/
def MixedCharges : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    ∀ ε : ℝ, 0 < ε → (∀ j, (P j).Mixed ε (tolerance j)) →
    ∃ d : ℕ, 0 < d ∧ ∀ Q : ℕ, 0 < Q → ∃ j, Nonempty ((P j).ChargeStage d Q)

theorem mixed_of_charges (h : MixedCharges) : MixedCompletion := by
  intro m b P hn ε he hm
  obtain ⟨d,hd,hp⟩ := h m b P hn ε he hm
  obtain ⟨Q,hq,hQ⟩ := Instance.charge_stage d hd
  obtain ⟨j,⟨X⟩⟩ := hp Q hq
  exact ⟨j,hQ _ _ _ (hn j).2 X⟩

theorem of_charges (hD : Scale.Designs) (hC : CommonPreparation)
    (hM : MixedCharges) (hF : FractionalCompletion) : BoundedCodegree :=
  bounded_iff_completions.mpr
    ⟨common_of_preparation hD hC,mixed_of_charges hM,hF⟩

end ListEFL
end ChargeStage

section WorkingLists
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}

def avail (i : I) := L i \ (H i).biUnion T
def lists (i : I) := avail H L T i \ Q
def palette (v : V) := P v \ (T v ∪ Q)
def removed (i : I) := Q ∪ (H i).biUnion T

omit [Fintype I] [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq V] in
theorem order_of_deletion (i : I) : lists H L T Q i = (L i \ Q) \ (H i).biUnion T := by
  ext
  simp only [lists,avail,mem_sdiff]
  tauto

omit [Fintype V] [Fintype C] [DecidableEq V] in
theorem palettes : enlarged (palette P T Q) (palette A T Q) = palette (enlarged P A) T Q := by
  funext v
  ext
  simp only [enlarged,palette,mem_union,mem_sdiff]
  tauto

omit [Fintype V] [Fintype C] [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem removed_bound (hp : ∀ i, (H i).card = 2) (hv : ∀ v, (T v).card ≤ w)
    (i : I) : (removed H T Q i).card ≤ Q.card + 2*w := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans ?_) _)
  have hh := sum_le_sum (s := H i) fun v _ => hv v
  rwa [sum_const,Nat.nsmul_eq_mul,hp] at hh

omit [Fintype V] [Fintype C] [Fintype I] [DecidableEq I] [DecidableEq V] in
theorem length (hp : ∀ i, (H i).card = 2) (hv : ∀ v, (T v).card ≤ w)
    (hl : ∀ i, N + Q.card + 2*w ≤ (L i).card + F) (i : I) :
    N ≤ (lists H L T Q i).card + F := by
  have he : lists H L T Q i = L i \ removed H T Q i := by
    ext; simp only [lists,avail,removed,mem_sdiff,mem_union]; tauto
  have := removed_bound H T Q hp hv i
  have := le_card_sdiff (removed H T Q i) (L i)
  have := hl i
  rw [he]
  omega

omit [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq B] in
theorem stars (hp : ∀ i, (H i).card = 2) (hv : ∀ v, (T v).card ≤ w)
    (hd : ∀ v, deg H v ≤ N)
    (hs : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (Trim.template H P e i \ L i).card) +
      (Q.card+2*w)*N ≤ F*N) (v : V) :
    (∑ i ∈ univ.filter (fun i => v ∈ H i),
      (Trim.template H (palette P T Q) e i \ lists H L T Q i).card) ≤ F*N := by
  have hh (i) : Trim.template H (palette P T Q) e i \ lists H L T Q i ⊆
      (Trim.template H P e i \ L i) ∪ removed H T Q i := by
    intro c hc
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hc
    by_cases hr : c ∈ removed H T Q i
    · exact mem_union_right _ hr
    refine mem_union_left _ (mem_sdiff.mpr ⟨?_,fun hl => hn (mem_sdiff.mpr ⟨mem_sdiff.mpr
      ⟨hl,fun h => hr (mem_union_right _ h)⟩,fun h => hr (mem_union_left _ h)⟩)⟩)
    rcases mem_union.mp hm with h|h
    · exact mem_union_left _ h
    obtain ⟨u,hu,hc⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,(mem_sdiff.mp hc).1⟩)
  have hsum := sum_le_sum (s := univ.filter fun i => v ∈ H i) fun i _ =>
    (card_le_card (hh i)).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (removed_bound H T Q hp hv i) _))
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm _ (Q.card+2*w)] at hsum
  exact hsum.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd v)) _).trans (hs v))

end ListEFL.Working
end WorkingLists

section WorkingSupply
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}

omit [Fintype C] [DecidableEq B] [Fintype B] in
theorem names (hd : ∀ v, deg H v ≤ N) (hQ : ∀ x, e x ∉ Q)
    (hm : ∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) +
      t*(2*(column T (e x)).card)*N ≤ F*N) (x : B) :
    t*(2*(univ.filter fun i => e x ∉ lists H L T Q i).card) ≤ F*N := by
  let K := (column T (e x)).biUnion fun v => univ.filter fun i => v ∈ H i
  have hk : K.card ≤ (column T (e x)).card*N := by
    refine card_biUnion_le.trans ?_
    have hh := sum_le_sum (s := column T (e x)) fun v _ => hd v
    rw [sum_const,Nat.nsmul_eq_mul] at hh
    exact hh
  have hs : univ.filter (fun i => e x ∉ lists H L T Q i) ⊆
      (univ.filter fun i => e x ∉ L i) ∪ K := by
    intro i hi
    by_cases hl : e x ∈ L i
    · have h : e x ∈ (H i).biUnion T := by
        by_contra hn
        exact (mem_filter.mp hi).2 (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hl,hn⟩,hQ x⟩)
      obtain ⟨v,hv,hT⟩ := mem_biUnion.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_column.mpr hT,mem_filter.mpr ⟨mem_univ _,hv⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hl⟩)
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hk _))
  linarith only [hm x,Nat.mul_le_mul_left t hh]

omit [Fintype C] in
theorem incidence (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (v : V) (c : C) (hc : c ∉ T v) (hq : c ∉ Q) :
    (Immediate.listed H L v c).card ≤
      (Immediate.listed H (lists H L T Q) v c).card + t*(column T c).card := by
  have hs : Immediate.listed H L v c ⊆ Immediate.listed H (lists H L T Q) v c ∪
      Immediate.fan H v (column T c) := by
    intro i hi
    obtain ⟨hv,hl⟩ := (mem_filter.mp hi).2
    by_cases hm : c ∈ (H i).biUnion T
    · obtain ⟨u,hu,hc'⟩ := mem_biUnion.mp hm
      exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_column.mpr hc',mem_filter.mpr
        ⟨mem_univ _,fun h => hc (h.symm ▸ hc'),hv,hu⟩⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv,mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨hl,hm⟩,hq⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (Immediate.fan_bound H ht v _) _))

omit [Fintype C] [DecidableEq B] in
theorem additions (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (v : V) (c : C) (hc : c ∈ palette A T Q v) :
    (Immediate.listed H (Trim.outside H P L e) v c).card ≤
      (Immediate.listed H (eligible H (palette P T Q) (palette A T Q) (lists H L T Q) e) v c).card +
      t*(column (palette A T Q) c).card + t*(column T c).card := by
  obtain ⟨_,hn⟩ := mem_sdiff.mp hc
  let W := lists H (Trim.outside H P L e) T Q
  have h₁ := incidence H (Trim.outside H P L e) T Q ht v c (fun h => hn (mem_union_left _ h))
    (fun h => hn (mem_union_right _ h))
  have hs : Immediate.listed H W v c ⊆
      Immediate.listed H (eligible H (palette P T Q) (palette A T Q) (lists H L T Q) e) v c ∪
        Immediate.fan H v (column (palette A T Q) c) := by
    intro i hi
    obtain ⟨hv,hl⟩ := (mem_filter.mp hi).2
    obtain ⟨hl,hq⟩ := mem_sdiff.mp hl
    obtain ⟨hl,ht'⟩ := mem_sdiff.mp hl
    obtain ⟨hl,ho⟩ := mem_sdiff.mp hl
    by_cases h : i ∈ Immediate.fan H v (column (palette A T Q) c)
    · exact mem_union_right _ h
    have hh (u) (hu : u ∈ H i) (hc' : c ∈ palette A T Q u) : u = v := by
      by_contra hne
      exact h (mem_biUnion.mpr ⟨u,mem_column.mpr hc',mem_filter.mpr ⟨mem_univ _,Ne.symm hne,hv,hu⟩⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hl,ht'⟩,hq⟩,?_⟩,
      fun x hx y hy hx' hy' => (hh x hx hx').trans (hh y hy hy').symm⟩⟩)
    intro hh'
    apply ho
    rcases mem_union.mp hh' with ha|ha
    · exact mem_union_left _ ha
    obtain ⟨u,hu,hc'⟩ := mem_biUnion.mp ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,(mem_sdiff.mp hc').1⟩)
  exact h₁.trans (Nat.add_le_add_right ((card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (Immediate.fan_bound H ht v _) _))) _)

end ListEFL.Working
end WorkingSupply

section LowSupport
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}

def low (y : ℕ) (v : V) := univ.filter fun x => (Immediate.listed H L v (e x)).card < y
def errors (v : V) :=
  ∑ i ∈ univ.filter (fun i => v ∈ H i), (Trim.template H P e i \ L i).card

omit [Fintype V] [Fintype C] [DecidableEq I] [DecidableEq B] in
theorem low_cost (hd : ∀ v, N+2*y ≤ 2*deg H v) (v : V) (x : B) (hx : x ∈ low H L e y v) :
    N ≤ 2*Immediate.misses H L v (e x) := by
  have hh := (mem_filter.mp hx).2
  have := Extras.split H L v (e x)
  have := hd v
  omega

omit [Fintype V] [Fintype C] [DecidableEq I] in
theorem incident_cost (v : V) : (∑ x, Immediate.misses H L v (e x)) ≤ errors H P L e v := by
  let W (i) := univ.filter fun x => e x ∈ L i
  have he (x) : Immediate.misses H L v (e x) = Immediate.misses H W v x := by
    simp [Immediate.misses,W]
  simp_rw [he]
  rw [Immediate.star]
  refine sum_le_sum fun i _ => ?_
  refine card_le_card_of_injOn e ?_ e.injective.injOn
  intro x hx
  have hn : e x ∉ L i := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩),hn⟩

omit [Fintype V] [Fintype C] [DecidableEq I] in
theorem low_vertex (hd : ∀ v, N+2*y ≤ 2*deg H v) (hn : 0 < N)
    (hs : ∀ v, 2*errors H P L e v ≤ N*r) (v : V) :
    (low H L e y v).card ≤ r := by
  have h := sum_le_sum fun x hx => low_cost H L e hd v x hx
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,← mul_sum] at h
  exact Nat.le_of_mul_le_mul_left (h.trans ((Nat.mul_le_mul_left _ ((sum_le_sum_of_subset
    (subset_univ _)).trans (incident_cost H P L e v))).trans (hs v))) hn

omit [Fintype C] [DecidableEq I] in
theorem low_name (hp : ∀ i, (H i).card = 2) (hd : ∀ v, N+2*y ≤ 2*deg H v) (hn : 0 < N)
    (hm : ∀ x, 4*t*(univ.filter fun i => e x ∉ L i).card ≤ N*w) (x : B) :
    t*(column (low H L e y) x).card ≤ w := by
  have h := sum_le_sum (s := column (low H L e y) x) fun v hv =>
    low_cost H L e hd v x (mem_column.mp hv)
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at h
  have hh := h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))
  rw [Immediate.colour H L hp] at hh
  apply Nat.le_of_mul_le_mul_left _ hn
  linarith only [Nat.mul_le_mul_left t hh,hm x]

omit [Fintype C] in
theorem col_loss (x : B) :
    (Parity.column (active e Z T) x)ᶜ.card ≤
      (Parity.column T (e x)).card + (Parity.column Z x).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro u hu
  simp [Parity.column,active,taken] at hu ⊢
  exact or_iff_not_imp_left.mpr hu

omit [Fintype V] [Fintype C] [DecidableEq V] in
theorem vertex (v : V) : Fintype.card B ≤ (active e Z T v).card + (T v).card + (Z v).card := by
  have ht : (taken e T v).card ≤ (T v).card := by
    exact card_le_card_of_injOn e (fun x hx => (mem_filter.mp hx).2) e.injective.injOn
  have h₁ := le_card_sdiff (taken e T v ∪ Z v) (univ : Finset B)
  rw [card_univ] at h₁
  have := card_union_le (taken e T v) (Z v)
  unfold active
  omega

end ListEFL.Working
end LowSupport

section WorkingAdditions
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}

def extraMass (v : V) := ∑ i ∈ univ.filter (fun i => v ∈ H i), (Trim.outside H P L e i).card

def extra (u : V) := univ.filter fun c => c ∉ Q ∧
  a u < (Immediate.listed H (Trim.outside H P L e) u c).card

omit [Fintype V] [DecidableEq I] [DecidableEq B] in
theorem count (u : V) :
    (a u+1)*(extra H P L e Q a u).card ≤ extraMass H P L e u := by
  let O := Trim.outside H P L e
  have h := sum_le_sum (s := extra H P L e Q a u) fun c hc =>
    show a u + 1 ≤ (Immediate.listed H O u c).card from (mem_filter.mp hc).2.2
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h
  apply h.trans
  unfold extraMass
  rw [sum_cards_by_columns (univ.filter fun i => u ∈ H i) (Trim.outside H P L e) univ (fun _ _ => subset_univ _)]
  simp only [Immediate.listed,filter_filter]
  unfold O
  exact sum_le_sum_of_subset (subset_univ _)

omit [Fintype V] [DecidableEq I] [DecidableEq B] in
theorem not_owned (u) (c) (hc : c ∈ extra H P L e Q a u) :
    c ∉ P u ∧ ∀ x, c ≠ e x := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt (mem_filter.mp hc).2.2)
  obtain ⟨hu,ho⟩ := (mem_filter.mp hi).2
  have h := (mem_sdiff.mp ho).2
  exact ⟨fun hp => h (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hp⟩)),
    fun x he => h (mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,he.symm⟩))⟩

omit [Fintype V] [DecidableEq I] [DecidableEq B] in
theorem classified (u : V) (c : C) (hc : c ∉ Q) :
    (Immediate.listed H (Trim.outside H (enlarged P (extra H P L e Q a)) L e) u c).card ≤ a u := by
  by_cases h : (Immediate.listed H (Trim.outside H P L e) u c).card ≤ a u
  · refine le_trans (card_le_card ?_) h
    intro i hi
    obtain ⟨hu,ho⟩ := (mem_filter.mp hi).2
    obtain ⟨hl,hn⟩ := mem_sdiff.mp ho
    refine mem_filter.mpr ⟨mem_univ _,hu,mem_sdiff.mpr ⟨hl,fun he => hn ?_⟩⟩
    rcases mem_union.mp he with hh|hh
    · exact mem_union_left _ hh
    obtain ⟨v,hv,hc'⟩ := mem_biUnion.mp hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_union_left _ hc'⟩)
  have hx : c ∈ extra H P L e Q a u := mem_filter.mpr ⟨mem_univ _,hc,lt_of_not_ge h⟩
  apply le_trans _ (Nat.zero_le _)
  apply Nat.le_zero.mpr
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨hu,ho⟩ := (mem_filter.mp hi).2
  exact (mem_sdiff.mp ho).2 (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_union_right _ hx⟩))

omit [Fintype C] [DecidableEq V] in
theorem palette_owners (c : C) : (column (palette P T Q) c).card ≤ (column P c).card :=
  card_le_card fun u hv => mem_column.mpr (mem_sdiff.mp
    (show c ∈ palette P T Q u from mem_column.mp hv)).1

omit [Fintype C] [Fintype V] [DecidableEq V] in
theorem palette_size (v : V) : (P v).card ≤ (palette P T Q v).card+(T v).card+Q.card := by
  have := card_union_le (T v) Q
  have := le_card_sdiff (T v ∪ Q) (P v)
  unfold palette
  omega

end ListEFL.Working
end WorkingAdditions

section SupportBounds
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}

omit [Fintype C] in
theorem required (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hr : ∀ c, t*(column T c).card ≤ r) (hq : ∀ x, e x ∉ Q)
    (hy : N+d*(Q.card+r) ≤ d*y)
    (hs : ∀ v, ∀ c ∈ P v, y ≤ (Immediate.listed H L v c).card)
    (v : V) (c : C)
    (hc : c ∈ Trim.target (active e (low H L e y) T) (palette P T Q) e v) :
    N + d*Q.card ≤ d*(Immediate.listed H (lists H L T Q) v c).card := by
  have h : c ∉ T v ∧ c ∉ Q ∧ y ≤ (Immediate.listed H L v c).card := by
    rcases mem_union.mp hc with h|h
    · obtain ⟨hP,hn⟩ := mem_sdiff.mp h
      exact ⟨fun hx => hn (mem_union_left _ hx),fun hx => hn (mem_union_right _ hx),hs v c hP⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    have hn := (mem_sdiff.mp hx).2
    exact ⟨fun h => hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)),hq x,
      not_lt.mp fun h => hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  have hh := (incidence H L T Q ht v c h.1 h.2.1).trans (Nat.add_le_add_left (hr c) _)
  have := hy.trans (Nat.mul_le_mul_left d (h.2.2.trans hh))
  rw [Nat.mul_add,Nat.mul_add] at this
  omega

omit [DecidableEq B] in
theorem extra_supply (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hr : ∀ c, t*(column T c).card ≤ r) (hh : ∀ c, (column (extra H P L e Q a) c).card ≤ h)
    (v : V) (c : C) (hc : c ∈ palette (extra H P L e Q a) T Q v) :
    a v < (Immediate.listed H
      (eligible H (palette P T Q) (palette (extra H P L e Q a) T Q) (lists H L T Q) e) v c).card +
      t*h+r := by
  have he := additions H P (extra H P L e Q a) L e T Q ht v c hc
  have h₁ := Nat.mul_le_mul_left t ((palette_owners (extra H P L e Q a) T Q c).trans (hh c))
  have h₂ : c ∈ extra H P L e Q a v := (mem_sdiff.mp hc).1
  exact (mem_filter.mp h₂).2.2.trans_le (he.trans
    (Nat.add_le_add (Nat.add_le_add_left h₁ _) (hr c)))

omit [Fintype C] in
theorem active_limits {z : ℕ} (hr : ∀ c, t*(column T c).card ≤ r)
    (hz : ∀ x, t*(column Z x).card ≤ z)
    (hb : Fintype.card B+r+z ≤ t*Fintype.card V) (hF : r+z+t ≤ F)
    (x : B) : Fintype.card B ≤ t*(column (active e Z T) x).card ∧
    t*((column (active e Z T) x)ᶜ.card+1) ≤ F := by
  have he := Nat.mul_le_mul_left t (col_loss e Z T x)
  rw [Nat.mul_add] at he
  have h₀ := congrArg (fun b => t*b) (card_add_card_compl (column (active e Z T) x))
  rw [Nat.mul_add] at h₀
  have := hr (e x)
  have := hz x
  rw [Nat.mul_add,Nat.mul_one]
  constructor <;> omega

omit [Fintype C] [DecidableEq I] in
theorem low_limits {z : ℕ} (hp : ∀ i, (H i).card = 2)
    (hd : ∀ v, N+2*(y+z+Q.card) ≤ 2*deg H v) (hn : 0 < N)
    (hm : ∀ x, 4*t*(univ.filter fun i => e x ∉ L i).card ≤ N*z)
    (u : V) (x : B) (hx : x ∈ low H L e y u) :
    N + 2*((Immediate.listed H L u (e x)).card + t*(column (low H L e y) x).card +
      Q.card) ≤ 2*deg H u := by
  have hh := low_name H L e hp (y := y) (fun v => by have := hd v; omega) hn hm x
  have := (mem_filter.mp hx).2
  have := hd u
  omega

end ListEFL.Working
end SupportBounds

section WorkingBounds
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}

def reference := enlarged P (extra H P L e Q a)

/-- Data about the original working lists before earlier colours and
retired names are removed. The prior assignment contributes only the
set T of colours used at each vertex. -/
structure Bounds (t n N d k F b l h q : ℕ) where
  scale : V → ℕ
  pos : V → ℕ
  neg : V → ℕ
  M : ℕ
  U : ℕ
  j : ℕ
  g : ℕ
  slack : ℕ
  missing : ℕ
  w : ℕ
  r : ℕ
  y : ℕ
  z : ℕ
  u : ℕ
  pairs : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  order : t*Fintype.card V ≤ N
  order' : N ≤ t*Fintype.card V+F
  high : U ≤ N
  lowOrder : 3*N ≤ 4*U
  maxDegree : ∀ v, deg H v ≤ U
  minDegree : ∀ v, t*(Fintype.card V-1)+Q.card ≤ deg H v+F
  room : ∀ v, N+2*(y+z+Q.card) ≤ 2*deg H v
  size : Fintype.card B+2*k ≤ N
  size' : N ≤ Fintype.card B+2*k+F
  gap : N ≤ d*k
  reserve : (∑ v, pos v)+(N-U)*n ≤ 2*g
  previous : ∀ v, (T v).card ≤ w
  frequency : ∀ c, t*(column T c).card ≤ r
  commonRoom : Fintype.card B+r+z ≤ t*Fintype.card V
  commonName : r+z+t ≤ F
  commonStar : w+u+t ≤ F
  minimum : ∀ i, M ≤ (L i).card
  length : N+Q.card+2*w ≤ M+F
  owners : ∀ c, t*(column P c).card + t*h ≤ F
  sizes : ∀ v, k+w+Q.card ≤ (P v).card+F ∧ (P v).card+scale v ≤ k+F
  disjoint : ∀ v c, e c ∉ P v
  privateSupply : ∀ v, ∀ c ∈ P v, y ≤ (Immediate.listed H L v c).card
  previousCost : N+d*(Q.card+r) ≤ d*y
  separated : ∀ x, e x ∉ Q
  extraSize : ∀ v, extraMass H P L e v ≤ (a v+1)*scale v
  extraNames : ∀ c, (column (extra H P L e Q a) c).card ≤ h
  additions : ∀ v, b+1+scale v ≤ F
  quota : t*h ≤ F
  receivers : 2*(∑ v, scale v) ≤ (b+1)*l
  support : ∀ v, 2*(b+1+scale v + t*(2*h+l))+Q.card+t*h+r ≤ a v
  uniform : ∀ v, 8*N+q*Q.card+q*(t*h+r) ≤ q*a v
  star : ∀ v, 2*errors H P L e v ≤ N*u
  names : ∀ x, 4*t*(univ.filter fun i => e x ∉ L i).card ≤ N*z
  starRoom : u+2*(Q.card+2*w) ≤ 2*F
  nameRoom : z+4*r ≤ 2*F
  growth : N ≤ q*F
  inc : ∀ v, 128*a v ≤ F
  rows : ∀ v, 128*(pos v+2*u) ≤ F
  deviation : ∀ v, Fintype.card B + 2*(reference H P L e Q a v).card + pos v = M+neg v
  totalCost : 2*Fintype.card I+charge (reference H P L e Q a) e T+
    Fintype.card B+slack ≤ Fintype.card V*M
  absent : U*(∑ v, pos v) ≤ (∑ v, deg H v*pos v) + missing
  prior : 4*(missing+2*(∑ v, a v*(T v).card)) ≤ N*slack
  margins : ∀ c ∈ Q, Matching.Margin t n j
    (occurrences (Trim.outside H (reference H P L e Q a) L e) c).card
    (Matching.cost T Q t n c) (price (reference H P L e Q a) N g c)

omit [DecidableEq I] [DecidableEq B] in
theorem extra_bound (s : Bounds H P L e T Q a t n N d k F b l h q) (v : V) :
    (extra H P L e Q a v).card ≤ s.scale v :=
  Nat.le_of_mul_le_mul_left ((count H P L e Q a v).trans (s.extraSize v)) (Nat.succ_pos _)

omit [DecidableEq I] [DecidableEq B] in
theorem reference_size (s : Bounds H P L e T Q a t n N d k F b l h q) (v : V) :
    let R := palette (reference H P L e Q a) T Q
    k ≤ (R v).card + F ∧ (R v).card ≤ k+F := by
  let R := reference H P L e Q a
  have h₀ : (P v).card ≤ (R v).card := card_le_card subset_union_left
  have h₁ := palette_size R T Q v
  have h₂ : (palette R T Q v).card ≤ (R v).card := card_le_card sdiff_subset
  have h₃ : (R v).card ≤ (P v).card+s.scale v := (card_union_le _ _).trans
    (Nat.add_le_add_left (extra_bound H P L e T Q a s v) _)
  have := s.previous v
  have := s.sizes v
  change k ≤ (palette R T Q v).card + F ∧ (palette R T Q v).card ≤ k+F
  constructor <;> omega

omit [DecidableEq I] [DecidableEq B] in
theorem reference_owners (s : Bounds H P L e T Q a t n N d k F b l h q) (c : C) :
    t*(column (palette (reference H P L e Q a) T Q) c).card ≤ F := by
  have hu : column (reference H P L e Q a) c ⊆ column P c ∪ column (extra H P L e Q a) c := by
    intro v hv
    have he := mem_column.mp hv
    change c ∈ P v ∪ extra H P L e Q a v at he
    rcases mem_union.mp he with hc|hc
    · exact mem_union_left _ (mem_column.mpr hc)
    · exact mem_union_right _ (mem_column.mpr hc)
  have hh := (palette_owners (reference H P L e Q a) T Q c).trans
    ((card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_left (s.extraNames c) _)))
  exact (Nat.mul_le_mul_left _ hh).trans (by rw [Nat.mul_add]; exact s.owners c)

end ListEFL.Working
end WorkingBounds

section FromWorkingLists
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}

set_option maxHeartbeats 1300000 in
theorem construct (hn : 0 < N) (s : Bounds H P L e T Q a t n N d k F b l h q) :
    Nonempty (Starting H (palette P T Q) (palette (extra H P L e Q a) T Q)
      (lists H L T Q) e (avail H L T) t n N d k F b l h q) := by
  let A := extra H P L e Q a
  let R := reference H P L e Q a
  let Z := low H L e s.y
  have hd (v) : N+2*s.y ≤ 2*deg H v := by have := s.room v; omega
  have hz := low_name H L e s.pairs hd hn s.names
  have hv := low_vertex H P L e hd hn s.star
  have hc := active_limits e Z T s.frequency hz s.commonRoom s.commonName
  have hh (v) : (palette A T Q v).card ≤ s.scale v :=
    (card_le_card (show palette A T Q v ⊆ A v from sdiff_subset)).trans (extra_bound H P L e T Q a s v)
  have he : enlarged (palette P T Q) (palette A T Q) = palette R T Q := palettes P A T Q
  have hdeg (v) := (s.maxDegree v).trans s.high
  refine ⟨⟨L,R,T,Q,Z,s.pos,s.neg,a,s.M,F/128,s.U,s.j,s.g,s.slack,s.missing,
    ?_,?_,?_,fun _ => Subset.refl _,?_,s.minimum,s.deviation,?_,
    low_limits H L e Q s.pairs s.room hn s.names,classified H P L e Q a,s.inc,
    Nat.mul_div_le _ _,s.high,s.lowOrder,s.maxDegree,s.totalCost,s.absent,s.reserve,
    s.margins,s.prior,fun c => (hc c).1,fun c => (hc c).2,?_,s.pairs,s.cap,s.order,
    s.order',by have := s.commonName; omega,s.size,s.size',s.gap,s.minDegree,?_,?_,?_,
    ?_,fun c => (palette_owners A T Q c).trans (s.extraNames c),s.quota,?_,?_,
    length H L T Q s.pairs s.previous (fun i => s.length.trans (Nat.add_le_add_right (s.minimum i) _)),
    ?_,?_,required H P L e T Q s.cap s.frequency s.separated s.previousCost s.privateSupply,
    s.growth,?_⟩⟩
  · rw [he]
    exact fun _ => sdiff_subset
  · rw [he]
    exact fun _ => Subset.refl _
  · intro i c hc
    have hh := mem_sdiff.mp hc
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hh.1).1,hh.2⟩
  · intro i
    rw [order_of_deletion]
  · intro v
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 128)).mpr
    change (s.pos v+2*(low H L e s.y v).card)*128 ≤ F
    have := hv v
    have := s.rows v
    omega
  · intro v
    have h₁ := vertex e Z T v
    have h₂ := s.previous v
    have h₃ : (Z v).card ≤ s.u := hv v
    have h₄ := s.commonStar
    omega
  · rw [he]
    exact reference_owners H P L e T Q a s
  · rw [he]
    exact reference_size H P L e T Q a s
  · rw [he]
    intro v x hx
    rcases mem_union.mp (show e x ∈ R v from (mem_sdiff.mp hx).1) with hp | ha
    · exact s.disjoint v x hp
    exact (not_owned H P L e Q a v _ ha).2 x rfl
  · intro v
    exact (Nat.add_le_add_left (hh v) _).trans (s.additions v)
  · exact (Nat.mul_le_mul_left _ (sum_le_sum (s := univ) fun v _ => hh v)).trans s.receivers
  · intro v c hc'
    have h₁ := extra_supply H P L e T Q a s.cap s.frequency s.extraNames v c hc'
    have h₂ := s.support v
    have h₃ := hh v
    unfold A at h₃
    omega
  · refine stars H P L e T Q s.pairs s.previous hdeg ?_
    intro v
    have h' := s.star v
    unfold errors at h'
    linarith only [h',Nat.mul_le_mul_right N s.starRoom]
  · refine names H L e T Q hdeg s.separated ?_
    intro x
    linarith only [s.names x,Nat.mul_le_mul_right N s.nameRoom,
      Nat.mul_le_mul_right N (s.frequency (e x))]
  · intro v c hc'
    have hh' := extra_supply H P L e T Q a s.cap s.frequency s.extraNames v c hc'
    linarith only [s.uniform v,Nat.mul_le_mul_left q hh'.le]

end ListEFL.Working
end FromWorkingLists

section HeavyNames
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}

/-- Occurrences before adding high-degree colours at their owners. -/
def graph (c : C) := occurrences (Trim.outside H P L e) c
def heavy (c : C) := univ.filter fun v =>
  a v < (Immediate.listed H (Trim.outside H P L e) v c).card
def retire (h : ℕ) := univ.filter fun c => h < (heavy H P L e a c).card

omit [DecidableEq B] [DecidableEq I] in
theorem owners_extra (h : ℕ) (c : C) :
    (column (extra H P L e (retire H P L e a h) a) c).card ≤ h := by
  by_cases hc : c ∈ retire H P L e a h
  · simp [column,extra,hc]
  have h₁ : (heavy H P L e a c).card ≤ h :=
    not_lt.mp fun hh => hc (mem_filter.mpr ⟨mem_univ _,hh⟩)
  simpa [column,extra,heavy,hc] using h₁

omit [Fintype V] [DecidableEq I] [DecidableEq B] in
theorem no_gain (c : C) (hc : c ∈ Q) (i : I) :
    c ∈ Trim.outside H (reference H P L e Q a) L e i ↔ c ∈ Trim.outside H P L e i := by
  simp [Trim.outside,reference,enlarged,extra,hc]

omit [DecidableEq I] [DecidableEq B] in
theorem same_owners (c : C) (hc : c ∈ Q) : column (reference H P L e Q a) c = column P c := by
  simp [column,reference,enlarged,extra,hc]

omit [DecidableEq I] [DecidableEq B] in
theorem common_out (h : ℕ) (x : B) : e x ∉ retire H P L e a h := by
  have he : heavy H P L e a (e x) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro u hu
    obtain ⟨i,hi⟩ := card_pos.mp ((Nat.zero_le _).trans_lt (mem_filter.mp hu).2)
    exact (mem_sdiff.mp (mem_filter.mp hi).2.2).2 (mem_union_left _ (mem_image.mpr
      ⟨x,mem_univ _,rfl⟩))
  simp [retire,he]

omit [DecidableEq I] [DecidableEq B] in
theorem heavy_cost (hp : ∀ i, (H i).card = 2) (ha : ∀ u, w ≤ a u+1)
    (c : C) (hc : c ∈ retire H P L e a h) : (h+1)*w ≤ 2*(graph H P L e c).card := by
  have hh (v) (hv : v ∈ heavy H P L e a c) : w ≤ degree H (graph H P L e c) v := by
    have he : degree H (graph H P L e c) v =
        (Immediate.listed H (Trim.outside H P L e) v c).card := by
      simp [degree,graph,occurrences,Immediate.listed,filter_filter,and_comm]
    rw [he]
    exact (ha v).trans (mem_filter.mp hv).2
  have h₁ := sum_le_sum hh
  rw [sum_const,Nat.nsmul_eq_mul] at h₁
  rw [← remaining_size H _ hp]
  exact (Nat.mul_le_mul_right _ (mem_filter.mp hc).2).trans (h₁.trans
    (sum_le_sum_of_subset (subset_univ _)))

omit [DecidableEq I] [DecidableEq B] in
theorem retire_cost (hp : ∀ i, (H i).card = 2) (ha : ∀ u, w ≤ a u+1) :
    (retire H P L e a h).card*((h+1)*w) ≤ 2*∑ i, (Trim.outside H P L e i).card := by
  let S := retire H P L e a h
  have hh := sum_le_sum (s := S) fun c hc => heavy_cost H P L e a hp ha c hc
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at hh
  apply hh.trans
  rw [sum_cards_by_columns univ (Trim.outside H P L e) univ (fun _ _ => subset_univ _)]
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ S))

/-- Numerical margins before choosing the colours to be retired. The
three simultaneous bounds allow for all previous uses and all earlier
matchings, independently of the order in which the colours occur. -/
structure Margins (t n h w r j g b : ℕ) : Prop where
  min : ∀ u, w ≤ a u+1
  positive : 0 < w
  total : 2*(∑ i, (Trim.outside H P L e i).card) ≤ b*((h+1)*w)
  lower : 2*(2*(t*n)*j+(r*n+b*(n/2))) ≤ (h+1)*w
  upper : ∀ c, 2*((graph H P L e c).card+price P (t*n) g c) + t*n*j ≤ t*n*n
  cost : ∀ c, 2*(r*n+b*(n/2)+price P (t*n) g c) + 2*(t*n) ≤ t*j^2

omit [DecidableEq I] [DecidableEq B] in
theorem thresholds (hp : ∀ i, (H i).card = 2) (hr : ∀ c, t*(column T c).card ≤ r)
    (hs : Margins H P L e a t n h w r j g b) :
    let S := retire H P L e a h
    S.card ≤ b ∧ ∀ c ∈ S, Matching.Margin t n j
      (occurrences (Trim.outside H (reference H P L e S a) L e) c).card
      (Matching.cost T S t n c) (price (reference H P L e S a) (t*n) g c) := by
  let S := retire H P L e a h
  have hb : S.card ≤ b := Nat.le_of_mul_le_mul_right
    ((retire_cost H P L e a hp hs.min).trans hs.total) (Nat.mul_pos (Nat.succ_pos _) hs.positive)
  refine ⟨hb,fun c hc => ?_⟩
  have he : occurrences (Trim.outside H (reference H P L e S a) L e) c = graph H P L e c := by
    ext i
    simp only [occurrences,graph,mem_filter,no_gain H P L e S a c hc]
  have hg : price (reference H P L e S a) (t*n) g c = price P (t*n) g c := by
    rw [price,same_owners H P L e S a c hc]; rfl
  have hd : Matching.cost T S t n c ≤ r*n+b*(n/2) := by
    unfold Matching.cost
    exact Nat.add_le_add (by linarith only [Nat.mul_le_mul_right n (hr c)]) (Nat.mul_le_mul_right _ hb)
  rw [he,hg]
  unfold S at hd
  have h₁ := (hs.lower).trans (heavy_cost H P L e a hp hs.min c hc)
  exact ⟨by omega,hs.upper c,by have := hs.cost c; omega⟩

end ListEFL.Working
end HeavyNames

section RawGraph
namespace ListEFL.Working
open Finset Reserve Orientation Parity Demands Extras Mass
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (Z : V → Finset B) (T : V → Finset C) (Q : Finset C) (a : V → ℕ)
  {t N d k F b l h q n g U j w r y : ℕ}
structure Setup (t n d k F b l h q : ℕ) where
  bound : ℕ
  base : ℕ
  scale : V → ℕ
  pos : V → ℕ
  neg : V → ℕ
  M : ℕ
  U : ℕ
  j : ℕ
  g : ℕ
  slack : ℕ
  missing : ℕ
  w : ℕ
  r : ℕ
  y : ℕ
  z : ℕ
  u : ℕ
  pairs : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  order : t*Fintype.card V ≤ (t*n)
  order' : (t*n) ≤ t*Fintype.card V+F
  high : U ≤ (t*n)
  lowOrder : 3*(t*n) ≤ 4*U
  maxDegree : ∀ v, deg H v ≤ U
  minDegree : ∀ v, t*(Fintype.card V-1)+bound ≤ deg H v+F
  room : ∀ v, (t*n)+2*(y+z+bound) ≤ 2*deg H v
  size : Fintype.card B+2*k ≤ (t*n)
  size' : (t*n) ≤ Fintype.card B+2*k+F
  gap : (t*n) ≤ d*k
  reserve : (∑ v, pos v)+((t*n)-U)*n ≤ 2*g
  previous : ∀ v, (T v).card ≤ w
  frequency : ∀ c, t*(column T c).card ≤ r
  commonRoom : Fintype.card B+r+z ≤ t*Fintype.card V
  commonName : r+z+t ≤ F
  commonStar : w+u+t ≤ F
  minimum : ∀ i, M ≤ (L i).card
  length : (t*n)+bound+2*w ≤ M+F
  owners : ∀ c, t*(column P c).card + t*h ≤ F
  sizes : ∀ v, k+w+bound ≤ (P v).card+F ∧ (P v).card+scale v ≤ k+F
  disjoint : ∀ v c, e c ∉ P v
  privateSupply : ∀ v, ∀ c ∈ P v, y ≤ (Immediate.listed H L v c).card
  previousCost : (t*n)+d*(bound+r) ≤ d*y
  extraSize : ∀ v, extraMass H P L e v ≤ (a v+1)*scale v
  additions : ∀ v, b+1+scale v ≤ F
  quota : t*h ≤ F
  receivers : 2*(∑ v, scale v) ≤ (b+1)*l
  support : ∀ v, 2*(b+1+scale v + t*(2*h+l))+bound+t*h+r ≤ a v
  uniform : ∀ v, 8*(t*n)+q*bound+q*(t*h+r) ≤ q*a v
  star : ∀ v, 2*errors H P L e v ≤ (t*n)*u
  names : ∀ x, 4*t*(univ.filter fun i => e x ∉ L i).card ≤ (t*n)*z
  starRoom : u+2*(bound+2*w) ≤ 2*F
  nameRoom : z+4*r ≤ 2*F
  growth : (t*n) ≤ q*F
  inc : ∀ v, 128*a v ≤ F
  rows : ∀ v, 128*(pos v+2*u) ≤ F
  deviation : ∀ v, Fintype.card B + 2*(reference H P L e (retire H P L e a h) a v).card + pos v = M+neg v
  totalCost : 2*Fintype.card I+charge (reference H P L e (retire H P L e a h) a) e T+
    Fintype.card B+slack ≤ Fintype.card V*M
  absent : U*(∑ v, pos v) ≤ (∑ v, deg H v*pos v) + missing
  prior : 4*(missing+2*(∑ v, a v*(T v).card)) ≤ (t*n)*slack
  margins : Margins H P L e a t n h base r j g bound

omit [DecidableEq I] [DecidableEq B] in
theorem from_setup (s : Setup H P L e T a t n d k F b l h q) :
    Nonempty (Bounds H P L e T (retire H P L e a h) a t n (t*n) d k F b l h q) := by
  obtain ⟨hc,hm⟩ := thresholds H P L e T a s.pairs s.frequency s.margins
  refine ⟨⟨s.scale,s.pos,s.neg,s.M,s.U,s.j,s.g,s.slack,s.missing,s.w,s.r,s.y,s.z,s.u,
    s.pairs,s.cap,s.order,s.order',s.high,s.lowOrder,s.maxDegree,?_,?_,s.size,s.size',s.gap,
    s.reserve,s.previous,s.frequency,s.commonRoom,s.commonName,s.commonStar,s.minimum,?_,
    s.owners,?_,s.disjoint,s.privateSupply,?_,common_out H P L e a h,s.extraSize,
    owners_extra H P L e a h,s.additions,s.quota,s.receivers,?_,?_,s.star,s.names,?_,
    s.nameRoom,s.growth,s.inc,s.rows,s.deviation,s.totalCost,s.absent,s.prior,hm⟩⟩
  · exact fun v => (Nat.add_le_add_left hc _).trans (s.minDegree v)
  · intro v
    have := s.room v
    omega
  · have := s.length
    omega
  · intro v
    have := s.sizes v
    omega
  · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hc _)) _)
      s.previousCost
  · intro v
    have := s.support v
    omega
  · intro v
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ hc) _) _) (s.uniform v)
  · have := s.starRoom
    omega

/-- The original lists of the remaining graph are used throughout the
input. The actual colouring also avoids each earlier use at an endpoint. -/
theorem finish (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q n t k F b l h : ℕ), 0 < q → Sampling.threshold q ≤ n →
    0 < t → 2 ≤ n → 8 ≤ t*n → Q*F ≤ t*n →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C]
      (H : I → Finset V) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
      (T : V → Finset C) (a : V → ℕ), Setup H P L e T a t n d k F b l h q →
      ∃ f : I → C, (∀ i, f i ∈ L i ∧ ∀ v ∈ H i, f i ∉ T v) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  classical
  obtain ⟨Q,hQ,hfin⟩ := Mass.finish d hd
  refine ⟨Q,hQ,?_⟩
  intro q n t k F b l h hq hn ht hn' hN hF I V B C _ _ _ _ _ _ _ H P L e T a s
  obtain ⟨u⟩ := from_setup H P L e T a s
  obtain ⟨x⟩ := construct H P L e T _ a (by omega) u
  obtain ⟨p,hp,hp'⟩ := hfin q n t k F b l h hq hn ht hn' hN hF _ _ _ _ _ _ _ _ _ _ x
  refine ⟨p,fun i => ⟨(mem_sdiff.mp (hp i)).1,?_⟩,hp'⟩
  exact fun v hv hc => (mem_sdiff.mp (hp i)).2 (mem_biUnion.mpr ⟨v,hv,hc⟩)

end ListEFL.Working
end RawGraph
