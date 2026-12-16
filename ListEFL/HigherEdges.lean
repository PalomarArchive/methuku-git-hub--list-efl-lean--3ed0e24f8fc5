module

public import ListEFL.PairRounding
public import ListEFL.HeldStars
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section HeldGreedy
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [DecidableEq A] (X : Finset A) (H S : A → Finset I) (v : A → I → V)
  (f : A → I → C) (ok : A → Finset I → (I → C) → Prop)
  {t q N D r l u w : ℕ}

def Compatible : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ i ∈ S x, ∀ j ∈ S y, v x i = v y j → f x i ≠ f y j

omit [DecidableEq I] [Fintype C] [Fintype V] [DecidableEq C] [DecidableEq V] in
theorem insert_compatible (hf : Compatible X S v f) (x : A) {U : Finset I} {g : I → C}
    (h : ∀ i ∈ U, ∀ y ∈ X, ∀ j ∈ S y, v x i = v y j → g i ≠ f y j) :
    Compatible (insert x X) (Function.update S x U) v (Function.update f x g) := by
  intro a ha b hb hab
  by_cases h₁ : a = x
  · subst a
    rw [Function.update_self,Function.update_self,Function.update_of_ne hab.symm,
      Function.update_of_ne hab.symm]
    exact fun i hi => h i hi b ((mem_insert.mp hb).resolve_left hab.symm)
  by_cases h₂ : b = x
  · subst b
    rw [Function.update_self,Function.update_self,Function.update_of_ne h₁,
      Function.update_of_ne h₁]
    exact fun i hi j hj he => (h j hj a ((mem_insert.mp ha).resolve_left h₁) i hi he.symm).symm
  rw [Function.update_of_ne h₁,Function.update_of_ne h₁,
    Function.update_of_ne h₂,Function.update_of_ne h₂]
  exact hf a ((mem_insert.mp ha).resolve_left h₁) b ((mem_insert.mp hb).resolve_left h₂) hab

omit [DecidableEq I] [Fintype C] [Fintype V] in
/-- Process centres by increasing score. The extension only sees assignments
at centres of score no greater than the current one. -/
theorem greedy [Nonempty C] (score : A → ℕ)
    (step : ∀ x ∈ X, ∀ Y ⊆ X, x ∉ Y → (∀ y ∈ Y, score y ≤ score x) →
      ∀ (S : A → Finset I) (f : A → I → C), (∀ y ∈ Y, ok y (S y) (f y)) →
        ∃ U g, ok x U g ∧ ∀ i ∈ U, g i ∉ previous Y S v f (v x i)) :
    ∃ S f, (∀ x ∈ X, ok x (S x) (f x)) ∧ Compatible X S v f := by
  suffices h : ∀ T ⊆ X, ∃ S f, (∀ x ∈ T, ok x (S x) (f x)) ∧ Compatible T S v f from
    h X (Subset.refl _)
  intro T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro hT
    by_cases he : T.Nonempty
    · obtain ⟨x,hx,hmax⟩ := exists_max_image T score he
      let Y := T.erase x
      have hs : Y ⊆ T := erase_subset _ _
      obtain ⟨S,f,hf,hc⟩ := ih Y (erase_ssubset hx) (hs.trans hT)
      obtain ⟨U,g,hu,hg⟩ := step x (hT hx) Y (hs.trans hT) (notMem_erase _ _)
        (fun y hy => hmax y (hs hy)) S f hf
      have hi : T = insert x Y := (insert_erase hx).symm
      rw [hi]
      refine ⟨Function.update S x U,Function.update f x g,?_,
        insert_compatible Y S v f hc x ?_⟩
      · intro y hy
        by_cases hy' : y = x
        · subst y; simpa using hu
        · rw [Function.update_of_ne hy',Function.update_of_ne hy']
          exact hf y ((mem_insert.mp hy).resolve_left hy')
      · intro i h₁ y hy j hj hv he'
        exact hg i h₁ ((mem_previous Y S v f).mpr ⟨y,hy,j,hj,hv.symm,he'.symm⟩)
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨fun _ => ∅,fun _ _ => Classical.choice ‹Nonempty C›,by simp,by simp [Compatible]⟩

end
end ListEFL.Held
end HeldGreedy

section HeldFirst
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [DecidableEq A] (X : Finset A) (H S : A → Finset I) (v : A → I → V)
  (f : A → I → C) (ok : A → Finset I → (I → C) → Prop)
  {t q N D r l u w : ℕ}
variable (L : A → I → Finset C) (Z : A → Finset C) (T : V → Finset C)
    (P : A → I → Finset C)

structure Bounds (N D r t l u w : ℕ) : Prop where
  length : ∀ x ∈ X, ∀ i ∈ H x, (L x i).card = N
  centre : ∀ x ∈ X, (Z x).card + (H x).card ≤ N
  pair : ∀ x ∈ X, ∀ y, ((H x).filter fun i => v x i = y).card ≤ t
  local_bound : ∀ y, (T y).card + 2*X.card*t ≤ l
  column : ∀ c, t*((users T c).card + 2*X.card) ≤ w
  room : ∀ x ∈ X, D+w+l+r ≤ (H x).card
  thin : r+u+t*X.card < D
  large : 2*N*l + l*D ≤ r*D
  tests : ∀ x ∈ X, Tests (H x) (L x) (P x) N D
  loss : ∀ x ∈ X, cost (H x) (v x) T (P x) ≤ u * gap (H x) (L x) N D

structure Reservation (N D r : ℕ) (x : A) (U : Finset I) (g : I → C) : Prop where
  size : U.card = quota (H x) (L x) (Z x) N D r
  mark : Mark (H x) (L x) (v x) (Z x) T D U g

theorem first [Nonempty C] (h : Bounds X H v L Z T P N D r t l u w) :
    ∃ S f, (∀ x ∈ X, Reservation H v L Z T N D r x (S x) (f x)) ∧
      Compatible X S v f := by
  refine greedy X v (Reservation H v L Z T N D r) (fun x => gap (H x) (L x) N D) ?_
  intro x hx Y hY _ hscore S f hf
  let q := gap (H x) (L x) N D
  have hh (y) (hy : y ∈ Y) : (S y).card ≤ q := by
    rw [(hf y hy).size]
    exact (quota_bound _ _ _ (h.centre y (hY hy))).1.trans (hscore y hy)
  have he := (total_previous Y S v f hh).trans (Nat.mul_le_mul_right q (card_le_card hY))
  have hb : t*(∑ y, (previous Y S v f y).card) ≤ t*X.card*q := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ he
  have hd : D ≤ (H x).card := by have := h.room x hx; omega
  obtain ⟨U,g,hu,hg⟩ := reserve (H x) (L x) (v x) (Z x) T (previous Y S v f) (P x)
    (h.tests x hx) hd (h.pair x hx) (h.centre x hx) (h.loss x hx) hb h.thin
  refine ⟨U,g,⟨hu,hg.subset,hg.unique,?_⟩,?_⟩
  · intro i hi
    obtain ⟨hl,hf',hz,ht⟩ := hg.allowed i hi
    exact ⟨hl,hf',hz,fun hc => ht (mem_union_left _ hc)⟩
  · exact fun i hi hc => (hg.allowed i hi).2.2.2 (mem_union_right _ hc)

end
end ListEFL.Held
end HeldFirst

section HeldAvoid
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [DecidableEq A] (X : Finset A) (H S : A → Finset I) (v : A → I → V)
  (f : A → I → C) (ok : A → Finset I → (I → C) → Prop)
  {t q N D r l u w : ℕ}
variable (L : A → I → Finset C) (Z : A → Finset C) (T : V → Finset C)
    (P : A → I → Finset C)
variable (Y : Finset A) (K : A → Finset I) (g : A → I → C)

def exclude (y : V) := T y ∪ previous X S v f y ∪ previous Y K v g y

omit [DecidableEq I] [Fintype C] [Fintype V] [DecidableEq A] in
theorem exclusion_size (hy : Y ⊆ X)
    (ht : ∀ x ∈ X, ∀ y, ((S x).filter fun i => v x i = y).card ≤ t)
    (hk : ∀ x ∈ Y, ∀ y, ((K x).filter fun i => v x i = y).card ≤ t)
    (hl : ∀ y, (T y).card + 2*X.card*t ≤ l)
    (y : V) : (exclude X S v f T Y K g y).card ≤ l := by
  have h₁ := previous_size X S v f ht y
  have h₂ := (previous_size Y K v g hk y).trans (Nat.mul_le_mul_right t (card_le_card hy))
  have := card_union_le (T y) (previous X S v f y)
  have := card_union_le (T y ∪ previous X S v f y) (previous Y K v g y)
  unfold exclude
  linarith [hl y]

omit [DecidableEq I] [Fintype C] [DecidableEq A] in
theorem exclusion_colours (hy : Y ⊆ X)
    (hf : ∀ x ∈ X, Set.InjOn (f x) (S x)) (hg : ∀ x ∈ Y, Set.InjOn (g x) (K x))
    (c : C) : (users (exclude X S v f T Y K g) c).card ≤ (users T c).card + 2*X.card := by
  have hs : users (exclude X S v f T Y K g) c ⊆
      users T c ∪ users (previous X S v f) c ∪ users (previous Y K v g) c := by
    intro y h
    simp only [users,exclude,mem_filter,mem_union,mem_univ,true_and] at h ⊢
    exact h
  have := (card_le_card hs).trans (card_union_le _ _)
  have := card_union_le (users T c) (users (previous X S v f) c)
  have := previous_users X S v f hf c
  have := (previous_users Y K v g hg c).trans (card_le_card hy)
  omega

omit [DecidableEq I] [Fintype C] [DecidableEq A] in
theorem usage (x : A) (ht : ∀ y, ((H x).filter fun i => v x i = y).card ≤ t)
    (c : C) :
    ((H x).filter (fun i => c ∈ T (v x i))).card ≤ t*(users T c).card := by
  have h := sum_le_sum (s := users T c) fun y _ => ht y
  rw [sum_card_fiberwise_eq_card_filter,sum_const,Nat.nsmul_eq_mul,mul_comm] at h
  simpa [users] using h

omit [DecidableEq I] [Fintype C] [DecidableEq A] in
theorem exclusion_rows (hy : Y ⊆ X)
    (hf : ∀ x ∈ X, Set.InjOn (f x) (S x)) (hg : ∀ x ∈ Y, Set.InjOn (g x) (K x))
    (hc : ∀ c, t*((users T c).card+2*X.card) ≤ w)
    (x : A) (ht : ∀ y, ((H x).filter fun i => v x i = y).card ≤ t) (c : C) :
    ((H x).filter fun i => c ∈ exclude X S v f T Y K g (v x i)).card ≤ w :=
  (usage H v _ x ht c).trans ((Nat.mul_le_mul_left t
    (exclusion_colours X S v f T Y K g hy hf hg c)).trans (hc c))

end
end ListEFL.Held
end HeldAvoid

section HeldExtend
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [DecidableEq A] (X : Finset A) (H S : A → Finset I) (v : A → I → V)
  (f : A → I → C) (ok : A → Finset I → (I → C) → Prop)
  {t q N D r l u w : ℕ}
variable (L : A → I → Finset C) (Z : A → Finset C) (T : V → Finset C)
    (P : A → I → Finset C)
variable (Y : Finset A) (K : A → Finset I) (g : A → I → C)
variable {x : A}

structure Finished (x : A) (U : Finset I) (a : I → C) : Prop where
  exact_rows : U = H x
  unique : Set.InjOn a U
  chosen : ∀ i ∈ U, a i ∈ L x i ∧ a i ∉ Z x ∧ a i ∉ T (v x i)
  fixed : ∀ i ∈ S x, a i = f x i
  protected_rows : ∀ i ∈ U, ∀ y ∈ X, x ≠ y → ∀ j ∈ S y, v x i = v y j → a i ≠ f y j

omit [DecidableEq I] [Fintype C] [Fintype V] [DecidableEq A] in
theorem not_blocked (hx : x ∈ X) (hn : x ∉ Y)
    (h : ∀ y ∈ Y, Finished X H S v f L Z T y (K y) (g y))
    {i : I} (hi : i ∈ S x) : f x i ∉ previous Y K v g (v x i) := by
  intro he
  obtain ⟨y,hy,j,hj,hv,hc⟩ := (mem_previous Y K v g).mp he
  exact (h y hy).protected_rows j hj x hx (by rintro rfl; contradiction) i hi hv hc

omit [DecidableEq A] in
theorem extend (h : Bounds X H v L Z T P N D r t l u w)
    (hs : ∀ y ∈ X, Reservation H v L Z T N D r y (S y) (f y))
    (hc : Compatible X S v f)
    (hx : x ∈ X) (hy : Y ⊆ X) (hn : x ∉ Y)
    (hg : ∀ y ∈ Y, Finished X H S v f L Z T y (K y) (g y)) :
    ∃ U a, Finished X H S v f L Z T x U a ∧ ∀ i ∈ U, a i ∉ previous Y K v g (v x i) := by
  let B := exclude X S v f T Y K g
  have h₁ (y) (he : y ∈ X) (z) : ((S y).filter fun i => v y i = z).card ≤ t :=
    (card_le_card (filter_subset_filter _ (hs y he).mark.subset)).trans (h.pair y he z)
  have h₂ (y) (he : y ∈ Y) (z) : ((K y).filter fun i => v y i = z).card ≤ t := by
    rw [(hg y he).exact_rows]; exact h.pair y (hy he) z
  have hb : ∀ y, (B y).card ≤ l :=
    exclusion_size X S v f T Y K g hy h₁ h₂ h.local_bound
  have hcol : ∀ c, ((H x).filter fun i => c ∈ B (v x i)).card ≤ w :=
    exclusion_rows X H S v f T Y K g hy (fun y he => (hs y he).mark.unique)
      (fun y he => (hg y he).unique) h.column x (h.pair x hx)
  have hd : 0 < D := by have := h.thin; omega
  obtain ⟨a,ha,hfix,hch⟩ := complete (H x) (L x) (v x) (Z x) T B (h.length x hx)
    (h.centre x hx) hb hcol h.large hd (h.room x hx) (hs x hx).mark (hs x hx).size
  refine ⟨H x,a,⟨rfl,ha,?_,hfix,?_⟩,?_⟩
  · intro i hi
    refine ⟨(hch i hi).1,(hch i hi).2.1,?_⟩
    by_cases hi' : i ∈ S x
    · rw [hfix i hi']; exact ((hs x hx).mark.allowed i hi').2.2.2
    · exact fun he => (hch i hi).2.2 hi' (mem_union_left _ (mem_union_left _ he))
  · intro i hi y he hxy j hj hv
    by_cases hi' : i ∈ S x
    · rw [hfix i hi']; exact hc x hx y he hxy i hi' j hj hv
    · intro he'
      exact (hch i hi).2.2 hi' (mem_union_left _ (mem_union_right _
        ((mem_previous X S v f).mpr ⟨y,he,j,hj,hv.symm,he'.symm⟩)))
  · intro i hi
    by_cases hi' : i ∈ S x
    · rw [hfix i hi']; exact not_blocked X H S v f L Z T Y K g hx hn hg hi'
    · exact fun he => (hch i hi).2.2 hi' (mem_union_right _ he)

end
end ListEFL.Held
end HeldExtend

section HeldFinish
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [DecidableEq A] (X : Finset A) (H S : A → Finset I) (v : A → I → V)
  (f : A → I → C) (ok : A → Finset I → (I → C) → Prop)
  {t q N D r l u w : ℕ}
variable (L : A → I → Finset C) (Z : A → Finset C) (T : V → Finset C)
    (P : A → I → Finset C)

/-- Proper assignment of all the held rows. Both centre uses and receiver
uses may have been chosen after the test lists were fixed. -/
theorem finish [Nonempty C] (h : Bounds X H v L Z T P N D r t l u w) :
    ∃ f : A → I → C, (∀ x ∈ X, Set.InjOn (f x) (H x)) ∧
      (∀ x ∈ X, ∀ i ∈ H x, f x i ∈ L x i ∧ f x i ∉ Z x ∧ f x i ∉ T (v x i)) ∧
      Compatible X H v f := by
  obtain ⟨S,f,hs,hc⟩ := first X H v L Z T P h
  obtain ⟨K,g,hg,hg'⟩ := greedy X v (Finished X H S v f L Z T) (fun _ => 0)
    (fun x hx Y hy hn _ K g hf => extend X H S v f L Z T P Y K g h hs hc hx hy hn hf)
  refine ⟨g,?_,?_,?_⟩
  · intro x hx
    rw [← (hg x hx).exact_rows]
    exact (hg x hx).unique
  · intro x hx
    rw [← (hg x hx).exact_rows]
    exact (hg x hx).chosen
  · intro x hx y hy he
    rw [← (hg x hx).exact_rows,← (hg y hy).exact_rows]
    exact hg' x hx y hy he

omit [DecidableEq I] [DecidableEq A] in
theorem prepare (D : ℕ) (hl : ∀ x ∈ X, ∀ i ∈ H x, (L x i).card = N) :
    ∃ P : A → I → Finset C, ∀ x ∈ X, Tests (H x) (L x) (P x) N D := by
  classical
  have h (x) : ∃ P, x ∈ X → Tests (H x) (L x) P N D := by
    by_cases hx : x ∈ X
    · obtain ⟨P,hp⟩ := tests _ _ D (hl x hx)
      exact ⟨P,fun _ => hp⟩
    · exact ⟨fun _ => ∅,fun h' => (hx h').elim⟩
  choose P hp using h
  exact ⟨P,hp⟩

/-- The test palettes are chosen before the two sets of forbidden colours. -/
theorem held_stars [Nonempty C] (D : ℕ)
    (hl : ∀ x ∈ X, ∀ i ∈ H x, (L x i).card = N)
    (ht : ∀ x ∈ X, ∀ y, ((H x).filter fun i => v x i = y).card ≤ t) :
    ∃ P : A → I → Finset C, (∀ x ∈ X, Tests (H x) (L x) (P x) N D) ∧
    ∀ (Z : A → Finset C) (T : V → Finset C) (r l u w : ℕ),
      (∀ x ∈ X, (Z x).card + (H x).card ≤ N) →
      (∀ y, (T y).card + 2*X.card*t ≤ l) →
      (∀ c, t*((users T c).card + 2*X.card) ≤ w) →
      (∀ x ∈ X, D+w+l+r ≤ (H x).card) →
      r+u+t*X.card < D → 2*N*l+l*D ≤ r*D →
      (∀ x ∈ X, cost (H x) (v x) T (P x) ≤ u * gap (H x) (L x) N D) →
      ∃ f : A → I → C, (∀ x ∈ X, Set.InjOn (f x) (H x)) ∧
        (∀ x ∈ X, ∀ i ∈ H x, f x i ∈ L x i ∧ f x i ∉ Z x ∧ f x i ∉ T (v x i)) ∧
        Compatible X H v f := by
  obtain ⟨P,hp⟩ := prepare X H L D hl
  refine ⟨P,hp,?_⟩
  intro Z T r l u w hz hb hc hm hd hr he
  exact finish X H v L Z T P ⟨hl,hz,ht,hb,hc,hm,hd,hr,hp,he⟩

end
end ListEFL.Held
end HeldFinish

section HeldWeights
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  (J : Finset I) (L : I → Finset C) (v : I → V) (Z : Finset C)
  (T B : V → Finset C) (P : I → Finset C) {N D q p r t l u w : ℕ}

def frequency (y : V) (c : C) :=
  ((J.filter fun i => v i = y).filter fun i => c ∈ P i).card

def coefficient (t q : ℕ) (y : V) (c : C) : ℝ :=
  (frequency J v P y c:ℝ) / (t*q:ℕ)

omit [Fintype C] [DecidableEq I] [Fintype V] in
theorem regroup (y : V) (U : Finset C) :
    (∑ c ∈ U, frequency J v P y c) =
      ∑ i ∈ J.filter (fun i => v i = y), (P i ∩ U).card := by
  have he (i : I) : P i ∩ U = U.filter fun c => c ∈ P i := by ext; simp [and_comm]
  unfold frequency
  simp_rw [he,card_filter]
  exact sum_comm

omit [DecidableEq I] [Fintype V] in
theorem freq_bound (ht : ∀ y, (J.filter fun i => v i = y).card ≤ t)
    (hp : ∀ i ∈ J, (P i).card = q) (y : V) :
    ∑ c, frequency J v P y c ≤ t*q := by
  rw [regroup]
  have he (i) (hi : i ∈ J.filter (fun i => v i = y)) : (P i ∩ univ).card = q := by
    rw [inter_univ]; exact hp i (mem_filter.mp hi).1
  rw [sum_congr rfl he,sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right q (ht y)

omit [DecidableEq I] [Fintype V] in
theorem normalized (ht : ∀ y, (J.filter fun i => v i = y).card ≤ t)
    (hp : ∀ i ∈ J, (P i).card = q) (y : V) :
    (∑ c, coefficient J v P t q y c) ≤ 1 := by
  by_cases he : t*q = 0
  · simp only [coefficient,he,Nat.cast_zero,div_zero,sum_const_zero,zero_le_one]
  have he' : (0:ℝ) < (t*q:ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  simp only [coefficient,div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,div_le_one he']
  exact_mod_cast freq_bound J v P ht hp y

omit [DecidableEq I] [Fintype C] in
theorem cost_eq : cost J v T P = ∑ y, ∑ c ∈ T y, frequency J v P y c := by
  simp_rw [regroup]
  have hh (y) (_ : y ∈ univ) :
      (∑ i ∈ J.filter (fun i => v i = y), (P i ∩ T y).card) =
      ∑ i ∈ J.filter (fun i => v i = y), (P i ∩ T (v i)).card :=
    sum_congr rfl fun _ hi => by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl hh,sum_fiberwise_eq_sum_filter]
  simp [cost]

omit [DecidableEq I] in
theorem cost_le {m : ℕ} (ht : ∀ y, (J.filter fun i => v i = y).card ≤ t)
    (hp : ∀ i ∈ J, (P i).card = q)
    (hc : (∑ y, ∑ c ∈ T y, coefficient J v P t q y c) ≤ (m:ℝ)) :
    cost J v T P ≤ (t*m)*q := by
  by_cases he : t*q = 0
  · rw [cost_eq]
    have h (y) (_ : y ∈ univ) : (∑ c ∈ T y, frequency J v P y c) ≤ t*q :=
      (sum_le_sum_of_subset (subset_univ _)).trans (freq_bound J v P ht hp y)
    refine (sum_le_sum h).trans ?_
    rw [he,sum_const_zero]; omega
  have he' : (0:ℝ) < (t*q:ℕ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  simp only [coefficient,div_eq_mul_inv,← sum_mul] at hc
  rw [← div_eq_mul_inv,div_le_iff₀ he'] at hc
  rw [cost_eq,show t*m*q = m*(t*q) by ring]
  exact_mod_cast hc

end
end ListEFL.Held
end HeldWeights

section HeldTestSum
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [DecidableEq A] (X : Finset A) (H S : A → Finset I) (v : A → I → V)
  (f : A → I → C) (ok : A → Finset I → (I → C) → Prop)
  {t q N D r l u w : ℕ}
variable (L : A → I → Finset C) (Z : A → Finset C) (T : V → Finset C)
    (P : A → I → Finset C)
variable {B : Type} [DecidableEq B] (E : Finset B) (R : B → Finset V)
  (a : V → C → ℝ) (g : B → C)

def uses (y : V) := (E.filter fun i => y ∈ R i).image g
def price (i : B) (c : C) := ∑ y ∈ R i, a y c

omit [DecidableEq B] [DecidableEq V] [DecidableEq C] [Fintype V] in
theorem price_total (h : ∀ y, ∑ c, a y c ≤ 1) (i : B) :
    (∑ c, price R a i c) ≤ (R i).card := by
  unfold price
  rw [sum_comm]
  have he := sum_le_sum (s := R i) fun y _ => h y
  rwa [sum_const,nsmul_eq_mul,mul_one] at he

omit [DecidableEq B] [Fintype C] in
theorem cost_of_uses (ha : ∀ y c, 0 ≤ a y c) :
    (∑ y, ∑ c ∈ uses E R g y, a y c) ≤ ∑ i ∈ E, price R a i (g i) := by
  have h (y) (_ : y ∈ univ) : (∑ c ∈ uses E R g y, a y c) ≤
      ∑ i ∈ E, if y ∈ R i then a y (g i) else 0 := by
    rw [← sum_filter]
    have hh (c) (hc : c ∈ uses E R g y) : a y c ≤
        ∑ i ∈ (E.filter fun i => y ∈ R i).filter fun i => g i = c, a y (g i) := by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact single_le_sum (f := fun j => a y (g j)) (fun _ _ => ha _ _)
        (mem_filter.mpr ⟨hi,rfl⟩)
    have ht := sum_le_sum hh
    rw [sum_fiberwise_eq_sum_filter] at ht
    exact ht.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => ha _ _)
  refine (sum_le_sum h).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_ite_mem,univ_inter]; exact le_rfl

def test (t N D : ℕ) (x : A) := coefficient (H x) (v x) (P x) t (gap (H x) (L x) N D)

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
theorem cost_of_test {m : ℕ} {x : A}
    (ht : ∀ y, ((H x).filter fun i => v x i = y).card ≤ t)
    (hp : Tests (H x) (L x) (P x) N D)
    (hc : (∑ i ∈ E, price R (test H v L P t N D x) i (g i)) ≤ (m:ℝ)) :
    cost (H x) (v x) (uses E R g) (P x) ≤ (t*m)*gap (H x) (L x) N D := by
  apply cost_le _ _ _ _ ht hp.size
  exact (cost_of_uses E R _ g (by intro y c; unfold coefficient; positivity)).trans hc

omit [DecidableEq I] [DecidableEq A] [Fintype V] in
theorem simultaneous {m : ℕ} (order : B → ℕ) (ok : Finset B → (B → C) → Prop)
    (hq : 0 < q) (init : ∃ g, ok ∅ g) (he : Weighted.Enough E order ok q)
    (ht : ∀ x ∈ X, ∀ y, ((H x).filter fun i => v x i = y).card ≤ t)
    (hp : ∀ x ∈ X, Tests (H x) (L x) (P x) N D)
    (h₁ : 2*(∑ i ∈ E, (R i).card) ≤ q*m)
    (h₂ : 8*X.card*(∑ i ∈ E, (R i).card^2) ≤ q*m^2) :
    ∃ g, ok E g ∧ ∀ x ∈ X, (∑ i ∈ E, price R (test H v L P t N D x) i (g i)) ≤ (m:ℝ) := by
  have hs (x : ↥X) := normalized (H x) (v x) (P x) (ht x x.2) (hp x x.2).size
  obtain ⟨g,hg,hc⟩ := Weighted.simultaneous E (fun i => (R i).card)
    (fun x : ↥X => price R (test H v L P t N D x.val))
    order ok hq init he (by
      intro x i _ c
      refine sum_nonneg fun y _ => ?_
      unfold test coefficient; positivity)
    (fun x i _ => price_total R _ (hs x) i) h₁ (by rwa [Fintype.card_coe])
  exact ⟨g,hg,fun x hx => hc ⟨x,hx⟩⟩

end
end ListEFL.Held
end HeldTestSum

section HeldTogether
namespace ListEFL.Held
open Finset
noncomputable section
variable {I C V A : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [DecidableEq A] (X : Finset A) (H S : A → Finset I) (v : A → I → V)
  (f : A → I → C) (ok : A → Finset I → (I → C) → Prop)
  {t q N D r l u w : ℕ}
variable (L : A → I → Finset C) (Z : A → Finset C) (T : V → Finset C)
    (P : A → I → Finset C)
variable {B : Type} [DecidableEq B] (E : Finset B) (R : B → Finset V)
  (a : V → C → ℝ) (g : B → C)

/-- Choose the earlier colouring first, then allow arbitrary prior centre uses
of the permitted size when completing all the held stars. -/
theorem together [Nonempty C] {m : ℕ}
    (order : B → ℕ) (ok : Finset B → (B → C) → Prop)
    (hq : 0 < q) (init : ∃ g, ok ∅ g) (he : Weighted.Enough E order ok q)
    (hl : ∀ x ∈ X, ∀ i ∈ H x, (L x i).card = N)
    (ht : ∀ x ∈ X, ∀ y, ((H x).filter fun i => v x i = y).card ≤ t)
    (h₁ : 2*(∑ i ∈ E, (R i).card) ≤ q*m)
    (h₂ : 8*X.card*(∑ i ∈ E, (R i).card^2) ≤ q*m^2)
    (hlocal : ∀ g, ok E g → ∀ y, (uses E R g y).card+2*X.card*t ≤ l)
    (hcol : ∀ g, ok E g → ∀ c, t*((users (uses E R g) c).card+2*X.card) ≤ w)
    (hroom : ∀ x ∈ X, D+w+l+r ≤ (H x).card)
    (hthin : r+t*m+t*X.card < D) (hlarge : 2*N*l+l*D ≤ r*D) :
    ∃ g, ok E g ∧
      ∀ Z : A → Finset C, (∀ x ∈ X, (Z x).card + (H x).card ≤ N) →
      ∃ f : A → I → C, (∀ x ∈ X, Set.InjOn (f x) (H x)) ∧
        (∀ x ∈ X, ∀ i ∈ H x, f x i ∈ L x i ∧ f x i ∉ Z x ∧ f x i ∉ uses E R g (v x i)) ∧
        Compatible X H v f := by
  obtain ⟨P,hp⟩ := prepare X H L D hl
  obtain ⟨g,hg,hc⟩ := simultaneous X H v L P E R order ok hq init he ht hp h₁ h₂
  refine ⟨g,hg,fun Z hz => finish X H v L Z (uses E R g) P (N := N) (D := D) (r := r) (t := t)
    (l := l) (u := t*m) (w := w) ?_⟩
  exact ⟨hl,hz,ht,hlocal g hg,hcol g hg,hroom,hthin,hlarge,hp,
    fun x hx => cost_of_test H v L P E R g (ht x hx) (hp x hx) (hc x hx)⟩

end
end ListEFL.Held
end HeldTogether

section HigherUses
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}
variable {V : Type} [Fintype V] [DecidableEq V] (e : V ↪ Fin n)

def receivers (i : I) := univ.filter fun y => e y ∈ H i

omit [DecidableEq I] [DecidableEq V] in
theorem receiver_count (i : I) : (receivers H e i).card ≤ (H i).card :=
  card_le_card_of_injOn e (fun _ hy => (mem_filter.mp hy).2) e.injective.injOn

omit [DecidableEq I] [Fintype C] in
theorem user_size (y : V) :
    (Held.uses J (receivers H e) f y).card ≤ (star H J (e y)).card := by
  have h : J.filter (fun i => y ∈ receivers H e i) = star H J (e y) := by
    ext; simp [star,receivers]
  unfold Held.uses
  rw [h]; exact card_image_le

omit [DecidableEq I] [Fintype C] in
theorem user_count (c : C) :
    (Held.users (Held.uses J (receivers H e) f) c).card ≤ use H J f c := by
  have hs : Held.users (Held.uses J (receivers H e) f) c ⊆
      (J.filter fun i => f i = c).biUnion (receivers H e) := by
    intro y hy
    obtain ⟨i,hi,hc⟩ := mem_image.mp (mem_filter.mp hy).2
    obtain ⟨hi,hw⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hc⟩,hw⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [use,← sum_filter]
  exact sum_le_sum fun i _ => receiver_count H e i

omit [DecidableEq I] [DecidableEq V] in
theorem total : (∑ i ∈ J, (receivers H e i).card) ≤ ∑ i ∈ J, (H i).card :=
  sum_le_sum fun i _ => receiver_count H e i

omit [DecidableEq I] [DecidableEq V] in
theorem squares : (∑ i ∈ J, (receivers H e i).card^2) ≤ ∑ i ∈ J, (H i).card^2 :=
  sum_le_sum fun i _ => Nat.pow_le_pow_left (receiver_count H e i) _

end
end ListEFL.Higher
end HigherUses

section HigherHeld
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}
variable {V : Type} [Fintype V] [DecidableEq V] (e : V ↪ Fin n)
variable {A B : Type} [DecidableEq A] [DecidableEq B]
  (Y : Finset A) (K : A → Finset B) (v : A → B → V) (W : A → B → Finset C)
  {a D r l w : ℕ}

structure Agenda (t N d m b h g q : ℕ) : Prop extends Order H X J t N d where
  restrictions : Restrictions H X J deny N
  length : ∀ i ∈ J, m ≤ (L i).card
  bound : ∀ i ∈ J, (H i).card ≤ b
  threshold : 0 < h
  mass : (∑ i ∈ J, (H i).card) ≤ g*h
  slack : 5*(q+g)+4*N ≤ 5*m
  positive : 0 < q

structure Reserve (t m b h q a D r l w : ℕ) : Prop where
  length : ∀ x ∈ Y, ∀ i ∈ K x, (W x i).card = m
  pair : ∀ x ∈ Y, ∀ y, ((K x).filter fun i => v x i = y).card ≤ t
  mean : 2*(∑ i ∈ J, (H i).card) ≤ q*a
  variance : 8*Y.card*(∑ i ∈ J, (H i).card^2) ≤ q*a^2
  local_bound : ∀ y, (star H J (e y)).card + 2*Y.card*t ≤ l
  colour_bound : t*((h+b)+2*Y.card) ≤ w
  room : ∀ x ∈ Y, D+w+l+r ≤ (K x).card
  thin : r+t*a+t*Y.card < D
  large : 2*m*l+l*D ≤ r*D

theorem colour [Nonempty C] (ha : Agenda H X J L deny t N d m b h g q) :
    ∃ f, Good H J L f deny h b := by
  let ok := fun S f => Good H S L f deny h b
  have he := enough H X J L deny ha.toOrder ha.restrictions ha.length ha.bound
    ha.threshold ha.mass ha.slack
  have h₀ : ∃ f, ok ∅ f := ⟨fun _ => Classical.choice ‹Nonempty C›,empty H L _ deny _ _⟩
  obtain ⟨f,hf,_⟩ := Weighted.greedy J (fun _ => 0) (fun (_ : Unit) _ _ => 0) _
    ok ha.positive h₀ he (by simp) (by simp)
  exact ⟨f,hf⟩

/-- Choose the higher colours so that the held stars can still be
completed after any permitted choice of additional centre uses. -/
theorem with_held [Nonempty C] (ha : Agenda H X J L deny t N d m b h g q)
    (hr : Reserve H J e Y K v W t m b h q a D r l w) :
    ∃ f, Good H J L f deny h b ∧
      ∀ Z : A → Finset C, (∀ x ∈ Y, (Z x).card + (K x).card ≤ m) →
      ∃ F : A → B → C, (∀ x ∈ Y, Set.InjOn (F x) (K x)) ∧
        (∀ x ∈ Y, ∀ i ∈ K x, F x i ∈ W x i ∧ F x i ∉ Z x ∧
          F x i ∉ Held.uses J (receivers H e) f (v x i)) ∧
        Held.Compatible Y K v F := by
  let ok := fun S f => Good H S L f deny h b
  have he := enough H X J L deny ha.toOrder ha.restrictions ha.length ha.bound
    ha.threshold ha.mass ha.slack
  have h₀ : ∃ f, ok ∅ f := ⟨fun _ => Classical.choice ‹Nonempty C›,empty H L _ deny _ _⟩
  refine Held.together Y K v W J (receivers H e) (rank H X) ok ha.positive h₀ he
    hr.length hr.pair ?_ ?_ ?_ ?_ hr.room hr.thin hr.large
  · exact (Nat.mul_le_mul_left _ (total H J e)).trans hr.mean
  · exact (Nat.mul_le_mul_left _ (squares H J e)).trans hr.variance
  · intro f _ y; exact (Nat.add_le_add_right (user_size H J f e y) _).trans (hr.local_bound y)
  · intro f hf c
    have hc := (user_count H J f e c).trans (hf.cap c)
    exact (Nat.mul_le_mul_left t (Nat.add_le_add_right hc _)).trans hr.colour_bound

end
end ListEFL.Higher
end HigherHeld

section HigherCharge
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}
variable (G : Finset C) (R : Fin n → Finset C)

def charge (i : I) (c : C) := ∑ y ∈ H i \ X,
  if c ∈ G then 1 else if c ∈ R y then 2 else 0

def forbidden (i : I) := univ.filter fun c => ∀ y ∈ H i \ X, c ∈ R y

def prevent (N : ℕ) (i : I) : Finset C := by
  classical
  exact if limited H X S (N := N) i then forbidden H X R i else ∅

omit [DecidableEq I] [Fintype C] in
theorem price (i : I) (c : C) : charge H X G R i c ≤ 2*outside H X i := by
  have hh := sum_le_sum (s := H i \ X) fun y _ =>
    (show (if c ∈ G then 1 else if c ∈ R y then 2 else 0) ≤ 2 by split_ifs <;> decide)
  rwa [sum_const,Nat.nsmul_eq_mul,mul_comm] at hh

omit [DecidableEq I] in
theorem excluded {i : I} {c : C} (hr : 2 ≤ outside H X i) (hc : c ∉ forbidden H X R i) :
    charge H X G R i c + 2 ≤ 2*outside H X i := by
  by_cases hg : c ∈ G
  · simp [charge,hg,outside]
    unfold outside at hr; omega
  have hn : ¬ ∀ y ∈ H i \ X, c ∈ R y := fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩)
  push Not at hn
  obtain ⟨y,hy,hn⟩ := hn
  have hh := sum_le_sum (s := (H i \ X).erase y) fun z _ =>
    (show (if c ∈ G then 1 else if c ∈ R z then 2 else 0) ≤ 2 by split_ifs <;> decide)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem hy] at hh
  unfold charge
  rw [← add_sum_erase (H i \ X) _ hy,ite_eq_right hg,ite_eq_right hn]
  unfold outside at *
  omega

omit [DecidableEq I] in
theorem prevention (hr : ∀ y ∉ X, 100*(R y).card ≤ 51*N) :
    Restrictions H X J (fun S => prevent H X S R N) N := by
  classical
  intro S _ i _ _
  simp only [prevent]
  split
  next hl =>
    right
    have hc := partition H X i
    have hh : 0 < (H i \ X).card := by
      change 0 < outside H X i
      have := hl.1; have := hl.2.1; omega
    obtain ⟨y,hy⟩ := card_pos.mp hh
    have hs : forbidden H X R i ⊆ R y := fun c h => (mem_filter.mp h).2 y hy
    exact ⟨hl,(Nat.mul_le_mul_left 100 (card_le_card hs)).trans (hr y (mem_sdiff.mp hy).2)⟩
  next => left; simp

omit [DecidableEq I] in
theorem tight (hf : Good H J L f (fun S => prevent H X S R N) h b) {i : I}
    (hi : i ∈ J) (hx : inside H X i = 0) (hu : outside H X i = 3) :
    charge H X G R i (f i) ≤ 4 := by
  classical
  obtain ⟨j,_,rfl,T,_,_,hc⟩ := hf.history (fun j => j = i) ⟨i,hi,rfl⟩
  have he : limited H X T (N := N) j := by
    have hh := partition H X j
    refine ⟨by omega,by omega,?_⟩
    intro x hx'
    have : 0 < inside H X j := card_pos.mpr ⟨x,hx'⟩
    omega
  simp only [prevent,he,ite_true] at hc
  have := excluded H X G R (by omega : 2 ≤ outside H X j) hc
  omega

end
end ListEFL.Higher
end HigherCharge

section HigherSavings
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}
variable (G : Finset C) (R : Fin n → Finset C)

def late (x y z : ℕ) := x = 1 ∧ y = 2 ∧ 2 < z
def early (x y z : ℕ) := x = 1 ∧ ¬ late x y z
instance (x y z : ℕ) : Decidable (late x y z) := by unfold late; infer_instance
instance (x y z : ℕ) : Decidable (early x y z) := by unfold early; infer_instance

theorem saving_bound {x y z : ℕ}
    (h : 3 ≤ x+y ∨ (x = 2 ∧ y = 0))
    (hz : z ≤ 2*y) (ht : x = 0 → y = 3 → z ≤ 4) :
    (x+y)*(x+y-1) + 20*z + (if early x y z then 24 else 0) ≤
      20*(y*(y-1)+x*y) + 10*(x*(x-1)) + (if late x y z then 6 else 0) := by
  have hs : (x+y)*(x+y-1) + (x+y) = (x+y)*(x+y) := by
    rw [← Nat.mul_succ,show (x+y-1).succ = x+y by omega]
  have hy : y*(y-1)+y = y*y := by
    by_cases hn : y = 0
    · simp [hn]
    · rw [← Nat.mul_succ,show (y-1).succ = y by omega]
  have hx : x*(x-1)+x = x*x := by
    by_cases hn : x = 0
    · simp [hn]
    · rw [← Nat.mul_succ,show (x-1).succ = x by omega]
  by_cases h₀ : x = 0
  · subst x
    by_cases h₁ : y = 3
    · subst y; have := ht rfl rfl; simp [late,early]; omega
    · have h₂ : 4 ≤ y := by omega
      rw [ite_eq_right (by simp [early]),ite_eq_right (by simp [late])]
      nlinarith only [hs,hy,hx,hz,Nat.mul_le_mul_right y h₂,Nat.zero_le y]
  by_cases h₁ : x = 1
  · subst x
    by_cases h₂ : y = 2
    · subst y; by_cases hd : 2 < z <;> simp [early,late,hd] <;> omega
    · have h₃ : 3 ≤ y := by omega
      rw [ite_eq_left (by simp [early,late,h₂]),ite_eq_right (by simp [late,h₂])]
      nlinarith only [hs,hy,hx,hz,Nat.mul_le_mul_right y h₃,h₃]
  have h₂ : 2 ≤ x := by omega
  rw [ite_eq_right (by simp [early,h₁]),ite_eq_right (by simp [late,h₁])]
  have h₃ := Nat.mul_le_mul_right x h₂
  have h₄ := Nat.mul_le_mul_right y h₂
  have h₅ : 4*y ≤ 9*(x*(x-1))+19*(y*(y-1)) := by
    by_cases he : y ≤ 1
    · nlinarith only [h₃,hx,h₂,he,Nat.zero_le (y*(y-1))]
    · have he' : 2 ≤ y := by omega
      nlinarith only [hy,Nat.mul_le_mul_right y he',he',Nat.zero_le (x*(x-1))]
  linarith only [hs,hy,hx,hz,h₄,h₅]

def after (i : I) := late (inside H X i) (outside H X i) (charge H X G R i (f i))
def before (i : I) := early (inside H X i) (outside H X i) (charge H X G R i (f i))

instance (i : I) : Decidable (after H X f G R i) := by unfold after; infer_instance
instance (i : I) : Decidable (before H X f G R i) := by unfold before; infer_instance

def earlyRows := J.filter (before H X f G R)
def lateRows := J.filter (after H X f G R)

def budget (i : I) := outside H X i*(outside H X i-1)+inside H X i*outside H X i

omit [DecidableEq I] in
theorem single_bound (h₀ : Order H X J t N d)
    (hf : Good H J L f (fun S => prevent H X S R N) h b) {i : I} (hi : i ∈ J) :
    (H i).card*((H i).card-1) + 20*charge H X G R i (f i) +
      (if early (inside H X i) (outside H X i) (charge H X G R i (f i)) then 24 else 0) ≤
      20*budget H X i + 10*(inside H X i*(inside H X i-1)) +
      (if late (inside H X i) (outside H X i) (charge H X G R i (f i)) then 6 else 0) := by
  have he := partition H X i
  rw [← he]
  refine saving_bound ?_ (price H X G R _ _) (tight H X J L f G R hf hi)
  rw [he]
  rcases h₀.size i hi with h'|⟨h₁,h₂⟩
  · exact Or.inl h'
  · right
    simp [inside,outside,inter_eq_left.mpr h₂,sdiff_eq_empty_iff_subset.mpr h₂,h₁]

end
end ListEFL.Higher
end HigherSavings

section HigherLate
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}
variable (G : Finset C) (R : Fin n → Finset C)

omit [DecidableEq I] [Fintype C] in
theorem earlier_count (hc : CodegreeLE H J t) (hs : S ⊆ J) {x : Fin n} (hx : x ∈ X)
    (he : ∀ j ∈ S, ¬ (x ∈ H j ∧ after H X f G R j)) :
    (star H S x).card ≤ (star H (earlyRows H X J f G R) x).card + X.card*t := by
  have hh := sum_le_sum (s := star H S x) (f := fun _ => 1) (g := fun j =>
    (if before H X f G R j then 1 else 0) + (inside H X j - 1)) (by
      intro j hj
      obtain ⟨hj,hx'⟩ := mem_star.mp hj
      have hn : 0 < inside H X j := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx',hx⟩⟩
      by_cases ht : inside H X j = 1
      · have hb : before H X f G R j := ⟨ht,fun ha => he j hj ⟨hx',ha⟩⟩
        rw [ite_eq_left hb]; omega
      · omega)
  rw [sum_add_distrib,← sum_filter] at hh
  simp only [sum_const,smul_eq_mul,mul_one] at hh
  refine hh.trans (Nat.add_le_add (card_le_card ?_) ((sum_le_sum_of_subset
    (filter_subset_filter (fun j => x ∈ H j) hs)).trans (pair_load H X J hc x)))
  intro j hj
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  obtain ⟨hj,hx'⟩ := mem_star.mp hj
  exact mem_star.mpr ⟨mem_filter.mpr ⟨hs hj,hb⟩,hx'⟩

omit [DecidableEq I] in
theorem first_late (h₀ : Order H X J t N d)
    (hf : Good H J L f (fun S => prevent H X S R N) h b)
    {x : Fin n} (hx : x ∈ X) (ha : (star H (lateRows H X J f G R) x).Nonempty) :
    N < 5*(star H (earlyRows H X J f G R) x).card := by
  obtain ⟨j,hj⟩ := ha
  obtain ⟨hj,hx'⟩ := mem_star.mp hj
  obtain ⟨hj,ha⟩ := mem_filter.mp hj
  obtain ⟨i,_,⟨hi,hi₁,hi₂,hi₃⟩,T,hT,hprev,hn⟩ :=
    hf.history (fun i => x ∈ H i ∧ after H X f G R i) ⟨j,hj,hx',ha⟩
  have hcount := earlier_count H X J T f G R h₀.pair hT hx hprev
  have ht : N < 4*(star H T x).card := by
    by_contra! hs
    have hl : limited H X T (N := N) i := by
      have := partition H X i
      refine ⟨by omega,by omega,?_⟩
      intro y hy
      have hxy : (H i ∩ X).card ≤ 1 := hi₁.le
      rwa [card_le_one.mp hxy y hy x (mem_inter.mpr ⟨hi,hx⟩)]
    simp only [prevent,hl,ite_true] at hn
    have := excluded H X G R hi₂.ge hn
    omega
  have := h₀.small
  omega

omit [DecidableEq I] in
theorem amortize (h₀ : Order H X J t N d)
    (hf : Good H J L f (fun S => prevent H X S R N) h b) {x : Fin n} (hx : x ∈ X) :
    (star H (lateRows H X J f G R) x).card ≤
      4*(star H (earlyRows H X J f G R) x).card := by
  by_cases ha : (star H (lateRows H X J f G R) x).Nonempty
  · have hm := first_late H X J L f G R h₀ hf hx ha
    have hs : star H (lateRows H X J f G R) x ⊆ star H J x :=
      filter_subset_filter _ (filter_subset _ _)
    have hc : (∑ i ∈ star H (lateRows H X J f G R) x, ((H i).card-1)) ≤ N :=
      (sum_le_sum_of_subset hs).trans ((h₀.pair.star_capacity x).trans (by
        rw [mul_comm]; exact (Nat.mul_le_mul_right _ (Nat.sub_le n 1)).trans h₀.total))
    have he (i) (hi : i ∈ star H (lateRows H X J f G R) x) : (H i).card-1 = 2 := by
      have hh : after H X f G R i := (mem_filter.mp (mem_star.mp hi).1).2
      rw [← partition H X i,hh.1,hh.2.1]
    rw [sum_congr rfl he,sum_const,smul_eq_mul] at hc
    omega
  · simp [not_nonempty_iff_eq_empty.mp ha]

omit [DecidableEq I] in
theorem one_each (he : ∀ i ∈ S, inside H X i = 1) :
    ∑ x ∈ X, (star H S x).card = S.card := by
  have hc := sum_cards_by_columns S (fun i => H i ∩ X) X (fun _ _ => inter_subset_right)
  have hs : (∑ i ∈ S, (H i ∩ X).card) = S.card := by
    rw [sum_congr rfl (show ∀ i ∈ S, (H i ∩ X).card = 1 from he)]
    simp
  rw [← hs,hc]
  exact sum_congr rfl fun x hx => by simp [star,hx]

omit [DecidableEq I] in
theorem late_count (h₀ : Order H X J t N d)
    (hf : Good H J L f (fun S => prevent H X S R N) h b) :
    (lateRows H X J f G R).card ≤ 4*(earlyRows H X J f G R).card := by
  have hh := sum_le_sum (s := X) fun _ hx => amortize H X J L f G R h₀ hf hx
  rwa [← mul_sum,one_each H X _ (fun _ hi => (mem_filter.mp hi).2.1),
    one_each H X _ (fun _ hi => (mem_filter.mp hi).2.1)] at hh

end
end ListEFL.Higher
end HigherLate

section Truncation
/-! # Complement counts for large edge copies -/
namespace ListEFL.Large
open Finset
variable {I : Type} {n t s : ℕ} {E : I → Finset (Fin n)} {A H J : Finset I}

/-- Copies from A not containing x. -/
def misses (E : I → Finset (Fin n)) (A : Finset I) (x : Fin n) : ℕ :=
  (A.filter fun i => x ∉ E i).card

def both (E : I → Finset (Fin n)) (A : Finset I) (x y : Fin n) : ℕ :=
  (A.filter fun i => x ∈ E i ∧ y ∈ E i).card

theorem pair_bound (hc : CodegreeLE E J t) (ha : A ⊆ J) (hh : H ⊆ J) (hd : Disjoint A H)
    {x y : Fin n} (hne : x ≠ y) :
    A.card + both E H x y ≤ misses E A x + misses E A y + t := by
  classical
  let p := fun i => x ∈ E i ∧ y ∈ E i
  have hs : A ⊆ (A.filter (fun i => x ∉ E i)) ∪ (A.filter (fun i => y ∉ E i)) ∪
      A.filter p := by
    intro i hi
    simp only [mem_union,mem_filter,p,hi]
    tauto
  have hc₁ : A.card ≤ misses E A x + misses E A y + (A.filter p).card :=
    (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have he : (A.filter p).card + (H.filter p).card ≤ t := by
    rw [← card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _)), ← filter_union]
    exact (card_le_card (filter_subset_filter p (union_subset ha hh))).trans (hc x y hne)
  change A.card + (H.filter p).card ≤ _
  omega

theorem pair_truncated (hc : CodegreeLE E J t) (ha : A ⊆ J) (hh : H ⊆ J) (hd : Disjoint A H)
    (hs : A.card + H.card ≤ s + t) {x y : Fin n} (hne : x ≠ y) :
    A.card + both E H x y ≤ min s (misses E A x) + min s (misses E A y) + t := by
  have h := pair_bound hc ha hh hd hne
  have h' : both E H x y ≤ H.card := card_le_card (filter_subset _ _)
  omega

theorem pair_count (E : I → Finset (Fin n)) (H : Finset I) (W : Finset (Fin n)) :
    (∑ x ∈ W, ∑ y ∈ W.erase x, both E H x y) =
      ∑ i ∈ H, (W ∩ E i).card * ((W ∩ E i).card - 1) := by
  classical
  have he (x y) : both E H x y = ∑ i ∈ H, if x ∈ E i ∧ y ∈ E i then (1:ℕ) else 0 := by
    rw [← sum_filter]
    simp [both]
  simp_rw [he]
  rw [show (∑ x ∈ W, ∑ y ∈ W.erase x, ∑ i ∈ H,
      if x ∈ E i ∧ y ∈ E i then (1:ℕ) else 0) =
      ∑ x ∈ W, ∑ i ∈ H, ∑ y ∈ W.erase x,
      if x ∈ E i ∧ y ∈ E i then (1:ℕ) else 0 from sum_congr rfl (fun _ _ => sum_comm)]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hx (x : Fin n) (hw : x ∈ W) :
      (∑ y ∈ W.erase x, if x ∈ E i ∧ y ∈ E i then (1:ℕ) else 0) =
      if x ∈ E i then (W ∩ E i).card - 1 else 0 := by
    by_cases h : x ∈ E i
    · have h' : W.erase x ∩ E i = (W ∩ E i).erase x := by ext; simp
      simp only [h,true_and,ite_true,sum_ite_mem,h',sum_const,smul_eq_mul,mul_one,
        card_erase_of_mem (mem_inter.mpr ⟨hw,h⟩)]
    · simp [h]
  rw [sum_congr rfl hx,sum_ite_mem,sum_const,smul_eq_mul]

private theorem sum_endpoints (W : Finset (Fin n)) (d : Fin n → ℕ) :
    (∑ x ∈ W, ∑ y ∈ W.erase x, (d x + d y)) =
      2 * (W.card - 1) * ∑ x ∈ W, d x := by
  have hw (x : Fin n) (hx : x ∈ W) :
      (∑ y ∈ W.erase x, (d x + d y)) = (W.card - 1) * d x + ∑ y ∈ W.erase x, d y := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hx]
  have hswap : (∑ x ∈ W, ∑ y ∈ W.erase x, d y) = (∑ x ∈ W, ∑ _y ∈ W.erase x, d x) := by
    have h (x) : W.erase x = W.filter fun y => y ≠ x := by ext; simp [and_comm]
    simp_rw [h,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [eq_comm]
  rw [sum_congr rfl hw, sum_add_distrib, hswap]
  have he (x) (hx : x ∈ W) : (∑ _y ∈ W.erase x, d x) = (W.card - 1) * d x := by
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx]
  rw [sum_congr rfl he, ← mul_sum]
  ring

/-- Exact finite version of the truncated count. The term for the H-edges
has no error, even for a single such edge. -/
theorem truncated_count (hc : CodegreeLE E J t) (ha : A ⊆ J) (hh : H ⊆ J) (hd : Disjoint A H)
    (hs : A.card + H.card ≤ s + t) (W : Finset (Fin n)) :
    W.card * (W.card - 1) * A.card +
      (∑ i ∈ H, (W ∩ E i).card * ((W ∩ E i).card - 1)) ≤
      2 * (W.card - 1) * (∑ x ∈ W, min s (misses E A x)) + W.card * (W.card - 1) * t := by
  have h := sum_le_sum (s := W) fun x _ => sum_le_sum (s := W.erase x) fun y hy =>
    pair_truncated hc ha hh hd hs (mem_erase.mp hy).1.symm
  have hconst (a : ℕ) : (∑ x ∈ W, ∑ _y ∈ W.erase x, a) = W.card * (W.card - 1) * a := by
    rw [mul_assoc, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [sum_const, smul_eq_mul, card_erase_of_mem hx]
  have hdis (f g : Fin n → Fin n → ℕ) :
      (∑ x ∈ W, ∑ y ∈ W.erase x, (f x y + g x y)) =
      (∑ x ∈ W, ∑ y ∈ W.erase x, f x y) + ∑ x ∈ W, ∑ y ∈ W.erase x, g x y := by
    simp only [sum_add_distrib]
  rw [hdis (fun _ _ => A.card) (both E H),hdis (fun x y => min s (misses E A x) +
    min s (misses E A y)) (fun _ _ => t),hconst, hconst, pair_count,
    sum_endpoints W (fun x => min s (misses E A x))] at h
  exact h

end ListEFL.Large
end Truncation

section HigherSum
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}
variable (G : Finset C) (R : Fin n → Finset C)

omit [DecidableEq I] in
theorem internal (hc : CodegreeLE H J t) :
    ∑ i ∈ J, inside H X i * (inside H X i - 1) ≤ X.card*(X.card-1)*t := by
  simp only [inside,inter_comm _ X]
  rw [← Large.pair_count]
  have hs := sum_le_sum (s := X) fun x _ =>
    sum_le_sum (s := X.erase x) fun y hy =>
      (show Large.both H J x y ≤ t from hc x y (mem_erase.mp hy).1.symm)
  refine hs.trans_eq ?_
  rw [mul_assoc,← smul_eq_mul,← sum_const]
  exact sum_congr rfl fun x hx => by rw [sum_const,smul_eq_mul,card_erase_of_mem hx]

def pairs (i : I) := (H i).card*((H i).card-1)

omit [DecidableEq I] in
theorem savings_exact (h₀ : Order H X J t N d)
    (hf : Good H J L f (fun S => prevent H X S R N) h b) :
    (∑ i ∈ J, pairs H i) + 20*(∑ i ∈ J, charge H X G R i (f i)) ≤
      20*(∑ i ∈ J, budget H X i) + 10*(∑ i ∈ J, inside H X i*(inside H X i-1)) := by
  have hh := sum_le_sum (s := J) fun _ hi => single_bound H X J L f G R h₀ hf hi
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,smul_eq_mul] at hh
  change (∑ i ∈ J, pairs H i) + 20*(∑ i ∈ J, charge H X G R i (f i)) +
      (earlyRows H X J f G R).card * 24 ≤
      20*(∑ i ∈ J, budget H X i) + 10*(∑ i ∈ J, inside H X i*(inside H X i-1)) +
      (lateRows H X J f G R).card*6 at hh
  have := late_count H X J L f G R h₀ hf
  omega

omit [DecidableEq I] in
theorem pred_square (x : ℕ) : x*(x-1)+x = x*x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [← Nat.mul_succ,show (x-1).succ = x by omega]

omit [DecidableEq I] in
theorem budget_eq (i : I) : budget H X i = outside H X i*((H i).card-1) := by
  unfold budget
  by_cases hy : outside H X i = 0
  · simp [hy]
  rw [← partition H X i, Nat.add_sub_assoc (by omega : 1 ≤ outside H X i)]
  ring

omit [DecidableEq I] in
theorem budget_twice (i : I) :
    2*budget H X i + inside H X i*(inside H X i-1) =
    pairs H i + outside H X i*(outside H X i-1) := by
  unfold pairs budget
  rw [← partition H X i]
  have he := pred_square (inside H X i + outside H X i)
  linarith only [he,pred_square (inside H X i),pred_square (outside H X i)]

omit [DecidableEq I] in
theorem outside_eq (i : I) : outside H X i = inside H Xᶜ i := by
  rw [outside,inside,sdiff_eq_inter_compl]

omit [DecidableEq I] in
theorem budget_le (hc : CodegreeLE H J t) :
    ∑ i ∈ J, budget H X i ≤ Xᶜ.card*(t*(n-1)) := by
  have hs := sum_le_sum (s := Xᶜ) fun x _ => hc.star_capacity x
  rw [sum_const, smul_eq_mul] at hs
  simp only [star,sum_filter] at hs
  rw [sum_comm] at hs
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hs
  intro i _
  rw [sum_ite_mem, sum_const,smul_eq_mul,inter_comm,budget_eq,outside_eq,inside]

end
end ListEFL.Higher
end HigherSum

section HigherVacancies
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}
variable (G : Finset C) (R : Fin n → Finset C)

omit [DecidableEq I] in
theorem full_positions (hc : CodegreeLE H S t) :
    20*(∑ i ∈ S, budget H X i) + 2*(t*n.choose 2) ≤
      20*(Xᶜ.card*(t*(n-1))) + (∑ i ∈ S, pairs H i) + X.card*(X.card-1)*t := by
  have hu := budget_le H X S hc
  have hi := internal H Xᶜ S hc
  simp_rw [← outside_eq] at hi
  have ha := sum_congr (s₁ := S) rfl fun i _ => budget_twice H X i
  rw [sum_add_distrib, sum_add_distrib,← mul_sum] at ha
  have hcap : 2*(t*n.choose 2) + Xᶜ.card*(Xᶜ.card-1)*t =
      2*(Xᶜ.card*(t*(n-1))) + X.card*(X.card-1)*t := by
    have hh : 2*n.choose 2 = n*(n-1) := by
      rw [mul_comm,Nat.choose_two_right, Nat.div_mul_cancel (Nat.two_dvd_mul_sub_one _)]
    have hn : X.card + Xᶜ.card = n := by rw [card_add_card_compl,Fintype.card_fin]
    by_cases h : n = 0
    · have hx : X.card = 0 := by omega
      have hy : Xᶜ.card = 0 := by omega
      simp [hx,hy,h]
    have hs : (n - 1).succ = n := by omega
    have ht : Xᶜ.card*(n-1)+ Xᶜ.card = Xᶜ.card*n := by rw [← Nat.mul_succ, hs]
    have hk : n*(n-1)+Xᶜ.card*(Xᶜ.card-1) =
        2*(Xᶜ.card*(n-1))+ X.card*(X.card-1) := by
      linarith only [pred_square n,pred_square X.card,pred_square Xᶜ.card,ht,hn,
        congrArg (fun a => a*a) hn,congrArg (Xᶜ.card * ·) hn]
    rw [mul_left_comm,hh]
    linarith only [congrArg (· * t) hk]
  omega

def graphCost (i : I) := if (H i).card = 2 then outside H X i else 0
def graphCredit (i : I) := if (H i).card = 2 then 2 else 0

omit [DecidableEq I] in
theorem uncharged (i : I) : pairs H i + 20*graphCost H X i ≤
    20*budget H X i + 10*(inside H X i*(inside H X i-1)) + graphCredit H i := by
  have hh := budget_twice H X i
  unfold graphCost graphCredit
  by_cases he : (H i).card = 2
  · rw [ite_eq_left he,ite_eq_left he,budget_eq,pairs,he]
    omega
  · rw [ite_eq_right he,ite_eq_right he]
    omega

omit [DecidableEq I] in
theorem graph_total :
    (∑ i ∈ S, graphCost H X i) = ∑ i ∈ graphRows H S, outside H X i ∧
    (∑ i ∈ S, graphCredit H i) = 2*(graphRows H S).card := by
  simp only [graphRows,graphCost,graphCredit,← sum_filter,sum_const,smul_eq_mul,mul_comm,and_self]

omit [DecidableEq I] in
theorem internal_cost (h₀ : Order H X J t N d) :
    (∑ i ∈ J, graphCost H X i) = 0 := by
  refine sum_eq_zero fun i hi => ?_
  rcases h₀.size i hi with he|⟨_,hs⟩
  · simp [graphCost,show (H i).card ≠ 2 by omega]
  · simp [graphCost,outside,sdiff_eq_empty_iff_subset.mpr hs]

end
end ListEFL.Higher
end HigherVacancies

section HigherMissing
namespace ListEFL.Higher
open Finset
noncomputable section
variable {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] {n : ℕ}
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J S : Finset I)
    {t N d k : ℕ}
variable (L : I → Finset C) (f : I → C) (deny : Finset I → I → Finset C)
    {m q b h g : ℕ}
variable (G : Finset C) (R : Fin n → Finset C)

theorem combined_cost (h₀ : Order H X J t N d)
    (hf : Good H J L f (fun S => prevent H X S R N) h b) (hs : J ⊆ S) :
    (∑ i ∈ S, pairs H i) + 20*(∑ i ∈ J, charge H X G R i (f i)) +
    20*(∑ i ∈ S, graphCost H X i) ≤
    20*(∑ i ∈ S, budget H X i) + 10*(∑ i ∈ S, inside H X i*(inside H X i-1)) +
      (∑ i ∈ S, graphCredit H i) := by
  have hh := savings_exact H X J L f G R h₀ hf
  have ho := sum_le_sum (s := S \ J) fun i _ => uncharged H X i
  simp only [sum_add_distrib, ← mul_sum] at ho
  have he := internal_cost H X J h₀
  rw [← sum_sdiff hs (f := pairs H), ← sum_sdiff hs (f := graphCost H X),
    ← sum_sdiff hs (f := budget H X),
    ← sum_sdiff hs (f := fun i => inside H X i*(inside H X i-1)),
    ← sum_sdiff hs (f := graphCredit H)]
  omega

/-- The doubled higher charge and the full ordinary-end graph cost,
with a saving proportional to all missing two-edge copies. -/
theorem missing_bound (hc : CodegreeLE H S t) (h₀ : Order H X J t N d)
    (hf : Good H J L f (fun T => prevent H X T R N) h b) (hs : J ⊆ S) :
    20*(∑ i ∈ J, charge H X G R i (f i)) +
      20*(∑ i ∈ graphRows H S, outside H X i) + 2*missing H S t ≤
      20*(Xᶜ.card*(t*(n-1))) + 11*(X.card*(X.card-1)*t) := by
  have ha := combined_cost H X J S L f G R h₀ hf hs
  rw [(graph_total H X S).1,(graph_total H X S).2] at ha
  have hp := full_positions H X S hc
  have hi := internal H X S hc
  have hg : (graphRows H S).card ≤ t*n.choose 2 := by
    have hgc : CodegreeLE H (graphRows H S) t :=
      fun x y hxy => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hc x y hxy)
    exact hgc.edge_bound fun _ hi => (mem_filter.mp hi).2.ge
  unfold missing
  omega

end
end ListEFL.Higher
end HigherMissing

section HoldSwap
namespace ListEFL.Hold
open Finset
noncomputable section
variable {A V : Type} [Fintype A] [DecidableEq V] (S B : Finset V)
    (f : A → V → ℕ) {b K e : ℕ}

def dev (b : ℕ) (x : A) : ℝ :=
  S.card * (∑ v ∈ B, (f x v:ℝ)) - b * (∑ v ∈ S, (f x v:ℝ))

def energy (b : ℕ) := ∑ x, dev S B f b x ^ 2

omit [Fintype A] in
theorem swap_dev (b : ℕ) {v w : V} (hv : v ∈ B) (hw : w ∉ B) (x : A) :
    dev S (insert w (B.erase v)) f b x =
      dev S B f b x - S.card * ((f x v:ℝ) - f x w) := by
  unfold dev
  rw [sum_insert (fun h => hw (mem_of_mem_erase h))]
  have h := add_sum_erase B (fun y => (f x y:ℝ)) hv
  rw [← h]; ring

theorem exchange (hs : 0 < S.card) (hf : ∀ x v, v ∈ S → f x v ≤ K)
    (hb : B ⊆ S) (hsize : B.card = b)
    (hmin : ∀ T ⊆ S, T.card = b → energy S B f b ≤ energy S T f b)
    (v : V) (hv : v ∈ B) (w : V) (hw : w ∈ S \ B) :
    (∑ x, 2*dev S B f b x*((f x v:ℝ) - f x w)) ≤
      Fintype.card A * (S.card * (K:ℝ)^2) := by
  obtain ⟨hw,hn⟩ := mem_sdiff.mp hw
  let T := insert w (B.erase v)
  have ht : T ⊆ S := insert_subset hw ((erase_subset _ _).trans hb)
  have he : T.card = b := by
    rw [show T = insert w (B.erase v) by rfl,
      card_insert_of_notMem (fun h => hn (mem_of_mem_erase h)),card_erase_add_one hv,hsize]
  have hh := hmin T ht he
  have h (x : A) (_ : x ∈ univ) :
      dev S T f b x ^ 2 + S.card*(2*dev S B f b x*((f x v:ℝ) - f x w)) ≤
      dev S B f b x ^ 2 + (S.card:ℝ)^2 * K^2 := by
    have h₁ : (f x v:ℝ) ≤ K := by exact_mod_cast hf x v (hb hv)
    have h₂ : (f x w:ℝ) ≤ K := by exact_mod_cast hf x w hw
    have h₃ : ((f x v:ℝ) - f x w)^2 ≤ (K:ℝ)^2 := by
      have h₄ := Nat.cast_nonneg (α := ℝ) (f x v)
      have h₅ := Nat.cast_nonneg (α := ℝ) (f x w)
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ K-((f x v:ℝ)-f x w))
        (by linarith : (0:ℝ) ≤ K+((f x v:ℝ)-f x w))]
    unfold T
    rw [swap_dev S B f b hv hn]
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (S.card:ℝ))]
  have hr := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hr
  unfold energy at hh
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by exact_mod_cast hs)
  linarith only [hh,hr]

end
end ListEFL.Hold
end HoldSwap

section HoldEnergy
namespace ListEFL.Hold
open Finset
noncomputable section
variable {A V : Type} [Fintype A] [DecidableEq V] (S B : Finset V)
    (f : A → V → ℕ) {b K e : ℕ}

omit [Fintype A] in
theorem across (hb : B ⊆ S) (hsize : B.card = b) (x : A) :
    (∑ v ∈ B, ∑ w ∈ S \ B, ((f x v:ℝ)-f x w)) = dev S B f b x := by
  simp_rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [← mul_sum]
  have hc : ((S \ B).card:ℝ)+B.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card hb
  have hs := sum_sdiff hb (f := fun v => (f x v:ℝ))
  unfold dev
  rw [← hs,← hc,← hsize]
  ring

theorem total (hb : B ⊆ S) (hsize : B.card = b) :
    (∑ v ∈ B, ∑ w ∈ S \ B, ∑ x, 2*dev S B f b x*((f x v:ℝ)-f x w)) =
      2*energy S B f b := by
  have he (v) (_ : v ∈ B) :
      (∑ w ∈ S \ B, ∑ x, 2*dev S B f b x*((f x v:ℝ)-f x w)) =
      ∑ x, ∑ w ∈ S \ B, 2*dev S B f b x*((f x v:ℝ)-f x w) := sum_comm
  rw [sum_congr rfl he,sum_comm,energy,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [← mul_sum]
  rw [across S B f hb hsize]
  ring

theorem energy_bound (hs : 0 < S.card) (hf : ∀ x v, v ∈ S → f x v ≤ K)
    (hb : B ⊆ S) (hsize : B.card = b)
    (hmin : ∀ T ⊆ S, T.card = b → energy S B f b ≤ energy S T f b) :
    2*energy S B f b ≤ (b:ℝ)*(S.card*((Fintype.card A:ℝ)*(S.card*(K:ℝ)^2))) := by
  have h := sum_le_sum (s := B) fun v hv =>
    sum_le_sum (s := S \ B) fun w hw => exchange S B f hs hf hb hsize hmin v hv w hw
  rw [total S B f hb hsize] at h
  simp only [sum_const,nsmul_eq_mul,hsize] at h
  have hc : ((S \ B).card:ℝ) ≤ S.card := by exact_mod_cast (card_le_card sdiff_subset)
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc
    (by positivity)) (by positivity))

theorem dev_bound (hs : 0 < S.card) (hf : ∀ x v, v ∈ S → f x v ≤ K)
    (hb : B ⊆ S) (hsize : B.card = b)
    (hmin : ∀ T ⊆ S, T.card = b → energy S B f b ≤ energy S T f b)
    (he : b*Fintype.card A*K^2 ≤ e^2) (x : A) :
    dev S B f b x ≤ S.card*(e:ℝ) := by
  have ha : dev S B f b x ^ 2 ≤ energy S B f b :=
    single_le_sum (f := fun y => dev S B f b y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  have ht := energy_bound S B f hs hf hb hsize hmin
  have he' : (b:ℝ)*Fintype.card A*(K:ℝ)^2 ≤ (e:ℝ)^2 := by exact_mod_cast he
  have h₂ : dev S B f b x ^ 2 ≤ (S.card*(e:ℝ))^2 := by
    linarith only [sq_nonneg (dev S B f b x),ha,ht,
      mul_le_mul_of_nonneg_left he' (sq_nonneg (S.card:ℝ))]
  nlinarith [show (0:ℝ) ≤ S.card*(e:ℝ) by positivity]

theorem selection (hs : 0 < S.card) (hf : ∀ x v, v ∈ S → f x v ≤ K)
    (hb : 16*b ≤ S.card) (he : b*Fintype.card A*K^2 ≤ e^2) :
    ∃ B ⊆ S, B.card = b ∧ ∀ x, 16*(∑ v ∈ B, f x v) ≤ (∑ v ∈ S, f x v) + 16*e := by
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (by omega : b ≤ S.card)
  obtain ⟨B,hB,hmin⟩ := exists_min_image (S.powersetCard b) (fun B => energy S B f b)
    ⟨T,mem_powersetCard.mpr ⟨hT,hc⟩⟩
  obtain ⟨hb',hc'⟩ := mem_powersetCard.mp hB
  refine ⟨B,hb',hc',?_⟩
  intro x
  have hh := dev_bound S B f hs hf hb' hc'
    (fun T ht hc => hmin T (mem_powersetCard.mpr ⟨ht,hc⟩)) he x
  unfold dev at hh
  have hs' : (0:ℝ) < S.card := by exact_mod_cast hs
  have hb'' : 16*(b:ℝ) ≤ S.card := by exact_mod_cast hb
  have ht : (0:ℝ) ≤ ∑ v ∈ S, (f x v:ℝ) := by positivity
  have h : 16*(∑ v ∈ B, (f x v:ℝ)) ≤ (∑ v ∈ S, (f x v:ℝ)) + 16*e := by
    apply le_of_mul_le_mul_left _ hs'
    linarith only [hh,mul_le_mul_of_nonneg_right hb'' ht]
  exact_mod_cast h

end
end ListEFL.Hold
end HoldEnergy

section HoldDistance
namespace ListEFL.Hold
open Finset
noncomputable section
variable {A V : Type} [Fintype A] [DecidableEq V] (S B : Finset V)
    (f : A → V → ℕ) {b K e : ℕ}
variable {I C : Type} [Fintype C] [DecidableEq C]
    (J : Finset I) (L R : I → Finset C) (G P Z : Finset C) {o M t : ℕ}

def err (i : I) := distance (L i) (G ∪ P ∪ R i)
def cost := ∑ i ∈ J, err L R G P i

omit [Fintype C] in
theorem distance_symm (U : Finset C) : distance P U = distance U P := by
  unfold distance; omega

theorem tri (U : Finset C) : distance P Z ≤ distance P U + distance U Z := by
  exact_mod_cast distance_triangle P U Z

omit [Fintype C] in
theorem narrow (U : Finset C) :
    ((G ∪ P ∪ U) \ (G ∪ Z ∪ U)) ⊆ P \ Z := by
  intro c h; simp only [mem_sdiff,mem_union] at h ⊢; tauto

theorem point_change (i : I) :
    err L R G Z i ≤ err L R G P i + distance P Z := by
  refine (tri (L i) (G ∪ Z ∪ R i) (G ∪ P ∪ R i)).trans (Nat.add_le_add_left ?_ _)
  exact Nat.add_le_add (card_le_card (narrow G P Z _)) (card_le_card (narrow G Z P _))

omit [Fintype C] in
theorem common_owned (U : Finset C) (hp : Disjoint P G) :
    (P \ Z).card ≤ ((G ∪ P ∪ U) \ (G ∪ Z ∪ U)).card + ((P \ Z) ∩ U).card := by
  have hs : P \ Z ⊆ ((G ∪ P ∪ U) \ (G ∪ Z ∪ U)) ∪ ((P \ Z) ∩ U) := by
    intro c h
    have hg := disjoint_left.mp hp (mem_sdiff.mp h).1
    simp only [mem_sdiff,mem_union,mem_inter] at h ⊢
    tauto
  exact (card_le_card hs).trans (card_union_le _ _)

omit [Fintype C] in
theorem owned (ho : ∀ c, c ∉ G → (J.filter (fun i => c ∈ R i)).card ≤ o)
    (hp : Disjoint P G) : (∑ i ∈ J, ((P \ Z) ∩ R i).card) ≤ (P \ Z).card*o := by
  have he (i) : (P \ Z) ∩ R i = (P \ Z).filter fun c => c ∈ R i := by ext; simp
  have h₁ (i) : ((P \ Z) ∩ R i).card = ∑ c ∈ P \ Z, if c ∈ R i then 1 else 0 := by
    simp [he]
  simp_rw [h₁]
  rw [sum_comm]
  have h := sum_le_sum (s := P \ Z) fun c hc =>
    ho c (disjoint_left.mp hp (mem_sdiff.mp hc).1)
  rw [sum_const,Nat.nsmul_eq_mul] at h
  simpa only [sum_boole,Nat.cast_id] using h

theorem separate (ho : ∀ c, c ∉ G → (J.filter (fun i => c ∈ R i)).card ≤ o)
    (hp : Disjoint P G) (hz : Disjoint Z G) :
    J.card*distance P Z ≤ cost J L R G P + cost J L R G Z + o*distance P Z := by
  have hh (i) (_ : i ∈ J) : distance P Z ≤ err L R G P i + err L R G Z i +
      (((P \ Z) ∩ R i).card + ((Z \ P) ∩ R i).card) := by
    have h : distance P Z ≤ distance (G ∪ P ∪ R i) (G ∪ Z ∪ R i) +
        (((P \ Z) ∩ R i).card + ((Z \ P) ∩ R i).card) := by
      unfold distance
      have := common_owned G P Z (R i) hp
      have := common_owned G Z P (R i) hz
      omega
    have he := tri (G ∪ P ∪ R i) (G ∪ Z ∪ R i) (L i)
    rw [distance_symm _ (L i)] at he
    exact h.trans (Nat.add_le_add_right he _)
  have ht := sum_le_sum hh
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib] at ht
  unfold cost
  have h := Nat.add_le_add (owned J R G P Z ho hp) (owned J R G Z P ho hz)
  rw [← add_mul,mul_comm] at h
  exact ht.trans (Nat.add_le_add_left h _)

end
end ListEFL.Hold
end HoldDistance

section HoldChange
namespace ListEFL.Hold
open Finset
noncomputable section
variable {A V : Type} [Fintype A] [DecidableEq V] (S B : Finset V)
    (f : A → V → ℕ) {b K e : ℕ}
variable {I C : Type} [Fintype C] [DecidableEq C]
    (J : Finset I) (L R : I → Finset C) (G P Z : Finset C) {o M t : ℕ}
variable (v : I → V)

def held := J.filter fun i => v i ∈ B
def rest := J.filter fun i => v i ∉ B

omit [Fintype C] in
theorem card_held (ht : ∀ y, (J.filter (fun i => v i = y)).card ≤ t) :
    (held B J v).card ≤ B.card*t := by
  have h := sum_le_sum (s := B) fun y _ => ht y
  rwa [sum_card_fiberwise_eq_card_filter,sum_const,Nat.nsmul_eq_mul] at h

omit [Fintype C] in
theorem split_cost :
    cost (held B J v) L R G P + cost (rest B J v) L R G P = cost J L R G P :=
  sum_filter_add_sum_filter_not _ _ _

omit [Fintype C] in
theorem bound_cost (hl : ∀ i ∈ J, (L i).card ≤ M)
    (hr : ∀ i ∈ J, G.card + (R i).card ≤ M) (hp : P.card ≤ M) :
    cost J L R G P ≤ J.card*(3*M) := by
  have h (i) (hi : i ∈ J) : err L R G P i ≤ 3*M := by
    have h₁ := card_union_le G P
    have h₂ := card_union_le (G ∪ P) (R i)
    unfold err distance
    have h₃ : (L i \ (G ∪ P ∪ R i)).card ≤ (L i).card := card_le_card sdiff_subset
    have h₄ : ((G ∪ P ∪ R i) \ L i).card ≤ (G ∪ P ∪ R i).card := card_le_card sdiff_subset
    have := hl i hi; have := hr i hi
    omega
  have he := sum_le_sum h
  rwa [sum_const,Nat.nsmul_eq_mul] at he

theorem best (M : ℕ) :
    ∃ P, Disjoint P G ∧ P.card ≤ M ∧
      ∀ Z, Disjoint Z G → Z.card ≤ M → cost J L R G P ≤ cost J L R G Z := by
  classical
  let T := (univ : Finset C).powerset.filter fun Z => Disjoint Z G ∧ Z.card ≤ M
  have hm (Z) : Z ∈ T ↔ Disjoint Z G ∧ Z.card ≤ M := by simp [T]
  obtain ⟨P,hp,hh⟩ := exists_min_image T (cost J L R G) ⟨∅,(hm _).mpr (by simp)⟩
  exact ⟨P,((hm _).mp hp).1,((hm _).mp hp).2,fun Z h₁ h₂ => hh Z ((hm _).mpr ⟨h₁,h₂⟩)⟩

theorem transfer (ht : ∀ y, (J.filter (fun i => v i = y)).card ≤ t)
    (ho : ∀ c, c ∉ G → (J.filter (fun i => c ∈ R i)).card ≤ o)
    (hb : 32*B.card*t + 3*o ≤ 3*J.card)
    (hp : Disjoint P G) (hz : Disjoint Z G)
    (hle : cost J L R G P ≤ cost J L R G Z)
    (he : 16*cost (held B J v) L R G P ≤ cost J L R G P + 16*e) :
    3*cost J L R G Z ≤ 4*(cost (rest B J v) L R G Z + e) := by
  have hs := separate J L R G P Z ho hp hz
  have h₁ := card_held B J v ht
  have h₂ : 16*(held B J v).card*distance P Z ≤ 3*cost J L R G Z := by
    linarith only [Nat.mul_le_mul_right (distance P Z) hb,
      Nat.mul_le_mul_right (distance P Z) h₁,hs,hle]
  have h₃ := sum_le_sum (s := held B J v) fun i _ => point_change L R G P Z i
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h₃
  have h₄ := split_cost B J L R G Z v
  unfold cost at *
  linarith only [h₂,h₃,h₄,hle,he]

end
end ListEFL.Hold
end HoldChange

section HoldAll
namespace ListEFL.Hold
open Finset
noncomputable section
variable {A V : Type} [Fintype A] [DecidableEq V] (S B : Finset V)
    (f : A → V → ℕ) {b K e : ℕ}
variable {I C : Type} [Fintype C] [DecidableEq C] [Fintype V]
  (H : A → Finset I) (L : A → I → Finset C) (R : V → Finset C)
  (G : Finset C) (v : A → I → V) {o t M d : ℕ}

omit [Fintype C] [DecidableEq C] in
theorem counts (J : Finset I) (u : I → V)
    (ht : ∀ y, (J.filter fun i => u i = y).card ≤ t) :
    (held B J u).card + (rest B J u).card = J.card ∧
    (held B J u).card ≤ B.card*t ∧
    (rest B J u).card + B.card*t ≤ Fintype.card V*t := by
  have h : rest B J u = held (univ \ B) J u := by ext; simp [held,rest]
  have hc := card_sdiff_add_card_eq_card (subset_univ B)
  rw [card_univ] at hc
  refine ⟨card_filter_add_card_filter_not _,card_held B J u ht,?_⟩
  rw [h,← hc,add_mul]
  exact Nat.add_le_add_right (card_held _ _ _ ht) _

omit [Fintype C] in
theorem ownership (J : Finset I) (u : I → V)
    (ht : ∀ y, (J.filter fun i => u i = y).card ≤ t)
    (ho : ∀ c, c ∉ G → (univ.filter (fun y => c ∈ R y)).card ≤ o)
    (c) (hc : c ∉ G) : (J.filter (fun i => c ∈ R (u i))).card ≤ o*t := by
  let T := univ.filter fun y => c ∈ R y
  have he : J.filter (fun i => c ∈ R (u i)) = held T J u := by ext; simp [held,T]
  rw [he]
  exact (card_held T J u ht).trans (Nat.mul_le_mul_right _ (ho c hc))

def profile (P : A → Finset C) (x : A) (y : V) :=
  cost ((H x).filter fun i => v x i = y) (L x) (R ∘ v x) G (P x)

omit [Fintype A] [Fintype C] [Fintype V] in
theorem sum_profile (P : A → Finset C) (x : A) :
    (∑ y ∈ B, profile H L R G v P x y) =
    cost (held B (H x) (v x)) (L x) (R ∘ v x) G (P x) :=
  sum_fiberwise_eq_sum_filter _ _ _ _

structure Supply (t M o d b e : ℕ) : Prop where
  nonempty : 0 < S.card
  sample : 16*b ≤ S.card
  budget : b*Fintype.card A*(t*(3*M))^2 ≤ e^2
  rows : ∀ x i, i ∈ H x → (L x i).card ≤ M
  size : ∀ y, G.card + (R y).card ≤ M
  pair : ∀ x y, ((H x).filter fun i => v x i = y).card ≤ t
  owners : ∀ c, c ∉ G → (univ.filter (fun y => c ∈ R y)).card ≤ o
  enough : ∀ x, 32*b*t + 3*(o*t) ≤ 3*(H x).card
  dense : ∀ x, Fintype.card V*t ≤ (H x).card + d

/-- A simultaneous bound for every centre and every choice of its private palette. -/
theorem hold (hs : Supply S H L R G v t M o d b e) :
    ∃ B ⊆ S, B.card = b ∧ ∀ x,
      b*t ≤ (held B (H x) (v x)).card+d ∧
      (rest B (H x) (v x)).card + b*t ≤ Fintype.card V*t ∧
      Fintype.card V*t ≤ (rest B (H x) (v x)).card + b*t + d ∧
      ∀ Z, Disjoint Z G → Z.card ≤ M →
        3*cost (H x) (L x) (R ∘ v x) G Z ≤
        4*(cost (rest B (H x) (v x)) (L x) (R ∘ v x) G Z + e) := by
  choose P hp hsize hm using fun x => best (H x) (L x) (R ∘ v x) G M
  have hf (x y) (_ : y ∈ S) : profile H L R G v P x y ≤ t*(3*M) :=
    (bound_cost _ (L x) (R ∘ v x) G (P x)
      (fun i hi => hs.rows x i (mem_filter.mp hi).1)
      (fun i _ => hs.size (v x i)) (hsize x)).trans (Nat.mul_le_mul_right _ (hs.pair x y))
  obtain ⟨B,hb,he,hval⟩ := selection S (profile H L R G v P) hs.nonempty hf hs.sample hs.budget
  refine ⟨B,hb,he,?_⟩
  intro x
  obtain ⟨hc,h₁,h₂⟩ := counts B (H x) (v x) (hs.pair x)
  rw [he] at h₁ h₂
  have hd := hs.dense x
  refine ⟨by omega,h₂,by omega,?_⟩
  intro Z hz hZ
  refine transfer B (H x) (L x) (R ∘ v x) G (P x) Z (v x) (hs.pair x)
    (ownership R G _ _ (hs.pair x) hs.owners) (by rw [he]; exact hs.enough x)
    (hp x) hz (hm x Z hz hZ) ?_
  have hh := hval x
  rw [sum_profile,sum_profile] at hh
  exact hh.trans (Nat.add_le_add_right
    (sum_le_sum_of_subset (filter_subset _ _)) _)

end
end ListEFL.Hold
end HoldAll
