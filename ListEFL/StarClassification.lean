module

public import ListEFL.PairRounding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section StarOptimum
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}

def value := ∑ i, ∑ c, X i c * (w i c:ℝ)

structure Feasible (q : ℕ) : Prop where
  lower : ∀ i c, 0 ≤ X i c
  upper : ∀ i c, X i c ≤ 1
  listed : ∀ i c, c ∉ L i → X i c = 0
  row : ∀ i, (∑ c, X i c) = q
  col : ∀ c, (∑ i, X i c) ≤ q

structure Optimum (q : ℕ) : Prop extends Feasible L X q where
  best : ∀ Y, Feasible L Y q → value w X ≤ value w Y

omit [DecidableEq I] in
theorem uniform (hq : 0 < q) (hl : ∀ i, Fintype.card I+q ≤ (L i).card) :
    ∃ X, Feasible L X q := by
  let Y i c := if c ∈ L i then (q:ℝ)/(L i).card else 0
  have hm (i) : q ≤ (L i).card := by have := hl i; omega
  have hc (i) : (0:ℝ) < (L i).card := by exact_mod_cast (hq.trans_le (hm i))
  refine ⟨Y,fun i c => ?_,fun i c => ?_,fun i c h => by simp [Y,h],?_,?_⟩
  · unfold Y; split <;> positivity
  · unfold Y; split
    · exact (div_le_one (hc i)).mpr (by exact_mod_cast hm i)
    · exact zero_le_one
  · intro i
    unfold Y
    rw [← sum_filter,show univ.filter (fun c => c ∈ L i) = L i by ext; simp,
      sum_const,nsmul_eq_mul,mul_div_cancel₀ _ (hc i).ne']
  · intro c
    by_cases hi : 0 < Fintype.card I
    · have ht (i) (_ : i ∈ univ) : Y i c ≤ (q:ℝ)/Fintype.card I := by
        unfold Y; split
        · exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hi)
            (by exact_mod_cast (Nat.le_add_right _ _).trans (hl i))
        · positivity
      have h := sum_le_sum ht
      rw [sum_const,nsmul_eq_mul,card_univ,mul_div_cancel₀ _
        (show (Fintype.card I : ℝ) ≠ 0 by positivity)] at h
      exact h
    have h : (univ : Finset I) = ∅ := card_eq_zero.mp (by rw [card_univ]; omega)
    rw [h,sum_empty]; positivity

omit [DecidableEq I] [DecidableEq C] in
theorem optimum_of_feasible (hf : ∃ X, Feasible L X q) :
    ∃ X, Optimum L w X q := by
  let A := {X : I → C → ℝ | Feasible L X q}
  have he : A = Set.Icc (0:I → C → ℝ) 1 ∩
      ((⋂ i, ⋂ c, ⋂ (_ : c ∉ L i), {X | X i c = 0}) ∩
       (⋂ i, {X | (∑ c, X i c) = (q:ℝ)}) ∩
       (⋂ c, {X | (∑ i, X i c) ≤ (q:ℝ)})) := by
    ext X
    simp only [A,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.lower,h.upper⟩,⟨h.listed,h.row⟩,h.col⟩,
      fun h => ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2⟩⟩
  have hc : IsCompact A := by
    rw [he]
    refine isCompact_Icc.inter_right (IsClosed.inter (IsClosed.inter ?_ ?_) ?_)
    · exact isClosed_iInter fun i => isClosed_iInter fun c => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun c => isClosed_le (by fun_prop) continuous_const
  obtain ⟨X,hX⟩ := hf
  have hcont : Continuous (value w) := by unfold value; fun_prop
  obtain ⟨Y,hy,hbest⟩ := hc.exists_isMinOn ⟨X,hX⟩ hcont.continuousOn
  exact ⟨Y,hy,fun _ h => hbest h⟩

omit [DecidableEq I] in
theorem optimum (hq : 0 < q) (hl : ∀ i, Fintype.card I+q ≤ (L i).card) :
    ∃ X, Optimum L w X q := optimum_of_feasible L w (uniform L hq hl)

end
end ListEFL.Stars
end StarOptimum

section StarDirections
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}

open Filter Topology

structure Direction : Prop where
  lower : ∀ i c, X i c = 0 → 0 ≤ D i c
  upper : ∀ i c, X i c = 1 → D i c ≤ 0
  listed : ∀ i c, c ∉ L i → D i c = 0
  row : ∀ i, ∑ c, D i c = 0

theorem step {x d b : ℝ} (hx : x ≤ b) (hd : x = b → d ≤ 0) :
    ∀ᶠ z in 𝓝[>] (0:ℝ), x+z*d ≤ b := by
  rcases hx.eq_or_lt with he|hlt
  · have h : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
    exact h.mono fun _ hz => (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos hz.le (hd he))).trans he.le
  have h : ContinuousAt (fun z : ℝ => x+z*d) 0 := by fun_prop
  have hh := h.eventually_lt (continuousAt_const (y := b)) (by simpa using hlt)
  exact (hh.filter_mono nhdsWithin_le_nhds).mono fun _ hz => hz.le

omit [DecidableEq I] [DecidableEq C] in
theorem possible (hx : Feasible L X q) (hd : Direction L X D)
    (hc : ∀ c, (∑ i, X i c) = q → (∑ i, D i c) ≤ 0) :
    ∃ z : ℝ, 0 < z ∧ Feasible L (fun i c => X i c + z*D i c) q := by
  have h₁ : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ i c, 0 ≤ X i c + z*D i c := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun c => ?_
    have h := step (x := -X i c) (d := -D i c) (b := 0)
      (neg_nonpos.mpr (hx.lower i c))
      (fun h => neg_nonpos.mpr (hd.lower i c (neg_eq_zero.mp h)))
    exact h.mono fun z hz => by linarith
  have h₂ : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ i c, X i c + z*D i c ≤ 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun c =>
      step (hx.upper i c) (hd.upper i c)
  have h₃ : ∀ᶠ z in 𝓝[>] (0:ℝ), ∀ c, (∑ i, X i c)+z*(∑ i, D i c) ≤ q :=
    eventually_all.mpr fun c => step (hx.col c) (hc c)
  have hp : ∀ᶠ z in 𝓝[>] (0:ℝ), 0 < z := self_mem_nhdsWithin
  obtain ⟨z,hz,hl,hu,hcol⟩ := (hp.and (h₁.and (h₂.and h₃))).exists
  refine ⟨z,hz,hl,hu,fun i c h => by simp [hx.listed i c h,hd.listed i c h],?_,?_⟩
  · intro i
    rw [sum_add_distrib,← mul_sum,hx.row,hd.row,mul_zero,add_zero]
  · intro c
    rw [sum_add_distrib,← mul_sum]; exact hcol c

omit [DecidableEq I] [DecidableEq C] in
theorem stationary (hx : Optimum L w X q) (hd : Direction L X D)
    (hc : ∀ c, (∑ i, X i c) = q → (∑ i, D i c) ≤ 0) :
    0 ≤ value w D := by
  obtain ⟨z,hz,hy⟩ := possible L X D hx.toFeasible hd hc
  have h := hx.best _ hy
  unfold value at *
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at h
  exact nonneg_of_mul_nonneg_right (le_of_add_le_add_left
    (by simpa only [value,add_zero] using h : value w X+0 ≤ value w X+z*value w D)) hz

/-- Savings obtainable in a first order direction per unit of capacity
at a single column. -/
def Bid (q : ℕ) (x : C) (p : ℕ) : Prop := ∃ D : I → C → ℝ, Direction L X D ∧
  (∀ c, (∑ i, X i c) = q → (∑ i, D i c) ≤ if c = x then 1 else 0) ∧
  value w D + p ≤ 0

omit [DecidableEq I] in
theorem zero_bid (q : ℕ) (x : C) : Bid L w X q x 0 := by
  refine ⟨fun _ _ => 0,⟨by simp,by simp,by simp,by simp⟩,?_,by simp [value]⟩
  intro c _
  simp only [sum_const_zero]
  split <;> norm_num

omit [DecidableEq I] in
theorem free (hx : Optimum L w X q) {x : C} {p : ℕ} (h : Bid L w X q x p)
    (hs : (∑ i, X i x) < q) : p = 0 := by
  obtain ⟨D,hd,hc,hv⟩ := h
  have h₁ := stationary L w X D hx hd (fun c he => by
    have hn : c ≠ x := fun h => hs.ne (h ▸ he)
    simpa [hn] using hc c he)
  have hh : (p:ℝ) ≤ 0 := by linarith
  exact Nat.eq_zero_of_le_zero (by exact_mod_cast hh)

end
end ListEFL.Stars
end StarDirections

section StarSupport
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}

theorem matrix_hall {A : Type} [Fintype A] [DecidableEq A] (W : A → A → ℝ)
    (hw : ∀ i c, 0 ≤ W i c) (hr : ∀ i, (∑ c, W i c) = 1)
    (hc : ∀ c, (∑ i, W i c) ≤ 1) :
    ∃ f : A → A, Function.Bijective f ∧ ∀ i, 0 < W i (f i) := by
  let S (i) := univ.filter fun c => 0 < W i c
  have hall (T : Finset A) : T.card ≤ (T.biUnion S).card := by
    have he (i) (hi : i ∈ T) : ∑ c ∈ T.biUnion S, W i c = 1 := by
      refine Eq.trans (sum_subset (subset_univ _) ?_) (hr i)
      intro c _ h
      exact ((hw i c).eq_or_lt.resolve_right fun ht => h (mem_biUnion.mpr
        ⟨i,hi,mem_filter.mpr ⟨mem_univ _,ht⟩⟩)).symm
    have hh := sum_le_sum (s := T.biUnion S) fun c _ =>
      (sum_le_univ_sum_of_nonneg (s := T) fun i => hw i c).trans (hc c)
    rw [sum_comm,sum_congr rfl he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,mul_one] at hh
    exact_mod_cast hh
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' S).mp hall
  exact ⟨f,(Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩,
    fun i => (mem_filter.mp (hs i)).2⟩

def square : I ⊕ C → I ⊕ C → ℝ
  | .inl _, .inl _ => 0
  | .inl i, .inr c => X i c
  | .inr c, .inl i => X i c
  | .inr c, .inr d => if c = d then 1 - (∑ i, X i c) else 0

omit [DecidableEq I] in
theorem square_row (hx : Feasible L X 1) (i : I ⊕ C) :
    (∑ j, square X i j) = 1 := by
  cases i with
  | inl i => simp [Fintype.sum_sum_type,square,hx.row]
  | inr c =>
    rw [Fintype.sum_sum_type]
    simp only [square,sum_ite_eq,mem_univ,ite_true]
    ring

omit [DecidableEq I] [Fintype C] in
theorem square_symm (i j : I ⊕ C) : square X i j = square X j i := by
  cases i <;> cases j <;> simp only [square]
  split_ifs with h h' <;> first | subst_vars; rfl | grind

theorem tight_injection (hx : Feasible L X 1) :
    ∃ f : I ↪ C, (∀ i, 0 < X i (f i)) ∧ ∀ c, (∑ i, X i c) = 1 → ∃ i, f i = c := by
  have hw : ∀ i c, 0 ≤ square X i c := by
    intro i c
    cases i <;> cases c <;> simp only [square]
    · exact le_rfl
    · exact hx.lower _ _
    · exact hx.lower _ _
    · split
      · apply sub_nonneg.mpr
        simpa using hx.col _
      · exact le_rfl
  have hc (c) : (∑ i, square X i c) ≤ 1 := by
    rw [sum_congr rfl (fun i _ => square_symm X i c),square_row L X hx]
  obtain ⟨g,hg,hpos⟩ := matrix_hall _ hw (square_row L X hx) hc
  have he (i : I) : ∃ c : C, g (.inl i) = .inr c ∧ 0 < X i c := by
    have h := hpos (.inl i)
    cases ht : g (.inl i) with
    | inl j => simp [ht,square] at h
    | inr c => exact ⟨c,rfl,by simpa [ht,square] using h⟩
  choose f hf hp using he
  have hinj : Function.Injective f := fun i j e => Sum.inl.inj (hg.1 (by rw [hf,hf,e]))
  refine ⟨⟨f,hinj⟩,hp,?_⟩
  intro c hs
  obtain ⟨i,hi⟩ := hg.2 (.inr c)
  have h := hpos i
  rw [hi] at h
  cases i with
  | inl i => exact ⟨i,Sum.inr.inj ((hf i).symm.trans hi)⟩
  | inr d =>
    by_cases he' : d = c
    · subst d; simp [square,hs] at h
    · simp [square,he'] at h

end
end ListEFL.Stars
end StarSupport

section StarIntegral
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}

def away (f : I ↪ C) (i : I) (c : C) := X i c - if f i = c then 1 else 0

omit [DecidableEq I] in
theorem away_direction (hx : Feasible L X 1) (f : I ↪ C) (hf : ∀ i, 0 < X i (f i)) :
    Direction L X (away X f) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i c he
    have hn : f i ≠ c := by rintro rfl; exact (hf i).ne' he
    simp [away,hn,he]
  · intro i c he
    by_cases h : f i = c
    · simp [away,he,h]
    have h' := sum_le_univ_sum_of_nonneg (s := {f i,c}) (hx.lower i)
    rw [sum_pair h,hx.row,he,Nat.cast_one] at h'
    linarith [hf i]
  · intro i c hc
    have he := hx.listed i c hc
    have h : f i ≠ c := by rintro rfl; exact (hf i).ne' he
    simp [away,h,he]
  · intro i
    simp [away,sum_sub_distrib,hx.row]

omit [Fintype C] [DecidableEq I] in
theorem away_col (f : I ↪ C) (ht : ∀ c, (∑ i, X i c) = 1 → ∃ i, f i = c)
    (c : C) (he : (∑ i, X i c) = (↑(1:ℕ):ℝ)) : (∑ i, away X f i c) ≤ 0 := by
  rw [Nat.cast_one] at he
  obtain ⟨i,hi⟩ := ht c he
  have h : (∑ j, if f j = c then (1:ℝ) else 0) = 1 := by
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left hi]
    intro j _ hj
    exact ite_eq_right (fun e => hj (f.injective (e.trans hi.symm)))
  simp only [away,sum_sub_distrib,h,he,sub_self,le_refl]

omit [DecidableEq I] in
theorem away_value (f : I ↪ C) :
    value w (away X f) = value w X - ∑ i, (w i (f i):ℝ) := by
  simp [value,away,sub_mul,sum_sub_distrib,ite_mul]

theorem integral_min (hx : Optimum L w X 1) :
    ∃ f : I ↪ C, (∀ i, f i ∈ L i) ∧ (∑ i, (w i (f i):ℝ)) ≤ value w X := by
  obtain ⟨f,hf,ht⟩ := tight_injection L X hx.toFeasible
  have h := stationary L w X (away X f) hx (away_direction L X hx.toFeasible f hf)
    (away_col X f ht)
  rw [away_value] at h
  refine ⟨f,fun i => ?_,sub_nonneg.mp h⟩
  by_contra hn
  exact (hf i).ne' (hx.listed i _ hn)

/-- Minimum cost assignment on arbitrary finite lists with unit column bounds. -/
theorem integral (hx : Feasible L X 1) :
    ∃ f : I ↪ C, (∀ i, f i ∈ L i) ∧ (∑ i, (w i (f i):ℝ)) ≤ value w X := by
  obtain ⟨Y,hy⟩ := optimum_of_feasible L w ⟨X,hx⟩
  obtain ⟨f,hf,hc⟩ := integral_min L w Y hy
  exact ⟨f,hf,hc.trans (hy.best X hx)⟩

end
end ListEFL.Stars
end StarIntegral

section StarNormalize
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable (F : I → Finset C) (h : I → ℕ) {k : ℕ}

def loss (i : I) := ∑ c ∈ F i, X i c
def keep (i : I) (c : C) := if c ∈ F i then 0 else X i c
def rescale (q : ℕ) (i : I) (c : C) := keep X F i c / (q - loss X F i)

structure Deletions (q k : ℕ) : Prop where
  positive : 0 < q
  small : k < q
  count : ∀ i, (F i).card ≤ k + h i
  half : ∀ i, 2*(k + h i) ≤ q

omit [DecidableEq I] [Fintype I] in
theorem kept_sum (i : I) : (∑ c, keep X F i c) + loss X F i = ∑ c, X i c := by
  have he : univ.filter (fun c => c ∈ F i) = F i := by ext; simp
  unfold loss
  conv_lhs => enter [2]; rw [← he, sum_filter]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun c _ => by unfold keep; split <;> simp

omit [DecidableEq I] [DecidableEq C] in
theorem lost (hx : Feasible L X q) (hd : Deletions F h q k) (i : I) :
    0 ≤ loss X F i ∧ loss X F i ≤ (k:ℝ) + h i ∧ 2*loss X F i ≤ q := by
  have hb := sum_le_sum (s := F i) fun c _ => hx.upper i c
  rw [sum_const,nsmul_eq_mul,mul_one] at hb
  have hh : loss X F i ≤ (k:ℝ) + h i := hb.trans (by exact_mod_cast hd.count i)
  have he : 2*((k:ℝ)+h i) ≤ q := by exact_mod_cast hd.half i
  exact ⟨sum_nonneg fun c _ => hx.lower i c,hh,by linarith⟩

omit [DecidableEq I] [DecidableEq C] in
theorem room_left (hx : Feasible L X q) (hd : Deletions F h q k) (i : I) :
    0 < (q:ℝ) - loss X F i := by
  have hq : (0:ℝ) < q := by exact_mod_cast hd.positive
  linarith [(lost L X F h hx hd i).2.2]

omit [DecidableEq I] in
theorem normalized_row (hx : Feasible L X q) (hd : Deletions F h q k) (i : I) :
    (∑ c, rescale X F q i c) = 1 := by
  have he := kept_sum X F i
  rw [hx.row] at he
  unfold rescale
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,eq_sub_of_add_eq he,mul_inv_cancel₀ (room_left L X F h hx hd i).ne']

omit [DecidableEq I] in
theorem normalized_entry (hx : Feasible L X q) (hd : Deletions F h q k) (i : I) (c : C) :
    0 ≤ rescale X F q i c ∧
    (q:ℝ)*rescale X F q i c = keep X F i c + loss X F i * rescale X F q i c ∧
    (q:ℝ)*rescale X F q i c ≤ 2 := by
  have hs := room_left L X F h hx hd i
  have hl : 0 ≤ keep X F i c := by unfold keep; split; exact le_rfl; exact hx.lower i c
  have hu : keep X F i c ≤ 1 := by unfold keep; split; exact zero_le_one; exact hx.upper i c
  have h₁ : 0 ≤ rescale X F q i c := div_nonneg hl hs.le
  have he : ((q:ℝ)-loss X F i)*rescale X F q i c = keep X F i c :=
    mul_div_cancel₀ _ hs.ne'
  have hh := (lost L X F h hx hd i).2.2
  refine ⟨h₁,by linarith,?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hh h₁]

omit [DecidableEq I] in
theorem keep_le (hx : Feasible L X q) (i : I) (c : C) : keep X F i c ≤ X i c := by
  unfold keep
  split
  · exact hx.lower i c
  · exact le_rfl

omit [DecidableEq I] in
theorem normalized_column (hx : Feasible L X q) (hd : Deletions F h q k) (c : C)
    (hc : (q:ℝ)*(∑ i, X i c) + 2*(∑ i, (h i:ℝ)) ≤ q*((q:ℝ)-k)) :
    (∑ i, rescale X F q i c) ≤ 1 := by
  have h₁ (i) (_ : i ∈ univ) : (q:ℝ)*(q-k:ℝ) * rescale X F q i c ≤ q*X i c + 2*(h i:ℝ) := by
    obtain ⟨hl,he,hu⟩ := normalized_entry L X F h hx hd i c
    have hr := (lost L X F h hx hd i).2.1
    have h' : ((q:ℝ)-k)*rescale X F q i c ≤ X i c + h i*rescale X F q i c := by
      nlinarith only [he,keep_le L X F hx i c,mul_le_mul_of_nonneg_right hr hl]
    nlinarith only [mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg q),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (h i))]
  have ht := sum_le_sum h₁
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at ht
  have hq : 0 < (q:ℝ) := by exact_mod_cast hd.positive
  have hk : (k:ℝ) < q := by exact_mod_cast hd.small
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact ht.trans hc)
    (mul_pos hq (sub_pos.mpr hk))

end
end ListEFL.Stars
end StarNormalize

section StarDeletion
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable (F : I → Finset C) (h : I → ℕ) {k : ℕ}

omit [DecidableEq I] in
theorem normalized_list (hx : Feasible L X q) {i : I} {c : C} (hc : c ∉ L i \ F i) :
    rescale X F q i c = 0 := by
  by_cases h : c ∈ F i
  · simp [rescale,keep,h]
  · have hl : c ∉ L i := fun hl => hc (mem_sdiff.mpr ⟨hl,h⟩)
    simp [rescale,keep,h,hx.listed i c hl]

omit [DecidableEq I] in
theorem normalized (hx : Feasible L X q) (hd : Deletions F h q k)
    (hc : ∀ c, (q:ℝ)*(∑ i, X i c) + 2*(∑ i, (h i:ℝ)) ≤ q*((q:ℝ)-k)) :
    Feasible (fun i => L i \ F i) (rescale X F q) 1 := by
  have hl (i c) := (normalized_entry L X F h hx hd i c).1
  refine ⟨hl,?_,fun _ _ => normalized_list L X F hx,?_,?_⟩
  · intro i c
    exact (single_le_sum (f := rescale X F q i) (fun d _ => hl i d) (mem_univ c)).trans
      (normalized_row L X F h hx hd i).le
  · intro i; rw [normalized_row L X F h hx hd,Nat.cast_one]
  · intro c; rw [Nat.cast_one]; exact normalized_column L X F h hx hd c (hc c)

omit [DecidableEq I] [DecidableEq C] in
theorem unit_cost (hx : Feasible L X 1) (hw : ∀ i c, w i c ≤ 2) (i : I) :
    (∑ c, X i c * w i c) ≤ 2 := by
  have he := sum_le_sum (s := univ) fun c _ =>
    mul_le_mul_of_nonneg_left (show (w i c:ℝ) ≤ 2 by exact_mod_cast hw i c) (hx.lower i c)
  rwa [← sum_mul,hx.row,Nat.cast_one,one_mul] at he

omit [DecidableEq I] in
theorem rescale_debit (hx : Feasible L X q) (hd : Deletions F h q k)
    (hy : Feasible (fun i => L i \ F i) (rescale X F q) 1) (hw : ∀ i c, w i c ≤ 2)
    (i : I) : (q:ℝ)*(∑ c, rescale X F q i c * w i c) ≤
      (∑ c, X i c * w i c) + 2*((k:ℝ)+h i) := by
  have hu := unit_cost _ w _ hy hw i
  have he (c) (_ : c ∈ univ) :
      (q:ℝ)*(rescale X F q i c * w i c) ≤
        X i c * w i c + loss X F i * (rescale X F q i c * w i c) := by
    have hh := (normalized_entry L X F h hx hd i c).2.1
    rw [← mul_assoc,hh,add_mul,mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (keep_le L X F hx i c)
      (Nat.cast_nonneg _)) _
  have hh := sum_le_sum he
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  obtain ⟨h₁,h₂,_⟩ := lost L X F h hx hd i
  nlinarith only [hh,h₂,mul_le_mul_of_nonneg_left hu h₁]

/-- Deletion and restoration of unit row sums, followed by integral assignment.
The uniform part of the loss is charged only once per column. -/
theorem deletion (hx : Feasible L X q) (hd : Deletions F h q k)
    (hc : ∀ c, (q:ℝ)*(∑ i, X i c) + 2*(∑ i, (h i:ℝ)) ≤ q*((q:ℝ)-k))
    (hw : ∀ i c, w i c ≤ 2) :
    ∃ f : I ↪ C, (∀ i, f i ∈ L i \ F i) ∧ (q:ℝ)*(∑ i, (w i (f i):ℝ)) ≤
      value w X + 2*(Fintype.card I * (k:ℝ) + (∑ i, (h i:ℝ))) := by
  have hy := normalized L X F h hx hd hc
  obtain ⟨f,hf,hc'⟩ := integral _ w _ hy
  refine ⟨f,hf,(mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg q)).trans ?_⟩
  have he := sum_le_sum (s := univ) fun i _ => rescale_debit L w X F h hx hd hy hw i
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at he
  exact he

end
end ListEFL.Stars
end StarDeletion

section StarMix
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}

def flat (q m : ℕ) (i : I) (c : C) := if c ∈ L i then (q:ℝ)/m else 0

omit [DecidableEq I] [Fintype C] in
theorem flat_columns {m : ℕ} (hm : 0 < m) (q : ℕ) (c : C) :
    (m:ℝ) * (∑ i, flat L q m i c) ≤ Fintype.card I * (q:ℝ) := by
  have hh (i) (_ : i ∈ univ) : (m:ℝ) * flat L q m i c ≤ q := by
    unfold flat
    split
    · rw [mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    · rw [mul_zero]; positivity
  have h := sum_le_sum hh
  rwa [← mul_sum,sum_const,nsmul_eq_mul,card_univ] at h

omit [DecidableEq I] in
theorem flat_ok {m : ℕ} (hq : 0 < q) (hm : Fintype.card I + q ≤ m)
    (hl : ∀ i, (L i).card = m) : Feasible L (flat L q m) q := by
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨fun i c => ?_,fun i c => ?_,fun i c h => by simp [flat,h],?_,?_⟩
  · unfold flat; split <;> positivity
  · unfold flat; split
    · exact (div_le_one hm').mpr (by exact_mod_cast (by omega : q ≤ m))
    · exact zero_le_one
  · intro i; unfold flat
    rw [← sum_filter,show univ.filter (fun c => c ∈ L i) = L i by ext; simp,
      sum_const,nsmul_eq_mul,hl,mul_div_cancel₀ _ hm'.ne']
  · intro c
    apply le_of_mul_le_mul_left _ hm'
    exact (flat_columns L (by omega : 0 < m) q c).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : Fintype.card I ≤ m)) (Nat.cast_nonneg q))

def mix (z : ℝ) (i : I) (c : C) := (1-z)*X i c + z*D i c

omit [DecidableEq I] [DecidableEq C] in
theorem mix_ok (hx : Feasible L X q) (hd : Feasible L D q) {z : ℝ} (hz : 0 ≤ z)
    (hu : z ≤ 1) : Feasible L (mix X D z) q := by
  have hs := sub_nonneg.mpr hu
  have h (x y v : ℝ) (h₁ : x ≤ v) (h₂ : y ≤ v) : (1-z)*x+z*y ≤ v := by
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hs,mul_le_mul_of_nonneg_left h₂ hz]
  refine ⟨fun i c => add_nonneg (mul_nonneg hs (hx.lower i c)) (mul_nonneg hz (hd.lower i c)),
    fun i c => h _ _ _ (hx.upper i c) (hd.upper i c),
    fun i c he => by simp [mix,hx.listed i c he,hd.listed i c he],?_,?_⟩
  · intro i; unfold mix
    rw [sum_add_distrib,← mul_sum,← mul_sum,hx.row,hd.row]; ring
  · intro c; unfold mix
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    exact h _ _ _ (hx.col c) (hd.col c)

omit [DecidableEq I] [DecidableEq C] in
theorem mix_cost (hx : Feasible L X q) (hd : Feasible L D q)
    (hw : ∀ i c, w i c ≤ 2) {z : ℝ} (hz : 0 ≤ z) :
    value w (mix X D z) ≤ value w X + 2*z*Fintype.card I*q := by
  have h₁ : 0 ≤ value w X := sum_nonneg fun i _ => sum_nonneg fun c _ =>
    mul_nonneg (hx.lower i c) (Nat.cast_nonneg _)
  have h₂ : value w D ≤ Fintype.card I*((q:ℝ)*2) := by
    have h (i) (_ : i ∈ univ) : (∑ c, D i c * w i c) ≤ (q:ℝ)*2 := by
      have he := sum_le_sum (s := univ) fun c _ =>
        mul_le_mul_of_nonneg_left (show (w i c:ℝ) ≤ 2 by exact_mod_cast hw i c) (hd.lower i c)
      rwa [← sum_mul,hd.row] at he
    have hh := sum_le_sum h
    rwa [sum_const,nsmul_eq_mul,card_univ] at hh
  have he : value w (mix X D z) = (1-z)*value w X + z*value w D := by
    simp only [value,mix,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  nlinarith only [he,mul_nonneg hz h₁,mul_le_mul_of_nonneg_left h₂ hz]

end
end ListEFL.Stars
end StarMix

section StarMove
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}

def entry (i : I) (x : C) (j : I) (c : C) : ℝ :=
  if i = j then (if x = c then 1 else 0) else 0

omit [Fintype I] in
theorem entry_row (i : I) (x : C) (j : I) :
    ∑ c, entry i x j c = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [entry,h]

omit [Fintype C] in
theorem entry_col (i : I) (x c : C) :
    ∑ j, entry i x j c = if c = x then 1 else 0 := by
  simp [entry,eq_comm]

theorem entry_value (i : I) (x : C) : value w (entry i x) = w i x := by
  unfold value
  simp [entry,ite_mul]

def move (i : I) (x y : C) (j : I) (c : C) :=
  D j c + entry i y j c - entry i x j c

theorem move_value (i : I) (x y : C) :
    value w (move D i x y) = value w D + w i y - w i x := by
  rw [← entry_value w i x,← entry_value w i y]
  simp only [value,move,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]

omit [Fintype I] in
theorem moved (hd : Direction L X D) {i : I} {x y : C}
    (hl : x ∈ L i) (hr : y ∈ L i) (hp : 0 < X i x) (hm : X i y < 1) :
    Direction L X (move D i x y) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j c he
    have h := hd.lower j c he
    by_cases hi : i = j
    · subst j
      have hn : x ≠ c := by rintro rfl; linarith
      simp [move,entry,hn]
      split <;> linarith
    · simpa [move,entry,hi] using h
  · intro j c he
    have h := hd.upper j c he
    by_cases hi : i = j
    · subst j
      have hn : y ≠ c := by rintro rfl; linarith
      simp [move,entry,hn]
      split <;> linarith
    · simpa [move,entry,hi] using h
  · intro j c he
    have h := hd.listed j c he
    by_cases hi : i = j
    · subst j
      have hn : x ≠ c := by rintro rfl; contradiction
      have hn' : y ≠ c := by rintro rfl; contradiction
      simp [move,entry,hn,hn',h]
    · simp [move,entry,hi,h]
  · intro j
    simp only [move,sum_sub_distrib,sum_add_distrib,entry_row,hd.row,zero_add,sub_self]

theorem bid_move (hx : Feasible L X q) {i : I} {x y : C} {p : ℕ}
    (h : Bid L w X q x p) (hr : y ∈ L i) (hp : 0 < X i x) (hm : X i y < 1) :
    Bid L w X q y (p + w i x - w i y) := by
  by_cases he : p + w i x ≤ w i y
  · rw [Nat.sub_eq_zero_of_le he]; exact zero_bid L w X q y
  obtain ⟨D,hd,hc,hv⟩ := h
  have hl : x ∈ L i := by
    by_contra hn
    exact hp.ne' (hx.listed i x hn)
  refine ⟨move D i x y,moved L X D hd hl hr hp hm,?_,?_⟩
  · intro c hq
    simp only [move,sum_sub_distrib,sum_add_distrib,entry_col]
    linarith [hc c hq]
  · rw [move_value,Nat.cast_sub (by omega),Nat.cast_add]
    linarith

end
end ListEFL.Stars
end StarMove

section StarPrices
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}

omit [DecidableEq I] [DecidableEq C] in
theorem slack (hx : Feasible L X q) (hq : 0 < q)
    (i : I) (hl : Fintype.card I+q < (L i).card) :
    ∃ y ∈ L i, X i y < 1 ∧ (∑ j, X j y) < q := by
  by_contra! hn
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  let f (c : C) := (∑ j, X j c) + (q:ℝ)*X i c
  have hf (c) : 0 ≤ f c := add_nonneg (sum_nonneg fun j _ => hx.lower j c)
    (mul_nonneg hq'.le (hx.lower i c))
  have hg (c) (hc : c ∈ L i) : (q:ℝ) ≤ f c := by
    unfold f
    rcases (hx.upper i c).eq_or_lt with he|h
    · rw [he,mul_one]
      exact le_add_of_nonneg_left (sum_nonneg fun j _ => hx.lower j c)
    · exact (hn c hc h).trans (le_add_of_nonneg_right (mul_nonneg hq'.le (hx.lower i c)))
  have h := (sum_le_sum hg).trans (sum_le_univ_sum_of_nonneg hf)
  unfold f at h
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_comm,← mul_sum,
    hx.row] at h
  simp_rw [hx.row] at h
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  have he : (Fintype.card I:ℝ)+q < (L i).card := by exact_mod_cast hl
  nlinarith [mul_lt_mul_of_pos_right he hq']

theorem bid_bound (hx : Optimum L w X q) (hq : 0 < q)
    (hl : ∀ i, Fintype.card I+q < (L i).card)
    (hw : ∀ i c, c ∈ L i → w i c ≤ 2)
    {x : C} {p : ℕ} (h : Bid L w X q x p) : p ≤ 2 := by
  rcases (hx.col x).eq_or_lt with he|he
  · obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero
      (he ▸ (show (q:ℝ) ≠ 0 by positivity) : (∑ j, X j x) ≠ (0:ℝ))
    obtain ⟨y,hy,hm,hs⟩ := slack L X hx.toFeasible hq i (hl i)
    have hb := bid_move L w X hx.toFeasible h hy ((hx.lower i x).lt_of_ne hi.symm) hm
    have := free L w X hx hb hs
    have := hw i y hy
    omega
  · rw [free L w X hx h he]; omega

structure Prices (q : ℕ) (a : I → ℕ) (b : C → ℕ) : Prop where
  row : ∀ i, a i ≤ 2
  col : ∀ c, b c ≤ 2
  saturated : ∀ c, 0 < b c → (∑ i, X i c) = q
  used : ∀ i c, 0 < X i c → b c + w i c ≤ a i
  spare : ∀ i c, c ∈ L i → X i c < 1 → a i ≤ b c + w i c

theorem prices (hx : Optimum L w X q) (hq : 0 < q)
    (hl : ∀ i, Fintype.card I+q < (L i).card)
    (hw : ∀ i c, c ∈ L i → w i c ≤ 2) :
    ∃ a b, Prices L w X q a b := by
  classical
  let b (x : C) := Nat.findGreatest (Bid L w X q x) 2
  have hb (x) : Bid L w X q x (b x) :=
    Nat.findGreatest_spec (by decide : 0 ≤ 2) (zero_bid L w X q x)
  have ho (i : I) : ∃ x, 0 < X i x ∧
      ∀ c, 0 < X i c → b c + w i c ≤ b x + w i x := by
    have he : (∑ c, X i c) ≠ 0 := by rw [hx.row]; positivity
    obtain ⟨x,_,h⟩ := exists_ne_zero_of_sum_ne_zero he
    let s := univ.filter (fun c => 0 < X i c)
    have hs : s.Nonempty := ⟨x,mem_filter.mpr ⟨mem_univ _,(hx.lower i x).lt_of_ne h.symm⟩⟩
    obtain ⟨y,hy,ht⟩ := exists_max_image s (fun c => b c + w i c) hs
    exact ⟨y,(mem_filter.mp hy).2,fun c hc => ht c (mem_filter.mpr ⟨mem_univ _,hc⟩)⟩
  choose x hp ht using ho
  let a i := b (x i) + w i (x i)
  have ha (i c) (hc : c ∈ L i) (hm : X i c < 1) : a i ≤ b c + w i c := by
    have h := bid_move L w X hx.toFeasible (hb (x i)) hc (hp i) hm
    have h' : a i - w i c ≤ b c :=
      Nat.le_findGreatest (bid_bound L w X hx hq hl hw h) h
    omega
  refine ⟨a,b,?_,fun _ => Nat.findGreatest_le _,?_,ht,ha⟩
  · intro i
    obtain ⟨y,hy,hm,hs⟩ := slack L X hx.toFeasible hq i (hl i)
    have h := ha i y hy hm
    rw [free L w X hx (hb y) hs,zero_add] at h
    exact h.trans (hw i y hy)
  · intro c hc
    exact (hx.col c).eq_or_lt.resolve_right fun h => hc.ne' (free L w X hx (hb c) h)

end
end ListEFL.Stars
end StarPrices

section StarDual
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable {a : I → ℕ} {b : C → ℕ}

def fee (a : I → ℕ) (b : C → ℕ) (i : I) (c : C) :=
  if c ∈ L i then a i - (b c + w i c) else 0

def fees (a : I → ℕ) (b : C → ℕ) (i : I) := ∑ c, fee L w a b i c

omit [DecidableEq I] in
theorem full (hx : Feasible L X q) (hp : Prices L w X q a b) {i : I} {c : C}
    (hd : 0 < fee L w a b i c) : X i c = 1 := by
  unfold fee at hd
  split at hd
  next hc =>
    exact (hx.upper i c).eq_or_lt.resolve_right fun h => by have := hp.spare i c hc h; omega
  next => omega

omit [DecidableEq I] [Fintype I] [Fintype C] in
theorem cover {i : I} {c : C} (h : c ∈ L i) :
    a i ≤ b c + w i c + fee L w a b i c := by
  simp only [fee,ite_eq_left h]
  omega

omit [DecidableEq I] in
theorem exact_entry (hx : Feasible L X q) (hp : Prices L w X q a b) (i : I) (c : C) :
    X i c * w i c + X i c * b c + (fee L w a b i c:ℝ) = X i c * a i := by
  rcases (hx.lower i c).eq_or_lt with h|h
  · have he : fee L w a b i c = 0 := by
      by_contra! hn
      linarith [full L w X hx hp (Nat.pos_of_ne_zero hn)]
    simp [he,← h]
  have hc : c ∈ L i := by by_contra hn; exact h.ne' (hx.listed i c hn)
  have ha : w i c + b c + fee L w a b i c = a i := by
    simp only [fee,ite_eq_left hc]
    have := hp.used i c h
    omega
  have hr : (w i c:ℝ) + b c + fee L w a b i c = a i := by exact_mod_cast ha
  rw [← hr,mul_add,mul_add]
  by_cases hd : fee L w a b i c = 0
  · simp [hd]
  · rw [full L w X hx hp (Nat.pos_of_ne_zero hd),one_mul,one_mul,one_mul]

omit [DecidableEq I] in
theorem exact_cost (hx : Feasible L X q) (hp : Prices L w X q a b) :
    value w X + (q:ℝ)*(∑ c, b c : ℕ) + (∑ i, fees L w a b i : ℕ) =
      (q:ℝ)*(∑ i, a i : ℕ) := by
  have hab (c) : (∑ i, X i c * b c) = (q:ℝ)*b c := by
    rw [← sum_mul]
    by_cases h : b c = 0
    · simp [h]
    · rw [hp.saturated c (Nat.pos_of_ne_zero h)]
  have h := sum_congr (s₁ := (univ : Finset I)) rfl fun i _ =>
    sum_congr (s₁ := (univ : Finset C)) rfl fun c _ => exact_entry L w X hx hp i c
  simp only [sum_add_distrib] at h
  have h₂ : (∑ i, ∑ c, X i c * b c) = (q:ℝ)*∑ c, (b c:ℝ) := by
    rw [sum_comm]
    simp_rw [hab]
    rw [mul_sum]
  rw [h₂] at h
  simp_rw [← sum_mul,hx.row] at h
  simpa only [fees,Nat.cast_sum,value,mul_sum] using h

omit [DecidableEq I] in
theorem fee_bound (hx : Feasible L X q) (hp : Prices L w X q a b) (i : I) :
    fees L w a b i ≤ a i * q := by
  have hf (c : C) (_ : c ∈ univ) : (fee L w a b i c:ℝ) ≤ a i * X i c := by
    by_cases h : fee L w a b i c = 0
    · rw [h,Nat.cast_zero]; exact mul_nonneg (by positivity) (hx.lower i c)
    · rw [full L w X hx hp (Nat.pos_of_ne_zero h),mul_one]
      exact_mod_cast (show fee L w a b i c ≤ a i by unfold fee; split <;> omega)
  have h := sum_le_sum hf
  rw [← mul_sum,hx.row] at h
  unfold fees
  exact_mod_cast h

omit [DecidableEq I] [Fintype I] in
theorem row_cover (i : I) : (L i).card * a i ≤
    (∑ c, b c) + (∑ c ∈ L i, w i c) + fees L w a b i := by
  have h := sum_le_sum fun c hc => cover L w (a := a) (b := b) (i := i) (c := c) hc
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add_right (sum_le_univ_sum_of_nonneg
    (fun _ => Nat.zero_le _)) _) (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)))

end
end ListEFL.Stars
end StarDual

section StarEstimate
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable {a : I → ℕ} {b : C → ℕ}

omit [DecidableEq I] in
theorem estimate (hx : Feasible L X q) (hp : Prices L w X q a b) {u v : ℕ}
    (h : ∑ i, a i + v ≤ ∑ c, b c + u) :
    value w X + (q:ℝ)*v ≤ (q:ℝ)*u := by
  have h₁ : ((∑ i, a i:ℕ):ℝ) + v ≤ ((∑ c, b c:ℕ):ℝ) + u := by exact_mod_cast h
  have h₂ : (0:ℝ) ≤ (∑ i, fees L w a b i:ℕ) := Nat.cast_nonneg _
  linarith [exact_cost L w X hx hp,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) q)]

omit [DecidableEq I] [Fintype C] [DecidableEq C] in
theorem total_rows {r : ℕ} (h : ∀ i, a i ≤ r) : (∑ i, a i) ≤ Fintype.card I*r := by
  simpa only [sum_const,card_univ,smul_eq_mul] using sum_le_sum (s := univ) (fun i _ => h i)

omit [DecidableEq I] in
theorem two_cover (hx : Feasible L X q) (hp : Prices L w X q a b)
    {m M : ℕ} {i : I} (hi : a i = 2) (hl : m ≤ (L i).card)
    (hw : (∑ c ∈ L i, w i c) ≤ M) :
    2*m ≤ (∑ c, b c) + M + 2*q := by
  have h := row_cover L w (a := a) (b := b) i
  have h' := fee_bound L w X hx hp i
  rw [hi] at h h'
  omega

omit [DecidableEq I] in
theorem upper_bound (hx : Feasible L X q) (hp : Prices L w X q a b)
    {m M : ℕ} (hl : ∀ i, m ≤ (L i).card) (hw : ∀ i, (∑ c ∈ L i, w i c) ≤ M) :
    value w X ≤ max ((q:ℝ)*Fintype.card I)
      ((q:ℝ)*(2*Fintype.card I - 2*(m:ℝ)+M+2*q)) := by
  by_cases ht : ∃ i, a i = 2
  · obtain ⟨i,hi⟩ := ht
    have h := two_cover L w X hx hp hi (hl i) (hw i)
    have h₂ := total_rows hp.row
    have h₃ := estimate L w X hx hp
      (u := 2*Fintype.card I + M + 2*q) (v := 2*m) (by omega)
    push_cast at h₃
    exact le_max_of_le_right (by linarith)
  · push Not at ht
    have h : ∀ i, a i ≤ 1 := fun i => by have := hp.row i; have := ht i; omega
    have h₁ := total_rows h
    have h₂ := estimate L w X hx hp (u := Fintype.card I) (v := 0) (by omega)
    exact le_max_of_le_left (by simpa using h₂)

/-- Equation (M6) with entries multiplied by q and the cost multiplied by 2q. -/
theorem star_cost {m M q : ℕ} (hq : 0 < q) (hm : Fintype.card I+q < m)
    (hl : ∀ i, m ≤ (L i).card) (hw : ∀ i c, c ∈ L i → w i c ≤ 2)
    (ht : ∀ i, (∑ c ∈ L i, w i c) ≤ M) :
    ∃ X, Optimum L w X q ∧
      value w X ≤ max ((q:ℝ)*Fintype.card I) ((q:ℝ)*(2*Fintype.card I - 2*(m:ℝ)+M+2*q)) := by
  obtain ⟨X,hx⟩ := optimum L w hq (fun i => hm.le.trans (hl i))
  obtain ⟨a,b,hp⟩ := prices L w X hx hq (fun i => hm.trans_le (hl i)) hw
  exact ⟨X,hx,upper_bound L w X hx.toFeasible hp hl ht⟩

end
end ListEFL.Stars
end StarEstimate

section StarReference
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable {a : I → ℕ} {b : C → ℕ}
variable (G : Finset C) (R : I → Finset C) {M r : ℕ}

def weight (i : I) (c : C) := if c ∈ G then 1 else if c ∈ R i then 2 else 0

structure Data (M q r : ℕ) : Prop where
  length : ∀ i, (L i).card = M
  size : ∀ i, G.card + 2*(R i).card ≤ M
  gap : G.card + 4*q ≤ M
  room : M + G.card + 4*r + 2*q < 2*Fintype.card I
  capacity : 3*q + 2*r ≤ Fintype.card I
  positive : 0 < q
  space : Fintype.card I + q < M

def High (M q r : ℕ) := (q:ℝ)*(2*Fintype.card I) ≤ value (weight G R) X + (q:ℝ)*(M+2*(r:ℝ))

omit [DecidableEq I] [Fintype I] [Fintype C] in
theorem weight_small (i : I) (c : C) : weight G R i c ≤ 2 := by
  unfold weight
  split_ifs <;> decide

omit [DecidableEq I] [Fintype I] [Fintype C] in
theorem weight_total (i : I) : ∑ c ∈ L i, weight G R i c ≤ G.card + 2*(R i).card := by
  have hh (c) (_ : c ∈ L i) : weight G R i c ≤
      (if c ∈ G then 1 else 0) + (if c ∈ R i then 2 else 0) := by
    unfold weight; split_ifs <;> decide
  have h := sum_le_sum hh
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at h
  have hs (A : Finset C) : ((L i).filter fun c => c ∈ A).card ≤ A.card :=
    card_le_card fun _ hc => (mem_filter.mp hc).2
  have := hs G
  have := hs (R i)
  omega

omit [DecidableEq I] in
theorem one_cover (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    {i : I} (hi : a i = 1) :
    (L i).card ≤ G.card + (R i).card + (∑ c, b c) + q := by
  let K := L i \ (G ∪ R i)
  have hh (c) (hc : c ∈ K) : 1 ≤ b c + fee L (weight G R) a b i c := by
    obtain ⟨hl,hc⟩ := mem_sdiff.mp hc
    simp only [mem_union,not_or] at hc
    have h := cover L (weight G R) (a := a) (b := b) (i := i) hl
    simpa [hi,weight,hc.1,hc.2] using h
  have h := sum_le_sum hh
  rw [sum_const,Nat.nsmul_eq_mul,mul_one,sum_add_distrib] at h
  have hn : K.card ≤ (∑ c, b c) + fees L (weight G R) a b i :=
    h.trans (Nat.add_le_add (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
  have hf := fee_bound L (weight G R) X hx hp i
  rw [hi,one_mul] at hf
  have hk : (L i).card ≤ K.card + (G ∪ R i).card :=
    (card_le_card (show L i ⊆ K ∪ (G ∪ R i) by
      intro c hc; by_cases hc' : c ∈ G ∪ R i
      · exact mem_union_right _ hc'
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,hc'⟩))).trans (card_union_le _ _)
  have := card_union_le G (R i)
  omega

omit [DecidableEq I] in
theorem high_bound (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hh : High X G R M q r) :
    q*(2*Fintype.card I) + q*(∑ c, b c) + (∑ i, fees L (weight G R) a b i) ≤
      q*(∑ i, a i) + q*(M+2*r) := by
  have h := exact_cost L (weight G R) X hx hp
  unfold High at hh
  have hn : (q:ℝ)*(2*Fintype.card I) + (q:ℝ)*(∑ c, b c:ℕ) +
      ((∑ i, fees L (weight G R) a b i:ℕ):ℝ) ≤
      (q:ℝ)*(∑ i, a i:ℕ) + (q:ℝ)*(M+2*(r:ℝ)) := by linarith
  exact_mod_cast hn

omit [DecidableEq I] in
theorem has_two (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hs : Data L G R M q r) (hh : High X G R M q r) : ∃ i, a i = 2 := by
  have hb := high_bound L X G R hx hp hh
  have he : 2*Fintype.card I + (∑ c, b c) ≤ (∑ i, a i) + M + 2*r := by
    apply Nat.le_of_mul_le_mul_left _ hs.positive
    simp only [mul_add] at hb ⊢
    omega
  have hr := hs.room
  by_contra! hn
  have hl : ∀ i, a i ≤ 1 := fun i => by have := hp.row i; have := hn i; omega
  by_cases ht : ∃ i, a i = 1
  · obtain ⟨i,hi⟩ := ht
    have h := one_cover L X G R hx hp hi
    rw [hs.length] at h
    have := hs.size i
    have := total_rows hl
    omega
  · push Not at ht
    have h := total_rows (a := a) (r := 0) fun i => by have := ht i; have := hl i; omega
    omega

end
end ListEFL.Stars
end StarReference

section StarTop
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable {a : I → ℕ} {b : C → ℕ}
variable (G : Finset C) (R : I → Finset C) {M r : ℕ}

def twos {α : Type} [Fintype α] (f : α → ℕ) := univ.filter fun i => f i = 2

@[simp] theorem mem_twos {α : Type} [Fintype α] {f : α → ℕ} {x : α} :
    x ∈ twos f ↔ f x = 2 := by simp [twos]

def ones (b : C → ℕ) := G.filter fun c => b c = 1

omit [DecidableEq I] in
theorem paying (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hq : 0 < q) {c : C} (hc : c ∈ twos b) :
    c ∉ G ∧ q ≤ (univ.filter fun i => c ∈ L i).card ∧
      (∑ i ∈ twos a, X i c) = q := by
  have hc' := mem_twos.mp hc
  have hs := hp.saturated c (by omega)
  have ht (i) (hi : 0 < X i c) : a i = 2 ∧ weight G R i c = 0 := by
    have := hp.row i; have := hp.used i c hi
    omega
  refine ⟨?_,?_,?_⟩
  · obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero
      (show (∑ i, X i c) ≠ 0 by rw [hs]; positivity)
    have h := (ht i ((hx.lower i c).lt_of_ne hi.symm)).2
    intro h'; simp [weight,h'] at h
  · have h (i) (_ : i ∈ univ) : X i c ≤ if c ∈ L i then (1:ℝ) else 0 := by
      split
      · exact hx.upper i c
      next hn => exact (hx.listed i c hn).le
    have hh := sum_le_sum h
    rw [hs,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at hh
    exact_mod_cast hh
  · refine Eq.trans (sum_subset (subset_univ _) ?_) hs
    intro i _ hi
    exact ((hx.lower i c).eq_or_lt.resolve_right fun h => hi (mem_twos.mpr (ht i h).1)).symm

omit [DecidableEq I] in
theorem many_rows (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hq : 0 < q) : (twos b).card ≤ (twos a).card := by
  have h (i) (_ : i ∈ twos a) : (∑ c ∈ twos b, X i c) ≤ q :=
    (sum_le_univ_sum_of_nonneg (hx.lower i)).trans (hx.row i).le
  have h' := sum_le_sum h
  rw [sum_comm] at h'
  have he := sum_congr (s₁ := twos b) rfl fun _ hc => (paying L X G R hx hp hq hc).2.2
  rw [he,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at h'
  have hm := le_of_mul_le_mul_right h' (show (0:ℝ) < q by positivity)
  exact_mod_cast hm

omit [DecidableEq I] in
theorem full_outside (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    {i : I} (hi : i ∈ twos a) {c : C} (hc : c ∈ L i \ (twos b ∪ ones G b ∪ R i)) :
    0 < fee L (weight G R) a b i c ∧ X i c = 1 := by
  obtain ⟨hl,hn⟩ := mem_sdiff.mp hc
  simp only [mem_union,mem_twos,ones,mem_filter,not_or] at hn
  have hf : 0 < fee L (weight G R) a b i c := by
    have := hp.col c
    rw [fee,ite_eq_left hl,mem_twos.mp hi]
    by_cases hu : c ∈ G
    · have hn' : b c ≠ 1 := fun h => hn.1.2 ⟨hu,h⟩
      rw [weight,ite_eq_left hu]; omega
    · simp only [weight,ite_eq_right hu,ite_eq_right hn.2]; omega
  exact ⟨hf,full L (weight G R) X hx hp hf⟩

omit [DecidableEq I] in
theorem outside (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    {i : I} (hi : i ∈ twos a) :
    let k := (L i \ (twos b ∪ ones G b ∪ R i)).card
    k ≤ q ∧ k ≤ fees L (weight G R) a b i := by
  let K := L i \ (twos b ∪ ones G b ∪ R i)
  have he (c) (hc : c ∈ K) := full_outside L X G R hx hp hi hc
  constructor
  · have h := sum_le_univ_sum_of_nonneg (s := K) (hx.lower i)
    have h₁ := sum_congr (s₁ := K) rfl fun c hc => (he c hc).2
    rw [h₁,hx.row,sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  · have h := sum_le_sum (s := K) fun c hc =>
      (show 1 ≤ fee L (weight G R) a b i c from (he c hc).1)
    rw [sum_const,Nat.nsmul_eq_mul,mul_one] at h
    exact h.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

end
end ListEFL.Stars
end StarTop

section StarBalance
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable {a : I → ℕ} {b : C → ℕ}
variable (G : Finset C) (R : I → Finset C) {M r : ℕ}

omit [DecidableEq I] [Fintype I] [Fintype C] in
theorem missing_union (A B T S : Finset C) :
    S.card ≤ A.card + B.card + T.card + (S \ (A ∪ B ∪ T)).card := by
  have h : S ⊆ (A ∪ B ∪ T) ∪ (S \ (A ∪ B ∪ T)) := by
    intro c hc
    by_cases he : c ∈ A ∪ B ∪ T
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hc,he⟩)
  have := (card_le_card h).trans (card_union_le _ _)
  have := card_union_le (A ∪ B) T
  have := card_union_le A B
  omega

omit [DecidableEq I] in
theorem enough_rows (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hs : Data L G R M q r) {i : I} (hi : i ∈ twos a) :
    q ≤ (twos a).card := by
  have h := missing_union (twos b) (ones G b) (R i) (L i)
  rw [hs.length] at h
  have := many_rows L X G R hx hp hs.positive
  have := (outside L X G R hx hp hi).1
  have ho : (ones G b).card ≤ G.card := card_filter_le _ _
  have := hs.gap
  have := hs.size i
  omega

omit [DecidableEq I] [DecidableEq C] [Fintype C] in
theorem rows_bound (ha : ∀ i, a i ≤ 2) :
    (∑ i, a i) ≤ Fintype.card I + (twos a).card := by
  have h := sum_le_sum (s := univ) fun i _ =>
    (show a i ≤ 1 + (if a i = 2 then 1 else 0) by have := ha i; split <;> omega)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul,mul_one,mul_one,card_univ] at h
  exact h

omit [DecidableEq I] [DecidableEq C] [Fintype I] in
theorem cols_bound : 2*(twos b).card + (ones G b).card ≤ (∑ c, b c) := by
  have h := sum_le_sum (s := univ) fun c _ =>
    (show (if b c = 2 then 2 else 0) + (if b c = 1 then 1 else 0) ≤ b c by split_ifs <;> omega)
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul,mul_one,mul_comm _ 2] at h
  exact (Nat.add_le_add_left (card_le_card (show ones G b ⊆ univ.filter (fun c => b c = 1)
    from fun c hc => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩)) _).trans h

theorem budget {m s A B d D : ℕ} (hq : 0 < q) (h₁ : q ≤ s) (h₂ : 3*q+2*r ≤ m)
    (h₃ : A ≤ m+s) (h₄ : s ≤ m) (hd : s*d ≤ D) (hb : M ≤ B+d)
    (h : q*(2*m) + q*B + D ≤ q*A + q*(M+2*r)) :
    m ≤ s + 2*r ∧ d ≤ r ∧ B ≤ M + 2*r ∧ D ≤ 3*q*r := by
  have h₅ : q*m + s*d ≤ q*s + q*d + q*(2*r) := by
    nlinarith only [h,hd,Nat.mul_le_mul_left q h₃,Nat.mul_le_mul_left q hb]
  have h₆ : m ≤ s + 2*r := by
    apply Nat.le_of_mul_le_mul_left _ hq
    nlinarith only [h₅,Nat.mul_le_mul_right d h₁]
  have h₇ : 3*q ≤ s := by omega
  have h₈ : d ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*q by omega)
    nlinarith only [h₅,Nat.mul_le_mul_right d h₇,Nat.mul_le_mul_left q h₄]
  have h₉ : q*B + D ≤ q*M + 2*q*r := by
    nlinarith only [h,Nat.mul_le_mul_left q h₃,Nat.mul_le_mul_left q h₄]
  refine ⟨h₆,h₈,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hq
    nlinarith
  · nlinarith only [h₉,Nat.mul_le_mul_left q hb,Nat.mul_le_mul_left q h₈]

omit [DecidableEq I] in
theorem balance (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hs : Data L G R M q r) (hh : High X G R M q r) :
    Fintype.card I ≤ (twos a).card + 2*r ∧
    (∃ i ∈ twos a, fees L (weight G R) a b i ≤ r) ∧
    (∑ c, b c) ≤ M + 2*r ∧ (∑ i, fees L (weight G R) a b i) ≤ 3*q*r := by
  obtain ⟨j,hj⟩ := has_two L X G R hx hp hs hh
  let d := fees L (weight G R) a b
  obtain ⟨i,hi,hm⟩ := exists_min_image (twos a) d ⟨j,mem_twos.mpr hj⟩
  have hl := row_cover L (weight G R) (a := a) (b := b) i
  rw [hs.length,mem_twos.mp hi] at hl
  have ht := (weight_total L G R i).trans (hs.size i)
  have hb : M ≤ (∑ c, b c) + d i := by unfold d; omega
  have hd : (twos a).card * d i ≤ ∑ j, d j := by
    have h := sum_le_sum hm
    rw [sum_const,Nat.nsmul_eq_mul] at h
    exact h.trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have h := budget hs.positive (enough_rows L X G R hx hp hs hi) hs.capacity
    (rows_bound hp.row) (card_le_univ _) hd hb (high_bound L X G R hx hp hh)
  exact ⟨h.1,⟨i,hi,h.2.1⟩,h.2.2⟩

end
end ListEFL.Stars
end StarBalance

section StarError
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable {a : I → ℕ} {b : C → ℕ}
variable (G : Finset C) (R : I → Finset C) {M r : ℕ}

omit [DecidableEq I] in
theorem size_bounds (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hs : Data L G R M q r) (hh : High X G R M q r) :
    M ≤ G.card + 2*(twos b).card + 2*r ∧ G.card + 2*(twos b).card ≤ M + 6*r := by
  obtain ⟨_,⟨i,hi,hd⟩,hc,_⟩ := balance L X G R hx hp hs hh
  have ht := missing_union (twos b) (ones G b) (R i) (L i)
  rw [hs.length] at ht
  have he := (outside L X G R hx hp hi).2.trans hd
  have ho : (ones G b).card ≤ G.card := card_filter_le _ _
  have hb := (cols_bound (b := b) G).trans hc
  have := hs.size i
  omega

omit [DecidableEq I] [Fintype I] [Fintype C] in
theorem dist_card (A B : Finset C) :
    distance A B + A.card = 2*(A \ B).card + B.card := by
  have := card_sdiff_add_card_inter A B
  have h := card_sdiff_add_card_inter B A
  rw [inter_comm] at h
  unfold distance; omega

theorem point_error (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hs : Data L G R M q r) (hh : High X G R M q r) (i : I) :
    distance (L i) (G ∪ twos b ∪ R i) ≤ 3*r + 2*fees L (weight G R) a b i +
      (if i ∉ twos a then 2*M else 0) := by
  have ht : (G ∪ twos b ∪ R i).card ≤ M+3*r := by
    have := (size_bounds L X G R hx hp hs hh).2
    have := card_union_le G (twos b)
    have := card_union_le (G ∪ twos b) (R i)
    have := hs.size i
    omega
  have he := dist_card (L i) (G ∪ twos b ∪ R i)
  rw [hs.length] at he
  split
  next =>
    have h : (L i \ (G ∪ twos b ∪ R i)).card ≤ M :=
      (card_le_card sdiff_subset).trans (hs.length i).le
    omega
  next hi =>
    have h₁ : twos b ∪ ones G b ∪ R i ⊆ G ∪ twos b ∪ R i := by
      apply union_subset_union _ (Subset.refl _)
      exact union_subset (subset_union_right) ((filter_subset _ _).trans subset_union_left)
    have h₂ : (L i \ (G ∪ twos b ∪ R i)).card ≤ fees L (weight G R) a b i :=
      (card_le_card (sdiff_subset_sdiff (Subset.refl _) h₁)).trans
        (outside L X G R hx hp (not_not.mp hi)).2
    omega

theorem total_error (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hs : Data L G R M q r) (hh : High X G R M q r) :
    (∑ i, distance (L i) (G ∪ twos b ∪ R i)) ≤ 9*r*M := by
  have h := sum_le_sum (s := univ) fun i _ => point_error L X G R hx hp hs hh i
  have he : univ.filter (fun i => i ∉ twos a) = univ \ twos a := by ext; simp
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,he,sum_const,sum_const,← mul_sum,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,card_univ] at h
  obtain ⟨h₁,_,_,h₂⟩ := balance L X G R hx hp hs hh
  have hc := card_sdiff_add_card_eq_card (subset_univ (twos a))
  rw [card_univ] at hc
  have hd : (univ \ twos a).card ≤ 2*r := by omega
  have hm : Fintype.card I ≤ M := by have := hs.space; omega
  have hq : 3*q ≤ M := by have := hs.capacity; omega
  apply h.trans
  nlinarith only [Nat.mul_le_mul_left (3*r) hm,Nat.mul_le_mul_left r hq,h₂,
    Nat.mul_le_mul_right (2*M) hd]

end
end ListEFL.Stars
end StarError

section StarReconstruct
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable {a : I → ℕ} {b : C → ℕ}
variable (G : Finset C) (R : I → Finset C) {M r : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem shrink (Z : Finset C) (h₁ : M ≤ G.card + 2*Z.card + 2*r)
    (h₂ : G.card + 2*Z.card ≤ M + 6*r) (h₃ : G.card ≤ M) :
    ∃ P ⊆ Z, M ≤ G.card + 2*P.card + 2*r + 1 ∧ G.card + 2*P.card ≤ M ∧
      (Z \ P).card ≤ 3*r+1 := by
  obtain ⟨P,hp,he⟩ := exists_subset_card_eq
    (min_le_left Z.card ((M-G.card)/2))
  have := card_sdiff_add_card_eq_card hp
  exact ⟨P,hp,by omega,by omega,by omega⟩

omit [Fintype I] [DecidableEq I] in
theorem after_shrink (i : I) {P Z : Finset C} (hp : P ⊆ Z) :
    distance (L i) (G ∪ P ∪ R i) ≤
      distance (L i) (G ∪ Z ∪ R i) + (Z \ P).card := by
  have h : G ∪ P ∪ R i ⊆ G ∪ Z ∪ R i :=
    union_subset_union (union_subset_union (Subset.refl _) hp) (Subset.refl _)
  have he : (G ∪ Z ∪ R i) \ (G ∪ P ∪ R i) ⊆ Z \ P := by
    intro c hc
    simp only [mem_sdiff,mem_union] at hc ⊢
    tauto
  have ht := distance_triangle (L i) (G ∪ Z ∪ R i) (G ∪ P ∪ R i)
  have hu : distance (G ∪ Z ∪ R i) (G ∪ P ∪ R i) ≤ (Z \ P).card := by
    rw [distance,sdiff_eq_empty_iff_subset.mpr h,card_empty,add_zero]
    exact card_le_card he
  have hr : distance (L i) (G ∪ P ∪ R i) ≤
      distance (L i) (G ∪ Z ∪ R i) + distance (G ∪ Z ∪ R i) (G ∪ P ∪ R i) := by
    exact_mod_cast ht
  exact hr.trans (Nat.add_le_add_left hu _)

def Reconstructed (M q r : ℕ) (P : Finset C) : Prop :=
  Disjoint P G ∧ G.card + 2*P.card ≤ M ∧ M ≤ G.card + 2*P.card + 2*r+1 ∧
  (∀ c ∈ P, q ≤ (univ.filter fun i => c ∈ L i).card) ∧
  (∑ i, distance (L i) (G ∪ P ∪ R i)) ≤ (12*r+1)*M

theorem reconstruct (hx : Feasible L X q) (hp : Prices L (weight G R) X q a b)
    (hs : Data L G R M q r) (hh : High X G R M q r) :
    ∃ P, Reconstructed L G R M q r P := by
  obtain ⟨h₁,h₂⟩ := size_bounds L X G R hx hp hs hh
  obtain ⟨P,hp',hl,hu,hk⟩ := shrink G (twos b) h₁ h₂ (by have := hs.gap; omega)
  have h (c) (hc : c ∈ P) := paying L X G R hx hp hs.positive (hp' hc)
  refine ⟨P,disjoint_left.mpr (fun _ hc => (h _ hc).1),hu,hl,fun _ hc => (h _ hc).2.1,?_⟩
  have hd := sum_le_sum (s := univ) fun i _ =>
    (after_shrink L G R i hp').trans (Nat.add_le_add_left hk _)
  rw [sum_add_distrib,sum_const,card_univ,Nat.nsmul_eq_mul] at hd
  have hm : Fintype.card I ≤ M := by have := hs.space; omega
  linarith only [hd,total_error L X G R hx hp hs hh,Nat.mul_le_mul_right (3*r+1) hm]

theorem classify (hs : Data L G R M q r) :
    (∃ X, Feasible L X q ∧ value (weight G R) X + (q:ℝ)*(M+2*(r:ℝ)) <
      (q:ℝ)*(2*Fintype.card I)) ∨ ∃ P, Reconstructed L G R M q r P := by
  have hl : ∀ i, Fintype.card I+q < (L i).card := fun i => by rw [hs.length]; exact hs.space
  obtain ⟨X,hx⟩ := optimum L (weight G R) hs.positive (fun i => (hl i).le)
  by_cases hh : High X G R M q r
  · obtain ⟨a,b,hp⟩ := prices L (weight G R) X hx hs.positive hl
      (fun i c _ => weight_small G R i c)
    exact Or.inr (reconstruct L X G R hx.toFeasible hp hs hh)
  exact Or.inl ⟨X,hx.toFeasible,not_le.mp hh⟩

end
end ListEFL.Stars
end StarReconstruct

section StarInjection
namespace ListEFL.Stars
open Finset
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
  (L : I → Finset C) (w : I → C → ℕ) (X D : I → C → ℝ) {q : ℕ}
variable (F : I → Finset C) (h : I → ℕ) {k : ℕ}
variable {m M : ℕ} {z : ℝ}

structure Room (q m k : ℕ) (z : ℝ) : Prop extends Deletions F h q k where
  lo : 0 ≤ z
  hi : z ≤ 1
  enough : (m:ℝ)*((q:ℝ)*k + 2*(∑ i, (h i:ℝ))) ≤ z*q*q*((m:ℝ)-Fintype.card I)

omit [DecidableEq I] in
theorem mix_slack (hx : Feasible L X q) (hd : Room F h q m k z) (hm : 0 < m)
    (c : C) : (q:ℝ)*(∑ i, mix X (flat L q m) z i c) + 2*(∑ i, (h i:ℝ)) ≤ q*((q:ℝ)-k) := by
  unfold mix
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hq : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₁ := mul_le_mul_of_nonneg_left (hx.col c)
    (mul_nonneg (mul_nonneg hm'.le hq) (sub_nonneg.mpr hd.hi))
  have h₂ := mul_le_mul_of_nonneg_left (flat_columns L hm q c) (mul_nonneg hd.lo hq)
  apply le_of_mul_le_mul_left _ hm'
  linarith only [h₁,h₂,hd.enough]

def overhead (I : Type) [Fintype I] (h : I → ℕ) (q k : ℕ) (z : ℝ) :=
  2*z*Fintype.card I*q + 2*(Fintype.card I * (k:ℝ) + (∑ i, (h i:ℝ)))

theorem inject_after_mix (hx : Feasible L X q) (hd : Room F h q m k z)
    (hm : Fintype.card I+q ≤ m) (hl : ∀ i, (L i).card = m) (hw : ∀ i c, w i c ≤ 2) :
    ∃ f : I ↪ C, (∀ i, f i ∈ L i \ F i) ∧
      (q:ℝ)*(∑ i, (w i (f i):ℝ)) ≤ value w X + overhead I h q k z := by
  have hf := flat_ok L hd.positive hm hl
  have hy := mix_ok L X _ hx hf hd.lo hd.hi
  have hm' : 0 < m := by have := hd.positive; omega
  obtain ⟨f,hs,he⟩ := deletion L w _ F h hy hd.toDeletions (mix_slack L X F h hx hd hm') hw
  exact ⟨f,hs,by unfold overhead; linarith only [he,mix_cost L w X _ hx hf hw hd.lo]⟩

theorem generic_injection (hd : Room F h q m k z) (hm : Fintype.card I+q < m)
    (hl : ∀ i, (L i).card = m) (hw : ∀ i c, w i c ≤ 2)
    (ht : ∀ i, (∑ c ∈ L i, w i c) ≤ M) :
    ∃ f : I ↪ C, (∀ i, f i ∈ L i \ F i) ∧
      (q:ℝ)*(∑ i, (w i (f i):ℝ)) ≤ max ((q:ℝ)*Fintype.card I)
        ((q:ℝ)*(2*Fintype.card I - 2*(m:ℝ)+M+2*q)) + overhead I h q k z := by
  obtain ⟨X,hx,he⟩ := star_cost L w hd.positive hm (fun i => (hl i).ge) (fun i c _ => hw i c) ht
  obtain ⟨f,hf,hc⟩ := inject_after_mix L w X F h hx.toFeasible hd hm.le hl hw
  exact ⟨f,hf,hc.trans (add_le_add_left he _)⟩

variable (G : Finset C) (R : I → Finset C) {r : ℕ}

theorem classified_injection (hs : Data L G R M q r) :
    (∃ P, Reconstructed L G R M q r P) ∨
    ∀ (F : I → Finset C) (h : I → ℕ) (k : ℕ) (z : ℝ), Room F h q M k z →
    ∃ f : I ↪ C, (∀ i, f i ∈ L i \ F i) ∧
      (q:ℝ)*((∑ i, (weight G R i (f i):ℝ)) + M + 2*(r:ℝ)) <
        (q:ℝ)*(2*Fintype.card I) + overhead I h q k z := by
  rcases classify L G R hs with ⟨X,hx,hc⟩|hr
  · right
    intro F h k z hd
    obtain ⟨f,hf,he⟩ := inject_after_mix L (weight G R) X F h hx hd hs.space.le
      hs.length (weight_small G R)
    exact ⟨f,hf,by linarith only [hc,he]⟩
  exact Or.inl hr

end
end ListEFL.Stars
end StarInjection
