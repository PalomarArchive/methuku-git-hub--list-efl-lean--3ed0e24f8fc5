module

public import ListEFL.HigherEdges
public import ListEFL.SmallReserves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FewVolume
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

def PairVolume (E : C → Finset (Fin m)) (J : Finset C) (β : ℝ) :=
  ∀ c ∈ J, β*m*((m : ℝ)-1) ≤ ((E c).card : ℝ)*((E c).card-1 : ℝ)

omit [DecidableEq C] in
theorem pair_volume (hm : 2 ≤ m) (hδ : 0 < ξ) (hl : 2 ≤ ξ*m)
    (he : ∀ c ∈ J, ξ*m ≤ ((E c).card : ℝ)) : PairVolume E J (ξ^2/4) := by
  intro c hc
  have hb := he c hc
  have hu : 0 ≤ ξ*m := by positivity
  have h₁ := mul_le_mul hb (show ξ*m/2 ≤ ((E c).card : ℝ)-1 by linarith only [hb,hl])
    (by positivity) (Nat.cast_nonneg _)
  have hn : (2 : ℝ) ≤ m := by exact_mod_cast hm
  linarith only [h₁,mul_nonneg (sq_nonneg ξ) (sq_nonneg (m : ℝ)),
    mul_nonneg (sq_nonneg ξ) (Nat.cast_nonneg (α := ℝ) m)]

omit [DecidableEq C] in
theorem volume (hm : 2 ≤ m) (hc : CodegreeLE E J t) (ha : A ⊆ J)
    (hh : H ⊆ J) (hd : Disjoint A H) (hs : A.card + H.card ≤ s + t)
    (hv : PairVolume E J β) :
    (m : ℝ)/2 * ((A.card : ℝ)-t+β*H.card) ≤
      (↑(∑ w, min s (misses E A w)) : ℝ) := by
  have h₁ := truncated_count hc ha hh hd hs univ
  simp only [card_univ,Fintype.card_fin,univ_inter] at h₁
  have h₂ (c) (hc : c ∈ H) :
      β*m*((m : ℝ)-1) ≤ (↑((E c).card * ((E c).card - 1)) : ℝ) := by
    refine (hv c (hh hc)).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by
      rcases Nat.eq_zero_or_pos (E c).card with he|he
      · simp [he]
      rw [Nat.cast_sub he,Nat.cast_one]) (Nat.cast_nonneg _)
  have h₃ := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at h₃
  have h₄ := Nat.cast_le (α := ℝ) |>.mpr h₁
  rw [Nat.cast_add,Nat.cast_add] at h₄
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one] at h₄
  have hn : (2 : ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left _ (show 0 < (m : ℝ)-1 by linarith only [hn])
  linarith only [h₃,h₄]

end
end ListEFL.Few
end FewVolume

section FewRows
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

omit [DecidableEq C] in
/-- Transferring a lower bound from vertices to actual copies of
rows. The error counts the missing positions, including the diagonal. -/
theorem positions (R : Finset I) (z : I → Fin m) (u : Fin m → ℕ)
    (ht : ∀ w, (R.filter fun i => z i = w).card ≤ t) (hu : ∀ w, u w ≤ s)
    (he : N = t*m) (hr : (N : ℝ) ≤ R.card+d*N) :
    (t : ℝ)*(↑(∑ w, u w) : ℝ) ≤ (↑(∑ i ∈ R, u (z i)) : ℝ) + d*N*s := by
  have h₁ := Exchange.traffic_sum R z ht (fun w => s-u w)
  have h₂ (w) : s-u w + u w = s := Nat.sub_add_cancel (hu w)
  have hx : (∑ i ∈ R, (s-u (z i))) + (∑ i ∈ R, u (z i)) = R.card*s := by
    rw [← sum_add_distrib]
    simp only [h₂,sum_const,smul_eq_mul]
  have hy : (∑ w, (s-u w))+(∑ w, u w) = m*s := by
    rw [← sum_add_distrib]
    simp only [h₂,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  have hh := congrArg (t * ·) hy
  rw [mul_add,← mul_assoc,← he] at hh
  have hz : R.card*s + t*(∑ w, u w) ≤ N*s + ∑ i ∈ R, u (z i) := by omega
  have hl := Nat.cast_le (α := ℝ) |>.mpr hz
  simp only [Nat.cast_add,Nat.cast_mul] at hl
  linarith only [hl,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) s)]

omit [DecidableEq C] in
theorem huge_rows (R : Finset I) (z : I → Fin m)
    (ht : ∀ w, (R.filter fun i => z i = w).card ≤ t) (he : N = t*m)
    (hr : (N : ℝ) ≤ R.card+d*N)
    (hm : 2 ≤ m) (hc : CodegreeLE E J t) (ha : A ⊆ J)
    (hh : H ⊆ J) (hd : Disjoint A H) (hs : A.card + H.card ≤ s + t)
    (hv : PairVolume E J β) :
    (N : ℝ)/2 * ((A.card : ℝ)-t+β*H.card) ≤
      (∑ i ∈ R, (↑(min s (misses E A (z i))) : ℝ)) + d*N*s := by
  have h₁ := volume hm hc ha hh hd hs hv
  have h₂ := positions R z (fun w => min s (misses E A w)) ht (fun _ => min_le_left _ _) he hr
  rw [Nat.cast_sum (s := R)] at h₂
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) t)).trans h₂)
  rw [he,Nat.cast_mul]
  exact le_of_eq (by ring)

end
end ListEFL.Few
end FewRows

section FewTrim
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

theorem fraction_eq (U J : Finset C) :
    ((U ∩ J).card : ℝ) = U.card * blocked U J := by
  rcases Nat.eq_zero_or_pos U.card with he|he
  · simp [card_eq_zero.mp he]
  unfold blocked
  field_simp

theorem trunc_loss (U J : Finset C) (s : ℕ) :
    (↑(min s U.card) : ℝ) ≤ (↑(min s (U \ J).card) : ℝ) + s*blocked U J := by
  have hp := blocked_nonneg U J
  have hm := blocked_le U J
  have hh := congrArg ((↑) : ℕ → ℝ) (card_sdiff_add_card_inter U J)
  rw [Nat.cast_add,fraction_eq] at hh
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (min_le_left s U.card)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (min_le_right s U.card)
  rcases le_total s (U \ J).card with he|he
  · rw [min_eq_left he]
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right he]
  linarith only [hh,mul_le_mul_of_nonneg_right h₁ hp,
    mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hm)]

theorem list_loss (U J : Finset C) (s u : ℕ)
    (hf : -(s : ℝ) ≤ f) (hf' : f ≤ s) (he : (U.card : ℝ) = u+f) :
    (↑(min s (U ∩ J).card) : ℝ) ≤
      (2/5)*((↑(min (4*s) u) : ℝ)+f) + 5*s*blocked U J := by
  have hp := blocked_nonneg U J
  rcases le_total (4*s) u with ha|ha
  · rw [min_eq_left ha,Nat.cast_mul,Nat.cast_ofNat]
    have hl := Nat.cast_le (α := ℝ) |>.mpr (min_le_left s (U ∩ J).card)
    linarith only [hl,hf,Nat.cast_nonneg (α := ℝ) s,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hp]
  rw [min_eq_right ha]
  have hl := Nat.cast_le (α := ℝ) |>.mpr (min_le_right s (U ∩ J).card)
  rw [fraction_eq] at hl
  have h₁ : (u : ℝ) ≤ 4*s := by exact_mod_cast ha
  have hu : (U.card : ℝ) ≤ 5*s := by
    linarith only [h₁,he,hf']
  linarith only [hl,he,mul_le_mul_of_nonneg_right hu hp,Nat.cast_nonneg (α := ℝ) U.card]

end
end ListEFL.Few
end FewTrim

section FewExtra
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

def trim (U : Finset C) (s : ℕ) :=
  (exists_subset_card_eq (min_le_right s U.card)).choose

omit [DecidableEq C] in
theorem trim_sub (U : Finset C) (s : ℕ) : trim U s ⊆ U :=
  (exists_subset_card_eq (min_le_right s U.card)).choose_spec.1

omit [DecidableEq C] in
theorem trim_card (U : Finset C) (s : ℕ) : (trim U s).card = min s U.card :=
  (exists_subset_card_eq (min_le_right s U.card)).choose_spec.2

def more (E : C → Finset (Fin m)) (A L : Finset C) (w : Fin m) (s : ℕ) :=
  trim ((A.filter fun c => w ∉ E c) ∩ L) s

variable {L : Finset C} {w : Fin m}
theorem more_cap : (more E A L w s).card ≤ s := by
  rw [more,trim_card]
  exact min_le_left _ _

theorem missed (ha : A ⊆ F ∩ J) (L : Finset C) (w : Fin m) (s : ℕ) :
    min s (misses E A w) ≤ (more E A L w s).card + min s ((F \ L) ∩ J).card := by
  let X := A.filter fun c => w ∉ E c
  have he : X \ L ⊆ (F \ L) ∩ J := by
    intro c hc
    obtain ⟨hx,hl⟩ := mem_sdiff.mp hc
    obtain ⟨hf,hj⟩ := mem_inter.mp (ha (mem_filter.mp hx).1)
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hf,hl⟩,hj⟩
  have hb := card_le_card he
  have hh := card_sdiff_add_card_inter X L
  rw [more,trim_card]
  change min s X.card ≤ min s (X ∩ L).card + _
  omega

theorem trim_estimate (ha : A ⊆ F ∩ J) (hs : |f| ≤ s)
    (he : ((F \ L).card : ℝ) = (L \ F).card + f)
    (hu : U.card = min (4*s) ((L \ F) \ J).card) :
    (↑(min s (misses E A w)) : ℝ) ≤
      ((more E A L w s).card : ℝ) + (2/5)*((U.card : ℝ)+f) +
        5*s*(blocked (L \ F) J + blocked (F \ L) J) := by
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (missed (E := E) ha L w s)
  rw [Nat.cast_add] at h₁
  have h₂ := list_loss (F \ L) J s (L \ F).card (abs_le.mp hs).1 (abs_le.mp hs).2 he
  have h₃ := trunc_loss (L \ F) J (4*s)
  rw [← hu,Nat.cast_mul,Nat.cast_ofNat] at h₃
  linarith only [h₁,h₂,h₃,mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (blocked_nonneg (L \ F) J)]

end
end ListEFL.Few
end FewExtra

section FewData
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {R : Finset I} {z : I → Fin m} {L D : I → Finset C} {T : Fin m → Finset C}
    {p : C → ℝ}

def cost (L F J : Finset C) := blocked (L \ F) J + blocked (F \ L) J
def base (D : I → Finset C) (z : I → Fin m) (T : Fin m → Finset C) (i : I) :=
  D i \ T (z i)
def ordinary (D : I → Finset C) (z : I → Fin m) (T : Fin m → Finset C)
    (B : Finset C) (i : I) := base D z T i \ B

/-- Local star data. F is the frequent set before J is removed.
The integer s records the scale of the selected lists D. -/
structure Star (R : Finset I) (z : I → Fin m) (L : I → Finset C)
    (E : C → Finset (Fin m)) (T : Fin m → Finset C) (F J : Finset C)
    (D : I → Finset C) (N t P s : ℕ) (β d : ℝ) : Prop where
  order : 2 ≤ m
  size : N = t*m
  near : (N : ℝ) ≤ R.card+d*N
  limit : R.card ≤ N
  parallel : ∀ w, (R.filter fun i => z i = w).card ≤ t
  lists : ∀ i ∈ R, (L i).card = N
  codegree : CodegreeLE E J t
  pair : PairVolume E J β
  used : ∀ c ∈ J, ∀ w, c ∈ T w ↔ w ∈ E c
  deficit : (F \ J).card + t + P = N
  scale : (s : ℝ) = P + |(F.card : ℝ)-N|
  nonneg : 0 ≤ d
  fine : 100*d ≤ β
  small : β ≤ 1
  loss : ∑ i ∈ R, cost (L i) F J ≤ d*N
  outside : ∀ i ∈ R, D i ⊆ (L i \ F) \ J
  many : ∀ i ∈ R, (D i).card = min (4*s) ((L i \ F) \ J).card

/-- The two tests of (S7), given by their weighted column sums. -/
structure Tests [Fintype C] (R : Finset I) (z : I → Fin m) (T : Fin m → Finset C)
    (D : I → Finset C) (p : C → ℝ) (N s : ℕ) (β d : ℝ) : Prop where
  actual : ∀ c, p c ≤ (↑((R.filter fun i => c ∈ base D z T i).card) : ℝ)
  max : ∀ c, p c ≤ (2/5)*(1-β)*N
  total : (2/5)*(∑ i ∈ R, ((D i).card : ℝ)) - d*N*s ≤ ∑ c, p c

variable (h : Star R z L E T F J D N t P s β d)

include h
theorem gap_le : |(F.card : ℝ)-N| ≤ s := by
  linarith only [h.scale,Nat.cast_nonneg (α := ℝ) P]

theorem difference (hi : i ∈ R) :
    ((F \ L i).card : ℝ) = (L i \ F).card + ((F.card : ℝ)-N) := by
  have hx := congrArg ((↑) : ℕ → ℝ) (card_sdiff_add_card_inter F (L i))
  have hy := congrArg ((↑) : ℕ → ℝ) (card_sdiff_add_card_inter (L i) F)
  rw [Nat.cast_add] at hx hy
  rw [inter_comm,h.lists i hi] at hy
  linarith only [hx,hy]

end
end ListEFL.Few
end FewData

section FewOrdinary
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {R : Finset I} {z : I → Fin m} {L D : I → Finset C} {T : Fin m → Finset C}
    {p : C → ℝ}

variable (h : Star R z L E T F J D N t P s β d)

include h
theorem ordinary_valid (hi : i ∈ R) :
    ordinary D z T B i ⊆ L i \ ((F \ J) ∪ T (z i) ∪ B) := by
  intro c hc
  obtain ⟨hd,hb⟩ := mem_sdiff.mp hc
  obtain ⟨hu,ht⟩ := mem_sdiff.mp hd
  obtain ⟨hl,hf⟩ := mem_sdiff.mp (mem_sdiff.mp (h.outside i hi hu)).1
  exact mem_sdiff.mpr ⟨hl,fun hh => (mem_union.mp hh).elim
    (fun hh => (mem_union.mp hh).elim (fun h => hf (mem_sdiff.mp h).1) ht) hb⟩

theorem ordinary_cap (hi : i ∈ R) : (ordinary D z T B i).card ≤ 4*s := by
  apply le_trans (b := (D i).card)
  · exact card_le_card (sdiff_subset.trans sdiff_subset)
  rw [h.many i hi]
  exact min_le_left _ _

theorem ordinary_count [Fintype C] (hp : Tests R z T D p N s β d) (B : Finset C) :
    (2/5)*(∑ i ∈ R, ((D i).card : ℝ)) - d*N*s -
      (2/5)*(1-β)*N*(B \ F).card ≤ ∑ i ∈ R, ((ordinary D z T B i).card : ℝ) := by
  have hh : (∑ c, p c) = (∑ c ∈ (univ \ (B \ F)), p c) + ∑ c ∈ B \ F, p c :=
    (sum_sdiff (subset_univ _) (f := p)).symm
  have hm := sum_le_sum (s := B \ F) fun c _ => hp.max c
  rw [sum_const,nsmul_eq_mul] at hm
  have he : ∑ c ∈ (univ \ (B \ F)), p c ≤ ∑ i ∈ R, ((ordinary D z T B i).card : ℝ) := by
    rw [← Nat.cast_sum, sum_cards_by_columns _ _ univ (fun _ _ => subset_univ _), Nat.cast_sum]
    refine le_trans (b := ∑ c ∈ (univ \ (B \ F)),
      (↑((R.filter fun i => c ∈ ordinary D z T B i).card) : ℝ)) (sum_le_sum ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _)
    intro c hc
    refine (hp.actual c).trans (Nat.cast_le.mpr (card_le_card ?_))
    intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    have hf := (mem_sdiff.mp (mem_sdiff.mp (h.outside i hi (mem_sdiff.mp hu).1)).1).2
    exact mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨hu,fun hb =>
      (mem_sdiff.mp hc).2 (mem_sdiff.mpr ⟨hb,hf⟩)⟩⟩
  linarith only [hp.total,hh,he,hm]

end
end ListEFL.Few
end FewOrdinary

section FewAdditional
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {R : Finset I} {z : I → Fin m} {L D : I → Finset C} {T : Fin m → Finset C}
    {p : C → ℝ}

variable (h : Star R z L E T F J D N t P s β d)

def extra (E : C → Finset (Fin m)) (A : Finset C) (L : I → Finset C)
    (z : I → Fin m) (s : ℕ) (i : I) := more E A (L i) (z i) s

include h
theorem extra_valid (ha : A ⊆ F ∩ J) (hd : Disjoint A B) (i : I) :
    extra E A L z s i ⊆ L i \ ((F \ J) ∪ T (z i) ∪ B) := by
  intro c hc
  obtain ⟨ha',hl⟩ := mem_inter.mp (trim_sub _ _ hc)
  obtain ⟨hc,he⟩ := mem_filter.mp ha'
  have hj := (mem_inter.mp (ha hc)).2
  refine mem_sdiff.mpr ⟨hl,?_⟩
  intro hh
  rcases mem_union.mp hh with hh|hh
  · rcases mem_union.mp hh with hh|hh
    · exact (mem_sdiff.mp hh).2 hj
    exact he ((h.used c hj _).mp hh)
  exact disjoint_left.mp hd hc hh

theorem separate (ha : A ⊆ F ∩ J) (hi : i ∈ R) :
    Disjoint (extra E A L z s i) (ordinary D z T B i) := by
  refine disjoint_left.mpr fun c hc ho => ?_
  have he := (mem_filter.mp (mem_inter.mp (trim_sub _ _ hc)).1).1
  have hu := (mem_sdiff.mp (mem_sdiff.mp ho).1).1
  exact (mem_sdiff.mp (h.outside i hi hu)).2 (mem_inter.mp (ha he)).2

theorem degree_error :
    R.card*((F.card : ℝ)-N) ≤ N*((F.card : ℝ)-N) + d*N*s := by
  have he := h.near
  have hm : (R.card : ℝ) ≤ N := by exact_mod_cast h.limit
  linarith only [mul_le_mul_of_nonneg_right (show (N : ℝ)-R.card ≤ d*N by linarith only [he])
      (Nat.cast_nonneg (α := ℝ) s),
    mul_le_mul_of_nonneg_left (abs_le.mp (gap_le h)).1 (sub_nonneg.mpr hm)]

theorem extra_total (ha : A ⊆ F ∩ J) :
    (∑ i ∈ R, (↑(min s (misses E A (z i))) : ℝ)) ≤
    (∑ i ∈ R, ((extra E A L z s i).card : ℝ)) +
    (2/5)*((∑ i ∈ R, ((D i).card : ℝ)) + N*((F.card : ℝ)-N)) + 6*d*N*s := by
  have hs := sum_le_sum fun i hi =>
    trim_estimate (E := E) (w := z i) ha (gap_le h) (difference h hi) (h.many i hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have hl := mul_le_mul_of_nonneg_left h.loss (show 0 ≤ (5:ℝ)*s by positivity)
  have hd := h.nonneg
  unfold cost at hl
  unfold extra
  linarith only [hl,hs,degree_error h,show 0 ≤ d*N*s by positivity]

end
end ListEFL.Few
end FewAdditional

section FewGain
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {R : Finset I} {z : I → Fin m} {L D : I → Finset C} {T : Fin m → Finset C}
    {p : C → ℝ}

variable (h : Star R z L E T F J D N t P s β d)

/-- H counts the forbidden frequent names assigned to huge edges.
The argument uses only H+l ≤ P. -/
theorem gain (a b l P f s : ℝ) (ha : a+b = f+P) (hb : 0 ≤ b)
    (hl : 0 ≤ l) (hp : b+l ≤ P) (hs : s = P+|f|) (hd : 0 ≤ d)
    (hu : 100*d ≤ β) (ht : β ≤ 1) :
    2/5*(f+(1-β)*l)+10*d*s ≤ max 0 (a+β*b)/2 := by
  let W := a+β*b
  have hβ : 0 ≤ β := by linarith only [hd,hu]
  have hP : 0 ≤ P := by linarith only [hp,hb,hl]
  have h₁ : f+(1-β)*l ≤ W-β*P := by
    unfold W
    linarith only [ha,mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht)]
  have h₂ : s ≤ 2*P+|W| := by
    have hw : |f| ≤ P+|W| := by
      rw [abs_le]
      obtain ⟨hu,hv⟩ := abs_le.mp (le_refl |W|)
      unfold W at *
      constructor <;> linarith only [ha,hu,hv,hP,hb,hl,hp,
        mul_le_mul_of_nonneg_right ht hb,mul_nonneg hβ hb]
    linarith only [hs,hw]
  have h₃ : (2/5)*W + |W|/10 ≤ max 0 W/2 := by
    rcases le_total 0 W with hn|hn
    · rw [max_eq_right hn,abs_of_nonneg hn]
      linarith only []
    rw [max_eq_left hn,abs_of_nonpos hn]
    linarith only [hn]
  have h₄ := mul_le_mul_of_nonneg_right (hu.trans ht) (abs_nonneg W)
  have h₅ := mul_le_mul_of_nonneg_right hu hP
  change _ ≤ max 0 W/2
  linarith only [h₁,h₃,h₄,h₅,mul_nonneg hβ hP,mul_le_mul_of_nonneg_left h₂ hd]

include h
theorem partition (B : Finset C) :
    ((F ∩ J) \ B).card + ((F ∩ J) ∩ B).card ≤ s+t ∧
    (↑(((F ∩ J) \ B).card) : ℝ)-t+((F ∩ J) ∩ B).card =
      ((F.card : ℝ)-N)+P := by
  have he := card_sdiff_add_card_inter (F ∩ J) B
  have hh := card_sdiff_add_card_inter F J
  have hd := h.deficit
  have hu : (F ∩ J).card + N = F.card + P + t := by omega
  have h₁ := congrArg ((↑) : ℕ → ℝ) hu
  simp only [Nat.cast_add] at h₁
  rw [he]
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add]
    linarith only [h₁,h.scale,le_abs_self ((F.card : ℝ)-N)]
  have h₂ := congrArg ((↑) : ℕ → ℝ) he
  rw [Nat.cast_add] at h₂
  linarith only [h₁,h₂]

end
end ListEFL.Few
end FewGain

section FewLower
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {R : Finset I} {z : I → Fin m} {L D : I → Finset C} {T : Fin m → Finset C}
    {p : C → ℝ}

variable (h : Star R z L E T F J D N t P s β d)

include h
theorem huge_credit (hb : B.card ≤ P) :
    (N : ℝ)*(2/5*(((F.card : ℝ)-N)+(1-β)*(B \ F).card) + 10*d*s) ≤
      (∑ i ∈ R, (↑(min s (misses E ((F ∩ J) \ B) (z i))) : ℝ)) + d*N*s := by
  let A := (F ∩ J) \ B
  let H := (F ∩ J) ∩ B
  have ha : A ⊆ J := sdiff_subset.trans inter_subset_right
  have hh : H ⊆ J := inter_subset_left.trans inter_subset_right
  have hd : Disjoint A H := disjoint_left.mpr fun _ h₁ h₂ =>
    (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2
  have hl : H.card + (B \ F).card ≤ P := by
    have h₁ : H ⊆ B ∩ F := fun _ hc =>
      mem_inter.mpr ⟨(mem_inter.mp hc).2,(mem_inter.mp (mem_inter.mp hc).1).1⟩
    have h₂ := card_le_card h₁
    have h₃ := card_sdiff_add_card_inter B F
    omega
  obtain ⟨hu,he⟩ := partition h B
  have hx := gain _ _ _ _ _ _ he (Nat.cast_nonneg _)
    (Nat.cast_nonneg (α := ℝ) (B \ F).card) (by exact_mod_cast hl) h.scale
    h.nonneg h.fine h.small
  refine le_trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) N)) ?_
  have hf := huge_rows R z h.parallel h.size h.near h.order h.codegree ha hh hd hu h.pair
  change (N : ℝ)*(max 0 ((A.card : ℝ)-t+β*H.card)/2) ≤ _
  rcases le_total 0 ((A.card : ℝ)-t+β*H.card) with h₀|h₀
  · rw [max_eq_right h₀]
    exact le_trans (le_of_eq (by ring)) hf
  rw [max_eq_left h₀,zero_div,mul_zero]
  have := h.nonneg
  positivity

theorem lower [Fintype C] (hp : Tests R z T D p N s β d) (hb : B.card ≤ P) :
    2*d*N*s ≤ (∑ i ∈ R, ((ordinary D z T B i).card : ℝ)) +
      ∑ i ∈ R, ((extra E ((F ∩ J) \ B) L z s i).card : ℝ) := by
  have hl := huge_credit h hb
  have hu := extra_total h (show (F ∩ J) \ B ⊆ F ∩ J from sdiff_subset)
  have ho := ordinary_count h hp B
  linarith only [hl,hu,ho]

end
end ListEFL.Few
end FewLower

section FewCount
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {R : Finset I} {z : I → Fin m} {L D : I → Finset C} {T : Fin m → Finset C}
    {p : C → ℝ}

variable (h : Star R z L E T F J D N t P s β d)

include h in
/-- Finite form of Section 6.3.2 for arbitrary positive multiplicity.
The lists chosen for different forbidden sets need not agree. -/
theorem count [Fintype C] (hp : Tests R z T D p N s β d) (hb : B.card ≤ P) :
    ∃ X : I → Finset C,
      (∀ i ∈ R, X i ⊆ L i \ ((F \ J) ∪ T (z i) ∪ B)) ∧
      (∀ i ∈ R, (X i).card ≤ 5*s) ∧
      2*d*N*s ≤ ∑ i ∈ R, ((X i).card : ℝ) := by
  let A := (F ∩ J) \ B
  let X := extra E A L z s
  let Y := ordinary D z T B
  have ha : A ⊆ F ∩ J := sdiff_subset
  have hd : Disjoint A B := disjoint_left.mpr fun _ hu hv => (mem_sdiff.mp hu).2 hv
  have he (i) (hi : i ∈ R) : (X i ∪ Y i).card = (X i).card + (Y i).card :=
    card_union_of_disjoint (separate h ha hi)
  refine ⟨fun i => X i ∪ Y i,fun i hi =>
    union_subset (extra_valid h ha hd i) (ordinary_valid h hi),?_,?_⟩
  · intro i hi
    rw [he i hi]
    have hx : (X i).card ≤ s := more_cap
    have hy : (Y i).card ≤ 4*s := ordinary_cap h hi
    omega
  rw [sum_congr rfl (fun i hi => congrArg ((↑) : ℕ → ℝ) (he i hi))]
  simp only [Nat.cast_add,sum_add_distrib]
  rw [add_comm]
  exact lower h hp hb

end
end ListEFL.Few
end FewCount

section FlowFewTests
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

open ListEFL.Exchange (Data Optimum Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}
variable {A : V → I → Finset C} {p : V → C → V → ℝ} {w x : V} {s₀ : ℝ}

/-- Local data for each centre with positive deficit. The list tests
are required only at centres that actually need assignments. -/
def SmallTests {H₀ : I → Finset (Fin m)} (G : StarGraph H₀ C)
    (g : Fin m → ℕ) (d : ℝ) (N t : ℕ) :=
  ∀ x, 0 < G.deficit x → ∃ (P s : ℕ) (β : ℝ) (F : Finset C)
    (E : C → Finset (Fin m)) (D : I → Finset C) (p : C → ℝ),
    G.frequent x = F \ G.excluded ∧ G.charge x ≤ P ∧ g x = 2*s ∧
    Few.Star (through H₀ x) (G.other x) G.original E G.blocks F G.excluded D N t P s β (2*d) ∧
    Few.Tests (through H₀ x) (G.other x) G.blocks D p N s β (2*d)

variable {H₀ : I → Finset (Fin m)} {G₀ : StarGraph H₀ C} {g₀ : Fin m → ℕ} {N₀ : ℕ}

omit [DecidableEq I] in
theorem SmallTests.abundant (h : G₀.SmallTests g₀ d N₀ t) : G₀.Abundance g₀ d N₀ := by
  intro x hx B hb
  obtain ⟨P,s,β,F,E,D,p,hf,hu,he,hs,ht⟩ := h x hx
  obtain ⟨X,hx,hb,hc⟩ := Few.count hs ht (hb.trans hu)
  rw [he,hf]
  refine ⟨X,hx,fun i hi => ?_,?_⟩
  · have := hb i hi
    omega
  push_cast
  exact le_trans (le_of_eq (by ring)) hc

theorem SmallTests.supply (h : G₀.SmallTests g₀ d N₀ t)
    (hy : (G₀.centres.card : ℝ) ≤ d*m/3000) : G₀.SupplyTests g₀ d m N₀ t :=
  Or.inr ⟨hy,h.abundant⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFewTests

section FewPrices
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {V X : Type} (Y : Finset V) (R : V → Finset I) (L : I → Finset C) (F₀ : V → Finset C)

theorem singleton_sum (U J : Finset C) : ∑ c ∈ J, blocked U {c} = blocked U J := by
  have hh (c : C) : blocked U {c} = if c ∈ U then 1/(U.card : ℝ) else 0 := by
    by_cases hc : c ∈ U
    · have he : U ∩ {c} = {c} := inter_eq_right.mpr (singleton_subset_iff.mpr hc)
      simp [blocked,he,hc]
    have he : U ∩ {c} = ∅ := by ext; simp; grind
    simp [blocked,he,hc]
  simp_rw [hh]
  rw [sum_ite_mem,sum_const,nsmul_eq_mul,inter_comm,← mul_div_assoc,mul_one]
  rfl

def price (c : C) := ∑ v ∈ Y, ∑ i ∈ R v, cost (L i) (F₀ v) {c}

theorem cost_pos (U F J : Finset C) : 0 ≤ cost U F J :=
  add_nonneg (blocked_nonneg _ _) (blocked_nonneg _ _)

theorem price_pos (c : C) : 0 ≤ price Y R L F₀ c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => cost_pos _ _ _

theorem price_sum (J : Finset C) :
    ∑ c ∈ J, price Y R L F₀ c = ∑ v ∈ Y, ∑ i ∈ R v, cost (L i) (F₀ v) J := by
  unfold price
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [show
    (∑ c ∈ J, cost (L i) (F₀ v) {c}) =
      ∑ c ∈ J, (blocked (L i \ F₀ v) {c} + blocked (F₀ v \ L i) {c}) by rfl,
    sum_add_distrib,singleton_sum,singleton_sum,cost]

theorem price_total (J : Finset C) (hr : ∀ v ∈ Y, (R v).card ≤ N) :
    ∑ c ∈ J, price Y R L F₀ c ≤ Y.card*(N*2 : ℝ) := by
  rw [price_sum,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v hv
  refine le_trans (b := ∑ _ ∈ R v, (1+1:ℝ)) (sum_le_sum (fun i _ =>
    add_le_add (blocked_le _ _) (blocked_le _ _))) ?_
  rw [sum_const,nsmul_eq_mul]
  linarith only [Nat.cast_le (α := ℝ) |>.mpr (hr v hv)]

end
end ListEFL.Few
end FewPrices

section FewGreedy
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {V X : Type} (Y : Finset V) (R : V → Finset I) (L : I → Finset C) (F₀ : V → Finset C)

theorem cheap (hr : ∀ v ∈ Y, (R v).card ≤ N) (hJ : N ≤ 2*J.card) (hn : 0 < N) :
    ∃ c ∈ J, price Y R L F₀ c ≤ 4*Y.card := by
  obtain ⟨c,hc,hm⟩ := exists_min_image J (price Y R L F₀) (card_pos.mp (by omega))
  refine ⟨c,hc,?_⟩
  have hu := (sum_le_sum hm).trans (price_total Y R L F₀ J hr)
  rw [sum_const,nsmul_eq_mul] at hu
  have hh : (N : ℝ) ≤ 2*J.card := by exact_mod_cast hJ
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < N by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_right hh (price_pos Y R L F₀ c)]

/-- Choose different names for all huge rows while protecting
all the tests at a small set of centres. -/
theorem choose_huge [Nonempty C] [DecidableEq X] (S : Finset X) (K : X → Finset C)
    (hr : ∀ v ∈ Y, (R v).card ≤ N) (hs : 2*S.card ≤ N)
    (hk : ∀ i ∈ S, N ≤ (K i).card) :
    ∃ f : X → C, (∀ i ∈ S, f i ∈ K i) ∧ Set.InjOn f (S : Set X) ∧
      ∀ i ∈ S, price Y R L F₀ (f i) ≤ 4*Y.card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary C,by simp⟩
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hs
    obtain ⟨f,hf,hu,hh⟩ := ih (by omega) (fun j hj => hk j (mem_insert_of_mem hj))
    have ha := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := K i) (s₂ := S.image f))
    have hb := (card_le_card (inter_subset_right (s₁ := K i) (s₂ := S.image f))).trans card_image_le
    have hc := hk i (mem_insert_self _ _)
    have hz : K i \ (K i ∩ S.image f) = K i \ S.image f := by ext; simp
    rw [hz] at ha
    obtain ⟨c,he,hp⟩ := cheap Y R L F₀ (J := K i \ S.image f) hr (by omega) (by omega)
    obtain ⟨hc',hn⟩ := mem_sdiff.mp he
    let g := Function.update f i c
    have hg : g i = c := Function.update_self _ _ _
    have heq (j) (hj : j ∈ S) : g j = f j :=
      Function.update_of_ne (show j ≠ i by rintro rfl; contradiction) _ _
    refine ⟨g,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [hg]
      rw [heq j hj]; exact hf j hj
    · intro j hj k hk h
      rcases mem_insert.mp hj with hj'|hj' <;> rcases mem_insert.mp hk with hk'|hk'
      · exact hj'.trans hk'.symm
      · rw [hj',hg,heq k hk'] at h
        exact (hn (mem_image.mpr ⟨_,hk',h.symm⟩)).elim
      · rw [hk',hg,heq j hj'] at h
        exact (hn (mem_image.mpr ⟨_,hj',h⟩)).elim
      rw [heq j hj',heq k hk'] at h
      exact hu hj' hk' h
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · rwa [hg]
    rw [heq j hj]; exact hh _ hj

end
end ListEFL.Few
end FewGreedy

section FewSimultaneous
namespace ListEFL.Few
open Finset Large Exclusions
noncomputable section
open Classical
variable {I C : Type} [DecidableEq C] {m N t s P : ℕ} {i : I}
  {J A B F U H : Finset C} {E : C → Finset (Fin m)} {β d ξ f : ℝ}

variable {V X : Type} (Y : Finset V) (R : V → Finset I) (L : I → Finset C) (F₀ : V → Finset C)

/-- The simultaneous estimate (S5). No independence of the selected
colours and the later tests is needed. -/
theorem simultaneous_huge [Nonempty C] [DecidableEq X] (S : Finset X) (K : X → Finset C)
    (hr : ∀ v ∈ Y, (R v).card ≤ N) (hs : 2*S.card ≤ N)
    (hk : ∀ i ∈ S, N ≤ (K i).card) (hl : S.card*(4*(Y.card : ℝ)) ≤ d*N) :
    ∃ f : X → C, (∀ i ∈ S, f i ∈ K i) ∧ Set.InjOn f (S : Set X) ∧
      ∀ v ∈ Y, ∑ i ∈ R v, cost (L i) (F₀ v) (S.image f) ≤ d*N := by
  obtain ⟨f,hf,hu,hh⟩ := choose_huge Y R L F₀ S K hr hs hk
  refine ⟨f,hf,hu,?_⟩
  have he := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,← sum_image hu,price_sum] at he
  intro v hv
  exact (single_le_sum (f := fun v => ∑ i ∈ R v, cost (L i) (F₀ v) (S.image f))
    (fun _ _ => sum_nonneg (fun _ _ => cost_pos _ _ _)) hv).trans (he.trans hl)

end
end ListEFL.Few
end FewSimultaneous
