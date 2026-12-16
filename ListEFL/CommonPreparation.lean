module

public import ListEFL.MixedCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section NearVisits
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

/-- Working-list occurrences, counted on the original graph rows. -/
def visits (x : Fin n) (c : P.Colour) :=
  ((P.graphStar x).filter fun i => c ∈ L i).card

def total (c : P.Colour) := ∑ x, visits P L x c

def outside (x : Fin n) := ∑ i ∈ P.graphStar x, (L i \ C).card

def absences (x : Fin n) := ∑ c ∈ C, (t*n - visits P L x c)

def popular (K : ℕ) := univ.filter fun c => n*(t*n) < total P L c + K

def active (h : ℕ) (x : Fin n) := C.filter fun c => h ≤ visits P L x c

def inactive (h : ℕ) (x : Fin n) := C \ active P L C h x

def cost := ∑ x, P.starCost x C

theorem graph_bound (x : Fin n) : (P.graphStar x).card ≤ t*n :=
  (P.graphStar_bound x).trans (Nat.mul_le_mul_left t (Nat.sub_le _ _))

theorem visit_bound (x : Fin n) (c : P.Colour) :
    visits P L x c ≤ (P.graphStar x).card := card_filter_le _ _

theorem visit_limit (x : Fin n) (c : P.Colour) : visits P L x c ≤ t*n :=
  (visit_bound P L x c).trans (graph_bound P x)

theorem total_defect (c : P.Colour) :
    (∑ x, (t*n - visits P L x c)) + total P L c = n*(t*n) := by
  rw [total, ← sum_add_distrib]
  simp only [Nat.sub_add_cancel (visit_limit P L _ c), sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]

theorem absent_identity (x : Fin n) :
    absences P L C x = ∑ i ∈ P.graphStar x, (C \ L i).card +
      C.card*(t*n-(P.graphStar x).card) := by
  rw [sum_cards_by_columns (P.graphStar x) (fun i => C \ L i) C (fun _ _ => sdiff_subset)]
  rw [absences, ← smul_eq_mul C.card, ← sum_const, ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  simp only [mem_sdiff, hc, true_and]
  have h₁ := card_filter_add_card_filter_not (s := P.graphStar x) (fun i => c ∈ L i)
  have h₂ := graph_bound P x
  unfold visits
  omega

theorem outside_identity (x : Fin n) :
    outside P L C x = ∑ c ∈ univ \ C, visits P L x c := by
  rw [outside, sum_cards_by_columns (P.graphStar x) (fun i => L i \ C)
    (univ \ C) (fun _ _ => sdiff_subset_sdiff (subset_univ _) (Subset.refl _))]
  refine sum_congr rfl fun c hc => ?_
  simp only [visits, mem_sdiff, (mem_sdiff.mp hc).2, not_false_eq_true, and_true]

theorem outside_total :
    ∑ x, outside P L C x = ∑ c ∈ univ \ C, total P L c := by
  simp only [outside_identity,total]
  rw [sum_comm]

theorem absent_total :
    ∑ x, absences P L C x = ∑ c ∈ C, ∑ x, (t*n-visits P L x c) := by
  unfold absences
  rw [sum_comm]

end
end ListEFL.Near
end NearVisits

section NearCost
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

theorem integer_cost {η : ℝ} (hc : P.Common η) :
    ∃ T : Finset P.Colour, T.card = t*n ∧ (cost P T:ℝ) ≤ η*n*((t*n:ℕ):ℝ)^2 := by
  obtain ⟨A,ha,hb⟩ := hc
  exact ⟨A,ha, by simpa only [cost,Nat.cast_sum,Instance.commonCost] using hb⟩

theorem cost_missing :
    2*missing P.edges univ t*(t*n) ≤ cost P T := by
  rw [← gap_sum P, sum_mul]
  exact sum_le_sum fun _ _ => Nat.le_add_left _ _

theorem before_outside (hw : Released P L W b j M) :
    ∑ x, outside P L T x ≤ cost P T := by
  apply sum_le_sum
  intro x _
  apply le_trans _ (Nat.le_add_right _ _)
  apply sum_le_sum
  exact fun i _ => (card_le_card (sdiff_subset_sdiff (hw.small i) (Subset.refl T))).trans
    (Nat.le_add_right _ _)

theorem before_absent (hn : 1 ≤ n) (hT : T.card = t*n) (hw : Released P L W b j M) :
    ∑ x, absences P L T x ≤ cost P T + n*(t*n*(j+t)) := by
  have hs (x : Fin n) : absences P L T x ≤ P.starCost x T + t*n*(j+t) := by
    have hh (i : P.Row) (_ : i ∈ P.graphStar x) :
        (T \ L i).card ≤ distance (P.lists i) T + j := by
      have h₁ : T \ L i ⊆ (T \ P.lists i) ∪ (P.lists i \ L i) := by
        intro c hc
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
        by_cases hp : c ∈ P.lists i
        · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hp,hb⟩))
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha,hp⟩))
      have h₂ := (card_le_card h₁).trans (card_union_le _ _)
      have h₃ := hw.close i
      unfold distance at *
      omega
    have hy := sum_le_sum hh
    rw [sum_add_distrib,sum_const,smul_eq_mul] at hy
    have ht : t*n-(P.graphStar x).card = (t*(n-1)-(P.graphStar x).card)+t := by
      have h₁ := P.graphStar_bound x
      have h₂ : t*(n-1)+t = t*n := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
      omega
    rw [absent_identity, hT, ht, Instance.starCost]
    linarith only [hy, Nat.mul_le_mul_right j (graph_bound P x)]
  have hx := sum_le_sum (s := univ) fun x _ => hs x
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hx
  exact hx

theorem discarded :
    (T \ popular P L K).card*K ≤ ∑ x, absences P L T x := by
  have hp (c) (hc : c ∈ T \ popular P L K) :
      K ≤ ∑ x, (t*n-visits P L x c) := by
    have h₁ := (mem_sdiff.mp hc).2
    simp only [popular, mem_filter, mem_univ, true_and, not_lt] at h₁
    have h₂ := total_defect P L c
    omega
  have hb := sum_le_sum hp
  rw [sum_const,smul_eq_mul] at hb
  rw [absent_total]
  exact hb.trans (sum_le_sum_of_subset sdiff_subset)

theorem admitted :
    (popular P L K \ T).card*(n*(t*n)-K) ≤ ∑ x, outside P L T x := by
  have hp (c) (hc : c ∈ popular P L K \ T) : n*(t*n)-K ≤ total P L c := by
    have h₁ := (mem_filter.mp (mem_sdiff.mp hc).1).2
    omega
  have hb := sum_le_sum hp
  rw [sum_const,smul_eq_mul] at hb
  rw [outside_total]
  exact hb.trans (sum_le_sum_of_subset (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)))

end
end ListEFL.Near
end NearCost

section NearPalette
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

theorem diff_card {C T : Finset P.Colour} (hl : (T \ C).card ≤ r)
    (hu : (C \ T).card ≤ r) (ht : T.card = t*n) :
    t*n ≤ C.card + r ∧ C.card ≤ t*n + r := by
  have ha := card_sdiff_add_card_inter T C
  have hb := card_sdiff_add_card_inter C T
  rw [inter_comm C T] at hb
  omega

theorem outside_cost (hw : Released P L W b j M) (hl : (T \ C).card ≤ r) :
    ∑ x, outside P L C x ≤ cost P T + n*(t*n*r) := by
  have hv (x : Fin n) : outside P L C x ≤ outside P L T x + t*n*r := by
    have h₁ (i : P.Row) (_ : i ∈ P.graphStar x) : (L i \ C).card ≤ (L i \ T).card + r := by
      have hs : L i \ C ⊆ (L i \ T) ∪ (T \ C) := by
        intro c hc
        obtain ⟨ha,hb⟩ := mem_sdiff.mp hc
        by_cases hp : c ∈ T
        · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hp,hb⟩))
        · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨ha,hp⟩))
      exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hl _))
    have h₂ := sum_le_sum h₁
    rw [sum_add_distrib,sum_const,smul_eq_mul] at h₂
    exact h₂.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r (graph_bound P x)) _)
  have h₃ := sum_le_sum (s := univ) fun x _ => hv x
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h₃
  exact h₃.trans (Nat.add_le_add_right (before_outside P L T W hw) _)

structure Palette (K r E : ℕ) : Prop where
  lower : t*n ≤ C.card + r
  upper : C.card ≤ t*n + r
  internal : ∀ c ∈ C, (∑ x, (t*n-visits P L x c)) < K
  external : ∀ c ∉ C, total P L c + K ≤ n*(t*n)
  errors : ∑ x, outside P L C x ≤ E

theorem choose_palette (hn : 1 ≤ n) (hw : Released P L W b j M) (ht : T.card = t*n)
    (hk : 0 < K) (hk' : K < n*(t*n))
    (hl : cost P T + n*(t*n*(j+t)) ≤ r*K)
    (hu : cost P T ≤ r*(n*(t*n)-K))
    (he : cost P T + n*(t*n*r) ≤ E) :
    Palette P L (popular P L K) K r E := by
  have h₁ := (discarded P L T (K := K)).trans ((before_absent P L T W hn ht hw).trans hl)
  have h₂ := (admitted P L T (K := K)).trans ((before_outside P L T W hw).trans hu)
  have h₃ := Nat.le_of_mul_le_mul_right h₁ hk
  have h₄ := Nat.le_of_mul_le_mul_right h₂ (Nat.sub_pos_of_lt hk')
  obtain ⟨ha,hb⟩ := diff_card P h₃ h₄ ht
  refine ⟨ha,hb,?_,?_,(outside_cost P L _ T W hw h₃).trans he⟩
  · intro c hc
    have := (mem_filter.mp hc).2
    have := total_defect P L c
    omega
  · intro c hc
    simpa only [popular, mem_filter, mem_univ, true_and, not_lt] using hc

theorem palette_free (hc : Palette P L C K r E) (hw : Released P L W b j M)
    (hk : K ≤ n*(t*n)) : Disjoint C W := by
  apply disjoint_left.mpr
  intro c h₁ h₂
  have h₃ := hc.internal c h₁
  have h₄ := total_defect P L c
  have h₅ : total P L c = 0 := by
    apply sum_eq_zero
    intro x _
    have hs : ((P.graphStar x).filter fun i => c ∈ L i) = ∅ :=
      eq_empty_of_forall_notMem fun i hi => disjoint_left.mp (hw.free i) (mem_filter.mp hi).2 h₂
    exact card_eq_zero.mpr hs
  omega

end
end ListEFL.Near
end NearPalette

section NearExceptional
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

/-- The graph deficit here includes the cost of all higher edges. -/
def exceptional (p : ℕ) := univ.filter fun x => p < gap P x ∨ p*(t*n) < outside P L C x

def frequent (h : ℕ) (x : Fin n) :=
  (univ \ C).filter fun c => h ≤ visits P L x c

theorem exceptional_cost (hc : Palette P L C K r E) :
    (exceptional P L C p).card*(p*(t*n)) ≤ 2*missing P.edges univ t*(t*n) + E := by
  have hs (x) (hx : x ∈ exceptional P L C p) :
      p*(t*n) ≤ gap P x*(t*n) + outside P L C x := by
    rcases (mem_filter.mp hx).2 with h | h
    · exact (Nat.mul_le_mul_right _ h.le).trans (Nat.le_add_right _ _)
    · exact h.le.trans (Nat.le_add_left _ _)
  have ht := sum_le_sum hs
  rw [sum_const, smul_eq_mul] at ht
  have hu := ht.trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_add_distrib, ← sum_mul, gap_sum] at hu
  exact hu.trans (Nat.add_le_add_left hc.errors _)

theorem regular {x : Fin n} (hx : x ∉ exceptional P L C p) :
    gap P x ≤ p ∧ outside P L C x ≤ p*(t*n) := by
  simpa only [exceptional,mem_filter,mem_univ,true_and,not_or,not_lt] using hx

theorem frequent_cost (x : Fin n) :
    (frequent P L C h x).card*h ≤ outside P L C x := by
  have hs (c) (hc : c ∈ frequent P L C h x) : h ≤ visits P L x c := (mem_filter.mp hc).2
  have hh := sum_le_sum hs
  rw [sum_const,smul_eq_mul] at hh
  rw [outside_identity]
  exact hh.trans (sum_le_sum_of_subset (filter_subset _ _))

theorem frequent_sum (hc : Palette P L C K r E) :
    (∑ x, (frequent P L C h x).card)*h ≤ E := by
  rw [sum_mul]
  exact (sum_le_sum fun x _ => frequent_cost P L C x).trans hc.errors

theorem inactive_iff (c : P.Colour) (x : Fin n) :
    c ∈ inactive P L C h x ↔ c ∈ C ∧ visits P L x c < h := by
  simp only [inactive,active,mem_sdiff,mem_filter]
  grind

theorem inactive_column (hc : Palette P L C K r E) {c : P.Colour} (hc' : c ∈ C) :
    (univ.filter fun x => c ∈ inactive P L C h x).card*(t*n-h) < K := by
  have hs (x) (hx : x ∈ univ.filter fun x => c ∈ inactive P L C h x) :
      t*n-h ≤ t*n-visits P L x c := by
    have := ((inactive_iff P L C c x).mp (mem_filter.mp hx).2).2
    omega
  have ht := sum_le_sum hs
  rw [sum_const, smul_eq_mul] at ht
  exact (ht.trans (sum_le_sum_of_subset (subset_univ _))).trans_lt (hc.internal c hc')

end
end ListEFL.Near
end NearExceptional

section NearInactive
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

def missed (x : Fin n) := ∑ i ∈ P.graphStar x, (C \ L i).card

theorem missed_identity (hw : Released P L W b j M) (x : Fin n) :
    missed P L C x + (P.graphStar x).card*M =
      outside P L C x + (P.graphStar x).card*C.card := by
  have hi (i : P.Row) : (C \ L i).card + M = (L i \ C).card + C.card := by
    have h₁ := card_sdiff_add_card_inter C (L i)
    have h₂ := card_sdiff_add_card_inter (L i) C
    rw [inter_comm] at h₂
    have h₃ := hw.length i
    omega
  have hs := sum_congr (s₁ := P.graphStar x) rfl fun i _ => hi i
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hs
  exact hs

theorem missed_limit (hc : Palette P L C K r E) (hw : Released P L W b j M)
    (hm : M+j = t*n) (x : Fin n) :
    missed P L C x ≤ outside P L C x + t*n*(r+j) := by
  have h₁ : C.card ≤ M+(r+j) := by have := hc.upper; omega
  have h₂ := Nat.mul_le_mul_left (P.graphStar x).card h₁
  rw [Nat.mul_add] at h₂
  have h₃ := Nat.mul_le_mul_right (r+j) (graph_bound P x)
  have h₄ := missed_identity P L C W hw x
  omega

theorem missed_sum (hc : Palette P L C K r E) (hw : Released P L W b j M)
    (hm : M+j = t*n) :
    ∑ x, missed P L C x ≤ E + n*(t*n*(r+j)) := by
  have hs := sum_le_sum (s := univ) fun x _ => missed_limit P L C W hc hw hm x
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
  exact hs.trans (Nat.add_le_add_right hc.errors _)

theorem missed_columns (x : Fin n) :
    missed P L C x = ∑ c ∈ C, ((P.graphStar x).card-visits P L x c) := by
  rw [missed,sum_cards_by_columns _ _ C (fun _ _ => sdiff_subset)]
  refine sum_congr rfl fun c hc => ?_
  simp only [mem_sdiff,hc,true_and]
  have h₁ := card_filter_add_card_filter_not (s := P.graphStar x) (fun i => c ∈ L i)
  unfold visits
  omega

theorem inactive_cost (x : Fin n) :
    (inactive P L C h x).card*((P.graphStar x).card-h) ≤ missed P L C x := by
  have hs (c) (hc : c ∈ inactive P L C h x) :
      (P.graphStar x).card-h ≤ (P.graphStar x).card-visits P L x c := by
    have := ((inactive_iff P L C c x).mp hc).2
    omega
  have ht := sum_le_sum hs
  rw [sum_const,smul_eq_mul] at ht
  rw [missed_columns]
  exact ht.trans (sum_le_sum_of_subset sdiff_subset)

theorem inactive_regular (hn : 1 ≤ n) (hs : 2*(t+p+h) ≤ t*n) {x : Fin n}
    (hx : x ∉ exceptional P L C p) :
    (inactive P L C h x).card*(t*n) ≤ 2*missed P L C x := by
  have hg := (regular P L C hx).1
  unfold gap at hg
  have he : t*(n-1)+t = t*n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have hh : t*n ≤ 2*((P.graphStar x).card-h) := by omega
  have hl := Nat.mul_le_mul_left (inactive P L C h x).card hh
  rw [mul_left_comm _ 2] at hl
  exact hl.trans (Nat.mul_le_mul_left 2 (inactive_cost P L C x))

theorem inactive_upper (hn : 1 ≤ n) (hs : 2*(t+p+h) ≤ t*n) (ht : 0 < t)
    (hc : Palette P L C K r E) (hw : Released P L W b j M) (hm : M+j = t*n)
    {x : Fin n} (hx : x ∉ exceptional P L C p) :
    (inactive P L C h x).card ≤ 2*(p+(r+j)) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ht hn)
  refine (inactive_regular P L C hn hs hx).trans ?_
  have ha := (missed_limit P L C W hc hw hm x).trans
    (Nat.add_le_add_right (regular P L C hx).2 _)
  linarith only [ha]

theorem inactive_sum (hn : 1 ≤ n) (hs : 2*(t+p+h) ≤ t*n)
    (hc : Palette P L C K r E) (hw : Released P L W b j M) (hm : M+j = t*n) :
    (∑ x ∈ (exceptional P L C p)ᶜ, (inactive P L C h x).card)*(t*n)
      ≤ 2*(E + n*(t*n*(r+j))) := by
  rw [sum_mul]
  refine (sum_le_sum (fun x hx => inactive_regular P L C hn hs (mem_compl.mp hx))).trans ?_
  rw [← mul_sum]
  exact Nat.mul_le_mul_left 2 ((sum_le_sum_of_subset (subset_univ _)).trans
    (missed_sum P L C W hc hw hm))

theorem active_length (hc : Palette P L C K r E) (hm : M+j = t*n) (x : Fin n) :
    M ≤ (active P L C h x).card + (inactive P L C h x).card + r ∧
      (active P L C h x).card ≤ M+(r+j) := by
  have ha : (active P L C h x).card ≤ C.card := card_le_card (filter_subset _ _)
  have hb : active P L C h x ⊆ C := filter_subset _ _
  rw [inactive,card_sdiff_of_subset hb]
  have := hc.upper
  have := hc.lower
  omega

end
end ListEFL.Near
end NearInactive

section NearPayment
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

/-- Every incidence of an oversized edge uses at least b−1 extra pair slots. -/
theorem large_contribution (hb : 2 ≤ b) (x : Fin n) :
    (star P.edges (oversize P b) x).card*(b-1) ≤ slack P.edges univ t x := by
  classical
  have hi (i : P.Row) (_ : i ∈ star P.edges univ x) :
      1 + (if i ∈ oversize P b then b-1 else 0) ≤ (P.edges i).card - 1 := by
    have := P.size i
    split
    · next h => have := (oversize_iff P).mp h; omega
    · omega
  have hs := (sum_le_sum hi).trans (P.codeg.star_capacity x)
  have he : (star P.edges univ x).filter (fun i => i ∈ oversize P b) =
      star P.edges (oversize P b) x := by ext; simp [and_comm]
  rw [sum_add_distrib, ← sum_filter, he, sum_const, sum_const, smul_eq_mul,
    smul_eq_mul, mul_one] at hs
  unfold slack
  omega

variable (X : Finset (Fin n))

theorem large_mass (hx : X.card + z ≤ b+1) :
    (oversize P b).card*z ≤ ∑ x ∈ Xᶜ, (star P.edges (oversize P b) x).card := by
  have hi (i) (ha : i ∈ oversize P b) : z ≤ (P.edges i \ X).card := by
    have h₁ := card_sdiff_add_card_inter (P.edges i) X
    have h₂ := card_le_card (inter_subset_right (s₁ := P.edges i) (s₂ := X))
    have h₃ := (oversize_iff P).mp ha
    omega
  have hs := sum_le_sum hi
  rw [sum_const,smul_eq_mul,sum_cards_by_columns _ _ Xᶜ
    (fun _ _ => fun x h => mem_compl.mpr (mem_sdiff.mp h).2)] at hs
  refine hs.trans_eq (sum_congr rfl fun x hx' => ?_)
  simp only [star,mem_sdiff,mem_compl.mp hx',not_false_eq_true,and_true]

/-- Distribute the global cost of retiring one colour per large edge,
using at most a tenth of the slack those incidences provide. -/
theorem pay (hb : 2 ≤ b) (hx : X.card + z ≤ b+1) (hq : 10*q ≤ b-1)
    (hz : n ≤ z*q) :
    ∃ a : ↥Xᶜ → ℕ, (∀ x, 10*a x ≤ slack P.edges univ t x) ∧
      ∑ x, a x = (oversize P b).card*Xᶜ.card := by
  let cap (x : Fin n) := (star P.edges (oversize P b) x).card*q
  have h₁ : Xᶜ.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have h₂ : (oversize P b).card*Xᶜ.card ≤ ∑ x : ↥Xᶜ, cap x := by
    have hs := Nat.mul_le_mul_left (oversize P b).card (h₁.trans hz)
    rw [← mul_assoc] at hs
    apply le_trans (hs.trans (Nat.mul_le_mul_right q (large_mass P X hx)))
    rw [sum_mul]
    exact le_of_eq (sum_attach Xᶜ cap).symm
  obtain ⟨a,ha,he⟩ := Parity.fill (fun x : ↥Xᶜ => cap x) _ h₂
  refine ⟨a,fun x => ?_,he⟩
  refine (Nat.mul_le_mul_left 10 (ha x)).trans ?_
  dsimp only [cap]
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ hq).trans (large_contribution P hb x)

end
end ListEFL.Near
end NearPayment

section NearPowers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

def part := s.cut 0 1 (101*s.K)
def perRow := s.cut 0 1 (101*s.K)
def popularGap := s.cut 1 2 1
def irregular := s.cut 1 1 (8*s.K)
def deviation := s.cut 1 1 (300*s.K)
def incident := s.cut 2 3 (290*s.K)
def baseCost := s.cut 2 3 (370*s.K)
def pool := s.cut 0 1 (12*s.K)
def target := s.cut 0 1 (50*s.K)
def sparse := s.cut 1 1 (60*s.K)
def dark := s.cut 1 1 (10*s.K)
def minHeld := s.cut 1 1 (13*s.K)
def dept := s.cut 1 1 (14*s.K)
def spread := s.cut 1 1 (17*s.K)
def frontLoc := s.cut 1 1 (55*s.K)
def frontCol := s.cut 1 1 (55*s.K)
def receiverCost := s.cut 1 1 (40*s.K)
def lot := s.cut 1 1 (20*s.K)
def priority := s.cut 1 1 (10*s.K)
def highList := s.cut 1 1 (9*s.K)

end ListEFL.Sizing.Size
end NearPowers

section NearArithmetic
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem large_order : 10000 ≤ (s.t * s.n) :=
  ((s.num 10000).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem below_gap : (2 * s.popularGap) < (s.n * (s.t * s.n)) :=
  ((s.num 2).times (s.upper 1 2 1)).lt (s.nL.times (s.tL.times s.nL))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem gap_pos : 0 < s.popularGap :=
  (s.num 0).lt (s.lower 1 2 1 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem cost_ok : (s.n * ((s.t * s.n) ^ 2)) ≤ (s.limit * s.baseCost) :=
  ((s.nU.times (s.tU.times s.nU).sq).lt ((s.powerL (500*s.K)).times (s.lower 2 3 (370*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem small_loss : s.baseCost ≤ (s.miss * (s.t * s.n)) :=
  ((s.upper 2 3 (370*s.K)).lt ((s.lower 1 2 (350*s.K) (by have := s.depth; omega)).times (s.tL.times s.nL))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem rare_bound : (s.baseCost + (s.n * ((s.t * s.n) * (s.del0 + s.t)))) ≤ (s.deviation * s.popularGap) :=
  ((((s.upper 2 3 (370*s.K)).shift 2 3 0 (370*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.nU.times ((s.tU.times s.nU).times (((s.upper 1 0 (110*s.K)).shift 1 0 0 0 (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 0 0 0 (by decide) (by decide) (by have := s.depth; omega))))).shift 2 3 0 (370*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 1 1 (300*s.K) (by have := s.depth; omega)).times (s.lower 1 2 1 (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem often_bound : (2 * s.baseCost) ≤ (s.deviation * (s.n * (s.t * s.n))) :=
  (((s.num 2).times (s.upper 2 3 (370*s.K))).lt ((s.lower 1 1 (300*s.K) (by have := s.depth; omega)).times (s.nL.times (s.tL.times s.nL)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem spill_bound : (s.baseCost + (s.n * ((s.t * s.n) * s.deviation))) ≤ s.incident :=
  ((((s.upper 2 3 (370*s.K)).shift 2 3 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.nU.times ((s.tU.times s.nU).times (s.upper 1 1 (300*s.K)))).shift 2 3 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 2 3 (290*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem exception_bound : (s.baseCost + s.incident) ≤ (s.sigma * (s.irregular * (s.t * s.n))) :=
  ((((s.upper 2 3 (370*s.K)).shift 2 3 0 (290*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 2 3 (290*s.K)).shift 2 3 0 (290*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 0 1 (155*s.K) (by have := s.depth; omega)).times ((s.lower 1 1 (8*s.K) (by have := s.depth; omega)).times (s.tL.times s.nL)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem exception_pos : 0 < s.irregular :=
  (s.num 0).lt (s.lower 1 1 (8*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem ample_cut : (s.sigma + s.part) ≤ s.cutoff :=
  ((((s.upper 0 1 (155*s.K)).shift 0 1 0 (101*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (101*s.K)).shift 0 1 0 (101*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 0 1 (100*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pay_size : ((10 * s.perRow) + 1) ≤ s.cutoff :=
  (((((s.num 10).times (s.upper 0 1 (101*s.K))).shift 0 1 0 (101*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 0 1 0 (101*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 0 1 (100*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pay_full : s.n ≤ (s.part * s.perRow) :=
  (s.nU.lt ((s.lower 0 1 (101*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (101*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem initial_small : (4 * (s.t + s.irregular)) ≤ (s.t * s.n) :=
  (((s.num 4).times ((s.tU.shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearArithmetic

section NearInitial
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

structure Plan (b K r E σ p j₀ : ℕ) where
  j : ℕ
  M : ℕ
  L : P.Row → Finset P.Colour
  W : Finset P.Colour
  C : Finset P.Colour
  X : Finset (Fin n)
  a : ↥Xᶜ → ℕ
  removed : j = (oversize P b).card
  few : j ≤ j₀
  length : M+j = t*n
  retired : Released P L W b j M
  palette : Palette P L C K r E
  free : Disjoint C W
  exceptional_eq : X = exceptional P L C p
  small : X.card ≤ σ
  local_payment : ∀ x : ↥Xᶜ, 10*a x ≤ slack P.edges univ t x
  total_payment : ∑ x, a x = j*Xᶜ.card

theorem plan_exists {c₀ j₀ : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (hc : T.card = t*n)
    (he : cost P T ≤ c₀) (hb : 2 ≤ b)
    (hm : 3*missing P.edges univ t < (j₀+1)*(b+1)^2) (hj : 2*j₀ ≤ t*n)
    (hk : 0 < K) (hk' : 2*K < n*(t*n))
    (hl : c₀+n*(t*n*(j₀+t)) ≤ r*K) (hu : 2*c₀ ≤ r*(n*(t*n)))
    (ho : c₀+n*(t*n*r) ≤ E)
    (hs : c₀+E ≤ σ*(p*(t*n))) (hp : 0 < p)
    (hpart : σ+z ≤ b) (hpay : 10*q+1 ≤ b) (hspace : n ≤ z*q) :
    Nonempty (Plan P b K r E σ p j₀) := by
  let j := (oversize P b).card
  have h₁ : j ≤ j₀ := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right
    ((oversize_bound P hb).trans_lt hm))
  let M := t*n-j
  have h₂ : M+j = t*n := Nat.sub_add_cancel (by omega)
  obtain ⟨L,W,hw⟩ := release_card P h₂ (by omega) (le_refl j)
  have hd : cost P T + n*(t*n*(j+t)) ≤ r*K := by
    exact (Nat.add_le_add he (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right h₁ _)))).trans hl
  have hd' : cost P T ≤ r*(n*(t*n)-K) := by
    have hx : n*(t*n) ≤ 2*(n*(t*n)-K) := by omega
    have hy := hu.trans (Nat.mul_le_mul_left r hx)
    rw [mul_left_comm r 2] at hy
    omega
  let C := popular P L K
  have ha : Palette P L C K r E := choose_palette P L T W hn hw hc hk (by omega) hd hd'
    ((Nat.add_le_add_right he _).trans ho)
  let X := exceptional P L C p
  have hx : X.card ≤ σ :=
    Nat.le_of_mul_le_mul_right ((exceptional_cost P L C (p := p) ha).trans
      ((Nat.add_le_add_right ((cost_missing P T).trans he) _).trans hs))
      (Nat.mul_pos hp (Nat.mul_pos ht hn))
  obtain ⟨a,hf,hg⟩ := pay P X hb (by omega : X.card + z ≤ b+1)
    (by omega : 10*q ≤ b-1) hspace
  exact ⟨⟨j,M,L,W,C,X,a,rfl,h₁,h₂,hw,ha,palette_free P L C W ha hw (by omega),
    rfl,hx,hf,hg⟩⟩

end
end ListEFL.Near
end NearInitial

section NearUniform
namespace ListEFL.Sizing.Size
open Near Earlier
variable (s : Size)

abbrev Start (P : Instance s.n s.t) :=
  Plan P s.cutoff s.popularGap s.deviation s.incident s.sigma s.irregular s.del0

theorem near_cost {i : ℕ} (hi : s.limit ≤ i) (P : Instance s.n s.t)
    (hc : P.Common (tolerance i)) :
    ∃ T, T.card = s.t*s.n ∧ cost P T ≤ s.baseCost := by
  obtain ⟨T,hT,hc'⟩ := integer_cost P hc
  have hh := s.at_limit hi s.cost_ok
  rw [Nat.cast_mul, Nat.cast_pow, ← mul_assoc] at hh
  exact ⟨T,hT,by exact_mod_cast hc'.trans hh⟩

theorem near_missing (P : Instance s.n s.t) (T : Finset P.Colour) (he : cost P T ≤ s.baseCost) :
    missing P.edges Finset.univ s.t ≤ s.miss := by
  have hh := Nat.le_of_mul_le_mul_right (((cost_missing P T).trans he).trans s.small_loss)
    (Nat.mul_pos s.mul s.vertices)
  omega

theorem near_start {i : ℕ} (hi : s.limit ≤ i) (P : Instance s.n s.t)
    (hc : P.Common (tolerance i)) :
    missing P.edges Finset.univ s.t ≤ s.miss ∧ Nonempty (s.Start P) := by
  obtain ⟨T,hT,he⟩ := s.near_cost hi P hc
  have hd := s.near_missing P T he
  exact ⟨hd,plan_exists P T s.vertices s.mul hT he s.cutoff_ge
    ((Nat.mul_le_mul_left 3 hd).trans_lt s.drop_strict) s.deletion_small
    s.gap_pos s.below_gap s.rare_bound s.often_bound s.spill_bound s.exception_bound
    s.exception_pos s.ample_cut s.pay_size s.pay_full⟩

end ListEFL.Sizing.Size

namespace ListEFL.Near

/-- Section 9.1 with parameters chosen before the multiplicities. -/
theorem common_start (B K : ℕ) (hb : 1000000 ≤ B) (hk : 10 ≤ K)
    {i n t : ℕ} (hi : B^(500*K) ≤ i) (hn : i+1 ≤ n) (ht : 1 ≤ t)
    (P : Instance n t) (hc : P.Common (tolerance i)) :
    let s : Sizing.Size := ⟨B,K,t,n,hb,hk,ht,hi.trans ((Nat.le_succ i).trans hn)⟩
    missing P.edges Finset.univ t ≤ s.miss ∧ Nonempty (s.Start P) := by
  intro s
  exact s.near_start hi P hc

end ListEFL.Near
end NearUniform

section NearNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem small_set : (s.baseCost + s.incident) ≤ (s.sigma * (s.sparse * (s.t * s.n))) :=
  ((((s.upper 2 3 (370*s.K)).shift 2 3 0 (290*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 2 3 (290*s.K)).shift 2 3 0 (290*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 0 1 (155*s.K) (by have := s.depth; omega)).times ((s.lower 1 1 (60*s.K) (by have := s.depth; omega)).times (s.tL.times s.nL)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem sparse_pos : 0 < s.sparse :=
  (s.num 0).lt (s.lower 1 1 (60*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem sparse_lt : s.sparse ≤ s.irregular :=
  ((s.upper 1 1 (60*s.K)).lt (s.lower 1 1 (8*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem deep_gap : s.dark ≤ s.irregular :=
  ((s.upper 1 1 (10*s.K)).lt (s.lower 1 1 (8*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pool_size : (s.sigma + s.pool) ≤ s.n :=
  ((((s.upper 0 1 (155*s.K)).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (12*s.K)).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem few_heads : (1000 * s.irregular) ≤ (s.t * s.n) :=
  (((s.num 1000).times (s.upper 1 1 (8*s.K))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem start_room : ((s.irregular + (4 * (s.sigma * s.t))) + (2 * s.del0)) < (s.t * s.n) :=
  (((((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 4).times ((s.upper 0 1 (155*s.K)).times s.tU)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 0 (110*s.K))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem enough_held : (s.minHeld + (2 * s.dept)) ≤ (s.pool * s.t) :=
  ((((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (14*s.K))).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 0 1 (12*s.K) (by have := s.depth; omega)).times s.tL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pool_local : ((2 * s.pool) * (s.t + s.dark)) ≤ (s.n * s.dept) :=
  ((((s.num 2).times (s.upper 0 1 (12*s.K))).times ((s.tU.shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (10*s.K)).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.nL.times (s.lower 1 1 (14*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pool_error : ((s.pool * s.sigma) * (s.t ^ 2)) ≤ (s.dept ^ 2) :=
  ((((s.upper 0 1 (12*s.K)).times (s.upper 0 1 (155*s.K))).times s.tU.sq).lt (s.lower 1 1 (14*s.K) (by have := s.depth; omega)).sq
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pool_many : (2 * s.sigma) ≤ s.n :=
  (((s.num 2).times (s.upper 0 1 (155*s.K))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem held_thin : ((s.spread + (s.t * s.target)) + (s.t * s.sigma)) < s.dept :=
  (((((s.upper 1 1 (17*s.K)).shift 1 1 0 (17*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times (s.upper 0 1 (50*s.K))).shift 1 1 0 (17*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (17*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times (s.upper 0 1 (155*s.K))).shift 1 1 0 (17*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (14*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem held_room : (((s.dept + s.frontCol) + s.frontLoc) + s.spread) ≤ s.minHeld :=
  ((((((((s.upper 1 1 (14*s.K)).shift 1 1 0 (14*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (55*s.K)).shift 1 1 0 (14*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (14*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (55*s.K)).shift 1 1 0 (14*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (14*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (17*s.K)).shift 1 1 0 (14*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (13*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem held_col : (s.t * ((s.support + s.cutoff) + (2 * s.sigma))) ≤ s.frontCol :=
  ((s.tU.times (((((s.upper 0 1 (101*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (100*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 0 1 (155*s.K))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (55*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem held_local : (s.sparse + ((2 * s.sigma) * s.t)) ≤ s.frontLoc :=
  ((((s.upper 1 1 (60*s.K)).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((s.num 2).times (s.upper 0 1 (155*s.K))).times s.tU).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (55*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem held_big : (((2 * (s.t * s.n)) * s.frontLoc) + (s.frontLoc * s.dept)) ≤ (s.spread * s.dept) :=
  ((((((s.num 2).times (s.tU.times s.nU)).times (s.upper 1 1 (55*s.K))).shift 2 2 0 (55*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 1 1 (55*s.K)).times (s.upper 1 1 (14*s.K))).shift 2 2 0 (55*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 1 1 (17*s.K) (by have := s.depth; omega)).times (s.lower 1 1 (14*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem first_total : (2 * ((3 * s.miss) + (2 * ((s.sigma * s.sigma) * s.t)))) ≤ (s.choices * s.target) :=
  (((s.num 2).times ((((s.num 3).times (s.upper 1 2 (350*s.K))).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 0 1 (155*s.K)).times (s.upper 0 1 (155*s.K))).times s.tU)).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.lower 1 1 (3*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (50*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem first_var : ((8 * ((2 * s.n) + s.sigma)) * ((3 * s.miss) + (2 * ((s.sigma * s.sigma) * s.t)))) ≤ (s.choices * (s.target ^ 2)) :=
  ((((s.num 8).times ((((s.num 2).times s.nU).shift 0 1 0 0 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 0 (by decide) (by decide) (by have := s.depth; omega)))).times ((((s.num 3).times (s.upper 1 2 (350*s.K))).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 0 1 (155*s.K)).times (s.upper 0 1 (155*s.K))).times s.tU)).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.lower 1 1 (3*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (50*s.K) (by have := s.depth; omega)).sq)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem frequent_limit : ((20 * 3) * (10 * s.irregular)) ≤ (s.t * s.n) :=
  ((((s.num 20).times (s.num 3)).times ((s.num 10).times (s.upper 1 1 (8*s.K)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem cost_room : ((s.sparse + (10 * s.sparse)) + (2 * (s.sigma * s.t))) ≤ s.receiverCost :=
  ((((((s.upper 1 1 (60*s.K)).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 10).times (s.upper 1 1 (60*s.K))).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times ((s.upper 0 1 (155*s.K)).times s.tU)).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (40*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem lot_pos : 0 < s.lot :=
  (s.num 0).lt (s.lower 1 1 (20*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem lot_held : (s.receiverCost + s.lot) ≤ s.minHeld :=
  ((((s.upper 1 1 (40*s.K)).shift 1 1 0 (20*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (20*s.K)).shift 1 1 0 (20*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (13*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem lot_high : (2 * (s.receiverCost + s.lot)) ≤ s.dark :=
  (((s.num 2).times (((s.upper 1 1 (40*s.K)).shift 1 1 0 (20*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (20*s.K)).shift 1 1 0 (20*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (10*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem rich_many : (((((s.t + s.dark) + (s.sigma * s.t)) + (s.pool * s.t)) + s.priority) + s.highList) ≤ s.irregular :=
  (((((((((((s.tU.shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (10*s.K)).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (12*s.K)).times s.tU).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (10*s.K)).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (9*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (9*s.K)).shift 1 1 0 (9*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (8*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem rich_room : ((((s.dark + (s.sigma * s.t)) + s.priority) + s.receiverCost) + s.lot) ≤ s.highList :=
  ((((((((((s.upper 1 1 (10*s.K)).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (10*s.K)).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (40*s.K)).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (20*s.K)).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (9*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem stage_mean : (2 * (s.sigma * (s.t * s.n))) ≤ (s.lot * s.target) :=
  (((s.num 2).times ((s.upper 0 1 (155*s.K)).times (s.tU.times s.nU))).lt ((s.lower 1 1 (20*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (50*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem stage_var : ((8 * (2 * s.n)) * (s.sigma * (s.t * s.n))) ≤ (s.lot * (s.target ^ 2)) :=
  ((((s.num 8).times ((s.num 2).times s.nU)).times ((s.upper 0 1 (155*s.K)).times (s.tU.times s.nU))).lt ((s.lower 1 1 (20*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (50*s.K) (by have := s.depth; omega)).sq)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearNumbers

section HigherTests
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


variable {F : Type} [Fintype F] (test : F → I → C → ℝ)

/-- Simultaneously control prescribed external tests and the tests for held stars. -/
theorem with_tests [Nonempty C] (ha : Agenda H X J L deny t N d m b h g q)
    (hr : Reserve H J e Y K v W t m b h q a D r l w)
    (hpos : ∀ u i, i ∈ J → ∀ c, 0 ≤ test u i c)
    (hsum : ∀ u i, i ∈ J → (∑ c, test u i c) ≤ (H i).card)
    (hvar : 8*(Fintype.card F+Y.card)*(∑ i ∈ J, (H i).card^2) ≤ q*a^2) :
    ∃ f, Good H J L f deny h b ∧
      (∀ u, (∑ i ∈ J, test u i (f i)) ≤ (a:ℝ)) ∧
      ∀ Z : A → Finset C, (∀ x ∈ Y, (Z x).card + (K x).card ≤ m) →
      ∃ f' : A → B → C, (∀ x ∈ Y, Set.InjOn (f' x) (K x)) ∧
        (∀ x ∈ Y, ∀ i ∈ K x, f' x i ∈ W x i ∧ f' x i ∉ Z x ∧
          f' x i ∉ Held.uses J (receivers H e) f (v x i)) ∧ Held.Compatible Y K v f' := by
  let ok := fun S f => Good H S L f deny h b
  have he := enough H X J L deny ha.toOrder ha.restrictions ha.length ha.bound
    ha.threshold ha.mass ha.slack
  have h₀ : ∃ f, ok ∅ f := ⟨fun _ => Classical.choice ‹Nonempty C›,empty H L _ deny _ _⟩
  obtain ⟨P,hp⟩ := Held.prepare Y K W D hr.length
  let tx (x : ↥Y) := Held.test K v W P t m D x.val
  let score : F ⊕ ↥Y → I → C → ℝ :=
    Sum.elim test (fun x => Held.price (receivers H e) (tx x))
  have h₁ (u : F ⊕ ↥Y) (i) (hi : i ∈ J) (c) : 0 ≤ score u i c := by
    cases u with
    | inl u => exact hpos u i hi c
    | inr x =>
      refine sum_nonneg fun y _ => ?_
      unfold tx Held.test Held.coefficient
      positivity
  have h₂ (u : F ⊕ ↥Y) (i) (hi : i ∈ J) : ∑ c, score u i c ≤ (H i).card := by
    cases u with
    | inl u => exact hsum u i hi
    | inr x =>
      have hl := Held.normalized (K x) (v x) (P x) (hr.pair x x.2) (hp x x.2).size
      exact (Held.price_total (receivers H e) (tx x) hl i).trans
        (Nat.cast_le.mpr (receiver_count H e i))
  obtain ⟨f,hf,hc⟩ := Weighted.simultaneous J (fun i => (H i).card) score (rank H X) ok
    ha.positive h₀ he h₁ h₂ hr.mean (by rwa [Fintype.card_sum,Fintype.card_coe])
  refine ⟨f,hf,fun u => hc (.inl u),fun Z hz =>
    Held.finish Y K v W Z (Held.uses J (receivers H e) f) P (N := m) (D := D)
      (r := r) (t := t) (l := l) (u := t*a) (w := w) ?_⟩
  refine ⟨hr.length,hz,hr.pair,?_,?_,hr.room,hr.thin,hr.large,hp,?_⟩
  · exact fun y => (Nat.add_le_add_right (user_size H J f e y) _).trans (hr.local_bound y)
  · intro c
    have ht := (user_count H J f e c).trans (hf.cap c)
    exact (Nat.mul_le_mul_left t (Nat.add_le_add_right ht _)).trans hr.colour_bound
  · exact fun x hx => Held.cost_of_test K v W P J (receivers H e) f
      (hr.pair x hx) (hp x hx) (hc (.inr ⟨x,hx⟩))

end
end ListEFL.Higher
end HigherTests

section CrossRows
namespace ListEFL.Cross
open Finset
noncomputable section
variable {A I V C F : Type} [DecidableEq A] [DecidableEq I] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype F]
  (X : Finset A) (K P : A → Finset I) (v : A → I → V)
  (L : I → Finset C) (G : Finset C)
  (Z : A → Finset C) (T D : V → Finset C)
  {t q u a m : ℕ}

abbrev Entry (A I : Type) := Σ _ : A, I

def endAt (e : Entry A I) := v e.1 e.2

def priority (e : Entry A I) : ℕ := if e.2 ∈ P e.1 then 1 else 0

def available (e : Entry A I) :=
  if e.2 ∈ P e.1 then L e.2 \ G else L e.2

variable (S : Finset (Entry A I)) (f : Entry A I → C)

def centreAt (x : A) := S.filter fun e => e.1 = x

def otherAt (y : V) := S.filter fun e => endAt v e = y

omit [DecidableEq I] [DecidableEq V] in
theorem centre_bound {x : A} (hs : S ⊆ X.sigma K) :
    (centreAt S x).card ≤ (K x).card := by
  have he : centreAt S x ⊆ ({x} : Finset A).sigma K := by
    intro e he
    obtain ⟨hi,hx⟩ := mem_filter.mp he
    exact mem_sigma.mpr ⟨mem_singleton.mpr hx,(mem_sigma.mp (hs hi)).2⟩
  exact (card_le_card he).trans (by simp)

omit [DecidableEq V] in
theorem centre_strict (hs : S ⊆ X.sigma K) {e : Entry A I}
    (he : e ∈ X.sigma K) (hn : e ∉ S) :
    (centreAt S e.1).card < (K e.1).card := by
  have hh := centre_bound X K (insert e S) (x := e.1) (insert_subset he hs)
  have hne : e ∉ centreAt S e.1 := fun h => hn (mem_filter.mp h).1
  unfold centreAt at hne
  rw [centreAt,filter_insert,ite_eq_left rfl,card_insert_of_notMem hne] at hh
  exact hh

omit [DecidableEq V] in
theorem first_bound (hs : S ⊆ X.sigma K) {e : Entry A I}
    (hp : e.2 ∈ P e.1) (hr : ∀ j ∈ S, priority P e ≤ priority P j) :
    (centreAt S e.1).card ≤ (P e.1).card := by
  refine centre_bound X P S ?_
  intro j hj
  have hh := hr j hj
  have hm : j.2 ∈ P j.1 := by
    by_contra h
    simp [priority,hp,h] at hh
  exact mem_sigma.mpr ⟨(mem_sigma.mp (hs hj)).1,hm⟩

omit [DecidableEq A] [DecidableEq I] in
theorem other_bound (hs : S ⊆ X.sigma K) (hb : Bounded X K v t) (y : V) :
    (otherAt v S y).card ≤ X.card*t := by
  have he : otherAt v S y ⊆ X.sigma (fun x => (K x).filter fun i => v x i = y) := by
    intro e he
    obtain ⟨hi,hx⟩ := mem_filter.mp he
    obtain ⟨ha,hk⟩ := mem_sigma.mp (hs hi)
    exact mem_sigma.mpr ⟨ha,mem_filter.mpr ⟨hk,hx⟩⟩
  apply le_trans (card_le_card he)
  rw [card_sigma,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => hb x hx y

end
end ListEFL.Cross
end CrossRows

section CrossInsert
namespace ListEFL.Cross
open Finset
noncomputable section
variable {A I V C F : Type} [DecidableEq A] [DecidableEq I] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype F]
  (X : Finset A) (K P : A → Finset I) (v : A → I → V)
  (L : I → Finset C) (G : Finset C)
  (Z : A → Finset C) (T D : V → Finset C)
  {t q u a m : ℕ}
variable (S : Finset (Entry A I)) (f : Entry A I → C)

structure Partial : Prop where
  listed : ∀ e ∈ S, f e ∈ available P L G e
  avoid : ∀ e ∈ S, f e ∉ Z e.1 ∧ f e ∉ T (endAt v e) ∧ f e ∉ D (endAt v e)
  proper : ∀ e ∈ S, ∀ j ∈ S, e ≠ j → (e.1 = j.1 ∨ endAt v e = endAt v j) → f e ≠ f j

def forbidden (e : Entry A I) :=
  Z e.1 ∪ (centreAt S e.1).image f ∪
    (T (endAt v e) ∪ D (endAt v e) ∪ (otherAt v S (endAt v e)).image f)

omit [Fintype C] [DecidableEq I] in
theorem forbidden_size (hs : S ⊆ X.sigma K) (hb : Bounded X K v t)
    (ht : ∀ y, (T y).card + (D y).card + X.card*t ≤ u) (e : Entry A I) :
    (forbidden v Z T D S f e).card ≤ (Z e.1).card + (centreAt S e.1).card + u := by
  have h₁ := (card_union_le (Z e.1) ((centreAt S e.1).image f)).trans
    (Nat.add_le_add_left card_image_le _)
  refine (card_union_le _ _).trans (Nat.add_le_add h₁ ?_)
  refine (card_union_le _ _).trans ?_
  exact (Nat.add_le_add (card_union_le _ _) (card_image_le.trans
    (other_bound X K v S hs hb _))).trans (ht _)

omit [Fintype C] in
theorem add_one (hf : Partial P v L G Z T D S f) {e : Entry A I} (hn : e ∉ S)
    {c : C} (hc : c ∈ available P L G e \ forbidden v Z T D S f e) :
    Partial P v L G Z T D (insert e S) (Function.update f e c) := by
  obtain ⟨hc,h⟩ := mem_sdiff.mp hc
  have hne (i) (hi : i ∈ S) : i ≠ e := by rintro rfl; contradiction
  have hh (i) (hi : i ∈ S) (hm : e.1 = i.1 ∨ endAt v e = endAt v i) : c ≠ f i := by
    rintro rfl
    rcases hm with hx|hx
    · exact h (mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨hi,hx.symm⟩,rfl⟩)))
    · exact h (mem_union_right _ (mem_union_right _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨hi,hx.symm⟩,rfl⟩)))
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rwa [Function.update_self]
    · rw [Function.update_of_ne (hne i hi)]
      exact hf.listed i hi
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · rw [Function.update_self]
      exact ⟨fun hz => h (mem_union_left _ (mem_union_left _ hz)),
        fun ht => h (mem_union_right _ (mem_union_left _ (mem_union_left _ ht))),
        fun hd => h (mem_union_right _ (mem_union_left _ (mem_union_right _ hd)))⟩
    · rw [Function.update_of_ne (hne i hi)]
      exact hf.avoid i hi
  · intro i hi j hj hij hm
    rcases mem_insert.mp hi with rfl|hi
    · have hj := (mem_insert.mp hj).resolve_left hij.symm
      rw [Function.update_self,Function.update_of_ne hij.symm]
      exact hh _ hj hm
    · rw [Function.update_of_ne (hne i hi)]
      rcases mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]
        exact (hh i ((mem_insert.mp hi).resolve_left hij) (hm.imp Eq.symm Eq.symm)).symm
      · rw [Function.update_of_ne (hne j hj)]
        exact hf.proper i hi j hj hij hm

end
end ListEFL.Cross
end CrossInsert

section CrossTests
namespace ListEFL.Cross
open Finset
noncomputable section
variable {A I V C F : Type} [DecidableEq A] [DecidableEq I] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype F]
  (X : Finset A) (K P : A → Finset I) (v : A → I → V)
  (L : I → Finset C) (G : Finset C)
  (Z : A → Finset C) (T D : V → Finset C)
  {t q u a m : ℕ}
variable (S : Finset (Entry A I)) (f : Entry A I → C)

structure Space (t q u : ℕ) : Prop where
  multiplicity : Bounded X K v t
  earlier : ∀ y, (T y).card + (D y).card + X.card*t ≤ u
  first : ∀ x ∈ X, ∀ i ∈ K x, i ∈ P x →
    (Z x).card + (P x).card + u + q ≤ (L i \ G).card
  later : ∀ x ∈ X, ∀ i ∈ K x, (Z x).card + (K x).card + u + q ≤ (L i).card

omit [Fintype C] in
theorem space_enough (hs : Space X K P v L G Z T D t q u) :
    Weighted.Enough (X.sigma K) (priority P) (Partial P v L G Z T D) q := by
  intro e he S hu hn hr f hf
  refine ⟨_,?_,fun _ hc => add_one P v L G Z T D S f hf hn hc⟩
  have h₁ := forbidden_size X K v Z T D S f hu hs.multiplicity hs.earlier e
  obtain ⟨hx,hi⟩ := mem_sigma.mp he
  apply le_trans _ (le_card_sdiff _ _)
  by_cases hp : e.2 ∈ P e.1
  · have h₂ := first_bound X K P S hu hp hr
    have h₃ := hs.first e.1 hx e.2 hi hp
    rw [available,ite_eq_left hp]
    omega
  · have h₂ := centre_strict X K S hu he hn
    have h₃ := hs.later e.1 hx e.2 hi
    rw [available,ite_eq_right hp]
    omega

omit [DecidableEq A] [DecidableEq V] [Fintype C] in
theorem placed_of_partial (hf : Partial P v L G Z T D (X.sigma K) f) :
    Placed L X K v Z T (fun x i => f ⟨x,i⟩) ∧
    (∀ x ∈ X, ∀ i ∈ K x, f ⟨x,i⟩ ∉ D (v x i) ∧ (i ∈ P x → f ⟨x,i⟩ ∉ G)) := by
  have he (x) (hx : x ∈ X) (i) (hi : i ∈ K x) :
      (⟨x,i⟩ : Entry A I) ∈ X.sigma K := mem_sigma.mpr ⟨hx,hi⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x hx i hi j hj h
    by_contra hne
    exact hf.proper _ (he x hx i hi) _ (he x hx j hj)
      (fun h => hne (congrArg (fun e : Entry A I => e.2) h)) (Or.inl rfl) h
  · intro x hx i hi
    obtain ⟨ha,hb,_⟩ := hf.avoid _ (he x hx i hi)
    refine ⟨?_,ha,hb⟩
    have hc := hf.listed _ (he x hx i hi)
    unfold available at hc
    split at hc
    · exact (mem_sdiff.mp hc).1
    · exact hc
  · intro x hx y hy hxy i hi j hj hv
    exact hf.proper _ (he x hx i hi) _ (he y hy j hj)
      (fun h => hxy (congrArg Sigma.fst h)) (Or.inr hv)
  · intro x hx i hi
    refine ⟨(hf.avoid _ (he x hx i hi)).2.2,fun h => ?_⟩
    have hc := hf.listed _ (he x hx i hi)
    rw [available,ite_eq_left h] at hc
    exact (mem_sdiff.mp hc).2

end
end ListEFL.Cross
end CrossTests

section CrossSchedule
namespace ListEFL.Cross
open Finset
noncomputable section
variable {A I V C F : Type} [DecidableEq A] [DecidableEq I] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype F]
  (X : Finset A) (K P : A → Finset I) (v : A → I → V)
  (L : I → Finset C) (G : Finset C)
  (Z : A → Finset C) (T D : V → Finset C)
  {t q u a m : ℕ}
variable (S : Finset (Entry A I)) (f : Entry A I → C)

variable (w : F → V → C → ℝ)

omit [DecidableEq A] [DecidableEq I] [Fintype C] in
theorem previous_eq :
    Held.previous X K v (fun x i => f ⟨x,i⟩) =
      Held.uses (X.sigma K) (fun e => {endAt v e}) f := by
  funext y
  ext c
  rw [Held.mem_previous, Held.uses, mem_image]
  constructor
  · rintro ⟨x,hx,i,hi,hv,hf⟩
    exact ⟨⟨x,i⟩,mem_filter.mpr ⟨mem_sigma.mpr ⟨hx,hi⟩,mem_singleton.mpr hv.symm⟩,hf⟩
  · rintro ⟨⟨x,i⟩,he,hf⟩
    obtain ⟨hi,hv⟩ := mem_filter.mp he
    exact ⟨x,(mem_sigma.mp hi).1,i,(mem_sigma.mp hi).2,(mem_singleton.mp hv).symm,hf⟩

theorem schedule [Fintype V] [Nonempty C] (hs : Space X K P v L G Z T D t q u)
    (hq : 0 < q) (hk : ∀ x ∈ X, (K x).card ≤ m)
    (hw : ∀ j y c, 0 ≤ w j y c) (ht : ∀ j y, ∑ c, w j y c ≤ 1)
    (h₁ : 2*(X.card*m) ≤ q*a)
    (h₂ : 8*Fintype.card F*(X.card*m) ≤ q*a^2) :
    ∃ g, Placed L X K v Z T g ∧
      (∀ x ∈ X, ∀ i ∈ K x, g x i ∉ D (v x i) ∧ (i ∈ P x → g x i ∉ G)) ∧
      ∀ j, (∑ y, ∑ c ∈ Held.previous X K v g y, w j y c) ≤ (a:ℝ) := by
  let R (e : Entry A I) := ({endAt v e} : Finset V)
  have h₀ : ∃ f, Partial P v L G Z T D ∅ f :=
    ⟨fun _ => Classical.choice ‹Nonempty C›,by constructor <;> simp⟩
  have hc : (X.sigma K).card ≤ X.card*m := by
    rw [card_sigma,← smul_eq_mul,← sum_const]
    exact sum_le_sum hk
  obtain ⟨f,hf,hg⟩ := Weighted.simultaneous (X.sigma K) (fun _ => 1)
    (fun j => Held.price R (w j)) (priority P) (Partial P v L G Z T D) hq h₀
    (space_enough X K P v L G Z T D hs)
    (fun j e _ c => sum_nonneg (fun y _ => hw j y c))
    (fun j e _ => by simpa only [R,card_singleton] using Held.price_total R (w j) (ht j) e)
    (by simpa using (Nat.mul_le_mul_left 2 hc).trans h₁)
    (by simpa using (Nat.mul_le_mul_left (8*Fintype.card F) hc).trans h₂)
  obtain ⟨hh,hj⟩ := placed_of_partial X K P v L G Z T D f hf
  refine ⟨_,hh,hj,fun j => ?_⟩
  rw [previous_eq]
  exact (Held.cost_of_uses (X.sigma K) R (w j) f (hw j)).trans (hg j)

end
end ListEFL.Cross
end CrossSchedule

section CrossBound
namespace ListEFL.Cross
open Finset
noncomputable section
variable {A I V C F : Type} [DecidableEq A] [DecidableEq I] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype F]
  (X : Finset A) (K P : A → Finset I) (v : A → I → V)
  (L : I → Finset C) (G : Finset C)
  (Z : A → Finset C) (T D : V → Finset C)
  {t q u a m : ℕ}
variable (S : Finset (Entry A I)) (f : Entry A I → C)
variable (Y : Finset A) (B : Finset V) (g h k : A → I → C) (w : F → V → C → ℝ)

def arranged := merge Y (splice v B g h) k

omit [DecidableEq I] [Fintype C] [DecidableEq C] in
theorem arranged_on {x : A} (hx : x ∈ Y) {i : I} (hi : i ∈ free K v B x) :
    arranged v Y B g h k x i = g x i := by
  rw [arranged,merge,ite_eq_left hx,splice,ite_eq_right (mem_filter.mp hi).2]

omit [DecidableEq I] [Fintype C] in
theorem previous_sub {y : V} (hy : y ∉ B) :
    Held.previous X K v (arranged v Y B g h k) y ⊆
      Held.previous Y (free K v B) v g y ∪ Held.previous (X \ Y) K v k y := by
  intro c hc
  obtain ⟨x,hx,i,hi,hv,rfl⟩ := (Held.mem_previous _ _ _ _).mp hc
  by_cases hx' : x ∈ Y
  · have h₁ : i ∈ free K v B x := mem_filter.mpr ⟨hi,hv.symm ▸ hy⟩
    exact mem_union_left _ ((Held.mem_previous _ _ _ _).mpr
      ⟨x,hx',i,h₁,hv,(arranged_on K v Y B g h k hx' h₁).symm⟩)
  · exact mem_union_right _ ((Held.mem_previous _ _ _ _).mpr
      ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩,i,hi,hv,by rw [arranged,merge,ite_eq_right hx']⟩)

omit [Fintype C] in
theorem weighted_union {S U W : Finset C} (f : C → ℝ) (hp : ∀ c, 0 ≤ f c)
    (hs : S ⊆ U ∪ W) : ∑ c ∈ S, f c ≤ (∑ c ∈ U, f c) + ∑ c ∈ W, f c := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun c _ _ => hp c))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun c _ => hp c))

omit [DecidableEq I] [Fintype C] [Fintype F] in
theorem arranged_cost [Fintype V] (hw : ∀ j y c, 0 ≤ w j y c)
    (hz : ∀ j, ∀ y ∈ B, ∀ c, w j y c = 0) (j : F) :
    (∑ y, ∑ c ∈ Held.previous X K v (arranged v Y B g h k) y, w j y c) ≤
      (∑ y, ∑ c ∈ Held.previous Y (free K v B) v g y, w j y c) +
        ∑ y, ∑ c ∈ Held.previous (X \ Y) K v k y, w j y c := by
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : y ∈ B
  · simp only [hz j y hy, sum_const_zero, add_zero, le_refl]
  · exact weighted_union _ (hw j y) (previous_sub X K v Y B g h k hy)

end
end ListEFL.Cross
end CrossBound

section CrossStages
namespace ListEFL.Cross
open Finset
noncomputable section
variable {A I V C F : Type} [DecidableEq A] [DecidableEq I] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype F]
  (X : Finset A) (K P : A → Finset I) (v : A → I → V)
  (L : I → Finset C) (G : Finset C)
  (Z : A → Finset C) (T D : V → Finset C)
  {t q u a m : ℕ}
variable (S : Finset (Entry A I)) (f : Entry A I → C)
variable (Y : Finset A) (B : Finset V) (g h k : A → I → C) (w : F → V → C → ℝ)

structure Room (t m q u : ℕ) : Prop where
  sub : Y ⊆ X
  pair : Bounded X K v t
  finish : Finish L Y K v B T m
  capacity : ∀ x ∈ X, (Z x).card + (K x).card ≤ m
  earlier : ∀ y, (T y).card + (D y).card + 2*(X.card*t) ≤ u
  first : ∀ x ∈ Y, ∀ i ∈ free K v B x, i ∈ P x →
    (Z x).card + (P x).card + u + q ≤ (L i \ G).card
  held : ∀ x ∈ Y, ∀ i ∈ free K v B x,
    (Z x).card + (free K v B x).card + u + q ≤ (L i).card
  final : ∀ x ∈ X \ Y, ∀ i ∈ K x, (Z x).card + (K x).card + u + q ≤ (L i).card

omit [DecidableEq I] [Fintype C] in
theorem stage_one (hr : Room X K P v L G Z T D Y B t m q u) :
    Space Y (free K v B) P v L G Z T D t q u := by
  refine ⟨?_,?_,hr.first,hr.held⟩
  · exact fun x hx y => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
      (hr.pair x (hr.sub hx) y)
  · intro y
    have hh := Nat.mul_le_mul_right t (card_le_card hr.sub)
    have := hr.earlier y
    omega

omit [DecidableEq I] [Fintype C] in
theorem stage_two (hr : Room X K P v L G Z T D Y B t m q u) :
    Space (X \ Y) K (fun _ => ∅) v L G Z (later Y K v T g) D t q u := by
  refine ⟨fun x hx => hr.pair x (mem_sdiff.mp hx).1,?_,by simp,hr.final⟩
  intro y
  have h₁ := Held.previous_size Y K v g (t := t) (fun x hx => hr.pair x (hr.sub hx)) y
  have h₂ := Nat.mul_le_mul_right t (card_le_card hr.sub)
  have h₃ := Nat.mul_le_mul_right t (card_le_card (show X \ Y ⊆ X from sdiff_subset))
  have h₄ := card_union_le (T y) (Held.previous Y K v g y)
  have := hr.earlier y
  unfold later
  omega

theorem staged [Fintype V] [Nonempty C] (hr : Room X K P v L G Z T D Y B t m q u)
    (hq : 0 < q) (hw : ∀ j y c, 0 ≤ w j y c) (ht : ∀ j y, ∑ c, w j y c ≤ 1)
    (hz : ∀ j, ∀ y ∈ B, ∀ c, w j y c = 0)
    (h₁ : 2*(X.card*m) ≤ q*a) (h₂ : 8*Fintype.card F*(X.card*m) ≤ q*a^2) :
    ∃ f, Placed L X K v Z T f ∧
      (∀ x ∈ Y, ∀ i ∈ free K v B x, i ∈ P x → f x i ∉ D (v x i) ∧ f x i ∉ G) ∧
      (∀ x ∈ X, ∀ i ∈ free K v B x, f x i ∉ D (v x i)) ∧
      ∀ j, (∑ y, ∑ c ∈ Held.previous X K v f y, w j y c) ≤ 2*(a:ℝ) := by
  have hk (x) (hx : x ∈ X) : (K x).card ≤ m :=
    (Nat.le_add_left _ _).trans (hr.capacity x hx)
  have hb := Nat.mul_le_mul_right m (card_le_card hr.sub)
  obtain ⟨f,hf,hd,ha⟩ := schedule Y (free K v B) P v L G Z T D w
    (stage_one X K P v L G Z T D Y B hr) hq
    (fun x hx => (card_filter_le _ _).trans (hk x (hr.sub hx))) hw ht
    ((Nat.mul_le_mul_left _ hb).trans h₁) ((Nat.mul_le_mul_left _ hb).trans h₂)
  obtain ⟨g,hg⟩ := hr.finish (added (free K v B) Z f)
    (fun x hx => add_room K v B Z f x (hr.capacity x (hr.sub hx)))
  let f' := splice v B f g
  have hu : Placed L Y K v Z T f' := splice_ok L Y K v B Z T f g hf hg
  have hc := Nat.mul_le_mul_right m (card_le_card (show X \ Y ⊆ X from sdiff_subset))
  obtain ⟨k,hk',hd',he⟩ := schedule (X \ Y) K (fun _ => ∅) v L G Z (later Y K v T f') D w
    (stage_two X K P v L G Z T D Y B f' hr) hq
    (fun x hx => hk x (mem_sdiff.mp hx).1) hw ht ((Nat.mul_le_mul_left _ hc).trans h₁)
    ((Nat.mul_le_mul_left _ hc).trans h₂)
  refine ⟨arranged v Y B f g k, merged L X Y K v Z T f' k hu hk',?_,?_,?_⟩
  · intro x hx i hi hp
    rw [arranged_on K v Y B f g k hx hi]
    exact ⟨(hd x hx i hi).1,(hd x hx i hi).2 hp⟩
  · intro x hx i hi
    by_cases hy : x ∈ Y
    · rw [arranged_on K v Y B f g k hy hi]
      exact (hd x hy i hi).1
    · rw [arranged,merge,ite_eq_right hy]
      exact (hd' x (mem_sdiff.mpr ⟨hx,hy⟩) i (mem_filter.mp hi).1).1
  · intro j
    rw [two_mul]
    exact (arranged_cost X K v Y B f g k w hw hz j).trans (add_le_add (ha j) (he j))

end
end ListEFL.Cross
end CrossStages

section NearSelection
namespace ListEFL.Near
open Finset Earlier
noncomputable section

variable {n t : ℕ} (P : Instance n t) (L : P.Row → Finset P.Colour)
  (C T W : Finset P.Colour) {M b j K D E r σ h p q z : ℕ}

/-- Select a set of prescribed size, preserving an upper bound on every
deficiency sum. Here the sampling fraction is retained in the estimate. -/
theorem choose_pool {V A : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (f : A → V → ℕ) (hs : 0 < Fintype.card V)
    (hf : ∀ x v, f x v ≤ K) (hb : b ≤ Fintype.card V)
    (he : b*Fintype.card A*K^2 ≤ E^2)
    (ha : ∀ x, b*(∑ y, f x y) ≤ Fintype.card V*E) :
    ∃ B : Finset V, B.card = b ∧ ∀ x, ∑ y ∈ B, f x y ≤ 2*E := by
  let S : Finset V := univ
  have hS : S.card = Fintype.card V := card_univ
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq (by omega : b ≤ S.card)
  obtain ⟨B,hB,hmin⟩ := exists_min_image (S.powersetCard b) (fun B => Hold.energy S B f b)
    ⟨T,mem_powersetCard.mpr ⟨hT,hc⟩⟩
  obtain ⟨hb',hc'⟩ := mem_powersetCard.mp hB
  refine ⟨B,hc',?_⟩
  intro x
  have hh := Hold.dev_bound S B f (by omega) (fun x y _ => hf x y) hb' hc'
    (fun T ht hc => hmin T (mem_powersetCard.mpr ⟨ht,hc⟩)) he x
  unfold Hold.dev at hh
  have h₁ : (b:ℝ)*(∑ y ∈ S, (f x y:ℝ)) ≤ (S.card:ℝ)*E := by
    rw [hS]
    exact_mod_cast ha x
  have h₂ : (S.card:ℝ)*(∑ y ∈ B, (f x y:ℝ)) ≤ (S.card:ℝ)*(2*E) := by
    linarith only [hh,h₁]
  exact Nat.le_of_mul_le_mul_left (by exact_mod_cast h₂) (by omega : 0 < S.card)

/-- Apply the simultaneous estimate to the number of missing copies
between each centre and a receiver. -/
theorem choose_receivers {V A I : Type} [DecidableEq V] [Fintype V] [Fintype A]
    (J : A → Finset I) (v : A → I → V)
    (hs : 0 < Fintype.card V) (hb : b ≤ Fintype.card V)
    (ht : ∀ x y, ((J x).filter fun i => v x i = y).card ≤ t)
    (hd : ∀ x, Fintype.card V*t ≤ (J x).card + D)
    (he : b*Fintype.card A*t^2 ≤ E^2) (ha : b*D ≤ Fintype.card V*E) :
    ∃ B : Finset V, B.card = b ∧ ∀ x, b*t ≤ (Hold.held B (J x) (v x)).card + 2*E := by
  let f (x : A) (y : V) := t - ((J x).filter fun i => v x i = y).card
  have h (x : A) (B : Finset V) :
      (∑ y ∈ B, f x y) + (Hold.held B (J x) (v x)).card = B.card*t := by
    rw [Hold.held,← sum_card_fiberwise_eq_card_filter,← sum_add_distrib]
    simp only [f, Nat.sub_add_cancel (ht _ _),sum_const,smul_eq_mul]
  have h₁ (x : A) : (∑ y, f x y) ≤ D := by
    have h₂ := h x univ
    simp only [Hold.held,mem_univ,filter_true,card_univ] at h₂
    have := hd x
    omega
  obtain ⟨B,hB,hf⟩ := choose_pool f hs (K := t) (fun _ _ => Nat.sub_le _ _) hb he
    (fun x => (Nat.mul_le_mul_left _ (h₁ x)).trans ha)
  refine ⟨B,hB,fun x => ?_⟩
  have := hf x
  have hh := h x B
  rw [hB] at hh
  omega

end
end ListEFL.Near
end NearSelection

section NearLayout
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)

def centres (d : ℕ) := J.X.filter fun x => gap P x ≤ d

def avoid (x : Fin s.n) := Near.frequent P J.L J.C (s.t*s.n/10+1) x

structure Layout where
  A : Finset (Fin s.n)
  B : Finset ↥(base A)
  v : Fin s.n → P.Row → ↥(base A)
  small : A.card ≤ s.sigma
  count : B.card = s.pool
  ends : ∀ x i, i ∈ localRows P A x → i ∈ P.pairRows x (v x i)
  kept : ∀ x ∈ centres s P J s.dark, s.minHeld ≤ (Hold.held B (localRows P A x) (v x)).card
  quiet : ∀ y ∉ A, outside P J.L J.C y ≤ s.sparse*(s.t*s.n)
  split : Split P A J.X (centres s P J s.irregular) J.L J.M s.sparse s.irregular

theorem layout (hm : 2*missing P.edges univ s.t*(s.t*s.n) ≤ s.baseCost) :
    Nonempty (Layout s P J) := by
  let A := exceptional P J.L J.C s.sparse
  have h₁ : 2*missing P.edges univ s.t*(s.t*s.n) ≤ s.baseCost :=
    hm
  have h₂ := s.sparse_lt
  have h₃ : A.card ≤ s.sigma :=
    Nat.le_of_mul_le_mul_right ((exceptional_cost P J.L J.C (p := s.sparse) J.palette).trans
      ((Nat.add_le_add_right h₁ _).trans s.small_set)) (Nat.mul_pos s.sparse_pos
        (Nat.mul_pos s.mul s.vertices))
  have hs : J.X ⊆ A := by
    rw [J.exceptional_eq]
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.imp (lt_of_le_of_lt h₂)
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ h₂))⟩
  have ht := s.pool_size
  have hl := s.small_order
  have hn := base_card A
  obtain ⟨v,hv⟩ := receiver_map P A (by omega)
  let Y := centres s P J s.dark
  have hy : Fintype.card ↥Y ≤ s.sigma :=
    (Fintype.card_coe Y).le.trans ((card_le_card (filter_subset _ _)).trans J.small)
  have he := (Nat.mul_le_mul_right (s.t^2) (Nat.mul_le_mul_left s.pool hy)).trans s.pool_error
  have hn' : Fintype.card ↥(base A) + A.card = s.n := by rw [Fintype.card_coe,hn]
  have hpool : s.pool*(s.t+s.dark) ≤ Fintype.card ↥(base A)*s.dept := by
    have hsmall := s.pool_many
    have hh : s.n ≤ 2*Fintype.card ↥(base A) := by omega
    have hz := s.pool_local.trans (Nat.mul_le_mul_right s.dept hh)
    rw [mul_assoc,mul_assoc 2] at hz
    omega
  have hd (x : ↥Y) : Fintype.card ↥(base A)*s.t ≤
      (localRows P A x).card + (s.t+s.dark) := by
    have hu : gap P x ≤ s.dark := (mem_filter.mp x.2).2
    unfold gap at hu
    exact base_degree P A s.vertices (by omega)
  obtain ⟨B,hB,hkept⟩ := choose_receivers (fun x : ↥Y => localRows P A x)
    (fun x => v x) (by omega) (by omega : s.pool ≤ Fintype.card ↥(base A))
    (fun x => receiver_bound P A x _ (hv x)) hd he hpool
  have hm' := J.length
  have hj := J.few
  have ha := s.drop_le
  have h₄ := Nat.mul_le_mul_right s.t h₃
  have h₅ : s.t*(s.n-1)+s.t = s.t*s.n := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel s.vertices]
  refine ⟨⟨A,B,v,h₃,hB,hv,
    fun x hx => by have := hkept ⟨x,hx⟩; have := s.enough_held; dsimp only at *; omega,
    fun _ hy => (regular P J.L J.C hy).2,
    hs,filter_subset _ _,fun _ hy => (regular P J.L J.C hy).1,h₂,?_,
    fun _ hx => (mem_filter.mp hx).2,?_,by omega,J.retired.length,
    (Nat.mul_le_mul_left _ h₄).trans s.few_centres,s.few_heads,?_⟩⟩
  · intro x hx
    have hx' := (mem_sdiff.mp hx).2
    rw [J.exceptional_eq] at hx'
    exact (regular P J.L J.C hx').1
  · intro x hx
    exact lt_of_not_ge (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
  · have := s.start_room
    omega

end
end ListEFL.Near
end NearLayout
