module

public import ListEFL.HigherRepairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowMendVacant
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}

def openAt (Y : Finset (Fin n)) (O : Fin n → Finset C) (c : C) :=
  univ.filter fun v => v ∉ Y ∧ c ∉ O v

def OpenCounts (H : I → Finset (Fin n)) (B : I → C → ℝ) (T : Finset (I × C))
    (Y : Finset (Fin n)) (O : Fin n → Finset C) (r d : ℝ) :=
  ∀ c, (∑ v ∈ openAt Y O c, margin H B v c) ≤
    ((Matrix.vacant H T (openAt Y O c) c).card : ℝ) + 30*d*r*n

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem open_cover (Y : Finset (Fin n)) (O : Fin n → Finset C) (c : C) :
    univ \ Y ⊆ openAt Y O c ∪ Held.users O c := by
  intro v hv
  simp only [openAt,Held.users,mem_union,mem_filter,mem_univ,true_and]
  exact or_iff_not_imp_right.mpr fun h => ⟨(mem_sdiff.mp hv).2,h⟩

theorem vacant_cover (Y : Finset (Fin n)) (O P : Fin n → Finset C) (c : C) :
    Matrix.vacant H T (openAt Y O c) c ⊆ openAt Y (updated O H T P) c ∪ Held.users P c := by
  intro v hv
  obtain ⟨hv,ht⟩ := mem_filter.mp hv
  obtain ⟨hy,ho⟩ := (mem_filter.mp hv).2
  by_cases hp : c ∈ P v
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hy,fun hh => (mem_union.mp hh).elim ho
    (fun h => (mem_union.mp h).elim (fun hc => ht (taken_iff.mp hc)) hp)⟩)

theorem OpenCounts.receivers (ht : OpenCounts H B T Y O r d)
    (hy : κ*n ≤ ((univ \ Y).card : ℝ)) (hm : ∀ v c, 2/5 ≤ margin H B v c)
    (hd : 30*d*r ≤ κ/100) (he : η ≤ κ/100)
    (hp : ∀ c, ((Held.users P c).card : ℝ) ≤ η*n)
    (ho : ((Held.users O c).card : ℝ) ≤ κ/100*n) :
    κ/3*n ≤ ((openAt Y (updated O H T P) c).card : ℝ) := by
  have hu := sum_le_sum (s := openAt Y O c) fun v _ => hm v c
  rw [sum_const,nsmul_eq_mul] at hu
  have hn := Nat.cast_nonneg (α := ℝ) n
  linarith only [hu,hy,ht c,charge (open_cover Y O c),
    charge (vacant_cover (H := H) (T := T) Y O P c),hp c,ho,
    mul_le_mul_of_nonneg_right hd hn,mul_le_mul_of_nonneg_right he hn,
    Nat.cast_nonneg (α := ℝ) (Held.users O c).card]

end
end ListEFL.Flow.Mend
end FlowMendVacant

section FlowMendGraph
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}

def inward (a : Ends D) (Y : Finset (Fin n)) (v : Fin n) :=
  (through D v).filter fun i => a.other v i ∈ Y

/-- Bounds on the two families of rows before rounding the higher rows.
Both weight systems have already been restricted to the available lists. -/
structure GraphInput (H : I → Finset (Fin n)) (W : I → C → ℝ) (a : Ends D)
    (R : X → Finset C) (O : Fin n → Finset C) (Y : Finset (Fin n))
    (p₀ : X → C → ℝ) (N κ χ α : ℝ) : Prop where
  nonneg : ∀ i c, 0 ≤ p₀ i c
  bound : ∀ i c, p₀ i c ≤ (8/N)*(2/5)^2
  support : ∀ i c, c ∉ leftOver a R O i → p₀ i c = 0
  low : ∀ i, ∀ c ∈ leftOver a R O i, 9/10 ≤ p₀ i c*N
  size : ∀ i, ((R i).card : ℝ) = N
  rows : ∀ i, 1-α/4 ≤ (∑ c, p₀ i c) ∧ (∑ c, p₀ i c) ≤ 1
  all : ∀ v c, column H W v c + column D p₀ v c ≤ 1
  outside : ∀ v ∉ Y, ∀ c, column H W v c + column D p₀ v c ≤ 1-χ
  inside : ∀ v c, column H W v c + (∑ i ∈ inward a Y v, p₀ i c) ≤ 1-2*κ/5

structure GraphOutput (a : Ends D) (R : X → Finset C) (E : Fin n → Finset C)
    (Y : Finset (Fin n)) (V₀ : X → C → ℝ) (N κ χ α : ℝ) : Prop where
  weights : Weights D V₀ 8 N
  support : ∀ i c, 0 < V₀ i c → c ∈ leftOver a R E i
  low : ∀ i, ∀ c ∈ leftOver a R E i, 4/5 ≤ V₀ i c*N
  rows : ∀ i, 1-α ≤ ∑ c, V₀ i c
  outside : ∀ v ∉ Y, ∀ c, column D V₀ v c ≤ 1-χ/2
  inside : ∀ v c, ∑ i ∈ inward a Y v, V₀ i c ≤ 1-κ/3

omit [DecidableEq I] [DecidableEq X] in
theorem GraphInput.input (h : GraphInput H W a R O Y p₀ N κ χ α)
    (hb : ∀ i c, 0 ≤ B i c) (hm : ∀ v c, 2/5 ≤ margin H B v c) :
    Input D (leftOver a R O) p₀ (margin H B) (2/5) 8 N := by
  refine ⟨fun _ v _ => hm v,fun _ v _ c => ?_,h.nonneg,h.bound,h.support,fun i => ?_⟩
  · exact sub_le_self _ (sum_nonneg fun j _ => hb j c)
  exact (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (h.size i).le

def passes (H : I → Finset (Fin n)) (B : I → C → ℝ) (a : Ends D)
    (R : X → Finset C) (O : Fin n → Finset C) (Y : Finset (Fin n)) (ref : Fin n → Finset C)
    (p₀ : X → C → ℝ) (N r d : ℝ) (T : Finset (I × C)) (Z : Finset C) :=
  (OpenCounts H B T Y O r d ∧ PairCounts H B T a.right (stock a R ref N) N d) ∧
  Shift D (leftOver a R O) p₀ (transfer a p₀ H B T Z) (margin H B) (inward a Y)
    (taken H T) 8 N (64*d*8+(Z.card : ℝ)*(8/N)) (30*d*r*8)

theorem tests [Nontrivial (Fin n)] (G : Geometry H r n N) (g : Geometry D 2 n N)
    (hc : (Fintype.card C : ℝ) ≤ n*N) (hr : 1 ≤ r) (hd : 0 ≤ d)
    (h : GraphInput H W a R O Y p₀ N κ χ α) (hb : ∀ i c, 0 ≤ B i c)
    (hm : ∀ v c, 2/5 ≤ margin H B v c) (ref : Fin n → Finset C) :
    Task H B n N d 6 (passes H B a R O Y ref p₀ N r d) := by
  have hv := vacant_task G hc hr (by decide : 1 ≤ 3) hb (openAt Y O) hd
  have hp := pair_task (d := d) G B g.rows_sq a.right _ (stock_size h.size a ref)
  have ht := test_transfer G hr hc (by decide : 2 ≤ 2) a (h.input hb hm) (by norm_num)
    (by norm_num) hd g.rows_sq g.pair (inward a Y) (fun _ => filter_subset _ _)
  have hn : 1 ≤ (n:ℝ) := by linarith only [G.order]
  exact ((hv.join hp G.order G.size).join ht G.order G.size).raise hn
    (hn.trans G.size) (by decide)

end
end ListEFL.Flow.Mend
end FlowMendGraph

section FlowMendLoads
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}

/-- Cancelling the two contributions to the load before the common rescaling. -/
theorem load_reserve {u v f g : ℝ} (hf : 2/5 ≤ f) (hf' : f ≤ 1)
    (h : f*v ≤ u+β) (hu : g+u ≤ 1-χ) (hg : 1-f ≤ g+δ)
    (hc : 0 ≤ χ) (he : δ+β ≤ α/10) (ha : 0 ≤ α) :
    v ≤ 1-χ+α/4 := by
  apply le_of_mul_le_mul_left _ (by linarith only [hf] : 0 < f)
  linarith only [h,hu,hg,he,mul_le_mul_of_nonneg_right hf ha,mul_le_mul_of_nonneg_right hf' hc]

theorem shrink_all {v : ℝ} (ha : 0 ≤ α) (ha' : α ≤ 1/20)
    (hv : v ≤ 1-χ+α/4) (_hc : 0 ≤ χ) (hc' : χ ≤ 1/2) :
    (1-α/2)*v ≤ 1-χ := by
  apply le_trans (mul_le_mul_of_nonneg_left hv (by linarith only [ha']))
  linarith only [sq_nonneg α,mul_le_mul_of_nonneg_left hc' ha]

omit [DecidableEq X] [Fintype X] [Fintype C] in
theorem shrink_subset (a : Ends D) (M : Fin n → Finset C) (S : Finset X) (c : C)
    (ha : 0 ≤ α) (ha' : α ≤ 1/20) (hv : (∑ i ∈ S, V₀ i c) ≤ 1-χ+α/4)
    (hu : ∀ i c, 0 ≤ V₀ i c) (hc : 0 ≤ χ) (hc' : χ ≤ 1/2) :
    (∑ i ∈ S, after a V₀ M α i c) ≤ 1-χ := by
  unfold after
  rw [← mul_sum]
  exact shrink_all ha ha'
    ((sum_le_sum fun i _ => (erase_bounds a M (hu i c)).2).trans hv) hc hc'

variable (h : GraphInput H W a R O Y p₀ N κ χ α)
    (ht : Shift D (leftOver a R O) p₀ V₀ φ (inward a Y) M 8 N τ β)
    (hm : ∀ v c, 2/5 ≤ φ v c) (hm' : ∀ v c, φ v c ≤ 1)
    (hg : ∀ v c, 1-φ v c ≤ column H W v c + δ)
    (he : δ+β ≤ α/10) (ha : 0 ≤ α) (ha' : α ≤ 1/20)

include h ht hm hm' hg he ha ha'
omit [DecidableEq X] [DecidableEq I]

theorem load_all (E : Fin n → Finset C) (v : Fin n) (c : C) :
    column D (after a V₀ E α) v c ≤ 1 := by
  have hv := load_reserve (χ := 0) (hm v c) (hm' v c) (ht.loads v c)
    (by simpa using h.all v c) (hg v c) le_rfl he ha
  simpa only [sub_zero,column] using shrink_subset a E (through D v) c ha ha' hv
    ht.nonneg le_rfl (by norm_num)

theorem load_out (E : Fin n → Finset C) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1/2)
    (hv : v ∉ Y) (c : C) : column D (after a V₀ E α) v c ≤ 1-χ/2 := by
  have hh := load_reserve (hm v c) (hm' v c) (ht.loads v c) (h.outside v hv c) (hg v c) hχ he ha
  exact (shrink_subset a E (through D v) c ha ha' hh ht.nonneg hχ hχ').trans
    (by linarith only [hχ])

theorem load_inside (E : Fin n → Finset C) (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    (v : Fin n) (c : C) : (∑ i ∈ inward a Y v, after a V₀ E α i c) ≤ 1-κ/3 := by
  have h₀ : 0 ≤ 2*κ/5 := by positivity
  have hh := load_reserve (hm v c) (hm' v c) (ht.partial_loads v c)
    (h.inside v c) (hg v c) h₀ he ha
  exact (shrink_subset a E (inward a Y v) c ha ha' hh ht.nonneg h₀
    (by linarith only [hk'])).trans (by linarith only [hk])

end
end ListEFL.Flow.Mend
end FlowMendLoads

section FlowMendAfter
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}

def plus (M P : Fin n → Finset C) (v : Fin n) := M v ∪ P v

variable (h : GraphInput H W a R O Y p₀ N κ χ α)
    (ht : Shift D (leftOver a R O) p₀ V₀ φ (inward a Y) M 8 N τ β)
    (ha : 0 ≤ α) (ha' : α ≤ 1/20)

omit [DecidableEq X] [DecidableEq I]

omit [Fintype C] [Fintype X] in
theorem left_iff (a : Ends D) (R : X → Finset C) (O M : Fin n → Finset C) (i : X) (c : C) :
    c ∈ leftOver a R (plus O M) i ↔ c ∈ leftOver a R O i ∧ ∀ v ∈ D i, c ∉ M v := by
  simp only [leftOver,plus,mem_sdiff,mem_union,a.shape,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hc,hc'⟩
    refine ⟨⟨hc,?_⟩,?_⟩
    · tauto
    rintro v (rfl|rfl) <;> tauto
  rintro ⟨⟨hc,hc'⟩,hh⟩
  have hl := hh _ (Or.inl rfl)
  have hr := hh _ (Or.inr rfl)
  tauto

include ht ha in
theorem after_support (P : Fin n → Finset C) (i : X) (c : C)
    (hp : 0 < after a V₀ (plus M P) α i c) :
    c ∈ leftOver a R (plus O (plus M P)) i := by
  have he := (erase_bounds a (plus M P) (ht.nonneg i c)).1
  have hh := hp.trans_le (mul_le_of_le_one_left he (by linarith only [ha]))
  apply (left_iff _ _ _ _ _ _).mpr
  simpa only [residualList,mem_filter] using ht.survives a hh

include h ht ha' in
theorem after_low (hN : 0 < N) (P : Fin n → Finset C) (i : X) (c : C)
    (hp : c ∈ leftOver a R (plus O (plus M P)) i) :
    4/5 ≤ after a V₀ (plus M P) α i c * N := by
  obtain ⟨hi,hv⟩ := (left_iff _ _ _ _ _ _).mp hp
  have hm : ∀ v ∈ D i, c ∉ M v := fun v hh hc => hv v hh (mem_union_left _ hc)
  have he := (h.low i c hi).trans (mul_le_mul_of_nonneg_right (ht.available i c hm) hN.le)
  have hh : c ∉ plus M P (a.left i) ∪ plus M P (a.right i) :=
    fun hf => (mem_union.mp hf).elim (hv _ (a.at_left _)) (hv _ (a.at_right _))
  rw [after,eraseNew,ite_eq_right hh,mul_assoc]
  exact le_trans (by linarith only [ha']) (mul_le_mul_of_nonneg_left he (by linarith only [ha']))

include h ht ha ha' in
theorem graph_result (hN : 0 < N) (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    (hχ : 0 ≤ χ) (hχ' : χ ≤ 1/2)
    (hm : ∀ v c, 2/5 ≤ φ v c) (hm' : ∀ v c, φ v c ≤ 1)
    (hg : ∀ v c, 1-φ v c ≤ column H W v c + δ)
    (he : δ+β ≤ α/10) (hp : ∀ v, ((P v).card : ℝ) ≤ 33*d*N)
    (hd : 0 ≤ d) (hu : τ+2*(33*d)*8 ≤ α/4) :
    GraphOutput a R (plus O (plus M P)) Y (after a V₀ (plus M P) α) N κ χ α := by
  have ht' (v : Fin n) : (((plus M P v \ M v).card : ℝ)) ≤ 33*d*N := by
    apply le_trans _ (hp v)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro c hc
    exact (mem_union.mp (mem_sdiff.mp hc).1).resolve_left (mem_sdiff.mp hc).2
  have hr (i : X) := ht.rows_after a i (by norm_num) hN (fun v _ => ht' v)
    ha ha' (by linarith only [(h.rows i).1,hu]) (by linarith only [(h.rows i).2,hd,hu,ha])
  have ha₀ : 0 ≤ 1-α/2 := by linarith only [ha']
  have ha₁ : 1-α/2 ≤ 1 := by linarith only [ha]
  have he' := fun i c => erase_bounds a (plus M P) (ht.nonneg i c)
  refine ⟨⟨fun i c => mul_nonneg ha₀ (he' i c).1,fun i c => ?_,fun i => (hr i).2,
      load_all h ht hm hm' hg he ha ha' _⟩,after_support ht ha P,after_low h ht ha' hN P,
      fun i => (hr i).1,fun _ hv => load_out h ht hm hm' hg he ha ha' _ hχ hχ' hv,
      load_inside h ht hm hm' hg he ha ha' _ hk hk'⟩
  exact (mul_le_of_le_one_left (he' i c).1 ha₁).trans ((he' i c).2.trans (ht.bound i c))

end
end ListEFL.Flow.Mend
end FlowMendAfter

section FlowMendErrors
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}

variable (s : Settings r σ ε η d n) (G : Geometry H r n N)
    (hz : (Z.card : ℝ) ≤ N/(n:ℝ)^6)

include s
theorem Settings.small_step : 1000*d ≤ η := by
  have h := mul_le_mul_of_nonneg_left s.rank (show 0 ≤ 1000*d by
    have := s.next
    positivity)
  linarith only [s.step,h]

include G

theorem Settings.tail : 1/(n:ℝ)^2 ≤ η/4 := by
  have hn := G.np
  have he := s.positive
  have hh : (n:ℝ) ≤ (n:ℝ)^2 := le_self_pow₀ (by linarith only [G.order]) (by decide)
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  linarith only [mul_le_mul_of_nonneg_left hh he.le,s.capacity]

include hz
omit [DecidableEq C] [Fintype C]

theorem Settings.chart_error : 32*d*r+Z.card*((n:ℝ)^4/N) ≤ η := by
  have hn := G.np
  have hp := G.Np
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ (n:ℝ)^4/N by positivity)
  rw [show N/(n:ℝ)^6*((n:ℝ)^4/N) = 1/(n:ℝ)^2 by field_simp] at hh
  linarith only [hh,Settings.tail s G,s.step,s.positive]

theorem Settings.weight_error (ha : 100*η ≤ α) :
    64*d*8+Z.card*(8/N)+2*(33*d)*8 ≤ α/4 := by
  have hn := G.np
  have hp := G.Np
  have hh := mul_le_mul_of_nonneg_right hz (show 0 ≤ 8/N by positivity)
  rw [show N/(n:ℝ)^6*(8/N) = 8/(n:ℝ)^6 by field_simp] at hh
  have hu := div_le_div_of_nonneg_left (show 0 ≤ (8:ℝ) by norm_num)
    (by positivity : 0 < (n:ℝ)^2)
    (pow_le_pow_right₀ (by linarith only [G.order]) (by decide : 2 ≤ 6))
  rw [show 8/(n:ℝ)^2 = 8*(1/(n:ℝ)^2) by ring] at hu
  linarith only [hh,hu,Settings.tail s G,s.small_step,ha,s.positive]

end
end ListEFL.Flow.Mend
end FlowMendErrors

section FlowMendControl
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}

theorem corrected (hc : Chart A m) {A₁ : Fin n → Fin n → C → ℝ}
    (ha : Avoid A₁ (taken H T))
    (hb : Control A A₁ m y n τ) (he : τ ≤ η) (hp : 0 ≤ η)
    (hf : Coloured H L A m T f P N d η) :
    ∃ A₂, Avoid A₂ (Held.uses univ H f) ∧ Control A A₂ m y n (2*η) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have ht (x : Fin n) : EntryTest A (omitUsed A₁ (Held.uses univ H f)) m y n (2*η) x := by
    apply cut_control hc hb ha (U₂ := P) (fun w => (hf.uses w).subset) hn
      (by linarith only [he,hp])
    exact (hf.cost x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [he]) hn) (hc.width _).le)
  exact ⟨_,omit_avoid A₁ (Held.uses univ H f),⟨fun x w c => (omit_range hb (Held.uses univ H f) x w c).1,
    fun x w c => (omit_range hb (Held.uses univ H f) x w c).2,fun x => (ht x).each,fun x => (ht x).combined⟩⟩

omit [DecidableEq I] [Fintype C] in
theorem total_bound (H : I → Finset (Fin n)) (f : I → C) (O : Fin n → Finset C)
    (v : Fin n) : ((plus O (Held.uses univ H f) v).card : ℝ) ≤
      ((O v).card : ℝ) + (through H v).card := by
  apply le_trans (charge (Subset.rfl : O v ∪ Held.uses univ H f v ⊆ _))
  exact add_le_add le_rfl (Nat.cast_le.mpr (use_card H univ f v))

end
end ListEFL.Flow.Mend
end FlowMendControl

section FlowMendData
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}

structure Parameters (r σ ε η κ χ α : ℝ) : Prop where
  rank : 1 ≤ r
  sigma : 0 < σ
  unit : σ ≤ 1
  error : 0 < ε
  room : 2*ε ≤ σ
  positive : 0 < η
  kappa : 0 < κ
  small : κ ≤ 1
  slack : 0 ≤ χ
  slack_cap : χ ≤ 1/2
  distance : α ≤ 1/20
  repair : 100*η ≤ α
  names : 100*η ≤ κ
  growth : 8*ε/σ ≤ α/100

structure Initial (H : I → Finset (Fin n)) (L : I → Finset C) (W : I → C → ℝ)
    (a : Ends D) (R : X → Finset C) (p₀ : X → C → ℝ) (O : Fin n → Finset C)
    (Y : Finset (Fin n)) (J₀ : Finset C) (A : Fin n → Fin n → C → ℝ)
    (m : Fin n → ℝ) (y : Fin n → Fin n → ℝ) (N r σ ε κ χ α : ℝ) : Prop where
  geometry : Geometry H r n N
  geom : Geometry D 2 n N
  filled : ∀ i, (H i).Nonempty
  colours : (Fintype.card C : ℝ) ≤ n*N
  higher : Surviving H L W N σ ε
  graph : GraphInput H W a R O Y p₀ N κ χ α
  chart : Chart A m
  target : ∀ x w, 0 ≤ y x w
  fit : ∀ x w c, column H W w c + 8*ε/σ + y x w ≤ 1
  cap : ∀ v c, column H W v c + 8*ε/σ ≤ 3/5
  centre : ∀ v ∈ Y, ∀ c, column H W v c + 8*ε/σ ≤ 1/10
  old : ∀ v, ((O v).card : ℝ) ≤ N/200
  sparse : ∀ v ∈ Y, ((O v).card : ℝ) + (through H v).card ≤ N/100
  size : κ*n ≤ ((univ \ Y).card : ℝ)
  users : ∀ c ∉ J₀, ((Held.users O c).card : ℝ) ≤ κ/100*n

structure Result (H : I → Finset (Fin n)) (L : I → Finset C) (f : I → C)
    (a : Ends D) (R : X → Finset C) (O ref : Fin n → Finset C)
    (Y : Finset (Fin n)) (J₀ : Finset C) (A : Fin n → Fin n → C → ℝ)
    (m : Fin n → ℝ) (y : Fin n → Fin n → ℝ) (N η κ χ α : ℝ) : Prop where
  listed : ∀ i, f i ∈ L i
  proper : ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j
  control : ∃ A₂, Avoid A₂ (Held.uses univ H f) ∧ Control A A₂ m y n (2*η)
  receivers : ∀ c ∉ J₀, κ/3*n ≤ ((openAt Y (plus O (Held.uses univ H f)) c).card : ℝ)
  stock : Supply a R ref (plus O (Held.uses univ H f)) Y N
  graph : ∃ V₀, GraphOutput a R (plus O (Held.uses univ H f)) Y V₀ N κ χ α

variable (b : Parameters r σ ε η κ χ α) (s : Settings r σ ε η d n)
    (h : Initial H L W a R p₀ O Y J₀ A m y N r σ ε κ χ α)
    (hb : Prepared H L W B U (Matrix.heavy A m n N) N σ ε)
include h hb
theorem gap (v : Fin n) (c : C) : 2/5 ≤ margin H B v c := by
  unfold margin
  linarith only [hb.growth v c,h.cap v c]

theorem high_gap (hv : v ∈ Y) (c : C) : 9/10 ≤ margin H B v c := by
  unfold margin
  linarith only [hb.growth v c,h.centre v hv c]

end
end ListEFL.Flow.Mend
end FlowMendData

section FlowMendResult
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}

variable (b : Parameters r σ ε η κ χ α) (s : Settings r σ ε η d n)
    (h : Initial H L W a R p₀ O Y J₀ A m y N r σ ε κ χ α)
    (hb : Prepared H L W B U (Matrix.heavy A m n N) N σ ε)

include b s h hb

theorem conclude (ht : Accomplished H L A m y N r η d (passes H B a R O Y ref p₀ N r d)) :
    ∃ f, Result H L f a R O ref Y J₀ A m y N η κ χ α := by
  obtain ⟨T,Z,f,P,A₁,_,hz,hf,ha,hA,⟨hv,hp⟩,ht⟩ := ht
  have hN := h.geometry.Np
  have hα : 0 ≤ α := by linarith only [b.repair,b.positive]
  have hh : Held.uses univ H f = plus (taken H T) P := funext hf.uses
  have he : ∀ v ∈ Y, ((updated O H T P v).card : ℝ) ≤ N/100 := by
    intro v hy
    have hh' := (total_bound H f O v).trans (h.sparse _ hy)
    rw [hh] at hh'
    exact hh'
  have hd : 64*d*N ≤ N/100 := by
    have hj : 64*d ≤ 1/100 := by linarith only [s.small_step,b.repair,b.distance]
    linarith only [mul_le_mul_of_nonneg_right hj hN.le]
  have hc : ∀ v, ((O v).card : ℝ) + (P v).card ≤ N/100 := by
    intro v
    have hj : 33*d ≤ 1/200 := by linarith only [s.small_step,b.repair,b.distance]
    linarith only [mul_le_mul_of_nonneg_right hj hN.le,h.old v,hf.size v]
  have hr := corrected h.chart ha hA (s.chart_error h.geometry hz) b.positive.le hf
  refine ⟨f,hf.listed,hf.proper,hr,?_,?_,?_⟩
  · rw [hh]
    intro c h₀
    exact hv.receivers h.size (gap h hb) (by linarith only [s.step,b.names,b.positive])
      (by linarith only [b.names]) hf.support (h.users c h₀)
  · rw [hh]
    exact supply hp (gap h hb) (fun _ => high_gap h hb) hd hc h.graph.size he
  rw [hh]
  have hu (v : Fin n) (c : C) : margin H B v c ≤ 1 :=
    sub_le_self _ (sum_nonneg fun i _ => hb.nonneg i c)
  have hg (v : Fin n) (c : C) : 1-margin H B v c ≤ column H W v c + 8*ε/σ := by
    rw [margin,sub_sub_cancel]
    exact hb.growth _ _
  exact ⟨_,graph_result h.graph ht hα b.distance hN b.kappa.le b.small b.slack b.slack_cap
    (gap h hb) hu hg (by linarith only [b.growth,s.step,b.repair,b.positive]) hf.size s.next.le
    (s.weight_error h.geometry hz b.repair)⟩

theorem stage [Nonempty C] [Nontrivial (Fin n)] (ref : Fin n → Finset C)
    (he : Engine n N r σ d 7) : ∃ f, Result H L f a R O ref Y J₀ A m y N η κ χ α := by
  have ht := tests h.geometry h.geom h.colours b.rank s.next.le h.graph hb.nonneg (gap h hb) ref
  apply conclude b s h hb
  apply solve s h.geometry h.filled h.colours h.chart hb _ h.target _ ht he
  · intro w c
    linarith only [gap h hb w c]
  intro x w c
  unfold margin
  linarith only [h.fit x w c,hb.growth w c]

end
end ListEFL.Flow.Mend
end FlowMendResult

section FlowBoundedHigher
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}

/-- The bounded higher rows and the transfer to graph weights.
The original higher and graph weights are supplied after the preliminary
deletions. No matching, test outcomes or repair choices are assumed. -/
theorem bounded_higher (b : Parameters r σ ε η κ χ α) :
    ∃ k : ℝ, ∀ (n : ℕ) (N : ℝ), k ≤ n →
      ∀ (I X C : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
        [Fintype C] [DecidableEq C] [Nonempty C]
        (H : I → Finset (Fin n)) (L : I → Finset C) (W : I → C → ℝ)
        (D : X → Finset (Fin n)) (a : Ends D) (R : X → Finset C) (p₀ : X → C → ℝ)
        (O ref : Fin n → Finset C) (Y : Finset (Fin n)) (J₀ : Finset C)
        (A : Fin n → Fin n → C → ℝ) (m : Fin n → ℝ) (y : Fin n → Fin n → ℝ),
        Initial H L W a R p₀ O Y J₀ A m y N r σ ε κ χ α →
        ∃ f, Result H L f a R O ref Y J₀ A m y N η κ χ α := by
  obtain ⟨d,k,hk⟩ := threshold b.rank b.sigma b.unit b.error b.room b.positive
  refine ⟨k,?_⟩
  intro n N hn I X C _ _ _ _ _ _ _ H L W D a R p O ref Y J A m y h
  have hn' : 2 ≤ n := by exact_mod_cast h.geometry.order
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn'
  obtain ⟨s,hh⟩ := hk n hn
  obtain ⟨he,hb⟩ := hh N
  obtain ⟨B,U,hB⟩ := hb _ _ H L W A m h.geometry h.chart h.higher
  exact stage b s h hB ref he

end
end ListEFL.Flow.Mend
end FlowBoundedHigher

section FlowMendOriginal
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}
variable {b : ℝ} {L' : I → Finset C}

/-- The row constraints on the original fractional assignment. -/
structure Original (L : I → Finset C) (W : I → C → ℝ) (N κ : ℝ) : Prop where
  size : ∀ i, ((L i).card : ℝ) = N
  support : ∀ i c, c ∉ L i → W i c = 0
  sums : ∀ i, ∑ c ∈ L i, W i c = 1
  range : ∀ i, ∀ c ∈ L i, (1-κ/100)/N ≤ W i c ∧ W i c ≤ (1+κ/100)/N

def trimTo (W : I → C → ℝ) (L' : I → Finset C) (i : I) (c : C) :=
  if c ∈ L' i then W i c else 0

def deleted (H : I → Finset (Fin n)) (L : I → Finset C) (O : Fin n → Finset C)
    (J₀ : Finset C) (i : I) := (L i \ (H i).biUnion O) \ J₀

omit [Fintype C] [Fintype I] [DecidableEq I] in
theorem trim_subset (H : I → Finset (Fin n)) (L : I → Finset C) (O : Fin n → Finset C)
    (J₀ : Finset C) (i : I) : deleted H L O J₀ i ⊆ L i := sdiff_subset.trans sdiff_subset

omit [Fintype I] [DecidableEq I] in
theorem trim_sum (W : I → C → ℝ) (L' : I → Finset C) (i : I) :
    ∑ c, trimTo W L' i c = ∑ c ∈ L' i, W i c := by
  simp [trimTo]

namespace Original
variable (h : Original L W N κ) (hk : 0 ≤ κ) (hk' : κ ≤ 1) (hN : 0 < N)
include h
omit [Fintype I] [DecidableEq I] [Fintype C]

theorem mass (hsub : L' i ⊆ L i) :
    (∑ c ∈ L' i, W i c) + ∑ c ∈ L i \ L' i, W i c = 1 := by
  rw [add_comm,sum_sdiff hsub,h.sums]

include hk' hN

theorem nonneg (i : I) (c : C) : 0 ≤ W i c := by
  by_cases hc : c ∈ L i
  · exact (div_nonneg (by linarith only [hk']) hN.le).trans (h.range _ _ hc).1
  exact (h.support _ _ hc).ge

theorem kept (L' : I → Finset C) (i : I) (c : C) :
    0 ≤ trimTo W L' i c ∧ trimTo W L' i c ≤ W i c := by
  unfold trimTo
  split <;> simp [h.nonneg hk' hN i c]

theorem lower (hc : c ∈ L' i) (hh : L' i ⊆ L i) : 9/10 ≤ trimTo W L' i c * N := by
  rw [trimTo,ite_eq_left hc]
  linarith only [(div_le_iff₀ hN).mp (h.range _ _ (hh hc)).1,hk']

theorem upper (i : I) (c : C) : W i c ≤ (101/100)/N := by
  by_cases hc : c ∈ L i
  · exact (h.range i c hc).2.trans (div_le_div_of_nonneg_right (by linarith only [hk']) hN.le)
  rw [h.support _ _ hc]
  positivity

theorem coarse (i : I) (c : C) : W i c ≤ 2/N := by
  exact (h.upper hk' hN i c).trans (div_le_div_of_nonneg_right (by norm_num) hN.le)

end Original

variable (h : Original L W N κ) (hk : 0 ≤ κ) (hk' : κ ≤ 1) (hN : 0 < N)
include h hk' hN
omit [DecidableEq I]

omit [Fintype I] in
theorem Original.loss (hs : L' i ⊆ L i) (hl : ((L i \ L' i).card : ℝ) ≤ δ*N) :
    1-(∑ c, trimTo W L' i c) ≤ 2*δ := by
  rw [trim_sum]
  have hu := sum_le_sum (s := L i \ L' i) fun c _ => h.coarse hk' hN i c
  rw [sum_const,nsmul_eq_mul] at hu
  have hh := hu.trans (mul_le_mul_of_nonneg_right hl (show 0 ≤ 2/N by positivity))
  rw [show δ*N*(2/N) = 2*δ by field_simp] at hh
  linarith only [hh,h.mass hs]

omit [Fintype I] in
theorem Original.sum_le (hs : L' i ⊆ L i) : (∑ c, trimTo W L' i c) ≤ 1 := by
  rw [trim_sum,← h.sums i]
  exact sum_le_sum_of_subset_of_nonneg hs fun c _ _ => h.nonneg hk' hN i c

omit [Fintype C] in
theorem Original.column_le (H : I → Finset (Fin n)) (L' : I → Finset C) (v : Fin n) (c : C) :
    column H (trimTo W L') v c ≤ column H W v c :=
  sum_le_sum fun i _ => (h.kept hk' hN L' i c).2

include hk in
omit [Fintype C] [Fintype I] in
theorem Original.partial (hs : (S.card : ℝ) ≤ N) (L' : I → Finset C) (c : C) :
    (∑ i ∈ S, trimTo W L' i c) ≤ (S.card : ℝ)/N + κ/100 := by
  have hu (i : I) : trimTo W L' i c ≤ (1+κ/100)/N := by
    apply le_trans (h.kept hk' hN L' i c).2
    by_cases hc : c ∈ L i
    · exact (h.range i c hc).2
    rw [h.support i c hc]
    positivity
  apply le_trans (sum_le_sum fun i _ => hu i)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ hN,add_mul,div_mul_cancel₀ _ hN.ne']
  linarith only [mul_le_mul_of_nonneg_right hs hk]

end
end ListEFL.Flow.Mend
end FlowMendOriginal

section FlowMendDeletion
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}
variable {b : ℝ} {L' : I → Finset C}

/-- Local data after processing the rows above the rank cutoff. -/
structure Preliminary (H : I → Finset (Fin n)) (L : I → Finset C) (O : Fin n → Finset C)
    (J₀ : Finset C) (N σ β : ℝ) : Prop where
  old : ∀ v, ((O v).card : ℝ) ≤ β*N
  huge : (J₀.card : ℝ) ≤ β*N
  saved : ∀ i, 3*σ*N ≤ ((L i \ (H i).biUnion O).card : ℝ)

variable (h : Preliminary H L O J₀ N σ β)
include h
omit [DecidableEq I]

omit [Fintype I] [Fintype C] in
theorem Preliminary.missing (i : I) :
    ((L i \ deleted H L O J₀ i).card : ℝ) ≤ (((H i).card : ℝ)+1)*β*N := by
  have he : L i \ deleted H L O J₀ i ⊆ (H i).biUnion O ∪ J₀ := by
    intro c
    simp only [deleted,mem_sdiff,mem_union]
    tauto
  have hu := Nat.cast_le (α := ℝ) |>.mpr (card_biUnion_le (s := H i) (t := O))
  rw [Nat.cast_sum] at hu
  have hh := hu.trans (sum_le_sum fun v _ => h.old v)
  rw [sum_const,nsmul_eq_mul] at hh
  linarith only [hh,charge he,h.huge]

omit [Fintype I] [Fintype C] in
theorem Preliminary.enough (hN : 0 < N) (hb : β ≤ σ) (i : I) :
    2*σ*N ≤ ((deleted H L O J₀ i).card : ℝ) := by
  have he : L i \ (H i).biUnion O ⊆ deleted H L O J₀ i ∪ J₀ := by
    intro c
    simp only [deleted,mem_sdiff,mem_union]
    tauto
  linarith only [charge he,h.saved i,h.huge,mul_le_mul_of_nonneg_right hb hN.le]

variable (hw : Original L W N κ) (hk : κ ≤ 1)
include hw hk

omit [Fintype I] in
theorem retained (hN : 0 < N) (hb : β ≤ σ) (hs : 0 < σ) (i : I) :
    σ ≤ ∑ c, trimTo W (deleted H L O J₀) i c := by
  rw [trim_sum]
  have hh := sum_le_sum (s := deleted H L O J₀ i) fun c hc =>
    (hw.range i c (trim_subset H L O J₀ i hc)).1
  rw [sum_const,nsmul_eq_mul] at hh
  apply le_trans _ hh
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.enough hN hb i)
    (div_nonneg (by linarith only [hk]) hN.le))
  rw [show 2*σ*N*((1-κ/100)/N) = 2*σ*(1-κ/100) by field_simp]
  linarith only [hs,mul_le_mul_of_nonneg_left hk hs.le]

theorem deficit_sum (hN : 0 < N) (hb : 0 ≤ β) (he : 6*β ≤ ε)
    (hd : ((through H v).card : ℝ) ≤ N)
    (hr : ∑ i ∈ through H v, ((H i).card : ℝ) ≤ 2*N) :
    ∑ i ∈ through H v, (1 - ∑ c, trimTo W (deleted H L O J₀) i c) ≤ ε*N := by
  apply le_trans (sum_le_sum fun i _ => hw.loss hk hN (trim_subset H L O J₀ i) (h.missing i))
  rw [← mul_sum,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  linarith only [mul_le_mul_of_nonneg_right (add_le_add hr hd) hb,
    mul_le_mul_of_nonneg_right he hN.le]

theorem Preliminary.surviving (hN : 0 < N) (hb : 0 ≤ β) (he : 6*β ≤ ε)
    (hs : 0 < σ) (hu : β ≤ σ)
    (hd : ∀ v, ((through H v).card : ℝ) ≤ N)
    (hr : ∀ v, ∑ i ∈ through H v, ((H i).card : ℝ) ≤ 2*N) :
    Surviving H (deleted H L O J₀) (trimTo W (deleted H L O J₀)) N σ ε := by
  refine ⟨fun i c => (hw.kept hk hN _ i c).1,?_,
    fun i c => (hw.kept hk hN _ i c).2.trans (hw.coarse hk hN i c),
    retained h hw hk hN hu hs,fun i => hw.sum_le hk hN (trim_subset H L O J₀ i),
    fun v => deficit_sum h hw hk hN hb he (hd v) (hr v)⟩
  intro i c hc
  by_contra hn
  simp [trimTo,hn] at hc

end
end ListEFL.Flow.Mend
end FlowMendDeletion

section FlowMendInward
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}
variable {b : ℝ} {L' : I → Finset C}

theorem inward_bound (g : Geometry D 2 n N) (a : Ends D) (v : Fin n)
    (hy : κ*n ≤ ((univ \ Y).card : ℝ)) :
    ((inward a Y v).card : ℝ) ≤ (1-κ)*N := by
  have he := other_charge (v := v) (z := a.other v) g
    (fun w => if w ∈ Y then (1:ℝ) else 0) (by intro w; split <;> norm_num)
    (fun _ hi => (a.both (through_iff.mp hi)).1)
    (fun _ hi => (a.both (through_iff.mp hi)).2.symm)
  have hh : ((inward a Y v).card : ℝ) ≤ Y.card*(N/n : ℝ) := by
    simpa only [inward,← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,
      univ_inter] using he
  have hk := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card (subset_univ Y))
  rw [card_univ,Fintype.card_fin,Nat.cast_add] at hk
  have hq : (Y.card : ℝ) ≤ (1-κ)*n := by linarith only [hk,hy]
  apply le_trans hh
  apply le_trans (mul_le_mul_of_nonneg_right hq (div_nonneg g.Np.le g.np.le))
  rw [mul_assoc,mul_div_cancel₀ _ g.np.ne']

omit [DecidableEq I] [Fintype C] in
theorem restricted (g : Geometry D 2 n N) (a : Ends D)
    (hw : Original L W N κ) (hp : Original R p₀ N κ)
    (hk : 0 ≤ κ) (hk' : κ ≤ 1) (hy : κ*n ≤ ((univ \ Y).card : ℝ))
    (hd : ((through D v).card : ℝ) + 2*(through H v).card ≤ N)
    (L' : I → Finset C) (F : X → Finset C) (c : C) :
    column H (trimTo W L') v c + (∑ i ∈ inward a Y v, trimTo p₀ F i c) ≤ 1-2*κ/5 := by
  have h₁ : ((inward a Y v).card : ℝ) ≤ (through D v).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  have h₂ : ((through H v).card : ℝ) ≤ N := by
    linarith only [hd,Nat.cast_nonneg (α := ℝ) (through D v).card,
      Nat.cast_nonneg (α := ℝ) (through H v).card]
  apply le_trans (add_le_add (hw.partial hk hk' g.Np h₂ L' c)
    (hp.partial hk hk' g.Np (h₁.trans (g.degree v)) F c))
  have hu := inward_bound g a v hy
  have hN := g.Np
  have hh : (((through H v).card : ℝ)+(inward a Y v).card)/N ≤ 1-κ/2 := by
    rw [div_le_iff₀ hN]
    linarith only [hu,h₁,hd]
  rw [add_div] at hh
  linarith only [hh,hk]

end
end ListEFL.Flow.Mend
end FlowMendInward

section FlowMendBaseline
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}
variable {b : ℝ} {L' : I → Finset C}

/-- Conditions on the original weights and degrees before any colours
are chosen. The inward load follows from these scalar bounds. -/
structure Baseline (H : I → Finset (Fin n)) (L : I → Finset C) (W : I → C → ℝ)
    (D : X → Finset (Fin n)) (R : X → Finset C) (p₀ : X → C → ℝ)
    (Y : Finset (Fin n)) (r N κ χ : ℝ) : Prop where
  geometry : Geometry H r n N
  geom : Geometry D 2 n N
  filled : ∀ i, (H i).Nonempty
  colours : (Fintype.card C : ℝ) ≤ n*N
  higher : Original L W N κ
  graph : Original R p₀ N κ
  size : κ*n ≤ ((univ \ Y).card : ℝ)
  mass : ∀ v, ∑ i ∈ through H v, ((H i).card : ℝ) ≤ 2*N
  degrees : ∀ v, ((through D v).card : ℝ) + 2*(through H v).card ≤ N
  all : ∀ v c, column H W v c + column D p₀ v c ≤ 1
  outside : ∀ v ∉ Y, ∀ c, column H W v c + column D p₀ v c ≤ 1-χ

omit [DecidableEq X] [Fintype X] [Fintype C] in
theorem graph_missing (a : Ends D) (R : X → Finset C)
    (ho : ∀ v, ((O v).card : ℝ) ≤ β*N) (i : X) :
    ((R i \ leftOver a R O i).card : ℝ) ≤ (2*β)*N := by
  have hh : R i \ leftOver a R O i ⊆ O (a.left i) ∪ O (a.right i) := by
    intro c
    simp only [leftOver,mem_sdiff]
    tauto
  linarith only [charge hh,ho (a.left i),ho (a.right i)]

variable (b₀ : Parameters r σ ε η κ χ α) (g : Baseline H L W D R p₀ Y r N κ χ)
    (h : Preliminary H L O J₀ N σ β)

include b₀ g h in
theorem Baseline.graph_input (a : Ends D) (hb : 16*β ≤ α) (L' : I → Finset C) :
    GraphInput H (trimTo W L') a R O Y (trimTo p₀ (leftOver a R O)) N κ χ α := by
  have hN := g.geom.Np
  have hk := b₀.small
  have hh := g.graph.kept hk hN (leftOver a R O)
  have he (v : Fin n) (c : C) :=
    add_le_add (g.higher.column_le hk hN H L' v c)
      (g.graph.column_le hk hN D (leftOver a R O) v c)
  have hl (i : X) : leftOver a R O i ⊆ R i := sdiff_subset
  refine ⟨fun i c => (hh i c).1,?_,?_,fun i c hc => g.graph.lower hk hN hc (hl i),
    g.graph.size,?_,fun v c => (he v c).trans (g.all v c),
    fun v hv c => (he v c).trans (g.outside v hv c),?_⟩
  · intro i c
    apply le_trans ((hh i c).2.trans (g.graph.upper hk hN i c))
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by norm_num) hN.le
  · intro i c hc
    simp [trimTo,hc]
  · intro i
    refine ⟨?_,g.graph.sum_le hk hN (hl i)⟩
    have hd := g.graph.loss hk hN (hl i) (graph_missing a R h.old i)
    linarith only [hd,hb]
  exact fun v => restricted g.geom a g.higher g.graph b₀.kappa.le hk g.size (g.degrees v)
    L' (leftOver a R O)

end
end ListEFL.Flow.Mend
end FlowMendBaseline

section FlowMendMargins
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n q : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ δ p : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}
variable {U Z : Finset C} {B : I → C → ℝ}
variable {y : Fin n → Fin n → ℝ} {Q : Finset (I × C) → Finset C → Prop}
variable {X : Type} [Fintype X] [DecidableEq X] {D : X → Finset (Fin n)}
    {R F : X → Finset C} {i₀ : X} {u w z : Fin n} {κ α β : ℝ}
    {P O E : Fin n → Finset C} {Y : Finset (Fin n)} {J₀ : Finset C}
variable {a : Ends D} {ref : Fin n → Finset C}
variable {p₀ V₀ : X → C → ℝ} {χ τ : ℝ}
variable {φ : Fin n → C → ℝ} {M : Fin n → Finset C}
variable {b : ℝ} {L' : I → Finset C}

variable (b₀ : Parameters r σ ε η κ χ α) (g : Baseline H L W D R p₀ Y r N κ χ)
    (h : Preliminary H L O J₀ N σ β)

include b₀ g
theorem Baseline.load (v : Fin n) (c : C) (L' : I → Finset C)
    (hd : ((through H v).card : ℝ) ≤ δ*N) :
    column H (trimTo W L') v c + 8*ε/σ ≤ δ*(101/100)+α/100 := by
  have hN := g.geometry.Np
  apply add_le_add _ b₀.growth
  apply le_trans (g.higher.column_le b₀.small hN H L' v c)
  apply le_trans (sum_le_sum fun i _ => g.higher.upper b₀.small hN i c)
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right hd (show 0 ≤ (101/100)/N by positivity))
  exact le_of_eq (by field_simp)

theorem Baseline.cap (L' : I → Finset C) (v : Fin n) (c : C) :
    column H (trimTo W L') v c + 8*ε/σ ≤ 3/5 := by
  have hh : ((through H v).card : ℝ) ≤ 1/2*N := by
    linarith only [g.degrees v,Nat.cast_nonneg (α := ℝ) (through D v).card]
  linarith only [Baseline.load b₀ g v c L' hh,b₀.distance]

theorem Baseline.centre (L' : I → Finset C) (v : Fin n) (c : C)
    (hb : α ≤ b) (hd : ((O v).card : ℝ) + (through H v).card ≤ b*N) :
    column H (trimTo W L') v c + 8*ε/σ ≤ 2*b := by
  have hh : ((through H v).card : ℝ) ≤ b*N := by
    linarith only [hd,Nat.cast_nonneg (α := ℝ) (O v).card]
  linarith only [Baseline.load b₀ g v c L' hh,b₀.positive,b₀.repair,hb]

include h
theorem initial (a : Ends D) (hc : Chart A m)
    (hy : ∀ x v, 0 ≤ y x v)
    (ht : ∀ x v, y x v ≤ if v ∈ Y then 1-2*b else 2/5)
    (hk : 0 ≤ β) (hk' : 6*β ≤ ε) (hq : 16*β ≤ α)
    (hb : α ≤ b) (hb' : b ≤ 1/100)
    (hd : ∀ v ∈ Y, ((O v).card : ℝ) + (through H v).card ≤ b*N)
    (hu : ∀ c ∉ J₀, ((Held.users O c).card : ℝ) ≤ κ/100*n) :
    Initial H (deleted H L O J₀) (trimTo W (deleted H L O J₀))
      a R (trimTo p₀ (leftOver a R O)) O Y J₀ A m y N r σ ε κ χ α := by
  let L' := deleted H L O J₀
  have hN := g.geometry.Np
  have hs := Preliminary.surviving h g.higher b₀.small hN hk hk' b₀.sigma
    (by linarith only [hk,hk',b₀.room]) g.geometry.degree g.mass
  have ha := Baseline.cap b₀ g L'
  have hh := fun v hv c => Baseline.centre b₀ g L' v c hb (hd v hv)
  refine ⟨g.geometry,g.geom,g.filled,g.colours,hs,Baseline.graph_input b₀ g h a hq _,
    hc,hy,?_,ha,?_,?_,?_,g.size,hu⟩
  · intro x v c
    have he := ht x v
    by_cases hv : v ∈ Y
    · rw [ite_eq_left hv] at he
      linarith only [hh v hv c,he]
    rw [ite_eq_right hv] at he
    linarith only [ha v c,he]
  · intro v hv c
    linarith only [hh v hv c,hb']
  · intro v
    have h₁ : β ≤ 1/200 := by linarith only [hq,hb,hb']
    linarith only [h.old v,mul_le_mul_of_nonneg_right h₁ hN.le]
  intro v hv
  linarith only [hd v hv,mul_le_mul_of_nonneg_right hb' hN.le]

end
end ListEFL.Flow.Mend
end FlowMendMargins
