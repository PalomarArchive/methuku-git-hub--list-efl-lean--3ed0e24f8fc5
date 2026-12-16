module

public import ListEFL.HigherEdges
public import ListEFL.CentreTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowMendOrder
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n h q g a b : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}

/-- Numerical requirements for the greedy repair of uncovered rows. -/
structure Room (H : I → Finset (Fin n)) (J : Finset I) (L : I → Finset C)
    (h q g a b : ℕ) : Prop where
  size : ∀ i ∈ J, (H i).card ≤ b
  spare : ∀ i ∈ J, q+2*g ≤ (L i).card
  overlap : ∀ i ∈ J, (Higher.neighbours H J i).card ≤ g
  cap : 0 < h
  positive : 0 < q
  total : ∑ i ∈ J, (H i).card ≤ g*h
  mean : 2*(∑ i ∈ J, (H i).card) ≤ q*a
  variance : 8*n*(∑ i ∈ J, (H i).card^2) ≤ q*a^2

def good (H : I → Finset (Fin n)) (L : I → Finset C) (h b : ℕ)
    (S : Finset I) (f : I → C) := Higher.Good H S L f (fun _ _ => ∅) h b

variable (hh : Room H J L h q g a b)
include hh
omit [Fintype I]
omit [DecidableEq I] in
theorem spare (hs : S ⊆ J) (f : I → C) (hi : i ∈ J) :
    q ≤ (Higher.available H S L f (fun _ _ => ∅) h i).card := by
  have hp : (Higher.prior H S f i).card ≤ g :=
    card_image_le.trans ((card_le_card (filter_subset_filter _ hs)).trans (hh.overlap i hi))
  have hf := Higher.full_bound H J S f hs hh.cap hh.total
  have hb := card_union_le (Higher.prior H S f i) (Higher.full H S f h)
  have hi' := card_le_card (inter_subset_right (s₁ := L i) (s₂ := Higher.prior H S f i ∪ Higher.full H S f h))
  have hu := card_sdiff_add_card_inter (L i) (Higher.prior H S f i ∪ Higher.full H S f h)
  have hx := hh.spare i hi
  simp only [Higher.available,union_empty]
  omega

theorem enough : Weighted.Enough J (fun _ => 0) (good H L h b) q := by
  intro i hi S hs hn _ f hf
  exact ⟨_,spare hh hs f hi,fun c hc => Higher.add H S L f _ hf hn (hh.size _ hi) hc⟩

end
end ListEFL.Flow.Mend
end FlowMendOrder

section FlowMendSelect
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n h q g a b : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}

def rates (A : Fin n → Fin n → C → ℝ) (m : Fin n → ℝ) (x v : Fin n) (c : C) :=
  A x v c / m x

variable (hc : Chart A m)
include hc
omit [Fintype I]
omit [DecidableEq I] [DecidableEq C] in
theorem rates_total (x v : Fin n) : ∑ c, rates A m x v c ≤ 1 := by
  unfold rates
  rw [← sum_div]
  exact (div_le_one (hc.width x)).mpr (hc.sum x v)

theorem choose [Nonempty C] (hh : Room H J L h q g a b) :
    ∃ f, good H L h b J f ∧
    ∀ x, debit A (Held.uses J H f) x ≤ a*m x := by
  let score := fun x : Fin n => Held.price H (rates A m x)
  have hp (x v : Fin n) (c : C) : 0 ≤ rates A m x v c :=
    div_nonneg (hc.pos _ _ _) (hc.width _).le
  have ht (x i) (_ : i ∈ J) (c : C) : 0 ≤ score x i c :=
    sum_nonneg (fun _ _ => hp _ _ _)
  have hi : ∃ f, good H L h b ∅ f :=
    ⟨fun _ => Classical.arbitrary C,Higher.empty H L _ _ _ _⟩
  have hv : 8*Fintype.card (Fin n)*(∑ i ∈ J, (H i).card^2) ≤ q*a^2 := by
    rw [Fintype.card_fin]
    exact hh.variance
  obtain ⟨f,hf,ha⟩ := Weighted.simultaneous J (fun i => (H i).card) score _ _ hh.positive hi
    (enough hh) ht (fun x i _ => Held.price_total H _ (rates_total hc x) i) hh.mean hv
  refine ⟨f,hf,fun x => ?_⟩
  have h₁ := (Held.cost_of_uses J H _ f (hp x)).trans (ha x)
  unfold rates at h₁
  simp_rw [← sum_div] at h₁
  exact (div_le_iff₀ (hc.width x)).mp h₁

end
end ListEFL.Flow.Mend
end FlowMendSelect

section FlowMendMass
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n h q g a b : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}

structure Bounds (H : I → Finset (Fin n)) (J : Finset I) (L : I → Finset C)
    (r N ρ η d : ℝ) : Prop where
  upper : 0 ≤ r
  rank : ∀ i, ((H i).card : ℝ) ≤ r
  high : ∀ i ∈ J, 3*ρ*N ≤ ((L i).card : ℝ)
  low : ∀ v, ((through H v ∩ J).card : ℝ) ≤ d*N
  pos : 0 < ρ
  size : 2 ≤ ρ*N
  capacity : 4 ≤ η*n
  spare : 2*r ≤ η*n
  nonneg : 0 ≤ d
  few : r*d ≤ ρ/2
  rare : 16*d ≤ ρ*η
  total : 256*d*r ≤ ρ*η^2

variable (hh : Bounds H J L r N ρ η d)
include hh
omit [Fintype C] [DecidableEq C]

theorem Bounds.Np : 0 < N := pos_of_mul_pos_right (by linarith only [hh.size]) hh.pos.le

theorem Bounds.ep : 0 < η :=
  pos_of_mul_pos_left (by linarith only [hh.capacity] : 0 < η*n) (Nat.cast_nonneg _)

theorem Bounds.mass : (↑(∑ i ∈ J, (H i).card) : ℝ) ≤ d*n*N := by
  have he := sum_le_sum (s := univ) (fun v _ => hh.low v)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at he
  rw [sum_cards_by_columns J H univ (fun _ _ => subset_univ _),Nat.cast_sum]
  have ht (v : Fin n) : (J.filter fun i => v ∈ H i) = through H v ∩ J := by
    ext i
    simp [and_comm]
  simp_rw [ht]
  exact he.trans_eq (by ring)

theorem Bounds.square : (↑(∑ i ∈ J, (H i).card^2) : ℝ) ≤ d*n*N*r := by
  rw [Nat.cast_sum]
  have he := sum_le_sum (s := J) fun i _ => mul_le_mul_of_nonneg_left (hh.rank i)
    (Nat.cast_nonneg (α := ℝ) (H i).card)
  rw [← sum_mul,← Nat.cast_sum] at he
  simp only [sq,Nat.cast_mul]
  exact he.trans (mul_le_mul_of_nonneg_right hh.mass hh.upper)

end
end ListEFL.Flow.Mend
end FlowMendMass

section FlowMendNumbers
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n h q g a b : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}

variable (hh : Bounds H J L r N ρ η d) (hq : ρ*N/2 ≤ q) (ha : η*n/4 ≤ a)
include hh hq ha
omit [Fintype C] [DecidableEq C]
theorem product : 2*(∑ i ∈ J, (H i).card) ≤ q*a := by
  have hN := hh.Np
  have hp := hh.ep
  have he := mul_le_mul hq ha (by positivity) (Nat.cast_nonneg (α := ℝ) q)
  have hu := mul_le_mul_of_nonneg_right hh.rare (show 0 ≤ (n : ℝ)*N by positivity)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
  linarith only [he,hu,hh.mass]

theorem variance : 8*n*(∑ i ∈ J, (H i).card^2) ≤ q*a^2 := by
  have hN := hh.Np
  have hp := hh.ep
  have he := mul_le_mul hq (pow_le_pow_left₀ (by positivity) ha 2) (sq_nonneg _)
    (Nat.cast_nonneg (α := ℝ) q)
  have hu := mul_le_mul_of_nonneg_right hh.total (show 0 ≤ (n : ℝ)^2*N by positivity)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow]
  linarith only [he,hu,mul_le_mul_of_nonneg_left hh.square (Nat.cast_nonneg (α := ℝ) n)]

theorem room (hq' : (q : ℝ) ≤ ρ*N) : Room H J L a q q a ⌊r⌋₊ := by
  have h₁ : (0 : ℝ) < a := by linarith only [ha,hh.capacity]
  have h₂ : (0 : ℝ) < q := by linarith only [hq,hh.size]
  have hp := product hh hq ha
  refine ⟨fun i _ => Nat.le_floor (hh.rank i),?_,?_,by exact_mod_cast h₁,
    by exact_mod_cast h₂,by omega,hp,variance hh hq ha⟩
  · intro i hi
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hq',hh.high i hi]
  intro i _
  have he := adj_bound (mul_nonneg hh.nonneg hh.Np.le) hh.rank hh.low i
  apply Nat.cast_le (α := ℝ) |>.mp
  exact he.trans (by linarith only [hq,mul_le_mul_of_nonneg_right hh.few hh.Np.le])

end
end ListEFL.Flow.Mend
end FlowMendNumbers

section FlowMend
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n h q g a b : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}

structure Repairing (H : I → Finset (Fin n)) (J : Finset I) (L : I → Finset C)
    (A : Fin n → Fin n → C → ℝ) (m : Fin n → ℝ) (f : I → C) (η : ℝ) : Prop where
  listed : ∀ i ∈ J, f i ∈ L i
  proper : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j
  support : ∀ c, ((Held.users (Held.uses J H f) c).card : ℝ) ≤ η*n
  cost : ∀ x, debit A (Held.uses J H f) x ≤ η*n*m x

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem users_le (H : I → Finset (Fin n)) (J : Finset I) (f : I → C) (c : C) :
    (Held.users (Held.uses J H f) c).card ≤ Higher.use H J f c := by
  have he : Higher.receivers H (Function.Embedding.refl (Fin n)) = H := by
    ext; simp [Higher.receivers]
  simpa only [he] using Higher.user_count H J f (Function.Embedding.refl (Fin n)) c

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem use_card (H : I → Finset (Fin n)) (J : Finset I) (f : I → C) (v : Fin n) :
    (Held.uses J H f v).card ≤ (J.filter fun i => v ∈ H i).card := card_image_le

/-- Simultaneous bounded-cost colouring of the missed rows. The
choice is valid for unbounded multiplicity. -/
theorem complete [Nonempty C] (hc : Chart A m) (hh : Bounds H J L r N ρ η d) :
    ∃ f, Repairing H J L A m f η := by
  obtain ⟨q,hq,hq'⟩ := StarGraph.between (ρ*N) hh.size
  obtain ⟨a,ha,ha'⟩ := StarGraph.between (η*n/2) (by linarith only [hh.capacity])
  obtain ⟨f,hf,he⟩ := choose hc (room hh hq (show η*n/4 ≤ a by linarith only [ha]) hq')
  refine ⟨f,hf.listed,hf.proper,fun c => ?_,fun x => (he x).trans ?_⟩
  · have hx := Nat.cast_le (α := ℝ) |>.mpr ((users_le H J f c).trans (hf.cap c))
    rw [Nat.cast_add] at hx
    linarith only [hx,hh.spare,Nat.floor_le hh.upper,ha']
  exact mul_le_mul_of_nonneg_right (by linarith only [ha',hh.capacity]) (hc.width _).le

end
end ListEFL.Flow.Mend
end FlowMend

section FlowMendJoin
namespace ListEFL.Flow.Mend
open Finset ListEFL.Flow.Matrix
noncomputable section
open Classical
variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    {n h q g a b : ℕ} {H : I → Finset (Fin n)} {L : I → Finset C} {S J : Finset I}
    {f : I → C} {x v : Fin n} {i j : I} {c : C}
    {A : Fin n → Fin n → C → ℝ} {m : Fin n → ℝ}
    {N r K d η ε σ ρ : ℝ} {W : I → C → ℝ} {T : Finset (I × C)}

variable {U : Finset C} {P : Fin n → Finset C}

structure Coloured (H : I → Finset (Fin n)) (L : I → Finset C)
    (A : Fin n → Fin n → C → ℝ) (m : Fin n → ℝ) (T : Finset (I × C))
    (f : I → C) (P : Fin n → Finset C) (N d η : ℝ) : Prop where
  listed : ∀ i, f i ∈ L i
  proper : ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j
  uses : ∀ v, Held.uses univ H f v = taken H T v ∪ P v
  size : ∀ v, ((P v).card : ℝ) ≤ d*N
  support : ∀ c, ((Held.users P c).card : ℝ) ≤ η*n
  cost : ∀ x, debit A P x ≤ η*n*m x

variable (ht : Repair.Matching (edge H) T)
    (hu : ∀ e ∈ T, e.2 ∈ L e.1 ∧ e.2 ∉ U)
    (hr : Repairing H (missed T) (fun i => L i ∩ U) A m f η)

def joinRows (T : Finset (I × C)) (f g : I → C) :=
  (∀ i c, (i,c) ∈ T → g i = c) ∧ (∀ i ∈ missed T, g i = f i)

include ht in
omit [Fintype C] in
theorem joined (f : I → C) : ∃ g, joinRows T f g := by
  have hh (i : I) : ∃ c, (i,c) ∈ T ∨ i ∈ missed T ∧ c = f i := by
    by_cases hi : i ∈ rows T
    · obtain ⟨a,ha⟩ := row_iff.mp hi
      exact ⟨_,Or.inl ha⟩
    exact ⟨_,Or.inr ⟨mem_sdiff.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
  choose g hg using hh
  refine ⟨g,fun i c hc => ?_,fun i hi => ?_⟩
  · have he := (hg i).resolve_right (fun h => (mem_sdiff.mp h.1).2 (row_iff.mpr ⟨_,hc⟩))
    exact congrArg Prod.snd (Matrix.unique ht he hc rfl)
  exact ((hg i).resolve_left fun he => (mem_sdiff.mp hi).2 (row_iff.mpr ⟨_,he⟩)).2

variable {u : I → C}
omit [Fintype C] [DecidableEq C] in
theorem joinRows.cases (hj : joinRows T f u) (i : I) :
    (i,u i) ∈ T ∨ i ∈ missed T ∧ u i = f i := by
  by_cases hi : i ∈ rows T
  · obtain ⟨a,ha⟩ := row_iff.mp hi
    rw [hj.1 _ _ ha]
    exact Or.inl ha
  have hm : i ∈ missed T := mem_sdiff.mpr ⟨mem_univ _,hi⟩
  exact Or.inr ⟨hm,hj.2 _ hm⟩

theorem joinRows.uses (hj : joinRows T f u) (v : Fin n) :
    Held.uses univ H u v = taken H T v ∪ Held.uses (missed T) H f v := by
  ext c
  simp only [Held.uses,mem_image,mem_filter,mem_univ,true_and,mem_union,taken_iff]
  constructor
  · rintro ⟨i,hv,rfl⟩
    rcases hj.cases i with hi|⟨hi,he⟩
    · exact Or.inl ⟨_,hv,hi⟩
    exact Or.inr ⟨_,⟨hi,hv⟩,he.symm⟩
  rintro (⟨i,hv,hi⟩|⟨i,⟨hi,hv⟩,rfl⟩)
  · exact ⟨_,hv,hj.1 _ _ hi⟩
  exact ⟨_,hv,hj.2 _ hi⟩

include ht hu hr in
theorem assemble (hj : joinRows T f u)
    (hl : ∀ v, ((through H v ∩ missed T).card : ℝ) ≤ d*N) :
    Coloured H L A m T u (Held.uses (missed T) H f) N d η := by
  refine ⟨?_,?_,fun v => hj.uses v,?_,hr.support,hr.cost⟩
  · intro i
    rcases hj.cases i with hi|⟨hi,he⟩
    · exact (hu _ hi).1
    rw [he]
    exact (mem_inter.mp (hr.listed i hi)).1
  · intro i j hne hv hij
    rcases hj.cases i with hi|⟨hi,hei⟩ <;> rcases hj.cases j with hj'|⟨hj',hej⟩
    · obtain ⟨v,hv⟩ := hv
      have h' := ht _ hi _ hj' (.inr (v,u i)) (occ.mpr ⟨(mem_inter.mp hv).1,rfl⟩)
        (occ.mpr ⟨(mem_inter.mp hv).2,hij⟩)
      exact hne (congrArg Prod.fst h')
    · apply (hu _ hi).2
      change u i ∈ U
      rw [hij,hej]
      exact (mem_inter.mp (hr.listed _ hj')).2
    · apply (hu _ hj').2
      change u j ∈ U
      rw [← hij,hei]
      exact (mem_inter.mp (hr.listed _ hi)).2
    exact hr.proper i hi j hj' hne hv (hei.symm.trans (hij.trans hej))
  intro v
  apply le_trans (Nat.cast_le.mpr (use_card _ _ _ _))
  rw [show (missed T).filter (fun i => v ∈ H i) = through H v ∩ missed T by
    ext; simp [and_comm]]
  exact hl v

include ht hu in
theorem colour [Nonempty C] (hc : Chart A m)
    (hb : Bounds H (missed T) (fun i => L i ∩ U) r N ρ η d) :
    ∃ u P, Coloured H L A m T u P N d η := by
  obtain ⟨f,hf⟩ := complete hc hb
  obtain ⟨g,hg⟩ := joined ht f
  exact ⟨_,_,assemble ht hu hf hg hb.low⟩

end
end ListEFL.Flow.Mend
end FlowMendJoin

section FlowSurviving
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

/-- Original weights after deleting entries unavailable on the higher rows.
The last bound tallies the loss over the whole star, before normalisation. -/
structure Surviving (H : I → Finset (Fin n)) (L : I → Finset C) (W : I → C → ℝ)
    (N σ ε : ℝ) : Prop where
  nonneg : ∀ i c, 0 ≤ W i c
  listed : ∀ i c, 0 < W i c → c ∈ L i
  bound : ∀ i c, W i c ≤ 2/N
  lower : ∀ i, σ ≤ ∑ c, W i c
  upper : ∀ i, ∑ c, W i c ≤ 1
  loss : ∀ v, ∑ i ∈ through H v, (1 - ∑ c, W i c) ≤ ε*N

structure Kept (W : I → C → ℝ) (U : Finset C) (ρ ε : ℝ) : Prop where
  lo : ∀ i, 6*ρ ≤ ∑ c ∈ U, W i c
  hi : ∀ i, ∑ c ∈ U, W i c ≤ ε

omit [Fintype I] [DecidableEq I] in
theorem split_sum (W : I → C → ℝ) (U : Finset C) (i : I) :
    (∑ c, remove W U i c) + ∑ c ∈ U, W i c = ∑ c, W i c := by
  have ha : ∑ c ∈ U, W i c = ∑ c, if c ∈ U then W i c else 0 := by
    rw [← sum_filter]
    simp
  rw [ha,← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  unfold remove
  split <;> simp

variable (h : Surviving H L W N σ ε)

include h in
omit [DecidableEq I] in
theorem kept_union (hN : 0 < N) (hp : 0 ≤ p) (hl : 8*ρ ≤ p*σ)
    (hb : p+2*ρ+2/(n:ℝ)^2 ≤ ε) (hz : (Z.card : ℝ) ≤ N/(n:ℝ)^2)
    (hu : ∀ i, |(∑ c ∈ U, W i c) - p*(∑ c, W i c)| ≤ 2*ρ) :
    Kept W (U ∪ Z) ρ ε := by
  constructor
  · intro i
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg subset_union_left
      (fun c _ _ => h.nonneg i c))
    linarith only [hl,(abs_le.mp (hu i)).1,mul_le_mul_of_nonneg_left (h.lower i) hp]
  intro i
  have ha : (∑ c ∈ U ∪ Z, W i c) + ∑ c ∈ U ∩ Z, W i c =
      (∑ c ∈ U, W i c) + ∑ c ∈ Z, W i c := sum_union_inter
  have he := sum_nonneg (s := U ∩ Z) fun c _ => h.nonneg i c
  have hZ : ∑ c ∈ Z, W i c ≤ 2/(n:ℝ)^2 := by
    apply le_trans (sum_le_sum fun c _ => h.bound i c)
    rw [sum_const,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hz (show 0 ≤ 2/N by positivity))
    exact le_of_eq (by rw [div_mul_div_comm, mul_comm N, mul_div_mul_right _ _ hN.ne'])
  linarith only [ha,he,hZ,(abs_le.mp (hu i)).2,mul_le_mul_of_nonneg_left (h.upper i) hp,hb]

include h in
omit [DecidableEq I] in
theorem many (hu : Kept W U ρ ε) (hN : 0 < N) (i : I) :
    3*ρ*N ≤ ((L i ∩ U).card : ℝ) := by
  have hh : ∑ c ∈ L i ∩ U, W i c = ∑ c ∈ U, W i c := by
    apply sum_subset inter_subset_right
    intro c hc hn
    exact le_antisymm (le_of_not_gt fun hp => hn (mem_inter.mpr ⟨h.listed i c hp,hc⟩)) (h.nonneg i c)
  have hb := sum_le_sum (s := L i ∩ U) fun c _ => h.bound i c
  rw [hh,sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ hN] at hb
  linarith only [hb,mul_le_mul_of_nonneg_right (hu.lo i) hN.le]

end
end ListEFL.Flow.Mend
end FlowSurviving

section FlowKeepMass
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

def normal (W : I → C → ℝ) (U : Finset C) (i : I) (c : C) :=
  remove W U i c / ∑ a, remove W U i a

variable (h : Surviving H L W N σ ε) (hu : Kept W U ρ ε) (hs : 0 < σ)
    (he : 2*ε ≤ σ) (hN : 0 < N)
omit [DecidableEq I]
include h hu he

theorem remains (i : I) : σ/2 ≤ ∑ c, remove W U i c := by
  linarith only [split_sum W U i,hu.hi i,h.lower i,he]

include hs
theorem remains_pos (i : I) : 0 < ∑ c, remove W U i c :=
  lt_of_lt_of_le (by positivity) (remains h hu he i)

theorem normal_sum (i : I) : ∑ c, normal W U i c = 1 := by
  unfold normal
  rw [← sum_div,div_self (remains_pos h hu hs he i).ne']

theorem normal_entry (i : I) (c : C) :
    normal W U i c * (∑ a, remove W U i a) = remove W U i c :=
  div_mul_cancel₀ _ (remains_pos h hu hs he i).ne'

theorem normal_nonneg (i : I) (c : C) : 0 ≤ normal W U i c := by
  apply div_nonneg _ (remains_pos h hu hs he i).le
  unfold remove
  split <;> simp [h.nonneg i c]

theorem normal_support (hc : 0 < normal W U i c) : c ∈ L i ∧ c ∉ U := by
  have hp := mul_pos hc (remains_pos h hu hs he i)
  rw [normal_entry h hu hs he] at hp
  unfold remove at hp
  split at hp
  · exact (lt_irrefl _ hp).elim
  exact ⟨h.listed i c hp,by assumption⟩

include hN
theorem normal_bound (i : I) (c : C) : normal W U i c ≤ (4/σ)/N := by
  apply (div_le_iff₀ (remains_pos h hu hs he i)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left (remains h hu he i) (by positivity))
  rw [show (4/σ)/N*(σ/2) = 2/N by field_simp; norm_num]
  unfold remove
  split
  · positivity
  exact h.bound _ _

theorem normal_increase (i : I) (c : C) :
    normal W U i c ≤ W i c + ((4/σ)/N) * ((1 - ∑ a, W i a) + ε) := by
  have h₁ := normal_entry h hu hs he i c
  have h₂ : remove W U i c ≤ W i c := by
    unfold remove
    split <;> simp [h.nonneg i c]
  have h₃ := mul_le_mul_of_nonneg_left (hu.hi i) (normal_nonneg h hu hs he i c)
  have h₄ := mul_le_mul_of_nonneg_right (normal_bound h hu hs he hN i c)
    (show 0 ≤ (1 - ∑ a, W i a) + ε by
      linarith only [h.upper i,hu.hi i,sum_nonneg (s := U) (fun a _ => h.nonneg i a)])
  linarith only [h₁,h₂,h₃,h₄,congrArg (fun b => normal W U i c * b) (split_sum W U i)]

theorem normal_column (hε : 0 ≤ ε) (hd : ∀ v, ((through H v).card : ℝ) ≤ N)
    (v : Fin n) (c : C) :
    column H (normal W U) v c ≤ column H W v c + 8*ε/σ := by
  have hb := sum_le_sum (s := through H v) fun i _ => normal_increase h hu hs he hN i c
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hb
  refine hb.trans (add_le_add le_rfl ?_)
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (h.loss v) (mul_le_mul_of_nonneg_right (hd v) hε)) (by positivity))
  exact le_of_eq (by field_simp; ring)

end
end ListEFL.Flow.Mend
end FlowKeepMass

section FlowMendPrepare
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

def portion (ε σ : ℝ) := ε*σ/32

structure Prepared (H : I → Finset (Fin n)) (L : I → Finset C) (W B : I → C → ℝ)
    (U Z : Finset C) (N σ ε : ℝ) : Prop where
  nonneg : ∀ i c, 0 ≤ B i c
  bound : ∀ i c, B i c ≤ (4/σ)/N
  support : ∀ i c, 0 < B i c → c ∈ L i ∧ c ∉ U
  sums : ∀ i, ∑ c, B i c = 1
  zero : ∀ c ∈ Z, ∀ i, B i c = 0
  spare : ∀ i, 3*portion ε σ*N ≤ ((L i ∩ U).card : ℝ)
  growth : ∀ v c, column H B v c ≤ column H W v c + 8*ε/σ

theorem preparation (hs : 0 < σ) (hs' : σ ≤ 1) (hε : 0 < ε) (he : 2*ε ≤ σ) :
    ∃ n₀ : ℝ, ∀ (n : ℕ) (N r : ℝ), n₀ ≤ n → ∀ (I C : Type)
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (H : I → Finset (Fin n)) (L : I → Finset C) (W : I → C → ℝ)
    (A : Fin n → Fin n → C → ℝ) (m : Fin n → ℝ),
    Geometry H r n N → Chart A m → Surviving H L W N σ ε →
    ∃ B U, Prepared H L W B U (Matrix.heavy A m n N) N σ ε := by
  have hp : 0 < portion ε σ := by unfold portion; positivity
  have hl : 8*portion ε σ ≤ ε/2*σ := by
    unfold portion
    linarith only [mul_pos hε hs]
  have hu : 2*portion ε σ ≤ ε/4 := by
    unfold portion
    linarith only [mul_le_mul_of_nonneg_left hs' hε.le,hε]
  obtain ⟨k,hk⟩ := Bernoulli.reserve (by norm_num : (0:ℝ) < 2) hp
    (by linarith only [hu,he,hs']) (by positivity : 0 ≤ ε/2) (by linarith only [he,hs']) 2
  refine ⟨max k (8/ε),?_⟩
  intro n N r hn I C _ _ _ _ H L W A m G hc h
  have hq : 2/(n:ℝ)^2 ≤ ε/4 := by
    have h₀ := G.np
    have h₁ : 8/ε ≤ (n:ℝ)^2 :=
      (max_le_iff.mp hn).2.trans (le_self_pow₀ (by linarith only [G.order]) (by decide))
    rw [div_le_iff₀ hε] at h₁
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)]
    linarith only [h₁]
  obtain ⟨U,hU⟩ := hk N ((max_le_iff.mp hn).1.trans G.size) I C W G.rows_sq
    h.nonneg h.bound h.upper
  have ht := kept_union h G.Np (by positivity : 0 ≤ ε/2) hl
    (by linarith only [hu,hq]) (hc.heavy_bound G.np G.Np G.vertices) hU
  refine ⟨_,_,normal_nonneg h ht hs he,normal_bound h ht hs he G.Np,
    fun _ _ => normal_support h ht hs he,normal_sum h ht hs he,?_,
    many h ht G.Np,normal_column h ht hs he G.Np hε.le G.degree⟩
  intro c hc i
  simp [normal,remove,hc]

end
end ListEFL.Flow.Mend
end FlowMendPrepare

section FlowMendScale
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

structure Settings (r σ ε η d n : ℝ) : Prop where
  rank : 1 ≤ r
  width : 0 < σ
  err : 0 < ε
  allowed : 2*ε ≤ σ
  positive : 0 < η
  next : 0 < d
  small : d ≤ 1/4
  step : 1000*d*r ≤ η
  large : r+2 ≤ n
  rare : 16*(33*d) ≤ portion ε σ * η
  few : r*(33*d) ≤ portion ε σ / 2
  variance : 256*(33*d)*r ≤ portion ε σ * η^2
  size : 2 ≤ portion ε σ*n
  capacity : 4 ≤ η*n
  spare : 2*r ≤ η*n

theorem settings (hr : 1 ≤ r) (hs : 0 < σ) (he : 0 < ε) (hu : 2*ε ≤ σ)
    (ha : 0 < η) : ∃ d : ℝ, 0 < d ∧ d ≤ 1/4 ∧
      ∃ k : ℝ, ∀ n : ℝ, k ≤ n → Settings r σ ε η d n := by
  have hq : 0 < portion ε σ := by unfold portion; positivity
  have hp := lt_of_lt_of_le zero_lt_one hr
  obtain ⟨d,hd,hd'⟩ := exists_between (show 0 < min (1/4) (min (η/(1000*r))
    (min (portion ε σ * η/528) (min (portion ε σ/(66*r)) (portion ε σ * η^2/(8448*r))))) by
    simp only [lt_min_iff]
    exact ⟨by norm_num,by positivity,by positivity,by positivity,by positivity⟩)
  have hd₀ := hd'.le
  simp only [le_min_iff] at hd₀
  obtain ⟨ha₀,h₀,h₁,h₂,h₃⟩ := hd₀
  have h₀ := (le_div_iff₀ (show 0 < 1000*r by positivity)).mp h₀
  have h₁ := (le_div_iff₀ (show 0 < (528:ℝ) by norm_num)).mp h₁
  have h₂ := (le_div_iff₀ (show 0 < 66*r by positivity)).mp h₂
  have h₃ := (le_div_iff₀ (show 0 < 8448*r by positivity)).mp h₃
  refine ⟨d,hd,ha₀,max (r+2) (max (2/portion ε σ) (max (4/η) (2*r/η))),?_⟩
  intro n hn
  simp only [max_le_iff,div_le_iff₀ hq,div_le_iff₀ ha] at hn
  exact ⟨hr,hs,he,hu,ha,hd,ha₀,by linarith only [h₀],hn.1,by linarith only [h₁],
    by linarith only [h₂],by linarith only [h₃],by linarith only [hn.2.1],
    by linarith only [hn.2.2.1],by linarith only [hn.2.2.2]⟩

variable (s : Settings r σ ε η d n) (G : Geometry H r n N)
include s G
theorem bounds (hb : Prepared H L W B U Z N σ ε)
    (hl : ∀ v, ((through H v ∩ missed T).card : ℝ) ≤ 33*d*N) :
    Bounds H (missed T) (fun i => L i ∩ U) r N (portion ε σ) η (33*d) := by
  have hp : 0 < portion ε σ := by
    have := s.width
    have := s.err
    unfold portion
    positivity
  exact ⟨zero_le_one.trans s.rank,G.rank,fun i _ => hb.spare i,hl,hp,
    s.size.trans (mul_le_mul_of_nonneg_left G.size hp.le),s.capacity,s.spare,
    mul_nonneg (by norm_num) s.next.le,s.few,s.rare,s.variance⟩

theorem space : Matrix.Room H := by
  apply room_of_size
  intro i
  rw [Fintype.card_fin]
  exact_mod_cast (show ((H i).card:ℝ) + 2 ≤ (n:ℝ) by linarith only [G.rank i,s.large])

end
end ListEFL.Flow.Mend
end FlowMendScale

section FlowMendRun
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

def Accomplished (H : I → Finset (Fin n)) (L : I → Finset C)
    (A : Fin n → Fin n → C → ℝ) (m : Fin n → ℝ) (y : Fin n → Fin n → ℝ)
    (N r η d : ℝ) (Q : Finset (I × C) → Finset C → Prop) :=
  ∃ T, ∃ Z : Finset C, ∃ f P D, Repair.Matching (edge H) T ∧ (Z.card : ℝ) ≤ N/(n:ℝ)^6 ∧
    Coloured H L A m T f P N (33*d) η ∧ Avoid D (taken H T) ∧
    Control A D m y n (32*d*r + Z.card*((n:ℝ)^4/N)) ∧ Q T Z

def Engine (n N r σ d : ℝ) (l : ℕ) :=
  ∀ (I V C : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] (H : I → Finset V) (W : I → C → ℝ)
    (P : Finset (I × C) → Finset C → Prop), Geometry H r n N →
    (∀ i, (H i).Nonempty) → (Fintype.card C : ℝ) ≤ n*N → Weights H W (4/σ) N →
    Task H W n N d l P → Success H W (N/n^6) P

theorem solve [Nonempty C] [Nontrivial (Fin n)]
    (s : Settings r σ ε η d n) (G : Geometry H r n N)
    (hi : ∀ i, (H i).Nonempty) (hc : (Fintype.card C : ℝ) ≤ n*N)
    (ha : Chart A m) (hb : Prepared H L W B U (Matrix.heavy A m n N) N σ ε)
    (hp : ∀ w c, 0 < margin H B w c) (hu : ∀ x w, 0 ≤ y x w)
    (hy : ∀ x w c, y x w ≤ margin H B w c)
    (hq : Task H B n N d 6 Q) (he : Engine n N r σ d 7) :
    Accomplished H L A m y N r η d Q := by
  have hB : Weights H B (4/σ) N := by
    refine ⟨hb.nonneg,hb.bound,fun i => (hb.sums i).le,?_⟩
    intro v c
    exact (sub_pos.mp (hp v c)).le
  have hn : 1 ≤ (n:ℝ) := by linarith only [G.order]
  have ht := test_stars B hn G.size (by decide : 1 ≤ 3) (space s G)
    G.cardV G.degree (fun i => by rw [hb.sums]; exact sub_le_self _ s.next.le) s.next.le
  have hu' := test_control G hc s.rank ha hB s.next.le hp hu hy hb.zero
  have ht' := (hu'.add ht G.order G.size).join hq G.order G.size
  obtain ⟨T,Z,hT,hZ,hz,⟨⟨D,ha',hd⟩,hl⟩,hQ⟩ := he _ _ _ H B _ G hi hc hB ht'
  obtain ⟨f,P,hf⟩ := colour hT (fun e he => hb.support _ _ (hZ e he).1) ha (bounds s G hb hl)
  exact ⟨T,Z,f,P,D,hT,hz,hf,ha',hd,hQ⟩

/-- All size thresholds are independent of the multiplicity. -/
theorem threshold (hr : 1 ≤ r) (hs : 0 < σ) (hs' : σ ≤ 1) (he : 0 < ε)
    (hu : 2*ε ≤ σ) (ha : 0 < η) :
    ∃ d k : ℝ, ∀ n : ℕ, k ≤ n → Settings r σ ε η d n ∧ ∀ N : ℝ,
      Engine n N r σ d 7 ∧
      ∀ (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
        (H : I → Finset (Fin n)) (L : I → Finset C) (W : I → C → ℝ)
        (A : Fin n → Fin n → C → ℝ) (m : Fin n → ℝ),
        Geometry H r n N → Chart A m → Surviving H L W N σ ε →
        ∃ B U, Prepared H L W B U (Matrix.heavy A m n N) N σ ε := by
  obtain ⟨d,hd,hd',k,hk⟩ := settings hr hs he hu ha
  obtain ⟨a,ha⟩ := preparation hs hs' he hu
  obtain ⟨b,hb⟩ := execute (zero_le_one.trans hr) (by positivity : 0 ≤ 4/σ) hd hd' 7 6 (by decide)
  refine ⟨d,max k (max a b),?_⟩
  intro n hn
  simp only [max_le_iff] at hn
  exact ⟨hk n hn.1,fun N => ⟨hb n N hn.2.2,ha n N r hn.2.1⟩⟩

end
end ListEFL.Flow.Mend
end FlowMendRun

section FlowMendPairs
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

def PairCounts (H : I → Finset (Fin n)) (B : I → C → ℝ) (T : Finset (I × C))
    (w : X → Fin n) (F : X → Finset C) (N d : ℝ) :=
  ∀ i v, v ≠ w i → (∑ c ∈ F i, margin H B v c * margin H B (w i) c) ≤
    (((F i \ (taken H T v ∪ taken H T (w i))).card : ℝ)) + 64*d*N

theorem pair_count (ht : Repair.Matching (edge H) T) (v w : Fin n) (U : Finset C) :
    (∑ c ∈ U, free H (Series.coeff T) univ v c * free H (Series.coeff T) univ w c) =
      ((U \ (taken H T v ∪ taken H T w)).card : ℝ) := by
  have he : U \ (taken H T v ∪ taken H T w) =
      U.filter fun c => c ∉ taken H T v ∪ taken H T w := by ext; simp
  rw [he,← sum_boole]
  apply sum_congr rfl
  intro c _
  simp only [free_matching ht,mem_univ,true_and,mem_union,← taken_iff]
  by_cases h : c ∈ taken H T v <;> by_cases h' : c ∈ taken H T w <;> simp [h,h']

omit [DecidableEq X] in
theorem pair_task (G : Geometry H r n N) (B : I → C → ℝ)
    (hX : (Fintype.card X : ℝ) ≤ N^2) (w : X → Fin n) (F : X → Finset C)
    (hF : ∀ i, ((F i).card : ℝ) ≤ N) :
    Task H B n N d 3 (fun T _ => PairCounts H B T w F N d) := by
  let S := (univ : Finset (X × Fin n)).filter fun j => j.2 ≠ w j.1
  have hs : (S.card : ℝ) ≤ N^3 := by
    apply le_trans (Nat.cast_le.mpr (card_le_univ _))
    rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_fin,pow_succ]
    exact mul_le_mul hX G.size (Nat.cast_nonneg _) (sq_nonneg _)
  have ht := test_pairs (H := H) (d := d) (S := S) B
    (by linarith only [G.order]) G.size (by decide : 1 ≤ 3) hs Prod.snd
    (fun j => w j.1) (fun _ h => (mem_filter.mp h).2)
    (fun _ => univ) (fun _ => univ) (fun j => F j.1)
    (fun _ _ => 1) (fun j _ => hF j.1) (by simp)
  apply ht.with_matching.map
  rintro T Z ⟨ht,_,he⟩ i v hv
  have hh := (abs_le.mp (he (i,v) (mem_filter.mpr ⟨mem_univ _,hv⟩))).1
  simp only [one_mul,pair_count ht,free_all] at hh
  unfold margin
  linarith only [hh]

end
end ListEFL.Flow.Mend
end FlowMendPairs

section FlowMendCover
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

variable {w₀ : X → Fin n}

omit [DecidableEq X] [Fintype X] in
theorem PairCounts.lower (ht : PairCounts H B T w₀ F N d)
    (hx : 0 ≤ α) (hy : 0 ≤ β) (hv : v ≠ w₀ i₀) (ha : ∀ c, α ≤ margin H B v c)
    (hb : ∀ c, β ≤ margin H B (w₀ i₀) c) :
    ((F i₀).card : ℝ)*(α*β) ≤
      ((F i₀ \ (taken H T v ∪ taken H T (w₀ i₀))).card : ℝ) + 64*d*N := by
  apply le_trans _ (ht i₀ v hv)
  have hh := sum_le_sum (s := F i₀) fun c _ => mul_le_mul (ha c) (hb c) hy (hx.trans (ha c))
  rwa [sum_const,nsmul_eq_mul] at hh

def updated (O : Fin n → Finset C) (H : I → Finset (Fin n)) (T : Finset (I × C))
    (P : Fin n → Finset C) (v : Fin n) := O v ∪ (taken H T v ∪ P v)

theorem pair_cover (O P : Fin n → Finset C) (F : Finset C) (v w : Fin n) :
    F \ (taken H T v ∪ taken H T w) ⊆
      F \ (updated O H T P v ∪ updated O H T P w) ∪ ((O v ∪ P v) ∪ (O w ∪ P w)) := by
  intro c hc
  simp only [mem_sdiff,mem_union,updated] at *
  tauto

omit [Fintype C] [DecidableEq C] in
theorem charge {D : Type} [DecidableEq D] {A B C : Finset D} (h : A ⊆ B ∪ C) :
    (A.card : ℝ) ≤ B.card + (C.card : ℝ) := by
  exact_mod_cast (card_le_card h).trans (card_union_le _ _)

omit [DecidableEq X] [Fintype X] in
theorem PairCounts.surviving (ht : PairCounts H B T w₀ F N d)
    (hx : 0 ≤ α) (hy : 0 ≤ β) (hv : v ≠ w₀ i₀) (ha : ∀ c, α ≤ margin H B v c)
    (hb : ∀ c, β ≤ margin H B (w₀ i₀) c) (hd : 64*d*N ≤ N/100)
    (hc : ∀ v, ((O v).card : ℝ) + (P v).card ≤ N/100) :
    ((F i₀).card : ℝ)*(α*β) ≤
      ((F i₀ \ (updated O H T P v ∪ updated O H T P (w₀ i₀))).card : ℝ) + 3*N/100 := by
  have he : ∀ v, ((O v ∪ P v).card : ℝ) ≤ N/100 := fun v =>
    (charge (Subset.rfl : O v ∪ P v ⊆ _)).trans (hc v)
  have hu := charge (Subset.rfl : (O v ∪ P v) ∪ (O (w₀ i₀) ∪ P (w₀ i₀)) ⊆ _)
  linarith only [hu,he v,he (w₀ i₀),hd,ht.lower hx hy hv ha hb,
    charge (pair_cover (H := H) (T := T) O P (F i₀) v (w₀ i₀))]

end
end ListEFL.Flow.Mend
end FlowMendCover

section FlowMendStock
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

def stock (a : Ends D) (R : X → Finset C) (ref : Fin n → Finset C)
    (N : ℝ) (i : X) :=
  if N/3 < ((R i \ ref (a.left i)).card : ℝ) then R i \ ref (a.left i)
  else R i ∩ ref (a.left i)

omit [Fintype X] [DecidableEq X] [Fintype C] in
theorem stock_size (h : ∀ i, ((R i).card : ℝ) = N) (a : Ends D)
    (ref : Fin n → Finset C) (i : X) :
    ((stock a R ref N i).card : ℝ) ≤ N := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h i).le
  unfold stock
  split
  · exact sdiff_subset
  exact inter_subset_left

def leftOver (a : Ends D) (R : X → Finset C) (E : Fin n → Finset C) (i : X) :=
  R i \ (E (a.left i) ∪ E (a.right i))

structure Supply (a : Ends D) (R : X → Finset C) (ref E : Fin n → Finset C)
    (Y : Finset (Fin n)) (N : ℝ) : Prop where
  external : ∀ i, a.left i ∈ Y → N/3 < ((R i \ ref (a.left i)).card : ℝ) →
    N/12 ≤ ((leftOver a R E i \ ref (a.left i)).card : ℝ)
  common : ∀ i, a.left i ∈ Y → ((R i \ ref (a.left i)).card : ℝ) ≤ N/3 →
    ∀ z, z ≠ a.right i →
    N/20 ≤ (((leftOver a R E i ∩ ref (a.left i)) \ E z).card : ℝ)

variable (ht : PairCounts H B T a.right (stock a R ref N) N d)
    (hm : ∀ v c, 2/5 ≤ margin H B v c)
    (hy : ∀ v ∈ Y, ∀ c, 9/10 ≤ margin H B v c)
    (hd : 64*d*N ≤ N/100) (hc : ∀ v, ((O v).card : ℝ) + (P v).card ≤ N/100)

include ht hm hy hd hc in
omit [Fintype X] [DecidableEq X] in
theorem external (i : X) (hi : a.left i ∈ Y)
    (he : N/3 < ((R i \ ref (a.left i)).card : ℝ)) :
    N/12 ≤ ((leftOver a R (updated O H T P) i \ ref (a.left i)).card : ℝ) := by
  have hh := ht.surviving (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (0:ℝ) ≤ 2/5)
    (a.diff i) (hy _ hi) (hm _) hd hc
  rw [stock,ite_eq_left he] at hh
  have heq : leftOver a R (updated O H T P) i \ ref (a.left i) =
      (R i \ ref (a.left i)) \ (updated O H T P (a.left i) ∪ updated O H T P (a.right i)) := by
    ext c; simp only [leftOver,mem_sdiff]; tauto
  rw [heq]
  linarith only [hh,he,Nat.cast_nonneg (α := ℝ) (R i \ ref (a.left i)).card]

include ht hm hy hd hc in
omit [Fintype X] [DecidableEq X] in
theorem supply (hR : ∀ i, ((R i).card : ℝ) = N)
    (hY : ∀ v ∈ Y, ((updated O H T P v).card : ℝ) ≤ N/100) :
    Supply a R ref (updated O H T P) Y N := by
  refine ⟨external ht hm hy hd hc,?_⟩
  intro i hi he z hz
  have hh := ht.surviving (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num : (0:ℝ) ≤ 2/5)
    hz (hm _) (hm _) hd hc
  rw [stock,ite_eq_right (not_lt.mpr he)] at hh
  let E := updated O H T P
  have hcov : (R i ∩ ref (a.left i)) \ (E z ∪ E (a.right i)) ⊆
      (leftOver a R E i ∩ ref (a.left i)) \ E z ∪ E (a.left i) := by
    intro c
    simp only [leftOver,mem_inter,mem_sdiff,mem_union]
    tauto
  have hs := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_inter (R i) (ref (a.left i)))
  rw [Nat.cast_add,hR] at hs
  have hb := charge hcov
  unfold E at hb
  linarith only [hh,hb,hs,he,hY _ hi,Nat.cast_nonneg (α := ℝ) (R i \ ref (a.left i)).card]

end
end ListEFL.Flow.Mend
end FlowMendStock
