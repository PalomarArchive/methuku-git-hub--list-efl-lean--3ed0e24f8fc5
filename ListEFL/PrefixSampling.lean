module

public import ListEFL.PrefixAssignments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section PrefixSample
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}

def first : ℝ := 1/1000000000000
def second : ℝ := 1/100000000000000000000000
def win : ℝ := 1/100000000000000000000
def error : ℝ := 1/100000000000000000000000000000000000000000000000
def slackSize : ℝ := 1/100000000000000000000000000000000000000000000000000

def Sample (N p b : ℝ) (I : Type) [DecidableEq I] :=
  ∀ (Y : Type) [Fintype Y], (Fintype.card Y:ℝ) ≤ N^5 →
    ∀ (U : Finset I) (F : Y → Finset I),
    (∀ y, F y ⊆ U) → (∀ y, ((F y).card:ℝ) ≤ 2*N) →
    ∃ S ⊆ U, ∀ y, |((S ∩ F y).card:ℝ) - p*(F y).card| ≤ b*N

theorem sampling {p b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ n₀ : ℝ, ∀ N : ℝ, n₀ ≤ N → ∀ (I : Type) [Fintype I] [DecidableEq I], Sample N p b I := by
  obtain ⟨k,hk⟩ := Flow.Bernoulli.reserve (show (0:ℝ) < 1 by norm_num)
    (show 0 < b/4 by positivity) (by linarith only [hb']) hp hp' 5
  refine ⟨max 1 k,?_⟩
  intro N hn I _ _ Y _ hy U F hf hc
  have hN := zero_lt_one.trans_le (max_le_iff.mp hn).1
  let g (y : Y) (i : I) : ℝ := if i ∈ F y then 1/(2*N) else 0
  have he (y : Y) (S : Finset I) : ∑ i ∈ S, g y i = ((S ∩ F y).card:ℝ)/(2*N) := by
    unfold g
    rw [sum_ite_mem,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  have ha (y : Y) : ∑ i, g y i ≤ 1 := by
    rw [he,univ_inter,div_le_iff₀ (by positivity),one_mul]
    exact hc y
  have hl (y : Y) (i : I) : g y i ≤ 1/N := by
    unfold g
    split
    · exact one_div_le_one_div_of_le hN (by linarith only [hN])
    exact by positivity
  obtain ⟨S,hs⟩ := hk N (max_le_iff.mp hn).2 Y I g hy
    (by intro y i; unfold g; split <;> positivity) hl ha
  refine ⟨S ∩ U,inter_subset_right,?_⟩
  intro y
  have hh := hs y
  rw [he,he,univ_inter,← mul_div_assoc,← sub_div] at hh
  rw [inter_assoc,inter_eq_right.mpr (hf y)]
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*N),div_le_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem row_square (P : Instance n t) (ht : 1 ≤ t) :
    (Fintype.card P.Row:ℝ) ≤ (↑(t*n:ℕ):ℝ)^2 := by
  apply (Flow.Division.row_bound P).trans
  rw [sq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_mul_of_pos_left n ht)) (Nat.cast_nonneg _)

theorem pair_tests (P : Instance n t) (ht : 1 ≤ t) (hn : 2 ≤ n) :
    (Fintype.card (P.Row × P.Row):ℝ) ≤ (↑(t*n:ℕ):ℝ)^4 ∧
    (Fintype.card (P.Row × Bool):ℝ) ≤ (↑(t*n:ℕ):ℝ)^5 := by
  have h₁ : (2:ℝ) ≤ (↑(t*n:ℕ):ℝ) := by exact_mod_cast hn.trans (Nat.le_mul_of_pos_left n ht)
  have h₂ : 1 ≤ (↑(t*n:ℕ):ℝ) := by linarith only [h₁]
  constructor
  · rw [Fintype.card_prod,Nat.cast_mul,← sq]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (row_square P ht) 2).trans_eq (by ring)
  rw [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  apply le_trans _ (pow_le_pow_right₀ h₂ (by decide : 3 ≤ 5))
  rw [pow_succ]
  exact mul_le_mul (row_square P ht) h₁ (by norm_num) (sq_nonneg _)

end
end ListEFL.Prefix
end PrefixSample

section PrefixFirst
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}

def portion (P : Instance n t) (J : Finset P.Row) (p : P.Row × P.Row) :=
  if p.1 ∈ J then
    if p.1 = p.2 then around P J p.1 else around P J p.1 \ around P J p.2
  else ∅

structure FirstGroup (P : Instance n t) (J X : Finset P.Row) : Prop where
  inside : X ⊆ J
  small : ∀ i ∈ J, ((around P X i).card:ℝ) ≤ 3*first*(↑(t*n:ℕ):ℝ)
  many : ∀ i ∈ J, ∀ j ∈ good P J i,
    50*win*(↑(t*n:ℕ):ℝ) ≤ ((X ∩ (around P J i \ around P J j)).card:ℝ)

theorem around_sub (P : Instance n t) (U : Finset P.Row) (i : P.Row) : around P U i ⊆ U :=
  filter_subset _ _

theorem around_inter (hu : U ⊆ J) (i : P.Row) : U ∩ around P J i = around P U i := by
  ext l
  simp only [around,mem_inter,mem_filter]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu h.1,h.2⟩⟩

theorem Loose.max (h : Loose P J slackSize) (hi : i ∈ J) :
    ((around P J i).card:ℝ) ≤ 2*(↑(t*n:ℕ):ℝ) := by
  apply le_trans (h.upper i hi)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold slackSize; norm_num

theorem first_group (h : Loose P J slackSize) (ht : 1 ≤ t) (hn : 2 ≤ n)
    (hs : Sample (↑(t*n:ℕ):ℝ) first win P.Row) : ∃ X, FirstGroup P J X := by
  have hN : 0 < (↑(t*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ht (show 0 < n by omega)
  have h₁ : (Fintype.card (P.Row × P.Row):ℝ) ≤ (↑(t*n:ℕ):ℝ)^5 :=
    (pair_tests P ht hn).1.trans (pow_le_pow_right₀
      (by exact_mod_cast Nat.mul_pos ht (show 0 < n by omega) : 1 ≤ (↑(t*n:ℕ):ℝ)) (by decide))
  have he (p : P.Row × P.Row) : portion P J p ⊆ J ∧ ((portion P J p).card:ℝ) ≤ 2*(↑(t*n:ℕ):ℝ) := by
    unfold portion
    split
    next hi =>
      have ha : (if p.1 = p.2 then around P J p.1 else around P J p.1 \ around P J p.2) ⊆
          around P J p.1 := by split; exact Subset.rfl; exact sdiff_subset
      exact ⟨ha.trans (around_sub _ _ _),(Nat.cast_le.mpr (card_le_card ha)).trans (h.max hi)⟩
    simp; positivity
  obtain ⟨X,hx,hh⟩ := hs _ h₁ J (portion P J) (fun p => (he p).1) (fun p => (he p).2)
  refine ⟨X,hx,?_,?_⟩
  · intro i hi
    have ha := (abs_le.mp (hh (i,i))).2
    simp only [portion,hi,ite_true,around_inter hx] at ha
    unfold first win at *
    linarith only [ha,h.max hi,hN]
  intro i hi j hj
  have ha := (abs_le.mp (hh (i,j))).1
  have hb := (mem_filter.mp hj).2
  have he : i ≠ j := by
    rintro rfl
    simp at hb
    rw [Nat.cast_mul] at hN
    linarith only [hb,hN]
  simp only [portion,hi,ite_true,he,ite_false] at ha
  unfold first win at *
  linarith only [ha,hb,hN]

end
end ListEFL.Prefix
end PrefixFirst

section PrefixSecond
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}

def dense (P : Instance n t) (J : Finset P.Row) (i : P.Row) :=
  (1-3*slackSize)*(↑(t*n:ℕ):ℝ) ≤ ((around P J i).card:ℝ)

def focus (P : Instance n t) (J X : Finset P.Row) (p : P.Row × Bool) :=
  if p.1 ∈ J then
    (if p.2 then good P J p.1 else around P J p.1) \ X
  else ∅

structure SecondGroup (P : Instance n t) (J X Y : Finset P.Row) : Prop where
  inside : Y ⊆ J \ X
  small : ∀ i ∈ J, ((around P Y i).card:ℝ) ≤ 3*second*(↑(t*n:ℕ):ℝ)
  many : ∀ i ∈ J, dense P J i → second/4*(↑(t*n:ℕ):ℝ) ≤ ((Y ∩ good P J i).card:ℝ)

theorem good_sub (P : Instance n t) (J : Finset P.Row) (i : P.Row) :
    good P J i ⊆ around P J i := filter_subset _ _

theorem SecondGroup.disjoint (h : SecondGroup P J X Y) : Disjoint X Y :=
  disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (h.inside hj)).2 hi


theorem second_group (h : Loose P J slackSize) (ht : 1 ≤ t) (hn : 2 ≤ n)
    (hx : FirstGroup P J X) (hs : Sample (↑(t*n:ℕ):ℝ) second error P.Row) :
    ∃ Y, SecondGroup P J X Y := by
  have hN : 0 < (↑(t*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ht (show 0 < n by omega)
  have he (p : P.Row × Bool) : focus P J X p ⊆ J \ X ∧ ((focus P J X p).card:ℝ) ≤ 2*(↑(t*n:ℕ):ℝ) := by
    unfold focus
    split
    next hi =>
      have ha : (if p.2 then good P J p.1 else around P J p.1) ⊆ around P J p.1 := by
        split; exact good_sub _ _ _; exact Subset.rfl
      exact ⟨sdiff_subset_sdiff (ha.trans (around_sub _ _ _)) Subset.rfl,
        (Nat.cast_le.mpr (card_le_card (sdiff_subset.trans ha))).trans (h.max hi)⟩
    simp; positivity
  obtain ⟨Y,hy,hh⟩ := hs _ (pair_tests P ht hn).2 (J \ X) (focus P J X)
    (fun p => (he p).1) (fun p => (he p).2)
  have hy₀ := hy.trans sdiff_subset
  have hz (U : Finset P.Row) : Y ∩ (U \ X) = Y ∩ U := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun hi => ⟨hi.1,hi.2.1⟩,fun hi => ⟨hi.1,hi.2,(mem_sdiff.mp (hy hi.1)).2⟩⟩
  refine ⟨Y,hy,?_,?_⟩
  · intro i hi
    have ha := (abs_le.mp (hh (i,false))).2
    have hb := (he (i,false)).2
    simp only [focus,hi,ite_true,Bool.false_eq_true,ite_false,hz,around_inter hy₀] at ha hb
    unfold second error at *
    linarith only [ha,hb,hN]
  intro i hi hd
  have ha := (abs_le.mp (hh (i,true))).1
  simp only [focus,hi,ite_true,hz] at ha
  have hb : ((good P J i).card:ℝ) ≤ ((good P J i \ X).card:ℝ)+(around P X i).card := by
    have h₁ : good P J i ∩ X ⊆ around P X i := by
      rw [← around_inter hx.inside,inter_comm]
      exact inter_subset_inter (Subset.refl _) (good_sub P J i)
    exact_mod_cast (card_sdiff_add_card_inter (good P J i) X).symm.le.trans
      (Nat.add_le_add_left (card_le_card h₁) _)
  have hc := h.supply i hi hd
  have h₁ := hx.small i hi
  unfold second error first at *
  linarith only [ha,hb,hc,h₁,hN]

end
end ListEFL.Prefix
end PrefixSecond

section PrefixRisk
namespace ListEFL.Prefix
open Finset
noncomputable section
open Classical
variable {C I : Type} [DecidableEq C] [DecidableEq I]
    {U V T : Finset I} {A B H W : Finset C} {i : I} {c : C}

theorem risk (A B H : Finset C) (c : C) (a b : Prop) [Decidable a] [Decidable b] :
    let W := A \ (B ∪ H)
    let W' := (if a then insert c A else A) \ ((if b then insert c B else B) ∪ H)
    let change : ℝ := (if a ∧ ¬b then 1 else 0) - ((W'.card:ℝ)-W.card)
    0 ≤ change ∧ change ≤ if c ∈ A ∪ B ∪ H then 1 else 0 := by
  intro W W' change
  by_cases hb : b
  · have he : W' = W.erase c := by
      ext x
      unfold W W'
      split <;> simp <;> tauto
    have ht : ¬ (a ∧ ¬ b) := by tauto
    unfold change
    rw [he,ite_eq_right ht]
    by_cases hc : c ∈ W
    · have hh := congrArg (fun x : ℕ => (x:ℝ)) (card_erase_add_one hc)
      rw [Nat.cast_add,Nat.cast_one] at hh
      rw [ite_eq_left (mem_union_left _ (mem_union_left _ (mem_sdiff.mp hc).1))]
      constructor <;> linarith only [hh]
    rw [erase_eq_of_notMem hc,sub_self,sub_zero]
    split <;> norm_num
  by_cases ha : a
  · have ht : a ∧ ¬b := ⟨ha,hb⟩
    have he : W' = if c ∈ A ∪ B ∪ H then W else insert c W := by
      ext x
      unfold W W'
      rw [ite_eq_left ha,ite_eq_right hb]
      split <;> simp only [mem_sdiff,mem_insert,mem_union] at * <;> grind
    unfold change
    rw [he,ite_eq_left ht]
    split
    · norm_num
    next hc =>
      have hc' : c ∉ W := fun h => hc (mem_union_left _ (mem_union_left _ (mem_sdiff.mp h).1))
      rw [card_insert_of_notMem hc',Nat.cast_add,Nat.cast_one]
      constructor <;> linarith
  have he : W' = W := by unfold W' W; rw [ite_eq_right ha,ite_eq_right hb]
  unfold change
  rw [he,ite_eq_right (by tauto : ¬(a ∧ ¬b)),sub_self,sub_zero]
  split <;> norm_num

theorem tick_change (hi : i ∈ U) (T : Finset I) :
    ((U ∩ T).card:ℝ) - (U.erase i ∩ T).card = if i ∈ T then (1:ℝ) else 0 := by
  have he : U.erase i ∩ T = (U ∩ T).erase i := by ext; simp
  rw [he]
  split
  next h =>
    have hg := congrArg (fun x : ℕ => (x:ℝ)) (card_erase_add_one (mem_inter.mpr ⟨hi,h⟩))
    rw [Nat.cast_add,Nat.cast_one] at hg
    linarith only [hg]
  next h => rw [erase_eq_of_notMem (fun ha => h (mem_inter.mp ha).2),sub_self]

end
end ListEFL.Prefix
end PrefixRisk

section PrefixFresh
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}

def discard (P : Instance n t) (i j : P.Row) :=
  if ((P.lists i \ P.lists j).card:ℝ) ≤ 16*first*(↑(t*n:ℕ):ℝ) then P.lists i \ P.lists j else ∅

def fresh (P : Instance n t) (i j : P.Row) (U : Finset P.Row) (f : P.Row → P.Colour) :=
  used P U f i \ (used P U f j ∪ discard P i j)

def risky (P : Instance n t) (i j : P.Row) (U : Finset P.Row) (f : P.Row → P.Colour) :=
  used P U f i ∪ used P U f j ∪ discard P i j

def active (P : Instance n t) (J : Finset P.Row) (e : ↥J × ↥J) :=
  around P J e.1.val ∪ around P J e.2.val

def losses (P : Instance n t) (J : Finset P.Row) (e : ↥J × ↥J) (U : Finset P.Row)
    (f : P.Row → P.Colour) :=
  ((U ∩ (around P J e.1.val \ around P J e.2.val)).card:ℝ) -
    (fresh P e.1.val e.2.val U f).card - 100*first*ticks (active P J) e U

theorem real_union {I : Type} [DecidableEq I] (S T : Finset I) :
    ((S ∪ T).card:ℝ) ≤ (S.card:ℝ)+T.card := by exact_mod_cast card_union_le S T

theorem discard_size (P : Instance n t) (i j : P.Row) :
    ((discard P i j).card:ℝ) ≤ 16*first*(↑(t*n:ℕ):ℝ) := by
  unfold discard
  split
  · assumption
  rw [card_empty,Nat.cast_zero]
  unfold first; positivity

theorem FirstGroup.used (hx : FirstGroup P J X) (hu : U ⊆ X) (hi : i ∈ J)
    (f : P.Row → P.Colour) : ((Prefix.used P U f i).card:ℝ) ≤ 3*first*(↑(t*n:ℕ):ℝ) :=
  (Nat.cast_le.mpr (card_image_le.trans (card_le_card (around_mono hu i)))).trans (hx.small i hi)

theorem FirstGroup.risky (hx : FirstGroup P J X) (hu : U ⊆ X) (hi : i ∈ J) (hj : j ∈ J)
    (f : P.Row → P.Colour) : ((Prefix.risky P i j U f).card:ℝ) ≤ 22*first*(↑(t*n:ℕ):ℝ) := by
  unfold Prefix.risky
  apply le_trans (real_union _ _)
  linarith only [real_union (Prefix.used P U f i) (Prefix.used P U f j),hx.used hu hi f,
    hx.used hu hj f,discard_size P i j]

theorem FirstGroup.ticks (hx : FirstGroup P J X) (e : ↥J × ↥J) :
    Prefix.ticks (active P J) e X ≤ 6*first*(↑(t*n:ℕ):ℝ) := by
  rw [Prefix.ticks,active,inter_union_distrib_left,around_inter hx.inside,around_inter hx.inside]
  apply le_trans (real_union _ _)
  linarith only [hx.small _ e.1.property,hx.small _ e.2.property]

theorem first_change (hU : U ⊆ J) (hl : l ∈ U) (e : ↥J × ↥J) (f : P.Row → P.Colour)
    (c : P.Colour) (ha : l ∈ active P J e) :
    let z := losses P J e U (Function.update f l c)-losses P J e (U.erase l) f;
    -(100*first) ≤ z ∧ z ≤
      (if c ∈ risky P e.1.val e.2.val (U.erase l) f then 1 else 0)-100*first := by
  intro z
  have ht := tick_change hl (around P J e.1.val \ around P J e.2.val)
  simp only [around,mem_sdiff,mem_filter,hU hl,true_and] at ht
  have hh := risk (used P (U.erase l) f e.1.val) (used P (U.erase l) f e.2.val)
    (discard P e.1.val e.2.val) c (hit P.edges e.1.val l) (hit P.edges e.2.val l)
  dsimp only at hh
  unfold z losses fresh risky
  rw [used_step hl,used_step hl,ticks_step hl,ite_eq_left ha]
  unfold around
  constructor <;> linarith only [ht,hh.1,hh.2]

end
end ListEFL.Prefix
end PrefixFresh

section PrefixLosses
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}

theorem inactive (hU : U ⊆ J) (hl : l ∈ U) (e : ↥J × ↥J) (f : P.Row → P.Colour)
    (c : P.Colour) (ha : l ∉ active P J e) :
    losses P J e U (Function.update f l c) ≤ losses P J e (U.erase l) f := by
  have h₀ : l ∉ around P J e.1.val := fun he => ha (mem_union_left _ he)
  have h₁ : ¬ hit P.edges e.1.val l := fun h => h₀ (mem_filter.mpr ⟨hU hl,h⟩)
  have h₂ : ¬ hit P.edges e.2.val l := fun h => ha (mem_union_right _ (mem_filter.mpr ⟨hU hl,h⟩))
  have h₃ : l ∉ around P J e.1.val \ around P J e.2.val := fun h => h₀ (mem_sdiff.mp h).1
  have ht := tick_change hl (around P J e.1.val \ around P J e.2.val)
  rw [ite_eq_right h₃,sub_eq_zero] at ht
  unfold losses fresh
  rw [used_step hl,used_step hl,ticks_step hl,ite_eq_right ha,ite_eq_right h₁,ite_eq_right h₂,
    add_zero,ht]

theorem loss_drift (hx : FirstGroup P J X) (hU : U ⊆ X) (hl : l ∈ U) (f : P.Row → P.Colour)
    (ht : 1/4*(↑(t*n:ℕ):ℝ) ≤ T.card) :
    Drift (losses P J) (active P J) U l f T := by
  intro e
  have h := hU.trans hx.inside
  split
  next ha =>
    have he := fun c => first_change h hl e f c ha
    constructor
    · intro c _
      have hh := he c
      dsimp only at hh
      rw [abs_le]
      split at hh <;> unfold first at hh <;> constructor <;> linarith only [hh.1,hh.2]
    apply le_trans (sum_le_sum fun c (_ : c ∈ T) => (he c).2)
    rw [sum_sub_distrib,sum_ite_mem,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
    apply sub_nonpos.mpr
    apply le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right))
    apply le_trans (hx.risky ((erase_subset l U).trans hU) e.1.property e.2.property f)
    unfold first
    linarith only [ht,Nat.cast_nonneg (α := ℝ) (t*n)]
  next ha => exact fun c _ => inactive h hl e f c ha

structure Lists (P : Instance n t) (J : Finset P.Row) (D : P.Row → Finset P.Colour) : Prop where
  sub : ∀ i ∈ J, D i ⊆ P.lists i
  size : ∀ i ∈ J, (1-slackSize)*(↑(t*n:ℕ):ℝ) ≤ ((D i).card:ℝ)

theorem FirstGroup.ready (hx : FirstGroup P J X) (hd : Lists P J D) : Ready P D X (1/4) := by
  apply ready_of_bound
  intro i hi
  have hs := hd.size i (hx.inside hi)
  have ht := hx.small _ (hx.inside hi)
  unfold slackSize first at *
  linarith only [hs,ht,Nat.cast_nonneg (α := ℝ) (t*n)]

end
end ListEFL.Prefix
end PrefixLosses

section PrefixDistinctNames
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}
variable (h : Budget P J A δ ζ q ε r) (hx : FirstGroup P J X)
    (hy : SecondGroup P J X Y) (hd : Lists P J D)
    (hr : 0 ≤ r) (hq : q ≤ 1/4)

def DistinctNames (P : Instance n t) (J X : Finset P.Row) (f : P.Row → P.Colour) :=
  ∀ i ∈ J, ∀ j ∈ good P J i, 40*win*(↑(t*n:ℕ):ℝ) ≤ ((fresh P i j X f).card:ℝ)

include hx in
theorem supply_names (he : ∀ e, losses P J e X f ≤ win*(↑(t*n:ℕ):ℝ)) : DistinctNames P J X f := by
  intro i hi j hj
  have hj' := around_sub P J i (good_sub P J i hj)
  let e : ↥J × ↥J := (⟨i,hi⟩,⟨j,hj'⟩)
  have hh := he e
  change ((X ∩ (around P J i \ around P J j)).card:ℝ) -
    (fresh P i j X f).card - 100*first*ticks (active P J) e X ≤ win*(↑(t*n:ℕ):ℝ) at hh
  have ha := hx.ticks e
  have hb := hx.many i hi j hj
  unfold first win at *
  linarith only [ha,hb,hh,Nat.cast_nonneg (α := ℝ) (t*n)]

include h hx hd hr hq in
theorem first_choices (hn : 2 ≤ n) (ht : Trackable (↑(t*n:ℕ):ℝ) win) :
    ∃ f, Painted P X D A δ (2*ζ) (2*ε) f ∧ DistinctNames P J X f := by
  have h₀ := (h.restrict hx.inside).widen hr hq
  have hi : (Fintype.card (↥J × ↥J):ℝ) ≤ (↑(t*n:ℕ):ℝ)^4 := by
    apply le_trans _ (pair_tests P h.copies hn).1
    rw [Fintype.card_prod,Fintype.card_prod]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (Fintype.card_le_of_injective Subtype.val
      Subtype.val_injective) (Fintype.card_le_of_injective Subtype.val Subtype.val_injective))
  have hb (e : ↥J × ↥J) : ticks (active P J) e X ≤ 4*(↑(t*n:ℕ):ℝ) := by
    apply le_trans (hx.ticks e)
    unfold first
    linarith only [h.basic.2.2.2.2]
  have he (f : P.Row → P.Colour) (e : ↥J × ↥J) : losses P J e ∅ f ≤ 0 := by
    simp [losses,ticks]
  obtain ⟨f,hf,hc,hg⟩ := h₀.track (hx.ready hd) ht hi hb he
    (fun _ hu _ hl f _ _ ha _ => loss_drift hx hu hl f ha)
  exact ⟨f,⟨hf,hc⟩,supply_names hx hg⟩

end
end ListEFL.Prefix
end PrefixDistinctNames

section PrefixBonus
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}
variable (h : Budget P J A δ ζ q ε r) (hx : FirstGroup P J X)
    (hy : SecondGroup P J X Y) (hd : Lists P J D)
    (hr : 0 ≤ r) (hq : q ≤ 1/4)

def gain (P : Instance n t) (X : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :=
  ((around P X i).card:ℝ) - (used P X f i ∩ P.lists i).card

def bonus (P : Instance n t) (X : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :=
  (after P P.lists X f i)ᶜ

theorem outside_le (P : Instance n t) (X : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :
    ((used P X f i \ P.lists i).card:ℝ) ≤ gain P X f i := by
  rw [gain,le_sub_iff_add_le,← Nat.cast_add,card_sdiff_add_card_inter]
  exact Nat.cast_le.mpr card_image_le

theorem diff_equal (P : Instance n t) (i j : P.Row) :
    (P.lists i \ P.lists j).card = (P.lists j \ P.lists i).card := by
  have ha := card_sdiff_add_card_inter (P.lists i) (P.lists j)
  have hb := card_sdiff_add_card_inter (P.lists j) (P.lists i)
  rw [P.exactLists] at ha hb
  rw [inter_comm] at hb
  omega

theorem nested (P : Instance n t) (i j : P.Row) (X : Finset P.Row) (f : P.Row → P.Colour)
    (he : ((P.lists i \ P.lists j).card:ℝ) ≤ 16*first*(↑(t*n:ℕ):ℝ)) :
    fresh P i j X f ⊆ (after P P.lists X f j ∩ bonus P X f i) ∪ (used P X f i \ P.lists i) := by
  intro c hc
  rw [fresh,discard,ite_eq_left he] at hc
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hc
  by_cases hi : c ∈ P.lists i
  · have hj : c ∈ P.lists j := by
      by_contra h
      exact h₂ (mem_union_right _ (mem_sdiff.mpr ⟨hi,h⟩))
    exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr
      ⟨hj,fun h => h₂ (mem_union_left _ h)⟩,mem_compl.mpr fun h => (mem_sdiff.mp h).2 h₁⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨h₁,hi⟩)

include hx in
theorem bonus_size (he : DistinctNames P J X f) (hi : i ∈ J) (hj : j ∈ good P J i)
    (hg : gain P X f i ≤ win*(↑(t*n:ℕ):ℝ)) :
    30*win*(↑(t*n:ℕ):ℝ) ≤ ((after P P.lists X f j ∩ bonus P X f i).card:ℝ) := by
  have ht := Nat.cast_nonneg (α := ℝ) (t*n)
  by_cases ha : ((P.lists i \ P.lists j).card:ℝ) ≤ 16*first*(↑(t*n:ℕ):ℝ)
  · have hh := (he i hi j hj).trans ((Nat.cast_le.mpr
      (card_le_card (nested P i j X f ha))).trans (real_union _ _))
    have hl := (outside_le P X f i).trans hg
    unfold win at *
    linarith only [hh,hl,ht]
  have hs : P.lists j \ P.lists i ⊆ (after P P.lists X f j ∩ bonus P X f i) ∪ used P X f j := by
    intro c hc
    obtain ⟨hj,hi⟩ := mem_sdiff.mp hc
    by_cases h : c ∈ used P X f j
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hj,h⟩,
      mem_compl.mpr (fun he => hi (mem_sdiff.mp he).1)⟩)
  have hh := (Nat.cast_le (α := ℝ) |>.mpr (card_le_card hs)).trans (real_union _ _)
  rw [diff_equal] at ha
  have hl := hx.used (Subset.refl X) (around_sub _ _ _ (good_sub _ _ _ hj)) f
  unfold first win at *
  linarith only [hh,ha,ht,hl]

end
end ListEFL.Prefix
end PrefixBonus

section PrefixWins
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}
variable (h : Budget P J A δ ζ q ε r) (hx : FirstGroup P J X)
    (hy : SecondGroup P J X Y) (hd : Lists P J D)
    (hr : 0 ≤ r) (hq : q ≤ 1/4)
variable (hc : q ≤ slackSize) (hf : DistinctNames P J X f)

theorem Lists.missing (hh : Lists P J D) (hi : i ∈ J) :
    ((P.lists i \ D i).card:ℝ) ≤ slackSize*(↑(t*n:ℕ):ℝ) := by
  have ha := congrArg (fun a : ℕ => (a:ℝ)) (card_sdiff_add_card_eq_card (hh.sub i hi))
  rw [Nat.cast_add,P.exactLists] at ha
  linarith only [ha,hh.size i hi]

include hx hy hd in
theorem ready_second (f : P.Row → P.Colour) : Ready P (after P D X f) Y (1/4) := by
  apply ready_of_bound
  intro i hi
  have hj := (mem_sdiff.mp (hy.inside hi)).1
  have h₁ := hd.size i hj
  have h₂ := hx.small i hj
  have h₃ := hy.small i hj
  unfold first second slackSize at *
  linarith only [h₁,h₂,h₃,after_size P X D f i,Nat.cast_nonneg (α := ℝ) (t*n)]

theorem bonus_cover (P : Instance n t) (D : P.Row → Finset P.Colour) (i j : P.Row)
    (X U : Finset P.Row) (f g : P.Row → P.Colour) (δ ζ : ℝ) :
    after P P.lists X f j ∩ bonus P X f i ⊆
      (((options P (after P D X f) δ ζ U g j ∩ bonus P X f i) ∪ (P.lists j \ D j)) ∪
        used P U g j) ∪ full P δ ζ U g := by
  intro c hh
  simp only [options,after,mem_inter,mem_sdiff,mem_union] at *
  tauto

include h hx hy hd hc hf in
theorem bonus_left (hi : i ∈ J) (hj : j ∈ good P J i) (hg : gain P X f i ≤ win*(↑(t*n:ℕ):ℝ))
    (hu : U ⊆ Y) (g : P.Row → P.Colour) :
    win*(↑(t*n:ℕ):ℝ) ≤ ((options P (after P D X f) δ ζ U g j ∩ bonus P X f i).card:ℝ) := by
  have ha := (bonus_size hx hf hi hj hg).trans
    (Nat.cast_le.mpr (card_le_card (bonus_cover P D i j X U f g δ ζ)))
  have h₁ := ha.trans (real_union _ _)
  have h₂ := real_union ((options P (after P D X f) δ ζ U g j ∩ bonus P X f i) ∪
    (P.lists j \ D j)) (used P U g j)
  have h₃ := real_union (options P (after P D X f) δ ζ U g j ∩ bonus P X f i) (P.lists j \ D j)
  have hj' := around_sub _ _ _ (good_sub _ _ _ hj)
  have h₄ : ((used P U g j).card:ℝ) ≤ 3*second*(↑(t*n:ℕ):ℝ) :=
    (Nat.cast_le.mpr (card_image_le.trans (card_le_card (around_mono hu j)))).trans (hy.small j hj')
  have h₅ := h.full (hu.trans (hy.inside.trans sdiff_subset)) g
  have h₆ := hd.missing hj'
  have h₇ := mul_le_mul_of_nonneg_right hc h.basic.2.2.2.2.le
  unfold second win slackSize at *
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h.basic.2.2.2.2]

end
end ListEFL.Prefix
end PrefixWins

section PrefixTargets
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable (h : Budget P J A δ ζ q ε r)
    {X : Type} [Fintype X] {Z₀ : X → Finset P.Row}
    {p : X → Finset P.Row → (P.Row → P.Colour) → ℝ}
include h in
theorem Budget.track_options (hd : Ready P D J q)
    (ht : Trackable (↑(t*n:ℕ):ℝ) α) (hx : Fintype.card X ≤ (↑(t*n:ℕ):ℝ)^4)
    (hb : ∀ x, ticks Z₀ x J ≤ 4*(↑(t*n:ℕ):ℝ))
    (he : ∀ f x, p x ∅ f ≤ 0)
    (hs : ∀ U ⊆ J, ∀ i ∈ U, ∀ f, Run P D δ (2*ζ) (U.erase i) f →
      Drift p Z₀ U i f (options P D δ ζ (U.erase i) f i)) :
    ∃ f, Run P D δ (2*ζ) J f ∧ (∀ x, cost (light P A δ) J f x ≤ 2*ε*n) ∧
      ∀ x, p x J f ≤ α*(↑(t*n:ℕ):ℝ) := by
  obtain ⟨L,Z,K,hr⟩ := h.scale
  obtain ⟨hq,_,hδ,hζ,hN⟩ := h.basic
  obtain ⟨c⟩ := instances_nonempty P h.order h.copies
  have hh := allowance_bound hr h.copies h.minimum h.costs (fun i _ => length_bounds P δ i)
  have hp : Feasible J (q*(↑(t*n:ℕ):ℝ)) (Run P D δ (2*ζ)) p Z₀ := by
    intro U hu hne
    obtain ⟨i,hi,hk⟩ := hd U hu hne
    refine ⟨i,hi,?_⟩
    intro f hf
    have ha := h.choices hu f hk
    exact ⟨_,ha,fun _ hc => hf.step hi hδ.le h.cap hc,hs U hu i hi f hf⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.order
  obtain ⟨f,hf,hc,hg⟩ := Prefix.track ht (hr.fees h.chart J) hn hN (mul_pos hq hN)
    (by simp) hr.tests hx hb hp ⟨fun _ => c,run_empty P D δ (by positivity) _,he _⟩
  exact ⟨f,hf,fun x => (hc x).trans (by linarith only [hh]),hg⟩


def goalRows (P : Instance n t) (J X : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :=
  if i ∈ J ∧ dense P J i ∧ gain P X f i ≤ win*(↑(t*n:ℕ):ℝ) then good P J i else ∅

def achievement (P : Instance n t) (X : Finset P.Row) (f : P.Row → P.Colour)
    (i : P.Row) (S : Finset P.Row) (g : P.Row → P.Colour) :=
  S.filter fun j => g j ∈ bonus P X f i

def miss (P : Instance n t) (J X : Finset P.Row) (f : P.Row → P.Colour)
    (i : P.Row) (U : Finset P.Row) (g : P.Row → P.Colour) :=
  win*ticks (goalRows P J X f) i U -
    (achievement P X f i (U ∩ goalRows P J X f i) g).card

theorem progress (hj : j ∈ U) (S : Finset P.Row) (X : Finset P.Row)
    (f g : P.Row → P.Colour) (i : P.Row) (c : P.Colour) :
    ((achievement P X f i (U ∩ S) (Function.update g j c)).card:ℝ) =
      ((achievement P X f i (U.erase j ∩ S) g).card:ℝ) +
        if j ∈ S ∧ c ∈ bonus P X f i then 1 else 0 := by
  have h₁ : ∀ l ∈ U.erase j ∩ S, Function.update g j c l = g l :=
    fun _ hl => Function.update_of_ne (mem_erase.mp (mem_inter.mp hl).1).1 _ _
  have h₂ : achievement P X f i (U.erase j ∩ S) (Function.update g j c) =
      achievement P X f i (U.erase j ∩ S) g :=
    filter_congr fun l hl => by rw [h₁ l hl]
  have h₃ : U ∩ S = if j ∈ S then insert j (U.erase j ∩ S) else U.erase j ∩ S := by
    split <;> ext <;> simp only [mem_inter,mem_insert,mem_erase] <;> grind
  rw [h₃]
  by_cases hh : j ∈ S
  · rw [ite_eq_left hh]
    unfold achievement at *
    rw [filter_insert,Function.update_self,h₂]
    have ha : j ∉ (U.erase j ∩ S).filter (fun l => g l ∈ bonus P X f i) := by simp
    split <;> simp_all only [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,true_and,
      and_false,ite_true,ite_false,add_zero]
  rw [ite_eq_right hh,h₂,ite_eq_right (by exact fun h => hh h.1),add_zero]

end
end ListEFL.Prefix
end PrefixTargets

section PrefixHit
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}
variable (h : Budget P J A δ ζ q ε r) (hx : FirstGroup P J X)
    (hy : SecondGroup P J X Y) (hd : Lists P J D)
    (hr : 0 ≤ r) (hq : q ≤ 1/4)
variable (hc : q ≤ slackSize) (hf : DistinctNames P J X f)

theorem goal_inside (P : Instance n t) (J X : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :
    goalRows P J X f i ⊆ around P J i := by
  unfold goalRows
  split
  · exact good_sub _ _ _
  exact empty_subset _

include h hx hy hd hc hf in
theorem hit_drift (hu : U ⊆ Y) (hj : j ∈ U) (g : P.Row → P.Colour) :
    Drift (miss P J X f) (goalRows P J X f) U j g
      (options P (after P D X f) δ ζ (U.erase j) g j) := by
  intro i
  let T := options P (after P D X f) δ ζ (U.erase j) g j
  split
  next ha =>
    have he (c : P.Colour) : miss P J X f i U (Function.update g j c) -
        miss P J X f i (U.erase j) g = win - if c ∈ bonus P X f i then 1 else 0 := by
      rw [miss,miss,progress hj,ticks_step hj]
      simp only [ha,true_and,ite_true]
      ring
    constructor
    · intro c _
      rw [he,abs_le]
      unfold win
      split <;> constructor <;> norm_num
    have hi : i ∈ J ∧ dense P J i ∧ gain P X f i ≤ win*(↑(t*n:ℕ):ℝ) := by
      by_contra hh
      rw [goalRows,ite_eq_right hh] at ha
      exact notMem_empty j ha
    rw [goalRows,ite_eq_left hi] at ha
    have hb : win*(↑(t*n:ℕ):ℝ) ≤ ((T ∩ bonus P X f i).card:ℝ) :=
      bonus_left h hx hy hd hc hf hi.1 ha hi.2.2 ((erase_subset j U).trans hu) g
    have ht : (T.card:ℝ) ≤ (↑(t*n:ℕ):ℝ) := by
      apply Nat.cast_le.mpr
      rw [← P.exactLists j]
      exact card_le_card (sdiff_subset.trans (sdiff_subset.trans (sdiff_subset.trans
        (hd.sub j (mem_sdiff.mp (hy.inside (hu hj))).1))))
    have ha' : T.filter (fun c => c ∈ bonus P X f i) = T ∩ bonus P X f i := by ext; simp
    simp_rw [he]
    rw [sum_sub_distrib,← sum_filter,ha',sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
      mul_one,sub_nonpos,mul_comm]
    exact (mul_le_mul_of_nonneg_left ht (show 0 ≤ win by unfold win; norm_num)).trans hb
  next ha =>
    intro c _
    rw [miss,miss,progress hj,ticks_step hj]
    simp [ha]

include h hx hy hd hr hq hc hf in
theorem second_choices (ht : Trackable (↑(t*n:ℕ):ℝ) error) :
    ∃ g, Painted P Y (after P D X f) A δ (2*ζ) (2*ε) g ∧
      ∀ i, miss P J X f i Y g ≤ error*(↑(t*n:ℕ):ℝ) := by
  have hu := hy.inside.trans sdiff_subset
  have h₀ := (h.restrict hu).widen hr hq
  have hi : (Fintype.card P.Row:ℝ) ≤ (↑(t*n:ℕ):ℝ)^4 :=
    (row_square P h.copies).trans (pow_le_pow_right₀
      (by exact_mod_cast Nat.mul_pos h.copies h.order) (by decide))
  have hb (i : P.Row) : ticks (goalRows P J X f) i Y ≤ 4*(↑(t*n:ℕ):ℝ) := by
    by_cases ha : i ∈ J
    · have he := inter_subset_inter (Subset.refl Y) (goal_inside P J X f i)
      rw [around_inter hu] at he
      apply (Nat.cast_le.mpr (card_le_card he)).trans
      apply (hy.small i ha).trans
      unfold second
      linarith only [h.basic.2.2.2.2]
    simp [goalRows,ha,ticks]
    positivity
  have he (g : P.Row → P.Colour) (i : P.Row) : miss P J X f i ∅ g ≤ 0 := by
    simp [miss,ticks,achievement]
  obtain ⟨g,hg,ha,hb'⟩ := h₀.track_options (ready_second hx hy hd f) ht hi hb he
    (fun _ hu' _ hj g _ => hit_drift h hx hy hd hc hf hu' hj g)
  exact ⟨g,⟨hg,ha⟩,hb'⟩

end
end ListEFL.Prefix
end PrefixHit

section PrefixGain
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}
variable (h : Budget P J A δ ζ q ε r) (hx : FirstGroup P J X)
    (hy : SecondGroup P J X Y) (hd : Lists P J D)
    (hr : 0 ≤ r) (hq : q ≤ 1/4)
variable (hc : q ≤ slackSize) (hf : DistinctNames P J X f)

theorem around_add (hu : Disjoint U V) (i : P.Row) :
    ((around P (U ∪ V) i).card:ℝ) = ((around P U i).card:ℝ) + (around P V i).card := by
  have ha : Disjoint (around P U i) (around P V i) :=
    hu.mono (around_sub _ _ _) (around_sub _ _ _)
  unfold around at *
  rw [filter_union,card_union_of_disjoint ha,Nat.cast_add]

theorem gain_nonneg (P : Instance n t) (X : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :
    0 ≤ gain P X f i := (Nat.cast_nonneg _).trans (outside_le P X f i)

theorem gain_join (i : P.Row) (f g : P.Row → P.Colour)
    (hu : Disjoint X Y) (hs : S ⊆ around P Y i) :
    gain P X f i + (achievement P X f i S g).card ≤
      gain P (X ∪ Y) (piece X f g) i := by
  let H := achievement P X f i S g
  have hh : H ⊆ around P Y i := (filter_subset _ _).trans hs
  have ha : used P (X ∪ Y) (piece X f g) i ∩ P.lists i ⊆
      (used P X f i ∩ P.lists i) ∪ ((around P Y i \ H).image g) := by
    rw [used_join hu]
    intro c hc
    obtain ⟨hc,hl⟩ := mem_inter.mp hc
    by_cases hy : c ∈ used P X f i
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,hl⟩)
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_union.mp hc).resolve_left hy)
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_sdiff.mpr ⟨hj,fun he =>
      (mem_compl.mp (mem_filter.mp he).2) (mem_sdiff.mpr ⟨hl,hy⟩)⟩,rfl⟩)
  have hb : ((used P (X ∪ Y) (piece X f g) i ∩ P.lists i).card:ℝ) ≤
      ((used P X f i ∩ P.lists i).card:ℝ) + (around P Y i \ H).card := by
    exact_mod_cast (card_le_card ha).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_image_le _))
  have ht := congrArg (fun a : ℕ => (a:ℝ)) (card_sdiff_add_card_eq_card hh)
  rw [Nat.cast_add] at ht
  rw [gain,gain,around_add hu]
  change _ + (H.card:ℝ) ≤ _
  linarith only [ht,hb]

include hy in
theorem saved (hg : ∀ i, miss P J X f i Y g ≤ error*(↑(t*n:ℕ):ℝ)) (hi : i ∈ J) (he : dense P J i) :
    10*slackSize*(↑(t*n:ℕ):ℝ) ≤ gain P (X ∪ Y) (piece X f g) i := by
  have hh := inter_subset_inter (Subset.refl Y) (goal_inside P J X f i)
  rw [around_inter (hy.inside.trans sdiff_subset)] at hh
  have h₁ := gain_join i f g hy.disjoint hh
  have h₂ := gain_nonneg P X f i
  have h₃ := Nat.cast_nonneg (α := ℝ) (t*n)
  by_cases hl : gain P X f i ≤ win*(↑(t*n:ℕ):ℝ)
  · have h₄ := hg i
    have h₅ := mul_le_mul_of_nonneg_left (hy.many i hi he)
      (show 0 ≤ win by unfold win; norm_num)
    have ha : goalRows P J X f i = good P J i := ite_eq_left ⟨hi,he,hl⟩
    rw [miss,ticks,ha] at h₄
    rw [ha] at h₁
    unfold error second win slackSize at *
    linarith only [h₁,h₂,h₃,h₄,h₅]
  have h₄ := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h₁
  unfold win slackSize at *
  linarith only [hl,h₃,h₄]

end
end ListEFL.Prefix
end PrefixGain

section PrefixLooseRun
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}
variable (h : Budget P J A δ ζ q ε r) (hx : FirstGroup P J X)
    (hy : SecondGroup P J X Y) (hd : Lists P J D)
    (hr : 0 ≤ r) (hq : q ≤ 1/4)
variable (hc : q ≤ slackSize) (hf : DistinctNames P J X f)

structure Samples (P : Instance n t) : Prop where
  order : 2 ≤ n
  one : Sample (↑(t*n:ℕ):ℝ) first win P.Row
  two : Sample (↑(t*n:ℕ):ℝ) second error P.Row
  three : Sample (↑(t*n:ℕ):ℝ) (slackSize/2) (slackSize/8) P.Colour
  names : Trackable (↑(t*n:ℕ):ℝ) win
  hits : Trackable (↑(t*n:ℕ):ℝ) error

include hd in
theorem loose_ready (hl : Loose P J slackSize) (hu : U ⊆ J) (hs : q ≤ slackSize/4)
    (hg : ∀ i ∈ J, dense P J i → 10*slackSize*(↑(t*n:ℕ):ℝ) ≤ gain P U f i) :
    Ready P (after P D U f) (J \ U) q := by
  apply ready_of_bound
  intro i hi
  have hj := (mem_sdiff.mp hi).1
  have ha := around_add (P := P) (show Disjoint U (J \ U) from
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁) i
  rw [union_sdiff_of_subset hu] at ha
  have hb : ((D i).card:ℝ) ≤ ((after P D U f i).card:ℝ) +
      (used P U f i ∩ P.lists i).card := by
    have he := card_sdiff_add_card_inter (D i) (used P U f i)
    rw [inter_comm] at he
    exact_mod_cast he.symm.le.trans (Nat.add_le_add_left (card_le_card
      (inter_subset_inter (Subset.refl _) (hd.sub i hj))) _)
  have hn := Nat.cast_nonneg (α := ℝ) (t*n)
  have ht := mul_le_mul_of_nonneg_right hs hn
  have hp := mul_nonneg (show 0 ≤ slackSize by unfold slackSize; norm_num) hn
  have h₁ := hd.size i hj
  by_cases he : dense P J i
  · have h₂ := hg i hj he
    rw [gain] at h₂
    linarith only [ha,hb,ht,hp,h₁,h₂,hl.upper _ hj]
  have h₂ := gain_nonneg P U f i
  rw [gain] at h₂
  unfold dense at he
  linarith only [ha,hb,ht,hp,h₁,h₂,he]

include h hd hr in
theorem loose_run (hl : Loose P J slackSize) (hs : q ≤ slackSize/4) (hs' : Samples P) :
    ∃ f, Painted P J D A δ (6*ζ) (6*ε) f := by
  have hq : q ≤ 1/4 := hs.trans (by unfold slackSize; norm_num)
  have hc : q ≤ slackSize := hs.trans (by unfold slackSize; norm_num)
  obtain ⟨X,hx⟩ := first_group hl h.copies hs'.order hs'.one
  obtain ⟨Y,hy⟩ := second_group hl h.copies hs'.order hx hs'.two
  obtain ⟨f,hf,hn⟩ := first_choices h hx hd hr hq hs'.order hs'.names
  obtain ⟨g,hg,hm⟩ := second_choices h hx hy hd hr hq hc hn hs'.hits
  have hu := union_subset hx.inside (hy.inside.trans sdiff_subset)
  have ha := loose_ready hd hl hu hs (fun _ hi => saved hy hm hi)
  obtain ⟨l,hl,hc⟩ := (h.restrict sdiff_subset).run ha
  have hb := (hf.join hg hy.disjoint).join ⟨hl,hc⟩
    (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  rw [union_sdiff_of_subset hu,show 2*ζ+2*ζ+2*ζ = 6*ζ by ring,
    show 2*ε+2*ε+2*ε = 6*ε by ring] at hb
  exact ⟨_,hb⟩

end
end ListEFL.Prefix
end PrefixLooseRun

section PrefixReserve
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}

theorem samples : ∃ M : ℝ, ∀ {n t : ℕ}, 2 ≤ n → M ≤ (↑(t*n:ℕ):ℝ) →
    ∀ P : Instance n t, Samples P := by
  obtain ⟨a,ha⟩ := sampling (show 0 ≤ first by unfold first; norm_num) (by unfold first; norm_num)
    (show 0 < win by unfold win; norm_num) (by unfold win; norm_num)
  obtain ⟨b,hb⟩ := sampling (show 0 ≤ second by unfold second; norm_num) (by unfold second; norm_num)
    (show 0 < error by unfold error; norm_num) (by unfold error; norm_num)
  obtain ⟨c,hc⟩ := sampling (show 0 ≤ slackSize/2 by unfold slackSize; norm_num)
    (by unfold slackSize; norm_num) (show 0 < slackSize/8 by unfold slackSize; norm_num)
    (by unfold slackSize; norm_num)
  obtain ⟨d,hd⟩ := trackable (show 0 < win by unfold win; norm_num) (by unfold win; norm_num)
  obtain ⟨e,he⟩ := trackable (show 0 < error by unfold error; norm_num) (by unfold error; norm_num)
  refine ⟨max a (max b (max c (max d e))),?_⟩
  intro n t hn hh P
  simp only [max_le_iff] at hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hh
  exact ⟨hn,ha _ h₁ _,hb _ h₂ _,hc _ h₃ _,hd _ h₄,he _ h₅⟩

theorem Samples.reserve (h : Samples P) (ht : 1 ≤ t) (J : Finset P.Row) :
    ∃ B : Finset P.Colour, Lists P J (fun i => P.lists i \ B) ∧
      ∀ i, slackSize/4*(↑(t*n:ℕ):ℝ) ≤ ((P.lists i ∩ B).card:ℝ) := by
  have hN : 1 ≤ (↑(t*n:ℕ):ℝ) := by
    exact_mod_cast Nat.mul_pos ht (show 0 < n by have := h.order; omega)
  have h₁ := (row_square P ht).trans (pow_le_pow_right₀ hN (by decide : 2 ≤ 5))
  obtain ⟨B,_,hb⟩ := h.three P.Row h₁ univ P.lists (fun _ => subset_univ _)
    (fun i => by rw [P.exactLists]; linarith only [hN])
  have he (i : P.Row) : |((P.lists i ∩ B).card:ℝ)-slackSize/2*(↑(t*n:ℕ):ℝ)| ≤ slackSize/8*(↑(t*n:ℕ):ℝ) :=
    by have h' := hb i; rw [P.exactLists,inter_comm] at h'; exact h'
  have hp := mul_nonneg (show 0 ≤ slackSize by unfold slackSize; norm_num) (Nat.cast_nonneg (α := ℝ) (t*n))
  refine ⟨B,⟨fun _ _ => sdiff_subset,?_⟩,fun i => ?_⟩
  · intro i _
    have ha := congrArg (fun a : ℕ => (a:ℝ)) (card_sdiff_add_card_inter (P.lists i) B)
    rw [Nat.cast_add,P.exactLists] at ha
    linarith only [ha,(abs_le.mp (he i)).2,hp]
  linarith only [(abs_le.mp (he i)).1,hp]

def prefixLimit : ℝ := slackSize^3/1000

theorem prefixLimit_pos : 0 < prefixLimit := by unfold prefixLimit slackSize; norm_num

theorem prefixLimit_small : prefixLimit ≤ slackSize/8 := by unfold prefixLimit slackSize; norm_num

theorem Packed.outer_peel (h : Packed P J m u) (hu : u ≤ prefixLimit) (hm : 1 ≤ u*(m-1)) :
    Peels P (outer P J m slackSize) ∅ (slackSize/8) := by
  have h₁ := hu.trans prefixLimit_small
  apply sparse_peel h.copies (fun i hi => h.low _ (mem_filter.mp hi).1) h.positive.le hm h₁
  have hd : 0 < slackSize := by unfold slackSize; norm_num
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.order
  have hN : 0 < (↑(t*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos h.copies h.order
  have he : 8*u < slackSize*(slackSize/8*(slackSize/8-u)-u) := by
    unfold prefixLimit slackSize at *
    linarith only [hu]
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [← mul_assoc]
  exact lt_of_le_of_lt (h.far hd.le (by unfold slackSize; norm_num)
    (fun _ hi => (mem_filter.mp hi).2.le)) (mul_lt_mul_of_pos_right he (mul_pos hn hN))

end
end ListEFL.Prefix
end PrefixReserve

section PrefixBandRun
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
variable {X Y : Finset P.Row} {p : P.Row × P.Row}
variable {l : P.Row} {e : ↥J × ↥J}

theorem Budget.band_run (h : Budget P J A δ ζ q ε r) (hr : 0 ≤ r)
    (hu : U ⊆ J) (hp : Peels P U ∅ (slackSize/8)) (hl : Loose P (J \ U) slackSize)
    (hs : q ≤ slackSize/16) (ht : Samples P) :
    ∃ f, Painted P J P.lists A δ (10*ζ) (11*ε) f := by
  obtain ⟨B,hb,hc⟩ := ht.reserve h.copies (J \ U)
  have ha : Ready P (fun i => P.lists i ∩ B) U q := by
    apply hp.ready
    intro i _
    exact (mul_le_mul_of_nonneg_right (by linarith only [hs])
      (Nat.cast_nonneg _) : (2*q+slackSize/8)*(↑(t*n:ℕ):ℝ) ≤ slackSize/4*(↑(t*n:ℕ):ℝ)).trans (hc i)
  obtain ⟨f,hf,hd⟩ := (h.restrict hu).run ha
  have hf' : Painted P U P.lists A δ (2*ζ) (2*ε) f :=
    ⟨hf.mono (fun _ _ => inter_subset_left) le_rfl,hd⟩
  obtain ⟨g,hg⟩ := loose_run (h.restrict sdiff_subset) hb hr hl
    (hs.trans (by unfold slackSize; norm_num)) ht
  have hg' : Painted P (J \ U) (after P P.lists U f) A δ (6*ζ) (6*ε) g := by
    apply hg.mono _ le_rfl le_rfl
    intro i _ c hc
    obtain ⟨hc,hb⟩ := mem_sdiff.mp hc
    refine mem_sdiff.mpr ⟨hc,fun he => ?_⟩
    obtain ⟨j,hj,_,rfl⟩ := mem_used.mp he
    exact hb (mem_inter.mp (hf.listed j hj)).2
  have hh := hf'.join hg' (disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₂).2 h₁)
  rw [union_sdiff_of_subset hu] at hh
  exact ⟨_,hh.mono (fun _ _ => Subset.refl _) (by linarith only [h.basic.2.2.2.1])
    (by linarith only [h.basic.2.1])⟩

end
end ListEFL.Prefix
end PrefixBandRun

section PrefixHard
namespace ListEFL.Prefix
open Finset Flow.Matrix
noncomputable section
open Classical
variable {n t k : ℕ} {P : Instance n t} {J U S R : Finset P.Row} {i j : P.Row}
    {A : Fin n → Fin n → P.Colour → ℝ} {f : P.Row → P.Colour} {c : P.Colour}
    {v x : Fin n} {L Z K q ε δ α β κ r : ℝ} {s : P.Row → ℝ}
variable {a b m u d y : ℝ} {V W : Finset P.Row}

variable {D E : P.Row → Finset P.Colour} {g : P.Row → P.Colour}
    {T B : Finset P.Colour} {ζ γ μ η : ℝ}
open Flow.Division
variable {σ : ℝ}
variable (h : Budget P (top P r) A δ ζ q ε r)
    (hu : q ≤ 1) (hm : 2 ≤ q*(↑(t*n:ℕ):ℝ)) (hr : 2 ≤ r)
    (hs : Trackable (↑(t*n:ℕ):ℝ) (start q/8))
variable (hp : Hard P J r m u) (hq : 2*q ≤ u)
    (hc : ∀ x v c, (t:ℝ)*A x v c ≤ 2)
    (hδ : 16 ≤ δ^2*n) (hε : 16*u ≤ ε*δ^2) (hβ : ε ≤ β*n)
    (hz : 12*ζ ≤ κ/100)

include h hm hr hs hp hq hc hδ hε hβ hz in
theorem Hard.finish (hn : 200000000000000 ≤ n)
    (hl : u ≤ prefixLimit) (hg : 1 ≤ u*(r-1)) (ht : Samples P) :
    Prepared P A r (start q/10) κ β ε := by
  have hd : 0 < slackSize := by unfold slackSize; norm_num
  have h₁ := hl.trans prefixLimit_small
  have h₂ : q ≤ slackSize/16 := by linarith only [hq,h₁]
  have h₃ : q ≤ 1/100 := h₂.trans (by unfold slackSize; norm_num)
  have hu' : q ≤ 1 := by linarith only [h₃]
  have hm' : 1 ≤ u*(m-1) := hg.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hp.gap,hr]) hp.positive.le)
  have hm₀ : 1 ≤ slackSize*(m-1) :=
    hm'.trans (mul_le_mul_of_nonneg_right (by linarith only [h₁,hd])
      (by linarith only [hp.base]))
  rcases band_or_close hp.toPacked hn hd (by unfold slackSize; norm_num) hm₀ with ⟨k,hk⟩|hb
  · exact Hard.critical h hu' hm hr hs hp hq hc hδ hε hβ hz h₃ hk
  obtain ⟨f,hf⟩ := (h.restrict hp.subset).band_run (by linarith only [hr])
    (filter_subset _ _) (hp.toPacked.outer_peel hl hm') hb.loose h₂ ht
  exact Hard.prepared h hu' hm hr hs hp hq hc hδ hε hβ hz hf

end
end ListEFL.Prefix
end PrefixHard
