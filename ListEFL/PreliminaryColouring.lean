module

public import ListEFL.TestBudgets
public import ListEFL.PrefixSampling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowDivisionRescale
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}
variable {δ l₀ ν z p M L B H : ℝ} {w : Fin n} {U : Finset P.Colour}

def rescale (A : Fin n → Fin n → P.Colour → ℝ) (m : Fin n → ℝ)
    (x w : Fin n) (c : P.Colour) := A x w c / m x

theorem rescale_chart (hh : Chart A m) {m' : Fin n → ℝ} (hm : ∀ x, m x ≤ m' x) :
    Chart (rescale A m') (fun _ => 1) := by
  have hp (x : Fin n) := (hh.width x).trans_le (hm x)
  have he (x w : Fin n) : ∑ c, rescale A m' x w c ≤ 1 := by
    unfold rescale
    rw [← sum_div,div_le_iff₀ (hp x),one_mul]
    exact (hh.sum x w).trans (hm x)
  have h₀ (x w : Fin n) (c : P.Colour) : 0 ≤ rescale A m' x w c :=
    div_nonneg (hh.pos x w c) (hp x).le
  exact ⟨h₀,fun x w c => (single_le_sum (fun i _ => h₀ x w i) (mem_univ c)).trans
    (he x w),fun _ => zero_lt_one,he⟩

theorem rescale_bound (hh : Chart A m) {m' : Fin n → ℝ} (hm : ∀ x, m x ≤ m' x)
    (ht : ∀ x, (t:ℝ) ≤ δ*m' x) (x w : Fin n) (c : P.Colour) :
    (t:ℝ)*rescale A m' x w c ≤ δ := by
  rw [rescale,← mul_div_assoc,div_le_iff₀ ((hh.width x).trans_le (hm x))]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (hh.unit x w c)).trans (ht x)

theorem rescale_debit (A : Fin n → Fin n → P.Colour → ℝ) (m : Fin n → ℝ)
    (O : Fin n → Finset P.Colour) (x : Fin n) :
    debit (rescale A m) O x = debit A O x / m x := by
  unfold debit rescale
  simp_rw [← sum_div]

theorem pay (ha' : 0 < m x) (hb' : m x ≤ M) (hc : 0 ≤ z)
    (hh : debit (rescale A m) O x ≤ z*n) : debit A O x ≤ z*n*M := by
  rw [rescale_debit,div_le_iff₀ ha'] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hb' (by positivity))

end
end ListEFL.Flow.Division
end FlowDivisionRescale

section FlowDivisionSlots
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}
variable {δ l₀ ν z p M L B H : ℝ} {w : Fin n} {U : Finset P.Colour}

abbrev slots (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ) (x : Fin n) :=
  (base ha J₀ θ).width (t*n) x

theorem slots_eq (x : Fin n) :
    slots ha J₀ θ x = t*n - (before ha θ x \ J₀).card := rfl

theorem slots_change (J₀ : Finset P.Colour) (θ : ℝ) (x : Fin n) :
    slots ha ∅ θ x ≤ slots ha J₀ θ x ∧
    slots ha J₀ θ x ≤ slots ha ∅ θ x + J₀.card := by
  rw [slots_eq,slots_eq,sdiff_empty]
  have he : (before ha θ x).card ≤ (before ha θ x \ J₀).card + J₀.card :=
    card_le_card_sdiff_add_card
  have hh : (before ha θ x \ J₀).card ≤ (before ha θ x).card := card_le_card sdiff_subset
  omega

structure ExactOffers (ha : facing a (centres P b)) (J₀ : Finset P.Colour)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) (θ : ℝ) : Prop where
  outside : ∀ x i, D x i ⊆ (base ha J₀ θ).original i \ (base ha J₀ θ).frequent x
  size : ∀ x i, (D x i).card = slots ha J₀ θ x

theorem exact_offers (J₀ : Finset P.Colour) (θ : ℝ) : ∃ D, ExactOffers ha J₀ D θ := by
  have he (x : Fin n) (i : ↥(sideRows P b)) :
      slots ha J₀ θ x ≤ ((base ha J₀ θ).original i \ (base ha J₀ θ).frequent x).card := by
    have hh : ((base ha J₀ θ).original i).card = t*n := P.exactLists i.val.val
    apply Nat.sub_le_iff_le_add.mpr
    rw [← hh]
    exact card_le_card_sdiff_add_card
  choose D hD hh using fun x i => exists_subset_card_eq (he x i)
  exact ⟨D,hD,hh⟩

theorem ExactOffers.offers (he : ExactOffers ha J₀ D θ) : Offers ha J₀ D θ :=
  ⟨fun x i _ => he.outside x i,fun x i _ => (he.size x i).le⟩

theorem ExactOffers.before (he : ExactOffers ha ∅ D θ) (x : Fin n) (i : ↥(sideRows P b)) :
    D x i ⊆ (base ha J₀ θ).original i \ (base ha J₀ θ).common (t*n:ℕ) θ t x := by
  have hh := he.outside x i
  change D x i ⊆ (base ha J₀ θ).original i \ (Division.before ha θ x \ ∅) at hh
  rw [sdiff_empty] at hh
  exact hh

theorem ExactOffers.later (he : ExactOffers ha ∅ D θ) (J₀ : Finset P.Colour) :
    Offers ha J₀ D θ := by
  refine ⟨fun x i _ => ?_,fun x i _ => (he.size x i).le.trans (slots_change ha J₀ θ x).1⟩
  exact (he.before (J₀ := J₀) ha x i).trans (sdiff_subset_sdiff (Subset.refl _) sdiff_subset)

end
end ListEFL.Flow.Division
end FlowDivisionSlots

section FlowDivisionPrices
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}
variable {δ l₀ ν z p M L B H : ℝ} {w : Fin n} {U : Finset P.Colour}

def unitScale (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ) (x : Fin n) :=
  max (t:ℝ) (quantities ha J₀ θ x)

def prices (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) :=
  rescale (bills ha J₀ θ D) (unitScale ha J₀ θ)

theorem unit_pos (x : Fin n) : 0 < unitScale ha J₀ θ x :=
  (pos_amount ha x).trans_le (le_max_right _ _)

theorem Offers.prices (ho : Offers ha J₀ D θ) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    Chart (Division.prices ha J₀ θ D) (fun _ => 1) ∧
      ∀ x w c, (t:ℝ)*Division.prices ha J₀ θ D x w c ≤ 1 := by
  have hh := ho.chart ha hn ht
  have hm (x : Fin n) : quantities ha J₀ θ x ≤ unitScale ha J₀ θ x := le_max_right _ _
  exact ⟨rescale_chart hh hm,rescale_bound hh hm (fun _ => by rw [one_mul]; exact le_max_left _ _)⟩

theorem since_before (x : Fin n) (hw : t < slots ha J₀ θ x) :
    unitScale ha ∅ θ x ≤ quantities ha J₀ θ x := by
  have hh : (t:ℝ) ≤ (slots ha J₀ θ x:ℝ) := Nat.cast_le.mpr hw.le
  exact max_le (hh.trans (le_max_right _ _))
    (max_le_max le_rfl (Nat.cast_le.mpr (slots_change ha J₀ θ x).1))

theorem ExactOffers.test (he : ExactOffers ha ∅ D θ)
    {D' : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (hx : D' x = D x) (hp : 3*δ+10*ξ ≤ θ/10)
    (hb : (J₀.card:ℝ) ≤ δ*slots ha J₀ θ x) :
    (base ha J₀ θ).FullRow D' (t*n) t δ θ ξ (t*n:ℕ) x := by
  refine ⟨hp,fun i _ => ?_,fun i _ => ?_⟩
  · rw [hx]
    exact he.before ha _ _
  rw [hx,he.size]
  have hh := Nat.cast_le (α := ℝ) |>.mpr (slots_change ha J₀ θ x).2
  rw [Nat.cast_add] at hh
  change (1-δ)*(slots ha J₀ θ x:ℝ) ≤ _
  linarith only [hh,hb]

end
end ListEFL.Flow.Division
end FlowDivisionPrices

section FlowDivisionPrefix
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}
variable {δ l₀ ν z p M L B H : ℝ} {w : Fin n} {U : Finset P.Colour}

def FullInput (ha : facing a (centres P b)) (r σ κ β θ η ξ : ℝ) :=
  ∃ (f : P.Row → P.Colour) (J₀ : Finset P.Colour)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour),
    Early P f J₀ r σ κ β ∧ Offers ha J₀ D θ ∧ Affordable ha J₀ D (prior P r f) θ η ξ

def FewInput (ha : facing a (centres P b)) (r σ κ β θ η ξ μ : ℝ) :=
  ∃ (f : P.Row → P.Colour) (J₀ : Finset P.Colour)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) (K : P.Colour → Finset (Fin n)),
    Early P f J₀ r σ κ β ∧ Chosen ha J₀ D θ ∧ Tiny ha J₀ (prior P r f) K θ ξ η μ ∧
    Cheap ha J₀ D (prior P r f) θ ξ

theorem prefix_input (hn : 2 ≤ n) (ht : 1 ≤ t) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hp : 3*(15*ε+2*η)+10*ξ ≤ θ/10)
    (hr : ∀ A : Fin n → Fin n → P.Colour → ℝ, Chart A (fun _ => 1) →
      (∀ x w c, (t:ℝ)*A x w c ≤ 2) → Prefix.Prepared P A r σ κ β ε) :
    FullInput ha r σ κ β θ η ξ := by
  obtain ⟨D,he⟩ := exact_offers ha ∅ θ
  obtain ⟨hc,hu⟩ := (he.offers ha).prices ha hn ht
  obtain ⟨f,J₀,hf,hb,hd⟩ := hr _ hc (fun x w c => (hu x w c).trans (by norm_num))
  refine ⟨f,J₀,D,hf,he.later ha J₀,?_⟩
  intro x _ hw
  have hx : (J₀.card:ℝ) ≤ (15*ε+2*η)*slots ha J₀ θ x :=
    hb.trans (mul_le_mul (by linarith only [hε,hη]) (Nat.cast_le.mpr hw.le)
      (Nat.cast_nonneg _) (by positivity))
  refine ⟨15*ε+2*η,by linarith only [hε],Or.inl (he.test ha rfl hp hx),?_⟩
  rw [add_sub_cancel_right]
  exact pay (unit_pos ha x) (since_before ha x hw) (by positivity) (hd x)

end
end ListEFL.Flow.Division
end FlowDivisionPrefix

section PrefixPreassign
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}

theorem Placed.run (hf : Placed D U f) (hd : 0 ≤ δ) : Run P D δ δ U f := by
  refine ⟨hf.listed,fun _ hi _ hj hne _ hh => hne (hf.injective hi hj hh),?_⟩
  intro c
  by_cases hc : c ∈ U.image f
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    rw [spent,sum_eq_single_of_mem i hi,ite_eq_left rfl]
    · exact length_cut P i hd
    exact fun _ hj hn => ite_eq_right fun he => hn (hf.injective hj hi he)
  apply le_trans _ (mul_nonneg hd (Nat.cast_nonneg _))
  exact le_of_eq (sum_eq_zero fun i hi => ite_eq_right fun he => hc (mem_image.mpr ⟨i,hi,he⟩))

theorem Placed.join (hf : Placed D U f) (hg : Placed (avoid D (U.image f)) V g)
    (hu : Disjoint U V) : Placed D (U ∪ V) (piece U f g) := by
  have hz : avoid D ∅ = D := by funext i; simp [avoid]
  let w : Unit → P.Row → P.Colour → ℝ := fun _ _ _ => 0
  have h₁ : Batch D w U ∅ 0 f := ⟨by simpa only [hz] using hf,by simp [w,cost]⟩
  have h₂ : Batch D w V (∅ ∪ U.image f) 0 g := ⟨by simpa using hg,by simp [w,cost]⟩
  simpa only [hz] using (h₁.join h₂ hu).fits

theorem residual (P : Instance n t) (B : Finset P.Colour) (i : P.Row) :
    (↑(t*n:ℕ):ℝ) ≤ ((avoid P.lists B i).card:ℝ)+B.card := by
  have he : (P.lists i).card ≤ (avoid P.lists B i).card+B.card := card_le_card_sdiff_add_card
  rw [P.exactLists] at he
  exact_mod_cast he

theorem exclude (P : Instance n t) (D : P.Row → Finset P.Colour)
    (U : Finset P.Row) (f : P.Row → P.Colour) (i : P.Row) :
    avoid D (U.image f) i ⊆ after P D U f i :=
  sdiff_subset_sdiff (Subset.refl _) (image_subset_image (around_sub _ _ _))

theorem high_sub (P : Instance n t) (J : Finset P.Row) (hd : d ≤ δ) :
    high P J δ ⊆ high P J d :=
  fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans (mem_filter.mp hi).2⟩

theorem short_of_rest (hi : i ∈ J \ high P J d) : ¬ d*n ≤ rank P i :=
  fun ha => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,ha⟩)

theorem Run.rest (hg : Run P D d ζ (J \ high P J d) g) (hd : d ≤ δ) :
    Run P D δ ζ (J \ high P J d) g := by
  refine ⟨hg.listed,hg.proper,fun c => le_trans (le_of_eq ?_) (hg.cap c)⟩
  apply sum_congr rfl
  intro i hi
  have he := short_of_rest hi
  have hh : ¬δ*n ≤ rank P i :=
    fun he' => he ((mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans he')
  simp only [lengthAt,clipped,ite_eq_right he,ite_eq_right hh]

theorem rest_cost (P : Instance n t) (J : Finset P.Row) (d : ℝ)
    (A : Fin n → Fin n → P.Colour → ℝ) (g : P.Row → P.Colour) (x : Fin n) :
    cost (charge P A) (J \ high P J d) g x =
      cost (light P A d) (J \ high P J d) g x := by
  apply sum_congr rfl
  intro i hi
  simp only [charge,light,Held.price,clipped,ite_eq_right (short_of_rest hi)]

end
end ListEFL.Prefix
end PrefixPreassign

section PrefixPeel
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}

structure Free (P : Instance n t) (r σ κ β u q δ d ζ ε : ℝ) : Prop where
  peel : Peels P (top P r) ∅ (1-u)
  rank : 2 ≤ r
  step : 2 ≤ q*(↑(t*n:ℕ):ℝ)
  slim : q ≤ 1/4
  room : 3*q ≤ u
  gap : d ≤ δ
  tight : ((high P (top P r) d).card:ℝ) ≤ q*(↑(t*n:ℕ):ℝ)
  small : ((high P (top P r) δ).card:ℝ) ≤ β*(↑(t*n:ℕ):ℝ)
  users : δ + 2*ζ ≤ κ/100
  survival : σ = start q/10
  track : Trackable (↑(t*n:ℕ):ℝ) (start q/8)
  budget : ∀ A : Fin n → Fin n → P.Colour → ℝ, Chart A (fun _ => 1) →
    Budget P (top P r) A d ζ q ε r

variable (h : Free P r σ κ β u q δ d ζ ε) (hc : Chart A (fun _ => 1))
    (hf : Placed P.lists (high P (top P r) d) f)
include h hc hf

omit hf in
theorem Free.extend (f : P.Row → P.Colour) :
    ∃ g, Run P (avoid P.lists ((high P (top P r) d).image f)) d (2*ζ)
      (top P r \ high P (top P r) d) g ∧
      (∀ x, cost (charge P A) (top P r \ high P (top P r) d) g x ≤ 2*ε*n) ∧
      ∀ i ∈ middle P r, 3*σ*(↑(t*n:ℕ):ℝ) ≤
        ((after P (after P P.lists (high P (top P r) d) f) (top P r \ high P (top P r) d) g i).card:ℝ) := by
  let X := high P (top P r) d
  let B := X.image f
  let D := avoid P.lists B
  let V := top P r \ X
  have hh := (h.budget A hc).restrict (show V ⊆ top P r from sdiff_subset)
  have hn := hh.basic.2.2.2.2.le
  have hb : (B.card:ℝ) ≤ q*(↑(t*n:ℕ):ℝ) := (Nat.cast_le.mpr card_image_le).trans h.tight
  have hl (i : P.Row) : (↑(t*n:ℕ):ℝ) ≤ ((D i).card:ℝ)+q*(↑(t*n:ℕ):ℝ) :=
    (residual P B i).trans (add_le_add le_rfl hb)
  have hr : Ready P D V q := by
    apply (h.peel.restrict sdiff_subset (Subset.refl _)).ready
    intro i _
    linarith only [hl i,mul_le_mul_of_nonneg_right h.room hn]
  have ht (i : P.Row) (hi : i ∈ middle P r) :
      ((around P V i).card:ℝ) ≤ 2*(↑(t*n:ℕ):ℝ) := near_ticks h.rank (mem_middle.mp hi).2 hh.minimum
  have he (i : P.Row) (_ : i ∈ middle P r) : (D i).card ≤ t*n :=
    (card_le_card sdiff_subset).trans_eq (P.exactLists i)
  have hm (i : P.Row) (_ : i ∈ middle P r) : (↑(t*n:ℕ):ℝ)/2 ≤ ((D i).card:ℝ) := by
    linarith only [hl i,mul_le_mul_of_nonneg_right h.slim hn,hn]
  obtain ⟨g,hg,hc',hs⟩ := hh.save (by linarith only [h.slim]) h.step ht he hr h.track hm
  refine ⟨g,hg,fun x => (rest_cost P (top P r) d A g x).le.trans (hc' x),?_⟩
  intro i hi
  rw [h.survival]
  exact (hs i hi).trans (Nat.cast_le.mpr (card_le_card
    (sdiff_subset_sdiff (exclude P P.lists X f i) (Subset.refl _))))

end
end ListEFL.Prefix
end PrefixPeel

section PrefixLock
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}
variable (h : Free P r σ κ β u q δ d ζ ε) (hc : Chart A (fun _ => 1))
    (hf : Placed P.lists (high P (top P r) d) f)

def Locked (P : Instance n t) (U : Finset P.Row) (f : P.Row → P.Colour)
    (O : Fin n → Finset P.Colour) :=
  ∀ i ∈ U, ∀ v, f i ∈ O v ↔ v ∈ P.edges i

theorem Placed.locked (he : Placed P.lists U f) (hu : U ⊆ top P r)
    (hg : ∀ j ∈ top P r \ U, g j ∉ U.image f) :
    Locked P U f (prior P r (piece U f g)) := by
  intro i hi v
  constructor
  · intro h'
    obtain ⟨j,hj,h₁⟩ := mem_image.mp h'
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    by_cases he' : j ∈ U
    · rw [piece,ite_eq_left he'] at h₁
      rwa [← he.injective he' hi h₁]
    rw [piece,ite_eq_right he'] at h₁
    exact (hg j (mem_sdiff.mpr ⟨hj,he'⟩) (mem_image.mpr ⟨i,hi,h₁.symm⟩)).elim
  exact fun hv => mem_image.mpr ⟨i,mem_filter.mpr ⟨hu hi,hv⟩,ite_eq_left hi⟩

include h hc hf in
theorem Free.run :
    ∃ g, Early P g ((high P (top P r) δ).image f) r σ κ β ∧
      Locked P (high P (top P r) d) f (prior P r g) ∧
      ∀ x, debit A (prior P r g) x ≤ cost (charge P A) (high P (top P r) d) f x + 2*ε*n := by
  let X := high P (top P r) d
  let Y := high P (top P r) δ
  have hx : X ⊆ top P r := filter_subset _ _
  have hy : Y ⊆ X := high_sub P _ h.gap
  have hd : Disjoint X (top P r \ X) :=
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  obtain ⟨g,hg,ha,hb⟩ := h.extend hc f
  have hh : Run P P.lists δ (δ+2*ζ) (top P r) (piece X f g) := by
    have hp := (h.budget A hc).basic.2.2.1.le.trans h.gap
    have ht := (hf.run hp).join ((hg.rest h.gap).mono
      (fun i _ => exclude P P.lists X f i) le_rfl) hd
    rwa [union_sdiff_of_subset hx] at ht
  refine ⟨_,hh.early ?_ ((Nat.cast_le.mpr card_image_le).trans h.small) h.users ?_,
    hf.locked hx (fun i hi => (mem_sdiff.mp (hg.listed i hi)).2),?_⟩
  · intro c hc'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc'
    exact mem_image.mpr ⟨i,hi,(ite_eq_left (hy hi)).symm⟩
  · rw [after_join hd,union_sdiff_of_subset hx] at hb
    exact hb
  · intro x
    apply (cost_debit hc (piece X f g) _ x).trans
    have he := cost_piece (w := charge P A) (f := f) (g := g) hd x
    rw [union_sdiff_of_subset hx] at he
    exact he.le.trans (add_le_add le_rfl (ha x))

end
end ListEFL.Prefix
end PrefixLock

section PrefixMassAt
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}

theorem size_high (hn : 1 ≤ n) (hd : 0 < d) (P : Instance n t) (J : Finset P.Row) :
    ((high P J d).card:ℝ) ≤ (2/d^2)*t := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha := large_bound hd.le P J
  rw [Nat.cast_mul] at ha
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hn')
  linarith only [ha]

theorem excess_at (P : Instance n t) (v : Fin n) :
    (∑ i ∈ star P.edges univ v, ((P.edges i).card-2)) ≤ ListEFL.slack P.edges univ t v := by
  have hh := P.codeg.star_capacity v
  have he : (∑ i ∈ star P.edges univ v, ((P.edges i).card-2)) + (star P.edges univ v).card ≤
      t*(n-1) := by
    apply le_trans _ hh
    have hx := sum_le_sum (s := star P.edges univ v) (fun i _ =>
      show (P.edges i).card-2+1 ≤ (P.edges i).card-1 by have := P.size i; omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at hx
    exact hx
  unfold ListEFL.slack
  omega

theorem slack_at (ht : 1 ≤ t) (hn : 1 ≤ n) (hv : v ∈ centres P b) :
    (ListEFL.slack P.edges univ t v:ℝ) ≤ b*(↑(t*n:ℕ):ℝ) := by
  have hp : 0 < (↑(t*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ht hn
  have hh := mem_centres.mp hv
  rw [Instance.variation,div_le_iff₀ (sq_pos_of_pos hp)] at hh
  apply le_of_mul_le_mul_right _ hp
  have he := Nat.cast_le (α := ℝ) |>.mpr (P.local_variation v).2
  rw [Nat.cast_mul,Nat.cast_add] at he
  linarith only [hh,he,mul_nonneg (Nat.cast_nonneg (α := ℝ) (largeDegree P.edges univ v)) hp.le]

theorem count_at (ht : 1 ≤ t) (hn : 1 ≤ n) (hv : v ∈ centres P b) (hd : 4 ≤ d*n)
    (hb : 2*b ≤ ν*d) (J : Finset P.Row) :
    ((star P.edges (high P J d) v).card:ℝ) ≤ ν*t := by
  let U := star P.edges (high P J d) v
  have hs : U ⊆ star P.edges univ v :=
    fun i hi => mem_star.mpr ⟨mem_univ _,(mem_star.mp hi).2⟩
  have h₁ : ∑ i ∈ U, ((P.edges i).card-2) ≤ ListEFL.slack P.edges univ t v :=
    (sum_le_sum_of_subset hs).trans (excess_at P v)
  have h₂ (i : P.Row) (hi : i ∈ U) : d*n ≤ 2*(((P.edges i).card-2:ℕ):ℝ) := by
    have he : d*n ≤ ((P.edges i).card:ℝ) := (mem_filter.mp (mem_star.mp hi).1).2
    rw [Nat.cast_sub (P.size i),Nat.cast_ofNat]
    linarith only [he,hd]
  have h₃ := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul,← mul_sum,← Nat.cast_sum] at h₃
  have h₄ := (Nat.cast_le (α := ℝ) |>.mpr h₁).trans (slack_at ht hn hv)
  have h₅ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (t*n))
  rw [Nat.cast_mul] at h₄ h₅
  apply le_of_mul_le_mul_right _ (by linarith only [hd] : 0 < d*n)
  change (U.card:ℝ) * _ ≤ _
  linarith only [h₃,h₄,h₅]

end
end ListEFL.Prefix
end PrefixMassAt

section PrefixInnerCost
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}

theorem cost_stars (A : Fin n → Fin n → P.Colour → ℝ) (J : Finset P.Row)
    (f : P.Row → P.Colour) (x : Fin n) :
    cost (charge P A) J f x = ∑ v, ∑ i ∈ star P.edges J v, A x v (f i) := by
  unfold cost charge Held.price star
  simp_rw [sum_filter]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i _
  rw [sum_ite_mem,univ_inter]

theorem cost_cap (ht : 0 < L) (ha : ∀ w c, L*A x w c ≤ 1)
    (hs : (J.card:ℝ) ≤ ν*L) (f : P.Row → P.Colour) :
    cost (charge P A) J f x ≤ ν*n := by
  rw [cost_stars]
  apply le_trans (b := ∑ _v : Fin n, ν) _ (by simp [mul_comm])
  apply sum_le_sum
  intro v _
  apply le_of_mul_le_mul_left _ ht
  rw [mul_sum]
  have he : ((star P.edges J v).card:ℝ) ≤ J.card :=
    Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  apply le_trans (sum_le_sum fun i _ => ha v (f i))
  rw [sum_const,nsmul_eq_mul,mul_one,mul_comm]
  exact he.trans hs

theorem inner_cost (ht : 1 ≤ t) (hn : 1 ≤ n) (hd : 4 ≤ d*n) (hb : 2*b ≤ ν*d)
    (hv : 0 ≤ ν) (ha : ∀ w c, (t:ℝ)*A x w c ≤ 1)
    (hs : ∀ w ∉ centres P b, ∀ c, A x w c = 0) (J : Finset P.Row)
    (f : P.Row → P.Colour) :
    cost (charge P A) (high P J d) f x ≤ ν*n := by
  rw [cost_stars]
  apply le_trans (b := ∑ _v : Fin n, ν) _ (by simp [mul_comm])
  apply sum_le_sum
  intro v _
  by_cases hc : v ∈ centres P b
  · apply le_of_mul_le_mul_left _ (by exact_mod_cast ht : (0:ℝ) < t)
    rw [mul_sum]
    apply le_trans (sum_le_sum fun i _ => ha v (f i))
    rw [sum_const,nsmul_eq_mul,mul_one,mul_comm]
    exact count_at ht hn hc hd hb J
  simp [hs v hc,hv]

end
end ListEFL.Prefix
end PrefixInnerCost

section PrefixMedium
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}

theorem place (hn : 1 ≤ n) (ht : 1 ≤ t) (hs : J.card ≤ t*n) : ∃ f, Placed P.lists J f := by
  have :=  instances_nonempty P hn ht
  induction J using Finset.induction_on with
  | empty => exact initial _
  | @insert i J hi ih =>
    rw [card_insert_of_notMem hi] at hs
    obtain ⟨f,hf⟩ := ih (by omega)
    have ha := choices (mem_insert_self i J) (f := f) (D := P.lists) (by
      rwa [erase_insert hi])
    obtain ⟨T,hb,hc⟩ := ha
    rw [P.exactLists,erase_insert hi] at hb
    obtain ⟨c,hh⟩ := card_pos.mp (show 0 < T.card by omega)
    exact ⟨_,hc c hh⟩

theorem Budget.place (h : Budget P J A δ ζ q ε r)
    (hd : ∀ i ∈ J, (J.card:ℝ)+q*(↑(t*n:ℕ):ℝ) ≤ (D i).card) :
    ∃ f, Placed D J f ∧ ∀ x, cost (light P A δ) J f x ≤ 2*ε*n := by
  obtain ⟨L,Z,K,hr⟩ := h.scale
  have ht : (Fintype.card (Fin n):ℝ) ≤ Real.exp (L*(ε*n)) := by
    rw [Fintype.card_fin]
    linarith only [hr.tests,Nat.cast_nonneg (α := ℝ) n]
  have :=  instances_nonempty P h.order h.copies
  have hb := allowance_bound hr h.copies h.minimum h.costs (fun i _ => length_bounds P δ i)
  obtain ⟨f,hf,hc⟩ := slack (hr.fees h.chart J) ht (mul_pos h.basic.1 h.basic.2.2.2.2) hd
  exact ⟨f,hf,fun x => (hc x).trans (by linarith only [hb])⟩

theorem first_margin (hs : (X.card:ℝ) ≤ q*(↑(t*n:ℕ):ℝ)) (hu : q ≤ 1/4)
    (hy : Y ⊆ X) (f : P.Row → P.Colour) (i : P.Row) :
    ((X \ Y).card:ℝ)+q*(↑(t*n:ℕ):ℝ) ≤ (avoid P.lists (Y.image f) i).card := by
  have ha : ((Y.image f).card:ℝ) ≤ q*(↑(t*n:ℕ):ℝ) :=
    (Nat.cast_le.mpr (card_image_le.trans (card_le_card hy))).trans hs
  have hb : ((X \ Y).card:ℝ) ≤ q*(↑(t*n:ℕ):ℝ) :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hs
  have hn := Nat.cast_nonneg (α := ℝ) (t*n)
  linarith only [ha,hb,residual P (Y.image f) i,hn,mul_le_mul_of_nonneg_right hu hn]

theorem medium (h : Budget P J A δ ζ q ε r)
    (hs : (X.card:ℝ) ≤ q*(↑(t*n:ℕ):ℝ)) (hu : q ≤ 1/4) (hx : X ⊆ J)
    (hy : high P J δ ⊆ X) (hf : Placed P.lists (high P J δ) f) :
    ∃ g, Placed P.lists X g ∧ (high P J δ).image g = (high P J δ).image f ∧
      ∀ x, cost (charge P A) X g x ≤ cost (charge P A) (high P J δ) f x + 2*ε*n := by
  let Y := high P J δ
  obtain ⟨g,hg,hc⟩ := (h.restrict (show X \ Y ⊆ J from sdiff_subset.trans hx)).place
    (fun i _ => first_margin hs hu hy f i)
  have hd : Disjoint Y (X \ Y) := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hp := hf.join hg hd
  rw [union_sdiff_of_subset hy] at hp
  refine ⟨_,hp,image_congr fun _ hi => ite_eq_left hi,?_⟩
  intro x
  have he := cost_piece (w := charge P A) (f := f) (g := g) hd x
  rw [union_sdiff_of_subset hy] at he
  rw [he]
  apply add_le_add le_rfl
  apply le_trans _ (hc x)
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have hh := short_of_rest (mem_sdiff.mpr ⟨hx (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩ :
    i ∈ J \ high P J δ)
  simp only [charge,light,Held.price,clipped,ite_eq_right hh]

end
end ListEFL.Prefix
end PrefixMedium

section FlowDivisionMenu
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}
variable {δ l₀ ν z p M L B H : ℝ} {w : Fin n} {U : Finset P.Colour}

structure Menu (ha : facing a (centres P b)) (J₀ : Finset P.Colour)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) (θ L : ℝ) : Prop extends Offers ha J₀ D θ where
  large : ∀ x, L*t < (slots ha J₀ θ x : ℝ) →
    ∃ D', ExactOffers ha ∅ D' θ ∧ D x = D' x
  outer : ∀ x, (slots ha J₀ θ x:ℝ) ≤ L*t → ∀ i ∈ through (frontEdges P b) x,
    (base ha J₀ θ).other x i ∉ centres P b → D x i = ∅
  inner : ∀ x, (slots ha J₀ θ x:ℝ) ≤ L*t → ∀ i ∈ through (frontEdges P b) x,
    (base ha J₀ θ).other x i ∈ centres P b → (D x i).card = slots ha J₀ θ x

theorem menu (J₀ : Finset P.Colour) (θ L : ℝ) : ∃ D, Menu ha J₀ D θ L := by
  obtain ⟨D₀,h₀⟩ := exact_offers ha ∅ θ
  obtain ⟨D₁,h₁⟩ := exact_offers ha J₀ θ
  let D := fun x i => if L*t < (slots ha J₀ θ x:ℝ) then D₀ x i else
    if (base ha J₀ θ).other x i ∈ centres P b then D₁ x i else ∅
  have he : Offers ha J₀ D θ := by
    constructor <;> intro x i hi <;> unfold D <;> split
    · exact (h₀.later ha J₀).subset x i hi
    · split
      · exact h₁.outside x i
      exact empty_subset _
    · exact (h₀.later ha J₀).size x i hi
    split
    · exact (h₁.size x i).le
    exact Nat.zero_le _
  refine ⟨D,he,fun x hx => ⟨D₀,h₀,funext fun _ => ite_eq_left hx⟩,?_,?_⟩
  · intro x hx i _ hi
    unfold D
    rw [ite_eq_right (not_lt.mpr hx),ite_eq_right hi]
  intro x hx i _ hi
  unfold D
  rw [ite_eq_right (not_lt.mpr hx),ite_eq_left hi,h₁.size]

theorem Menu.zero (hm : Menu ha J₀ D θ L) (hx : (slots ha J₀ θ x:ℝ) ≤ L*t)
    (hw : w ∉ centres P b) (c : P.Colour) : prices ha J₀ θ D x w c = 0 := by
  have he : (base ha J₀ θ).fibre D x c w = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi,hw',hc⟩ := mem_filter.mp hi
    rw [hm.outer x hx i hi (by rwa [hw'])] at hc
    exact notMem_empty _ hc
  simp [prices,rescale,bills,table,he]

end
end ListEFL.Flow.Division
end FlowDivisionMenu

section FlowDivisionMany
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}
variable {δ l₀ ν z p M L B H : ℝ} {w : Fin n} {U : Finset P.Colour}

structure Many (b θ η ξ δ d z ε L ν : ℝ) : Prop where
  positive : 0 < z
  fine : 0 < ε
  order : ε ≤ z
  size : 0 < L
  cost : 2/δ^2 ≤ z*L
  lift : 0 ≤ η
  small : η ≤ ε
  full : 3*(8*z)+10*ξ ≤ θ/10
  rate : 0 ≤ ξ
  inner : (3*(8*ε)+10*ξ)*L ≤ ν
  narrow : 4*b ≤ ε
  degree : 2*b ≤ ε*d

theorem prices_pay (hw : t < slots ha J₀ θ x) (hz : 0 ≤ z)
    (hc : debit (prices ha J₀ θ D) O x ≤ z*n) :
    debit (bills ha J₀ θ D) O x ≤ z*n*quantities ha J₀ θ x := by
  have hh : unitScale ha J₀ θ x ≤ quantities ha J₀ θ x :=
    max_le ((Nat.cast_le.mpr hw.le).trans (le_max_right _ _)) le_rfl
  exact pay (unit_pos ha x) hh hz hc

theorem Menu.price_cap (ho : Offers ha J₀ D θ) (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hx : L*t < (slots ha J₀ θ x:ℝ)) (w : Fin n) (c : P.Colour) :
    L*t*prices ha J₀ θ D x w c ≤ 1 := by
  have hh := ho.chart ha hn ht
  have he : L*t ≤ unitScale ha J₀ θ x :=
    hx.le.trans ((le_max_right _ _).trans (le_max_right _ _))
  rw [prices,rescale,← mul_div_assoc,div_le_iff₀ (unit_pos ha x),one_mul]
  exact (mul_le_mul_of_nonneg_right he (hh.pos _ _ _)).trans
    (mul_le_of_le_one_right (unit_pos ha x).le (hh.unit _ _ _))

variable (h₀ : Many b θ η ξ δ d z ε L ν) (hm : Menu ha J₀ D θ L)
    (hn : 2 ≤ n) (ht : 1 ≤ t) (hc : ν*n ≤ ((centres P b).card:ℝ))
    (hj : (J₀.card:ℝ) ≤ z*L*t)

include h₀ hm hc hj in
theorem Menu.afford
    (hl : ∀ x, L*t < (slots ha J₀ θ x:ℝ) → debit (prices ha J₀ θ D) O x ≤ 5*z*n)
    (hs : ∀ x, (slots ha J₀ θ x:ℝ) ≤ L*t → debit (prices ha J₀ θ D) O x ≤ 3*ε*n) :
    Affordable ha J₀ D O θ η ξ := by
  intro x _ hw
  have he := h₀.fine
  have hz := h₀.positive
  have fee (a : ℝ) (hh : η ≤ a) (hp : 0 < a) : 2*η ≤ 8*a ∧ 5*a ≤ 8*a-2*η := by
    constructor <;> linarith only [hh,hp]
  rcases lt_or_ge (L*t) (slots ha J₀ θ x:ℝ) with hx|hx
  · obtain ⟨D',he,hx'⟩ := hm.large x hx
    have h' := fee z (h₀.small.trans h₀.order) hz
    have hb : (J₀.card:ℝ) ≤ 8*z*slots ha J₀ θ x := by
      linarith only [hj,mul_le_mul_of_nonneg_left hx.le hz.le,
        mul_nonneg hz.le (Nat.cast_nonneg (α := ℝ) (slots ha J₀ θ x))]
    exact ⟨8*z,h'.1,Or.inl (he.test ha hx' h₀.full hb),prices_pay ha hw
      (by linarith only [h'.2,hz]) ((hl x hx).trans
        (mul_le_mul_of_nonneg_right h'.2 (Nat.cast_nonneg _)))⟩
  have h' := fee ε h₀.small he
  refine ⟨8*ε,h'.1,Or.inr ⟨ν,L,?_,?_,?_,h₀.inner,hx,hm.outer x hx,hm.inner x hx⟩,
    prices_pay ha hw (by linarith only [h'.2,he]) ((hs x hx).trans
      (mul_le_mul_of_nonneg_right (by linarith only [h'.2,he]) (Nat.cast_nonneg _)))⟩
  · change ν*(↑(t*n:ℕ):ℝ) ≤ (t:ℝ)*(centres P b).card
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) t)]
  · linarith only [h₀.narrow,he]
  linarith only [he,h₀.rate]

end
end ListEFL.Flow.Division
end FlowDivisionMany

section FlowDivisionPeel
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}
variable {δ l₀ ν z p M L B H : ℝ} {w : Fin n} {U : Finset P.Colour}
open ListEFL.Prefix
variable {u₀ q : ℝ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hr : Free P r σ κ β u₀ q δ d ζ ε)
    (h₀ : Many b θ η ξ δ d z ε L ν)
    (hc : ν*n ≤ ((centres P b).card:ℝ)) (hd : 4 ≤ d*n)
    (hz : ∀ A : Fin n → Fin n → P.Colour → ℝ, Chart A (fun _ => 1) →
      Budget P (top P r) A δ ζ q z r)

include hn ht hr in
theorem free_position :
    ∃ f, Placed P.lists (Prefix.high P (top P r) δ) f := by
  have hh := high_sub P (top P r) hr.gap
  have he : ((Prefix.high P (top P r) δ).card:ℝ) ≤ (↑(t*n:ℕ):ℝ) :=
    ((Nat.cast_le.mpr (card_le_card hh)).trans hr.tight).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith only [hr.slim]))
  exact place (by omega) ht (Nat.cast_le.mp he)

include hn ht hr h₀ hc hd hz in
theorem many_input : FullInput ha r σ κ β θ η ξ := by
  let Y := Prefix.high P (top P r) δ
  obtain ⟨f,hf⟩ := free_position hn ht hr
  let B := Y.image f
  obtain ⟨D,hm⟩ := menu ha B θ L
  let A := prices ha B θ D
  obtain ⟨hA,hA'⟩ := hm.toOffers.prices ha hn ht
  have hb := hz A hA
  have hy : (Y.card:ℝ) ≤ z*L*t :=
    (size_high hb.order hb.basic.2.2.1 P _).trans
      (mul_le_mul_of_nonneg_right h₀.cost (Nat.cast_nonneg _))
  obtain ⟨g,hg,he,hg'⟩ := medium hb hr.tight hr.slim (filter_subset _ _) (high_sub P _ hr.gap) hf
  obtain ⟨F,hF,_,hF'⟩ := hr.run hA hg
  rw [he] at hF
  refine ⟨F,B,D,hF,hm.toOffers,?_⟩
  apply Menu.afford ha h₀ hm hc ((Nat.cast_le.mpr card_image_le).trans hy)
  · intro x hx
    have hl : 0 < L*t := mul_pos h₀.size (by exact_mod_cast ht)
    have h₁ := cost_cap hl (Menu.price_cap ha hm.toOffers hn ht hx)
      (show (Y.card:ℝ) ≤ z*(L*t) by rwa [← mul_assoc]) f
    linarith only [hF' x,hg' x,h₁,mul_le_mul_of_nonneg_right h₀.order (Nat.cast_nonneg (α := ℝ) n)]
  intro x hx
  have h₁ := inner_cost ht hb.order hd h₀.degree h₀.fine.le (hA' x)
    (fun _ hw => hm.zero ha hx hw) (top P r) g
  linarith only [hF' x,h₁]

end
end ListEFL.Flow.Division
end FlowDivisionPeel

section PrefixFewChoice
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}

theorem few_choice (hn : 1 ≤ n) (ht : 1 ≤ t) (ha : Chart A (fun _ => 1))
    (hs : (↑(t*n:ℕ):ℝ) ≤ 2*(T.card:ℝ)) (C : Finset (Fin n)) (i : P.Row) :
    ∃ c ∈ T, ∀ x ∈ C, (t:ℝ)*charge P A x i c ≤ 2*C.card := by
  let p := fun c => ∑ x ∈ C, charge P A x i c
  have hp (x : Fin n) (c : P.Colour) : 0 ≤ charge P A x i c :=
    sum_nonneg fun v _ => ha.pos x v c
  have hN : 0 < (↑(t*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos ht hn
  have h₁ : 0 < T.card := Nat.cast_pos (α := ℝ) |>.mp (by linarith only [hs,hN])
  obtain ⟨c,hc,he⟩ := exists_min_image T p (card_pos.mp h₁)
  have hh : ∑ c ∈ T, p c ≤ (C.card:ℝ)*n := by
    unfold p
    rw [sum_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x _
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun c _ _ => hp x c))
    exact (Held.price_total P.edges (A x) (ha.sum x) i).trans (rank_le _ _)
  have h₂ := (sum_le_sum he).trans hh
  rw [sum_const,nsmul_eq_mul] at h₂
  have h₃ := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ p c from sum_nonneg fun x _ => hp x c)
  rw [Nat.cast_mul] at h₃
  refine ⟨c,hc,fun x hx => ?_⟩
  have hx' : charge P A x i c ≤ p c := single_le_sum (fun x _ => hp x c) hx
  apply (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) t)).trans
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hn : (0:ℝ) < n)
  linarith only [h₂,h₃]

theorem few_place (hn : 1 ≤ n) (ht : 1 ≤ t) (ha : Chart A (fun _ => 1))
    (hs : ∀ i ∈ U, (U.card:ℝ)+(↑(t*n:ℕ):ℝ)/2 ≤ (D i).card) (C : Finset (Fin n)) :
    ∃ f, Placed D U f ∧ ∀ i ∈ U, ∀ x ∈ C, (t:ℝ)*charge P A x i (f i) ≤ 2*C.card := by
  have := instances_nonempty P hn ht
  induction U using Finset.induction_on with
  | empty =>
    obtain ⟨f,hf⟩ := initial D
    exact ⟨f,hf,by simp⟩
  | @insert i U hi ih =>
    have hu : (U.card:ℝ) ≤ ((insert i U).card:ℝ) := Nat.cast_le.mpr
      (card_le_card (subset_insert _ _))
    obtain ⟨f,hf,hf'⟩ := ih (fun j hj => (add_le_add hu le_rfl).trans
      (hs j (mem_insert_of_mem hj)))
    obtain ⟨T,hb,hh⟩ := choices (mem_insert_self i U) (f := f) (D := D) (by rwa [erase_insert hi])
    rw [erase_insert hi] at hb
    have he : ((D i).card:ℝ) ≤ (T.card:ℝ)+U.card := by exact_mod_cast hb
    obtain ⟨c,hc,hc'⟩ := few_choice hn ht ha
      (show (↑(t*n:ℕ):ℝ) ≤ 2*(T.card:ℝ) by linarith only [he,hu,hs i (mem_insert_self _ _)]) C i
    refine ⟨_,hh c hc,?_⟩
    intro j hj
    by_cases hn' : j = i
    · subst j; rw [Function.update_self]; exact hc'
    rw [Function.update_of_ne hn']
    exact hf' j ((mem_insert.mp hj).resolve_left hn')

end
end ListEFL.Prefix
end PrefixFewChoice

section PrefixFewPay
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}

theorem few_total (ht : 1 ≤ t) (hh : (U.card:ℝ) ≤ L*t) (hl : 0 ≤ L)
    (hm : L*(2*ν) ≤ ε) (hv : (C.card:ℝ) ≤ ν*n)
    (hs : ∀ i ∈ U, ∀ x ∈ C, (t:ℝ)*charge P A x i (f i) ≤ 2*C.card) (hx : x ∈ C) :
    cost (charge P A) U f x ≤ ε*n := by
  apply le_of_mul_le_mul_left _ (by exact_mod_cast ht : (0:ℝ) < t)
  rw [cost,mul_sum]
  apply le_trans (sum_le_sum fun i hi => hs i hi x hx)
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul hh (mul_le_mul_of_nonneg_left hv (by norm_num))
    (by positivity) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_right hm
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) n))]

theorem free_small (hn : 1 ≤ n) (ht : 1 ≤ t) (ha : Chart A (fun _ => 1))
    (hr : Free P r σ κ β u q δ d ζ ε)
    (hf : Placed P.lists (high P (top P r) δ) f)
    (hh : ∀ x w, ∀ c ∈ (high P (top P r) δ).image f, A x w c = 0)
    (hm : (2/d^2)*(2*ν) ≤ ε) (hv : (C.card:ℝ) ≤ ν*n) :
    ∃ F, Early P F ((high P (top P r) δ).image f) r σ κ β ∧
      Locked P (high P (top P r) δ) f (prior P r F) ∧
      ∀ x ∈ C, debit A (prior P r F) x ≤ 3*ε*n := by
  let X := high P (top P r) d
  let Y := high P (top P r) δ
  let B := Y.image f
  have hy : Y ⊆ X := high_sub _ _ hr.gap
  have h₀ : (X.card:ℝ) ≤ (↑(t*n:ℕ):ℝ)/4 := by
    linarith only [hr.tight,mul_le_mul_of_nonneg_right hr.slim
      (Nat.cast_nonneg (α := ℝ) (t*n))]
  have h₁ : ((X \ Y).card:ℝ) ≤ X.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have h₂ : (B.card:ℝ) ≤ X.card := Nat.cast_le.mpr (card_image_le.trans (card_le_card hy))
  have hs (i : P.Row) (_ : i ∈ X \ Y) :
      ((X \ Y).card:ℝ)+(↑(t*n:ℕ):ℝ)/2 ≤ (avoid P.lists B i).card := by
    linarith only [h₀,h₁,h₂,residual P B i]
  obtain ⟨g,hg,hc⟩ := few_place hn ht ha hs C
  have hd : Disjoint Y (X \ Y) := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi
  have hp := hf.join hg hd
  rw [union_sdiff_of_subset hy] at hp
  obtain ⟨F,hF,hL,hF'⟩ := hr.run ha hp
  have he : Y.image (piece Y f g) = Y.image f := image_congr fun _ hi => ite_eq_left hi
  rw [he] at hF
  refine ⟨F,hF,fun i hi w => ?_,?_⟩
  · have he' := hL i (hy hi) w
    rwa [piece,ite_eq_left hi] at he'
  intro x hx
  have h₃ := cost_piece (w := charge P A) (f := f) (g := g) hd x
  rw [union_sdiff_of_subset hy] at h₃
  have h₄ : cost (charge P A) Y f x = 0 := sum_eq_zero fun i hi =>
    sum_eq_zero fun w _ => hh x w _ (mem_image_of_mem f hi)
  have hd' := (hr.budget _ ha).basic.2.2.1
  have h₅ := few_total ht (h₁.trans (size_high hn hd' _ _)) (by positivity) hm hv hc hx
  linarith only [hF' x,h₃,h₄,h₅]

end
end ListEFL.Prefix
end PrefixFewPay

section PrefixLockedVolume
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
open Flow.Division
variable {σ θ ξ ν z l₀ : ℝ} {w : Fin n}
    {C : Finset (Fin n)} {F : P.Row → P.Colour}

variable {O : Fin n → Finset P.Colour}

theorem Locked.users (h : Locked P U f O) (hi : i ∈ U) :
    Held.users O (f i) = P.edges i := by
  ext v
  simp [Held.users,h i hi v]

theorem Locked.codegree (h : Locked P U f O) : CodegreeLE (Held.users O) (U.image f) t := by
  intro x y hxy
  have hs : (U.image f).filter (fun c => x ∈ Held.users O c ∧ y ∈ Held.users O c) ⊆
      (U.filter fun i => x ∈ P.edges i ∧ y ∈ P.edges i).image f := by
    intro c hc
    obtain ⟨hc,he⟩ := mem_filter.mp hc
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
    rw [h.users hi] at he
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans ((P.codeg.mono (subset_univ U)) x y hxy))

theorem Locked.volume (h : Locked P (high P J δ) f O) (hn : 2 ≤ n) (hd : 0 < δ)
    (hl : 2 ≤ δ*n) :
    Few.PairVolume (Held.users O) ((high P J δ).image f) (δ^2/4) := by
  apply Few.pair_volume hn hd hl
  intro c hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  rw [h.users hi]
  exact (mem_filter.mp hi).2

end
end ListEFL.Prefix
end PrefixLockedVolume

section FlowDivisionSmall
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Mend
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ} {v u x : Fin n}
    {S J : Finset P.Row} {i j : P.Row} {c : P.Colour} {W : P.Row → P.Colour → ℝ}
    {Y : Finset (Fin n)} {O ref : Fin n → Finset P.Colour} {J₀ : Finset P.Colour}
    {A : Fin n → Fin n → P.Colour → ℝ} {m : Fin n → ℝ} {y : Fin n → Fin n → ℝ}
variable {a : Ends (part P (graphs P))} {f : P.Row → P.Colour}
    {g : ↥(middle P r) → P.Colour}
open Split
variable {θ d ω ρ ξ ζ : ℝ} {E : Fin n → Finset P.Colour}
    (ha : facing a (centres P b))
open ListEFL.Flow.Matrix.StarGraph
variable {γ : ℝ}
variable {D : Fin n → ↥(sideRows P b) → Finset P.Colour}
    (s : Sizes r b κ τ σ ε η d β)
    (h : Variation P b β γ θ) (hu : Allowance θ β γ b α ρ ω ξ n (t*n:ℕ))
    (hf : Early P f J₀ r σ κ β)
variable {μ : ℝ} {K : P.Colour → Finset (Fin n)}
variable {δ l₀ ν z p M L B H : ℝ} {w : Fin n} {U : Finset P.Colour}
open ListEFL.Prefix
variable {u₀ q : ℝ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (hr : Free P r σ κ β u₀ q δ d ζ ε)
    (hc : ((centres P b).card:ℝ) ≤ ν*n) (hd : 2 ≤ δ*n)

structure Small (b θ η ξ δ d ε ν : ℝ) : Prop where
  positive : 0 < ξ
  size : 0 < δ
  centres : ν ≤ ξ/3000
  fine : b ≤ ξ
  gap : 4*b ≤ θ
  lower : 100*(2*ξ) ≤ δ^2/4
  upper : δ^2/4 ≤ θ/4
  light : 8*η ≤ ξ
  final : 3*ε ≤ ξ/4
  first : (2/δ^2)*(4*ν) ≤ 2*ξ
  cost : (2/d^2)*(2*ν) ≤ ε

def reduced (ha : facing a (centres P b)) (J₀ : Finset P.Colour) (θ : ℝ)
    (D : Fin n → ↥(sideRows P b) → Finset P.Colour) :=
  rescale (rawBill ha J₀ θ D) (amount ha J₀ θ)

theorem Chosen.reduced (h' : Chosen ha J₀ D θ) (hn : 2 ≤ n) (ht : 1 ≤ t) :
    Chart (Division.reduced ha J₀ θ D) (fun _ => 1) := by
  have hh : Chart (rawBill ha J₀ θ D) (amount ha J₀ θ) :=
    table_chart (front_geometry P b hn ht) (copies hn t)
      (fun _ => ⟨zero_le_one,le_rfl⟩) (amount_pos ha) (Chosen.cap ha h') (base ha J₀ θ)
  exact rescale_chart hh fun _ => le_rfl

theorem Chosen.free (h' : Chosen ha J₀ D θ) (x w : Fin n) (c : P.Colour) (hc : c ∈ J₀) :
    Division.reduced ha J₀ θ D x w c = 0 := by
  have he : (base ha J₀ θ).fibre D x c w = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact (mem_sdiff.mp (h'.outside x i (mem_filter.mp hi).2.2)).2 hc
  simp [Division.reduced,rescale,rawBill,table,he]

variable (hs : Small b θ η ξ δ d ε ν)

include hn ht hr hc hs in
theorem small_first :
    ∃ f, Placed P.lists (Prefix.high P (top P r) δ) f ∧
      ∀ v ∈ centres P b, ∑ i ∈ through (frontEdges P b) v,
        Few.cost ((base ha ∅ θ).original i) (before ha θ v) ((Prefix.high P (top P r) δ).image f)
          ≤ (2*ξ)*(t*n:ℕ) := by
  let U := Prefix.high P (top P r) δ
  have := palette P hn ht
  have h₁ : (U.card:ℝ) ≤ q*(t*n:ℕ) :=
    (Nat.cast_le.mpr (card_le_card (high_sub _ _ hr.gap))).trans hr.tight
  have h₂ : 2*U.card ≤ t*n := by
    have hn' := Nat.cast_nonneg (α := ℝ) (t*n)
    exact_mod_cast (show 2*(U.card:ℝ) ≤ (↑(t*n:ℕ):ℝ) by
      linarith only [h₁,hn',mul_le_mul_of_nonneg_right hr.slim hn'])
  have h₃ : (U.card:ℝ)*(4*((centres P b).card:ℝ)) ≤ (2*ξ)*(t*n:ℕ) := by
    have h₄ := size_high (by omega : 1 ≤ n) hs.size P (top P r)
    apply (mul_le_mul h₄ (mul_le_mul_of_nonneg_left hc (by norm_num))
      (by positivity) (by positivity)).trans
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right hs.first
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (Nat.cast_nonneg (α := ℝ) n))]
  obtain ⟨f,hf,hu,hh⟩ := Few.simultaneous_huge (centres P b) (through (frontEdges P b))
    (base ha ∅ θ).original (before ha θ) U P.lists
    (fun v _ => Nat.cast_le.mp ((front_geometry P b hn ht).degree v))
    h₂ (fun i _ => (P.exactLists i).ge) h₃
  exact ⟨f,⟨hf,hu⟩,hh⟩

include hn ht hr hc hd hs in
theorem small_input : FewInput ha r σ κ β θ η ξ (δ^2/4) := by
  obtain ⟨f,hf,hh⟩ := small_first ha hn ht hr hc hs
  let B := (Prefix.high P (top P r) δ).image f
  obtain ⟨D,hD⟩ := select ha B θ
  obtain ⟨F,hF,hl,hp⟩ := free_small (by omega) ht (hD.reduced ha hn ht) hr hf
    (hD.free ha) hs.cost hc
  refine ⟨F,B,D,Held.users (prior P r F),hF,hD,?_,?_⟩
  · refine ⟨hs.positive,?_,hs.fine,hs.gap,hs.lower,hs.upper,hs.light,hl.codegree,
      hl.volume hn hs.size hd,fun _ _ _ => by simp [Held.users],hh⟩
    linarith only [hc,mul_le_mul_of_nonneg_right hs.centres (Nat.cast_nonneg (α := ℝ) n)]
  intro x hx _
  exact pay (amount_pos ha x) le_rfl (by linarith only [hs.positive])
    ((hp x hx).trans (mul_le_mul_of_nonneg_right hs.final (Nat.cast_nonneg _)))

end
end ListEFL.Flow.Division
end FlowDivisionSmall
