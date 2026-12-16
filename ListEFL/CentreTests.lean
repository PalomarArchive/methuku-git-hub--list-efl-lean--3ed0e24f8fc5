module

public import ListEFL.SmallReserves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowSignals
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

/-- Expected weighted count in one column before source exclusions. -/
def signal (G : StarGraph H C) (D : V → I → Finset C)
    (u : V → ℝ) (x : V) (c : C) :=
  ∑ w, u w * (G.fibre D x c w).card

def massOn (G : StarGraph H C) (u : V → ℝ) (x : V) (R : Finset I) :=
  ∑ i ∈ R, u (G.other x i)

omit [Fintype C] [DecidableEq I] in
theorem signal_eq (G : StarGraph H C) (D : V → I → Finset C)
    (u : V → ℝ) (x : V) (c : C) :
    G.signal D u x c = G.massOn u x ((through H x).filter fun i => c ∈ D x i) := by
  unfold signal massOn
  rw [← sum_fiberwise_of_maps_to (g := G.other x) (t := univ) (fun i _ => mem_univ _)]
  apply sum_congr rfl
  intro w _
  have he : (((through H x).filter fun i => c ∈ D x i).filter fun i => G.other x i = w) =
      G.fibre D x c w := by simp only [fibre,filter_filter,and_comm]
  rw [he]
  refine le_antisymm ?_ ?_ <;>
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
  · exact sum_le_sum fun i hi => le_of_eq (congrArg u (mem_filter.mp hi).2.1.symm)
  exact sum_le_sum fun i hi => le_of_eq (congrArg u (mem_filter.mp hi).2.1)

omit [DecidableEq I] in
theorem signal_sum (G : StarGraph H C) (D : V → I → Finset C) (u : V → ℝ) (x : V) :
    ∑ c, G.signal D u x c =
      ∑ i ∈ through H x, (D x i).card*u (G.other x i) := by
  simp_rw [signal_eq,massOn,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSignals

section FlowSignalBounds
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

omit [DecidableEq I] in
theorem aggregate (hs : U₀ ⊆ through H x) (hu : ∀ w, 0 ≤ u w)
    (hd : ∀ i ∈ U₀, y ≤ ((D x i).card : ℝ)) (G : StarGraph H C) :
    y*G.massOn u x U₀ ≤ ∑ c, G.signal D u x c := by
  rw [signal_sum,massOn,mul_sum]
  refine le_trans (b := ∑ i ∈ U₀, (D x i).card*u (G.other x i)) (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (hu _)))
  exact fun i hi => mul_le_mul_of_nonneg_right (hd i hi) (hu _)

omit [DecidableEq I] [Fintype C] in
theorem individual (hs : ((through H x).filter fun i => c ∈ D x i) ⊆ U₀)
    (hl : ∀ w, y ≤ u w) (G : StarGraph H C) :
    G.signal D u x c +
      y*((U₀.card : ℝ) - ((through H x).filter fun i => c ∈ D x i).card) ≤
    G.massOn u x U₀ := by
  let R := (through H x).filter fun i => c ∈ D x i
  have hh := sum_sdiff hs (f := fun i => u (G.other x i))
  have hh' := sum_le_sum (s := U₀ \ R) fun i _ => hl (G.other x i)
  have he := congrArg ((↑) : ℕ → ℝ) (card_sdiff_add_card_eq_card hs)
  rw [Nat.cast_add] at he
  rw [sum_const,nsmul_eq_mul] at hh'
  rw [signal_eq,massOn,massOn]
  unfold R at hh'
  linarith only [hh,hh',congrArg (y*·) he]

omit [DecidableEq I] [Fintype C] [Fintype V] in
omit [Fintype I] [DecidableEq C] in
theorem mass_cap (hu : ∀ w, u w ≤ 1) (G : StarGraph H C) (x : V) (R : Finset I) :
    G.massOn u x R ≤ R.card := by
  simpa [massOn] using sum_le_sum (s := R) (fun i _ => hu (G.other x i))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSignalBounds

section FlowSignalGap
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

/-- The error includes losses at receivers before and after the
matching. The earlier assignment can only decrease a column. -/
structure Estimates (G : StarGraph H C) (D : V → I → Finset C) (u : V → ℝ)
    (p : V → C → V → ℝ) (g : V → ℕ) (N δ : ℝ) (x : V) : Prop where
  total : (∑ c, G.signal D u x c) ≤ N*(∑ c, G.ticket p x c) + δ*N*g x
  column : ∀ c, N*G.ticket p x c ≤ G.signal D u x c + δ*N

structure Gap (G : StarGraph H C) (D : V → I → Finset C) (u : V → ℝ)
    (g : V → ℕ) (N δ d : ℝ) (t : ℕ) (x : V) : Prop where
  charge : G.charge x ≤ g x
  rate : ∃ r : ℝ, (t : ℝ)*G.centres.card ≤ r ∧
    (∀ c, G.signal D u x c ≤ r) ∧
    r*G.charge x + (2*δ+10*d)*N*g x ≤ ∑ c, G.signal D u x c

omit [DecidableEq I] in
theorem Gap.good (h : G.Gap D u g N δ d t x) (he : G.Estimates D u p g N δ x)
    (hp : 0 < N) (hd : 0 ≤ δ) : G.charge x ≤ g x ∧
      ∃ r : ℝ, (t : ℝ)*G.centres.card ≤ N*r ∧
        (∀ c, G.ticket p x c ≤ r) ∧
        r*G.charge x + 10*d*g x ≤ ∑ c, G.ticket p x c := by
  obtain ⟨r,hy,hc,hs⟩ := h.rate
  have ha := h.charge
  refine ⟨ha,(r+δ*N)/N,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ hp.ne']
    exact hy.trans (le_add_of_nonneg_right (by positivity))
  · intro c
    rw [le_div_iff₀ hp,mul_comm]
    exact (he.column c).trans (add_le_add (hc c) le_rfl)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hp.ne']
  linarith only [he.total,hs,mul_le_mul_of_nonneg_left
    (Nat.cast_le (α := ℝ) |>.mpr ha) (mul_nonneg hd hp.le)]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSignalGap

section FlowSignalKinds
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

/-- Item 1. A fixed proportion of the positions in each column is
absent. This pays for the errors even when the charge is close to g. -/
structure AllRows (G : StarGraph H C) (D : V → I → Finset C) (u : V → ℝ)
    (g : V → ℕ) (N δ θ d : ℝ) (t : ℕ) (x : V) : Prop where
  high : (t : ℝ)*G.centres.card + θ/10*N ≤ G.massOn u x (through H x)
  upper : G.massOn u x (through H x) ≤ N
  min : ∀ w, 1/5 ≤ u w
  missing : ∀ c, θ/2*N ≤ ((through H x).card : ℝ) -
    ((through H x).filter fun i => c ∈ D x i).card
  rows : ∀ i ∈ through H x, (1-δ)*g x ≤ ((D x i).card : ℝ)
  cap : G.charge x ≤ g x
  fine : 3*δ+10*d ≤ θ/10

omit [DecidableEq I] in
theorem AllRows.gap (h : G.AllRows D u g N δ θ d t x) (hN : 0 ≤ N) (hd : 0 ≤ δ) :
    G.Gap D u g N δ d t x := by
  let W := G.massOn u x (through H x)
  have hh : (t : ℝ)*G.centres.card ≤ W-θ/10*N := le_sub_iff_add_le.mpr h.high
  refine ⟨h.cap,W-θ/10*N,hh,fun c => ?_,?_⟩
  · have he := individual (c := c) (D := D) (x := x) (filter_subset _ _) h.min G
    unfold W
    linarith only [he,h.missing c]
  have hx := aggregate (D := D) (Subset.refl (through H x)) (fun w => (by norm_num : (0:ℝ) ≤ 1/5).trans
    (h.min w)) h.rows G
  refine le_trans ?_ hx
  have hp : 0 ≤ W-θ/10*N := le_trans (by positivity) hh
  have hb := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h.cap) hp
  have hc := mul_le_mul_of_nonneg_right h.fine (mul_nonneg hN (Nat.cast_nonneg (α := ℝ) (g x)))
  have hu := mul_le_mul_of_nonneg_right h.upper (mul_nonneg hd (Nat.cast_nonneg (α := ℝ) (g x)))
  unfold W at *
  linarith only [hb,hc,hu]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSignalKinds

section FlowInternalSignal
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

/-- Item 2. At least t units of the row width remain after the full
charge, even without any saving in an individual column. -/
structure CentreRows (G : StarGraph H C) (D : V → I → Finset C) (u : V → ℝ)
    (g : V → ℕ) (N δ d : ℝ) (t : ℕ) (x : V) (R : Finset I) : Prop where
  sub : R ⊆ through H x
  high : (t : ℝ)*G.centres.card ≤ G.massOn u x R + δ*N
  upper : G.massOn u x R ≤ (t : ℝ)*G.centres.card
  pos : ∀ w, 0 ≤ u w
  mask : ∀ i ∈ through H x, i ∉ R → D x i = ∅
  rows : ∀ i ∈ R, (D x i).card = g x
  cap : G.charge x + t ≤ g x
  fine : (3*δ+10*d)*N*g x ≤ (t : ℝ)*G.centres.card*t

omit [DecidableEq I] in
theorem CentreRows.gap (h : G.CentreRows D u g N δ d t x U₀) :
    G.Gap D u g N δ d t x := by
  refine ⟨(Nat.le_add_right _ _).trans h.cap,_,le_rfl,fun c => ?_,?_⟩
  · have hs : ((through H x).filter fun i => c ∈ D x i) ⊆ U₀ := by
      intro i hi
      obtain ⟨hi,hc⟩ := mem_filter.mp hi
      by_contra hn
      rw [h.mask i hi hn] at hc
      exact notMem_empty _ hc
    exact le_trans (le_of_eq (signal_eq _ _ _ _ _)) ((sum_le_sum_of_subset_of_nonneg
      (f := fun i => u (G.other x i)) hs (fun _ _ _ => h.pos _)).trans h.upper)
  have hh := aggregate (D := D) (y := g x) h.sub h.pos
    (fun i hi => by rw [h.rows i hi]) G
  have hc : (G.charge x : ℝ) + t ≤ g x := by exact_mod_cast h.cap
  apply le_trans _ hh
  linarith only [h.fine,mul_le_mul_of_nonneg_right h.high (Nat.cast_nonneg (α := ℝ) (g x)),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ (t : ℝ)*G.centres.card by positivity)]

theorem from_estimates (ht : G.Tickets A p g n N) (hd : 0 ≤ δ)
    (he : ∀ x, 0 < G.deficit x → G.Estimates D u p g N δ x)
    (hf : ∀ x, 0 < G.deficit x → G.AllRows D u g N δ θ d t x ∨
      ∃ R, G.CentreRows D u g N δ d t x R) : G.SupplyTests g d n N t := by
  refine Or.inl ⟨A,p,ht,fun x hx => ?_⟩
  apply Gap.good (he := he x hx) (hp := ht.geometry.Np) (hd := hd)
  rcases hf x hx with h|⟨R,h⟩
  · exact h.gap ht.geometry.Np.le hd
  exact h.gap

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowInternalSignal

section FlowCentreRows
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

def towards (G : StarGraph H C) (x : V) (Y : Finset V) :=
  (through H x).filter fun i => G.other x i ∈ Y

def yieldAt (Y : Finset V) (δ : ℝ) (w : V) :=
  if w ∈ Y then 1-δ else 3/10

omit [Fintype C] [DecidableEq C] in
theorem towards_cap (hg : Geometry H 2 n N) (G : StarGraph H C) (x : V) (Y : Finset V) :
    ((G.towards x Y).card : ℝ) ≤ Y.card*(N/n : ℝ) := by
  have he := other_charge (v := x) (z := G.other x) hg
    (fun w => if w ∈ Y then (1:ℝ) else 0) (by intro w; split <;> norm_num)
    (fun _ hi => (G.both (through_iff.mp hi)).1)
    (fun _ hi => (G.both (through_iff.mp hi)).2.symm)
  simpa only [towards,← sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,
    univ_inter] using he

omit [Fintype C] [DecidableEq C] in
theorem towards_lower (hg : Geometry H 2 n N) (G : StarGraph H C) (x : V) (Y : Finset V) :
    ((through H x).card : ℝ) + Y.card*(N/n : ℝ) ≤ N + (G.towards x Y).card := by
  have he := towards_cap hg G x Yᶜ
  have hh : (G.towards x Y).card+(G.towards x Yᶜ).card = (through H x).card := by
    simp only [towards,mem_compl]
    exact card_filter_add_card_filter_not _
  have hu := congrArg ((↑) : ℕ → ℝ) hh
  rw [Nat.cast_add] at hu
  have hy : (Yᶜ.card : ℝ)+Y.card = Fintype.card V := by exact_mod_cast card_compl_add_card Y
  have hV := mul_le_mul_of_nonneg_right hg.vertices (div_nonneg hg.Np.le hg.np.le)
  rw [mul_div_cancel₀ _ hg.np.ne'] at hV
  rw [← hy,add_mul] at hV
  linarith only [hu,he,hV]

omit [Fintype V] [Fintype C] [DecidableEq C] [DecidableEq I] in
theorem mass_inside (G : StarGraph H C) (x : V) (Y : Finset V) (δ : ℝ) :
    G.massOn (yieldAt Y δ) x (G.towards x Y) = (G.towards x Y).card * (1-δ) := by
  unfold massOn
  rw [sum_congr rfl (show ∀ i ∈ G.towards x Y, yieldAt Y δ (G.other x i) = 1-δ
    from fun _ hi => ite_eq_left (mem_filter.mp hi).2),sum_const,nsmul_eq_mul]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowCentreRows

section FlowCentreMass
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

omit [Fintype V] [Fintype C] [DecidableEq C] [DecidableEq I] in
theorem mass_split (G : StarGraph H C) (x : V) (Y : Finset V) (δ : ℝ) :
    G.massOn (yieldAt Y δ) x (through H x) =
      (3/10)*((through H x).card : ℝ) + (G.towards x Y).card*(7/10-δ) := by
  have he (i) : yieldAt Y δ (G.other x i) =
      3/10 + if G.other x i ∈ Y then 7/10-δ else 0 := by
    unfold yieldAt
    split <;> ring
  unfold massOn
  simp_rw [he]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,towards]
  ring

structure DenseAt (G : StarGraph H C) (x : V) (η n N : ℝ) (t : ℕ) : Prop where
  geometry : Geometry H 2 n N
  size : N/n = t
  positive : 0 ≤ η
  small : η ≤ 1/2
  large : N ≤ (through H x).card + η*N

variable (hg : G.DenseAt x η n N t)
include hg
omit [Fintype C] [DecidableEq C]

theorem DenseAt.inside :
    (t : ℝ)*G.centres.card ≤ G.massOn (yieldAt G.centres η) x (G.towards x G.centres) +
      2*η*N ∧ G.massOn (yieldAt G.centres η) x (G.towards x G.centres) ≤
        (t : ℝ)*G.centres.card := by
  have hl := towards_lower hg.geometry G x G.centres
  have hu := towards_cap hg.geometry G x G.centres
  rw [hg.size] at hl hu
  have hc : ((G.towards x G.centres).card : ℝ) ≤ N :=
    le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (hg.geometry.degree _)
  rw [mass_inside]
  constructor
  · linarith only [hl,hg.large,mul_le_mul_of_nonneg_left hc hg.positive]
  linarith only [hu,mul_nonneg hg.positive (Nat.cast_nonneg (α := ℝ) (G.towards x G.centres).card)]

theorem DenseAt.all (hy : (t : ℝ)*G.centres.card + κ*N ≤ N) (hh : 10*η ≤ κ)
    (ht : θ ≤ κ) :
    (t : ℝ)*G.centres.card + θ/10*N ≤ G.massOn (yieldAt G.centres η) x (through H x) := by
  have hl := towards_lower hg.geometry G x G.centres
  rw [hg.size] at hl
  have hc : ((G.towards x G.centres).card : ℝ) ≤ N :=
    le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (hg.geometry.degree _)
  rw [mass_split]
  have hp := hg.geometry.Np.le
  linarith only [hl,hy,hg.large,mul_le_mul_of_nonneg_left hc hg.positive,
    mul_le_mul_of_nonneg_right hh hp,mul_le_mul_of_nonneg_right ht hp]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowCentreMass

section FlowWidth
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

def width (G : StarGraph H C) (k : ℕ) (x : V) := k - (G.frequent x).card
def common (G : StarGraph H C) (N θ : ℝ) (t : ℕ) (x : V) :=
  univ.filter fun c => N-t-θ*N ≤ ((G.bearing x c).card : ℝ)

omit [Fintype V] [Fintype C] [DecidableEq I] in
theorem charge_width (hx : 0 < G.deficit x)
    (hk : (through H x).card + (G.blocks x).card + t ≤ k) :
    G.charge x + t ≤ G.width k x := by
  have h₁ := card_sdiff_add_card_inter (G.frequent x) (G.blocks x)
  have h₂ := card_sdiff_add_card_inter (G.blocks x) (G.frequent x)
  rw [inter_comm] at h₂
  have hv := is_centre hx
  unfold charge width
  rw [deficit,ite_eq_left hv,demand] at hx ⊢
  omega

variable (hg : G.DenseAt x η n N t)
include hg
theorem DenseAt.missing (hs : η ≤ θ/2) (ht : θ ≤ 1)
    (ha : ∀ i ∈ through H x, D x i ⊆ G.original i \ G.common N θ t x) (c : C) :
    θ/2*N ≤ ((through H x).card : ℝ) - ((through H x).filter fun i => c ∈ D x i).card := by
  have hp := hg.geometry.Np.le
  by_cases he : c ∈ G.common N θ t x
  · rw [filter_eq_empty_iff.mpr (fun i hi hc => (mem_sdiff.mp (ha i hi hc)).2 he),
      card_empty,Nat.cast_zero]
    linarith only [hg.large,mul_le_mul_of_nonneg_right hs hp,mul_le_mul_of_nonneg_right ht hp]
  have hb : N-t-θ*N > ((G.bearing x c).card : ℝ) :=
    lt_of_not_ge (fun hh => he (mem_filter.mpr ⟨mem_univ _,hh⟩))
  have hh : ((through H x).filter fun i => c ∈ D x i) ⊆ G.bearing x c :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
      (mem_sdiff.mp (ha i (mem_filter.mp hi).1 (mem_filter.mp hi).2)).1⟩
  linarith only [hb,hg.large,Nat.cast_le (α := ℝ) |>.mpr (card_le_card hh),
    mul_le_mul_of_nonneg_right hs hp,Nat.cast_nonneg (α := ℝ) t]

omit [Fintype C] [DecidableEq C] in
theorem DenseAt.factor (w : V) : 1/5 ≤ yieldAt G.centres η w ∧ yieldAt G.centres η w ≤ 1 := by
  unfold yieldAt
  split <;> constructor <;> linarith only [hg.positive,hg.small]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowWidth

section FlowWidthTests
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
variable {D : V → I → Finset C} {u : V → ℝ} {β₀ δ μ y : ℝ}
    {U₀ : Finset I} {k : ℕ}

variable (hg : G.DenseAt x η n N t)
    (hk : (through H x).card + (G.blocks x).card + t ≤ k) (hx : 0 < G.deficit x)
include hg hk hx

theorem all_rows (hy : (t : ℝ)*G.centres.card + κ*N ≤ N) (hh : 10*η ≤ κ)
    (ht : θ ≤ κ) (hs : η ≤ θ/2) (ht' : θ ≤ 1) (he : 3*δ+10*d ≤ θ/10)
    (ha : ∀ i ∈ through H x, D x i ⊆ G.original i \ G.common N θ t x)
    (hw : ∀ i ∈ through H x, (1-δ)*G.width k x ≤ ((D x i).card : ℝ)) :
    G.AllRows D (yieldAt G.centres η) (G.width k) N δ θ d t x := by
  exact ⟨hg.all hy hh ht,(mass_cap (fun w => (hg.factor w).2) G x _).trans (hg.geometry.degree _),
    fun w => (hg.factor w).1,hg.missing hs ht' ha,hw,(Nat.le_add_right _ _).trans
      (charge_width hx hk),he⟩

omit [Fintype C] in
theorem centre_rows (hy : α*N ≤ (t : ℝ)*G.centres.card) (hh : 2*η ≤ δ)
    (hc : 0 ≤ 3*δ+10*d) (hf : (3*δ+10*d)*K ≤ α)
    (hw : (G.width k x : ℝ) ≤ K*t)
    (ha : ∀ i ∈ through H x, G.other x i ∉ G.centres → D x i = ∅)
    (he : ∀ i ∈ through H x, G.other x i ∈ G.centres → (D x i).card = G.width k x) :
    G.CentreRows D (yieldAt G.centres η) (G.width k) N δ d t x (G.towards x G.centres) := by
  have hp := hg.geometry.Np.le
  exact ⟨filter_subset _ _,hg.inside.1.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hh hp)),hg.inside.2,fun w => (by norm_num : (0:ℝ) ≤ 1/5).trans
    (hg.factor w).1,fun i hi hn => ha i hi (fun hm => hn (mem_filter.mpr ⟨hi,hm⟩)),
    fun i hi => he i (mem_filter.mp hi).1 (mem_filter.mp hi).2,charge_width hx hk,by
      linarith only [mul_le_mul_of_nonneg_left hw (mul_nonneg hc hp),
        mul_le_mul_of_nonneg_right hf (mul_nonneg hp (Nat.cast_nonneg (α := ℝ) t)),
        mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) t)]⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowWidthTests

section FlowChart
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {A : V → V → C → ℝ} {m : V → ℝ} {x w : V} {l : ℕ}
    {Z : Finset C} {b f : V → C → ℝ} {y : V → V → ℝ}

/-- Each test is indexed by a vertex. Values are divided by the
multiplicity, but have not been divided by the row width m. -/
structure Chart (A : V → V → C → ℝ) (m : V → ℝ) : Prop where
  pos : ∀ x w c, 0 ≤ A x w c
  unit : ∀ x w c, A x w c ≤ 1
  width : ∀ x, 0 < m x
  sum : ∀ x w, ∑ c, A x w c ≤ m x

def heavy (A : V → V → C → ℝ) (m : V → ℝ) (n N : ℝ) :=
  univ.filter fun c => ∃ x w, m x*n^4 < N*A x w c

variable (h : Chart A m)

include h in
omit [DecidableEq V] [DecidableEq C] in
omit [Fintype V] in
theorem Chart.sparse (hn : 0 < n) (hp : 0 < N) (x w : V) :
    ((↑((univ.filter fun c => m x*n^4 < N*A x w c).card)) : ℝ) ≤ N/n^4 := by
  let S := univ.filter fun c => m x*n^4 < N*A x w c
  have hb := (sum_le_univ_sum_of_nonneg (s := S) (h.pos x w)).trans (h.sum x w)
  have hc := (sum_le_sum (s := S) (f := fun _ => m x*n^4) (g := fun c => N*A x w c)
    (fun c hc => (mem_filter.mp hc).2.le))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hc
  apply (le_div_iff₀ (by positivity : 0 < n^4)).mpr
  apply le_of_mul_le_mul_left _ (h.width x)
  change m x*((S.card : ℝ)*n^4) ≤ m x*N
  linarith only [hc,mul_le_mul_of_nonneg_left hb hp.le]

include h in
omit [DecidableEq V] in
theorem Chart.heavy_bound (hn : 0 < n) (hp : 0 < N) (hv : (Fintype.card V : ℝ) ≤ n) :
    ((heavy A m n N).card : ℝ) ≤ N/n^2 := by
  let S := fun z : V × V => univ.filter fun c => m z.1*n^4 < N*A z.1 z.2 c
  have hs : heavy A m n N ⊆ univ.biUnion S := by
    intro c hc
    obtain ⟨x,w,hc⟩ := (mem_filter.mp hc).2
    exact mem_biUnion.mpr ⟨(x,w),mem_univ _,mem_filter.mpr ⟨mem_univ _,hc⟩⟩
  have hh := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  refine (hh.trans (sum_le_sum (fun z _ => h.sparse hn hp z.1 z.2))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (Nat.cast_nonneg _) hv)
    (by positivity : 0 ≤ N/n^4)).trans ?_
  exact le_of_eq (by field_simp)

end
end ListEFL.Flow.Matrix
end FlowChart

section FlowChartBound
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {A : V → V → C → ℝ} {m : V → ℝ} {x w : V} {l : ℕ}
    {Z : Finset C} {b f : V → C → ℝ} {y : V → V → ℝ}

variable {B : V → V → C → ℝ} {U₀ : Finset C}

def coeffAt (A : V → V → C → ℝ) (m : V → ℝ) (n N : ℝ) (x w : V) (c : C) :=
  if c ∈ heavy A m n N then 0 else A x w c/m x

variable (h : Chart A m)
include h

omit [DecidableEq V]
theorem Chart.coeff (hn : 0 < n) (hp : 0 < N) (x w : V) (c : C) :
    0 ≤ coeffAt A m n N x w c ∧ coeffAt A m n N x w c ≤ min 1 (n^4/N) := by
  unfold coeffAt
  split
  · exact ⟨le_rfl,le_min zero_le_one (by positivity)⟩
  rename_i hc
  have hx := h.width x
  have hb : N*A x w c ≤ m x*n^4 := le_of_not_gt fun hl =>
    hc (mem_filter.mpr ⟨mem_univ _,x,w,hl⟩)
  have ha : A x w c ≤ m x :=
    (single_le_sum (f := A x w) (fun c _ => h.pos x w c) (mem_univ c)).trans (h.sum _ _)
  refine ⟨div_nonneg (h.pos _ _ _) hx.le,le_min ((div_le_one hx).mpr ha) ?_⟩
  rw [div_le_div_iff₀ hx hp]
  linarith only [hb]

theorem Chart.coeff_sum (x w : V) (n N : ℝ) : ∑ c, coeffAt A m n N x w c ≤ 1 := by
  refine le_trans (b := ∑ c, A x w c/m x) (sum_le_sum ?_) ?_
  · intro c _
    unfold coeffAt
    split
    · exact div_nonneg (h.pos _ _ _) (h.width _).le
    exact le_rfl
  rw [← sum_div]
  exact (div_le_one (h.width _)).mpr (h.sum _ _)

theorem Chart.ratio_bound (hn : 0 < n) (hp : 0 < N)
    (hb : ∀ x w c, 0 ≤ B x w c ∧ B x w c ≤ 1) (x w : V) :
    (∑ c, |coeffAt A m n N x w c * B x w c|) ≤ 1 ∧
    ∀ c, |coeffAt A m n N x w c * B x w c| ≤ min 1 (n^4/N) := by
  have hu (c) : |coeffAt A m n N x w c * B x w c| ≤ coeffAt A m n N x w c := by
    have hl := (h.coeff hn hp x w c).1
    rw [abs_of_nonneg (mul_nonneg hl (hb _ _ _).1)]
    exact mul_le_of_le_one_right hl (hb _ _ _).2
  exact ⟨(sum_le_sum (fun c _ => hu c)).trans (h.coeff_sum _ _ _ _),
    fun c => (hu c).trans (h.coeff hn hp x w c).2⟩

end
end ListEFL.Flow.Matrix
end FlowChartBound

section FlowChartTasks
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {A : V → V → C → ℝ} {m : V → ℝ} {x w : V} {l : ℕ}
    {Z : Finset C} {b f : V → C → ℝ} {y : V → V → ℝ}

variable {B : V → V → C → ℝ} {U₀ : Finset C}

def observe (A B : V → V → C → ℝ) (f : V → C → ℝ) (x : V) (c : C) :=
  ∑ w, A x w c * B x w c * f w c
def measureAll (A B : V → V → C → ℝ) (m : V → ℝ) (n N : ℝ)
    (f : V → C → ℝ) (x : V) :=
  ∑ w, ∑ c, coeffAt A m n N x w c * B x w c * f w c

structure Reads (A B : V → V → C → ℝ) (m : V → ℝ) (n N d r : ℝ)
    (f b : V → C → ℝ) (Z : Finset C) : Prop where
  columns : ∀ x c, c ∉ Z → |observe A B b x c - observe A B f x c| ≤ 30*d*r*n
  totals : ∀ x, |measureAll A B m n N b x - measureAll A B m n N f x| ≤ 32*d*r*n

theorem test_chart [Nontrivial V] (G : Geometry H r n N)
    (hc : (Fintype.card C : ℝ) ≤ n*N) (hr : 1 ≤ r) (h : Chart A m)
    (hb : ∀ x w c, 0 ≤ B x w c ∧ B x w c ≤ 1) (W : I → C → ℝ) (d : ℝ) :
    Task H W n N d 5 (fun T Z => Reads A B m n N d r (margin H W) (indicator H T) Z) := by
  have hn : 1 ≤ n := by linarith only [G.order]
  have hp := G.Np
  have hh := G.np
  have h₁ : ((univ : Finset (V × C)).card : ℝ) ≤ N*n^4 := by
    rw [card_univ,Fintype.card_prod,Nat.cast_mul]
    refine (mul_le_mul G.vertices hc (Nat.cast_nonneg _) hh.le).trans ?_
    rw [show n*(n*N) = N*n^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn (by decide)) hp.le
  have h₂ : ((univ : Finset V).card : ℝ) ≤ N^4 := by
    rw [card_univ]
    exact (G.vertices.trans G.size).trans (le_self_pow₀ (hn.trans G.size) (by decide))
  have h₃ : N*min 1 (n^4/N) ≤ n^4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le).trans_eq (mul_div_cancel₀ _ hp.ne')
  have hs := test_names (H := H) (d := d) W hp.le h₁ hr G.vertices G.rank
    (fun _ => univ) Prod.snd (fun j w => A j.1 w j.2 * B j.1 w j.2) (by
      intro j _ w
      rw [abs_of_nonneg (mul_nonneg (h.pos _ _ _) (hb _ _ _).1)]
      exact (mul_le_of_le_one_right (h.pos _ _ _) (hb _ _ _).2).trans (h.unit _ _ _))
  have ht := test_arrays (H := H) (d := d) W hn G.size le_rfl h₂ hr G.vertices G.rank
    (fun _ => univ) (fun x w c => coeffAt A m n N x w c * B x w c)
    (fun x _ w => (h.ratio_bound hh hp hb x w).1) (by positivity : 0 < min 1 (n^4/N))
    (min_le_left _ _) h₃ (fun x _ w => (h.ratio_bound hh hp hb x w).2)
  apply (hs.join ht G.order G.size).map
  rintro T Z ⟨hu,hv⟩
  refine ⟨fun x c hZ => ?_,fun x => ?_⟩
  · simpa only [observe,margin,indicator,free_all] using hu (x,c) (mem_univ _) hZ
  simpa only [measureAll,margin,indicator,free_all] using hv x (mem_univ _)

end
end ListEFL.Flow.Matrix
end FlowChartTasks

section FlowChartError
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {A : V → V → C → ℝ} {m : V → ℝ} {x w : V} {l : ℕ}
    {Z : Finset C} {b f : V → C → ℝ} {y : V → V → ℝ}

variable {B : V → V → C → ℝ} {U₀ : Finset C}

def report (B : V → V → C → ℝ) (f b : V → C → ℝ) (Z : Finset C) (x w : V) (c : C) :=
  B x w c * (if c ∈ Z then f w c else b w c)

def scoreAt (A B : V → V → C → ℝ) (x : V) (c : C) :=
  ∑ w, A x w c * B x w c

structure ChartData (A B : V → V → C → ℝ) (m : V → ℝ) (n N : ℝ)
    (f b : V → C → ℝ) : Prop where
  chart : Chart A m
  order : 0 < n
  size : 0 < N
  coeff : ∀ x w c, 0 ≤ B x w c ∧ B x w c ≤ 1
  first : ∀ w c, 0 ≤ f w c ∧ f w c ≤ 1
  second : ∀ w c, 0 ≤ b w c ∧ b w c ≤ 1
  same : ∀ c ∈ heavy A m n N, ∀ w, f w c = b w c

variable (h : ChartData A B m n N f b)
include h
omit [DecidableEq V]
theorem ChartData.cell (Z : Finset C) (x w : V) (c : C) :
    A x w c * B x w c * f w c - A x w c * report B f b Z x w c ≤
    m x*(coeffAt A m n N x w c * B x w c * f w c -
      coeffAt A m n N x w c * B x w c * b w c) +
      (if c ∈ Z then m x*(n^4/N) else 0) := by
  have hp := h.chart.width x
  have hn := h.size
  have he : 0 ≤ if c ∈ Z then m x*(n^4/N) else 0 := by split <;> positivity
  unfold report
  by_cases hh : c ∈ heavy A m n N
  · rw [h.same c hh w,ite_self,mul_assoc,sub_self,sub_self,mul_zero,zero_add]
    exact he
  by_cases hz : c ∈ Z
  · rw [ite_eq_left hz,ite_eq_left hz,mul_assoc,sub_self]
    have ha := (h.chart.coeff h.order h.size x w c).1
    have hb := mul_nonneg ha (h.coeff x w c).1
    have hu := ((mul_le_of_le_one_right hb (h.second w c).2).trans
      (mul_le_of_le_one_right ha (h.coeff x w c).2)).trans
        ((h.chart.coeff h.order h.size x w c).2.trans (min_le_right _ _))
    linarith only [mul_nonneg hp.le (mul_nonneg hb (h.first w c).1),mul_le_mul_of_nonneg_left hu hp.le]
  rw [ite_eq_right hz,ite_eq_right hz]
  simp only [coeffAt,ite_eq_right hh]
  apply le_of_eq
  field_simp
  ring

theorem ChartData.sum_error (Z : Finset C) (x : V) :
    (∑ c, observe A B f x c) - (∑ c, scoreAt A (report B f b Z) x c) ≤
    m x*(measureAll A B m n N f x - measureAll A B m n N b x) +
      Fintype.card V*((Z.card : ℝ)*(m x*(n^4/N))) := by
  have he := sum_le_sum (s := univ) (fun w _ =>
    sum_le_sum (s := univ) (fun c _ => h.cell Z x w c))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter,
    sum_const,nsmul_eq_mul,card_univ] at he
  unfold scoreAt observe
  rw [sum_comm, sum_comm (s := (univ : Finset C))]
  refine le_trans he ?_
  unfold measureAll
  exact le_of_eq (by ring)

end
end ListEFL.Flow.Matrix
end FlowChartError

section FlowChartControl
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {A : V → V → C → ℝ} {m : V → ℝ} {x w : V} {l : ℕ}
    {Z : Finset C} {b f : V → C → ℝ} {y : V → V → ℝ}

variable {B : V → V → C → ℝ} {U₀ : Finset C}

structure Control (A B : V → V → C → ℝ) (m : V → ℝ) (y : V → V → ℝ)
    (n ε : ℝ) : Prop where
  nonneg : ∀ x w c, 0 ≤ B x w c
  bound : ∀ x w c, B x w c ≤ 1
  each : ∀ x c, scoreAt A B x c ≤ scoreAt A (fun x w _ => y x w) x c + ε*n
  combined : ∀ x, (∑ c, scoreAt A (fun x w _ => y x w) x c) ≤
    (∑ c, scoreAt A B x c) + ε*n*m x

omit [DecidableEq V] [Fintype C] [DecidableEq C] in
theorem expected (A : V → V → C → ℝ) (he : ∀ x w c, B x w c * f w c = y x w) (x : V) (c : C) :
    observe A B f x c = scoreAt A (fun x w _ => y x w) x c := by
  unfold observe scoreAt
  simp_rw [mul_assoc,he]

omit [DecidableEq V] in
theorem ChartData.control (h : ChartData A B m n N f b)
    (he : ∀ x w c, B x w c * f w c = y x w)
    (hr : Reads A B m n N d r f b Z)
    (hV : (Fintype.card V : ℝ) ≤ n)
    (hd : 0 ≤ d) (hr' : 0 ≤ r) (hu : 32*d*r+η ≤ ε)
    (hz : (Z.card : ℝ)*(n^4/N) ≤ η) :
    Control A (report B f b Z) m y n ε := by
  have hn := h.order
  have hp := h.size
  have hη : 0 ≤ η := le_trans (by positivity) hz
  have hd' : 0 ≤ d*r := by positivity
  have hε : 30*d*r*n ≤ ε*n := mul_le_mul_of_nonneg_right (by linarith only [hu,hd',hη]) hn.le
  constructor
  · intro x w c
    unfold report
    apply mul_nonneg (h.coeff _ _ _).1
    split
    · exact (h.first _ _).1
    exact (h.second _ _).1
  · intro x w c
    unfold report
    refine (mul_le_of_le_one_right (h.coeff _ _ _).1 ?_).trans (h.coeff _ _ _).2
    split
    · exact (h.first _ _).2
    exact (h.second _ _).2
  · intro x c
    rw [← expected A he]
    by_cases hc : c ∈ Z
    · have hx : scoreAt A (report B f b Z) x c = observe A B f x c := by
        simp [scoreAt,observe,report,hc,mul_assoc]
      rw [hx]
      exact le_add_of_nonneg_right (le_trans (by positivity) hε)
    have hx : scoreAt A (report B f b Z) x c = observe A B b x c := by
      simp [scoreAt,observe,report,hc,mul_assoc]
    rw [hx]
    linarith only [(abs_le.mp (hr.columns x c hc)).2,hε]
  intro x
  have hm := h.chart.width x
  have ht := h.sum_error Z x
  simp_rw [expected A he] at ht
  have h₁ := mul_le_mul hV hz (by positivity) hn.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp (hr.totals x)).1 hm.le
  linarith only [ht,h₂,mul_le_mul_of_nonneg_right h₁ hm.le,
    mul_le_mul_of_nonneg_right hu (mul_nonneg hn.le hm.le)]

end
end ListEFL.Flow.Matrix
end FlowChartControl

section FlowChartMatching
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {A : V → V → C → ℝ} {m : V → ℝ} {x w : V} {l : ℕ}
    {Z : Finset C} {b f : V → C → ℝ} {y : V → V → ℝ}

variable {B : V → V → C → ℝ} {U₀ : Finset C}

def scaled (y : V → V → ℝ) (f : V → C → ℝ) (x w : V) (c : C) := y x w / f w c

def Avoid (B : V → V → C → ℝ) (U : V → Finset C) :=
  ∀ x w c, c ∈ U w → B x w c = 0

omit [Fintype V] in
theorem avoid_report (ht : Repair.Matching (edge H) T) (he : ∀ e ∈ T, e.2 ∉ Z)
    (B : V → V → C → ℝ) (f : V → C → ℝ) :
    Avoid (report B f (indicator H T) Z) (taken H T) := by
  intro x w c hc
  obtain ⟨i,hv,hi⟩ := taken_iff.mp hc
  have hz : c ∉ Z := he _ hi
  rw [report,ite_eq_right hz,indicator_iff ht,ite_eq_left (show ∃ j, w ∈ H j ∧ (j,c) ∈ T from
    ⟨i,hv,hi⟩),mul_zero]

omit [Fintype C] [Fintype V] in
theorem margin_untouched (ht : Repair.Matching (edge H) T) (he : ∀ e ∈ T, 0 < weight W e)
    (hc : ∀ i, W i c = 0) (w : V) : margin H W w c = indicator H T w c := by
  have hh : ¬∃ j, w ∈ H j ∧ (j,c) ∈ T := by
    rintro ⟨i,_,hi⟩
    have ha : 0 < W i c := he _ hi
    exact ha.ne (hc i).symm
  rw [indicator_iff ht,ite_eq_right hh]
  simp [margin,column,hc]

/-- Simultaneous nonuse tests on the earlier matching. Any exceptional
colour has been omitted from the matching and so can use its target
weight directly. -/
theorem test_control [Nontrivial V] (G : Geometry H r n N)
    (hc : (Fintype.card C : ℝ) ≤ n*N) (hr : 1 ≤ r) (h : Chart A m)
    (hw : Weights H W K N) (hd : 0 ≤ d)
    (hp : ∀ w c, 0 < margin H W w c)
    (hu : ∀ x w, 0 ≤ y x w) (hy : ∀ x w c, y x w ≤ margin H W w c)
    (hh : ∀ c ∈ heavy A m n N, ∀ i, W i c = 0) :
    Task H W n N d 5 (fun T Z => ∃ B, Avoid B (taken H T) ∧
      Control A B m y n (32*d*r + Z.card*(n^4/N))) := by
  let B := scaled y (margin H W)
  have hb (x w : V) (c : C) : 0 ≤ B x w c ∧ B x w c ≤ 1 :=
    ⟨div_nonneg (hu x w) (hp w c).le,(div_le_one (hp w c)).mpr (hy _ _ _)⟩
  apply (test_chart G hc hr h hb W d).with_matching.map
  rintro T Z ⟨ht,he,h₁⟩
  have hx : ChartData A B m n N (margin H W) (indicator H T) := by
    refine ⟨h,G.np,G.Np,hb,fun w c => ⟨(hp _ _).le,?_⟩,indicator_range ht,
      fun _ hu => margin_untouched ht (fun e he' => (he e he').1) (hh _ hu)⟩
    exact sub_le_self _ (sum_nonneg fun i _ => hw.nonneg i c)
  refine ⟨_,avoid_report ht (fun e he' => (he e he').2) B (margin H W),
    hx.control ?_ h₁ G.vertices hd (zero_le_one.trans hr) le_rfl le_rfl⟩
  exact fun x w c => div_mul_cancel₀ _ (hp w c).ne'

end
end ListEFL.Flow.Matrix
end FlowChartMatching

section FlowChartDebit
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

variable {A : V → V → C → ℝ} {m : V → ℝ} {x w : V} {l : ℕ}
    {Z : Finset C} {b f : V → C → ℝ} {y : V → V → ℝ}

variable {B : V → V → C → ℝ} {U₀ : Finset C}

def debit (A : V → V → C → ℝ) (U : V → Finset C) (x : V) :=
  ∑ w, ∑ c ∈ U w, A x w c

def omitUsed (B : V → V → C → ℝ) (U : V → Finset C) (x w : V) (c : C) :=
  if c ∈ U w then 0 else B x w c

structure EntryTest (A B : V → V → C → ℝ) (m : V → ℝ) (y : V → V → ℝ)
    (n ε : ℝ) (x : V) : Prop where
  each : ∀ c, scoreAt A B x c ≤ scoreAt A (fun x w _ => y x w) x c + ε*n
  combined : (∑ c, scoreAt A (fun x w _ => y x w) x c) ≤
    (∑ c, scoreAt A B x c) + ε*n*m x

variable {U₀' U₁ U₂ : V → Finset C} (h : Chart A m) (hb : Control A B m y n ε)
omit [DecidableEq V]

omit [Fintype C] [Fintype V] in
theorem omit_avoid (B : V → V → C → ℝ) (U : V → Finset C) : Avoid (omitUsed B U) U :=
  fun _ _ _ hc => ite_eq_left hc

include h hb in
theorem debit_error (ha : Avoid B U₁) (hs : ∀ w, U₀' w ⊆ U₁ w ∪ U₂ w) (x : V) :
    ∑ c, scoreAt A B x c ≤ (∑ c, scoreAt A (omitUsed B U₀') x c) + debit A U₂ x := by
  unfold scoreAt debit
  rw [sum_comm,sum_comm (s := (univ : Finset C)),← sum_add_distrib]
  apply sum_le_sum
  intro w _
  rw [← univ_inter (U₂ w),← sum_ite_mem,← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  have he : 0 ≤ if c ∈ U₂ w then A x w c else 0 := by
    split
    · exact h.pos _ _ _
    exact le_rfl
  unfold omitUsed
  split
  · rename_i hc
    rw [mul_zero,zero_add]
    rcases mem_union.mp (hs _ hc) with hh|hh
    · rwa [ha _ _ _ hh,mul_zero]
    rw [ite_eq_left hh]
    exact mul_le_of_le_one_right (h.pos _ _ _) (hb.bound _ _ _)
  exact le_add_of_nonneg_right he

include hb in
theorem omit_range (U : V → Finset C) (x w : V) (c : C) :
    0 ≤ omitUsed B U x w c ∧ omitUsed B U x w c ≤ 1 := by
  unfold omitUsed
  split
  · exact ⟨le_rfl,zero_le_one⟩
  exact ⟨hb.nonneg _ _ _,hb.bound _ _ _⟩

include h hb in
theorem cut_control (ha : Avoid B U₁) (hs : ∀ w, U₀' w ⊆ U₁ w ∪ U₂ w)
    (hn : 0 ≤ n) (hd : ε ≤ d) (hl : debit A U₂ x ≤ (d-ε)*n*m x) :
    EntryTest A (omitUsed B U₀') m y n d x := by
  constructor
  · intro c
    have he : scoreAt A (omitUsed B U₀') x c ≤ scoreAt A B x c := by
      apply sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (h.pos x w c)
      unfold omitUsed
      split
      · exact hb.nonneg x w c
      exact le_rfl
    exact he.trans ((hb.each x c).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hn)))
  linarith only [debit_error h hb ha hs x,hb.combined x,hl]

end
end ListEFL.Flow.Matrix
end FlowChartDebit
