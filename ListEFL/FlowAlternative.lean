module

public import ListEFL.PreliminaryColouring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowTuning
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}

structure ColourScales (κ θ : ℝ) where
  z : ℝ
  δ : ℝ
  ζ : ℝ
  u : ℝ
  q : ℝ
  ν : ℝ
  L : ℝ
  d₁ : ℝ
  d₂ : ℝ
  ε₁ : ℝ
  ε₂ : ℝ
  ξ₁ : ℝ
  ξ₂ : ℝ
  B : ℝ
  pos : 0 < B
  prices : 0 < z
  cut : 0 < δ
  users : δ ≤ ζ
  cap : 12*ζ ≤ κ/100
  short₁ : 0 < d₁
  short₂ : 0 < d₂
  bound₁ : d₁ ≤ δ
  bound₂ : d₂ ≤ δ
  rate : 32*δ ≤ z
  rate₁ : 32*d₁ ≤ ε₁
  rate₂ : 32*d₂ ≤ ε₂
  low₁ : 0 < ξ₁
  low₂ : 0 < ξ₂
  high₁ : 100*ξ₁ ≤ κ
  high₂ : 100*ξ₂ ≤ κ
  positive : 0 < u
  fine : u ≤ Prefix.prefixLimit
  limit : 16*u ≤ z*δ^2
  margin : 0 < q
  step : 3*q ≤ u
  few : ∀ b η : ℝ, 0 < b → b ≤ B → 0 ≤ η → η ≤ b → Small b θ η ξ₁ δ d₁ ε₁ ν
  many : ∀ b η : ℝ, 0 < b → b ≤ B → 0 ≤ η → η ≤ b → Many b θ η ξ₂ δ d₂ z ε₂ L ν
  prefixPrice : ∀ η : ℝ, η ≤ B → 3*(15*z+2*η)+10*ξ₂ ≤ θ/10

theorem price_scales (hz : 0 < z) (hd : 0 < δ) (hθ : 0 < θ)
    (hk : θ ≤ κ) (ht : 1000*z ≤ θ) (hs : δ^2 ≤ θ) :
    ∃ ξ₁ ε₁ d₁ ν L ξ₂ d₂ : ℝ,
      0 < ξ₁ ∧ 100*ξ₁ ≤ κ ∧ 0 < d₁ ∧ d₁ ≤ δ ∧ 32*d₁ ≤ ε₁ ∧
      0 < ξ₂ ∧ 100*ξ₂ ≤ κ ∧ 0 < d₂ ∧ d₂ ≤ δ ∧ 32*d₂ ≤ ξ₂ ∧
      ∃ B : ℝ, 0 < B ∧
      (∀ b η : ℝ, 0 < b → b ≤ B → 0 ≤ η → η ≤ b → Small b θ η ξ₁ δ d₁ ε₁ ν) ∧
      (∀ b η : ℝ, 0 < b → b ≤ B → 0 ≤ η → η ≤ b → Many b θ η ξ₂ δ d₂ z ξ₂ L ν) ∧
      ∀ η : ℝ, η ≤ B → 3*(15*z+2*η)+10*ξ₂ ≤ θ/10 := by
  let ξ₁ := δ^2/1000
  let ε₁ := ξ₁/20
  let d₁ := min δ (ε₁/32)
  have hp : 0 < ξ₁ := by unfold ξ₁; positivity
  have he : 0 < ε₁ := by unfold ε₁; positivity
  have h₁ : 0 < d₁ := lt_min hd (by positivity)
  have h₂ : 100*ξ₁ ≤ κ := by unfold ξ₁; linarith only [hs,hθ,hk]
  have hv : ∃ ν : ℝ, 0 < ν ∧ ν ≤ ξ₁/3000 ∧
      (2/δ^2)*(4*ν) ≤ 2*ξ₁ ∧ (2/d₁^2)*(2*ν) ≤ ε₁ := by
    refine ⟨min (ξ₁/3000) (min (2*ξ₁/(2/δ^2)/4) (ε₁/(2/d₁^2)/2)),by positivity,
      min_le_left _ _,?_,?_⟩
    · rw [mul_comm (2/δ^2),← le_div_iff₀ (by positivity),mul_comm 4,
        ← le_div_iff₀ (by norm_num)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    rw [mul_comm (2/d₁^2),← le_div_iff₀ (by positivity),mul_comm 2,
      ← le_div_iff₀ (by norm_num)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ν,hν,hν',hf,hg⟩ := hv
  let L := (2/δ^2)/z
  have hl : 0 < L := by unfold L; positivity
  let ξ₂ := min z (ν/L/100)
  let d₂ := min δ (ξ₂/32)
  have hi : 0 < ξ₂ := lt_min hz (by positivity)
  have ha : ξ₂ ≤ z := min_le_left _ _
  have hj : 0 < d₂ := lt_min hd (by positivity)
  obtain ⟨B,hB,hb₁,hb₂,hb₃,hb₄⟩ : ∃ B : ℝ, 0 < B ∧ B ≤ ξ₁/8 ∧ B ≤ θ/4 ∧
      B ≤ ξ₂/4 ∧ B ≤ ξ₂*d₂/2 := by
    refine ⟨min (ξ₁/8) (min (θ/4) (min (ξ₂/4) (ξ₂*d₂/2))),by positivity,?_⟩
    simp only [← le_min_iff,le_refl]
  refine ⟨ξ₁,ε₁,d₁,ν,L,ξ₂,d₂,hp,h₂,h₁,min_le_left _ _,?_,hi,?_,hj,min_le_left _ _,?_,
    B,hB,?_,?_,?_⟩
  · linarith only [show d₁ ≤ ε₁/32 from min_le_right _ _]
  · linarith only [ha,ht,hk,hθ]
  · linarith only [show d₂ ≤ ξ₂/32 from min_le_right _ _]
  · intro b η _ hb _ hη
    refine ⟨hp,hd,hν',?_,?_,?_,?_,?_,?_,hf,hg⟩
    · linarith only [hb,hb₁,hp]
    · linarith only [hb,hb₂]
    · unfold ξ₁; linarith only [sq_nonneg δ]
    · linarith only [hs]
    · linarith only [hη,hb,hb₁]
    unfold ε₁; linarith only [hp]
  · intro b η _ hb h₀ hη
    refine ⟨hz,hi,ha,hl,?_,h₀,?_,?_,hi.le,?_,?_,?_⟩
    · exact (div_le_iff₀' hz).mp (le_refl L)
    · linarith only [hη,hb,hb₃,hi]
    · linarith only [ha,ht,hθ]
    · apply (le_div_iff₀ hl).mp
      linarith only [show ξ₂ ≤ ν/L/100 from min_le_right _ _,hi]
    · linarith only [hb,hb₃]
    linarith only [hb,hb₄]
  intro η hη
  linarith only [hη,hb₃,ha,ht,hθ]

end
end ListEFL.Flow.Division
end FlowTuning

section FlowColourScales
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}

theorem colour_scales (hk : θ ≤ κ) (hθ : 0 < θ) (hu : θ ≤ 1) :
    Nonempty (ColourScales κ θ) := by
  let z := θ/10000
  let δ := z/100
  have hz : 0 < z := by unfold z; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hh : 1000*z ≤ θ := by unfold z; linarith only [hθ]
  have hδ : 32*δ ≤ z := by unfold δ; linarith only [hz]
  have hr : δ^2 ≤ θ := by
    rw [sq]
    exact (mul_le_of_le_one_right hd.le (by linarith only [hδ,hh,hu])).trans
      (by linarith only [hδ,hh,hθ])
  obtain ⟨ξ₁,ε₁,d₁,ν,L,ξ₂,d₂,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,B,hB,hf,hm,hp⟩ :=
    price_scales hz hd hθ hk hh hr
  let u := min Prefix.prefixLimit (z*δ^2/16)
  have h₀ : 0 < u := lt_min Prefix.prefixLimit_pos (by positivity)
  have h₁₁ : 16*u ≤ z*δ^2 :=
    (le_div_iff₀' (by norm_num : (0:ℝ)<16)).mp (min_le_right _ _)
  exact ⟨⟨z,δ,δ,u,u/4,ν,L,d₁,d₂,ε₁,ξ₂,ξ₁,ξ₂,B,hB,hz,hd,le_rfl,
    by linarith only [hδ,hh,hk,hθ],h₃,h₈,h₄,h₉,hδ,h₅,h₁₀,h₁,h₆,h₂,h₇,h₀,
    min_le_left _ _,h₁₁,by positivity,by linarith only [h₀],hf,hm,hp⟩⟩

namespace ColourScales

def survival (p : ColourScales κ θ) := Prefix.start p.q / 10
def tolerance (p : ColourScales κ θ) := min p.ξ₁ p.ξ₂

variable (p : ColourScales κ θ)
theorem tiny : 12*p.u < 1 := by
  have hh := p.fine.trans Prefix.prefixLimit_small
  unfold Prefix.slackSize at hh
  linarith only [hh]

theorem slim : p.q ≤ 1/4 := by linarith only [p.tiny,p.step]

theorem positive_survival : 0 < p.survival :=
  div_pos (Prefix.start_pos p.margin) (by norm_num)

theorem short : Prefix.start p.q ≤ 1 := by
  have h₁ : p.q ≤ 1 := by linarith only [p.slim]
  exact (mul_le_of_le_one_right p.margin.le (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (div_nonneg (by norm_num) p.margin.le)))).trans h₁

theorem unit_survival : p.survival ≤ 1 := by
  unfold survival; linarith only [p.short]

theorem positive_tolerance : 0 < p.tolerance := lt_min p.low₁ p.low₂
theorem pos₁ : 0 < p.ε₁ := by linarith only [p.short₁,p.rate₁]
theorem pos₂ : 0 < p.ε₂ := by linarith only [p.short₂,p.rate₂]

end ColourScales

end
end ListEFL.Flow.Division
end FlowColourScales

section FlowColourTier
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}
variable {p : ColourScales κ θ}
    {a₀ : Ends (part P (graphs P))}
    (ha : facing a₀ (centres P b))
    (hn : 200000000000000 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (hb : 0 < b) (hg : b ≤ p.B) (hη : 0 ≤ η) (hl : η ≤ b)

structure Tier (P : Instance n t) (r q ζ ε δ : ℝ) : Prop where
  tight : ((Prefix.high P (top P r) δ).card:ℝ) ≤ q*(t*n:ℕ)
  budget : ∀ A : Fin n → Fin n → P.Colour → ℝ, Chart A (fun _ => 1) →
    Prefix.Budget P (top P r) A δ ζ q ε r

theorem high_cap (hn : 1 ≤ n) (hd : 0 < δ) (hh : (2/δ^2)/q ≤ n) (hq : 0 < q)
    (P : Instance n t) (r : ℝ) :
    ((Prefix.high P (top P r) δ).card:ℝ) ≤ q*(t*n:ℕ) := by
  rw [Nat.cast_mul]
  have he := mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mp hh) (Nat.cast_nonneg (α := ℝ) t)
  exact (Prefix.size_high hn hd P _).trans (by linarith only [he])

theorem tier (hq : 0 < q) (he : 0 < ε) (hd : 0 < δ) (ht : 32*δ ≤ ε) (hz : δ ≤ ζ) :
    ∃ M : ℝ, ∀ {n t : ℕ} {r : ℝ}, 1 ≤ n → 1 ≤ t → M ≤ n → M ≤ r →
      ∀ P : Instance n t, Tier P r q ζ ε δ := by
  obtain ⟨k,hk⟩ := Prefix.rate hq he hd ht
  have hp := hd.trans_le hz
  refine ⟨max (max k ((2/δ^2)/q)) (max (4/(q*ε)) (2/(ζ*q))),?_⟩
  intro n t r hn ht' hm hr P
  obtain ⟨hk',hu⟩ := max_le_iff.mp (max_le_iff.mp hm).1
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (max_le_iff.mp hr).2
  refine ⟨high_cap hn hd hu hq P r,fun A hA =>
    ⟨hn,ht',hz,hA,hk n hk',fun i hi => (mem_top.mp hi).le,?_,?_⟩⟩
  · exact (div_le_iff₀ (by positivity)).mp h₁
  rw [mul_assoc]; exact (div_le_iff₀ (by positivity)).mp h₂

end
end ListEFL.Flow.Division
end FlowColourTier

section FlowColourReady
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}
variable {p : ColourScales κ θ}
    {a₀ : Ends (part P (graphs P))}
    (ha : facing a₀ (centres P b))
    (hn : 200000000000000 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (hb : 0 < b) (hg : b ≤ p.B) (hη : 0 ≤ η) (hl : η ≤ b)

structure ColourReady (P : Instance n t) (p : ColourScales κ θ) (r β : ℝ) : Prop where
  rank : 2 ≤ r
  step : 2 ≤ p.q*(t*n:ℕ)
  gap : 1 ≤ p.u*(r-1)
  names : p.z ≤ β*n
  mass : 16 ≤ p.δ^2*n
  cut : 2 ≤ p.δ*n
  incidence : 4 ≤ p.d₂*n
  small : ((Prefix.high P (top P r) p.δ).card:ℝ) ≤ β*(t*n:ℕ)
  sample : Prefix.Samples P
  track : Prefix.Trackable (t*n:ℕ) (Prefix.start p.q/8)
  all : Tier P r p.q p.ζ p.z p.δ
  few : Tier P r p.q p.ζ p.ε₁ p.d₁
  many : Tier P r p.q p.ζ p.ε₂ p.d₂

theorem colour_ready (p : ColourScales κ θ) (hβ : 0 < β) :
    ∃ M : ℝ, ∀ {n t : ℕ} {r : ℝ}, 2 ≤ n → 1 ≤ t → M ≤ n → M ≤ r →
      ∀ P : Instance n t, ColourReady P p r β := by
  obtain ⟨a,h₁⟩ := tier p.margin p.prices p.cut p.rate p.users
  obtain ⟨c,h₂⟩ := tier p.margin p.pos₁ p.short₁ p.rate₁ (p.bound₁.trans p.users)
  obtain ⟨e,h₃⟩ := tier p.margin p.pos₂ p.short₂ p.rate₂ (p.bound₂.trans p.users)
  obtain ⟨s,hs⟩ := Prefix.samples
  obtain ⟨w,hw⟩ := Prefix.trackable
    (show 0 < Prefix.start p.q/8 by linarith only [Prefix.start_pos p.margin])
    (by linarith only [p.short])
  let A := max a (max c e)
  let B := max s (max w (2/p.q))
  let C := max (p.z/β) (max (16/p.δ^2) (max (2/p.δ) (max (4/p.d₂) ((2/p.δ^2)/β))))
  let D := max 2 (1/p.u+1)
  refine ⟨max (max A D) (max B C),?_⟩
  intro n t r hn ht hm hr P
  have hn' : 1 ≤ n := by omega
  have hN : (n:ℝ) ≤ (↑(t*n:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ ht)
  obtain ⟨hn₁,hn₂,hn₃⟩ : a ≤ (n:ℝ) ∧ c ≤ (n:ℝ) ∧ e ≤ (n:ℝ) := by
    simpa only [A,max_le_iff] using (max_le_iff.mp (max_le_iff.mp hm).1).1
  obtain ⟨hr₁,hr₂,hr₃⟩ : a ≤ r ∧ c ≤ r ∧ e ≤ r := by
    simpa only [A,max_le_iff] using (max_le_iff.mp (max_le_iff.mp hr).1).1
  have hB := (max_le_iff.mp (max_le_iff.mp hm).2).1.trans hN
  have hC := (max_le_iff.mp (max_le_iff.mp hm).2).2
  have hD := (max_le_iff.mp (max_le_iff.mp hr).1).2
  simp only [B,C,D,max_le_iff] at hB hC hD
  obtain ⟨ha,hb,hc,hd,he⟩ := hC
  refine ⟨hD.1,(div_le_iff₀' p.margin).mp hB.2.2,?_,(div_le_iff₀' hβ).mp ha,
    (div_le_iff₀' (pow_pos p.cut 2)).mp hb,(div_le_iff₀' p.cut).mp hc,
    (div_le_iff₀' p.short₂).mp hd,high_cap hn' p.cut he hβ P r,hs hn hB.1 P,hw _ hB.2.1,
    h₁ hn' ht hn₁ hr₁ P,h₂ hn' ht hn₂ hr₂ P,h₃ hn' ht hn₃ hr₃ P⟩
  exact (div_le_iff₀' p.positive).mp (by linarith only [hD.2])

end
end ListEFL.Flow.Division
end FlowColourReady

section FlowColourInput
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}
variable {p : ColourScales κ θ}
    {a₀ : Ends (part P (graphs P))}
    (ha : facing a₀ (centres P b))
    (hn : 200000000000000 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (hb : 0 < b) (hg : b ≤ p.B) (hη : 0 ≤ η) (hl : η ≤ b)

def ColourInput (ha : facing a₀ (centres P b)) (p : ColourScales κ θ) (r β η : ℝ) :=
  FullInput ha r p.survival κ β θ η p.ξ₂ ∨
    FewInput ha r p.survival κ β θ η p.ξ₁ (p.δ^2/4)

variable (hc : ColourReady P p r β)

include hc in
theorem ColourReady.free (he : Prefix.Peels P (top P r) ∅ (1-p.u))
    (hd : d ≤ p.δ) (hs : Tier P r p.q p.ζ ε d) :
    Prefix.Free P r p.survival κ β p.u p.q p.δ d p.ζ ε :=
  ⟨he,hc.rank,hc.step,p.slim,p.step,hd,hs.tight,hc.small,
    by linarith only [p.cap,p.users,p.cut],rfl,hc.track,hs.budget⟩

include hn ht hb hg hη hl hc

theorem ColourReady.empty (he : Prefix.Peels P (top P r) ∅ (1-p.u)) :
    ColourInput ha p r β η := by
  have hn' : 2 ≤ n := by omega
  rcases le_total (p.ν*n) ((centres P b).card:ℝ) with hy|hy
  · exact Or.inl (many_input ha hn' ht (hc.free he p.bound₂ hc.many)
      (p.many b η hb hg hη hl) hy hc.incidence hc.all.budget)
  exact Or.inr (small_input ha hn' ht (hc.free he p.bound₁ hc.few) hy hc.cut
    (p.few b η hb hg hη hl))

omit hb in
theorem ColourReady.hard {J : Finset P.Row} {m : ℝ}
    (hh : Prefix.Hard P J r m p.u) : ColourInput ha p r β η := by
  apply Or.inl
  apply prefix_input ha (by omega) ht p.prices.le hη (p.prefixPrice η (hl.trans hg))
  intro A hA hA'
  exact Prefix.Hard.finish (hc.all.budget A hA) hc.step hc.rank hc.track hh
    (by linarith only [p.step,p.margin]) hA' hc.mass p.limit hc.names p.cap hn p.fine hc.gap hc.sample

theorem ColourReady.either (hc' : ColourReady P p (40*r) β) :
    ColourInput ha p r β η ∨ ColourInput ha p (40*r) β η := by
  rcases Prefix.full_order P (by omega) ht hc.rank p.positive p.tiny hc.gap with he|⟨J,m,hh⟩
  · exact Or.inr (ColourReady.empty ha hn ht hb hg hη hl hc' he)
  exact Or.inl (ColourReady.hard ha hn ht hg hη hl hc hh)

end
end ListEFL.Flow.Division
end FlowColourInput

section FlowGraphRates
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}
variable {p : ColourScales κ θ}
    {a₀ : Ends (part P (graphs P))}
    (ha : facing a₀ (centres P b))
    (hn : 200000000000000 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (hb : 0 < b) (hg : b ≤ p.B) (hη : 0 ≤ η) (hl : η ≤ b)

structure GlobalRates (κ τ θ ξ : ℝ) where
  y : ℝ
  s : ℝ
  a : ℝ
  g : ℝ
  B : ℝ
  positive : 0 < B
  cost : 0 < y
  charge : 0 < s
  aggregate : 0 < a
  gain : 0 < g
  yCap : y ≤ 1
  sCap : s ≤ 1
  aCap : a ≤ 1
  error : y*maxWeight κ ≤ κ/100*τ/1000
  total : 360*s ≤ (κ^3/10000000)*y
  few : 120*a ≤ s*(κ^3/10000000)
  sparse : 4000*a ≤ ξ*s
  slack : 11/θ*g ≤ a/2
  localSize : B ≤ κ^3/10000000
  request : B ≤ θ*(κ^3/10000000)
  small : 4*B ≤ θ
  each : (11/θ+2)*B ≤ min (ξ/100) (min (κ^3/10000000) θ)

theorem global_rates (hk : 0 < κ) (hτ : 0 < τ) (hθ : 0 < θ) (hξ : 0 < ξ) :
    Nonempty (GlobalRates κ τ θ ξ) := by
  let ω := κ^3/10000000
  have hw : 0 < ω := by unfold ω; positivity
  have hm : 0 < maxWeight κ := by unfold maxWeight; positivity
  obtain ⟨y,hy,hy₀,hy₁⟩ : ∃ y : ℝ, 0 < y ∧ y ≤ 1 ∧ y ≤ κ/100*τ/1000/maxWeight κ :=
    ⟨min 1 (κ/100*τ/1000/maxWeight κ),by positivity,min_le_left _ _,min_le_right _ _⟩
  obtain ⟨s,hs,hs₀,hs₁⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ ω*y/360 :=
    ⟨min 1 (ω*y/360),by positivity,min_le_left _ _,min_le_right _ _⟩
  obtain ⟨a,ha,ha₀,ha₁,ha₂⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ s*ω/120 ∧ a ≤ ξ*s/4000 := by
    refine ⟨min 1 (min (s*ω/120) (ξ*s/4000)),by positivity,?_⟩
    simp only [← le_min_iff,le_refl]
  let g := a/2/(11/θ)
  let z := min (ξ/100) (min ω θ)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨B,hB,h₁,h₂,h₃,h₄⟩ : ∃ B : ℝ, 0 < B ∧ B ≤ ω ∧ B ≤ θ*ω ∧
      B ≤ θ/4 ∧ B ≤ z/(11/θ+2) := by
    refine ⟨min ω (min (θ*ω) (min (θ/4) (z/(11/θ+2)))),by positivity,?_⟩
    simp only [← le_min_iff,le_refl]
  exact ⟨⟨y,s,a,g,B,hB,hy,hs,ha,by unfold g; positivity,hy₀,hs₀,ha₀,
    (le_div_iff₀ hm).mp hy₁,(le_div_iff₀' (by norm_num)).mp hs₁,
    (le_div_iff₀' (by norm_num)).mp ha₁,(le_div_iff₀' (by norm_num)).mp ha₂,
    (le_div_iff₀' (by positivity)).mp (le_refl g),h₁,h₂,
    (le_div_iff₀' (by norm_num)).mp h₃,(le_div_iff₀' (by positivity)).mp h₄⟩⟩

end
end ListEFL.Flow.Division
end FlowGraphRates

section FlowGraphMatch
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}
variable {p : ColourScales κ θ}
    {a₀ : Ends (part P (graphs P))}
    (ha : facing a₀ (centres P b))
    (hn : 200000000000000 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (hb : 0 < b) (hg : b ≤ p.B) (hη : 0 ≤ η) (hl : η ≤ b)
variable {G : GlobalRates κ τ θ ξ} (hk : 0 < κ) (hk' : κ < 1/10)
    (hτ : 0 < τ) (hτ' : τ ≤ 1)

structure MatchRate (κ τ a b d : ℝ) : Prop where
  positive : 0 < d
  small : d ≤ a*b/2
  names : 60*d ≤ κ^2/80
  routes : 128*d ≤ κ^3/100000
  both : 64*d ≤ κ^2/100
  single : 64*d ≤ κ/240
  cost : d ≤ κ/100*τ*b/1000
  tiny : d*maxWeight κ ≤ κ/100*τ*b/100000

include hk hτ hb in
theorem match_rate (ha : 0 < a) : ∃ d, MatchRate κ τ a b d := by
  have hm : 0 < maxWeight κ := by unfold maxWeight; positivity
  obtain ⟨d,hd,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ a*b/2 ∧
      d ≤ κ^2/80/60 ∧ d ≤ κ^3/100000/128 ∧ d ≤ κ^2/100/64 ∧
      d ≤ κ/240/64 ∧ d ≤ κ/100*τ*b/1000 ∧ d ≤ κ/100*τ*b/100000/maxWeight κ := by
    refine ⟨min (a*b/2) (min (κ^2/80/60) (min (κ^3/100000/128)
      (min (κ^2/100/64) (min (κ/240/64)
      (min (κ/100*τ*b/1000) (κ/100*τ*b/100000/maxWeight κ)))))),by positivity,?_⟩
    simp only [← le_min_iff,le_refl]
  exact ⟨d,hd,h₁,(le_div_iff₀' (by norm_num)).mp h₂,(le_div_iff₀' (by norm_num)).mp h₃,
    (le_div_iff₀' (by norm_num)).mp h₄,(le_div_iff₀' (by norm_num)).mp h₅,h₆,
    (le_div_iff₀ hm).mp h₇⟩

structure Window (κ τ θ ξ b : ℝ) (G : GlobalRates κ τ θ ξ) : Prop where
  kappa : 0 < κ
  unit : κ < 1/10
  tau : 0 < τ
  cap : τ ≤ 1
  positive : 0 < θ
  first : 1500*θ ≤ κ^2
  second : 1200*θ ≤ κ
  low : 0 < b
  high : b ≤ G.B

variable (W : Window κ τ θ ξ b G) (D : MatchRate κ τ G.a b d)
include W

theorem Window.short : 4*b ≤ θ := by linarith only [W.high,G.small]
theorem Window.narrow : b ≤ 1/100 := by linarith only [W.short,W.second,W.unit]
theorem Window.slack : κ/100*τ*b ≤ 1/2 := by
  have he := mul_le_of_le_one_right (show 0 ≤ κ/100 from by linarith only [W.kappa]) W.cap
  have ht := mul_le_mul_of_nonneg_right he W.low.le
  linarith only [ht,mul_le_mul_of_nonneg_right W.unit.le W.low.le,W.narrow]
theorem Window.small : θ ≤ 1/4 := by linarith only [W.unit,W.second]
theorem Window.budget : b ≤ κ^3/10000000 := W.high.trans G.localSize

include D
theorem Window.rate : d ≤ b := by
  linarith only [D.small,mul_le_of_le_one_left W.low.le G.aCap,W.low]

theorem Window.fixed (h₁ : 0 < ζ) (h₂ : 100*ζ ≤ κ) :
    Fixed κ d (κ/100*τ*b/100) ζ := by
  refine ⟨W.kappa,D.positive,by linarith only [W.rate D,W.narrow],?_,
    by linarith only [W.slack],h₁,by linarith only [W.unit,h₂],h₂⟩
  have := W.kappa
  have := W.tau
  have := W.low
  positivity

end
end ListEFL.Flow.Division
end FlowGraphMatch

section FlowGraphWidths
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}
variable {p : ColourScales κ θ}
    {a₀ : Ends (part P (graphs P))}
    (ha : facing a₀ (centres P b))
    (hn : 200000000000000 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (hb : 0 < b) (hg : b ≤ p.B) (hη : 0 ≤ η) (hl : η ≤ b)
variable {G : GlobalRates κ τ θ ξ} (hk : 0 < κ) (hk' : κ < 1/10)
    (hτ : 0 < τ) (hτ' : τ ≤ 1)
variable (W : Window κ τ θ ξ b G) (D : MatchRate κ τ G.a b d)

def removal (σ d : ℝ) := d*σ/100000

theorem removal_pos (hd : 0 < d) (hs : 0 < σ) : 0 < removal σ d := by
  unfold removal
  positivity

theorem removal_le (hd : 0 < d) (hs : σ ≤ 1) : 16*removal σ d ≤ d := by
  unfold removal
  linarith only [mul_le_of_le_one_right hd.le hs,hd]

include W D in
theorem Window.sizes (hs : 0 < σ) (hs' : σ ≤ 1) (hr : 2 ≤ r)
    (hb : 2 ≤ removal σ d*r) :
    Sizes r b κ τ σ (d*σ/1000) (d/100) d (removal σ d) := by
  have hd := D.positive
  have ha : d ≤ 1/100 := (W.rate D).trans W.narrow
  have hk : d ≤ κ := by linarith only [W.rate D,W.short,W.second,W.positive]
  have hg : 0 ≤ κ/100*τ*b :=
    (mul_nonneg (mul_nonneg (by linarith only [W.kappa]) W.tau.le) W.low.le)
  have hm := mul_le_mul_of_nonneg_right ha hs.le
  refine ⟨⟨by linarith only [hr],hs,hs',by positivity,by linarith only [hs,hm],
    by positivity,W.kappa,by linarith only [W.unit],hg,W.slack,by linarith only [ha],
    by linarith only [hd],by linarith only [hk],?_⟩,W.unit,W.tau,hr,hb,
    (removal_pos hd hs).le,?_,removal_le hd hs',W.rate D,W.narrow,
    by linarith only [W.short,W.second,W.positive]⟩
  · rw [div_le_iff₀ hs]
    linarith only [mul_pos hd hs]
  unfold removal
  linarith only [mul_pos hd hs]

include W D in
theorem Window.variation (hn : 2 ≤ n) (ht : 1 ≤ t) (hs : σ ≤ 1)
    (hb : 1 ≤ removal σ d*n)
    (hv : ∑ v ∈ centres P b, P.variation v ≤ G.g*b*n) :
    Variation P b (removal σ d) (G.g*b) θ := by
  refine ⟨hn,ht,W.positive,W.small,by linarith only [W.short,W.low],
    by linarith only [removal_le D.positive hs,W.rate D,W.short,W.low],?_,hv⟩
  rw [Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) t)]

end
end ListEFL.Flow.Division
end FlowGraphWidths

section FlowGraphNumerical
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}
variable {p : ColourScales κ θ}
    {a₀ : Ends (part P (graphs P))}
    (ha : facing a₀ (centres P b))
    (hn : 200000000000000 ≤ n) (ht : 1 ≤ t) (hr : 2 ≤ r)
    (hb : 0 < b) (hg : b ≤ p.B) (hη : 0 ≤ η) (hl : η ≤ b)
variable {G : GlobalRates κ τ θ ξ} (hk : 0 < κ) (hk' : κ < 1/10)
    (hτ : 0 < τ) (hτ' : τ ≤ 1)
variable (W : Window κ τ θ ξ b G) (D : MatchRate κ τ G.a b d)

structure GraphLarge (G : GlobalRates κ τ θ ξ) (b n N : ℝ) : Prop where
  scarcity : N/n ≤ θ*N
  threshold : 2 ≤ (κ^3/10000000)*n
  capacity : 1 ≤ (G.y*b)/10*N
  names : 2 ≤ (G.s*b)*N
  large : 2000 ≤ ξ*n
  blocks : (8000/ξ^2)^2 ≤ n

include W D in
theorem Window.numerical {m : ℝ} (hn : GraphLarge G b m N) :
    Numerical κ θ d (κ^3/10000000) (G.a*b) (G.s*b) (G.y*b)
      (κ/100*τ*b) (κ/100*τ*b/100) m N := by
  have hs := W.low
  have hu := mul_le_of_le_one_left hs.le G.sCap
  have hy := mul_le_of_le_one_left hs.le G.yCap
  have ha := mul_pos G.aggregate hs
  have hg := mul_le_mul_of_nonneg_right G.error hs.le
  have hx := mul_le_mul_of_nonneg_right G.few hs.le
  have hz := mul_le_mul_of_nonneg_right G.total hs.le
  have hp := D.positive
  refine ⟨⟨W.kappa,hp,by linarith only [W.rate D,W.narrow],hn.scarcity,W.first,W.second,
      D.names,D.routes,D.both,D.single⟩,
    ⟨W.kappa,W.unit.le,rfl,W.second,hn.scarcity,hn.threshold,hn.capacity,mul_pos G.cost hs,
      hy.trans W.budget,hp.le,by linarith only [D.small,ha],by linarith only [hx],
      hu.trans (W.high.trans G.request),by linarith only [hz]⟩,?_,?_⟩
  · linarith only [D.tiny,D.cost,hp]
  linarith only [D.cost,D.tiny,hg,hp]

include W D in
theorem Window.allowance (hn : GraphLarge G b n N) (hs : σ ≤ 1) (hξ : 0 < ξ)
    (hh : ξ ≤ ζ) :
    Allowance θ (removal σ d) (G.g*b) b (G.a*b) (G.s*b) (κ^3/10000000) ζ n N := by
  have hp := removal_le D.positive hs
  have ht := W.low.le
  have he : removal σ d ≤ b := by linarith only [hp,W.rate D,ht]
  refine ⟨?_,?_,W.budget,hn.large.trans (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)),
    ?_,hn.names,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right G.slack ht,D.small,hp,D.positive]
  · apply le_trans _ (G.each.trans (min_le_min (div_le_div_of_nonneg_right hh (by norm_num)) le_rfl))
    apply le_trans _ (mul_le_mul_of_nonneg_left W.high
      (show 0 ≤ 11/θ+2 by have := W.positive; positivity))
    linarith only [mul_le_of_le_one_left ht G.sCap,he]
  · apply le_trans _ hn.blocks
    apply pow_le_pow_left₀ (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hξ.le hh 2)
  have hx := mul_le_mul_of_nonneg_right G.sparse ht
  have hu := mul_le_mul_of_nonneg_right hh (mul_nonneg G.charge.le ht)
  linarith only [hx,hu]

include W in
theorem Window.large (hξ : 0 < ξ) :
    ∃ M : ℝ, ∀ {n t : ℕ}, 1 ≤ n → 1 ≤ t → M ≤ n → GraphLarge G b n (t*n:ℕ) := by
  let A := 1/θ
  let C := 2/(κ^3/10000000)
  let E := 1/(G.y*b/10)
  let F := 2/(G.s*b)
  let H := 2000/ξ
  let R := (8000/ξ^2)^2
  refine ⟨max A (max C (max E (max F (max H R)))),?_⟩
  intro n t hn ht hh
  simp only [max_le_iff] at hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hh
  have hN : (n:ℝ) ≤ (↑(t*n:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ ht)
  have hk := W.kappa
  have hy := G.cost
  have hs := G.charge
  have hb := W.low
  refine ⟨?_,(div_le_iff₀' (by positivity)).mp h₂,
    (div_le_iff₀' (by positivity)).mp (h₃.trans hN),
    (div_le_iff₀' (by positivity)).mp (h₄.trans hN),(div_le_iff₀' hξ).mp h₅,h₆⟩
  rw [div_le_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)]
  have he : 1 ≤ θ*n := (div_le_iff₀' W.positive).mp h₁
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) (t*n))]

end
end ListEFL.Flow.Division
end FlowGraphNumerical

section FlowThreshold
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}
variable {p : ColourScales κ θ}
    {G : GlobalRates κ τ θ p.tolerance}
    (W : Window κ τ θ p.tolerance b G) (D : MatchRate κ τ G.a b d)
    (hr : 2 ≤ r) (hr' : 2 ≤ removal p.survival d*r)

include W D hr hr' in
theorem Window.solve :
    ∃ M : ℝ, ∀ {n t : ℕ}, 4 ≤ n → 1 ≤ t → M ≤ n →
      ∀ P : Instance n t, P.FractionalCase κ τ →
        (∑ v ∈ centres P b, P.variation v ≤ G.g*b*n) →
        ∀ a : Ends (part P (graphs P)), ∀ ha : facing a (centres P b),
          ColourInput ha p r (removal p.survival d) (d/100) → P.Solved := by
  have hs := W.sizes D p.positive_survival p.unit_survival hr hr'
  obtain ⟨k,hk⟩ := full hs (W.fixed D p.low₂ p.high₂)
  obtain ⟨l,hl⟩ := few hs (W.fixed D p.low₁ p.high₁)
  obtain ⟨m,hm⟩ := W.large p.positive_tolerance
  have hp := removal_pos D.positive p.positive_survival
  refine ⟨max k (max l (max m (1/removal p.survival d))),?_⟩
  intro n t hn ht hh P hf hv a ha hi
  simp only [max_le_iff] at hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hh
  have he := hm (by omega : 1 ≤ n) ht h₃
  have hu := W.variation D (by omega) ht p.unit_survival ((div_le_iff₀' hp).mp h₄) hv
  have hx := W.numerical D he
  rcases hi with ⟨f,J,F,hf',ho,hc⟩|⟨f,J,F,K,hf',ho,hs',hc⟩
  · have hb := W.allowance D he p.unit_survival p.positive_tolerance
      (show p.tolerance ≤ p.ξ₂ from min_le_right _ _)
    exact hk h₁ hn (by linarith only [W.second,W.short,W.low]) W.short
      (by linarith only [W.second,W.positive]) hx hb P a ha f J F hu hf hf' ho hc
  have hb := W.allowance D he p.unit_survival p.positive_tolerance
    (show p.tolerance ≤ p.ξ₁ from min_le_left _ _)
  exact hl h₂ hn hx hb P a ha f J F K hu hf hf' ho hs' hc

include W in
theorem Window.threshold (hb : b ≤ p.B) :
    ∃ M : ℝ, ∀ {n t : ℕ}, 200000000000000 ≤ n → 1 ≤ t → M ≤ n →
      ∀ P : Instance n t, P.FractionalCase κ τ →
        (∑ v ∈ centres P b, P.variation v ≤ G.g*b*n) → P.Solved := by
  obtain ⟨d,D⟩ := match_rate W.low W.kappa W.tau G.aggregate
  have hp := removal_pos D.positive p.positive_survival
  obtain ⟨k,hk⟩ := colour_ready p hp
  let r := max k (max 2 (2/removal p.survival d))
  have hr : 2 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hm : 2 ≤ removal p.survival d*r :=
    (div_le_iff₀' hp).mp ((le_max_right _ _).trans (le_max_right _ _))
  have hr' : r ≤ 40*r := by linarith only [hr]
  obtain ⟨l,hl⟩ := W.solve D hr hm
  obtain ⟨w,hw⟩ := W.solve D (hr.trans hr') (hm.trans (mul_le_mul_of_nonneg_left hr' hp.le))
  refine ⟨max k (max l w),?_⟩
  intro n t hn ht hh P hf hv
  obtain ⟨a,ha⟩ := faces P b
  simp only [max_le_iff] at hh
  obtain ⟨h₁,h₂,h₃⟩ := hh
  have hc := hk (by omega : 2 ≤ n) ht h₁ (show k ≤ r from le_max_left _ _) P
  have hc' := hk (by omega : 2 ≤ n) ht h₁ ((le_max_left _ _).trans hr') P
  have hd : 0 ≤ d/100 := by linarith only [D.positive]
  have he : d/100 ≤ b := by linarith only [W.rate D,D.positive]
  rcases ColourReady.either ha hn ht W.low hb hd he hc hc' with hi|hi
  · exact hl (by omega) ht h₂ P hf hv a ha hi
  exact hw (by omega) ht h₃ P hf hv a ha hi

theorem thresholds (hk : 0 < κ) (hk' : κ < 1/10) (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∃ B g : ℝ, 0 < B ∧ 0 < g ∧ ∀ b : ℝ, 0 < b → b ≤ B →
      ∃ M : ℝ, ∀ {n t : ℕ}, 200000000000000 ≤ n → 1 ≤ t → M ≤ n →
        ∀ P : Instance n t, P.FractionalCase κ τ →
          (∑ v ∈ centres P b, P.variation v ≤ g*b*n) → P.Solved := by
  let θ := min (κ^2/1500) (κ/1200)
  have hθ : 0 < θ := by unfold θ; positivity
  have h₁ : 1500*θ ≤ κ^2 := (le_div_iff₀' (by norm_num)).mp (min_le_left _ _)
  have h₂ : 1200*θ ≤ κ := (le_div_iff₀' (by norm_num)).mp (min_le_right _ _)
  obtain ⟨p⟩ := colour_scales (by linarith only [h₂,hθ] : θ ≤ κ) hθ (by linarith only [h₂,hk'])
  obtain ⟨G⟩ := global_rates hk ht hθ p.positive_tolerance
  refine ⟨min G.B p.B,G.g,lt_min G.positive p.pos,G.gain,?_⟩
  intro b hb hh
  have W : Window κ τ θ p.tolerance b G :=
    ⟨hk,hk',ht,ht',hθ,h₁,h₂,hb,(le_min_iff.mp hh).1⟩
  exact W.threshold (le_min_iff.mp hh).2

end
end ListEFL.Flow.Division
end FlowThreshold

section FlowBands
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}

theorem centre_size (P : Instance n t) (b : ℝ) : ((centres P b).card:ℝ) ≤ n :=
  Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))

theorem layer_growth (hb : 0 < b) (ha : 0 < a) (hh : a ≤ b) (hs : a ≤ γ*b/2)
    (hl : γ*b*n < ∑ v ∈ centres P b, P.variation v) :
    ((centres P a).card:ℝ) + γ/2*n ≤ (centres P b).card := by
  have hu : centres P a ⊆ centres P b := fun _ hv =>
    mem_centres.mpr ((mem_centres.mp hv).trans hh)
  have he := sum_le_sum (s := centres P a) (fun v hv => mem_centres.mp hv)
  have hf := sum_le_sum (s := centres P b \ centres P a) (fun v hv =>
    mem_centres.mp (mem_sdiff.mp hv).1)
  have hg := add_le_add hf he
  rw [sum_sdiff hu,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hg
  have hx := congrArg (fun z : ℕ => (z:ℝ)) (card_sdiff_add_card_eq_card hu)
  rw [Nat.cast_add] at hx
  apply le_of_mul_le_mul_right _ hb
  linarith only [hl,hg,mul_le_mul_of_nonneg_right (centre_size P a) ha.le,
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) n),
    congrArg (fun z : ℝ => z*b) hx]

def Success (κ τ B γ : ℝ) :=
  ∀ b : ℝ, 0 < b → b ≤ B →
    ∃ M : ℝ, ∀ {n t : ℕ}, 200000000000000 ≤ n → 1 ≤ t → M ≤ n →
      ∀ P : Instance n t, P.FractionalCase κ τ →
        (∑ v ∈ centres P b, P.variation v ≤ γ*b*n) → P.Solved

theorem layer_count (hg : 0 < γ) (hs : Success κ τ B γ) (k : ℕ)
    (hb : 0 < b) (hh : b ≤ B) :
    ∃ M : ℝ, ∀ {n t : ℕ}, 200000000000000 ≤ n → 1 ≤ t → M ≤ n →
      ∀ P : Instance n t, P.FractionalCase κ τ → ¬ P.Solved →
        (k:ℝ)*(γ/2)*n ≤ (centres P b).card := by
  induction k generalizing b with
  | zero =>
    refine ⟨0,?_⟩
    intro n t _ _ _ P _ _
    simp
  | succ k ih =>
    let a := min b (γ*b/2)
    have ha : 0 < a := lt_min hb (by positivity)
    have hu : a ≤ b := min_le_left _ _
    obtain ⟨M,hm⟩ := ih ha (hu.trans hh)
    obtain ⟨N,hN⟩ := hs b hb hh
    refine ⟨max M N,?_⟩
    intro n t hn ht h P hf hp
    have h₁ := hm hn ht (max_le_iff.mp h).1 P hf hp
    have h₂ := layer_growth hb ha hu (min_le_right _ _)
      (lt_of_not_ge fun hz => hp (hN hn ht (max_le_iff.mp h).2 P hf hz))
    rw [Nat.cast_succ]
    linarith only [h₁,h₂]

end
end ListEFL.Flow.Division
end FlowBands

section FlowAlternative
namespace ListEFL.Flow.Division
open Finset ListEFL.Flow.Matrix Split ListEFL.Flow.Matrix.StarGraph
noncomputable section
open Classical
variable {n t : ℕ} {P : Instance n t} {b κ τ r σ ε η α β χ N : ℝ}
    {θ d ω ρ ξ ζ γ μ δ L Z K q u z ν a H B M R : ℝ}
    {d₁ d₂ ξ₁ ξ₂ ε₁ ε₂ : ℝ}

theorem fractional_threshold (hk : 0 < κ) (hk' : κ < 1/10) (ht : 0 < τ) (ht' : τ ≤ 1) :
    ∃ k : ℕ, ∀ {n t : ℕ}, k ≤ n → 1 ≤ t →
      ∀ P : Instance n t, P.FractionalCase κ τ → P.Solved := by
  obtain ⟨B,g,hB,hg,hs⟩ := thresholds hk hk' ht ht'
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(g/2))
  have hx : 1 < (k:ℝ)*(g/2) := (div_lt_iff₀ (by positivity)).mp hk
  obtain ⟨M,hm⟩ := layer_count (κ := κ) (τ := τ) hg hs k hB le_rfl
  obtain ⟨l,hl⟩ := exists_nat_gt M
  refine ⟨max 200000000000000 l,?_⟩
  intro n t hn ht P hf
  obtain ⟨hn,hl'⟩ := max_le_iff.mp hn
  by_contra hp
  have ha := (hm hn ht (hl.le.trans (Nat.cast_le.mpr hl')) P hf hp).trans (centre_size P B)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  linarith only [ha,mul_lt_mul_of_pos_right hx hn']

theorem fractional : FractionalCompletion := by
  intro m t P hm κ τ hk hk' ht ht' hs
  obtain ⟨k,hk⟩ := fractional_threshold hk hk' ht ht'
  exact ⟨k,hk (Nat.le_succ k |>.trans (hm k).1) (hm k).2 (P k) (hs k)⟩

end
end ListEFL.Flow.Division
end FlowAlternative
