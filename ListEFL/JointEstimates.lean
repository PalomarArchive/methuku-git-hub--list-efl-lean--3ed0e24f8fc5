module

public import ListEFL.WeightedMatching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowFlux
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

/-- Total absolute change over the specified entries. -/
def flux (H : E → Finset V) (x : E → ℝ) (p : ℝ) (s : Finset E) (j : Option E) :=
  ∑ e ∈ s, |change H x p e j|

def openMass (s : Finset E) (x : E → ℝ) := 1 - ∑ e ∈ s, x e

def wave (H : E → Finset V) (x : E → ℝ) (p : ℝ) (s : Finset E) (j : Option E) :=
  -(∑ e ∈ s, change H x p e j)

omit [Fintype V]
variable {j : Option E}
theorem flux_pos (H : E → Finset V) (x : E → ℝ) (p : ℝ) (s : Finset E) (j : Option E) :
    0 ≤ flux H x p s j := sum_nonneg fun _ _ => abs_nonneg _

theorem wave_le : |wave H x p s j| ≤ flux H x p s j := by
  rw [wave, abs_neg]
  exact abs_sum_le_sum_abs _ _

theorem open_next : openMass s (advance H x y p j) = openMass s y + wave H x p s j := by
  unfold openMass advance wave
  rw [sum_add_distrib]
  ring

namespace Trial
variable (T : Trial H x r d b p)
include T

theorem wave_fair (s : Finset E) : T.law.mean (wave H x p s) = 0 := by
  have h₁ : wave H x p s = fun j => (-1) * ∑ e ∈ s, change H x p e j := by
    funext j
    simp [wave]
  rw [h₁,Law.mul,T.law.sum s (fun e j => change H x p e j)]
  simp [T.fair]

theorem flux_mean (s : Finset E) :
    T.law.mean (flux H x p s) ≤ (4*p*r)*∑ e ∈ s, x e := by
  unfold flux
  rw [T.law.sum s (fun e j => |change H x p e j|),mul_sum]
  exact sum_le_sum fun e _ => T.delta_mean e

theorem flux_sub (hs : s ⊆ through H v) :
    T.law.mean (flux H x p s) ≤ 4*p*r := by
  have hp := T.step
  have hr := T.rp
  have hx : ∑ e ∈ s, x e ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => T.nonneg i)).trans (T.load_unit v)
  exact (T.flux_mean s).trans (mul_le_of_le_one_right (by positivity) hx)

theorem full_flux (hs : s ⊆ through H v) (j : Option E) :
    flux H x p s j ≤ 3 := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
  apply le_trans (sum_le_sum (fun e _ => T.delta_bound j e))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  have h₁ : (∑ e ∈ through H v, gain j e) ≤ 1 := by
    change load H (gain j) v ≤ _
    rw [gain_load]
    split <;> norm_num
  have h₂ : (∑ e ∈ through H v, if hit (touch H e) j then x e else 0) ≤ load H x v := by
    apply sum_le_sum
    intro e _
    split
    · exact le_rfl
    exact T.nonneg e
  have hr := T.rp
  have hp := T.step
  have h₃ := mul_le_of_le_one_right (by positivity : 0 ≤ 2*p*r) (T.load_unit v)
  unfold load at h₂ h₃
  linarith only [h₁,h₂,h₃,T.short,show (∑ e ∈ through H v, x e) ≤ 1 from T.load_unit v]

theorem off_flux (hs : s ⊆ through H v) (hj : ¬hit (through H v) j) :
    flux H x p s j ≤ 2*p*r + r*b := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
  apply le_trans (sum_le_sum (fun e _ => T.delta_bound j e))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  have h₁ : (∑ e ∈ through H v, gain j e) = 0 := by
    change load H (gain j) v = _
    rw [gain_load,ite_eq_right hj]
  have hr := T.rp
  have hp := T.step
  have h₃ := mul_le_of_le_one_right (by positivity : 0 ≤ 2*p*r) (T.load_unit v)
  unfold load at h₃
  linarith only [h₁,T.cost_le hj,h₃]
end Trial

end
end ListEFL.Flow
end FlowFlux

section FlowCouple
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Trial
omit [Fintype V]
variable (T : Trial H x r d b p)
include T

variable {j : Option E} {s' : Finset E}
omit T [Fintype E] [DecidableEq V] in
theorem both {A B : Finset E} : hit (A ∩ B) j ↔ hit A j ∧ hit B j := by
  cases j <;> simp [hit]

theorem two_places (hs : s ⊆ through H v) (ht : s' ⊆ through H u) (hne : v ≠ u) :
    T.law.mean (fun j => flux H x p s j * flux H x p s' j) ≤
      (2*p*r+r*b)*(8*p*r) + p*b*9 := by
  let F := flux H x p s
  let G := flux H x p s'
  let D := 2*p*r+r*b
  have hp := T.step
  have hr := T.rp
  have hb := T.pair
  have hd : 0 ≤ D := by unfold D; positivity
  have hj : ∀ j, F j * G j ≤ D*(F j+G j) +
      (if hit (through H v ∩ through H u) j then 9 else 0) := by
    intro j
    have hf : 0 ≤ F j := flux_pos _ _ _ _ _
    have hg : 0 ≤ G j := flux_pos _ _ _ _ _
    split
    · exact (mul_le_mul (T.full_flux hs j) (T.full_flux ht j) hg (by norm_num)).trans
        (by linarith only [mul_nonneg hd (add_nonneg hf hg)])
    · rename_i hj
      rw [add_zero]
      by_cases ha : hit (through H v) j
      · have hh : ¬ hit (through H u) j := fun hu => hj (both.mpr ⟨ha,hu⟩)
        rw [mul_comm (F j)]
        exact mul_le_mul (T.off_flux ht hh) (le_add_of_nonneg_right hg) hf hd
      exact mul_le_mul (T.off_flux hs ha) (le_add_of_nonneg_left hf) hg hd
  apply le_trans (T.law.mono fun j _ => hj j)
  rw [Law.add,Law.mul,Law.add,T.hit_mean]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hd) ?_
  · unfold F G
    linarith only [T.flux_sub hs,T.flux_sub ht]
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T.pairs v u hne) hp.le) (by norm_num)

theorem lost_at (he : v ∉ H e) (hj : hit (through H v) j) :
    |change H x p e j| ≤
      (if hit (through H v ∩ touch H e) j then x e else 0) +
      (if hit (through H v) j then 2*p*r*x e else 0) := by
  have hu : gain j e = 0 := by
    unfold gain
    apply ite_eq_right
    rintro rfl
    obtain ⟨f,hf,he'⟩ := hj
    cases he'
    exact he (through_iff.mp hf)
  apply le_trans (T.delta_bound j e)
  simp [hu,both,hj]

theorem edge_place (hs : s ⊆ through H v) (he : v ∉ H e) :
    T.law.mean (fun j => |change H x p e j| * flux H x p s j) ≤
      ((2*p*r+r*b)*(8*p*r) + p*b*9)*x e := by
  have hp := T.step
  have hr := T.rp
  have hb := T.pair
  have hx := T.nonneg e
  have hd : 0 ≤ 2*p*r+r*b := by positivity
  have hj : ∀ j, |change H x p e j| * flux H x p s j ≤
      (2*p*r+r*b) * |change H x p e j| + 3 * (
      (if hit (through H v ∩ touch H e) j then x e else 0) +
      (if hit (through H v) j then 2*p*r*x e else 0)) := by
    intro j
    rw [mul_comm |change H x p e j|]
    by_cases h : hit (through H v) j
    · exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul (T.full_flux hs j) (T.lost_at he h) (abs_nonneg _) (by norm_num))
    · simp only [both,h,false_and,↓reduceIte,add_zero,mul_zero]
      exact mul_le_mul_of_nonneg_right (T.off_flux hs h) (abs_nonneg _)
  apply le_trans (T.law.mono fun j _ => hj j)
  rw [Law.add,Law.mul,Law.mul,Law.add,T.hit_mean,T.hit_mean]
  have h₁ := mul_le_mul_of_nonneg_left (T.delta_mean e) hd
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (touch_at T.toShape hb T.toSmall he) hp.le) hx
  have h₃ := mul_le_mul_of_nonneg_right (T.load_unit v) (by positivity : 0 ≤ 2*p*r*x e*p)
  unfold load at h₃
  have h₄ := mul_le_mul_of_nonneg_right T.pr (mul_nonneg hd hx)
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ p*(2*p*r+r*b)*x e by positivity,
    show 0 ≤ p*b*x e by positivity]

end Trial

end
end ListEFL.Flow
end FlowCouple

section FlowTerm
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

/-- An optional prescribed assignment and two tests of nonuse.
Each test of nonuse may be restricted to a subset of a star. -/
structure Term (E : Type) where
  key : Option E
  A : Finset E
  B : Finset E

structure Bounded (H : E → Finset V) (y : E → ℝ) (D : ℝ) : Prop where
  one : 1 ≤ D
  pos : ∀ e, 0 ≤ y e
  loads : ∀ v, load H y v ≤ D

omit [Fintype V] [DecidableEq E]

theorem Bounded.open_le (h : Bounded H y D) (hs : s ⊆ through H v) : |openMass s y| ≤ D := by
  have ht := (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => h.pos i)).trans (h.loads v)
  rw [openMass,abs_le]
  constructor <;> linarith only [h.one,ht,sum_nonneg (s := s) (fun i _ => h.pos i)]

theorem State.bounded {m : E → ℝ} (S : State H w m x y B)
    (hw : ∀ v, load H w v ≤ 1) (hb : 0 ≤ B) : Bounded H y (B+1) where
  one := le_add_of_nonneg_left hb
  pos e := (add_nonneg (S.chosen e) (S.live e)).trans (S.lower e)
  loads v := by
    apply le_trans (sum_le_sum (fun e _ => S.upper e))
    rw [sum_add_distrib,← mul_sum]
    have hm := S.proper v
    have hu := mul_le_mul_of_nonneg_left (hw v) hb
    unfold load at *
    linarith only [hm,hu]

namespace Term
variable (P : Term E)
def Fits (H : E → Finset V) :=
  ∃ v u, v ≠ u ∧ P.A ⊆ through H v ∧ P.B ⊆ through H u ∧
    ∀ e, P.key = some e → v ∉ H e ∧ u ∉ H e

def atom (y : E → ℝ) : ℝ := P.key.elim 1 y

def value (y : E → ℝ) := P.atom y * openMass P.A y * openMass P.B y

omit [Fintype E] [DecidableEq V] in
theorem atom_pos (h : ∀ e, 0 ≤ y e) : 0 ≤ P.atom y := by
  unfold atom
  cases P.key with
  | none => exact zero_le_one
  | some e => exact h e

end Term

namespace Law
variable (μ : Law Ω)
theorem abs_mean (F : Ω → ℝ) : |μ.mean F| ≤ μ.mean (fun i => |F i|) := by
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul,abs_of_nonneg (μ.pos i)]

theorem shift {F G : Ω → ℝ} (h : ∀ i, F i = G i) : μ.mean F = μ.mean G := by
  rw [funext h]

theorem zero_linear {X Y Z : Ω → ℝ} (hx : μ.mean X = 0)
    (hy : μ.mean Y = 0) (hz : μ.mean Z = 0) (a b c : ℝ) :
    μ.mean (fun j => a * X j + b * Y j + c * Z j) = 0 := by
  rw [Law.add,Law.add,Law.mul,Law.mul,Law.mul,hx,hy,hz]
  ring
end Law

end
end ListEFL.Flow
end FlowTerm

section FlowTriple
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

/-- The linear part has expectation zero. Every other term contains a
product of two increments at distinct resources. -/
theorem triple_remainder {X Y Z : Ω → ℝ} (μ : Law Ω)
    (hx : μ.mean X = 0) (hy : μ.mean Y = 0) (hz : μ.mean Z = 0)
    (ha : 0 ≤ a) (hb : |b| ≤ D) (hc : ∀ j, |c+Z j| ≤ D)
    (hd : 1 ≤ D)
    (hxy : μ.mean (fun j => |X j| * |Y j|) ≤ K*a)
    (hxz : μ.mean (fun j => |X j| * |Z j|) ≤ K*a)
    (hyz : μ.mean (fun j => |Y j| * |Z j|) ≤ K) :
    |μ.mean (fun j => (a+X j)*(b+Y j)*(c+Z j) - a*b*c)| ≤ (2*D+1)*K*a := by
  let R := fun j => X j*Y j*(c+Z j) + b*(X j*Z j) + a*(Y j*Z j)
  have hp : 0 ≤ D := zero_le_one.trans hd
  have hh : ∀ j, (a+X j)*(b+Y j)*(c+Z j) - a*b*c =
      ((b*c)*X j + (a*c)*Y j + (a*b)*Z j) + R j := by
    intro j
    dsimp [R]
    ring
  simp_rw [hh]
  rw [Law.add,μ.zero_linear hx hy hz,zero_add]
  apply le_trans (μ.abs_mean R)
  have hu : ∀ j, |R j| ≤ D*(|X j| * |Y j|)+D*(|X j| * |Z j|)+a*(|Y j| * |Z j|) := by
    intro j
    dsimp [R]
    apply le_trans (abs_add_le _ _)
    refine add_le_add (le_trans (abs_add_le _ _) (add_le_add ?_ ?_)) ?_
    · rw [abs_mul,abs_mul,mul_comm _ |c+Z j|]
      exact mul_le_mul_of_nonneg_right (hc j) (by positivity)
    · rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    · rw [abs_mul,abs_mul,abs_of_nonneg ha]
  apply le_trans (μ.mono fun j _ => hu j)
  rw [Law.add,Law.add,Law.mul,Law.mul,Law.mul]
  linarith only [mul_le_mul_of_nonneg_left hxy hp,mul_le_mul_of_nonneg_left hxz hp,
    mul_le_mul_of_nonneg_left hyz ha]

theorem triple_jump {a' b' c' : ℝ} (ha : 0 ≤ a)
    (hb : |b| ≤ D) (hb' : |b'| ≤ D) (hc' : |c'| ≤ D) (hd : 1 ≤ D) :
    |a'*b'*c' - a*b*c| ≤
      D^2 * (|a'-a| + a * (|b'-b| + |c'-c|)) := by
  have hp : 0 ≤ D := zero_le_one.trans hd
  rw [show a'*b'*c' - a*b*c =
      (a'-a)*(b'*c') + (a*(b'-b))*c' + (a*(c'-c))*b by ring]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add_left (abs_add_le _ _) _)
  simp only [abs_mul,abs_of_nonneg ha]
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hb' hc' (abs_nonneg _) hp) (abs_nonneg (a'-a))
  have h₂ := mul_le_mul_of_nonneg_left (hc'.trans (le_self_pow₀ hd (by decide : 2 ≠ 0)))
    (show 0 ≤ a* |b'-b| by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (hb.trans (le_self_pow₀ hd (by decide : 2 ≠ 0)))
    (show 0 ≤ a* |c'-c| by positivity)
  linarith only [h₁,h₂,h₃]

end
end ListEFL.Flow
end FlowTriple

section FlowKey
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {j : Option E} {m : E → ℝ} {P : Term E}
namespace Term
omit [Fintype V]

def kick (P : Term E) (H : E → Finset V) (x : E → ℝ) (p : ℝ) (j : Option E) :=
  P.key.elim 0 (fun e => change H x p e j)

def noise (r b p : ℝ) := (2*p*r+r*b)*(8*p*r) + p*b*9

theorem atom_next (P : Term E) (H : E → Finset V) (x y : E → ℝ) (p : ℝ) (j : Option E) :
    P.atom (advance H x y p j) = P.atom y + P.kick H x p j := by
  unfold atom kick
  cases P.key <;> simp [advance]

variable (T : Trial H x r d b p)
include T

theorem noise_pos : 0 ≤ noise r b p := by
  have hr := T.rp
  have hb := T.pair
  have hp := T.step
  unfold noise
  positivity

theorem kick_mean (P : Term E) : T.law.mean (P.kick H x p) = 0 := by
  unfold kick
  cases P.key with
  | none => simp
  | some e => exact T.fair e

theorem kick_cov (S : State H w m x y B)
    (hs : s ⊆ through H v) (he : ∀ e, P.key = some e → v ∉ H e) :
    T.law.mean (fun j => |P.kick H x p j| * |wave H x p s j|) ≤ noise r b p * P.atom y := by
  have hy : ∀ e, x e ≤ y e := fun e => (le_add_of_nonneg_left (S.chosen e)).trans (S.lower e)
  unfold atom kick
  cases h : P.key with
  | none =>
    simpa using noise_pos T
  | some e =>
    apply le_trans _ (mul_le_mul_of_nonneg_left (hy e) (noise_pos T))
    apply le_trans _ (T.edge_place hs (he e h))
    exact T.law.mono fun j _ => mul_le_mul_of_nonneg_left wave_le (abs_nonneg _)

theorem wave_cov (hs : s ⊆ through H v) {s' : Finset E}
    (ht : s' ⊆ through H u) (hne : v ≠ u) :
    T.law.mean (fun j => |wave H x p s j| * |wave H x p s' j|) ≤ noise r b p := by
  apply le_trans _ (T.two_places hs ht hne)
  exact T.law.mono fun j _ => mul_le_mul wave_le wave_le (abs_nonneg _) (flux_pos _ _ _ _ _)

theorem open_after (Y : Bounded H y D) (hs : s ⊆ through H v) (j : Option E) :
    |openMass s y + wave H x p s j| ≤ D+3 :=
  (abs_add_le _ _).trans (add_le_add (Y.open_le hs) (wave_le.trans (T.full_flux hs j)))

theorem expected (S : State H w m x y B) (Y : Bounded H y D) (hf : P.Fits H) :
    |T.law.mean (fun j => P.value (advance H x y p j) - P.value y)| ≤
      (2*(D+3)+1)*noise r b p*P.atom y := by
  obtain ⟨v,u,hne,hs,ht,he⟩ := hf
  unfold value
  simp_rw [atom_next,open_next]
  exact triple_remainder T.law (kick_mean T P) (T.wave_fair P.A) (T.wave_fair P.B)
    (P.atom_pos Y.pos) ((Y.open_le hs).trans (by linarith))
    (open_after T Y ht) (by linarith only [Y.one])
    (kick_cov T S hs (fun e h => (he e h).1))
    (kick_cov T S ht (fun e h => (he e h).2)) (wave_cov T hs ht hne)

end Term

end
end ListEFL.Flow
end FlowKey

section FlowSlope
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {j : Option E} {m : E → ℝ} {P : Term E}
namespace Term
omit [Fintype V]

def slope (P : Term E) (y : E → ℝ) (e : E) :=
  (if P.key = some e then 1 else 0) + P.atom y *
    ((if e ∈ P.A then 1 else 0) + (if e ∈ P.B then 1 else 0))

def cost (P : Term E) (y h : E → ℝ) :=
  P.key.elim 0 h + P.atom y * ((∑ e ∈ P.A, h e)+(∑ e ∈ P.B, h e))

omit [Fintype E] [DecidableEq V] in
theorem slope_pos (P : Term E) (hy : ∀ e, 0 ≤ y e) (e : E) : 0 ≤ P.slope y e := by
  have ha := P.atom_pos hy
  unfold slope
  positivity

omit [DecidableEq V] in
theorem via_slope (P : Term E) (y h : E → ℝ) : P.cost y h = ∑ e, P.slope y e * h e := by
  have hh : (∑ e, (if P.key = some e then (1:ℝ) else 0) * h e) = P.key.elim 0 h := by
    cases P.key <;> simp [ite_mul]
  unfold slope cost
  simp only [add_mul,sum_add_distrib,hh,mul_assoc]
  simp [ite_mul,mul_sum,mul_add,sum_add_distrib]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem open_change {z h : E → ℝ} (hh : ∀ e, |z e-y e| ≤ h e) (s : Finset E) :
    |openMass s z-openMass s y| ≤ ∑ e ∈ s, h e := by
  rw [openMass,openMass,show (1 - ∑ e ∈ s, z e) - (1 - ∑ e ∈ s, y e) =
    -((∑ e ∈ s, z e) - ∑ e ∈ s, y e) by ring,abs_neg,← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => hh e)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem atom_change {z h : E → ℝ} (P : Term E) (hh : ∀ e, |z e-y e| ≤ h e) :
    |P.atom z-P.atom y| ≤ P.key.elim 0 h := by
  unfold atom
  cases P.key with
  | none => simp
  | some e => exact hh e

omit [DecidableEq E] in
theorem jump {z h : E → ℝ} (hf : P.Fits H) (Y : Bounded H y D) (Z : Bounded H z D)
    (hh : ∀ e, |z e-y e| ≤ h e) :
    |P.value z-P.value y| ≤ D^2 * P.cost y h := by
  obtain ⟨v,u,_,ha,hb,_⟩ := hf
  have h₀ := P.atom_pos Y.pos
  apply le_trans (triple_jump h₀ (Y.open_le ha) (Z.open_le ha) (Z.open_le hb) Y.one)
  exact mul_le_mul_of_nonneg_left (add_le_add (P.atom_change hh)
    (mul_le_mul_of_nonneg_left (add_le_add (open_change hh _) (open_change hh _)) h₀)) (sq_nonneg _)

omit [DecidableEq E] in
theorem active_cost (S : State H w m x y B) (hx : ∀ v, load H x v ≤ 1) (hf : P.Fits H) :
    P.cost y x ≤ 3*P.atom y := by
  obtain ⟨v,u,_,ha,hb,_⟩ := hf
  have hy : ∀ e, x e ≤ y e := fun e => (le_add_of_nonneg_left (S.chosen e)).trans (S.lower e)
  have h₀ := P.atom_pos (fun e => (S.live e).trans (hy e))
  have hk : P.key.elim 0 x ≤ P.atom y := by
    unfold atom
    cases P.key with
    | none => exact zero_le_one
    | some e => exact hy e
  have h₁ := (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => S.live i)).trans (hx v)
  have h₂ := (sum_le_sum_of_subset_of_nonneg hb (fun i _ _ => S.live i)).trans (hx u)
  unfold cost
  linarith only [hk,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) h₀]

end Term

end
end ListEFL.Flow
end FlowSlope

section FlowSeries
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

structure Series (E : Type) where
  Idx : Type
  support : Finset Idx
  terms : Idx → Term E
  factor : Idx → ℝ

namespace Series
omit [Fintype V]
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

section
variable (P : Series E)
def Fits (H : E → Finset V) := ∀ i ∈ P.support, (P.terms i).Fits H
def value (y : E → ℝ) := ∑ i ∈ P.support, P.factor i * (P.terms i).value y
def mass (y : E → ℝ) := ∑ i ∈ P.support, |P.factor i| * (P.terms i).atom y
def sensitivity (y : E → ℝ) (e : E) := ∑ i ∈ P.support, |P.factor i| * (P.terms i).slope y e
def cost (y h : E → ℝ) := ∑ i ∈ P.support, |P.factor i| * (P.terms i).cost y h

omit [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem cost_pos (hy : ∀ e, 0 ≤ y e) (hh : ∀ e, 0 ≤ h e) : 0 ≤ P.cost y h := by
  refine sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) ?_
  have hk : 0 ≤ (P.terms i).key.elim 0 h := by
    cases (P.terms i).key with
    | none => exact le_rfl
    | some e => exact hh e
  exact add_nonneg hk (mul_nonneg ((P.terms i).atom_pos hy)
    (add_nonneg (sum_nonneg fun e _ => hh e) (sum_nonneg fun e _ => hh e)))

omit [Fintype E] [DecidableEq V] in
theorem sensitivity_pos (hy : ∀ e, 0 ≤ y e) (e : E) : 0 ≤ P.sensitivity y e :=
  sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) ((P.terms i).slope_pos hy e)

omit [DecidableEq V] in
theorem by_entry (y h : E → ℝ) : P.cost y h = ∑ e, P.sensitivity y e * h e := by
  unfold cost sensitivity
  simp only [Term.via_slope,mul_sum,sum_mul,mul_assoc]
  exact sum_comm

omit [DecidableEq V] in
theorem limit (hu : ∀ e, P.sensitivity y e ≤ K) (hh : ∀ e, 0 ≤ h e) :
    P.cost y h ≤ K*∑ e, h e := by
  rw [P.by_entry,mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hu e) (hh e)

end

omit [DecidableEq E] in
theorem live_cost (S : State H w m x y B) (hx : ∀ v, load H x v ≤ 1) (hf : P.Fits H) :
    P.cost y x ≤ 3*P.mass y := by
  rw [mass,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left (Term.active_cost S hx (hf i hi)) (abs_nonneg _)

omit [DecidableEq E] in
theorem difference (hf : P.Fits H) (Y : Bounded H y D) (Z : Bounded H z D)
    (hh : ∀ e, |z e-y e| ≤ h e) :
    |P.value z-P.value y| ≤ D^2 * P.cost y h := by
  rw [value,value,← sum_sub_distrib,cost,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sub,abs_mul,mul_left_comm (D^2)]
  exact mul_le_mul_of_nonneg_left (Term.jump (hf i hi) Y Z hh) (abs_nonneg _)

theorem expected (T : Trial H x r d b p)
    (S : State H w m x y B) (Y : Bounded H y D) (hf : P.Fits H) :
    |T.law.mean (fun j => P.value (advance H x y p j) - P.value y)| ≤
      (2*(D+3)+1)*Term.noise r b p * P.mass y := by
  let F := fun i j => P.factor i *
    ((P.terms i).value (advance H x y p j) - (P.terms i).value y)
  have hi : ∀ j, P.value (advance H x y p j) - P.value y = ∑ i ∈ P.support, F i j := by
    intro j
    simp only [value,F,mul_sub,sum_sub_distrib]
  simp_rw [hi]
  rw [T.law.sum P.support F,mass,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun i hi => ?_
  unfold F
  rw [Law.mul,abs_mul,mul_left_comm ((2*(D+3)+1)*Term.noise r b p)]
  exact mul_le_mul_of_nonneg_left (Term.expected T S Y (hf i hi)) (abs_nonneg _)

end Series

end
end ListEFL.Flow
end FlowSeries

section FlowChanges
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

omit [Fintype V]

theorem Trial.absolute (T : Trial H x r d b p) (j : Option E) :
    (∑ e, |change H x p e j|) ≤ 4*r := by
  apply le_trans (sum_le_sum fun e _ => T.delta_bound j e)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum]
  have hh : (∑ e, gain j e) ≤ 1 := by cases j <;> simp [gain]
  linarith only [hh,T.hit_sum j,T.one,mul_le_mul_of_nonneg_right T.budget T.rp.le]

omit [DecidableEq E] in
theorem Bounded.mono (Y : Bounded H y D) (h : D ≤ K) : Bounded H y K :=
  ⟨Y.one.trans h,Y.pos,fun v => (Y.loads v).trans h⟩

namespace Series
variable {j : Option E} {m : E → ℝ} {P : Series E}

theorem cost_mean (T : Trial H x r d b p) (S : State H w m x y B) (hf : P.Fits H) :
    T.law.mean (fun j => P.cost y (fun e => |change H x p e j|)) ≤
      (12*p*r)*P.mass y := by
  have hy := fun e => (add_nonneg (S.chosen e) (S.live e)).trans (S.lower e)
  simp_rw [P.by_entry]
  rw [T.law.sum univ (fun e j => P.sensitivity y e * |change H x p e j|)]
  have hh := mul_le_mul_of_nonneg_left (live_cost S T.load_unit hf)
    (show 0 ≤ 4*p*r from mul_nonneg (mul_nonneg (by norm_num) T.step.le) T.rp.le)
  apply le_trans _ (hh.trans_eq (by ring))
  rw [P.by_entry,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [Law.mul,mul_left_comm (4*p*r)]
  exact mul_le_mul_of_nonneg_left (T.delta_mean e) (P.sensitivity_pos hy e)

theorem after (T : Trial H x r d b p) (S : State H w m x y B)
    (hw : ∀ e, 0 ≤ w e) (hl : ∀ v, load H w v ≤ 1)
    (hb : 0 ≤ B) (hj : 0 < T.law.mass j) :
    Bounded H (advance H x y p j) (2*B+1) := by
  have hp := T.step
  have hr := T.rp
  apply Bounded.mono ((T.next S hw hj).bounded hl (by positivity))
  linarith only [mul_le_mul_of_nonneg_right T.short hb]

theorem abs_mean (T : Trial H x r d b p) (S : State H w m x y B)
    (hw : ∀ e, 0 ≤ w e) (hl : ∀ v, load H w v ≤ 1)
    (hb : 0 ≤ B) (hf : P.Fits H) :
    T.law.mean (fun j => |P.value (advance H x y p j) - P.value y|) ≤
      (2*B+1)^2*((12*p*r)*P.mass y) := by
  have Y := (S.bounded hl hb).mono (show B+1 ≤ 2*B+1 by linarith only [hb])
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_mean T S hf) (sq_nonneg _))
  rw [← T.law.mul]
  refine T.law.mono fun j hj => difference hf Y (after T S hw hl hb hj) ?_
  intro e
  simp [advance]

theorem change_le (T : Trial H x r d b p) (S : State H w m x y B)
    (hw : ∀ e, 0 ≤ w e) (hl : ∀ v, load H w v ≤ 1)
    (hb : 0 ≤ B) (hf : P.Fits H) (hK : 0 ≤ K) (hs : ∀ e, P.sensitivity y e ≤ K)
    (hj : 0 < T.law.mass j) :
    |P.value (advance H x y p j) - P.value y| ≤ (2*B+1)^2*(K*(4*r)) := by
  have Y := (S.bounded hl hb).mono (show B+1 ≤ 2*B+1 by linarith only [hb])
  have hu := (P.limit hs (fun e => abs_nonneg (change H x p e j))).trans
    (mul_le_mul_of_nonneg_left (T.absolute j) hK)
  apply le_trans _ (mul_le_mul_of_nonneg_left hu (sq_nonneg _))
  apply difference hf Y (after T S hw hl hb hj)
  intro e
  simp [advance]

end Series

end
end ListEFL.Flow
end FlowChanges

section FlowSafe
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Series
omit [Fintype V]
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

/-- N bounds the mass of the terms, and K bounds the effect of fixing
one entry. Both bounds are tested on every vector with bounded loads. -/
structure Regular (P : Series E) (H : E → Finset V) (K N : ℝ) : Prop where
  fits : P.Fits H
  mass : ∀ {y D}, Bounded H y D → P.mass y ≤ D*N
  influence : ∀ {y D}, Bounded H y D → ∀ e, P.sensitivity y e ≤ D*K

def jumpSize (B r : ℝ) := (2*B+1)^2*(B+1)*(4*r)
def speed (B r : ℝ) :=
  ((2*((B+1)+3)+1)*(24*r^2+9)+(2*B+1)^2*(12*r))*(B+1)

def report (P : Series E) (N η : ℝ)
    (hb : 0 ≤ B) (hr : 0 < r) (hq : 0 ≤ q) (hK : 0 < K) (ha : 0 ≤ a) : Test E where
  value := P.value
  rate := q/(jumpSize B r*K)
  fee := a
  gap := η*N
  drift := q*speed B r*N
  speed := by unfold jumpSize; positivity
  price := ha

theorem noise_bound (T : Trial H x r d b p) (hp : p ≤ q) (h : b ≤ q) :
    Term.noise r b p ≤ p*q*(24*r^2+9) := by
  have hr := T.rp
  have hp' := T.step
  unfold Term.noise
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ p*r^2 by positivity),
    mul_le_mul_of_nonneg_left h (show 0 ≤ p*r^2 by positivity),
    mul_le_mul_of_nonneg_left h hp'.le]

theorem drift (T : Trial H x r d b p) (S : State H w m x y B)
    (hw : ∀ e, 0 ≤ w e) (hl : ∀ v, load H w v ≤ 1)
    (hb : 0 ≤ B) (hq : 0 ≤ q) (hp : p ≤ q) (h : b ≤ q)
    (hf : P.Regular H K N) :
    let F := fun j => P.value (advance H x y p j) - P.value y
    T.law.mean F + q*T.law.mean (fun j => |F j|) ≤ p*(q*speed B r*N) := by
  intro F
  have Y := S.bounded hl hb
  have h₁ := (le_abs_self _).trans (expected T S Y hf.fits)
  have h₂ := mul_le_mul_of_nonneg_left (abs_mean T S hw hl hb hf.fits) hq
  have hr := T.rp
  have hp' := T.step
  have hx : 0 ≤ P.mass y :=
    sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) ((P.terms i).atom_pos Y.pos)
  have hu := mul_le_mul_of_nonneg_right (noise_bound T hp h)
    (by positivity : 0 ≤ (2*((B+1)+3)+1)*P.mass y)
  have hv := mul_le_mul_of_nonneg_left (hf.mass Y)
    (by positivity : 0 ≤ p*q*((2*((B+1)+3)+1)*(24*r^2+9)+(2*B+1)^2*(12*r)))
  unfold speed
  dsimp [F]
  linarith only [h₁,h₂,hu,hv]

theorem safe (hf : P.Regular H K N) (hw : ∀ e, 0 ≤ w e) (hl : ∀ v, load H w v ≤ 1)
    (hb : 0 ≤ B) (hr : 0 < r) (hq : 0 ≤ q) (hK : 0 < K)
    (ha : 0 ≤ a) (hq' : q ≤ 1) (hp : p ≤ q) (h : b ≤ q) :
    (P.report N η hb hr hq hK ha).Safe H w r d b p B := by
  apply Test.safe _ hq hq'
  intro m x y S T
  refine ⟨?_,drift T S hw hl hb hq hp h hf⟩
  intro j hj
  have hjump : 0 < jumpSize B r*K := by unfold jumpSize; positivity
  have ht := change_le T S hw hl hb hf.fits
    (show 0 ≤ (B+1)*K by positivity) (hf.influence (S.bounded hl hb)) hj
  have hh : (2*B+1)^2*((B+1)*K*(4*r)) = jumpSize B r*K := by unfold jumpSize; ring
  rw [hh] at ht
  exact (mul_le_mul_of_nonneg_left ht (div_nonneg hq hjump.le)).trans_eq (div_mul_cancel₀ _ hjump.ne')

end Series

end
end ListEFL.Flow
end FlowSafe

section FlowRecover
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Series
omit [Fintype V]
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

theorem key_budget (hf : P.Regular H K N)
    (h₀ : ∀ e, 0 ≤ x e) (hx : ∀ v, load H x v ≤ d) (hd : 0 < d) :
    (∑ i ∈ P.support, |P.factor i| * (P.terms i).key.elim 0 x) ≤ d*N := by
  let z := fun e => x e/d
  have hz : Bounded H z 1 := by
    refine ⟨le_rfl, fun e => div_nonneg (h₀ e) hd.le,?_⟩
    intro v
    unfold load z
    rw [← sum_div]
    exact (div_le_one hd).mpr (hx v)
  have hh := mul_le_mul_of_nonneg_left (hf.mass hz) hd.le
  rw [one_mul,mass,mul_sum] at hh
  apply le_trans _ hh
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm d]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  unfold Term.atom
  cases (P.terms i).key with
  | none => simpa using hd.le
  | some e => exact (mul_div_cancel₀ _ hd.ne').symm.le

theorem partial_cost (hf : P.Regular H K N)
    (Y : Bounded H m 1) (h₀ : ∀ e, 0 ≤ x e) (hx : ∀ v, load H x v ≤ d) (hd : 0 < d) :
    P.cost m x ≤ 3*d*N := by
  have h₁ := key_budget hf h₀ hx hd
  have h₂ := mul_le_mul_of_nonneg_left (hf.mass Y) (show 0 ≤ 2*d by positivity)
  have hu : P.cost m x ≤ (∑ i ∈ P.support, |P.factor i| * (P.terms i).key.elim 0 x) +
      (2*d)*P.mass m := by
    rw [cost,mass,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨v,u,_,ha,hb,_⟩ := hf.fits i hi
    have hs := (sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => h₀ i)).trans (hx v)
    have ht := (sum_le_sum_of_subset_of_nonneg hb (fun i _ _ => h₀ i)).trans (hx u)
    have hh := mul_le_mul_of_nonneg_left (add_le_add hs ht)
      (mul_nonneg (abs_nonneg (P.factor i)) ((P.terms i).atom_pos Y.pos))
    unfold Term.cost
    linarith only [hh]
  linarith only [h₁,h₂,hu]

theorem partial_change (hf : P.Regular H K N)
    (S : State H w m x y B) (hx : ∀ v, load H x v ≤ d) (hd : 0 < d) (hd' : d ≤ 1) :
    |P.value (m+x)-P.value m| ≤ 12*d*N := by
  have Y : Bounded H m 1 := ⟨le_rfl,S.chosen,S.proper⟩
  have Z : Bounded H (m+x) 2 := by
    refine ⟨by norm_num,fun e => add_nonneg (S.chosen e) (S.live e),?_⟩
    intro v
    rw [load_add]
    linarith only [S.proper v,hx v,hd']
  have hh : ∀ e, |(m+x) e - m e| ≤ x e := by intro e; simp [abs_of_nonneg (S.live e)]
  have hu := difference hf.fits (Y.mono (by norm_num : (1:ℝ) ≤ 2)) Z hh
  linarith only [hu,partial_cost hf Y S.live hx hd]

theorem recover (hf : P.Regular H K N) (S : State H w m x y B)
    (hw : ∀ v, load H w v ≤ 1) (hx : ∀ v, load H x v ≤ d) (hd : 0 < d) (hd' : d ≤ 1)
    (hb : 0 ≤ B) :
    |P.value m-P.value y| ≤ 12*d*N + (B+1)^2 * P.cost (m+x) (fun e => y e-(m e+x e)) := by
  have Z := S.bounded hw hb
  have Y : Bounded H (m+x) (B+1) := by
    refine ⟨Z.one,fun e => add_nonneg (S.chosen e) (S.live e),?_⟩
    exact fun v => (sum_le_sum fun e _ => S.lower e).trans (Z.loads v)
  have hh : ∀ e, |y e - (m+x) e| ≤ y e-(m e+x e) := by
    intro e
    exact (abs_of_nonneg (sub_nonneg.mpr (S.lower e))).le
  have hu := difference hf.fits Y Z hh
  rw [abs_sub_comm]
  exact (abs_sub_le _ (P.value (m+x)) _).trans
    ((add_le_add hu (partial_change hf S hx hd hd')).trans_eq (add_comm _ _))

end Series

end
end ListEFL.Flow
end FlowRecover

section FlowSigns
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Series
omit [Fintype V]
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

def signed (P : Series E) (s : Bool) : Series E :=
  { P with factor := fun i => if s then P.factor i else -P.factor i }

section
omit [Fintype E] [DecidableEq E] [DecidableEq V]
@[simp] theorem signed_yes (P : Series E) (y : E → ℝ) :
    (P.signed true).value y = P.value y := by simp [signed,value]

@[simp] theorem signed_no (P : Series E) (y : E → ℝ) :
    (P.signed false).value y = -P.value y := by simp [signed,value,sum_neg_distrib]
end

theorem Regular.signed (h : P.Regular H K N) (s : Bool) : (P.signed s).Regular H K N := by
  constructor
  · exact h.fits
  · intro y D Y
    cases s <;> simpa [Series.signed,Series.mass] using h.mass Y
  · intro y D Y e
    cases s <;> simpa [Series.signed,sensitivity] using h.influence Y e

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem estimate {s : Bool} {C : ℝ}
    (hb : 0 ≤ B) (hr : 0 < r) (hq : 0 ≤ q) (hK : 0 < K)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (ht : k*p = t)
    (hd : t*(q*speed B r) ≤ d)
    (h : ((P.signed s).report N d hb hr hq hK hC).bill w p k y < C) :
    (P.signed s).value y ≤ (P.signed s).value w + 2*d*N := by
  have hu := ((P.signed s).report N d hb hr hq hK hC).success h
  dsimp only [report] at hu
  rw [← ht] at hd
  linarith only [hu,mul_le_mul_of_nonneg_right hd hN]

omit [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem both {C : ℝ}
    (hb : 0 ≤ B) (hr : 0 < r) (hq : 0 ≤ q) (hK : 0 < K)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (ht : k*p = t)
    (hd : t*(q*speed B r) ≤ d)
    (h : ∀ s, ((P.signed s).report N d hb hr hq hK hC).bill w p k y < C) :
    |P.value y-P.value w| ≤ 2*d*N := by
  have h₁ := estimate hb hr hq hK hC hN ht hd (h true)
  have h₂ := estimate hb hr hq hK hC hN ht hd (h false)
  simp only [signed_yes,signed_no] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

end Series

end
end ListEFL.Flow
end FlowSigns

section FlowWatch
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Series
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

variable [Fintype I]

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] in
theorem paid {a : I → ℝ} {G : I × Bool → ℝ} (h : ∀ i, 0 ≤ G i) :
    ∃ A : Finset I, (∑ i ∈ A, a i) ≤ ∑ i, G i ∧
      ∀ i ∉ A, ∀ s, G (i,s) < a i := by
  let W := fun i => ∑ s : Bool, G (i,s)
  let A := univ.filter fun i => a i ≤ W i
  refine ⟨A,?_,?_⟩
  · apply le_trans (b := ∑ i ∈ A, W i) (sum_le_sum fun i hi => (mem_filter.mp hi).2)
    rw [Fintype.sum_prod_type]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sum_nonneg fun _ _ => h _
  · intro i hi s
    have hh : W i < a i := lt_of_not_ge fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)
    exact lt_of_le_of_lt (single_le_sum (f := fun s => G (i,s)) (fun _ _ => h _) (mem_univ s)) hh

variable {F : I → Series E} {scale cap fee : I → ℝ}

theorem watch (U : Run H w r d b p B L k) (hb : 0 ≤ B) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hp : p ≤ q) (hc : b ≤ q) (hd : (k:ℝ)*p*(q*speed B r) ≤ d)
    (h₀ : ∀ v, load H w v ≤ 1-2*d)
    (ha : ∀ i, 0 ≤ fee i) (hK : ∀ i, 0 < cap i) (hN : ∀ i, 0 ≤ scale i)
    (hf : ∀ i, (F i).Regular H (cap i) (scale i)) :
    ∃ m x y, State H w m x y B ∧ (∀ v, (1+d*p/2)^k * load H x v ≤ 1-d) ∧
      ∃ A : Finset I,
        loss m x y/4 + (∑ i ∈ A, fee i) ≤
        Fintype.card V * Real.exp (-(L*d)) + 2*∑ i, fee i *
          Real.exp (-(q/(jumpSize B r*cap i)*(d*scale i))) ∧
        ∀ i ∉ A, |(F i).value y-(F i).value w| ≤ 2*d*scale i := by
  have hr : 0 < r := zero_lt_one.trans_le U.one
  have hw : ∀ v, load H w v ≤ 1 := fun v => (U.initial v).trans (sub_le_self _ U.slack.le)
  let Z := fun a : I × Bool =>
    ((F a.1).signed a.2).report (scale a.1) d hb hr hq (hK a.1) (ha a.1)
  have ht : ∀ i ∈ univ, (Z i).Safe H w r d b p B := fun i _ =>
    safe ((hf i.1).signed i.2) U.start hw hb hr hq (hK i.1) (ha i.1) hq' hp hc
  obtain ⟨m,x,y,S,hx,hh⟩ := U.observe h₀ ht
  obtain ⟨A,hs,he⟩ := paid (a := fee) (G := fun i => (Z i).bill w p k y)
    (fun i => (Z i).nonneg w p k y)
  refine ⟨_,_,_,S,hx,A,?_,?_⟩
  · apply le_trans (add_le_add_right hs _)
    apply le_trans hh
    apply le_of_eq
    congr 1
    rw [Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [Z,report,two_mul]
  · intro i hi
    exact both hb hr hq (hK i) (ha i) (hN i) rfl hd (he i hi)

end Series

end
end ListEFL.Flow
end FlowWatch

section FlowLedger
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Series
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

variable [Fintype I]
variable {F : I → Series E} {scale cap fee : I → ℝ}

def coeff (T : Finset E) (e : E) : ℝ := if e ∈ T then 1 else 0

/-- The matching, the exceptional tests, and the residual error. The
auxiliary vector z has bounded loads. The same nonnegative error vector
h works for all the tests. -/
def Outcome (H : E → Finset V) (w : E → ℝ) (d J : ℝ)
    (F : I → Series E) (scale fee : I → ℝ) : Prop :=
  ∃ (T : Finset E) (A : Finset I) (z h : E → ℝ),
    Repair.Matching H T ∧ (∀ e ∈ T, 0 < w e) ∧ Bounded H z 2 ∧
    (∀ e, 0 ≤ h e) ∧ (∑ e, h e) + (∑ i ∈ A, fee i) ≤ J ∧
    ∀ i ∉ A, |(F i).value (coeff T)-(F i).value w| ≤
      14*d*scale i + (F i).cost z h

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem dilate (P : Series E) (z h : E → ℝ) (a : ℝ) :
    P.cost z (fun e => a*h e) = a*P.cost z h := by
  rw [cost,cost,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold Term.cost
  rw [← mul_sum,← mul_sum]
  cases (P.terms i).key <;> simp <;> ring

omit [Fintype V] [Fintype I] in
theorem extract (S : State H w m x y B) (hx : ∀ v, load H x v ≤ d)
    (hd : 0 < d) (hd' : d ≤ 1) (hb : 0 ≤ B) (hw : ∀ v, load H w v ≤ 1)
    (ha : ∀ i, 0 ≤ fee i) (hf : ∀ i, (F i).Regular H (cap i) (scale i))
    {A : Finset I} (hC : loss m x y/4 + (∑ i ∈ A, fee i) ≤ a)
    (he : ∀ i ∉ A, |(F i).value y-(F i).value w| ≤ 2*d*scale i) :
    Outcome H w d (4*(B+1)^2*a) F scale fee := by
  let h := fun e => y e-(m e+x e)
  have hp : ∀ e, 0 ≤ h e := fun e => sub_nonneg.mpr (S.lower e)
  have Hm : coeff (Flow.support m) = m := by
    funext e
    rcases S.integral e with hu|hu <;> simp [coeff,Flow.support,hu]
  refine ⟨Flow.support m,A,m+x,(fun e => (B+1)^2*h e),support_matching S,
    fun e he => S.listed e (mem_filter.mp he).2,?_,fun e => mul_nonneg (sq_nonneg _) (hp e),?_,?_⟩
  · refine ⟨by norm_num,fun e => add_nonneg (S.chosen e) (S.live e),?_⟩
    intro v
    rw [load_add]
    linarith only [S.proper v,hx v,hd']
  · rw [← mul_sum]
    have hu := sum_nonneg (s := A) fun i _ => ha i
    have h₁ : 1 ≤ 4*(B+1)^2 := by nlinarith
    change (B+1)^2*loss m x y + _ ≤ _
    linarith only [mul_le_mul_of_nonneg_left hC (sq_nonneg (B+1)),
      mul_le_mul_of_nonneg_right h₁ hu]
  · intro i hi
    rw [Hm,dilate]
    apply le_trans (abs_sub_le _ ((F i).value y) _)
    unfold h
    linarith only [recover (hf i) S hw hx hd hd' hb,he i hi]

end Series

end
end ListEFL.Flow
end FlowLedger

section FlowSeriesRun
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Series
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

variable [Fintype I]
theorem select_rate (U : Timing r d M t B c) :
    ∃ q n₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ t*(q*speed B r) ≤ d ∧
      ∀ n : ℝ, n₀ ≤ n → 0 < n ∧ 1 ≤ c*n*(1-d) ∧ B*M/n ≤ q := by
  have hr := U.rp
  have ht := U.time
  have hb := U.bp
  have hd := U.delta
  have hc := U.rate
  have hD : 0 < speed B r := by unfold speed; positivity
  have h₀ : 0 < 1-d := by linarith only [U.small]
  let q := min 1 (d/(t*speed B r))
  have hq : 0 < q := by unfold q; positivity
  refine ⟨q,max (max 1 (1/(c*(1-d)))) (B*M/q),hq,min_le_left _ _,?_,?_⟩
  · rw [mul_left_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · intro n hn
    obtain ⟨ha,h₂⟩ := max_le_iff.mp hn
    obtain ⟨ha,h₁⟩ := max_le_iff.mp ha
    have h := zero_lt_one.trans_le ha
    refine ⟨h,?_,(div_le_iff₀ h).mpr ?_⟩
    · linarith only [(div_le_iff₀ (by positivity : 0 < c*(1-d))).mp h₁]
    · rw [mul_comm q n]
      exact (div_le_iff₀ hq).mp h₂

theorem outcome (U : Timing r d M t B c)
    (hn : 0 < n) (h₀ : 1 ≤ c*n*(1-d)) (hM : B*M/n ≤ q)
    (hq : 0 < q) (hq' : q ≤ 1) (hD : t*(q*speed B r) ≤ d)
    (hr : Shape H r) (hw : ∀ e, 0 ≤ w e) (hu : ∀ v, load H w v ≤ 1-2*d)
    (hpair : ∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, w e ≤ M/n)
    {F : I → Series E} {scale cap fee : I → ℝ}
    (ha : ∀ i, 0 ≤ fee i) (hK : ∀ i, 0 < cap i) (hN : ∀ i, 0 ≤ scale i)
    (hf : ∀ i, (F i).Regular H (cap i) (scale i)) :
    Outcome H w d
      (4*(B+1)^2*((Fintype.card V : ℝ)*Real.exp (-(c*n*d)) +
        2*∑ i, fee i * Real.exp (-(q/(jumpSize B r*cap i)*(d*scale i))))) F scale fee := by
  obtain ⟨p,k,hk,hp,R⟩ := U.schedule hn h₀ (1/q) hr hw hu hpair
  have hs : p ≤ q := by
    rw [one_div,← div_eq_mul_inv] at hp
    exact (div_le_one hq).mp (hp.trans (by norm_num))
  have ht : (k:ℝ)*p*(q*speed B r) ≤ d := by rw [hk]; exact hD
  obtain ⟨m,x,y,S,hx,A,hc,he⟩ := watch R U.bp.le hq.le hq' hs hM ht hu ha hK hN hf
  exact extract S (fun v => U.little R.step hk (hx v) (load_nonneg S.live v)) U.delta
    R.dsmall U.bp.le (fun v => (R.initial v).trans (sub_le_self _ R.slack.le)) ha hf hc he

omit [Fintype V] [Fintype I] in
theorem Outcome.mono {F : I → Series E} {scale fee : I → ℝ}
    (h : Outcome H w d a F scale fee) (hab : a ≤ b) : Outcome H w d b F scale fee := by
  obtain ⟨T,A,z,h₀,ht,hl,hz,h₁,h₂,h₃⟩ := h
  exact ⟨T,A,z,h₀,ht,hl,hz,h₁,h₂.trans hab,h₃⟩

/-- Simultaneous estimates for prescribed assignments and nonuse
indicators. The costs of the tests determine an explicit error budget. -/
theorem simultaneous (hr : 1 ≤ r) (hd : 0 < d) (hd' : d ≤ 1/4) (hm : 0 ≤ M) :
    ∃ n₀ a α β : ℝ, 0 < a ∧ 0 < α ∧ 0 < β ∧
      ∀ n : ℝ, n₀ ≤ n →
      ∀ (E V I : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
        [Fintype I] (H : E → Finset V) (w : E → ℝ) (F : I → Series E)
        (scale cap fee : I → ℝ), Shape H r → (∀ e, 0 ≤ w e) →
        (∀ v, load H w v ≤ 1-2*d) →
        (∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, w e ≤ M/n) →
        (∀ i, 0 ≤ fee i) → (∀ i, 0 < cap i) → (∀ i, 0 ≤ scale i) →
        (∀ i, (F i).Regular H (cap i) (scale i)) →
        Outcome H w d
          (a*((Fintype.card V : ℝ)*Real.exp (-(α*n)) +
            2*∑ i, fee i * Real.exp (-(β*(scale i/cap i))))) F scale fee := by
  obtain ⟨t,B,c,U⟩ := timing hr hd hd' hm
  obtain ⟨q,n₀,hq,hq',hq'',h₀⟩ := select_rate U
  have hb := U.bp
  have hr' := U.rp
  have hc := U.rate
  have hj : 0 < jumpSize B r := by unfold jumpSize; positivity
  refine ⟨n₀,4*(B+1)^2,c*d,q*d/jumpSize B r,by positivity,by positivity,by positivity,?_⟩
  intro n hn E V I _ _ _ _ _ H w F scale cap fee hH hw hu hpair ha hK hN hf
  obtain ⟨hn',h₁,h₂⟩ := h₀ n hn
  have h := outcome U hn' h₁ h₂ hq hq' hq'' hH hw hu hpair ha hK hN hf
  have he : ∀ i, q/(jumpSize B r*cap i)*(d*scale i) = (q*d/jumpSize B r)*(scale i/cap i) := by
    intro i
    have hi := hK i
    field_simp
  simp_rw [he,show c*n*d = c*d*n by ring] at h
  exact h

end Series

end
end ListEFL.Flow
end FlowSeriesRun

section FlowCost
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Series
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

variable [Fintype I]

theorem exponent (h : 0 < a) (hb : 0 < β) (z : ℕ) :
    ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → n^z*n^z * Real.exp (-(β*n)) ≤ 1/(4*a) := by
  obtain ⟨n₀,hh⟩ := tail_bound (z+z) hb (show 0 < 1/(4*a) by positivity)
  exact ⟨n₀,fun n hn => by rw [← pow_add]; exact hh n hn⟩

theorem account {R fee : I → ℝ} {k : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hf : ∀ i, 0 ≤ fee i)
    (hr : ∀ i, n ≤ R i)
    (h₁ : ∀ i, (R i)^k*(R i)^k*Real.exp (-(β*R i)) ≤ 1/(4*a))
    (h₂ : ∑ i, fee i/(R i)^k ≤ N) :
    (n^k)*(∑ i, fee i*Real.exp (-(β*R i))) ≤ N*(1/(4*a)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (by positivity))
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hi := hr i
  have hp := hn.trans_le hi
  have hs : n^k * (R i)^k * Real.exp (-(β*R i)) ≤ 1/(4*a) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn.le hi k) (pow_nonneg hp.le k)) (Real.exp_pos _).le).trans (h₁ i)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hs (hf i)]

theorem budget {A D : ℝ} (z : ℕ) (ha : 0 < a) (hn : 0 < n) (hN : 0 ≤ N)
    (hV' : A ≤ N*n^z)
    (hv : n^z*n^z*Real.exp (-(α*n)) ≤ 1/(4*a))
    (hT : n^z*D ≤ N*(1/(4*a))) :
    a*(A*Real.exp (-(α*n)) + 2*D) ≤ N/n^z := by
  apply (le_div_iff₀ (by positivity)).mpr
  have hu := mul_le_mul_of_nonneg_left hV'
    (by positivity : 0 ≤ n^z*Real.exp (-(α*n)))
  have h₁ : n^z*(A*Real.exp (-(α*n))) ≤ N*(1/(4*a)) := by
    linarith only [hu,mul_le_mul_of_nonneg_left hv hN]
  have hh := mul_inv_cancel₀ (show 4*a ≠ 0 by positivity)
  rw [one_div] at h₁ hT
  have ht : N*(4*a*(4*a)⁻¹) = N := by rw [hh,mul_one]
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le, mul_le_mul_of_nonneg_left hT ha.le,
    ht,hN]

end Series

end
end ListEFL.Flow
end FlowCost

section FlowUniform
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
namespace Series
variable {j : Option E} {m z h : E → ℝ} {P : Series E} {q M n N α β η : ℝ}

/-- One scale-free summability condition allows many tests at different
scales. The exponent z may be any fixed natural number. -/
theorem uniform (hr : 1 ≤ r) (hd : 0 < d) (hd' : d ≤ 1/4) (hm : 0 ≤ M) (z : ℕ) :
    ∃ n₀ : ℝ, ∀ n N : ℝ, n₀ ≤ n → n ≤ N →
      ∀ (E V I : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
        [Fintype I] (H : E → Finset V) (w : E → ℝ) (F : I → Series E)
        (scale cap fee : I → ℝ), (Fintype.card V : ℝ) ≤ N*n^z →
        Shape H r → (∀ e, 0 ≤ w e) → (∀ v, load H w v ≤ 1-2*d) →
        (∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, w e ≤ M/n) →
        (∀ i, 0 ≤ fee i) → (∀ i, 0 < cap i) → (∀ i, n ≤ scale i/cap i) →
        (∑ i, fee i/(scale i/cap i)^z ≤ N) →
        (∀ i, (F i).Regular H (cap i) (scale i)) →
        Outcome H w d (N/n^z) F scale fee := by
  obtain ⟨n₀,a,α,β,ha,hα,hβ,hh⟩ := simultaneous hr hd hd' hm
  obtain ⟨n₁,h₁⟩ := exponent ha hα z
  obtain ⟨n₂,h₂⟩ := exponent ha hβ z
  refine ⟨max (max 1 n₀) (max n₁ n₂),?_⟩
  intro n N hn hN E V I _ _ _ _ _ H w F scale cap fee hV hH hw hu hp hf hk hs hcost hreg
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp hn
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₃
  obtain ⟨h₇,h₈⟩ := max_le_iff.mp h₄
  have h := zero_lt_one.trans_le h₅
  have hs' : ∀ i, 0 ≤ scale i := by
    intro i
    exact (mul_pos h (hk i)).le.trans ((le_div_iff₀ (hk i)).mp (hs i))
  have he := hh n h₆ _ _ _ H w F scale cap fee hH hw hu hp hf hk hs' hreg
  exact he.mono (budget z ha h (h.le.trans hN) hV (h₁ n h₇)
    (account h ha hf hs (fun i => h₂ _ (h₈.trans (hs i))) hcost))

omit [Fintype V] in
theorem residual_error (hf : P.Regular H K N) (Z : Bounded H z 2)
    (hh : ∀ e, 0 ≤ h e) (hK : 0 ≤ K) (h₁ : ∑ e, h e ≤ a) :
    P.cost z h ≤ 2*K*a :=
  (P.limit (hf.influence Z) hh).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))

end Series

end
end ListEFL.Flow
end FlowUniform
