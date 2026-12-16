module

public import ListEFL.Matching
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowLaw
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

/-- A finite law, used for the choice of the next assignment. -/
structure Law (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  pos : ∀ i, 0 ≤ mass i
  total : ∑ i, mass i = 1

namespace Law
variable (μ : Law Ω) {F G : Ω → ℝ}

def mean (F : Ω → ℝ) : ℝ := ∑ i, μ.mass i * F i

@[simp] theorem const (a : ℝ) : μ.mean (fun _ => a) = a := by
  rw [mean, ← sum_mul, μ.total, one_mul]

theorem mono (h : ∀ i, 0 < μ.mass i → F i ≤ G i) : μ.mean F ≤ μ.mean G := by
  refine sum_le_sum fun i _ => ?_
  rcases (μ.pos i).eq_or_lt with he|hi
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h i hi) hi.le

theorem add (F G : Ω → ℝ) : μ.mean (fun i => F i + G i) = μ.mean F + μ.mean G := by
  simp only [mean, mul_add, sum_add_distrib]

theorem sub (F G : Ω → ℝ) : μ.mean (fun i => F i - G i) = μ.mean F - μ.mean G := by
  simp only [mean, mul_sub, sum_sub_distrib]

theorem mul (a : ℝ) (F : Ω → ℝ) : μ.mean (fun i => a * F i) = a * μ.mean F := by
  simp only [mean, Finset.mul_sum, mul_left_comm (μ.mass _) a]

theorem sum (s : Finset I) (F : I → Ω → ℝ) :
    μ.mean (fun i => ∑ j ∈ s, F j i) = ∑ j ∈ s, μ.mean (F j) := by
  simp only [mean, Finset.mul_sum]
  exact sum_comm

theorem choose (h : μ.mean F ≤ a) : ∃ i, 0 < μ.mass i ∧ F i ≤ a := by
  by_contra! hn
  obtain ⟨i,hi⟩ : ∃ i, 0 < μ.mass i := by
    by_contra! h'
    have := sum_nonpos (s := univ) fun i _ => h' i
    linarith [μ.total]
  suffices μ.mean (fun _ => a) < μ.mean F by simpa using this.not_ge (by simpa)
  apply sum_lt_sum
  · intro j _
    rcases (μ.pos j).eq_or_lt with he|hj
    · simp [← he]
    exact (mul_lt_mul_of_pos_left (hn j hj) hj).le
  · exact ⟨i, mem_univ _, mul_lt_mul_of_pos_left (hn i hi) hi⟩

/-- The exponential estimate uses the mean absolute increment.
The time step is absorbed in the two first-moment bounds. -/
theorem exponential {q : ℝ} (hl : 0 ≤ L) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hjump : ∀ i, 0 < μ.mass i → L * |F i - a| ≤ q)
    (hmean : μ.mean (fun i => F i - a) ≤ b)
    (habs : μ.mean (fun i => |F i - a|) ≤ c)
    (hd : b + q*c ≤ d) :
    μ.mean (fun i => Real.exp (L*(F i - d))) ≤ Real.exp (L*a) := by
  have he : μ.mean (fun i => Real.exp (L*(F i - a))) ≤ Real.exp (L*d) := by
    refine le_trans (μ.mono (G := fun i => 1 + L * ((F i - a) + q * |F i - a|)) ?_) ?_
    · intro i hi
      have ht : |L * (F i - a)| ≤ q := by rw [abs_mul, abs_of_nonneg hl]; exact hjump i hi
      have hu := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (ht.trans hq'))).2
      have hs := mul_le_mul_of_nonneg_right ht (abs_nonneg (L * (F i - a)))
      rw [← sq, sq_abs, abs_mul, abs_of_nonneg hl] at hs
      linarith only [hu,hs]
    rw [μ.add, μ.const, μ.mul, μ.add, μ.mul]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
      ((add_le_add hmean (mul_le_mul_of_nonneg_left habs hq)).trans hd) hl) 1)
      (by linarith only [Real.add_one_le_exp (L*d)])
  have hh : ∀ i, Real.exp (L*(F i - d)) =
      Real.exp (L*(a-d)) * Real.exp (L*(F i-a)) := by
    intro i
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hh]
  rw [μ.mul]
  apply le_trans (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le)
  rw [← Real.exp_add, show L*(a-d)+L*d = L*a by ring]

end Law

end
end ListEFL.Flow
end FlowLaw

section FlowEdges
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

def through (H : E → Finset V) (v : V) := univ.filter fun e => v ∈ H e
def load (H : E → Finset V) (x : E → ℝ) (v : V) := ∑ e ∈ through H v, x e

/-- The closed conflict neighbourhood. -/
def touch (H : E → Finset V) (e : E) :=
  univ.filter fun f => (H e ∩ H f).Nonempty

def collisions (H : E → Finset V) (x : E → ℝ) (e : E) := ∑ f ∈ touch H e, x f

structure Shape (H : E → Finset V) (r : ℝ) : Prop where
  one : 1 ≤ r
  rank : ∀ e, ((H e).card : ℝ) ≤ r
  inhabited : ∀ e, (H e).Nonempty

structure Small (H : E → Finset V) (x : E → ℝ) (d b : ℝ) : Prop where
  nonneg : ∀ e, 0 ≤ x e
  loads : ∀ v, load H x v ≤ 1-d
  pairs : ∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, x e ≤ b

omit [Fintype V]
section
omit [DecidableEq E]
@[simp] theorem through_iff : e ∈ through H v ↔ v ∈ H e := by simp [through]

@[simp] theorem touch_iff : f ∈ touch H e ↔ ∃ v ∈ H e, v ∈ H f := by
  simp [touch, Finset.Nonempty]

theorem self_touch (hr : Shape H r) (e : E) : e ∈ touch H e := by
  obtain ⟨v,hv⟩ := hr.inhabited e
  exact touch_iff.mpr ⟨v,hv,hv⟩

theorem touch_symm : f ∈ touch H e ↔ e ∈ touch H f := by
  simp only [touch_iff, and_comm]

theorem load_nonneg (h : ∀ e, 0 ≤ x e) (v : V) : 0 ≤ load H x v :=
  sum_nonneg fun i _ => h i

omit [Fintype E] in
theorem cover {T : Finset I} {A : I → Finset E} {z : E → ℝ}
    (hz : ∀ e, 0 ≤ z e) (hc : ∀ e ∈ s, ∃ i ∈ T, e ∈ A i)
    (hb : ∀ i ∈ T, ∑ e ∈ A i, z e ≤ b) :
    ∑ e ∈ s, z e ≤ T.card * b := by
  classical
  calc
    _ ≤ ∑ e ∈ s, ∑ i ∈ T, if e ∈ A i then z e else 0 := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨i,hi,he'⟩ := hc e he
      have ht := single_le_sum (f := fun j => if e ∈ A j then z e else 0)
        (fun j _ => ite_nonneg (hz e) le_rfl) hi
      simpa [he'] using ht
    _ ≤ ∑ i ∈ T, ∑ e ∈ A i, z e := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun e he => (mem_filter.mp he).2) (fun e _ _ => hz e)
    _ ≤ ∑ _i ∈ T, b := sum_le_sum hb
    _ = _ := by simp

theorem collision_nonneg (hx : ∀ e, 0 ≤ x e) (e : E) : 0 ≤ collisions H x e :=
  sum_nonneg fun i _ => hx i

end
theorem collision_le (hr : Shape H r) (hd : 0 ≤ d) (hs : Small H x d b) (e : E) :
    collisions H x e ≤ r := by
  have ha : ∀ v ∈ H e, ∑ f ∈ through H v, x f ≤ 1 := fun v _ =>
    (hs.loads v).trans (sub_le_self _ hd)
  apply le_trans (cover (T := H e) (A := through H) hs.nonneg (s := touch H e) ?_ ha)
  · simpa using hr.rank e
  · intro f hf
    obtain ⟨v,hv,hf⟩ := touch_iff.mp hf
    exact ⟨v,hv,through_iff.mpr hf⟩

theorem touch_at (hr : Shape H r) (hb : 0 ≤ b) (hs : Small H x d b)
    (hne : v ∉ H e) :
    ∑ f ∈ through H v ∩ touch H e, x f ≤ r*b := by
  have hu : ∀ u ∈ H e, ∑ f ∈ through H v ∩ through H u, x f ≤ b := by
    intro u he
    exact hs.pairs v u fun h => hne (h.symm ▸ he)
  apply le_trans (cover (T := H e) (A := fun u => through H v ∩ through H u)
    hs.nonneg (s := through H v ∩ touch H e) ?_ hu) (mul_le_mul_of_nonneg_right (hr.rank e) hb)
  intro f hf
  obtain ⟨hv,hf⟩ := mem_inter.mp hf
  obtain ⟨u,hu,huf⟩ := touch_iff.mp hf
  exact ⟨u,hu,mem_inter.mpr ⟨hv, through_iff.mpr huf⟩⟩

end
end ListEFL.Flow
end FlowEdges

section FlowTrial
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

structure Trial (H : E → Finset V) (x : E → ℝ) (r d b p : ℝ)
    : Prop extends Shape H r, Small H x d b where
  slack : 0 < d
  dsmall : d ≤ 1
  pair : 0 ≤ b
  step : 0 < p
  short : p*r ≤ 1/2
  budget : p*(∑ e, x e) ≤ 1

def gain (j : Option E) (e : E) : ℝ := if j = some e then 1 else 0

def hit (s : Finset E) (j : Option E) : Prop := ∃ e ∈ s, j = some e

def survivor (H : E → Finset V) (x : E → ℝ) (p : ℝ) (j : Option E) (e : E) :=
  if hit (touch H e) j then 0 else (1-p)*x e / (1-p*collisions H x e)

def change (H : E → Finset V) (x : E → ℝ) (p : ℝ) (e : E) (j : Option E) :=
  gain j e + survivor H x p j e - x e

namespace Trial
omit [Fintype V]
variable (T : Trial H x r d b p)
include T

def law : Law (Option E) where
  mass j := match j with
    | none => 1 - p*(∑ e, x e)
    | some e => p*x e
  pos j := by
    cases j with
    | none => exact sub_nonneg.mpr T.budget
    | some e => exact mul_nonneg T.step.le (T.nonneg e)
  total := by rw [Fintype.sum_option]; simp only [← mul_sum]; ring

theorem ps : p ≤ 1/2 := (le_mul_of_one_le_right T.step.le T.one).trans T.short
theorem rp : 0 < r := lt_of_lt_of_le zero_lt_one T.one
theorem pr : p ≤ p*r := le_mul_of_one_le_right T.step.le T.one
theorem denom (e : E) : 1/2 ≤ 1-p*collisions H x e := by
  have := (mul_le_mul_of_nonneg_left (collision_le T.toShape T.slack.le T.toSmall e)
    T.step.le).trans T.short
  linarith
theorem dp (e : E) : 0 < 1-p*collisions H x e := lt_of_lt_of_le (by norm_num) (T.denom e)

theorem hit_mean (s : Finset E) (a : ℝ) :
    T.law.mean (fun j => if hit s j then a else 0) = p * (∑ e ∈ s, x e) * a := by
  rw [Law.mean, Fintype.sum_option]
  simp [law, hit, mul_ite, ← sum_mul, ← mul_sum]

theorem gain_mean (e : E) : T.law.mean (fun j => gain j e) = p*x e := by
  rw [Law.mean]
  simp [gain, mul_ite, law]

theorem result (e : E) : T.law.mean (fun j => survivor H x p j e) = (1-p)*x e := by
  let a := (1-p)*x e / (1-p*collisions H x e)
  have h : ∀ j, survivor H x p j e =
      a - (if hit (touch H e) j then a else 0) := by
    intro j
    unfold survivor
    split <;> simp [a]
  simp_rw [h]
  rw [Law.sub, Law.const, T.hit_mean]
  change a - p * collisions H x e * a = _
  rw [← one_sub_mul, show a = (1-p)*x e / (1-p*collisions H x e) from rfl, mul_div_cancel₀ _ (T.dp e).ne']

theorem fair (e : E) : T.law.mean (change H x p e) = 0 := by
  unfold change
  rw [Law.sub, Law.const, Law.add, T.gain_mean, T.result]
  ring

theorem live_pos (j : Option E) (e : E) : 0 ≤ survivor H x p j e := by
  unfold survivor
  split
  · exact le_rfl
  exact div_nonneg (mul_nonneg (by linarith only [T.ps]) (T.nonneg _)) (T.dp e).le

theorem live_le (j : Option E) (e : E) : survivor H x p j e ≤ (1+2*p*r)*x e := by
  have hx := T.nonneg e
  have hp := T.step
  have hr := T.rp
  unfold survivor
  split
  · positivity
  apply (div_le_iff₀ (T.dp e)).mpr
  have hu := mul_le_mul_of_nonneg_left (collision_le T.toShape T.slack.le T.toSmall e) hp.le
  have hv := mul_nonneg (mul_pos hp hr).le (sub_nonneg.mpr T.short)
  have hw := mul_le_mul_of_nonneg_left hu (show 0 ≤ 1+2*p*r by positivity)
  have hh : 1-p ≤ (1+2*p*r)*(1-p*collisions H x e) := by linarith only [hv,hw,hp]
  linarith only [mul_le_mul_of_nonneg_right hh hx]

theorem live_lower {j : Option E} (e : E) (hj : ¬ hit (touch H e) j) :
    (1-p)*x e ≤ survivor H x p j e := by
  rw [survivor, ite_eq_right hj]
  apply le_div_iff₀ (T.dp e) |>.mpr
  exact mul_le_of_le_one_right (mul_nonneg (by linarith only [T.ps]) (T.nonneg _))
    (sub_le_self _ (mul_nonneg T.step.le (collision_nonneg T.nonneg e)))

theorem delta_bound (j : Option E) (e : E) : |change H x p e j| ≤
    gain j e + (if hit (touch H e) j then x e else 0) + (2*p*r)*x e := by
  have hg : 0 ≤ gain j e := by unfold gain; split <;> norm_num
  have hx := T.nonneg e
  have hp := T.step
  have hr := T.rp
  have hp' := mul_le_mul_of_nonneg_right T.pr hx
  unfold change
  refine abs_le.mpr ⟨?_,?_⟩
  · split
    · linarith only [hg,hp',T.live_pos j e,mul_nonneg hp.le hx]
    · rename_i hn
      linarith only [hg,hp',T.live_lower e hn,mul_nonneg hp.le hx]
  · split <;> linarith only [hx,T.live_le j e]

theorem delta_mean (e : E) : T.law.mean (fun j => |change H x p e j|) ≤ (4*p*r)*x e := by
  apply le_trans (T.law.mono fun j _ => T.delta_bound j e)
  rw [Law.add, Law.const, Law.add, T.gain_mean, T.hit_mean]
  have hu := mul_le_mul_of_nonneg_left (collision_le T.toShape T.slack.le T.toSmall e) T.step.le
  change p*x e + p*collisions H x e*x e + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_right hu (T.nonneg e),
    mul_le_mul_of_nonneg_right T.pr (T.nonneg e)]

end Trial

end
end ListEFL.Flow
end FlowTrial

section FlowScores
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

theorem load_pos (v : V) : 0 ≤ load H x v := load_nonneg T.nonneg v
theorem load_unit (v : V) : load H x v ≤ 1 := (T.loads v).trans (sub_le_self _ T.slack.le)
theorem factor : d*p ≤ p*r :=
  le_trans (mul_le_of_le_one_left T.step.le T.dsmall) T.pr

theorem live_load (v : V) (j : Option E) :
    load H (survivor H x p j) v ≤ (1+2*p*r)*load H x v := by
  rw [load, load, mul_sum]
  exact sum_le_sum fun e _ => T.live_le j e

omit T [DecidableEq E] in
theorem live_vanish {j : Option E} (hj : hit (through H v) j) :
    load H (survivor H x p j) v = 0 := by
  obtain ⟨e,he,rfl⟩ := hj
  apply sum_eq_zero
  intro f hf
  have ht : hit (touch H f) (some e) :=
    ⟨e, touch_iff.mpr ⟨v, through_iff.mp hf, through_iff.mp he⟩,rfl⟩
  simp [survivor,ht]

theorem cost_le {j : Option E} (hj : ¬ hit (through H v) j) :
    (∑ e ∈ through H v, if hit (touch H e) j then x e else 0) ≤ r*b := by
  cases j with
  | none => simpa [hit] using mul_nonneg T.rp.le T.pair
  | some e =>
    have hu : v ∉ H e := fun h => hj ⟨e,through_iff.mpr h,rfl⟩
    have ht : ∀ i, hit (touch H i) (some e) ↔ i ∈ touch H e := by
      intro i
      simp [hit,and_comm]
    simp_rw [ht]
    rw [← sum_filter, filter_mem_eq_inter]
    exact touch_at T.toShape T.pair T.toSmall hu

theorem load_low {j : Option E} (hj : ¬ hit (through H v) j) :
    load H x v - p - r*b ≤ load H (survivor H x p j) v := by
  have hp := mul_le_of_le_one_right T.step.le (T.load_unit v)
  have h₁ : (1-p)*load H x v ≤ load H (survivor H x p j) v +
      ∑ e ∈ through H v, if hit (touch H e) j then x e else 0 := by
    rw [load, load, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    split
    · linarith only [T.live_pos j e, mul_nonneg T.step.le (T.nonneg e)]
    · rename_i h
      simpa using T.live_lower e h
  linarith only [hp,h₁,T.cost_le hj]

theorem live_mean (v : V) :
    T.law.mean (fun j => load H (survivor H x p j) v) = (1-p)*load H x v := by
  unfold load
  rw [T.law.sum _ (fun i j => survivor H x p j i), mul_sum]
  exact sum_congr rfl fun i _ => T.result i

omit T in
def score (H : E → Finset V) (x : E → ℝ) (p d : ℝ) (v : V) (j : Option E) :=
  (if hit (through H v) j then load H x v else 0) +
    (1+d*p/2)*load H (survivor H x p j) v

theorem score_mean (v : V) :
    T.law.mean (score H x p d v) =
      (p*load H x v+(1+d*p/2)*(1-p))*load H x v := by
  unfold score
  rw [Law.add, T.hit_mean, Law.mul, T.live_mean]
  unfold load
  ring

theorem score_drift (v : V) :
    T.law.mean (fun j => score H x p d v j - load H x v) ≤ -(d*p/2)*load H x v := by
  rw [Law.sub, Law.const, T.score_mean]
  have h₁ := mul_le_mul_of_nonneg_left (T.loads v) T.step.le
  have h₂ := mul_nonneg T.slack.le (sq_nonneg p)
  linarith only [mul_le_mul_of_nonneg_right h₁ (T.load_pos v),
    mul_nonneg h₂ (T.load_pos v)]

theorem score_upper (v : V) (j : Option E) :
    score H x p d v j - load H x v ≤ (3*p*r)*load H x v := by
  have hp := T.step
  have hd := T.slack
  have hr := T.rp
  have hv := T.load_pos v
  unfold score
  split
  · rename_i hj
    rw [live_vanish hj]
    linarith only [show 0 ≤ p*r*load H x v by positivity]
  · have hc : (1+d*p/2)*(1+2*p*r) ≤ 1+3*p*r := by
      have h := mul_le_mul_of_nonneg_right T.factor (show 0 ≤ 1+2*p*r by positivity)
      linarith only [h, mul_nonneg (mul_pos hp hr).le (sub_nonneg.mpr T.short)]
    linarith only [mul_le_mul_of_nonneg_right hc hv, mul_le_mul_of_nonneg_left
      (T.live_load v j) (show 0 ≤ 1+d*p/2 by positivity)]

theorem score_abs (v : V) :
    T.law.mean (fun j => |score H x p d v j - load H x v|) ≤ (8*p*r)*load H x v := by
  have hp := T.step
  have hd := T.slack
  have hr := T.rp
  have hv := T.load_pos v
  have hh : ∀ j, |score H x p d v j - load H x v| ≤
      (6*p*r)*load H x v - (score H x p d v j - load H x v) := by
    intro j
    rw [abs_le]
    constructor <;> linarith only [T.score_upper v j, show 0 ≤ p*r*load H x v by positivity]
  apply le_trans (T.law.mono fun j _ => hh j)
  rw [Law.sub, Law.const, Law.sub, Law.const, T.score_mean]
  have h : 0 ≤ d*p*(1-p) := mul_nonneg (mul_pos hd hp).le (by linarith only [T.ps])
  linarith only [mul_nonneg h hv, mul_le_mul_of_nonneg_right T.pr hv,
    show 0 ≤ p*r*load H x v by positivity,show 0 ≤ p*load H x v*load H x v by positivity]

theorem score_jump (v : V) (j : Option E) :
    |score H x p d v j - load H x v| ≤ 3*p*r+r*b := by
  have hp := T.step
  have hd := T.slack
  have hr := T.rp
  have hb := T.pair
  refine abs_le.mpr ⟨?_,?_⟩
  · have hx := load_nonneg (H := H) (T.live_pos j) v
    have hn : 0 ≤ d*p*load H (survivor H x p j) v := by positivity
    unfold score
    split
    · linarith only [hx,hn,show 0 ≤ p*r by positivity, mul_nonneg hr.le hb]
    · rename_i hj
      linarith only [T.load_low hj,T.pr,hp,hn]
  · exact (T.score_upper v j).trans ((mul_le_of_le_one_right (by positivity)
      (T.load_unit v)).trans (le_add_of_nonneg_right (mul_nonneg hr.le hb)))

/-- Exponential control of the live weight at an unfilled vertex.
The scale factor grows, forcing the remaining weight down. -/
theorem live_exp (v : V) (ha : 0 ≤ a) (hl : 0 ≤ L)
    (hq : L*a*(3*p*r+r*b) ≤ d/(16*r)) :
    T.law.mean (fun j => Real.exp (L*(a*(1+d*p/2)*load H (survivor H x p j) v))) ≤
      Real.exp (L*(a*load H x v)) := by
  have hd := T.slack
  have hr := T.rp
  have hq₀ : 0 ≤ d/(16*r) := by positivity
  have hq₁ : d/(16*r) ≤ 1 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [T.dsmall,T.one])
  have hdif : ∀ j, a*score H x p d v j - a*load H x v =
      a*(score H x p d v j-load H x v) := by intro j; ring
  apply le_trans (T.law.mono (G := fun j => Real.exp (L*(a*score H x p d v j-0))) ?_)
  · apply T.law.exponential (b := a*(-(d*p/2)*load H x v))
      (c := a*((8*p*r)*load H x v)) hl hq₀ hq₁
    · intro j _
      rw [hdif, abs_mul, abs_of_nonneg ha, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (T.score_jump v j) (mul_nonneg hl ha)).trans hq
    · simp_rw [hdif]
      rw [Law.mul]
      exact mul_le_mul_of_nonneg_left (T.score_drift v) ha
    · simp_rw [hdif, abs_mul, abs_of_nonneg ha]
      rw [Law.mul]
      exact mul_le_mul_of_nonneg_left (T.score_abs v) ha
    · apply le_of_eq
      field_simp
      ring
  · intro j _
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hl
    rw [sub_zero, mul_assoc a]
    apply mul_le_mul_of_nonneg_left _ ha
    unfold score
    exact le_add_of_nonneg_left (ite_nonneg (T.load_pos v) le_rfl)

end Trial

end
end ListEFL.Flow
end FlowScores

section FlowState
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

/-- Chosen entries have weight one. The active part x is still subject to
rounding. The difference y−m−x records the weight already put aside. -/
structure State (H : E → Finset V) (w m x y : E → ℝ) (B : ℝ) : Prop where
  integral : ∀ e, m e = 0 ∨ m e = 1
  listed : ∀ e, m e = 1 → 0 < w e
  proper : ∀ v, load H m v ≤ 1
  live : ∀ e, 0 ≤ x e
  clear : ∀ e, 0 < x e → ∀ v ∈ H e, load H m v = 0
  lower : ∀ e, m e + x e ≤ y e
  upper : ∀ e, y e ≤ m e + B*w e

def loss (m x y : E → ℝ) := ∑ e, (y e - (m e + x e))
def advance (H : E → Finset V) (x y : E → ℝ) (p : ℝ) (j : Option E) (e : E) :=
  y e + change H x p e j

variable {m : E → ℝ}
omit [Fintype V]
namespace State
variable (S : State H w m x y B)
include S
omit [DecidableEq E] in
theorem chosen (e : E) : 0 ≤ m e := by rcases S.integral e with h|h <;> simp [h]
omit [DecidableEq E] in
theorem live_le (e : E) : x e ≤ B*w e := by linarith only [S.lower e,S.upper e]
omit [DecidableEq E] in
theorem waste : 0 ≤ loss m x y := sum_nonneg fun e _ => sub_nonneg.mpr (S.lower e)
omit [DecidableEq E] in
theorem active (hw : ∀ e, 0 ≤ w e) (e : E) (he : 0 < x e) : 0 < w e := by
  rcases (hw e).eq_or_lt with h|h
  · have := S.live_le e
    rw [← h, mul_zero] at this
    exact (he.not_ge this).elim
  exact h

omit [DecidableEq E] in
theorem vacant (hr : Shape H r) (e : E) (he : 0 < x e) : m e = 0 := by
  obtain ⟨v,hv⟩ := hr.inhabited e
  have ht := single_le_sum (f := m) (fun f _ => S.chosen f) (through_iff.mpr hv)
  exact le_antisymm (ht.trans (S.clear e he v hv).le) (S.chosen e)
end State

omit [DecidableEq E] in
theorem load_add (H : E → Finset V) (x y : E → ℝ) (v : V) :
    load H (x+y) v = load H x v + load H y v := by simp [load, sum_add_distrib]

theorem gain_load (H : E → Finset V) (j : Option E) (v : V) :
    load H (gain j) v = if hit (through H v) j then 1 else 0 := by
  cases j <;> simp [load,gain,hit]

namespace Trial
variable (T : Trial H x r d b p) {j : Option E}
include T
theorem picked (hj : 0 < T.law.mass j) (e : E) (he : j = some e) : 0 < x e := by
  subst j
  change 0 < p*x e at hj
  exact pos_of_mul_pos_right hj T.step.le

omit T in
theorem clear_gain (e : E) (he : 0 < survivor H x p j e) (v : V) (hv : v ∈ H e) :
    load H (gain j) v = 0 := by
  rw [gain_load]
  apply ite_eq_right
  rintro ⟨f,hf,hj⟩
  have hh : hit (touch H e) j := ⟨f,touch_iff.mpr ⟨v,hv,through_iff.mp hf⟩,hj⟩
  simp [survivor,hh] at he

theorem next (S : State H w m x y B) (hw : ∀ e, 0 ≤ w e)
    (hj : 0 < T.law.mass j) :
    State H w (m+gain j) (survivor H x p j) (advance H x y p j) ((1+2*p*r)*B) := by
  constructor
  · intro e
    simp only [Pi.add_apply,gain]
    split
    · rename_i he
      simp [S.vacant T.toShape e (T.picked hj e he)]
    · simpa using S.integral e
  · intro e
    simp only [Pi.add_apply,gain]
    split
    · rename_i he
      exact fun _ => S.active hw e (T.picked hj e he)
    · simpa using S.listed e
  · intro v
    rw [load_add,gain_load]
    split
    · rename_i hv
      obtain ⟨e,he,hj'⟩ := hv
      rw [S.clear e (T.picked hj e hj') v (through_iff.mp he), zero_add]
    · simpa using S.proper v
  · exact T.live_pos j
  · intro e he v hv
    have hx : 0 < x e := by
      rcases (T.nonneg e).eq_or_lt with h|h
      · exact (he.not_ge (by simpa only [← h,mul_zero] using T.live_le j e)).elim
      exact h
    rw [load_add,S.clear e hx v hv,clear_gain e he v hv, zero_add]
  · intro e
    simp only [Pi.add_apply, advance,change]
    linarith only [S.lower e]
  · intro e
    simp only [Pi.add_apply, advance,change]
    have hp := T.step
    have hr := T.rp
    have hh := mul_le_mul_of_nonneg_left (S.live_le e) (show 0 ≤ 2*p*r by positivity)
    linarith only [S.upper e,T.live_le j e,hh]
end Trial

theorem loss_next (H : E → Finset V) (m x y : E → ℝ) (p : ℝ) (j : Option E) :
    loss (m+gain j) (survivor H x p j) (advance H x y p j) = loss m x y := by
  apply sum_congr rfl
  intro e _
  simp only [Pi.add_apply, advance, change]
  ring

end
end ListEFL.Flow
end FlowState

section FlowTrim
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

variable {m : E → ℝ}

def fuel (H : E → Finset V) (L d a : ℝ) (m x y : E → ℝ) :=
  (∑ v, Real.exp (L*(a*load H x v))) + Real.exp (L*(1-d))/4 * loss m x y

def heavy (H : E → Finset V) (x : E → ℝ) (d a : ℝ) :=
  univ.filter fun v => 1-d < a*load H x v

def trim (H : E → Finset V) (x : E → ℝ) (d a : ℝ) (e : E) :=
  if ∃ v ∈ heavy H x d a, v ∈ H e then 0 else x e

omit [DecidableEq E]

theorem trim_pos (hx : ∀ e, 0 ≤ x e) (e : E) : 0 ≤ trim H x d a e := by
  unfold trim
  split
  · exact le_rfl
  exact hx e

theorem trim_le (hx : ∀ e, 0 ≤ x e) (e : E) : trim H x d a e ≤ x e := by
  unfold trim
  split
  · exact hx e
  exact le_rfl

theorem trim_zero (h : v ∈ heavy H x d a) : load H (trim H x d a) v = 0 := by
  apply sum_eq_zero
  intro e he
  exact ite_eq_left (show ∃ u ∈ heavy H x d a, u ∈ H e from ⟨v,h,through_iff.mp he⟩)

theorem trim_load (hx : ∀ e, 0 ≤ x e) (v : V) :
    load H (trim H x d a) v ≤ load H x v :=
  sum_le_sum fun e _ => trim_le hx e

theorem trim_cap (hx : ∀ e, 0 ≤ x e) (hd : d ≤ 1) (ha : 0 ≤ a) (v : V) :
    a*load H (trim H x d a) v ≤ 1-d := by
  by_cases hv : v ∈ heavy H x d a
  · rw [trim_zero hv,mul_zero]
    exact sub_nonneg.mpr hd
  · have hh := (mul_le_mul_of_nonneg_left (trim_load (H := H) (a := a) (d := d) hx v) ha)
    exact hh.trans (le_of_not_gt fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))

theorem trim_state (S : State H w m x y B) : State H w m (trim H x d a) y B where
  integral := S.integral
  listed := S.listed
  proper := S.proper
  live := trim_pos S.live
  clear e he := S.clear e (lt_of_lt_of_le he (trim_le S.live e))
  lower e := (add_le_add_right (trim_le S.live e) _).trans (S.lower e)
  upper := S.upper

theorem trim_loss (hx : ∀ e, 0 ≤ x e) (hu : ∀ v, load H x v ≤ 2) :
    loss m (trim H x d a) y - loss m x y ≤ ((heavy H x d a).card : ℝ)*2 := by
  classical
  let A := univ.filter fun e => ∃ v ∈ heavy H x d a, v ∈ H e
  have hA : ∀ e ∈ A, ∃ v ∈ heavy H x d a, e ∈ through H v := by
    intro e he
    simpa using (mem_filter.mp he).2
  apply le_trans _ (cover (A := through H) hx hA (fun i _ => hu i))
  rw [loss, loss, ← sum_sub_distrib]
  dsimp [A]
  rw [sum_filter]
  refine sum_le_sum fun e _ => ?_
  unfold trim
  split <;> linarith

theorem trim_fuel (hx : ∀ e, 0 ≤ x e) (hu : ∀ v, load H x v ≤ 2)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hc : 1 ≤ L*(1-d)) :
    fuel H L d a m (trim H x d a) y ≤ fuel H L d a m x y := by
  let F := Real.exp (L*(1-d))
  have hp := Real.exp_pos (L*(1-d))
  have hg : 2 ≤ F := by dsimp [F]; linarith only [hc, Real.add_one_le_exp (L*(1-d))]
  have he : ∑ v, Real.exp (L*(a*load H (trim H x d a) v)) +
      ((heavy H x d a).card : ℝ)*(F/2) ≤ ∑ v, Real.exp (L*(a*load H x v)) := by
    have hh : ((heavy H x d a).card : ℝ)*(F/2) =
        ∑ v, if 1-d < a*load H x v then F/2 else 0 := by
      rw [← sum_filter]
      simp [heavy]
    rw [hh, ← sum_add_distrib]
    apply sum_le_sum
    intro v _
    split
    · rename_i hv
      rw [trim_zero (mem_filter.mpr ⟨mem_univ _,hv⟩ : v ∈ heavy H x d a),mul_zero,
        mul_zero,Real.exp_zero]
      have h₁ : F ≤ Real.exp (L*(a*load H x v)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.le hl)
      linarith only [h₁,hg]
    · rw [add_zero]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (trim_load hx v) ha) hl)
  have hf := mul_le_mul_of_nonneg_left (trim_loss (m := m) (y := y) (d := d) (a := a) hx hu) hp.le
  unfold fuel
  dsimp [F] at he
  linarith only [hf,he]

end
end ListEFL.Flow
end FlowTrim

section FlowMove
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

variable {m : E → ℝ} {F G : (E → ℝ) → ℝ}
namespace Trial
variable (T : Trial H x r d b p)
include T

theorem fuel_mean (m y : E → ℝ) (ha : 0 ≤ a) (hl : 0 ≤ L)
    (hq : L*a*(3*p*r+r*b) ≤ d/(16*r)) :
    T.law.mean (fun j => fuel H L d (a*(1+d*p/2)) (m+gain j) (survivor H x p j)
      (advance H x y p j)) ≤ fuel H L d a m x y := by
  unfold fuel
  simp_rw [loss_next]
  rw [Law.add, Law.const, T.law.sum univ
    (fun v j => Real.exp (L*(a*(1+d*p/2)*load H (survivor H x p j) v)))]
  exact add_le_add_left (sum_le_sum fun v _ => T.live_exp v ha hl hq) _

theorem move (S : State H w m x y B) (hw : ∀ e, 0 ≤ w e)
    (ha : 0 ≤ a) (hl : 0 ≤ L) (hc : 1 ≤ L*(1-d))
    (hq : L*a*(3*p*r+r*b) ≤ d/(16*r))
    (ht : T.law.mean (fun j => G (advance H x y p j)) ≤ F y) :
    ∃ m' x' y', State H w m' x' y' ((1+2*p*r)*B) ∧
      (∀ v, a*(1+d*p/2)*load H x' v ≤ 1-d) ∧
      fuel H L d (a*(1+d*p/2)) m' x' y' + G y' ≤ fuel H L d a m x y + F y := by
  have hm := add_le_add (T.fuel_mean m y ha hl hq) ht
  rw [← Law.add] at hm
  obtain ⟨j,hj,hh⟩ := T.law.choose hm
  have hp := T.step
  have hd := T.slack
  have hu : ∀ v, load H (survivor H x p j) v ≤ 2 := by
    intro v
    have hr := T.rp
    apply le_trans (T.live_load v j)
    apply le_trans (mul_le_of_le_one_right (by positivity) (T.load_unit v))
    linarith only [T.short]
  have hn : 0 ≤ a*(1+d*p/2) := by positivity
  exact ⟨_,_,_,trim_state (T.next S hw hj),trim_cap (T.live_pos j) T.dsmall hn,
    (add_le_add_left (trim_fuel (T.live_pos j) hu hn hl hc) _).trans hh⟩

end Trial

/-- A collection of statistics can be carried through the construction
provided its potential has nonpositive expected increment in each step. -/
def Tracks (H : E → Finset V) (w : E → ℝ) (r d b p B : ℝ)
    (F G : (E → ℝ) → ℝ) : Prop :=
  ∀ m x y, State H w m x y B → ∀ T : Trial H x r d b p,
    T.law.mean (fun j => G (advance H x y p j)) ≤ F y

structure Run (H : E → Finset V) (w : E → ℝ) (r d b p B L : ℝ) (k : ℕ) : Prop
    extends Shape H r where
  slack : 0 < d
  dsmall : d ≤ 1
  pair : 0 ≤ b
  step : 0 < p
  short : p*r ≤ 1/2
  money : p*(∑ e, B*w e) ≤ 1
  pos : 0 ≤ L
  cap : 1 ≤ L*(1-d)
  jump : L*(1+d*p/2)^k*(3*p*r+r*b) ≤ d/(16*r)
  growth : (1+2*p*r)^k ≤ B
  initial : ∀ v, load H w v ≤ 1-d
  start : ∀ e, 0 ≤ w e
  pairs : ∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, B*w e ≤ b

namespace Run
variable (U : Run H w r d b p B L k) {i : ℕ}
include U
omit [Fintype V]

theorem expand (hi : i ≤ k) (S : State H w m x y ((1+2*p*r)^i)) :
    State H w m x y B := by
  have hr := U.one
  have hp := U.step
  have hB : (1+2*p*r)^i ≤ B :=
    (pow_le_pow_right₀ (by nlinarith) hi).trans U.growth
  exact { S with upper := fun e => (S.upper e).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hB (U.start e)) _) }

theorem trial (S : State H w m x y B) (hx : ∀ v, (1+d*p/2)^i*load H x v ≤ 1-d) :
    Trial H x r d b p where
  toShape := U.toShape
  slack := U.slack
  dsmall := U.dsmall
  pair := U.pair
  step := U.step
  short := U.short
  budget := (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => S.live_le e) U.step.le).trans U.money
  nonneg := S.live
  loads v := by
    have hp := U.step
    have hd := U.slack
    exact (le_mul_of_one_le_left (load_nonneg S.live v)
      (one_le_pow₀ (by nlinarith : 1 ≤ 1+d*p/2))).trans (hx v)
  pairs v u hne := (sum_le_sum fun e _ => S.live_le e).trans (U.pairs v u hne)

theorem jump_le (hi : i ≤ k) : L*(1+d*p/2)^i*(3*p*r+r*b) ≤ d/(16*r) := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one U.one
  have hb := U.pair
  have hp := U.step
  have hd := U.slack
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by nlinarith : 1 ≤ 1+d*p/2) hi) U.pos) (by positivity)).trans U.jump
end Run

end
end ListEFL.Flow
end FlowMove

section FlowIteration
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

namespace Run
variable (U : Run H w r d b p B L k) {Φ : ℕ → (E → ℝ) → ℝ} {i : ℕ}
include U

omit [Fintype V] in
theorem empty : State H w 0 w w ((1+2*p*r)^0) where
  integral _ := Or.inl rfl
  listed e h := by simp at h
  proper v := by simp [load]
  live := U.start
  clear e _ v _ := by simp [load]
  lower e := by simp
  upper e := by simp

theorem iterate (test : ∀ j < k, Tracks H w r d b p B (Φ j) (Φ (j+1))) (hi : i ≤ k) :
    ∃ m x y, State H w m x y ((1+2*p*r)^i) ∧
      (∀ v, (1+d*p/2)^i*load H x v ≤ 1-d) ∧
      fuel H L d ((1+d*p/2)^i) m x y + Φ i y ≤ fuel H L d 1 0 w w + Φ 0 w := by
  induction i with
  | zero =>
    refine ⟨_,_,_,U.empty,?_,?_⟩
    · intro v
      simpa using U.initial v
    · simp
  | succ i ih =>
    have hi' := Nat.le_of_succ_le hi
    obtain ⟨m,x,y,S,hx,hh⟩ := ih hi'
    have S' := U.expand hi' S
    have T := U.trial S' hx
    have hp := U.step
    have hd := U.slack
    obtain ⟨m',x',y',S₁,hx₁,hh₁⟩ := T.move S U.start (by positivity) U.pos U.cap
      (U.jump_le hi') (test i hi m x y S' T)
    rw [pow_succ (1+d*p/2), pow_succ' (1+2*p*r)]
    exact ⟨_,_,_,S₁,hx₁,hh₁.trans hh⟩

theorem run (test : ∀ j < k, Tracks H w r d b p B (Φ j) (Φ (j+1)))
    (hs : ∀ v, load H w v ≤ 1-2*d) :
    ∃ m x y, State H w m x y B ∧ (∀ v, (1+d*p/2)^k * load H x v ≤ 1-d) ∧
      Real.exp (L*(1-d))/4 * loss m x y + Φ k y ≤
      Fintype.card V * Real.exp (L*(1-2*d)) + Φ 0 w := by
  obtain ⟨m,x,y,S,hx,hh⟩ := U.iterate test le_rfl
  refine ⟨_,_,_,U.expand le_rfl S,hx,?_⟩
  have hu : fuel H L d 1 0 w w ≤ Fintype.card V * Real.exp (L*(1-2*d)) := by
    have hz : loss 0 w w = 0 := by simp [loss]
    rw [fuel,hz,mul_zero,add_zero]
    have ht : ∑ v, Real.exp (L*(1*load H w v)) ≤ ∑ _ : V, Real.exp (L*(1-2*d)) := by
      refine sum_le_sum fun v _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ U.pos)
      simpa using hs v
    simpa using ht
  have hl : Real.exp (L*(1-d))/4 * loss m x y ≤ fuel H L d ((1+d*p/2)^k) m x y :=
    le_add_of_nonneg_left (sum_nonneg fun v _ => (Real.exp_pos _).le)
  exact (add_le_add_left hl _).trans (hh.trans (add_le_add_left hu _))

end Run

end
end ListEFL.Flow
end FlowIteration

section FlowStats
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

/-- One upper-tail test. Its weight is the cost of a violation. -/
structure Test (E : Type) where
  value : (E → ℝ) → ℝ
  rate : ℝ
  fee : ℝ
  gap : ℝ
  drift : ℝ
  speed : 0 ≤ rate
  price : 0 ≤ fee

namespace Test
variable (Z : Test E)
def bill (w : E → ℝ) (p : ℝ) (i : ℕ) (y : E → ℝ) :=
  Z.fee * Real.exp (Z.rate * (Z.value y - Z.value w - Z.gap - i*(p*Z.drift)))

omit [Fintype E] [DecidableEq E] in
theorem nonneg (w : E → ℝ) (p : ℝ) (i : ℕ) (y : E → ℝ) : 0 ≤ Z.bill w p i y :=
  mul_nonneg Z.price (Real.exp_pos _).le

omit [Fintype E] [DecidableEq E] in
@[simp] theorem initial (w : E → ℝ) (p : ℝ) :
    Z.bill w p 0 w = Z.fee * Real.exp (-(Z.rate * Z.gap)) := by simp [bill]

omit [Fintype E] [DecidableEq E] in
theorem success (h : Z.bill w p k y < Z.fee) :
    Z.value y < Z.value w + Z.gap + k*(p*Z.drift) := by
  by_contra! h'
  have hh : 0 ≤ Z.rate * (Z.value y-Z.value w-Z.gap-k*(p*Z.drift)) :=
    mul_nonneg Z.speed (by linarith only [h'])
  exact h.not_ge (le_mul_of_one_le_right Z.price (Real.one_le_exp_iff.mpr hh))

def Safe (H : E → Finset V) (w : E → ℝ) (r d b p B : ℝ) : Prop :=
  ∀ i, Tracks H w r d b p B (Z.bill w p i) (Z.bill w p (i+1))

omit [Fintype V] in
theorem safe {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : ∀ m x y, State H w m x y B → ∀ T : Trial H x r d b p,
      let F := fun j => Z.value (advance H x y p j)
      (∀ j, 0 < T.law.mass j → Z.rate * |F j-Z.value y| ≤ q) ∧
      T.law.mean (fun j => F j-Z.value y) + q*T.law.mean (fun j => |F j-Z.value y|) ≤ p*Z.drift) :
    Z.Safe H w r d b p B := by
  intro i m x y S T
  obtain ⟨hj,hb⟩ := h m x y S T
  have hc := T.law.exponential Z.speed hq hq' hj le_rfl le_rfl hb
  let A := Z.fee * Real.exp (Z.rate*(-Z.value w-Z.gap-i*(p*Z.drift)))
  have ha : 0 ≤ A := mul_nonneg Z.price (Real.exp_pos _).le
  have hu := mul_le_mul_of_nonneg_left hc ha
  rw [← T.law.mul] at hu
  have h₀ : Z.bill w p i y = A * Real.exp (Z.rate * Z.value y) := by
    unfold bill A
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h₁ : ∀ z, Z.bill w p (i+1) z = A * Real.exp (Z.rate*(Z.value z - p*Z.drift)) := by
    intro z
    unfold bill A
    rw [mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one]
    congr 2
    ring
  simp_rw [h₀,h₁]
  exact hu

end Test

namespace Run
variable {Z : I → Test E} {s₀ : Finset I}

theorem observe (U : Run H w r d b p B L k)
    (hs : ∀ v, load H w v ≤ 1-2*d) (ht : ∀ i ∈ s₀, (Z i).Safe H w r d b p B) :
    ∃ m x y, State H w m x y B ∧ (∀ v, (1+d*p/2)^k * load H x v ≤ 1-d) ∧
      loss m x y/4 + (∑ i ∈ s₀, (Z i).bill w p k y) ≤
      Fintype.card V * Real.exp (-(L*d)) + ∑ i ∈ s₀,
        (Z i).fee * Real.exp (-((Z i).rate*(Z i).gap)) := by
  let P := Real.exp (L*(1-d))
  have hp : 0 < P := Real.exp_pos _
  let G := fun (j : ℕ) (y : E → ℝ) => P*∑ i ∈ s₀, (Z i).bill w p j y
  have hh : ∀ j < k, Tracks H w r d b p B (G j) (G (j+1)) := by
    intro j _ m x y S T
    dsimp [G]
    rw [Law.mul, T.law.sum s₀ (fun i l => (Z i).bill w p (j+1) (advance H x y p l))]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ht i hi j m x y S T) hp.le
  obtain ⟨m,x,y,S,hx,hC⟩ := U.run hh hs
  refine ⟨_,_,_,S,hx,?_⟩
  dsimp [G] at hC
  simp only [Test.initial] at hC
  have hE : Real.exp (L*(1-2*d)) = P*Real.exp (-(L*d)) := by
    unfold P
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE] at hC
  apply le_of_mul_le_mul_left _ hp
  unfold P at *
  linarith only [hC]

end Run

end
end ListEFL.Flow
end FlowStats

section FlowLinear
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

def total (c y : E → ℝ) := ∑ e, c e * y e

omit [Fintype V]
variable {g m : E → ℝ}

omit [DecidableEq E] in
theorem weighted_le (S : State H w m x y B) (hb : 0 ≤ B) (hg : total (fun e => |g e|) w ≤ D) :
    total (fun e => |g e|) x ≤ B*D := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hg hb)
  unfold total
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (S.live_le e) (abs_nonneg _)

namespace Trial
variable (T : Trial H x r d b p) {j : Option E}

theorem difference (g y : E → ℝ) (j : Option E) :
    total g (advance H x y p j) - total g y = ∑ e, g e * change H x p e j := by
  unfold total advance
  simp only [mul_add, sum_add_distrib, add_sub_cancel_left]

include T

theorem total_fair (g y : E → ℝ) :
    T.law.mean (fun j => total g (advance H x y p j) - total g y) = 0 := by
  simp_rw [difference]
  rw [T.law.sum univ (fun i j => g i * change H x p i j)]
  refine sum_eq_zero fun e _ => ?_
  rw [Law.mul,T.fair,mul_zero]

theorem total_abs (g y : E → ℝ) :
    T.law.mean (fun j => |total g (advance H x y p j) - total g y|) ≤
      (4*p*r)*total (fun e => |g e|) x := by
  simp_rw [difference]
  apply le_trans (T.law.mono fun j _ => abs_sum_le_sum_abs _ _)
  simp_rw [abs_mul]
  rw [T.law.sum univ (fun i j => |g i| * |change H x p i j|),total,mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [Law.mul, mul_left_comm (4*p*r)]
  exact mul_le_mul_of_nonneg_left (T.delta_mean e) (abs_nonneg _)

theorem hit_sum (j : Option E) :
    (∑ e, if hit (touch H e) j then x e else 0) ≤ r := by
  cases j with
  | none => simpa [hit] using T.rp.le
  | some e =>
    have ht : ∀ i, hit (touch H i) (some e) ↔ i ∈ touch H e := by
      intro i
      simp [hit,and_comm]
    simp_rw [ht]
    rw [← sum_filter]
    simpa [collisions,touch,Finset.Nonempty] using collision_le T.toShape T.slack.le T.toSmall e

theorem total_jump (hg : ∀ e, |g e| ≤ 1) (y : E → ℝ)
    (hp : p*total (fun e => |g e|) x ≤ 1/2) (j : Option E) :
    |total g (advance H x y p j) - total g y| ≤ 3*r := by
  rw [difference]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have hh : (∑ e, gain j e) ≤ 1 := by cases j <;> simp [gain]
  apply le_trans (b := ∑ e, (gain j e + (if hit (touch H e) j then x e else 0) +
    (2*p*r)*(|g e| * x e))) (sum_le_sum ?_)
  · rw [sum_add_distrib,sum_add_distrib, ← mul_sum]
    unfold total at hp
    linarith only [hh,T.hit_sum j,T.one,mul_le_mul_of_nonneg_right hp T.rp.le]
  · intro e _
    rw [abs_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (T.delta_bound j e) (abs_nonneg _))
    rw [mul_add, mul_left_comm |g e| (2*p*r)]
    have hh₁ : 0 ≤ gain j e := by unfold gain; split <;> simp
    exact add_le_add_left (mul_le_of_le_one_left
      (add_nonneg hh₁ (ite_nonneg (T.nonneg _) le_rfl)) (hg e)) _

end Trial

variable {q C η : ℝ}
def linear (g : E → ℝ) (B D η : ℝ) (hr : 0 < r) (hq : 0 ≤ q) (hc : 0 ≤ C) :
    Test E where
  value := total g
  rate := q/(3*r)
  gap := η*D
  drift := q*(4*r)*B*D
  fee := C
  speed := by positivity
  price := hc

theorem linear_safe (hr : 0 < r) (hq : 0 ≤ q) (hc : 0 ≤ C)
    (hq' : q ≤ 1) (hb : 0 ≤ B) (hg : ∀ e, |g e| ≤ 1)
    (ht : total (fun e => |g e|) w ≤ D) (hs : p*(B*D) ≤ 1/2) :
    (linear g B D η hr hq hc).Safe H w r d b p B := by
  apply Test.safe _ hq hq'
  intro m x y S T
  dsimp [linear]
  have hw := weighted_le S hb ht
  have hp := T.step
  constructor
  · intro j _
    exact (mul_le_mul_of_nonneg_left
      (T.total_jump hg y ((mul_le_mul_of_nonneg_left hw hp.le).trans hs) j)
      (by positivity : 0 ≤ q/(3*r))).trans_eq (div_mul_cancel₀ _ (by positivity))
  · rw [T.total_fair,zero_add]
    have hu := (T.total_abs g y).trans (mul_le_mul_of_nonneg_left hw (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left hu hq)
    exact le_of_eq (by ring)

end
end ListEFL.Flow
end FlowLinear

section FlowLimits
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

/-- A polynomial number of tests may be charged against an exponential bound. -/
theorem tail_bound (m : ℕ) (ha : 0 < a) (hd : 0 < d) :
    ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → n^m*Real.exp (-(a*n)) ≤ d := by
  let F := ((m+1).factorial : ℝ)
  have hf : 0 < F := by unfold F; positivity
  refine ⟨F/(d*a^(m+1)), ?_⟩
  intro n hn
  have h : F ≤ n*(d*a^(m+1)) := (div_le_iff₀ (by positivity)).mp hn
  have hn₀ : 0 < n := lt_of_lt_of_le (by positivity) hn
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (a*n) (by positivity) (m+1)) hd.le)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hf).mpr
  rw [mul_pow,pow_succ n]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg hn₀.le m)]

theorem steps (h : 0 < t) (M : ℝ) :
    ∃ (p : ℝ) (k : ℕ), 0 < p ∧ k*p = t ∧ p*M ≤ 1/2 := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (2*t*M))
  have hk' := lt_of_le_of_lt (le_max_left _ _) hk
  have h₁ := lt_of_le_of_lt (le_max_right _ _) hk
  refine ⟨t/k,k,by positivity,mul_div_cancel₀ _ hk'.ne',?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ hk').mpr (by linarith only [h₁])

theorem growth_le (ha : 0 ≤ a) (k : ℕ) : (1+a)^k ≤ Real.exp (k*a) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp a]) _

structure Timing (r d M t B c : ℝ) : Prop where
  rank : 1 ≤ r
  delta : 0 < d
  small : d ≤ 1/4
  pair : 0 ≤ M
  time : 0 < t
  decay : 1 ≤ d*(d*t/2)
  growth : Real.exp (2*t*r) ≤ B
  rate : 0 < c
  jump : c*Real.exp (d*t/2)*(3*r+r*(B*M)) ≤ d/(16*r)

variable {M n : ℝ}
theorem timing (hr : 1 ≤ r) (hd : 0 < d) (hs : d ≤ 1/4) (hm : 0 ≤ M) :
    ∃ t B c, Timing r d M t B c := by
  let t := 2/(d*d)
  let B := Real.exp (2*t*r)
  have ht : 0 < t := by unfold t; positivity
  have hb : 0 < B := Real.exp_pos _
  have hur : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let A := Real.exp (d*t/2)*(3*r+r*(B*M))
  have ha : 0 < A := by unfold A; positivity
  refine ⟨t,B,(d/(16*r))/A,hr,hd,hs,hm,ht,?_,le_rfl,by positivity,?_⟩
  · apply le_of_eq
    unfold t
    field_simp
  · rw [mul_assoc, ← show A = Real.exp (d*t/2)*(3*r+r*(B*M)) from rfl]
    exact (div_mul_cancel₀ _ ha.ne').le

end
end ListEFL.Flow
end FlowLimits

section FlowRun
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {M n N q : ℝ}
namespace Timing
variable (U : Timing r d M t B c)
include U

theorem rp : 0 < r := lt_of_lt_of_le zero_lt_one U.rank
theorem bp : 0 < B := lt_of_lt_of_le (Real.exp_pos _) U.growth

theorem little (hp : 0 < p) (hk : k*p = t) {X : ℝ} (h : (1+d*p/2)^k * X ≤ 1-d)
    (hx : 0 ≤ X) : X ≤ d := by
  have hd := U.delta
  have h₁ := mul_le_mul_of_nonneg_right
    (one_add_mul_le_pow (a := d*p/2) (by nlinarith) k) hx
  rw [show (k:ℝ)*(d*p/2) = d*t/2 by rw [← hk]; ring] at h₁
  have h₂ : d*t/2*X ≤ 1 := by linarith only [h₁,h,hx,hd]
  linarith only [mul_le_mul_of_nonneg_left h₂ hd.le, mul_le_mul_of_nonneg_right U.decay hx]

theorem jump_bound (hn : 0 < n) (hp : 0 < p) (hk : k*p = t) (hs : p*n ≤ 1) :
    c*n*(1+d*p/2)^k*(3*p*r+r*(B*M/n)) ≤ d/(16*r) := by
  have hr := U.rp
  have hb := U.bp
  have hM := U.pair
  have hd := U.delta
  have hc := U.rate
  have ha := growth_le (show 0 ≤ d*p/2 by positivity) k
  rw [show (k:ℝ)*(d*p/2) = d*t/2 by rw [← hk]; ring] at ha
  have hu : n*(3*p*r+r*(B*M/n)) ≤ 3*r+r*(B*M) := by
    have h₁ : n*(r*(B*M/n)) = r*(B*M) := by field_simp
    linarith only [h₁,mul_le_mul_of_nonneg_right hs hr.le]
  apply le_trans _ U.jump
  rw [show c*n*(1+d*p/2)^k*(3*p*r+r*(B*M/n)) =
    (c*(1+d*p/2)^k)*(n*(3*p*r+r*(B*M/n))) by ring]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hc.le) hu (by positivity) (by positivity)

omit [Fintype V] in
theorem schedule (hn : 0 < n) (hn' : 1 ≤ c*n*(1-d)) (D : ℝ)
    (hr : Shape H r) (hw : ∀ e, 0 ≤ w e) (hu : ∀ v, load H w v ≤ 1-2*d)
    (hM : ∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, w e ≤ M/n) :
    ∃ (p : ℝ) (k : ℕ), k*p = t ∧ p*D ≤ 1/2 ∧ Run H w r d (B*M/n) p B (c*n) k := by
  let A := max (max n r) (max D (∑ e, B*w e))
  obtain ⟨p,k,hp,hk,hA⟩ := steps U.time A
  have hh : ∀ a, a ≤ A → p*a ≤ 1/2 :=
    fun a h => (mul_le_mul_of_nonneg_left h hp.le).trans hA
  have hp' : p*n ≤ 1 := (hh n (le_max_of_le_left (le_max_left _ _))).trans (by norm_num)
  have hd := U.delta
  have hb := U.bp
  have h₀ := U.rp
  have hm := U.pair
  have hc := U.rate
  refine ⟨p,k,hk,hh D (le_max_of_le_right (le_max_left _ _)),hr, hd,
    by linarith only [U.small], by positivity, hp,hh r (le_max_of_le_left (le_max_right _ _)),
    (hh _ (le_max_of_le_right (le_max_right _ _))).trans (by norm_num), by positivity,hn',
    U.jump_bound hn hp hk hp',?_,?_,hw,?_⟩
  · have h₁ := growth_le (show 0 ≤ 2*p*r by positivity) k
    rw [show (k:ℝ)*(2*p*r) = 2*t*r by rw [← hk]; ring] at h₁
    exact h₁.trans U.growth
  · intro v
    linarith only [hu v,hd]
  · intro v u hne
    rw [← mul_sum, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hM v u hne) hb.le

end Timing

end
end ListEFL.Flow
end FlowRun

section FlowAccuracy
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {M n N q : ℝ}
namespace Timing
variable (U : Timing r d M t B c)
include U

theorem accuracy (z : ℕ) :
    ∃ q n₀ : ℝ, 0 < q ∧ q ≤ 1 ∧ t*(q*(4*r)*B) ≤ d ∧
      ∀ n : ℝ, n₀ ≤ n → 0 < n ∧ 1 ≤ c*n*(1-d) ∧
        n^z * Real.exp (-(c*n*d)) ≤ d ∧ n^z * Real.exp (-(q/(3*r)*(d*n))) ≤ d := by
  have ht := U.time
  have hr := U.rp
  have hd := U.delta
  have hb := U.bp
  have hc := U.rate
  let q := min 1 (d/(t*(4*r)*B))
  have hq : 0 < q := by unfold q; positivity
  have h₁ : q*(t*(4*r)*B) ≤ d := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨a,ha⟩ := tail_bound z (show 0 < c*d by positivity) hd
  obtain ⟨b,hb⟩ := tail_bound z (show 0 < q/(3*r)*d by positivity) hd
  refine ⟨q,max (max a b) (max (1 : ℝ) (1/(c*(1-d)))), hq, min_le_left _ _,
    by linarith only [h₁],?_⟩
  intro n hn
  obtain ⟨⟨hn₁,hn₂⟩,hn₃,hn₄⟩ := And.intro (max_le_iff.mp (max_le_iff.mp hn).1)
    (max_le_iff.mp (max_le_iff.mp hn).2)
  have hd' : 0 < 1-d := by linarith only [U.small]
  refine ⟨lt_of_lt_of_le zero_lt_one hn₃,?_,?_,?_⟩
  · linarith only [(div_le_iff₀ (by positivity : 0 < c*(1-d))).mp hn₄]
  · rw [show c*n*d = c*d*n by ring]
    exact ha n hn₁
  · rw [← mul_assoc]
    exact hb n hn₂

variable [Fintype I]

theorem linear_run
    (hn : 0 < n) (hN : 0 < N) (h₀ : 1 ≤ c*n*(1-d))
    (h₁ : Fintype.card V * Real.exp (-(c*n*d)) ≤ N*d)
    (h₂ : Fintype.card I * Real.exp (-(q/(3*r)*(d*N))) ≤ d)
    (hq : 0 < q) (hq' : q ≤ 1) (hq'' : t*(q*(4*r)*B) ≤ d)
    (hr : Shape H r) (hw : ∀ e, 0 ≤ w e) (hu : ∀ v, load H w v ≤ 1-2*d)
    (hM : ∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, w e ≤ M/n)
    (g : I → E → ℝ) (hg : ∀ i e, |g i e| ≤ 1)
    (hT : ∀ i, total (fun e => |g i e|) w ≤ N) :
    ∃ m x y, State H w m x y B ∧ (∀ v, load H x v ≤ d) ∧ loss m x y ≤ 8*d*N ∧
      ∀ i, total (g i) y ≤ total (g i) w + 2*d*N := by
  obtain ⟨p,k,hk,hp,R⟩ := U.schedule hn h₀ (B*N) hr hw hu hM
  let Z := fun i => linear (g i) B N d U.rp hq.le hN.le
  have ht : ∀ i ∈ univ, (Z i).Safe H w r d (B*M/n) p B :=
    fun i _ => linear_safe U.rp hq.le hN.le hq' U.bp.le (hg i) (hT i) hp
  obtain ⟨m,x,y,S,hx,hC⟩ := R.observe hu ht
  have h₃ : (∑ i, (Z i).fee * Real.exp (-((Z i).rate*(Z i).gap))) ≤ N*d := by
    simp only [Z,linear,sum_const,card_univ,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left h₂ hN.le]
  have h₄ : loss m x y/4 + ∑ i, (Z i).bill w p k y ≤ 2*d*N :=
    by linarith only [hC,h₁,h₃]
  have hz := fun i => (Z i).nonneg w p k y
  refine ⟨_,_,_,S,fun v => U.little R.step hk (hx v) (load_nonneg S.live v),?_,?_⟩
  · linarith only [h₄,sum_nonneg (s := univ) (fun i _ => hz i)]
  · intro i
    have hs : (Z i).bill w p k y < (Z i).fee := by
      have hh := single_le_sum (f := fun i => (Z i).bill w p k y)
        (fun i _ => hz i) (mem_univ i)
      change _ < N
      linarith only [h₄, hh, S.waste, mul_le_mul_of_nonneg_right U.small hN.le, hN]
    have h := (Z i).success hs
    dsimp [Z,linear] at h
    rw [← hk] at hq''
    linarith only [h,mul_le_mul_of_nonneg_right hq'' hN.le]

end Timing

end
end ListEFL.Flow
end FlowAccuracy

section FlowExtract
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

def support (m : E → ℝ) := univ.filter fun e => m e = 1
def countDown (s : Finset E) (e : E) : ℝ := if e ∈ s then -1 else 0

variable {m : E → ℝ} {N : ℝ}
omit [Fintype V]

omit [DecidableEq E] in
theorem support_matching (S : State H w m x y B) :
    Repair.Matching H (support m) := by
  intro e he f hf v hv hv'
  by_contra h
  have ha : ({e,f} : Finset E) ⊆ through H v := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hh
    · exact through_iff.mpr hv
    rw [mem_singleton.mp hh]
    exact through_iff.mpr hv'
  have hh := (sum_le_sum_of_subset_of_nonneg (f := m) ha
    (fun i _ _ => S.chosen i)).trans (S.proper v)
  rw [sum_pair h, (mem_filter.mp he).2, (mem_filter.mp hf).2] at hh
  norm_num at hh

theorem support_card (S : State H w m x y B) (s : Finset E) :
    ((s ∩ support m).card : ℝ) = ∑ e ∈ s, m e := by
  have hh : ∀ e, m e = if e ∈ support m then 1 else 0 := by
    intro e
    rcases S.integral e with h|h <;> simp [support,h]
  calc
    _ = ∑ e ∈ s, if e ∈ support m then (1 : ℝ) else 0 := by
      rw [← sum_filter, filter_mem_eq_inter]
      simp
    _ = _ := sum_congr rfl fun i _ => (hh i).symm

theorem count_total (s : Finset E) (x : E → ℝ) : total (countDown s) x = -∑ e ∈ s, x e := by
  simp [total,countDown,ite_mul, ← sum_neg_distrib]

theorem count_norm (s : Finset E) (x : E → ℝ) :
    total (fun e => |countDown s e|) x = ∑ e ∈ s, x e := by
  simp [total,countDown,apply_ite abs,ite_mul]

omit [DecidableEq E] in
theorem remaining_sum (S : State H w m x y B) (h : ∀ v, load H x v ≤ d)
    (hd : 0 ≤ d) (hs : ∃ A : Finset V, (A.card : ℝ) ≤ N ∧ ∀ e ∈ s, ∃ v ∈ A, v ∈ H e) :
    ∑ e ∈ s, y e ≤ (∑ e ∈ s, m e) + N*d + loss m x y := by
  obtain ⟨A,hA,he⟩ := hs
  have h₁ : ∑ e ∈ s, x e ≤ N*d := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hA hd)
    apply cover (A := through H) S.live _ (fun i _ => h i)
    simpa using he
  have h₂ : ∑ e ∈ s, (y e - (m e + x e)) ≤ loss m x y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => sub_nonneg.mpr (S.lower i))
  rw [sum_sub_distrib,sum_add_distrib] at h₂
  linarith only [h₁,h₂]

theorem extract_count (S : State H w m x y B) (h : ∀ v, load H x v ≤ d)
    (hd : 0 ≤ d) (hs : ∃ A : Finset V, (A.card : ℝ) ≤ N ∧ ∀ e ∈ s, ∃ v ∈ A, v ∈ H e)
    (hl : loss m x y ≤ 8*d*N)
    (ht : total (countDown s) y ≤ total (countDown s) w + 2*d*N) :
    ∑ e ∈ s, w e ≤ ((s ∩ support m).card : ℝ) + 11*d*N := by
  rw [count_total,count_total] at ht
  rw [support_card S]
  linarith only [remaining_sum S h hd hs,hl,ht]

end
end ListEFL.Flow
end FlowExtract

section FlowMatching
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}

/-- Simultaneous incident counts for a polynomial family of sets. The
order bound is independent of the second scale N. A set to be counted
may meet many edges but must be covered by at most N vertices. -/
theorem matching_counts {M : ℝ} (hr : 1 ≤ r) (hd : 0 < d) (hs : d ≤ 1/4)
    (hm : 0 ≤ M) (z : ℕ) :
    ∃ n₀ : ℝ, ∀ (n N : ℝ), n₀ ≤ n → n ≤ N →
    ∀ (E V I : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype I]
      (H : E → Finset V) (w : E → ℝ) (S : I → Finset E),
      (Fintype.card V : ℝ) ≤ N*n^z → (Fintype.card I : ℝ) ≤ N^z →
      Shape H r → (∀ e, 0 ≤ w e) → (∀ v, load H w v ≤ 1-2*d) →
      (∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, w e ≤ M/n) →
      (∀ i, ∃ A : Finset V, (A.card : ℝ) ≤ N ∧ ∀ e ∈ S i, ∃ v ∈ A, v ∈ H e) →
      ∃ T, Repair.Matching H T ∧ (∀ e ∈ T, 0 < w e) ∧
        ∀ i, ∑ e ∈ S i, w e ≤ (((S i ∩ T).card : ℝ)) + 11*d*N := by
  obtain ⟨t,B,c,U⟩ := timing hr hd hs hm
  obtain ⟨q,n₀,hq,hq',hq'',h₀⟩ := U.accuracy z
  refine ⟨n₀,?_⟩
  intro n N hn hN E V I instE decE instV decV instI H w S hV hI hh hw hu hM hS
  obtain ⟨hn',hc,h₁,_⟩ := h₀ n hn
  obtain ⟨hN',_,_,h₂⟩ := h₀ N (hn.trans hN)
  have ha : (Fintype.card V : ℝ) * Real.exp (-(c*n*d)) ≤ N*d := by
    apply le_trans (mul_le_mul_of_nonneg_right hV (Real.exp_pos _).le)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ hN'.le
  have hb := (mul_le_mul_of_nonneg_right hI (Real.exp_pos _).le).trans h₂
  have hg : ∀ i e, |countDown (S i) e| ≤ 1 := by
    intro i e
    unfold countDown
    split <;> norm_num
  have hT : ∀ i, total (fun e => |countDown (S i) e|) w ≤ N := by
    intro i
    rw [count_norm]
    obtain ⟨A,hA,he⟩ := hS i
    have ht : ∀ v ∈ A, ∑ e ∈ through H v, w e ≤ 1 := by
      intro v _
      exact (hu v).trans (by linarith only [hd])
    have hs' : ∀ e ∈ S i, ∃ v ∈ A, e ∈ through H v := by simpa using he
    exact (cover hw hs' ht).trans (by simpa using hA)
  obtain ⟨m,x,y,h₃,h₄,h₅,h₆⟩ := U.linear_run hn' hN' hc ha hb hq hq' hq''
    hh hw hu hM (fun i => countDown (S i)) hg hT
  exact ⟨support m,support_matching h₃,fun e he => h₃.listed e (mem_filter.mp he).2,
    fun i => extract_count h₃ h₄ hd.le (hS i) h₅ (h₆ i)⟩

end
end ListEFL.Flow
end FlowMatching
