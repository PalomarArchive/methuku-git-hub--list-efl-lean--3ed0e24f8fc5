module

public import ListEFL.CentreCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowShortfall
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

open ListEFL.Exchange (Data Optimum Room Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}

def deficit (G : StarGraph H C) (v : V) :=
  if v ∈ G.centres then (through H v).card - (G.demand v).card else 0

def plan (G : StarGraph H C) (Z₀ : C → Finset V) (l : ℕ) : Data I V C where
  edge := H
  allowed := fun i => (G.available i).filter fun c => ∀ v ∈ H i, v ∉ Z₀ c
  useful := fun v => if v ∈ G.centres then (G.frequent v)ᶜ else ∅
  need := G.deficit
  limit := l

variable (ho : Optimum (G.plan Z₀ l) M)
omit [Fintype V] [DecidableEq I] [Fintype C] in
theorem is_centre (hv : 0 < G.deficit v) : v ∈ G.centres := by
  by_contra hn
  simp [deficit,hn] at hv

theorem incident_eq (G : StarGraph H C) (Z₀ : C → Finset V) (l : ℕ) (M : Finset (I × C)) (v : V) :
    ListEFL.Exchange.incident (G.plan Z₀ l) M v = atVertex H M v := by
  ext p
  rw [ListEFL.Exchange.incident,mem_filter,atVertex_iff,and_comm]
  rfl

include ho
theorem plan_legal : Legal G M := by
  refine ⟨matching_of (fun _ hi _ hj => ho.row _ hi _ hj) ?_,?_⟩
  · exact fun e he b hb hh v hv hw => ho.proper e he b hb v hv hw hh
  exact fun e he => (mem_filter.mp (ho.listed e he)).1

theorem plan_capacity (hu : ∀ v, G.deficit v ≤ ListEFL.Exchange.count (G.plan Z₀ l) M v) :
    G.Capacity M := by
  intro v hv
  have ht := hu v
  rw [← ListEFL.Exchange.bank_size _ _ _ ho.toLegal] at ht
  have he : ListEFL.Exchange.bank (G.plan Z₀ l) M v ⊆ taken H M v \ G.demand v := by
    intro c hc
    obtain ⟨ha,hb⟩ := mem_inter.mp hc
    rw [ListEFL.Exchange.colours,incident_eq] at ha
    have hn : c ∉ G.frequent v := by simpa [plan,hv] using hb
    exact mem_sdiff.mpr ⟨ha,fun h => hn (mem_sdiff.mp h).1⟩
  rw [deficit,ite_eq_left hv] at ht
  have := ht.trans (card_le_card he)
  omega

theorem plan_reserve (hz : Z₀ c ⊆ G.receivers c) : Z₀ c ⊆ G.reserve M c := by
  intro v hv
  refine mem_filter.mpr ⟨hz hv,?_⟩
  intro ht
  obtain ⟨i,hi,hm⟩ := taken_iff.mp ht
  exact (mem_filter.mp (ho.listed _ hm)).2 v hi hv

theorem plan_degree (v : V) : (atVertex H M v).card ≤ G.deficit v + l := by
  have hb := ListEFL.Exchange.degree_bound _ _ v ho.toFeasible
  rw [ListEFL.Exchange.degree,incident_eq] at hb
  exact hb

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowShortfall

section FlowSparse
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

open ListEFL.Exchange (Data Optimum Room Surplus Offers)
variable {Z₀ : C → Finset V} {g : V → ℕ} {m l t a₀ h b₀ : ℕ}

structure PlanBounds (G : StarGraph H C) (Z₀ : C → Finset V) (l : ℕ)
    (κ θ ω α ρ n N : ℝ) : Prop where
  total : (↑(∑ v, G.deficit v) : ℝ) ≤ α*n*N
  centre : ∀ v ∈ G.centres, ((G.deficit v : ℝ)+l) ≤ ω*N
  tiny : ∀ v ∈ G.centres, ((G.deficit v : ℝ)+l) ≤ θ*N
  light : (l : ℝ) ≤ ρ*N
  penalty : ∀ v ∈ G.centres, G.penalty v*(8/N) ≤ 8*ω*N
  shortage : ∑ v ∈ G.centres, G.shortage N v ≤ α*n*N
  reserved : ∀ c ∉ G.excluded, Z₀ c ⊆ G.receivers c ∧ κ/20*n ≤ ((Z₀ c).card : ℝ)

theorem plan_sparse (hp : PlanBounds G Z₀ l κ θ ω α ρ n N)
    (ho : Optimum (G.plan Z₀ l) M)
    (hu : ∀ v, G.deficit v ≤ ListEFL.Exchange.count (G.plan Z₀ l) M v) :
    G.Sparse M κ θ ω α ρ n N := by
  have hd (v : V) : ((atVertex H M v).card : ℝ) ≤ (G.deficit v : ℝ)+l := by
    exact_mod_cast plan_degree ho v
  refine ⟨plan_legal ho,plan_capacity ho hu,?_,fun v hv => (hd v).trans (hp.centre v hv),
    fun v hv => (hd v).trans (hp.tiny v hv),?_,hp.penalty,hp.shortage,?_⟩
  · have he := (ListEFL.Exchange.size_bound _ _ ho).trans (ListEFL.Exchange.score_bound _ _)
    exact le_trans (Nat.cast_le.mpr he) hp.total
  · intro v hv
    refine (hd v).trans ?_
    simpa [deficit,hv] using hp.light
  intro c hc
  obtain ⟨hz,hh⟩ := hp.reserved c hc
  exact hh.trans (Nat.cast_le.mpr (card_le_card (plan_reserve ho hz)))

theorem sparse_assignment (hp : PlanBounds G Z₀ l κ θ ω α ρ n N)
    (hr : ListEFL.Exchange.Room (G.plan Z₀ l) G.centres g m t a₀ h b₀)
    (hs : Surplus (G.plan Z₀ l) G.centres g t a₀) :
    ∃ M, G.Sparse M κ θ ω α ρ n N := by
  obtain ⟨M,ho,hu⟩ := ListEFL.Exchange.allocate _ hr hs
  exact ⟨M,plan_sparse hp ho hu⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSparse

section FlowHalving
namespace ListEFL.Flow.Bernoulli
open Finset
noncomputable section
open Classical
variable {n d s : ℝ} {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] {g : I → C → V → ℝ} {m : I → ℝ} {R : C → Finset V}

/-- Local tests for each colour and aggregate tests across the palette.
A zero multiplier disables just the aggregate test. -/
structure Panel (g : I → C → V → ℝ) (m : I → ℝ) (n : ℝ) : Prop where
  tests : (Fintype.card I : ℝ) ≤ 2*n
  pos : ∀ i c v, 0 ≤ g i c v
  small : ∀ i c v, g i c v ≤ 1/n
  local_sum : ∀ i c, ∑ v, g i c v ≤ 1
  mult : ∀ i, 0 ≤ m i ∧ m i ≤ 1
  budget : ∀ i, m i * (∑ c, ∑ v, g i c v) ≤ 1

structure Scale (n d s : ℝ) : Prop where
  one : 1 ≤ s
  size : s^4 = n
  pos : 0 < d
  small : d ≤ 1
  first : 2*n*Real.exp (-(d*s^2*(d/s))) ≤ 1/4
  second : 2*n*Real.exp (-(s/2*d)) ≤ 1/4

theorem scale (hd : 0 < d) (hu : d ≤ 1) :
    ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n → ∃ s, Scale n d s := by
  obtain ⟨a,ha⟩ := tail_bound 4 (show 0 < d*d by positivity) (by norm_num : (0 : ℝ) < 1/8)
  obtain ⟨b,hb⟩ := tail_bound 4 (show 0 < d/2 by positivity) (by norm_num : (0 : ℝ) < 1/8)
  let k := max 1 (max a b)
  have hk : 1 ≤ k := le_max_left _ _
  refine ⟨k^4,?_⟩
  intro n hn
  have hp := zero_le_one.trans hk
  have hN := (pow_nonneg hp 4).trans hn
  let s := Real.sqrt (Real.sqrt n)
  have he : s^4 = n := by
    rw [show s^4 = (s^2)^2 by ring]
    exact (congrArg (fun x : ℝ => x^2) (Real.sq_sqrt (Real.sqrt_nonneg n))).trans (Real.sq_sqrt hN)
  have hl : k ≤ s := le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by unfold s; positivity)
    (hn.trans_eq he.symm)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (show max a b ≤ s from (le_max_right 1 _).trans hl)
  have hs : 0 < s := zero_lt_one.trans_le (hk.trans hl)
  refine ⟨s,hk.trans hl,he,hd,hu,?_,?_⟩
  · rw [show d*s^2*(d/s) = d*d*s by field_simp,← he]
    linarith only [ha s h₁]
  rw [show s/2*d = d/2*s by ring,← he]
  linarith only [hb s h₂]

def amount (g : I → C → V → ℝ) (R : C → Finset V) (i : I) (c : C) :=
  ∑ v ∈ R c, g i c v
def budget (g : I → C → V → ℝ) (m : I → ℝ) (R : C → Finset V) (i : I) :=
  m i * ∑ c, amount g R i c

variable (hg : Panel g m n)
include hg
omit [DecidableEq V] [DecidableEq C] in
theorem low (R : C → Finset V) (i : I) (c : C) : 0 ≤ amount g R i c :=
  sum_nonneg fun _ _ => hg.pos _ _ _

omit [DecidableEq V] [DecidableEq C] in
theorem high (R : C → Finset V) (i : I) (c : C) : amount g R i c ≤ ∑ v, g i c v :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hg.pos _ _ _)

end
end ListEFL.Flow.Bernoulli
end FlowHalving

section FlowBisection
namespace ListEFL.Flow.Bernoulli
open Finset
noncomputable section
open Classical
variable {n d s : ℝ} {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] {g : I → C → V → ℝ} {m : I → ℝ} {R : C → Finset V}

def off (g : I → C → V → ℝ) (R P : C → Finset V) (i : I) (c : C) :=
  amount g P i c - (1/2)*amount g R i c

structure Split (g : I → C → V → ℝ) (R P : C → Finset V) (d s : ℝ) : Prop where
  sub : ∀ c, P c ⊆ R c
  local_bound : ∀ i c, |off g R P i c| ≤ 2*(d/s)

variable (hg : Panel g m n) (hs : Scale n d s) {P : C → Finset V}
omit [DecidableEq C]
include hg hs in
theorem bisect (R : C → Finset V) : ∃ P, Split g R P d s := by
  have h₁ : 0 < s := zero_lt_one.trans_le hs.one
  have hd := hs.pos
  have hn : 0 < n := by rw [← hs.size]; positivity
  have ht : (Fintype.card I : ℝ) * Real.exp (-(d*s^2*(d/s))) ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hg.tests (Real.exp_pos _).le).trans hs.first
  have hb (i : I) (c : C) (v : V) : d*s^2* |g i c v| ≤ d/s := by
    rw [abs_of_nonneg (hg.pos i c v)]
    refine (mul_le_mul_of_nonneg_left (hg.small i c v) (by positivity : 0 ≤ d*s^2)).trans ?_
    rw [← hs.size]
    field_simp
    exact hs.one
  have hu : d/s ≤ 1 := (div_le_one h₁).mpr (hs.small.trans hs.one)
  choose P hp he using fun c => two_sided (fun i => g i c) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) (by positivity : 0 ≤ d/s) hu (by positivity : 0 < d*s^2)
    (fun i v => hb i c v) (R c) ht
  refine ⟨P,hp,fun i c => ?_⟩
  have hi := he c i
  simp_rw [abs_of_nonneg (hg.pos i c _)] at hi
  refine hi.trans ?_
  have hx := mul_le_mul_of_nonneg_left ((high hg R i c).trans (hg.local_sum i c))
    (show 0 ≤ d/s by positivity)
  unfold amount at hx
  linarith only [hx]

include hg in
omit [DecidableEq V] in
theorem off_sum (hp : Split g R P d s) (i : I) :
    ∑ c, |m i * off g R P i c| ≤ 1/2 := by
  have hu (c : C) : |m i * off g R P i c| ≤ (1/2)*m i * ∑ v, g i c v := by
    have hb : amount g P i c ≤ amount g R i c :=
      sum_le_sum_of_subset_of_nonneg (hp.sub c) (fun _ _ _ => hg.pos _ _ _)
    rw [abs_mul,abs_of_nonneg (hg.mult i).1,mul_comm (1/2 : ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hg.mult i).1
    unfold off
    rw [abs_le]
    constructor <;> linarith only [hb,high hg R i c,low hg P i c]
  refine (sum_le_sum (s := univ) (fun c _ => hu c)).trans ?_
  rw [← mul_sum,mul_assoc]
  linarith only [hg.budget i]

end
end ListEFL.Flow.Bernoulli
end FlowBisection

section FlowOrient
namespace ListEFL.Flow.Bernoulli
open Finset
noncomputable section
open Classical
variable {n d s : ℝ} {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] {g : I → C → V → ℝ} {m : I → ℝ} {R : C → Finset V}

def flipSet (R P : C → Finset V) (S : Finset C) (c : C) :=
  if c ∈ S then P c else R c \ P c

variable {P : C → Finset V} (hp : Split g R P d s) (S : Finset C)

include hp in
omit [Fintype V] [Fintype C] [Fintype I] in
theorem flipped (i : I) (c : C) : off g R (flipSet R P S) i c =
    2*(if c ∈ S then off g R P i c else 0) - off g R P i c := by
  unfold off amount flipSet
  split
  · ring
  have ha := sum_sdiff (hp.sub c) (f := g i c)
  linarith only [ha]

variable (hg : Panel g m n) (hs : Scale n d s)
omit [Fintype I] [Fintype V] [DecidableEq V] [DecidableEq C] in
theorem sum_off (g : I → C → V → ℝ) (m : I → ℝ) (R P : C → Finset V) (i : I) :
    ∑ c, m i * off g R P i c = budget g m P i - (1/2)*budget g m R i := by
  unfold budget off
  rw [← mul_sum,sum_sub_distrib,← mul_sum]
  ring

include hp in
omit [Fintype I] [Fintype V] in
theorem sum_flipped (m : I → ℝ) (i : I) :
    budget g m (flipSet R P S) i - (1/2)*budget g m R i =
    2*((∑ c ∈ S, m i * off g R P i c) - (1/2)*∑ c, m i * off g R P i c) := by
  rw [← sum_off]
  simp_rw [flipped hp S, mul_sub, ← mul_assoc, mul_ite, mul_zero]
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [← mul_sum]
  ring

include hg hs hp in
theorem orient : ∃ S : Finset C, ∀ i,
    |budget g m (flipSet R P S) i - (1/2)*budget g m R i| ≤ 3*d := by
  have h₁ : 0 < s := zero_lt_one.trans_le hs.one
  have hd := hs.pos
  have hL : 0 < s/2 := by positivity
  have ht := (mul_le_mul_of_nonneg_right hg.tests (Real.exp_pos _).le).trans hs.second
  have hb (i : I) (c : C) : s/2*|m i * off g R P i c| ≤ d := by
    rw [abs_mul,abs_of_nonneg (hg.mult i).1]
    apply le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (abs_nonneg _) (hg.mult i).2).trans (hp.local_bound i c)) hL.le)
    exact le_of_eq (by field_simp)
  obtain ⟨A,_,ha⟩ := two_sided (fun i c => m i * off g R P i c)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hd.le hs.small hL hb univ ht
  refine ⟨A,fun i => ?_⟩
  rw [sum_flipped hp A,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [ha i,mul_le_mul_of_nonneg_left (off_sum hg hp i) hd.le]

end
end ListEFL.Flow.Bernoulli
end FlowOrient

section FlowQuarter
namespace ListEFL.Flow.Bernoulli
open Finset
noncomputable section
open Classical
variable {n d s : ℝ} {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] {g : I → C → V → ℝ} {m : I → ℝ} {R : C → Finset V}

variable (hg : Panel g m n) (hs : Scale n d s)

include hg hs in
theorem half (R : C → Finset V) :
    ∃ P, (∀ c, P c ⊆ R c) ∧
      (∀ i c, |amount g P i c - (1/2)*amount g R i c| ≤ 2*d) ∧
      (∀ i, |budget g m P i - (1/2)*budget g m R i| ≤ 3*d) := by
  obtain ⟨P,hp⟩ := bisect hg hs R
  obtain ⟨S,ha⟩ := orient hp hg hs
  refine ⟨flipSet R P S,fun c => ?_,fun i c => ?_,ha⟩
  · unfold flipSet
    split
    · exact hp.sub _
    exact sdiff_subset
  change |off g R (flipSet R P S) i c| ≤ 2*d
  rw [flipped hp S]
  have hb := (hp.local_bound i c).trans
    (mul_le_mul_of_nonneg_left (div_le_self hs.pos.le hs.one) (by norm_num : (0 : ℝ) ≤ 2))
  split
  · rwa [show 2*off g R P i c-off g R P i c = off g R P i c by ring]
  simpa using hb

structure Quarter (g : I → C → V → ℝ) (m : I → ℝ) (R P : C → Finset V) (d : ℝ) : Prop where
  sub : ∀ c, P c ⊆ R c
  each : ∀ i c, |amount g P i c - (1/4)*amount g R i c| ≤ 3*d
  aggregate : ∀ i, |budget g m P i - (1/4)*budget g m R i| ≤ 5*d

include hg hs in
theorem quarter (R : C → Finset V) : ∃ P, Quarter g m R P d := by
  obtain ⟨P,hp,he,ha⟩ := half hg hs R
  obtain ⟨Q,hq,hf,hb⟩ := half hg hs P
  refine ⟨Q,fun c => (hq c).trans (hp c),fun i c => ?_,fun i => ?_⟩
  · rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp (he i c)
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hf i c)
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  rw [abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (ha i)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hb i)
  constructor <;> linarith only [h₁,h₂,h₃,h₄,hs.pos]

/-- A simultaneous reservation with no constraint on the number of colours. -/
theorem reservations (hd : 0 < d) (hu : d ≤ 1) :
    ∃ n₀ : ℝ, ∀ n : ℝ, n₀ ≤ n →
      ∀ (I V C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
        (g : I → C → V → ℝ) (m : I → ℝ) (R : C → Finset V),
        Panel g m n → ∃ P, Quarter g m R P d := by
  obtain ⟨n₀,h₀⟩ := scale hd hu
  refine ⟨n₀,?_⟩
  intro n hn I V C _ _ _ _ _ g m R hh
  obtain ⟨s,hs⟩ := h₀ n hn
  exact quarter hh hs R

end
end ListEFL.Flow.Bernoulli
end FlowQuarter

section FlowReservedSize
namespace ListEFL.Flow.Bernoulli
open Finset
noncomputable section
open Classical
variable {n d s : ℝ} {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] {g : I → C → V → ℝ} {m : I → ℝ} {R : C → Finset V}

/-- Add the receiver count to the local tests. -/
def extra (g : I → C → V → ℝ) (n : ℝ) (j : Option I) (c : C) (v : V) :=
  match j with
  | none => 1/n
  | some i => g i c v
def mult (m : I → ℝ) (j : Option I) := j.elim 0 m

omit [DecidableEq V] [DecidableEq C] in
theorem extend (hg : Panel g m n) (hi : (Fintype.card I : ℝ) ≤ n) (hn : 1 ≤ n)
    (hv : (Fintype.card V : ℝ) ≤ n) : Panel (extra g n) (mult m) n := by
  have hp : 0 < n := zero_lt_one.trans_le hn
  constructor
  · rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]; linarith only [hi,hn]
  · rintro (_|i) c v
    · change 0 ≤ 1/n
      positivity
    exact hg.pos _ _ _
  · rintro (_|i) c v
    · exact le_rfl
    exact hg.small _ _ _
  · rintro (_|i) c
    · simp only [extra,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
      exact (div_le_one hp).mpr hv
    exact hg.local_sum _ _
  · rintro (_|i)
    · exact ⟨le_rfl,zero_le_one⟩
    exact hg.mult _
  rintro (_|i)
  · simp [mult]
  exact hg.budget _

variable {κ : ℝ}
theorem sized (hg : Panel g m n) (hs : Scale n d s)
    (hi : (Fintype.card I : ℝ) ≤ n) (hv : (Fintype.card V : ℝ) ≤ n)
    (hk : 100*d ≤ κ) (R : C → Finset V) :
    ∃ P, Quarter g m R P d ∧
      ∀ c, κ/3*n ≤ ((R c).card : ℝ) → κ/20*n ≤ ((P c).card : ℝ) := by
  have hn : 1 ≤ n := hs.size ▸ one_le_pow₀ hs.one
  have hp : 0 < n := zero_lt_one.trans_le hn
  obtain ⟨P,hP⟩ := quarter (extend hg hi hn hv) hs R
  refine ⟨P,⟨hP.sub,fun i => hP.each (some i),fun i => hP.aggregate (some i)⟩,?_⟩
  intro c hc
  have h₁ := (abs_le.mp (hP.each none c)).1
  simp only [amount,extra,sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one] at h₁
  have h₂ := mul_le_mul_of_nonneg_right h₁ hp.le
  have h₃ := mul_le_mul_of_nonneg_right hk hp.le
  have h₄ := mul_pos hs.pos hp
  rw [sub_mul,div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ hp.ne'] at h₂
  linarith only [h₂,h₃,h₄,hc]

end
end ListEFL.Flow.Bernoulli
end FlowReservedSize

section FlowTickets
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

/-- Candidate names have already survived the higher colouring at the
receiving endpoint. Source blocks are charged separately. -/
def fibre (G : StarGraph H C) (A : V → I → Finset C) (x : V) (c : C) (w : V) :=
  (through H x).filter fun i => G.other x i = w ∧ c ∈ A x i

def ticket (G : StarGraph H C) (p : V → C → V → ℝ) (x : V) (c : C) :=
  (∑ w, p x c w) - (1/4)*∑ w ∈ G.receivers c, p x c w

def retained (p : V → C → V → ℝ) (Z₀ : C → Finset V) (x : V) (c : C) :=
  (∑ w, p x c w) - ∑ w ∈ Z₀ c, p x c w

def charge (G : StarGraph H C) (x : V) :=
  G.deficit x + (G.blocks x \ G.frequent x).card

structure Tickets (G : StarGraph H C) (A : V → I → Finset C) (p : V → C → V → ℝ)
    (g : V → ℕ) (n N : ℝ) : Prop where
  geometry : Geometry H 2 n N
  offered : ∀ x, ∀ i ∈ through H x, A x i ⊆ G.original i \
    (G.frequent x ∪ G.blocks (G.other x i))
  cap : ∀ x, ∀ i ∈ through H x, (A x i).card ≤ g x
  pos : ∀ x c w, 0 ≤ p x c w
  cost : ∀ x c w, N*p x c w ≤ ((G.fibre A x c w).card : ℝ)

variable (ht : G.Tickets A p g n N)
include ht
omit [Fintype C] in
theorem Tickets.pair (x w : V) :
    (((through H x).filter fun i => G.other x i = w).card : ℝ) ≤ N/n := by
  by_cases hx : x = w
  · have he : ((through H x).filter fun i => G.other x i = w) = ∅ := by
      refine eq_empty_of_forall_notMem fun i hi => ?_
      obtain ⟨hi,hf⟩ := mem_filter.mp hi
      exact (G.both (show x ∈ H i by simpa using hi)).2 (hx.trans hf.symm)
    rw [he,card_empty,Nat.cast_zero]
    exact (div_pos ht.geometry.Np ht.geometry.np).le
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (ht.geometry.pair x w hx)
  intro i hi
  obtain ⟨hi,hf⟩ := mem_filter.mp hi
  refine mem_inter.mpr ⟨hi,?_⟩
  rw [← hf]
  simpa using (G.both (show x ∈ H i by simpa using hi)).1

omit [Fintype C] in
theorem Tickets.small (x : V) (c : C) (w : V) : p x c w ≤ 1/n := by
  apply le_of_mul_le_mul_left _ ht.geometry.Np
  rw [← mul_div_assoc,mul_one]
  refine (ht.cost x c w).trans (le_trans (Nat.cast_le.mpr (card_le_card ?_)) (ht.pair x w))
  exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.1⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowTickets

section FlowPanel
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

omit [Fintype V] [DecidableEq I] [Fintype C] in
theorem sum_fibre (G : StarGraph H C) (A : V → I → Finset C) (x : V) (c : C) (U : Finset V) :
    ∑ w ∈ U, (G.fibre A x c w).card =
      ((through H x).filter fun i => c ∈ A x i ∧ G.other x i ∈ U).card := by
  have he := sum_card_fiberwise_eq_card_filter
    ((through H x).filter fun i => c ∈ A x i) U (G.other x)
  simpa only [fibre, filter_filter, and_comm] using he

def factor (g : V → ℕ) (x : V) : ℝ := 1/↑(g x)

variable (ht : G.Tickets A p g n N)
include ht

theorem Tickets.total (x : V) : ∑ c, ∑ w, p x c w ≤ (g x : ℝ) := by
  apply le_of_mul_le_mul_left _ ht.geometry.Np
  rw [mul_sum]
  refine le_trans (b := ∑ c, (↑(((through H x).filter fun i => c ∈ A x i).card) : ℝ)) ?_ ?_
  · apply sum_le_sum
    intro c _
    rw [mul_sum]
    refine (sum_le_sum (s := univ) (fun w _ => ht.cost x c w)).trans ?_
    rw [← Nat.cast_sum,sum_fibre]
    simp
  rw [← Nat.cast_sum,← sum_cards_by_columns (through H x) (A x) univ (fun _ _ => subset_univ _)]
  have he := sum_le_sum (ht.cap x)
  rw [sum_const,smul_eq_mul] at he
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (ht.geometry.degree _) (Nat.cast_nonneg _)

theorem Tickets.panel : Bernoulli.Panel p (factor g) n := by
  refine ⟨by linarith only [ht.geometry.vertices,ht.geometry.order],ht.pos,ht.small,?_,?_,?_⟩
  · intro x c
    refine (sum_le_sum (s := univ) (fun w _ => ht.small x c w)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact (div_le_one ht.geometry.np).mpr ht.geometry.vertices
  · intro x
    unfold factor
    rcases Nat.eq_zero_or_pos (g x) with he|he
    · simp [he]
    have hp : (1 : ℝ) ≤ g x := by exact_mod_cast he
    exact ⟨by positivity,one_div_le_one_div_of_le zero_lt_one hp |>.trans_eq (by norm_num)⟩
  intro x
  unfold factor
  refine (mul_le_mul_of_nonneg_left (ht.total x) (show (0 : ℝ) ≤ 1/(g x : ℝ) by positivity)).trans ?_
  rcases Nat.eq_zero_or_pos (g x) with he|he
  · simp [he]
  exact le_of_eq (one_div_mul_cancel (by positivity : (g x : ℝ) ≠ 0))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowPanel

section FlowChoices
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

def choices (G : StarGraph H C) (A : V → I → Finset C) (Z₀ : C → Finset V)
    (x : V) (B : Finset C) (i : I) :=
  (A x i).filter fun c => G.other x i ∉ Z₀ c ∧ c ∉ B ∧ c ∉ G.blocks x

def denied (G : StarGraph H C) (x : V) (B : Finset C) :=
  B ∪ (G.blocks x \ G.frequent x)

variable (ht : G.Tickets A p g n N)
include ht
theorem Tickets.choices (ht' : N/n ≤ t) (hx : x ∈ G.centres)
    (hz : ∀ c, Z₀ c ⊆ G.receivers c) (B : Finset C) (l : ℕ) :
    Offers (G.plan Z₀ l) x B t (g x) (through H x) (G.other x) (G.choices A Z₀ x B) := by
  have hv (i) (hi : i ∈ through H x) : x ∈ H i := by simpa using hi
  refine ⟨fun i hi => (G.both (hv i hi)).2,fun i hi => G.ends (hv i hi),?_,?_,?_,?_⟩
  · intro w
    exact Nat.cast_le.mp ((ht.pair x w).trans ht')
  · intro i hi c hc
    obtain ⟨ha,hw,_,hb⟩ := mem_filter.mp hc
    obtain ⟨ho,hn⟩ := mem_sdiff.mp (ht.offered x i hi ha)
    refine mem_filter.mpr ⟨(G.available_iff i c).mpr ⟨ho,?_⟩,?_⟩
    · rw [G.ends (hv i hi)]
      simp only [mem_insert,mem_singleton]
      rintro w (rfl|rfl)
      · exact hb
      exact fun h => hn (mem_union_right _ h)
    change ∀ w ∈ H i, w ∉ Z₀ c
    rw [G.ends (hv i hi)]
    simp only [mem_insert,mem_singleton]
    rintro w (rfl|rfl)
    · exact fun hh => (mem_filter.mp (hz c hh)).2.1 hx
    exact hw
  · intro i hi c hc
    obtain ⟨ha,_,hb,_⟩ := mem_filter.mp hc
    have hh : c ∉ G.frequent x :=
      fun h => (mem_sdiff.mp (ht.offered x i hi ha)).2 (mem_union_left _ h)
    exact mem_sdiff.mpr ⟨by simpa [plan,hx] using hh,hb⟩
  intro i hi
  exact (card_le_card (filter_subset _ _)).trans ((ht.cap x i hi).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowChoices

section FlowChoiceCost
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

variable (ht : G.Tickets A p g n N) {B : Finset C}
include ht
omit [Fintype C] in
theorem Tickets.column (Z₀ : C → Finset V) (hc : c ∉ G.denied x B) :
    N*retained p Z₀ x c ≤
      (↑(((through H x).filter fun i => c ∈ G.choices A Z₀ x B i).card) : ℝ) := by
  have he : retained p Z₀ x c = ∑ w ∈ univ \ Z₀ c, p x c w := by
    rw [retained,← sum_sdiff (subset_univ (Z₀ c)) (f := p x c),add_sub_cancel_right]
  rw [he,mul_sum]
  refine (sum_le_sum (s := univ \ Z₀ c) (fun w _ => ht.cost x c w)).trans ?_
  rw [← Nat.cast_sum,sum_fibre]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,ha,hw⟩ := mem_filter.mp hi
  have hf : c ∉ G.frequent x :=
    fun h => (mem_sdiff.mp (ht.offered x i hi ha)).2 (mem_union_left _ h)
  exact mem_filter.mpr ⟨hi,mem_filter.mpr ⟨ha,(mem_sdiff.mp hw).2,
    fun hb => hc (mem_union_left _ hb),
    fun hb => hc (mem_union_right _ (mem_sdiff.mpr ⟨hb,hf⟩))⟩⟩

theorem Tickets.pay (Z₀ : C → Finset V) (x : V) (B : Finset C) :
    N*((∑ c, retained p Z₀ x c) - ∑ c ∈ G.denied x B, retained p Z₀ x c) ≤
      (↑(∑ i ∈ through H x, (G.choices A Z₀ x B i).card) : ℝ) := by
  rw [← sum_sdiff (subset_univ (G.denied x B)) (f := retained p Z₀ x),add_sub_cancel_right,
    mul_sum,sum_cards_by_columns _ _ univ (fun _ _ => subset_univ _),Nat.cast_sum]
  refine (sum_le_sum (fun c hc => ht.column Z₀ (mem_sdiff.mp hc).2)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowChoiceCost

section FlowTicketRates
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

/-- The estimate before reservation pays for any forbidden set of
size at most the deficit plus the source blocks outside the frequent
set. All scores are normalised by N. -/
structure Rates (G : StarGraph H C) (p : V → C → V → ℝ) (g : V → ℕ)
    (d N : ℝ) (t a₀ : ℕ) : Prop where
  gain : 2*(t : ℝ)*a₀ ≤ d*N
  rate : ∀ x, 0 < G.deficit x → G.charge x ≤ g x ∧
    ∃ r : ℝ, (t : ℝ)*G.centres.card ≤ N*r ∧
      (∀ c, G.ticket p x c ≤ r) ∧
      r*G.charge x + 10*d*g x ≤ ∑ c, G.ticket p x c

variable (hq : Bernoulli.Quarter p (factor g) G.receivers Z₀ d)

include hq in
omit [DecidableEq I] [Fintype I] in
theorem ticket_single (x : V) (c : C) :
    retained p Z₀ x c ≤ G.ticket p x c + 3*d := by
  have he := (abs_le.mp (hq.each x c)).1
  unfold Bernoulli.amount at he
  unfold retained ticket
  linarith only [he]

include hq in
omit [DecidableEq I] [Fintype I] in
theorem ticket_total (hx : 0 < g x) :
    (∑ c, G.ticket p x c) ≤ (∑ c, retained p Z₀ x c) + 5*d*g x := by
  have hp : (0 : ℝ) < g x := by exact_mod_cast hx
  have hb := (abs_le.mp (hq.aggregate x)).2
  unfold Bernoulli.budget Bernoulli.amount factor at hb
  rw [mul_left_comm (1/4 : ℝ),← mul_sub,one_div,inv_mul_le_iff₀ hp] at hb
  unfold ticket retained
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum]
  linarith only [hb]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowTicketRates

section FlowTicketCount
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

variable (ht : G.Tickets A p g n N) (hq : Bernoulli.Quarter p (factor g) G.receivers Z₀ d)
    (hr : G.Rates p g d N t a₀) (hd : 0 ≤ d) {B : Finset C} {k : ℕ}

omit [Fintype V] [Fintype C] [DecidableEq I] in
theorem charge_bound (hk : k+B.card ≤ G.deficit x) :
    k+(G.denied x B).card ≤ G.charge x := by
  unfold denied charge
  have := card_union_le B (G.blocks x \ G.frequent x)
  omega

include ht hq hr hd in
theorem ticket_count (hx : 0 < G.deficit x) (hk : k+B.card ≤ G.deficit x) :
    t*G.centres.card*k + 2*t*a₀*g x ≤ ∑ i ∈ through H x, (G.choices A Z₀ x B i).card := by
  obtain ⟨hq',r,hy,hc,hs⟩ := hr.rate x hx
  have hv : 0 < g x := hx.trans_le ((Nat.le_add_right _ _).trans hq')
  have hp := ht.geometry.Np
  have hr₀ : 0 ≤ r := nonneg_of_mul_nonneg_right ((by positivity : 0 ≤ (t : ℝ)*G.centres.card).trans hy) hp
  have hm : (k : ℝ)+(G.denied x B).card ≤ G.charge x := by exact_mod_cast charge_bound hk
  have hb : ((G.denied x B).card : ℝ) ≤ g x := by
    exact_mod_cast (Nat.le_add_left _ _).trans ((charge_bound hk).trans hq')
  have he := sum_le_sum (s := G.denied x B) (fun c _ =>
    (ticket_single hq x c).trans (add_le_add_left (hc c) (3*d)))
  rw [sum_const,nsmul_eq_mul] at he
  have hl : r*k + d*g x ≤
      (∑ c, retained p Z₀ x c) - ∑ c ∈ G.denied x B, retained p Z₀ x c := by
    linarith only [ticket_total hq hv,he,hs,mul_le_mul_of_nonneg_left hm hr₀,
      mul_le_mul_of_nonneg_left hb hd,mul_nonneg hd (Nat.cast_nonneg (α := ℝ) (g x))]
  have hh := (mul_le_mul_of_nonneg_left hl hp.le).trans (ht.pay Z₀ x B)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  simp only [Nat.cast_sum] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hy (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right hr.gain (Nat.cast_nonneg (α := ℝ) (g x))]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowTicketCount

section FlowTicketSurplus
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

variable (ht : G.Tickets A p g n N) (hr : G.Rates p g d N t a₀)
    (hd : 0 ≤ d) (ht' : N/n ≤ t)

include ht hr hd ht' in
theorem surplus (hq : Bernoulli.Quarter p (factor g) G.receivers Z₀ d) (l : ℕ) :
    Surplus (G.plan Z₀ l) G.centres g t a₀ := by
  intro x hx k _ B _ hB
  exact ⟨_,_,_,ht.choices ht' (is_centre hx) hq.sub B l,ticket_count ht hq hr hd hx hB⟩

structure Costs (G : StarGraph H C) (l : ℕ) (κ θ ω α ρ n N : ℝ) : Prop where
  total : (↑(∑ v, G.deficit v) : ℝ) ≤ α*n*N
  centre : ∀ v ∈ G.centres, ((G.deficit v : ℝ)+l) ≤ ω*N
  tiny : ∀ v ∈ G.centres, ((G.deficit v : ℝ)+l) ≤ θ*N
  light : (l : ℝ) ≤ ρ*N
  penalty : ∀ v ∈ G.centres, G.penalty v*(8/N) ≤ 8*ω*N
  shortage : ∑ v ∈ G.centres, G.shortage N v ≤ α*n*N
  free : ∀ c ∉ G.excluded, κ/3*n ≤ ((G.receivers c).card : ℝ)

include ht hr ht' in
theorem sparse_of_tickets (hs : Bernoulli.Scale n d s₀) (hk : 100*d ≤ κ)
    (hp : G.Costs l κ θ ω α ρ n N)
    (hb : ∀ Z₀, ListEFL.Exchange.Room (G.plan Z₀ l) G.centres g m t a₀ h b₀) :
    ∃ M, G.Sparse M κ θ ω α ρ n N := by
  obtain ⟨Z₀,hq,hz⟩ := Bernoulli.sized ht.panel hs ht.geometry.vertices ht.geometry.vertices hk G.receivers
  exact sparse_assignment ⟨hp.total,hp.centre,hp.tiny,hp.light,hp.penalty,hp.shortage,
    fun c hc => ⟨hq.sub c,hz c (hp.free c hc)⟩⟩ (hb Z₀)
    (surplus ht hr hs.pos.le ht' hq l)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowTicketSurplus

section FlowExchangeNumbers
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

theorem between (x : ℝ) (hx : 2 ≤ x) : ∃ j : ℕ, x/2 ≤ j ∧ (j : ℝ) ≤ x := by
  exact ⟨⌊x⌋₊,by linarith only [Nat.lt_floor_add_one x,hx],Nat.floor_le (by linarith only [hx])⟩

structure Sizes (n N d ρ : ℝ) (a₀ h l : ℕ) : Prop where
  start : 2000 ≤ d*n
  pos : 0 < d
  big : (8000/d^2)^2 ≤ n
  large : 2 ≤ ρ*N
  gain : d*n/4 ≤ a₀
  cap : (a₀ : ℝ) ≤ d*n/2
  slow : d*n/2000 ≤ h
  fast : (h : ℝ) ≤ d*n/1000
  low : ρ*N/2 ≤ l
  high : (l : ℝ) ≤ ρ*N

theorem sizes (hd : 0 < d) (hn : 2000 ≤ d*n) (hb : (8000/d^2)^2 ≤ n)
    (hl : 2 ≤ ρ*N) : ∃ a₀ h l, Sizes n N d ρ a₀ h l := by
  obtain ⟨a₀,ha,hA⟩ := between (d*n/2) (by linarith only [hn])
  obtain ⟨h,hh,hH⟩ := between (d*n/1000) (by linarith only [hn])
  obtain ⟨l,h₁,h₂⟩ := between _ hl
  exact ⟨a₀,h,l,hn,hd,hb,hl,by linarith only [ha],hA,by linarith only [hh],hH,h₁,h₂⟩

variable (hs : Sizes n N d ρ a₀ h l)
include hs

theorem Sizes.blocks (he : n = m) : m*m*m ≤ (h*a₀)^2 := by
  have hd := hs.pos
  have hn : 0 ≤ n := by rw [he]; positivity
  have ht : 8000^2 ≤ n*(d^2)^2 := by
    have hb := hs.big
    rw [div_pow] at hb
    exact (div_le_iff₀ (by positivity)).mp hb
  have hh := mul_le_mul hs.slow hs.gain (by positivity) (Nat.cast_nonneg (α := ℝ) h)
  have hl : n*n*n ≤ ((h : ℝ)*a₀)^2 := by
    refine le_trans (b := (d*n/2000*(d*n/4))^2) ?_
      (pow_le_pow_left₀ (by positivity) hh 2)
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ n^3 by positivity)]
  rw [he] at hl
  exact_mod_cast hl

theorem Sizes.price (he : N = t*n) (v : ℕ) (hv : (v : ℝ)+l ≤ d*N/100) :
    4*(v+l+t*(h+(2*(6*h)+1)))+t*(2*(6*h)+1) ≤ t*a₀ := by
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  rw [he] at hv
  have ht := Nat.cast_nonneg (α := ℝ) t
  linarith only [hv,mul_le_mul_of_nonneg_left hs.gain ht,
    mul_le_mul_of_nonneg_left hs.fast ht,mul_le_mul_of_nonneg_left hs.start ht,ht]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowExchangeNumbers

section FlowExchangeScales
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

structure Scales (G : StarGraph H C) (g : V → ℕ) (κ θ ω α ρ d n N : ℝ) (m t : ℕ) : Prop where
  order : n = m
  size : N = t*n
  large : 2000 ≤ d*n
  blocks : (8000/d^2)^2 ≤ n
  light : 2 ≤ ρ*N
  few : 4000*α ≤ d*ρ
  total : (↑(∑ v, G.deficit v) : ℝ) ≤ α*n*N
  small : ∀ v, (G.deficit v : ℝ)+ρ*N ≤ min (d*N/100) (min (ω*N) (θ*N))
  penalty : ∀ v ∈ G.centres, G.penalty v*(8/N) ≤ 8*ω*N
  shortage : ∑ v ∈ G.centres, G.shortage N v ≤ α*n*N
  free : ∀ c ∉ G.excluded, κ/3*n ≤ ((G.receivers c).card : ℝ)
  enough : ∀ v, G.deficit v ≤ g v
  seed : ∀ v, 0 < G.deficit v → t ≤ g v ∨ (G.centres.card : ℝ) ≤ d*n/3000

variable (hg : Geometry H 2 n N) (hb : G.Scales g κ θ ω α ρ d n N m t)
    (hs : Sizes n N d ρ a₀ h l)
include hb hs
omit [DecidableEq I] [Fintype C] in
theorem Scales.costs : G.Costs l κ θ ω α ρ n N := by
  refine ⟨hb.total,?_,?_,hs.high,hb.penalty,hb.shortage,hb.free⟩
  · intro v _
    exact le_trans (add_le_add le_rfl hs.high) (le_min_iff.mp (le_min_iff.mp (hb.small v)).2).1
  intro v _
  exact le_trans (add_le_add le_rfl hs.high) (le_min_iff.mp (le_min_iff.mp (hb.small v)).2).2

include hg in
omit [Fintype C] in
theorem Scales.few_bound : ∑ v, G.deficit v ≤ h*l := by
  have hn := hg.np
  have hp := hg.Np
  have hl : 0 ≤ ρ*N/2 := by linarith only [hs.large]
  have h₁ := mul_le_mul hs.slow hs.low hl (Nat.cast_nonneg (α := ℝ) h)
  have h₂ := mul_le_mul_of_nonneg_right hb.few (mul_nonneg hn.le hp.le)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  linarith only [h₁,h₂,hb.total]

omit [DecidableEq I] [Fintype C] in
theorem Scales.gain_bound : 2*(t : ℝ)*a₀ ≤ d*N := by
  rw [hb.size]
  linarith only [mul_le_mul_of_nonneg_left hs.cap (Nat.cast_nonneg (α := ℝ) t)]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowExchangeScales

section FlowExchangeRoom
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

variable (hg : Geometry H 2 n N) (hb : G.Scales g κ θ ω α ρ d n N m t)
    (hs : Sizes n N d ρ a₀ h l)
include hg hb
omit [Fintype C] in
theorem Scales.deficit_le (v : V) : G.deficit v ≤ t*m := by
  have he : N = (t : ℝ)*m := hb.size.trans (by rw [hb.order])
  have hd := (hg.degree v).trans_eq he
  have hh : (through H v).card ≤ t*m := by exact_mod_cast hd
  unfold deficit
  split <;> omega

include hs in
theorem Scales.room (Z₀ : C → Finset V) :
    ListEFL.Exchange.Room (G.plan Z₀ l) G.centres g m t a₀ h h := by
  have hp := hg.Np
  have ht : 0 < (t : ℝ) := pos_of_mul_pos_left (hp.trans_eq hb.size) hg.np.le
  have hh : 2 ≤ m := by exact_mod_cast hg.order.trans_eq hb.order
  refine ⟨hh,by exact_mod_cast ht,?_,hs.blocks hb.order,?_,fun _ h => is_centre h,
    Scales.deficit_le hg hb,hb.enough,?_,?_,Scales.few_bound hg hb hs,?_⟩
  · have ha : (0 : ℝ) < a₀ := by linarith only [hs.start,hs.gain]
    exact_mod_cast ha
  · have hv := hg.vertices.trans_eq hb.order
    exact card_le_univ _ |>.trans (by exact_mod_cast hv)
  · intro v hv
    rcases hb.seed v hv with he|he
    · exact Or.inl he
    right
    have ha : (G.centres.card : ℝ) < a₀ := by linarith only [he,hs.gain,hs.start]
    have hh' : (G.centres.card : ℝ) ≤ 6*h := by linarith only [he,hs.slow,hs.start]
    exact ⟨by exact_mod_cast ha,by exact_mod_cast hh'⟩
  · change 0 < l
    have hl : (0 : ℝ) < l := by linarith only [hs.large,hs.low]
    exact_mod_cast hl
  intro v
  exact hs.price hb.size (G.deficit v)
    (le_trans (add_le_add le_rfl hs.high) (le_min_iff.mp (hb.small v)).1)

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowExchangeRoom

section FlowSmallReserve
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

omit [Fintype V] [Fintype I] [Fintype C] in
theorem one_per_centre (hm : Legal G M) (c : C) :
    (singleName M c).card ≤ G.centres.card := by
  apply card_le_card_of_injOn (fun e => G.left e.1)
  · exact fun e _ => G.fromCentre _
  intro e he b hb hu
  obtain ⟨he,hc⟩ := mem_filter.mp he
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  change G.left e.1 = G.left b.1 at hu
  have hv : G.left e.1 ∈ H b.1 := by rw [hu]; exact G.at_left _
  exact hm.match_rows _ he _ hb (.inr (G.left e.1,c))
    (occ.mpr ⟨G.at_left _,hc.symm⟩) (occ.mpr ⟨hv,hb'.symm⟩)

theorem automatic_reserve (hg : Geometry H 2 n N) (hm : Legal G M)
    (hy : (G.centres.card : ℝ) ≤ κ/10*n)
    (hf : κ/3*n ≤ ((G.receivers c).card : ℝ)) : κ/20*n ≤ ((G.reserve M c).card : ℝ) := by
  have he : G.receivers c ⊆ G.reserve M c ∪ touched H (singleName M c) := by
    intro v hv
    by_cases hh : c ∈ taken H M v
    · obtain ⟨i,hi,he⟩ := taken_iff.mp hh
      exact mem_union_right _ (touched_mem (e := (i,c)) (mem_filter.mpr ⟨he,rfl⟩) hi)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,hh⟩)
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr ((card_le_card he).trans (card_union_le _ _))
  rw [Nat.cast_add] at h₁
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (one_per_centre hm c)
  linarith only [hy,hf,h₁,h₂,touched_bound hg (singleName M c),
    Nat.cast_nonneg (α := ℝ) G.centres.card]

/-- An optimum remains optimal if its own unused receiver positions are
forbidden for all future assignments. -/
theorem keep_reserve (ho : Optimum (G.plan (fun _ => ∅) l) M) :
    Optimum (G.plan (G.reserve M) l) M := by
  have ha : ListEFL.Exchange.Legal (G.plan (G.reserve M) l) M := by
    refine ⟨?_,ho.pair,ho.row,ho.proper⟩
    intro e he
    refine mem_filter.mpr ⟨(mem_filter.mp (ho.listed e he)).1,?_⟩
    intro v hv hn
    exact (mem_filter.mp hn).2 (taken_mem he hv)
  have hx (S : Finset (I × C)) (hh : ListEFL.Exchange.Feasible (G.plan (G.reserve M) l) S) :
      ListEFL.Exchange.Feasible (G.plan (fun _ => ∅) l) S := by
    refine ⟨⟨?_,hh.pair,hh.row,hh.proper⟩,hh.bound⟩
    exact fun e he => mem_filter.mpr ⟨(mem_filter.mp (hh.listed e he)).1,
      fun _ _ => notMem_empty _⟩
  exact ⟨⟨ha,ho.bound⟩,fun S h => ho.best S (hx S h),fun S h => ho.least S (hx S h)⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSmallReserve

section FlowSparseInputs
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

def GoodTests (G : StarGraph H C) (p : V → C → V → ℝ) (g : V → ℕ)
    (d N : ℝ) (t : ℕ) :=
  ∀ x, 0 < G.deficit x → G.charge x ≤ g x ∧
    ∃ r : ℝ, (t : ℝ)*G.centres.card ≤ N*r ∧
      (∀ c, G.ticket p x c ≤ r) ∧
      r*G.charge x + 10*d*g x ≤ ∑ c, G.ticket p x c

def Abundance (G : StarGraph H C) (g : V → ℕ) (d N : ℝ) :=
  ∀ x, 0 < G.deficit x → ∀ B : Finset C, B.card ≤ G.charge x →
    ∃ T : I → Finset C, (∀ i ∈ through H x, T i ⊆ G.original i \
      (G.frequent x ∪ G.blocks (G.other x i) ∪ B)) ∧
      (∀ i ∈ through H x, (T i).card ≤ 4*g x) ∧
      2*d*N*g x ≤ ∑ i ∈ through H x, ((T i).card : ℝ)

variable (hg : Geometry H 2 n N) (hb : G.Scales g κ θ ω α ρ d n N m t)
    (hs : Sizes n N d ρ a₀ h l)

include hb in
theorem normalized_sparse (hs₀ : Bernoulli.Scale n d s₀) (hk : 100*d ≤ κ)
    (ht : G.Tickets A p g n N) (hh : G.GoodTests p g d N t) :
    ∃ M, G.Sparse M κ θ ω α ρ n N := by
  obtain ⟨a,h,l,hs⟩ := sizes hs₀.pos hb.large hb.blocks hb.light
  have he : N/n ≤ t := (div_le_iff₀ ht.geometry.np).mpr hb.size.le
  exact sparse_of_tickets ht ⟨hb.gain_bound hs,hh⟩ he hs₀ hk (hb.costs hs)
    (Scales.room ht.geometry hb hs)

include hg hb hs in
theorem sparse_without_reservations (hy : (G.centres.card : ℝ) ≤ κ/10*n)
    (hu : Surplus (G.plan (fun _ => ∅) l) G.centres g t a₀) :
    ∃ M, G.Sparse M κ θ ω α ρ n N := by
  obtain ⟨M,ho,hv⟩ := ListEFL.Exchange.allocate _ (Scales.room hg hb hs _) hu
  have hp := hb.costs hs
  refine ⟨M,plan_sparse ?_ (keep_reserve ho) hv⟩
  exact ⟨hp.total,hp.centre,hp.tiny,hp.light,hp.penalty,hp.shortage,
    fun c hc => ⟨filter_subset _ _, automatic_reserve hg (plan_legal ho) hy (hp.free c hc)⟩⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSparseInputs

section FlowFewSurplus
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

variable (hg : Geometry H 2 n N) (hb : G.Scales g κ θ ω α ρ d n N m t)
    (hs : Sizes n N d ρ a₀ h l)
include hg hb hs

theorem few_surplus (hy : (G.centres.card : ℝ) ≤ d*n/3000)
    (ha : G.Abundance g d N) :
    Surplus (G.plan (fun _ => ∅) l) G.centres g t a₀ := by
  intro x hx k _ B _ hB
  change 0 < G.deficit x at hx
  change k + B.card ≤ G.deficit x at hB
  have hu := charge_bound hB
  obtain ⟨T,ht,hc,hl⟩ := ha x hx _ ((Nat.le_add_left _ _).trans hu)
  have hx' := is_centre hx
  have hv (i) (hi : i ∈ through H x) : x ∈ H i := by simpa using hi
  refine ⟨through H x,G.other x,T,⟨fun i hi => (G.both (hv i hi)).2,
    fun i hi => G.ends (hv i hi),?_,?_,?_,hc⟩,?_⟩
  · have he : N/n ≤ t := (div_le_iff₀ hg.np).mpr hb.size.le
    have ht₀ : G.Tickets (fun _ _ => ∅) (fun _ _ _ => 0) g n N :=
      ⟨hg,by simp,by simp,by simp,by simp⟩
    exact fun y => Nat.cast_le.mp ((ht₀.pair x y).trans he)
  · intro i hi c hh
    obtain ⟨ho,hn⟩ := mem_sdiff.mp (ht i hi hh)
    refine mem_filter.mpr ⟨(G.available_iff i c).mpr ⟨ho,?_⟩,fun _ _ => notMem_empty _⟩
    rw [G.ends (hv i hi)]
    simp only [mem_insert,mem_singleton]
    rintro w (rfl|rfl)
    · exact fun hb' => hn (mem_union_right _ (mem_union_right _ (mem_sdiff.mpr
        ⟨hb',fun hf => hn (mem_union_left _ (mem_union_left _ hf))⟩)))
    exact fun hb' => hn (mem_union_left _ (mem_union_right _ hb'))
  · intro i hi c hh
    have hn := (mem_sdiff.mp (ht i hi hh)).2
    have hf : c ∉ G.frequent x := fun h => hn (mem_union_left _ (mem_union_left _ h))
    exact mem_sdiff.mpr ⟨by simpa [plan,hx'] using hf,fun hh =>
      hn (mem_union_right _ (mem_union_left _ hh))⟩
  have h₁ : (t : ℝ)*G.centres.card ≤ d*N := by
    rw [hb.size]
    have ht := Nat.cast_nonneg (α := ℝ) t
    linarith only [mul_le_mul_of_nonneg_left hy ht,mul_le_mul_of_nonneg_left hs.start ht,ht]
  have hk : (k : ℝ) ≤ g x := by exact_mod_cast (Nat.le_add_right _ _).trans (hB.trans (hb.enough _))
  have h₃ := mul_le_mul h₁ hk (Nat.cast_nonneg k) (mul_nonneg hs.pos.le hg.Np.le)
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  linarith only [hl,h₃,mul_le_mul_of_nonneg_right (hb.gain_bound hs) (Nat.cast_nonneg (α := ℝ) (g x))]

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowFewSurplus

section FlowSparseCases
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

/-- The two test regimes at the graph stage. They give different
ways to supply the exchange counts. -/
def SupplyTests (G : StarGraph H C) (g : V → ℕ) (d n N : ℝ) (t : ℕ) :=
  (∃ A p, G.Tickets A p g n N ∧ G.GoodTests p g d N t) ∨
    ((G.centres.card : ℝ) ≤ d*n/3000 ∧ G.Abundance g d N)

theorem supply_sparse (hg : Geometry H 2 n N) (hb : G.Scales g κ θ ω α ρ d n N m t)
    (hs₀ : Bernoulli.Scale n d s₀) (hk : 100*d ≤ κ)
    (ht : G.SupplyTests g d n N t) : ∃ M, G.Sparse M κ θ ω α ρ n N := by
  rcases ht with ⟨A,p,ht,hh⟩|⟨hy,ha⟩
  · exact normalized_sparse hb hs₀ hk ht hh
  obtain ⟨a,h,l,hs⟩ := sizes hs₀.pos hb.large hb.blocks hb.light
  have hy' : (G.centres.card : ℝ) ≤ κ/10*n := by
    linarith only [hy,mul_le_mul_of_nonneg_right hk hg.np.le,hb.large]
  exact sparse_without_reservations hg hb hs hy' (few_surplus hg hb hs hy ha)

/-- Sparse assignment, simultaneous matching, correction and the
completion on the remaining graph. The exchange and matching errors
are independent positive constants. -/
theorem graphs (hκ : 0 < κ) (hd : 0 < d) (hd' : d ≤ 1/4)
    (he : 0 < ε) (he' : ε ≤ 1/20) (hξ : 0 < ξ) (hh : ξ ≤ 1) (hk : 100*ξ ≤ κ) :
    ∃ n₀ : ℝ, ∀ n N θ ω α ρ η : ℝ, n₀ ≤ n →
      ∀ (I X V C : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
        [Fintype V] [DecidableEq V] [Nontrivial V] [Fintype C] [DecidableEq C]
        (H : I → Finset V) (G : StarGraph H C) (W : I → C → ℝ) (g : V → ℕ) (m t : ℕ)
        (D : X → Finset V) (_ : Ends D) (L : X → Finset C) (p : X → C → ℝ),
        Geometry H 2 n N → 4 ≤ Fintype.card V → (Fintype.card C : ℝ) ≤ n*N →
        Premises G W κ θ d n N → Tolerances κ θ d n N → Remainder G W D L p κ d ε n N →
        Margins κ θ d ω α ρ η n N → G.Scales g κ θ ω α ρ ξ n N m t →
        G.SupplyTests g ξ n N t → d+65*d*maxWeight κ+2*η*maxWeight κ ≤ ε/2 →
        G.Solved ∅ D L := by
  obtain ⟨n₁,h₁⟩ := solve hκ hd hd' he he'
  obtain ⟨n₂,h₂⟩ := Bernoulli.scale hξ hh
  refine ⟨max n₁ n₂,?_⟩
  intro n N θ ω α ρ η hn I X V C _ _ _ _ _ _ _ _ _ H G W g m t D A L p hg hv hc hw ht hs hm hb hu herr
  obtain ⟨ha,hr⟩ := max_le_iff.mp hn
  obtain ⟨s,hs'⟩ := h₂ n hr
  obtain ⟨M,hM⟩ := supply_sparse hg hb hs' hk hu
  obtain ⟨f,u,hf,hu,_,hp,hq,hr⟩ := h₁ n N θ ω α ρ η ha _ _ _ _ H G W M D A L p
    hg hv hc hw ht hs hm hM herr
  exact ⟨f,u,hf,hu,by simp,hp,hq,hr⟩

end StarGraph

end
end ListEFL.Flow.Matrix
end FlowSparseCases
