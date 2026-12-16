module

public import ListEFL.ExchangeCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section ExchangeChanges
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

variable [Fintype V] [Fintype C]

def agrees (x : V) (c : C) :=
  ∀ i, x ∈ D.edge i → ((i,c) ∈ M ↔ (i,c) ∈ S)

def deviations := (univ : Finset (V × C)).filter fun p => ¬agrees D M S p.1 p.2
def marks := (deviations D M S).image Prod.snd
def altered (c : C) := univ.filter fun x => ¬agrees D M S x c
def additions := (S \ M).image Prod.fst

omit [DecidableEq I] [DecidableEq V] [DecidableEq C] in
theorem mem_deviations : (x,c) ∈ deviations D M S ↔ ¬agrees D M S x c := by
  simp [deviations]

omit [DecidableEq I] [DecidableEq V] [DecidableEq C] in
theorem altered_small (c : C) : (altered D M S c).card ≤ (deviations D M S).card := by
  exact card_le_card_of_injOn (fun y => (y,c))
    (fun y hy => (mem_deviations D M S y).mpr (mem_filter.mp hy).2)
    (fun _ _ _ _ he => congrArg Prod.fst he)

omit [DecidableEq I] [DecidableEq V] in
theorem unmarked (hc : c ∉ marks D M S) : (altered D M S c).card = 0 := by
  refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun y hy => hc ?_)
  exact mem_image.mpr ⟨(y,c),(mem_deviations D M S y).mpr (mem_filter.mp hy).2,rfl⟩

omit [Fintype C] [Fintype V] [DecidableEq I] [DecidableEq C] in
theorem unchanged (h : incident D M x = incident D S x) (c : C) : agrees D M S x c :=
  fun _ hi => same_row D M S x h hi

theorem next_deviations (hs : Step D S v w u i c j d) :
    deviations D M (change S i c j d) ⊆
      deviations D M S ∪ ({(v,c),(w,c),(w,d),(u,d)} : Finset (V × C)) := by
  rintro ⟨x,b⟩ hx
  by_cases h : agrees D M S x b
  · refine mem_union_right _ ?_
    by_contra hn
    apply (mem_deviations D M _ x).mp hx
    intro e he
    have h₁ : (e,b) ≠ (i,c) := by
      rintro hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      rw [hs.edge,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl <;> simp at hn
    have h₂ : (e,b) ≠ (j,d) := by
      rintro hh
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
      rw [hs.old,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl <;> simp at hn
    rw [h e he,change,mem_insert,mem_erase]
    tauto
  · exact mem_union_left _ ((mem_deviations D M S x).mpr h)

include hr in
theorem deviations_size : (deviations D M S).card ≤ 4*k := by
  induction hr with
  | root _ => simp [deviations,agrees]
  | @next y z r e f c d T n b k a _ hs _ _ _ hn _ ih =>
    have ht := (card_le_card (next_deviations D M T hs)).trans (card_union_le _ _)
    have ha : ({(y,c),(z,c),(z,d),(r,d)} : Finset (V × C)).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    omega

omit [Fintype C] [Fintype V] in
theorem free_additions (hi : free M i) (ha : i ∉ additions M S) : free S i :=
  fun c hc => ha (mem_image.mpr ⟨(i,c),mem_sdiff.mpr ⟨hc,hi c⟩,rfl⟩)

end
end ListEFL.Exchange
end ExchangeChanges

section ExchangeWitness
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

variable [Fintype V] [Fintype C]

omit [Fintype C] in
theorem altered_step (hs : Step D S v w u i c j d) :
    (altered D M (change S i c j d) d).card ≤ (altered D M S d).card + 4 := by
  have hh : altered D M (change S i c j d) d ⊆ altered D M S d ∪ {v,w,u} := by
    intro x hx
    by_cases hp : x ∈ ({v,w,u} : Finset V)
    · exact mem_union_right _ hp
    simp only [mem_insert,mem_singleton,not_or] at hp
    have ha := unchanged D S _ x (untouched_change D S x hs hp.1 hp.2.1 hp.2.2) d
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fun hm => (mem_filter.mp hx).2 ?_⟩)
    exact fun i hi => (hm i hi).trans (ha i hi)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))) _))

include hr in
theorem few_marks : (marks D M S).card ≤ 4*k :=
  card_image_le.trans (deviations_size D M S hr)

include hr in
omit [Fintype C] [Fintype V] in
theorem few_additions : (additions M S).card ≤ k :=
  card_image_le.trans (changed_size D M S hr).1

omit [Fintype C] [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq C] in
theorem agrees_preserves (h : agrees D M S x c) : preserves D M S x c :=
  fun i hi he => (h i he).mp hi

omit [Fintype C] [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq C] in
theorem agrees_vacant (h : agrees D M S x c) (hv : vacant D M x c) :
    vacant D S x c := fun i hi he => hv i ((h i he).mpr hi) he

/-- For an unmarked colour a witness controls the number of receivers
at which that colour has changed its use. -/
def witness (k a base : ℕ) (B : Finset C) (age : C → ℕ) (v : V) (c : C) :=
  Route D M allPairs k a S v ∧ vacant D S v c ∧
    (c ∉ B → (altered D M S c).card ≤ base+age c)

variable {base : ℕ} {B B' : Finset C} {age age' : C → ℕ}

omit [Fintype C] in
theorem witness_mono (hw : witness D M S k a base B age v c)
    (hk : k ≤ l) (ha : a ≤ b) (hb : B ⊆ B') (he : age c ≤ age' c) :
    witness D M S l b base B' age' v c :=
  ⟨extend_limits D M S hw.1 hk ha,hw.2.1,fun hn =>
    (hw.2.2 (fun hc => hn (hb hc))).trans (Nat.add_le_add_left he _)⟩

omit [Fintype C] in
theorem witnessed (h : witness D M S k a base B age v c) (hu : c ∈ bank D M v) :
    record D M allPairs k a v c := ⟨hu,S,h.1,h.2.1⟩

end
end ListEFL.Exchange
end ExchangeWitness

section ExchangeAges
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {C V : Type} [Fintype V] [Fintype C] [DecidableEq C] (A : V → Finset C)
    (age : C → ℕ) {q h L n : ℕ}

def palette := univ.biUnion A

def advance (c : C) := if c ∈ palette A then age c+4 else 0

def energy := ∑ c, (age c)^2

omit [Fintype C] in
theorem member_palette {x : V} {c : C} (hc : c ∈ A x) : c ∈ palette A :=
  mem_biUnion.mpr ⟨x,mem_univ _,hc⟩

omit [Fintype C] in
theorem advance_mem {x : V} {c : C} (hc : c ∈ A x) : advance A age c = age c+4 :=
  ite_eq_left (member_palette A hc)

omit [Fintype C] in
theorem palette_lower : (palette A).card ≤ ∑ x, (A x).card := card_biUnion_le

omit [Fintype C] in
theorem palette_upper : (∑ x, (A x).card) ≤ Fintype.card V*(palette A).card := by
  rw [← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => card_le_card fun _ h => member_palette A h

omit [Fintype C] in
theorem age_step (hq : 0 < q) (c : C) :
    q * (advance A age c)^2 ≤ (q+1)*(age c)^2 +
      if c ∈ palette A then 32*q^2 else 0 := by
  unfold advance
  split
  · have ht : 8*q*age c ≤ (age c)^2 + 16*q^2 := by
      zify
      nlinarith [sq_nonneg ((age c : ℤ) - 4*q)]
    nlinarith [Nat.mul_le_mul_left q (show 1 ≤ q from hq)]
  · simp

theorem energy_step (hq : 128 ≤ q) (he : energy age ≤ q^2*L)
    (hg : (q+64)*L ≤ q*(∑ x, (A x).card)) :
    energy (advance A age) ≤ q^2*(∑ x, (A x).card) := by
  have hh := sum_le_sum (s := univ) fun c _ => age_step A age (by omega : 0 < q) c
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_ite_mem,univ_inter,sum_const,smul_eq_mul] at hh
  unfold energy at *
  have hu := Nat.mul_le_mul_right (32*q^2) (palette_lower A)
  have hn := Nat.mul_le_mul_left (q+1) he
  have hm : (q+1)*L ≤ (q-32)*(∑ x, (A x).card) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q+64 by omega)
    have hs := Nat.mul_le_mul_left (q+1) hg
    have hc : (q+1)*q ≤ (q+64)*(q-32) := by
      have hh : q = q-32+32 := by omega
      nlinarith
    linarith only [hs,Nat.mul_le_mul_right (∑ x, (A x).card) hc]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q by omega)
  have hs : q-32+32=q := by omega
  linarith only [hh,hu,hn,Nat.mul_le_mul_left (q^2) hm,
    congrArg (fun x => x*(q^2*(∑ y, (A y).card))) hs]

omit [DecidableEq C] in
theorem total_age (hp : 0 < h) (hh : Fintype.card V * q^2 ≤ h^2)
    (he : energy age ≤ q^2*(∑ x, (A x).card)) :
    (∑ x, ∑ c ∈ A x, age c) ≤ 2*h*(∑ x, (A x).card) := by
  have hw (c) : h*age c ≤ h^2 + (age c)^2 := by
    rcases le_total h (age c) with hl|hl
    · exact (Nat.mul_le_mul_right _ hl).trans (by rw [sq,sq];omega)
    · exact (Nat.mul_le_mul_left _ hl).trans (by rw [sq,sq];omega)
  have hx (x) (_ : x ∈ univ) :
      h*(∑ c ∈ A x, age c) ≤ (A x).card*h^2 + energy age := by
    have ht := sum_le_sum (s := A x) fun c _ => hw c
    rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at ht
    exact ht.trans (Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ _)) _)
  have ha := sum_le_sum hx
  rw [← mul_sum,sum_add_distrib,← sum_mul,sum_const,smul_eq_mul,card_univ] at ha
  apply Nat.le_of_mul_le_mul_left _ hp
  linarith only [ha,Nat.mul_le_mul_left (Fintype.card V) he,
    Nat.mul_le_mul_right (∑ x, (A x).card) hh]

omit [Fintype C] in
theorem marked_pairs (B : Finset C) :
    (∑ x, ((A x) ∩ B).card) ≤ Fintype.card V*B.card := by
  rw [← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => card_le_card inter_subset_right

end
end ListEFL.Exchange
end ExchangeAges

section NearPhaseNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem test_large : 128 ≤ s.test :=
  ((s.num 128).lt (s.powerL (20*s.K))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem moment_room : (s.n * (s.test ^ 2)) ≤ (s.routeBlock ^ 2) :=
  ((s.nU.times (s.powerU (20*s.K)).sq).lt (s.lower 0 1 (28*s.K) (by have := s.depth; omega)).sq
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem ascent_room : (1000 * (s.t * s.n)) ≤ (s.test * s.gain) :=
  (((s.num 1000).times (s.tU.times s.nU)).lt ((s.powerL (20*s.K)).times (s.lower 1 1 7 (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem gap_ascent : ((1000 * s.nearGap) * s.t) ≤ s.gain :=
  ((((s.num 1000).times (s.upper 0 1 (10*s.K+1))).times s.tU).lt (s.lower 1 1 7 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem step_positive : 1 ≤ s.routeBlock :=
  ((s.num 1).lt (s.lower 0 1 (28*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem short_small : (((1 + (5 * (2 * s.routeBlock))) + 2) + (33 * s.routeBlock)) ≤ s.n :=
  ((((((((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 5).times ((s.num 2).times (s.upper 0 1 (28*s.K)))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 2).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 33).times (s.upper 0 1 (28*s.K))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem stage_room : (2 * ((1 + (((1 + (5 * (2 * s.routeBlock))) + 2) + (33 * s.routeBlock))) + (s.t + (10 * s.irregular)))) ≤ s.loadMax :=
  (((s.num 2).times (((((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((((((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 5).times ((s.num 2).times (s.upper 0 1 (28*s.K)))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 2).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 33).times (s.upper 0 1 (28*s.K))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 10).times (s.upper 1 1 (8*s.K))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem path_room : (100 * ((s.routeBlock * s.t) + ((((1 + (5 * (2 * s.routeBlock))) + 2) + (33 * s.routeBlock)) * s.t))) ≤ s.touchError :=
  (((s.num 100).times ((((s.upper 0 1 (28*s.K)).times s.tU).shift 1 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((((((((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 5).times ((s.num 2).times (s.upper 0 1 (28*s.K)))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 2).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 33).times (s.upper 0 1 (28*s.K))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).times s.tU).shift 1 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (1*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem steps_room : (1000 * (((1 + (5 * (2 * s.routeBlock))) + 2) + (50 * s.routeBlock))) ≤ s.n :=
  (((s.num 1000).times (((((((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 5).times ((s.num 2).times (s.upper 0 1 (28*s.K)))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 2).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 50).times (s.upper 0 1 (28*s.K))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearPhaseNumbers

section NearPhase
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

variable (B : Finset P.Colour) (dura : P.Colour → ℕ)
local notation "A₀" => initialNames s P J H g e M
local notation "W₀" => started s P J H g e M

def baseDepth := s.reachDepth+2

def provisional (k : ℕ) (x : Fin s.n) (c : P.Colour) :=
  ∃ S, Exchange.witness D M S k (F.card+1) (4*baseDepth s) B dura x c

structure Phase (k : ℕ) : Prop where
  sound : Sound D M allPairs k (F.card+1) A
  large : s.n < (Reach).card + 3*s.nearGap
  includes : ∀ x, A₀ x ⊆ A x
  first : W₀ ⊆ F
  full : F ⊆ univ.filter (Exchange.full D M)
  paid : ∀ y ∈ F, s.loadMax ≤ 2*(arrivals D M (LM) y).card
  routes : ∀ x, ∀ c ∈ LM x, provisional s P J H g e M F B dura k x c
  mark : B.card ≤ 8*s.n*k^2
  moment : Exchange.energy dura ≤ s.test^2*ordinaryCount s P J H g e M A

include hq in
theorem phase_start (hb : Benchmark D M r s.rankCount m) :
    Phase s P J H g e M (A₀) (W₀) ∅ (fun _ => 0) (baseDepth s) := by
  refine ⟨?_,start_large s P J H g R e M hq hb,fun _ => Subset.rfl,Subset.rfl,
    start_full s P J H g e M hb.1,fun _ hy => activated s P J H g e M hb.1 hy,
    ?_,by simp,by simp [Exchange.energy]⟩
  · intro x c hc
    exact record_mono D M x (initial_sound s P J H g e M x c hc)
      (fun _ _ => id) le_rfl (by omega)
  · intro x c hc
    obtain ⟨_,S,hr,hv⟩ := initial_sound s P J H g e M x c (mem_filter.mp hc).1
    exact ⟨S,extend_limits D M S hr le_rfl (by omega),hv,fun _ =>
      (altered_small D M S c).trans ((deviations_size D M S hr).trans (Nat.le_add_right _ _))⟩

variable (hp : Phase s P J H g e M A F B dura k)

include hq ho hp in
theorem changes_bound : F.card+1 ≤ s.crowded := by
  have he := card_le_card hp.full
  exact Nat.lt_of_mul_lt_mul_right (((Nat.mul_le_mul_right s.loadMax he).trans
    (full_bound D M ho)).trans_lt (hq.total.trans_lt s.full_room))

include hq hp in
theorem phase_special (hb : Benchmark D M r s.rankCount m)
    (x c) (hc : SP x c) : c ∈ A x :=
  hp.includes x (includes_special s P J H g R e M hq hb hc)

theorem phase_mono {A' : Fin s.n → Finset P.Colour} (hh : ∀ x, A x ⊆ A' x) :
    (Reach) ⊆ Exchange.active D M A' := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2
    (Nat.add_le_add_left (card_le_card (hh x)) _)⟩

end
end ListEFL.Near
end NearPhase

section NearProgress
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

variable (B : Finset P.Colour) (dura : P.Colour → ℕ)
local notation "A₀" => initialNames s P J H g e M
local notation "W₀" => started s P J H g e M

variable (hp : Phase s P J H g e M A F B dura k)
    (A' : Fin s.n → Finset P.Colour) (F' : Finset (Fin s.n))
    (B' : Finset P.Colour) (z : Fin s.n)
local notation "LM'" => normal s P J H g e M A'
local notation "CC" => coveredBy s P J H g e M A F
local notation "CC'" => coveredBy s P J H g e M A' F'

def initialRoute (k : ℕ) (x : Fin s.n) :=
  Route D M allPairs k (F.card+1) S x ∧
  ∀ c ∈ (D).useful x, Exchange.vacant D M x c → Exchange.vacant D S x c

def checkedAt (k : ℕ) (x : Fin s.n) :=
  ∃ S, initialRoute s P J H g e M F S k x ∧
    ∀ y i c, Request D M x y i c → Exchange.vacant D M x c →
      Exchange.free S i → agrees D M S y c → CC x y c

def processed (k : ℕ) :=
  (Reach).filter (checkedAt s P J H g e M A F k)

def progress (k : ℕ) := F.card + (processed s P J H g e M A F k).card

theorem ceiling (k : ℕ) : progress s P J H g e M A F k ≤ 2*s.n := by
  have h (W : Finset (Fin s.n)) : W.card ≤ s.n :=
    (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [progress,two_mul]
  exact Nat.add_le_add (h _) (h _)

theorem receipt_mono (hA : ∀ y, A y ⊆ A' y) :
    arrivals D M A x ⊆ arrivals D M A' x := by
  intro c hc
  obtain ⟨u,hu,hl⟩ := (arrival_iff D M).mp hc
  exact receipt D M hl (hA _ hu)

theorem cover_mono (hA : ∀ y, A y ⊆ A' y) (hF : F ⊆ F')
    (h : CC x y c) : CC' x y c := by
  rcases h with h|h|h|⟨hh,h⟩
  · exact Or.inl (receipt_mono s P J H g e M A A' hA h)
  · exact Or.inr (Or.inl (hF h))
  · exact Or.inr (Or.inr (Or.inl (hF h)))
  · exact Or.inr (Or.inr (Or.inr ⟨hh,receipt_mono s P J H g e M A A' hA h⟩))

theorem checked_mono (hA : ∀ y, A y ⊆ A' y) (hF : F ⊆ F')
    (h : checkedAt s P J H g e M A F k x) : checkedAt s P J H g e M A' F' (k+1) x := by
  obtain ⟨T,⟨hr,hv⟩,ht⟩ := h
  exact ⟨T,⟨extend_limits D M T hr (Nat.le_succ _)
    (Nat.succ_le_succ (card_le_card hF)),hv⟩,fun y i c h hi hf ha =>
      cover_mono s P J H g e M A F A' F' hA hF (ht y i c h hi hf ha)⟩

include ho hp in
theorem choose_source (hx : x ∈ Reach) :
    ∃ S, initialRoute s P J H g e M F S k x := by
  obtain ⟨S,hr⟩ := reached D M x hp.sound (fun _ => le_rfl) (mem_filter.mp hx).2
  obtain ⟨_,T,ht,hv⟩ := first_visit D M S hr ho
  exact ⟨T,permit D M T ht (fun _ _ _ => trivial),hv⟩

end
end ListEFL.Near
end NearProgress

section NearPrefixes
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

variable (B : Finset P.Colour) (dura : P.Colour → ℕ)
local notation "A₀" => initialNames s P J H g e M
local notation "W₀" => started s P J H g e M

variable (hp : Phase s P J H g e M A F B dura k)
    (A' : Fin s.n → Finset P.Colour) (F' : Finset (Fin s.n))
    (B' : Finset P.Colour) (z : Fin s.n)
local notation "LM'" => normal s P J H g e M A'
local notation "CC" => coveredBy s P J H g e M A F
local notation "CC'" => coveredBy s P J H g e M A' F'

def kickoff (k : ℕ) (y : Fin s.n) :=
  ∃ v i c, Route D M allPairs k (F.card+1) S v ∧ Exchange.free M i ∧
      Trial D S v y i c ∧ Exchange.vacant D S y c

def enlarged (k : ℕ) := F ∪ univ.filter (trigger D M k (F.card+1))

def event (k : ℕ) := F' ≠ F ∨ ¬ (Reach) ⊆ processed s P J H g e M A F k

theorem collect (U : Finset (Fin s.n))
    (T : Fin s.n → Finset (P.Row × P.Colour) → Prop)
    (h : ∀ x ∈ U, ∃ S, T x S ∧ (marks D M S).card ≤ 4*k) :
    ∃ W, W.card ≤ s.n*(4*k) ∧ ∀ x ∈ U, ∃ S, T x S ∧ marks D M S ⊆ W := by
  choose! f hf hm using h
  refine ⟨U.biUnion (fun x => marks D M (f x)),card_biUnion_le.trans ?_,
    fun x hx => ⟨f x,hf x hx,subset_biUnion_of_mem (fun x => marks D M (f x)) hx⟩⟩
  refine (sum_le_sum hm).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin _))

structure Prefixes (k : ℕ) : Prop where
  bound : B'.card ≤ 8*s.n*(k+1)^2
  old : B ⊆ B'
  keep : F ⊆ F'
  full : F' ⊆ univ.filter (Exchange.full D M)
  triggers : ∀ y, trigger D M k (F.card+1) y → y ∈ F'
  sources : ∀ x ∈ Reach, ∃ S, initialRoute s P J H g e M F S k x ∧ marks D M S ⊆ B'
  launches : ∀ y ∈ F' \ F, ∃ S, kickoff s P J H g e M F S k y ∧ marks D M S ⊆ B'

include hp ho in
theorem choose_prefixes : ∃ F' B', Prefixes s P J H g e M A F B F' B' k := by
  let U := enlarged s P J H g e M F k
  obtain ⟨W,hw,hw'⟩ := collect s P J H g e M (k := k) Reach
    (fun x S => initialRoute s P J H g e M F S k x) fun x hx => by
      obtain ⟨T,ht⟩ := choose_source s P J H g e M A ho F B dura hp hx
      exact ⟨T,ht,few_marks D M T ht.1⟩
  obtain ⟨Z',hz,hz'⟩ := collect s P J H g e M (k := k) (U \ F)
    (fun y S => kickoff s P J H g e M F S k y) fun y hy => by
      obtain ⟨hu,hf⟩ := mem_sdiff.mp hy
      obtain ⟨T,x,i,c,hr,hi,ht,hv⟩ := (mem_filter.mp ((mem_union.mp hu).resolve_left hf)).2
      exact ⟨T,⟨x,i,c,hr,hi,ht,hv⟩,few_marks D M T hr⟩
  refine ⟨U,B ∪ (W ∪ Z'),?_,subset_union_left,subset_union_left,?_,
    fun y hy => mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hy⟩),?_,?_⟩
  · refine (card_union_le _ _).trans (le_trans (Nat.add_le_add hp.mark
      ((card_union_le _ _).trans (Nat.add_le_add hw hz))) ?_)
    nlinarith [Nat.zero_le (s.n*k)]
  · intro y hy
    rcases mem_union.mp hy with hh|hh
    · exact hp.full hh
    exact mem_filter.mpr ⟨mem_univ _,trigger_full D M ho (mem_filter.mp hh).2⟩
  · intro x hx
    obtain ⟨T,ht,hm⟩ := hw' x hx
    exact ⟨T,ht,hm.trans (subset_union_left.trans subset_union_right)⟩
  · intro y hy
    obtain ⟨T,ht,hm⟩ := hz' y hy
    exact ⟨T,ht,hm.trans (subset_union_right.trans subset_union_right)⟩

end
end ListEFL.Near
end NearPrefixes

section NearAdded
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

variable (B : Finset P.Colour) (dura : P.Colour → ℕ)
local notation "A₀" => initialNames s P J H g e M
local notation "W₀" => started s P J H g e M

variable (hp : Phase s P J H g e M A F B dura k)
    (A' : Fin s.n → Finset P.Colour) (F' : Finset (Fin s.n))
    (B' : Finset P.Colour) (z : Fin s.n)
local notation "LM'" => normal s P J H g e M A'
local notation "CC" => coveredBy s P J H g e M A F
local notation "CC'" => coveredBy s P J H g e M A' F'

variable (hf : Prefixes s P J H g e M A F B F' B' k)
local notation "E" => event s P J H g e M A F F' k

def added (k : ℕ) (x : Fin s.n) :=
  A x ∪ (bank D M x).filter fun c =>
    (event s P J H g e M A F F' k ∨ c ∈ Exchange.palette (LM)) ∧
      provisional s P J H g e M F' B' (fun d => dura d+4) (k+1) x c

local notation "AA" => added s P J H g e M A F dura F' B' k
local notation "NN" => normal s P J H g e M (AA)

theorem keep_old (x) : A x ⊆ AA x := subset_union_left

theorem keep_normal (x) : LM x ⊆ NN x :=
  fun _ hc => mem_filter.mpr ⟨subset_union_left (mem_filter.mp hc).1,(mem_filter.mp hc).2⟩

theorem keep_palette (hn : ¬(E)) : Exchange.palette (NN) ⊆ Exchange.palette (LM) := by
  intro c hc
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hc
  obtain ⟨hh,hh'⟩ := mem_filter.mp hx
  rcases mem_union.mp hh with he|he
  · exact member_palette (LM) (mem_filter.mpr ⟨he,hh'⟩ : c ∈ LM x)
  exact (mem_filter.mp he).2.1.resolve_left hn

include hp hf in
theorem added_sound : Sound D M allPairs (k+1) (F'.card+1) (AA) := by
  intro x c hc
  rcases mem_union.mp hc with he|he
  · exact record_mono D M x (hp.sound x c he) (fun _ _ => id)
      (Nat.le_succ _) (Nat.succ_le_succ (card_le_card hf.keep))
  obtain ⟨hu,_,T,ht⟩ := mem_filter.mp he
  exact witnessed D M T ht hu

include hp hf in
theorem added_routes (hx : c ∈ NN x) :
    provisional s P J H g e M F' B' (advance (NN) dura) (k+1) x c := by
  have he := advance_mem (NN) dura hx
  obtain ⟨hh,hh'⟩ := mem_filter.mp hx
  rcases mem_union.mp hh with ha|ha
  · obtain ⟨T,ht⟩ := hp.routes x c (mem_filter.mpr ⟨ha,hh'⟩)
    exact ⟨T,witness_mono D M T ht (Nat.le_succ _) (Nat.succ_le_succ (card_le_card hf.keep))
      hf.old (by omega)⟩
  obtain ⟨T,ht⟩ := (mem_filter.mp ha).2.2
  exact ⟨T,witness_mono D M T ht le_rfl le_rfl Subset.rfl he.ge⟩

include ho in
theorem add_step {j : P.Row} {u : Fin s.n} {b : P.Colour}
    (ht : Route D M allPairs k (F.card+1) S x) (hs : Step D S x y u i c j b)
    (hi : Exchange.free M i) (hj : (j,b) ∈ M)
    (hl : F.card+1+(if c=b then 0 else 1) ≤ F'.card+1)
    (hn : (E) ∨ b ∈ Exchange.palette (LM))
    (hm : b ∉ B' → (altered D M S b).card ≤ 4*baseDepth s+dura b) :
    b ∈ AA u := by
  refine mem_union_right _ (mem_filter.mpr ⟨(new_record D M S ht ho hs hi hj trivial
    (Nat.lt_succ_self k) hl).1,hn,change S i c j b,.next ht hs hi hj trivial
      (Nat.lt_succ_self k) hl,step_free D S hs (route_state D M S ht ho).1.toLegal,?_⟩)
  intro hb
  exact (altered_step D M S hs).trans ((Nat.add_le_add_right (hm hb) 4).trans_eq
    (Nat.add_assoc _ _ _))

end
end ListEFL.Near
end NearAdded

section NearActivateStep
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

variable (B : Finset P.Colour) (dura : P.Colour → ℕ)
local notation "A₀" => initialNames s P J H g e M
local notation "W₀" => started s P J H g e M

variable (hp : Phase s P J H g e M A F B dura k)
    (A' : Fin s.n → Finset P.Colour) (F' : Finset (Fin s.n))
    (B' : Finset P.Colour) (z : Fin s.n)
local notation "LM'" => normal s P J H g e M A'
local notation "CC" => coveredBy s P J H g e M A F
local notation "CC'" => coveredBy s P J H g e M A' F'

variable (hf : Prefixes s P J H g e M A F B F' B' k)
local notation "E" => event s P J H g e M A F F' k
local notation "AA" => added s P J H g e M A F dura F' B' k
local notation "NN" => normal s P J H g e M (AA)
local notation "outcome" => coveredBy s P J H g e M (AA) F'

include ho hp hf in
theorem added_paid (hk : 2*(1+k+(s.t+10*s.irregular)) ≤ s.loadMax) (hy : y ∈ F') :
    s.loadMax ≤ 2*(arrivals D M (NN) y).card := by
  by_cases hx : y ∈ F
  · exact (hp.paid y hx).trans (Nat.mul_le_mul_left 2 (card_le_card
      (receipt_mono s P J H g e M (LM) (NN) (keep_normal s P J H g e M A F dura F' B'))))
  have hn : F' ≠ F := fun h => hx (h ▸ hy)
  have hlt := card_lt_card (show F ⊂ F' from ⟨hf.keep,fun h => hn (Subset.antisymm h hf.keep)⟩)
  obtain ⟨T,⟨x,i,c,hr,hi,ht,hv⟩,hm⟩ := hf.launches y (mem_sdiff.mpr ⟨hy,hx⟩)
  refine activation s P J H g e M (AA) ho T hr ht hi hv hk ?_
  intro j b u hj _ hs _
  have hh := (route_state D M T hr ho).1
  have hj' := (release D M T hh.toLegal ht hv (blocked D T hh ht hv) hj).1
  refine add_step s P J H g e M A ho F T dura F' B' hr hs hi hj'
    (by split <;> omega) (Or.inl (Or.inl hn)) ?_
  intro hb
  rw [unmarked D M T (fun h => hb (hm h))]
  exact Nat.zero_le _

include ho hf in
theorem added_cover (hr : Route D M allPairs k (F.card+1) S x)
    (h : Request D M x y i c) (hv : Exchange.vacant D S x c) (hi : Exchange.free S i)
    (ha : agrees D M S y c) (hn : (E) ∨ c ∈ Exchange.palette (LM))
    (hm : c ∉ B' → (altered D M S c).card ≤ 4*baseDepth s+dura c) :
    outcome x y c := by
  have hh := route_state D M S hr ho
  have ht : Trial D S x y i c :=
    ⟨h.diff,h.edge,hi,h.listed,h.useful,hv,hh.2.2⟩
  by_cases hy : Exchange.vacant D M y c
  · exact Or.inr (Or.inl (hf.triggers y ⟨S,x,i,c,hr,h.empty,ht,agrees_vacant D M S y ha hy⟩))
  unfold Exchange.vacant at hy
  push Not at hy
  obtain ⟨j,hj,he⟩ := hy
  obtain ⟨u,hs⟩ := ordinary D S hh.1.toLegal ht ((ha j he).mp hj) he
  have hl : linked D M u y c := ⟨hs.apart.symm,j,hj,hs.old.trans (pair_comm _ _)⟩
  exact Or.inl (receipt D M hl (add_step s P J H g e M A ho F S dura F' B' hr hs
    h.empty hj (by simpa using card_le_card hf.keep) hn hm))

end
end ListEFL.Near
end NearActivateStep

section NearServing
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

variable (B : Finset P.Colour) (dura : P.Colour → ℕ)
local notation "A₀" => initialNames s P J H g e M
local notation "W₀" => started s P J H g e M

variable (hp : Phase s P J H g e M A F B dura k)
    (A' : Fin s.n → Finset P.Colour) (F' : Finset (Fin s.n))
    (B' : Finset P.Colour) (z : Fin s.n)
local notation "LM'" => normal s P J H g e M A'
local notation "CC" => coveredBy s P J H g e M A F
local notation "CC'" => coveredBy s P J H g e M A' F'

variable (hf : Prefixes s P J H g e M A F B F' B' k)
local notation "E" => event s P J H g e M A F F' k
local notation "AA" => added s P J H g e M A F dura F' B' k
local notation "NN" => normal s P J H g e M (AA)
local notation "outcome" => coveredBy s P J H g e M (AA) F'

def served (k : ℕ) (x : Fin s.n) :=
  ∃ S, initialRoute s P J H g e M F S k x ∧
    ∀ y i c, Request D M x y i c → Exchange.vacant D M x c →
      Exchange.free S i → agrees D M S y c → CC' x y c

def answered (k : ℕ) (x : Fin s.n) (c : P.Colour) :=
  ∃ S, Exchange.witness D M S k (F.card+1) (4*baseDepth s) B dura x c ∧
    ∀ y i, Request D M x y i c → Exchange.free S i → agrees D M S y c → CC' x y c

include ho hf in
theorem serve_start (hx : x ∈ Reach) :
    served s P J H g e M F (AA) F' k x := by
  by_cases hc : checkedAt s P J H g e M A F k x
  · obtain ⟨T,ht,hh⟩ := hc
    exact ⟨T,ht,fun y i c h hv hi ha => cover_mono s P J H g e M A F (AA) F'
      (keep_old s P J H g e M A F dura F' B') hf.keep (hh y i c h hv hi ha)⟩
  have hn : (E) := Or.inr fun hh => hc (mem_filter.mp (hh hx)).2
  obtain ⟨T,ht,hm⟩ := hf.sources x hx
  refine ⟨T,ht,?_⟩
  intro y i c h hv hi ha
  refine added_cover s P J H g e M A ho F T B dura F' B' hf ht.1 h (ht.2 _ h.useful hv)
    hi ha (Or.inl hn) ?_
  intro hb
  rw [unmarked D M T (fun h => hb (hm h))]
  exact Nat.zero_le _

include ho hp hf in
theorem serve_normal (hx : c ∈ LM x) :
    answered s P J H g e M F B dura (AA) F' k x c := by
  obtain ⟨T,ht⟩ := hp.routes x c hx
  exact ⟨T,ht,fun _ _ h hi ha => added_cover s P J H g e M A ho F T B dura F' B' hf
    ht.1 h ht.2.1 hi ha (Or.inr (member_palette (LM) hx))
    (fun hn => ht.2.2 fun hb => hn (hf.old hb))⟩

include ho hf in
theorem serve_all : (Reach) ⊆ processed s P J H g e M (AA) F' (k+1) := by
  intro x hx
  obtain ⟨T,⟨hr,hv⟩,hh⟩ := serve_start s P J H g e M A ho F B dura F' B' hf hx
  exact mem_filter.mpr ⟨phase_mono s P J H g e M A (keep_old s P J H g e M A F dura F' B') hx,
    T,⟨extend_limits D M T hr (Nat.le_succ _) (Nat.succ_le_succ (card_le_card hf.keep)),hv⟩,hh⟩

include ho hf in
theorem event_progress : progress s P J H g e M A F k ≤ progress s P J H g e M (AA) F' (k+1) ∧
    (progress s P J H g e M A F k < progress s P J H g e M (AA) F' (k+1) ∨
      Exchange.palette (NN) ⊆ Exchange.palette (LM)) := by
  have hh := serve_all s P J H g e M A ho F B dura F' B' hf
  have hs : processed s P J H g e M A F k ⊆ (Reach) := filter_subset _ _
  have hu := card_le_card hf.keep
  have hv := card_le_card (hs.trans hh)
  unfold progress
  refine ⟨Nat.add_le_add hu hv,?_⟩
  by_cases he : (E)
  · left
    rcases he with he|he
    · exact Nat.add_lt_add_of_lt_of_le (card_lt_card
        ⟨hf.keep,fun h => he (Subset.antisymm h hf.keep)⟩) hv
    · exact Nat.add_lt_add_of_le_of_lt hu
        (lt_of_lt_of_le (card_lt_card ⟨hs,he⟩) (card_le_card hh))
  exact Or.inr (keep_palette s P J H g e M A F dura F' B' he)

end
end ListEFL.Near
end NearServing

section NearTransition
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable (g : P.Row → P.Colour) (R : Fin s.n → Finset P.Row)

variable (hc : Coloured s P J H (shift s P J) g R)
variable (e : Fin s.n → ℕ) (he : Extras s P J g R e)

open Exchange
variable (M : Finset (P.Row × P.Colour)) (A : Fin s.n → Finset P.Colour)
    (hq : Required s P J H g R e)
    {x y : Fin s.n} {i : P.Row} {c : P.Colour}

local notation "D" => market s P J H g e
local notation "K" => mass (shortfall D M) A
local notation "Z" => saved s P J g R
local notation "B₀" => blockedSet s P J H g e M A
local notation "N₀" => trials s P J H g e M A
variable {p : Fin s.n → Fin s.n → Prop} {k a : ℕ} (ho : Optimum (market s P J H g e) M)
    (hs : Sound (market s P J H g e) M p k a A)

variable (F : Finset (Fin s.n)) (Y : Fin s.n → Finset (Fin s.n))
    {r : Fin s.n} {m : ℕ}

variable (S : Finset (P.Row × P.Colour)) (hr : Route (market s P J H g e) M p k a S x)

local notation "SP" => special s P J H g e M
local notation "LM" => normal s P J H g e M A
variable (G : Fin s.n → Finset P.Row) (hG : ∀ y, G y ⊆ P.graphStar y)
    {d : ℕ}

local notation "Reach" => Exchange.active D M A
variable (hL : s.n < (Exchange.active (market s P J H g e) M A).card + 3*s.nearGap)

variable (B : Finset P.Colour) (dura : P.Colour → ℕ)
local notation "A₀" => initialNames s P J H g e M
local notation "W₀" => started s P J H g e M

variable (hp : Phase s P J H g e M A F B dura k)
    (A' : Fin s.n → Finset P.Colour) (F' : Finset (Fin s.n))
    (B' : Finset P.Colour) (z : Fin s.n)
local notation "LM'" => normal s P J H g e M A'
local notation "CC" => coveredBy s P J H g e M A F
local notation "CC'" => coveredBy s P J H g e M A' F'

structure Transition (k : ℕ) : Prop where
  extendsNames : ∀ x, A x ⊆ A' x
  extendsFull : F ⊆ F'
  sound : Sound D M allPairs (k+1) (F'.card+1) A'
  full : F' ⊆ univ.filter (Exchange.full D M)
  paid : ∀ y ∈ F', s.loadMax ≤ 2*(arrivals D M (LM') y).card
  starts : ∀ x ∈ Reach, served s P J H g e M F A' F' k x
  names : ∀ x, ∀ c ∈ LM x, answered s P J H g e M F B dura A' F' k x c
  mono : progress s P J H g e M A F k ≤ progress s P J H g e M A' F' (k+1)
  strict : progress s P J H g e M A F k < progress s P J H g e M A' F' (k+1) ∨
      Exchange.palette (LM') ⊆ Exchange.palette (LM)
  finish : (s.test+64)*ordinaryCount s P J H g e M A ≤ s.test*ordinaryCount s P J H g e M A' →
    ∃ B' dura', Phase s P J H g e M A' F' B' dura' (k+1)

include ho hp in
theorem transition (hk : 2*(1+k+(s.t+10*s.irregular)) ≤ s.loadMax) :
    ∃ A' F', Transition s P J H g e M A F B dura A' F' k := by
  obtain ⟨U,W,hw⟩ := choose_prefixes s P J H g e M A ho F B dura hp
  let T := added s P J H g e M A F dura U W k
  have he := event_progress s P J H g e M A ho F B dura U W hw
  have hs := added_sound s P J H g e M A F B dura hp U W hw
  have hh {y} (hy : y ∈ U) := added_paid s P J H g e M A ho F B dura hp U W hw hk hy
  have ht : ∀ x, A x ⊆ T x := keep_old s P J H g e M A F dura U W
  refine ⟨T,U,ht,hw.keep,hs,hw.full,fun _ hy => hh hy,
    fun _ hx => serve_start s P J H g e M A ho F B dura U W hw hx,
    fun _ _ hc => serve_normal s P J H g e M A ho F B dura hp U W hw hc,
    he.1,he.2,?_⟩
  intro hg
  refine ⟨W,advance (normal s P J H g e M T) dura,hs,
    hp.large.trans_le (Nat.add_le_add_right (card_le_card (phase_mono s P J H g e M A ht)) _),
    fun x => (hp.includes x).trans (ht x),hp.first.trans hw.keep,hw.full,fun _ hy => hh hy,
    fun _ _ hc => added_routes s P J H g e M A F B dura hp U W hw hc,hw.bound,?_⟩
  exact energy_step (normal s P J H g e M T) dura s.test_large hp.moment hg

end
end ListEFL.Near
end NearTransition
