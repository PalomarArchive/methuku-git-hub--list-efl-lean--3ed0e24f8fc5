module

public import ListEFL.Requests
public import ListEFL.ExchangePaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section NearExchangeSizes
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

def nearGap := s.cut 0 1 (10*s.K+1)
def routeBlock := s.cut 0 1 (28*s.K)
def rankCount := s.cut 0 1 (12*s.K)
def crowded := s.cut 0 1 (140*s.K)
def loadMax := s.cut 1 1 (2*s.K)
def uniformLoss := s.cut 1 1 (6*s.K)
def stepLoss := s.cut 1 1 (10*s.K+2)
def reachDepth := 1+5*(2*s.routeBlock)

end ListEFL.Sizing.Size
end NearExchangeSizes

section NearExchangeNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem block_room : ((s.n * s.n) * s.n) ≤ ((s.routeBlock * s.nearGap) ^ 2) :=
  (((s.nU.times s.nU).times s.nU).lt ((s.lower 0 1 (28*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (10*s.K+1) (by have := s.depth; omega))).sq
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem rank_room : (s.crowded + 10) < s.rankCount :=
  (((s.upper 0 1 (140*s.K)).shift 0 1 0 (140*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 10).shift 0 1 0 (140*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 0 1 (12*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem rank_le : s.rankCount ≤ s.n :=
  ((s.upper 0 1 (12*s.K)).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem full_room : s.totalNeed < (s.crowded * s.loadMax) :=
  (s.upper 1 2 (280*s.K)).lt ((s.lower 0 1 (140*s.K) (by have := s.depth; omega)).times (s.lower 1 1 (2*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem uniform_room : (((s.t + (s.t * (((((s.sigma + s.crowded) + s.rankCount) + (2 * (1 + (5 * (2 * s.routeBlock))))) + 1) + 10))) + (2 * s.trialLoss)) + (2 * (s.t * ((2 * (1 + (5 * (2 * s.routeBlock)))) + 1)))) ≤ s.stepLoss :=
  (((((((s.tU.shift 1 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times (((((((((((s.upper 0 1 (155*s.K)).shift 0 1 0 (140*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (140*s.K)).shift 0 1 0 (140*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (12*s.K)).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 5).times ((s.num 2).times (s.upper 0 1 (28*s.K)))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 10).shift 0 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (11*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (11*s.K))).shift 1 1 0 (11*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (11*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.tU.times ((((s.num 2).times (((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 5).times ((s.num 2).times (s.upper 0 1 (28*s.K)))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))))).shift 1 1 0 (11*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (10*s.K+2) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem sum_room : (((((s.n * s.stepLoss) + (2 * s.miss)) + (2 * s.totalNeed)) + (s.sites * (s.t * s.n))) + (s.t * s.n)) ≤ (s.nearGap * (s.t * s.n)) :=
  ((((((((((s.nU.times (s.upper 1 1 (10*s.K+2))).shift 1 2 0 (10*s.K+2) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 2 (350*s.K))).shift 1 2 0 (10*s.K+2) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (10*s.K+2) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 2 (280*s.K))).shift 1 2 0 (10*s.K+2) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (10*s.K+2) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (13*s.K)).times (s.tU.times s.nU)).shift 1 2 0 (10*s.K+2) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (10*s.K+2) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times s.nU).shift 1 2 0 (10*s.K+2) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 0 1 (10*s.K+1) (by have := s.depth; omega)).times (s.tL.times s.nL))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem single_room : (10 * (((s.stepLoss + s.irregular) + s.peak) + s.loadMax)) ≤ (s.t * s.n) :=
  (((s.num 10).times (((((((s.upper 1 1 (10*s.K+2)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (7*s.K)).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (2*s.K)).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearExchangeNumbers

section NearMarket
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

def market : Data P.Row (Fin s.n) P.Colour where
  edge := P.edges
  allowed i := (J.L i).filter fun c =>
    ∀ v ∈ P.edges i, v ∉ J.X ∧ c ∉ earlier s P J H g v
  useful v := (live s P J v)ᶜ
  need := need s P J H g e
  limit := s.loadMax

local notation "D" => market s P J H g e

theorem market_accept (hi : i ∈ P.graphStar x) (hx : x ∉ J.X) (hy : far s P x i ∉ J.X)
    (hc : c ∈ J.L i) (ha : c ∉ earlier s P J H g x)
    (hb : c ∉ earlier s P J H g (far s P x i)) : c ∈ (D).allowed i := by
  refine mem_filter.mpr ⟨hc,fun y h => ?_⟩
  rw [P.edge_eq_pair (far_pair s P hi).2,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact ⟨hx,ha⟩
  · exact ⟨hy,hb⟩

theorem market_clear (h : Legal D M) (x) :
    Disjoint (colours D M x) (earlier s P J H g x) := by
  refine disjoint_left.mpr fun c hc he => ?_
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  exact ((mem_filter.mp (h.listed p hp)).2 x hx).2 he

include hq in
theorem load_bounds (h : Optimum D M) :
    M.card ≤ s.totalNeed ∧ (∀ y, degree D M y ≤ s.peak+s.loadMax) ∧
    (univ.filter (full D M)).card ≤ s.crowded := by
  refine ⟨(size_bound D M h).trans ((score_bound D M).trans hq.total),
    fun y => (degree_bound D M y h.toFeasible).trans
      (Nat.add_le_add_right (hq.peak y) _),?_⟩
  exact (Nat.lt_of_mul_lt_mul_right
    (((full_bound D M h).trans hq.total).trans_lt s.full_room)).le

def blockedSet (x : Fin s.n) :=
  priorOutside s P J H g x ∪ remains D M x A

def alternatives (x : Fin s.n) (i : P.Row) (B : Finset P.Colour) :=
  offers s P J x i \ (B ∪ earlier s P J H g (far s P x i))

def trials (x : Fin s.n) (i : P.Row) :=
  alternatives s P J H g x i (blockedSet s P J H g e M A x)

theorem trials_basic {x} (ha : c ∈ trials s P J H g e M A x i) :
    c ∈ J.L i ∧ c ∈ (D).useful x ∧ c ∉ remains D M x A ∧
      c ∉ earlier s P J H g x ∧ c ∉ earlier s P J H g (far s P x i) := by
  simp only [trials,alternatives,blockedSet,offers,priorOutside,mem_sdiff,
    mem_union,not_or] at ha
  exact ⟨ha.1.1,mem_compl.mpr ha.1.2,ha.2.1.2,fun h => ha.2.1.1 ⟨h,ha.1.2⟩,ha.2.2⟩

end
end ListEFL.Near
end NearMarket

section NearAvailable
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

include ho hs in
theorem reached_account (hx : 0 < K x) :
    x ∉ J.X ∧ K x ≤ need s P J H g e x ∧
    K x + (B₀ x).card + (live s P J x).card + spare s P x =
      J.M + bonus s P J e x := by
  obtain ⟨_,h₁,h₂⟩ := reached_bound D M x hs (fun _ => le_rfl) ho hx
  rw [Nat.sub_self,add_zero] at h₂
  have h₃ : K x ≤ need s P J H g e x := (Nat.le_add_right _ _).trans h₁
  obtain ⟨hh,he⟩ := need_eq s P J H g e (hx.trans_le h₃)
  have hd : Disjoint (priorOutside s P J H g x) (remains D M x A) := by
    exact (market_clear s P J H g e M ho.toLegal x).symm.mono
      sdiff_subset (sdiff_subset.trans inter_subset_left)
  have hf : K x + (remains D M x A).card = need s P J H g e x := le_antisymm h₁ h₂
  rw [blockedSet,card_union_of_disjoint hd]
  exact ⟨hh,h₃,by omega⟩

include hq in
theorem saved_block {x} (hx : x ∉ J.X) : Z x ⊆ B₀ x := by
  intro c hc
  have hg := saved_sub s P J H g R hq.colour x hc
  have hh := (saved_rare s P J H g R hq.colour hx hc).1
  exact mem_union_left _ (mem_sdiff.mpr ⟨hg,fun hl => hh (mem_filter.mp hl).1⟩)

theorem row_transfer (x : Fin s.n) (i : P.Row) (U : Finset P.Colour) :
    (alternatives s P J H g x i (B₀ x \ U)).card ≤
      (N₀ x i).card + (J.L i ∩ U).card := by
  refine (card_le_card ?_).trans (card_union_le (N₀ x i) (J.L i ∩ U))
  intro c hc
  simp only [trials,alternatives,offers,mem_sdiff,mem_union,mem_inter,not_or] at *
  grind

theorem transfer_bound {r u K' z l : ℕ} (hk : K'+2*z ≤ r) (hu : u ≤ l+z) :
    r*(K'-l) ≤ 2*K'*(r-u) := by
  by_cases hl : l < K'
  · have hm : r-l ≤ 2*(r-u) := by omega
    refine le_trans (b := K'*(r-l)) ?_
      ((Nat.mul_le_mul_left K' hm).trans_eq (by ring))
    rw [Nat.mul_sub,Nat.mul_sub,mul_comm K' r]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_right l (by omega)) _
  · simp [Nat.sub_eq_zero_of_le (le_of_not_gt hl)]

end
end ListEFL.Near
end NearAvailable

section NearScaled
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

theorem scale_test {r : ℕ} (h : ProtectedRows s P J H g x r)
    (U : Finset P.Colour) (W : Finset P.Row)
    (hw : W ⊆ rows s P J r x)
    (hx : 0 < K x)
    (ht : ∀ i ∈ W, K x + 2*(J.L i ∩ U).card + (B₀ x \ U).card ≤ demand s P J r x) :
    ∑ i ∈ W, (K x - (N₀ x i).card) ≤ 2*s.trialLoss*K x := by
  rcases W.eq_empty_or_nonempty with hW|⟨i,hi⟩
  · simp [hW]
  have hb := ht i hi
  let Q := demand s P J r x - (B₀ x \ U).card
  have hQ : 0 < Q := by unfold Q;omega
  let f (i : P.Row) := Q - (alternatives s P J H g x i (B₀ x \ U)).card
  have hh : ∑ i ∈ W, f i ≤ Q*s.trialLoss :=
    (sum_le_sum_of_subset hw).trans (h _ (by unfold Q at hQ; omega))
  have he (i) (hi : i ∈ W) :
      Q*(K x - (N₀ x i).card) ≤ 2*K x*f i :=
    transfer_bound (by have := ht i hi;unfold Q;omega) (row_transfer s P J H g e M A x i U)
  apply Nat.le_of_mul_le_mul_left _ hQ
  rw [mul_sum]
  refine (sum_le_sum he).trans ?_
  rw [← mul_sum]
  exact (Nat.mul_le_mul_left _ hh).trans_eq (by ring)

def sparseRows (x : Fin s.n) (U : Finset P.Colour) :=
  (P.graphStar x).filter fun i => 3*(J.L i ∩ U).card ≤ U.card

include hq in
theorem rare_total (hx : x ∉ J.X) :
    10*(∑ i ∈ P.graphStar x, (J.L i ∩ Z x).card) ≤ (Z x).card*(s.t*s.n) := by
  rw [sum_cards_by_columns _ _ (Z x) (fun _ _ => inter_subset_right),
    mul_sum,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun c hc => le_trans (Nat.mul_le_mul_left 10 (card_le_card ?_))
    (saved_rare s P J H g R hq.colour hx hc).2
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_inter.mp (mem_filter.mp hi).2).1⟩

include hq in
theorem sparse_size (hx : x ∉ J.X) :
    (P.graphStar x).card ≤ (sparseRows s P J x (Z x)).card + 3*(s.t*s.n)/10 := by
  let U := Z x
  let W := P.graphStar x \ sparseRows s P J x U
  have he : W.card + (sparseRows s P J x U).card = (P.graphStar x).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rcases Nat.eq_zero_or_pos U.card with hu|hu
  · have hw : W = ∅ := by
      simp [W,sparseRows,card_eq_zero.mp hu]
    change (P.graphStar x).card ≤ (sparseRows s P J x U).card + _
    rw [hw,card_empty] at he
    omega
  have hh : W.card*U.card ≤ 3*(∑ i ∈ P.graphStar x, (J.L i ∩ U).card) := by
    refine le_trans (b := ∑ i ∈ W, 3*(J.L i ∩ U).card) ?_ ?_
    · rw [← smul_eq_mul,← sum_const]
      refine sum_le_sum fun i hi => le_of_not_ge ?_
      exact fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    · rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset sdiff_subset)
  have hg : 10 * (∑ i ∈ P.graphStar x, (J.L i ∩ U).card) ≤ U.card*(s.t*s.n) :=
    rare_total s P J H g R e hq hx
  have hw : 10*W.card ≤ 3*(s.t*s.n) := by
    apply Nat.le_of_mul_le_mul_right _ hu
    rw [mul_assoc,mul_assoc,mul_comm (s.t*s.n)]
    omega
  change (P.graphStar x).card ≤ (sparseRows s P J x U).card + _
  omega

end
end ListEFL.Near
end NearScaled

section NearFamiliesChosen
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

def familyCost (x : Fin s.n) :=
  if x ∈ sites s e then 3*(s.t*s.n)/10 else 0

structure Enough (x : Fin s.n) (W : Finset P.Row) : Prop where
  graph : W ⊆ P.graphStar x
  large : (P.graphStar x).card ≤ W.card + familyCost s e x
  loss : (∑ i ∈ W, (K x - (N₀ x i).card)) ≤ 2*s.trialLoss*K x

include hq ho hs in
theorem choose_rows (hx : 0 < K x) :
    ∃ W, Enough s P J H g e M A x W := by
  obtain ⟨hX,hK,hb⟩ := reached_account s P J H g e M A ho hs hx
  by_cases hg : bonus s P J e x ≤ spare s P x
  · refine ⟨P.graphStar x,Subset.rfl,Nat.le_add_right _ _,?_⟩
    refine scale_test s P J H g e M A (hq.colour.original x) ∅ _ ?_ hx ?_
    · exact fun _ hi => mem_filter.mpr ⟨hi,Nat.zero_le _⟩
    intro i _
    simp only [inter_empty,card_empty,sdiff_empty,demand]
    omega
  have he : 0 < e x := by
    have := credit_limit s P J x
    unfold bonus at hg
    omega
  have hf : familyCost s e x = 3*(s.t*s.n)/10 :=
    ite_eq_left (show x ∈ sites s e from mem_filter.mpr ⟨mem_univ _,he⟩)
  rcases J.X.eq_empty_or_nonempty with hn|hn
  · obtain ⟨hu,hv⟩ := hq.extras.none hn x (mem_filter.mpr ⟨mem_univ _,he⟩)
    let r := eighth s P J
    have hm : bonus s P J e x ≤ spare s P x + r := by
      have := credit_limit s P J x
      unfold bonus
      unfold r
      omega
    have hr : 4*(s.t*s.n) ≤ 5*(rows s P J r x).card :=
      (show J.M+r ≤ (live s P J x).card ∨ _ from (mem_filter.mp hv).2).resolve_left
        (by omega)
    refine ⟨rows s P J r x,filter_subset _ _,?_,?_⟩
    · rw [hf]
      have := graph_bound P x
      omega
    · have ht : ProtectedRows s P J H g x r := hq.colour.shifted x
      refine scale_test s P J H g e M A ht ∅ _ Subset.rfl hx ?_
      intro i _
      simp only [inter_empty,card_empty,sdiff_empty,demand]
      omega
  · have hu := hq.extras.some hn x
    have hm : bonus s P J e x ≤ spare s P x + ((Z x).card+9)/10 := by
      have := credit_limit s P J x
      unfold capacity at hu
      unfold bonus at *
      omega
    refine ⟨sparseRows s P J x (Z x),filter_subset _ _,?_,?_⟩
    · rw [hf]
      exact sparse_size s P J H g R e hq hX
    · refine scale_test s P J H g e M A (hq.colour.original x) (Z x) _ ?_ hx ?_
      · exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,Nat.zero_le _⟩
      intro i hi
      have ha : 3*(J.L i ∩ Z x).card ≤ (Z x).card := (mem_filter.mp hi).2
      have ht := card_sdiff_add_card_eq_card (saved_block s P J H g R e M A hq hX)
      unfold demand
      omega

end
end ListEFL.Near
end NearFamiliesChosen

section NearExclusions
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

def permitAt (x y : Fin s.n) := y ∉ F ∧ y ∉ Y x

def skip (m : ℕ) (x : Fin s.n) :=
  J.X ∪ univ.filter (full D M) ∪ abundant D M x (m+1) ∪ F ∪ Y x

def cutRows (x : Fin s.n) (W : Finset P.Row) (U : Finset (Fin s.n)) :=
  W.filter fun i => Exchange.free M i ∧ far s P x i ∉ U

theorem cut_cost (x : Fin s.n) {W : Finset P.Row} (hw : W ⊆ P.graphStar x)
    (U : Finset (Fin s.n)) :
    W.card ≤ (cutRows s P M x W U).card + degree D M x + U.card*s.t := by
  let T := ((incident D M x).image Prod.fst)
  let G := (P.graphStar x).filter fun i => far s P x i ∈ U
  have ht : T.card ≤ degree D M x := card_image_le
  have hh : W ⊆ cutRows s P M x W U ∪ T ∪ G := by
    intro i hi
    by_cases hu : far s P x i ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨hw hi,hu⟩)
    apply mem_union_left
    by_cases hf : Exchange.free M i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,hf,hu⟩)
    unfold Exchange.free at hf
    push Not at hf
    obtain ⟨c,hc⟩ := hf
    exact mem_union_right _ (mem_image.mpr ⟨(i,c),mem_filter.mpr
      ⟨hc,(mem_star.mp (hw hi)).2⟩,rfl⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add_left ht _)) (far_count s P x U)))

theorem cut_ready (hx : x ∉ J.X) {W : Finset P.Row} (hw : W ⊆ P.graphStar x)
    (hi : i ∈ cutRows s P M x W (skip s P J H g e M F Y m x)) :
    Ready D M (permitAt s F Y) m A x (far s P x i) i (N₀ x i) := by
  obtain ⟨hi,hf,hb⟩ := mem_filter.mp hi
  simp only [skip,mem_union,mem_filter,mem_univ,true_and,not_or] at hb
  obtain ⟨hd,he⟩ := far_pair s P (hw hi)
  refine ⟨hd.symm,P.edge_eq_pair he,hf,?_,?_,?_,⟨hb.1.2,hb.2⟩,hb.1.1.1.2,hb.1.1.2⟩
  · intro c hc
    obtain ⟨hl,_,_,ha,hu⟩ := trials_basic s P J H g e M A hc
    exact market_accept s P J H g e (hw hi) hx hb.1.1.1.1 hl ha hu
  · exact fun _ hc => (trials_basic s P J H g e M A hc).2.1
  · exact fun _ hc => (trials_basic s P J H g e M A hc).2.2.1

include hq hs in
theorem skip_size (hb : Benchmark D M r s.rankCount m) (hF : F.card ≤ 10)
    (hx : 0 < K x) :
    (skip s P J H g e M F Y m x).card ≤
      s.sigma + s.crowded + s.rankCount + (2*k+1) + 10 + (Y x).card := by
  obtain ⟨S,hr⟩ := reached D M x hs (fun _ => le_rfl) hx
  have hg := (few_high D M S hr hb).le
  have hf := (load_bounds s P J H g R e M hq hb.1).2.2
  rw [add_assoc (s.sigma+s.crowded) s.rankCount]
  exact (card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add
        ((card_union_le _ _).trans (Nat.add_le_add J.small hf)) hg)) hF)) _)

end
end ListEFL.Near
end NearExclusions

section NearAllowance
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

def allowance (x : Fin s.n) :=
  s.stepLoss + min (gap P x) s.irregular + degree D M x + familyCost s e x + s.t*(Y x).card

theorem family_sum : ∑ x, familyCost s e x ≤ (sites s e).card*(s.t*s.n) := by
  unfold familyCost
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (by omega)

include hq ho in
theorem allowance_sum (hY : ∑ x, (Y x).card ≤ s.n) :
    ∑ x, allowance s P J H g e M Y x ≤ s.nearGap * (s.t*s.n) := by
  have hd := (load_bounds s P J H g R e M hq ho).1
  have hh : (∑ x, min (gap P x) s.irregular) ≤ 2*s.miss :=
    (sum_le_sum (fun x _ => min_le_left _ _)).trans
      ((gap_sum P).le.trans (Nat.mul_le_mul_left _ hq.vacantSlots))
  unfold allowance
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    card_univ,Fintype.card_fin,degree_sum D M ho.toLegal,← mul_sum]
  exact le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left hh _) (Nat.mul_le_mul_left 2 hd)) ((family_sum s e).trans
      (Nat.mul_le_mul_right _ hq.extras.small))) (Nat.mul_le_mul_left s.t hY)) s.sum_room

include hq ho in
theorem allowance_local (hY : 200*(Y x).card ≤ s.n) :
    2*allowance s P J H g e M Y x ≤ s.t*s.n := by
  have hd := (load_bounds s P J H g R e M hq ho).2.1 x
  have hh := Nat.mul_le_mul_left s.t hY
  rw [mul_left_comm] at hh
  have := s.single_room
  have hm := min_le_right (gap P x) s.irregular
  unfold allowance familyCost
  split <;> omega

theorem star_large (hx : x ∉ J.X) :
    s.t*s.n ≤ (P.graphStar x).card + s.t + min (gap P x) s.irregular := by
  rw [J.exceptional_eq] at hx
  have hg := (regular P J.L J.C hx).1
  unfold gap at hg ⊢
  have hn : 0 < s.n := s.vertices
  conv_lhs => rw [show s.n = s.n-1+1 by omega,mul_add,mul_one]
  omega

include hq hs in
theorem cut_coverage (hb : Benchmark D M r s.rankCount m) (hF : F.card ≤ 10)
    (hx : 0 < K x) (hk : k ≤ s.reachDepth) {W : Finset P.Row}
    (hw : Enough s P J H g e M A x W) :
    s.t*s.n + 2*s.trialLoss + 2*(s.t*(2*k+1)) ≤
      (cutRows s P M x W (skip s P J H g e M F Y m x)).card +
        allowance s P J H g e M Y x := by
  have hh := (reached_account s P J H g e M A hb.1 hs hx).1
  have h₁ := star_large s P J hh
  have h₂ := hw.large
  have h₃ := cut_cost s P J H g e M x hw.graph (skip s P J H g e M F Y m x)
  have h₄ := skip_size s P J H g R e M A hq hs F Y hb hF hx
  have h₅ : (skip s P J H g e M F Y m x).card*s.t ≤
      s.t*(s.sigma+s.crowded+s.rankCount+2*s.reachDepth+1+10) + s.t*(Y x).card := by
    rw [← mul_add,mul_comm _ s.t]
    exact Nat.mul_le_mul_left s.t (by omega)
  have h₆ := Nat.mul_le_mul_left s.t (show 2*k+1 ≤ 2*s.reachDepth+1 by omega)
  have h₇ := s.uniform_room
  unfold allowance
  unfold Size.reachDepth at *
  omega

include hq hs in
theorem row_supply (hb : Benchmark D M r s.rankCount m) (hF : F.card ≤ 10)
    (hY : ∀ x, 200*(Y x).card ≤ s.n) (hZ : ∑ x, (Y x).card ≤ s.n)
    (hk : k ≤ s.reachDepth) :
    Supply D M (permitAt s F Y) m k s.t s.n s.nearGap A := by
  refine ⟨allowance s P J H g e M Y,?_,
    fun x _ => allowance_local s P J H g R e M hq hb.1 Y (hY x),
    (sum_le_sum_of_subset (subset_univ _)).trans (allowance_sum s P J H g R e M hq hb.1 Y hZ)⟩
  intro x hx
  have hp : 0 < K x := (mem_filter.mp hx).2
  have hh := (reached_account s P J H g e M A hb.1 hs hp).1
  obtain ⟨W,hw⟩ := choose_rows s P J H g R e M A hq hb.1 hs hp
  let U := skip s P J H g e M F Y m x
  have ha : cutRows s P M x W U ⊆ W := filter_subset _ _
  exact ⟨cutRows s P M x W U,far s P x,N₀ x,2*s.trialLoss,
    fun y => (card_le_card (filter_subset_filter _ (ha.trans hw.graph))).trans
      (far_bound s P x y),
    fun _ hi => cut_ready s P J H g e M A F Y hh hw.graph hi,
    (sum_le_sum_of_subset ha).trans hw.loss,cut_coverage s P J H g R e M A hq hs F Y hb hF hp hk hw⟩

end
end ListEFL.Near
end NearAllowance

section NearExpansion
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

def exceptAt (x y : Fin s.n) (U : Finset (Fin s.n)) :=
  if y = x then U else ∅

def avoidRule (x : Fin s.n) (U : Finset (Fin s.n)) :=
  permitAt s F (fun y => exceptAt s x y U)

/- Choose the first receiver before imposing the additional exclusion at
one source. The uniform error bound holds for each such choice. -/
include hq in
theorem expansion (hb : Benchmark D M r s.rankCount m) (hF : F.card ≤ 10) :
    ∃ w ∉ F, ∀ x (U : Finset (Fin s.n)), w ∉ U → 200*U.card ≤ s.n →
      ∃ A, Sound D M (avoidRule s F x U) s.reachDepth 0 A ∧
        s.n < (Exchange.active D M A).card + 3*s.nearGap := by
  have hf := (load_bounds s P J H g R e M hq hb.1).2.2
  obtain ⟨w,hw,hl,B,hs,hc⟩ := seed D M m hb F
    ((Nat.add_le_add hf hF).trans_lt s.rank_room)
  refine ⟨w,hw,?_⟩
  intro x U hu hn
  let Y := fun y => exceptAt s x y U
  let q := permitAt s F Y
  have hp : q r w := by
    refine ⟨hw,?_⟩
    simp only [Y,exceptAt]
    split <;> simp [hu]
  have hy (y) : 200*(Y y).card ≤ s.n := by
    unfold Y exceptAt
    split
    · exact hn
    · simp
  have hz : ∑ y, (Y y).card ≤ s.n := by
    rw [sum_eq_single x]
    · simp [Y,exceptAt];omega
    · intro y _ hd
      simp [Y,exceptAt,hd]
    · simp
  refine ⟨levels D M q (Exchange.pool D M m B) s.reachDepth, levels_sound D M _ _ _,?_⟩
  have hn' := s.large_n
  exact first_expansion D M hb hl hp hs hc (by omega) s.mul (Fintype.card_fin _) s.block_room
    (fun j _ hj => row_supply s P J H g R e M _ hq (levels_sound D M _ _ j)
      F Y hb hF hy hz hj.le)

include hq in
theorem initial_expansion (hb : Benchmark D M r s.rankCount m) :
    ∃ A, Sound D M (fun _ _ => True) s.reachDepth 0 A ∧
      s.n < (Exchange.active D M A).card + 3*s.nearGap := by
  obtain ⟨_,_,h⟩ := expansion s P J H g R e M hq ∅ hb (by simp)
  obtain ⟨A,ha,hc⟩ := h r ∅ (by simp) (by simp)
  exact ⟨A,fun x c h => record_mono D M x (ha x c h)
    (fun _ _ _ => trivial) le_rfl le_rfl,hc⟩

theorem dichotomy :
    (∃ M, Optimum D M ∧ ∀ x, need s P J H g e x ≤ Exchange.count D M x) ∨
    ∃ M r m, Benchmark D M r s.rankCount m := by
  obtain ⟨M,h⟩ := optimum D
  by_cases he : ∀ x, need s P J H g e x ≤ Exchange.count D M x
  · exact Or.inl ⟨M,h,he⟩
  push Not at he
  obtain ⟨x,hx⟩ := he
  have := s.rank_room
  exact Or.inr (benchmark D M h (v := x) hx (by omega) (by rw [Fintype.card_fin];exact s.rank_le))

end
end ListEFL.Near
end NearExpansion

section NearSpecialSizes
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

def touchError := s.cut 1 1 (1*s.K)
def gain := s.cut 1 1 7
def pairGap := s.cut 0 1 6

end ListEFL.Sizing.Size
end NearSpecialSizes

section NearSpecialNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem visit_error : ((s.peak + s.loadMax) + ((((s.sigma + ((s.support + s.cutoff) + s.sigma)) + s.crowded) + (2 * s.crowded)) * s.t)) ≤ s.touchError :=
  ((((((s.upper 1 1 (7*s.K)).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (2*s.K)).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((((((((s.upper 0 1 (155*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((((s.upper 0 1 (101*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (100*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (140*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 0 1 (140*s.K))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).times s.tU).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (1*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem rare_degree : (4 * (((s.t * s.sample) + s.touchError) + s.cap)) ≤ (s.t * s.n) :=
  (((s.num 4).times (((((s.tU.times (s.upper 0 1 2)).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (1*s.K)).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 4).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem cap_small : (10 * s.cap) < (s.t * s.n) :=
  ((s.num 10).times (s.upper 1 1 4)).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem special_room : (200 * ((((s.cap + s.peak) + s.loadMax) + ((((s.sigma + ((s.support + s.cutoff) + s.sigma)) + s.sample) + 20) * s.t)) + (1 * s.t))) ≤ (s.t * s.n) :=
  (((s.num 200).times (((((((((s.upper 1 1 4).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (7*s.K)).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (2*s.K)).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((((((((s.upper 0 1 (155*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((((s.upper 0 1 (101*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (100*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 2).shift 0 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 20).shift 0 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).times s.tU).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 1).times s.tU).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem reserved_room : (1000 * ((3 * s.nearGap) + 1)) ≤ s.n :=
  (((s.num 1000).times ((((s.num 3).times (s.upper 0 1 (10*s.K+1))).shift 0 1 0 (10*s.K+1) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 0 1 0 (10*s.K+1) (by decide) (by decide) (by have := s.depth; omega)))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem reserve_positive : 0 < s.n :=
  (s.num 0).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem gain_room : (100 * ((s.touchError + s.gain) + s.t)) ≤ (s.t * s.pairGap) :=
  (((s.num 100).times (((((s.upper 1 1 (1*s.K)).shift 1 1 0 7 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 7).shift 1 1 0 7 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 7 (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 7 (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times (s.lower 0 1 6 (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem gap_rare : (100 * s.pairGap) ≤ s.sample :=
  (((s.num 100).times (s.upper 0 1 6)).lt (s.lower 0 1 2 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pair_room : ((100 * s.t) * s.pairGap) ≤ s.cap :=
  ((((s.num 100).times s.tU).times (s.upper 0 1 6)).lt (s.lower 1 1 4 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem palette_room : ((100 * s.n) * s.cap) ≤ s.popularGap :=
  ((((s.num 100).times s.nU).times (s.upper 1 1 4)).lt (s.lower 1 2 1 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearSpecialNumbers

section NearTrialRows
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

def forbidden (c : P.Colour) :=
  J.X ∪ names P J.X (initial s P J H) g c ∪ users D M c

def listing (x : Fin s.n) (c : P.Colour) :=
  (P.graphStar x).filter fun i => c ∈ J.L i

def openRows (x : Fin s.n) (c : P.Colour) (T : Finset (Fin s.n)) :=
  cutRows s P M x (listing s P J x c) (forbidden s P J H g e M c ∪ T)

include hq in
theorem open_bound (x : Fin s.n) (c : P.Colour) (T : Finset (Fin s.n)) :
    visits P J.L x c ≤ (openRows s P J H g e M x c T).card + degree D M x +
      (s.sigma+(s.support+s.cutoff+s.sigma)+(users D M c).card+T.card)*s.t := by
  have ht := (support s P J H _ g hq.colour.placed c).trans (Nat.add_le_add_left J.small _)
  refine (cut_cost s P J H g e M x (W := listing s P J x c) (filter_subset _ _)
    (forbidden s P J H g e M c ∪ T)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add J.small ht)) _)) _)

theorem open_row (hx : x ∉ J.X) (hc : c ∉ earlier s P J H g x)
    (hi : i ∈ openRows s P J H g e M x c F) :
    let y := far s P x i
    x ≠ y ∧ P.edges i = {x,y} ∧ Exchange.free M i ∧ c ∈ (D).allowed i ∧
      Exchange.vacant D M y c ∧ y ∉ F := by
  obtain ⟨hi,hf,hh⟩ := mem_filter.mp hi
  obtain ⟨hi,hl⟩ := mem_filter.mp hi
  obtain ⟨hn,he⟩ := far_pair s P hi
  simp only [forbidden,mem_union,not_or] at hh
  have hb : c ∉ earlier s P J H g (far s P x i) := fun ha =>
    hh.1.1.2 (mem_filter.mpr ⟨mem_compl.mpr hh.1.1.1,ha⟩)
  refine ⟨hn.symm,P.edge_eq_pair he,hf,market_accept s P J H g e hi hx hh.1.1.1 hl hc hb,?_,hh.2⟩
  by_contra hv
  exact hh.1.2 (mem_filter.mpr ⟨mem_univ _,(colour_iff D M _).mpr hv⟩)

theorem external_useful (hc : c ∉ J.C) (x) : c ∈ (D).useful x :=
  mem_compl.mpr fun ht => hc (mem_filter.mp ht).1

include ho in
theorem no_open (hx : Exchange.count D M x < need s P J H g e x) (hb : c ∈ (D).useful x)
    (hc : c ∉ earlier s P J H g x) (hv : Exchange.vacant D M x c) :
    openRows s P J H g e M x c (univ.filter (full D M)) = ∅ := by
  have hX := (need_eq s P J H g e ((Nat.zero_le _).trans_lt hx)).1
  refine eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨hd,he,hf,hl,ha,hn⟩ := open_row s P J H g e M _ hX hc hi
  exact hn (mem_filter.mpr ⟨mem_univ _,blocked D M ho
    ⟨hd,he,hf,hl,hb,hv,hx⟩ ha⟩)

end
end ListEFL.Near
end NearTrialRows

section NearRecorded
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

include hq ho in
theorem record_visits (hc : record D M p k a x c) (ha : a ≤ s.crowded) :
    visits P J.L x c ≤ s.t*(users D M c).card + s.touchError := by
  obtain ⟨hb,T,ht,hv⟩ := hc
  obtain ⟨hu,hh⟩ := mem_inter.mp hb
  have he := disjoint_left.mp (market_clear s P J H g e M ho.toLegal x) hu
  obtain ⟨hT,_,hx⟩ := route_state D M T ht ho
  obtain ⟨_,hg,hf⟩ := load_bounds s P J H g R e T hq hT
  have hi := open_bound s P J H g R e T hq x c (univ.filter (full D T))
  rw [no_open s P J H g e T hT hx hh he hv,card_empty,zero_add] at hi
  have ht' := (support_growth D M T ht ho c).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left 2 ha) _)
  refine hi.trans ((Nat.add_le_add (hg x) (Nat.mul_le_mul_right s.t
    (Nat.add_le_add (Nat.add_le_add_left ht' _) hf))).trans ?_)
  refine le_trans ?_ (Nat.add_le_add_left s.visit_error _)
  exact le_of_eq (by ring)

def rareName (c : P.Colour) := (users D M c).card ≤ s.sample

def heavyAt (x : Fin s.n) (c : P.Colour) := s.t*s.n < visits P J.L x c + s.cap

def special (x : Fin s.n) (c : P.Colour) :=
  c ∉ J.C ∧ rareName s P J H g e M c ∧
    ∃ y, linked D M x y c ∧ heavyAt s P J y c

include ho in
theorem link_valid (hl : linked D M x y c) :
    x ∉ J.X ∧ c ∉ earlier s P J H g x ∧ c ∈ colours D M x := by
  obtain ⟨_,i,hi,he⟩ := hl
  have hx : x ∈ P.edges i := by rw [show P.edges i = _ from he];simp
  exact ⟨((mem_filter.mp (ho.listed _ hi)).2 x hx).1,
    ((mem_filter.mp (ho.listed _ hi)).2 x hx).2,mem_image.mpr
      ⟨(i,c),mem_filter.mpr ⟨hi,hx⟩,rfl⟩⟩

include ho hq in
theorem rare_short (hc : record D M p k a x c)
    (ha : a ≤ s.crowded) (hu : rareName s P J H g e M c) :
    4*(visits P J.L x c + s.cap) ≤ s.t*s.n := by
  have hi := record_visits s P J H g R e M hq ho hc ha
  exact (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
    (hi.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hu) _)) _)).trans s.rare_degree

include ho hq in
theorem reverse_regular (hc : record D M p k a x c)
    (ha : a ≤ s.crowded) (hl : linked D M x y c) :
    ¬special s P J H g e M y c := by
  rintro ⟨_,hu,z,hz,hh⟩
  have he := link_unique D M ho.toLegal (link_flip D M hl) hz
  subst z
  have := rare_short s P J H g R e M hq ho hc ha hu
  unfold heavyAt at hh
  omega

end
end ListEFL.Near
end NearRecorded

section NearChoiceSet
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

def goodSites (y : Fin s.n) (c : P.Colour) :=
  (openRows s P J H g e M y c F).image (far s P y)

include ho hq in
theorem good_many (hF : F.card ≤ 20) (hh : heavyAt s P J y c)
    (hu : rareName s P J H g e M c) :
    s.n < 200*(goodSites s P J H g e M F y c).card + 2 := by
  have hl := open_bound s P J H g R e M hq y c F
  have hd := (load_bounds s P J H g R e M hq ho).2.1 y
  have hm := Nat.mul_le_mul_right s.t
    (Nat.add_le_add (Nat.add_le_add_left hu (s.sigma+(s.support+s.cutoff+s.sigma))) hF)
  let T := goodSites s P J H g e M F y c
  have ht : (openRows s P J H g e M y c F).card ≤ T.card*s.t := by
    refine (card_le_card ?_).trans (far_count s P y T)
    exact fun i hi => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp hi).1).1,mem_image_of_mem _ hi⟩
  have he := s.special_room
  have hp := s.mul
  unfold heavyAt at hh
  apply Nat.lt_of_mul_lt_mul_right (a := s.t)
  change s.n*s.t < (200*T.card+2)*s.t
  rw [mul_comm s.n,add_mul,mul_assoc]
  omega

include ho hq in
theorem reserve_sites (hF : F.card ≤ 20) (hh : heavyAt s P J y c)
    (hu : rareName s P J H g e M c) :
    ∃ U ⊆ goodSites s P J H g e M F y c, U.card = 3*s.nearGap ∧
      200*U.card ≤ s.n ∧ Disjoint U F := by
  have h₁ := good_many s P J H g R e M hq ho F hF hh hu
  have h₂ := s.reserved_room
  obtain ⟨U,hs,hc⟩ := exists_subset_card_eq
    (show 3*s.nearGap ≤ (goodSites s P J H g e M F y c).card by omega)
  refine ⟨U,hs,hc,by omega,disjoint_left.mpr ?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hz)
  exact fun hf => (mem_filter.mp hi).2.2 (mem_union_right _ hf)

theorem some_active {U W : Finset (Fin s.n)}
    (hu : U.card = 3*s.nearGap) (hw : s.n < W.card + 3*s.nearGap) :
    ∃ y ∈ U, y ∈ W := by
  by_contra! hn
  have hd : Disjoint W U := disjoint_left.mpr fun y hy hh => hn y hh hy
  have hh := card_le_univ (W ∪ U)
  rw [Fintype.card_fin,card_union_of_disjoint hd,hu] at hh
  omega

end
end ListEFL.Near
end NearChoiceSet

section ExchangeApproach
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

def prohibit (F : Finset V) (x w _a b : V) := b ∉ F ∧ b ≠ x ∧ b ≠ w

/-- Reach v by deleting its original assignment with w. Both endpoints
and all of F have been avoided as receivers up to this last step. -/
def Approach (F : Finset V) (k : ℕ) (v w : V) (c : C) :=
  ∃ S y i j, Route D M (prohibit F v w) k 0 S y ∧ y ∉ F ∧
    Step D S y w v i c j c ∧ free M i ∧ (j,c) ∈ M

def accessible (k : ℕ) (v w : V) (c : C) :=
  ∀ F : Finset V, F.card ≤ 4 → Approach D M F k v w c

def allPairs (_ _ : V) : Prop := True

variable {F : Finset V} {k : ℕ} [Fintype V]

theorem approach_record (h : Optimum D M) (ha : Approach D M F k v w c) :
    record D M allPairs (k+1) 0 v c := by
  obtain ⟨S,y,i,j,hr,_,hs,hi,hj⟩ := ha
  exact new_record D M S (permit D M S hr (Q := allPairs) (fun _ _ _ => trivial)) h
    hs hi hj trivial (Nat.lt_succ_self k) (by simp)

theorem access_record (h : Optimum D M) (ha : accessible D M k v w c) :
    record D M allPairs (k+1) 0 v c :=
  approach_record D M h (ha ∅ (by simp))

omit [Fintype V] in
theorem approach_build {P : V → V → Prop} (hr : Route D M P k 0 S u)
    (hp : ∀ a b, P a b → prohibit F v w a b) (hu : u ∉ F)
    (ht : Trial D S u w i c) (hi : free M i) (hl : linked D M v w c) :
    Approach D M F k v w c := by
  obtain ⟨hv,j,hj,he⟩ := hl
  have hs := permit D M S hr hp
  have hk := keep_old D M S hs hj (by
    intro a b hb
    simp only [he,mem_insert,mem_singleton,not_or]
    exact hb.2)
  exact ⟨S,u,i,j,hs,hu,⟨ht,hk,he.trans (pair_comm _ _),hv.symm,
    fun h => ht.absent j hk (by simp [he,h]),Or.inl rfl⟩,hi,hj⟩

end
end ListEFL.Exchange
end ExchangeApproach

section NearSpecialRoute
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

include hq in
theorem special_access (hb : Benchmark D M r s.rankCount m)
    (hc : c ∉ J.C) (hu : rareName s P J H g e M c)
    (hl : linked D M x y c) (hh : heavyAt s P J y c) :
    accessible D M s.reachDepth x y c := by
  intro F hF
  let G := insert x (insert y F)
  have hg : G.card ≤ 10 := by
    have := card_insert_le y F
    have := card_insert_le x (insert y F)
    unfold G
    omega
  obtain ⟨w,_,hw⟩ := expansion s P J H g R e M hq G hb hg
  let T := insert w G
  have ht : T.card ≤ 20 := by
    have := card_insert_le w G
    unfold T
    omega
  obtain ⟨U,hs,h₁,h₂,h₃⟩ := reserve_sites s P J H g R e M hq hb.1 T ht hh hu
  obtain ⟨A,ha,hA⟩ := hw y U (fun h => disjoint_left.mp h₃ h (mem_insert_self _ _)) h₂
  obtain ⟨u,hU,hp⟩ := some_active s h₁ hA
  obtain ⟨S,hr⟩ := reached D M u ha (fun _ => le_rfl) (mem_filter.mp hp).2
  obtain ⟨_,S',hs',hv⟩ := first_visit D M S hr hb.1
  have hq' := permit D M S' hs' (Q := avoidRule s G y U) (fun _ _ h => h.1)
  obtain ⟨i,hi,he⟩ := mem_image.mp (hs hU)
  have hy := link_valid s P J H g e M hb.1 (link_flip D M hl)
  have ht' := open_row s P J H g e M T hy.1 hy.2.1 hi
  dsimp only at ht'
  rw [he] at ht'
  obtain ⟨h₄,h₅,h₆,h₇,h₈,h₉⟩ := ht'
  have hx : ∀ a b, avoidRule s G y U a b → prohibit F x y a b := by
    intro a b h
    have hn := h.1
    simp only [G,mem_insert,not_or] at hn
    exact ⟨hn.2.2,hn.1,hn.2.1⟩
  have hfr := keep_pair D M S' hq' h₆ h₄ h₅
    (fun h => h.2 (by simp [exceptAt,hU])) (fun h => h.1 (by simp [G]))
  have hc' := external_useful s P J H g e hc u
  have hs₁ := (route_state D M S' hq' hb.1).2.2
  have hf : u ∉ F := fun h => h₉ (by simp [T,G,h])
  exact approach_build D M S' hq' hx hf
    ⟨h₄.symm,h₅.trans (pair_comm _ _),hfr,h₇,hc',hv _ hc' h₈,hs₁⟩ h₆ hl

include hq in
theorem special_record (hb : Benchmark D M r s.rankCount m)
    (ht : special s P J H g e M x c) :
    record D M allPairs (s.reachDepth+1) 0 x c := by
  obtain ⟨hc,hu,y,hl,hh⟩ := ht
  exact access_record D M hb.1 (special_access s P J H g R e M hq hb hc hu hl hh)

include hq in
theorem special_reverse (hb : Benchmark D M r s.rankCount m)
    (ht : special s P J H g e M x c) (hl : linked D M x y c) :
    ¬special s P J H g e M y c :=
  reverse_regular s P J H g R e M hq hb.1
    (special_record s P J H g R e M hq hb ht) (Nat.zero_le _) hl

end
end ListEFL.Near
end NearSpecialRoute
