module

public import ListEFL.ExchangeIteration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section NearTermination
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

variable (hg : Selected s P M G (Exchange.active (market s P J H g e) M A))
    (ht : Transition s P J H g e M A F B dura A' F' k)
    (hb : Benchmark (market s P J H g e) M r s.rankCount m)

local notation "Q₀" => reserveMass s P J H g (Reach)
local notation "L₀" => ordinaryCount s P J H g e M A
local notation "L₁" => ordinaryCount s P J H g e M A'
local notation "Δ₀" => (∑ y, shortfall D M y)
local notation "goalAt" => quotaAt s P J H g e M A

variable {L j b l q : ℕ}
local notation "V₀" => viable s P J H g e M

include hq hb in
theorem stages_left (h : V₀ k L j b) (he : s.n^12 < s.t) (hl : s.n^15 ≤ L)
    (hk : k+q*(2*(2*s.routeBlock)) ≤ s.n^2) : j+q ≤ 2*s.n := by
  induction q generalizing k L j b with
  | zero => exact (viable_bound s P J H g R e M hq hb h).1
  | succ q ih =>
    rw [Nat.succ_mul] at hk
    obtain ⟨u,y,c,hy,hj,hd,hu,hg⟩ := block_path s P J H g R e M hq hb (q := 2) h
      fun i hi v hv => Or.inr ⟨by omega,he,(hl.trans hv)⟩
    have hm : j < y := by
      rcases hd with hd|hd
      · exact hd
      have hn := s.vertices_ge
      have hs : 0 < L := lt_of_lt_of_le (by have := s.vertices;positivity) hl
      have ht : s.n < s.n^2 := by nlinarith
      have h₁ := (viable_bound s P J H g R e M hq hb h).2.1
      have h₂ := (viable_bound s P J H g R e M hq hb hy).2.2.1
      exact False.elim ((Nat.mul_lt_mul_of_pos_right ht hs).not_ge
        (hg.trans (h₂.trans (Nat.mul_le_mul_left _ (hd.trans h₁)))))
    have hh := ih hy (hl.trans hu) (by omega)
    omega

theorem duration_limit :
    baseDepth s+1+15*(2*s.routeBlock)+(2*s.n+1)*(2*(2*s.routeBlock)) ≤ s.n^2 := by
  have hm : 1000*(baseDepth s+50*s.routeBlock) ≤ s.n := s.steps_room
  have hs := s.step_positive
  have hl := Nat.mul_le_mul_left s.n (show 8*s.routeBlock+1 ≤ s.n by omega)
  linarith only [hm,hs,hl,Nat.zero_le (baseDepth s)]

theorem large_factor {u : ℕ} (hh : s.n^15 ≤ u) (hc : u ≤ s.n*(s.t*s.n)) :
    s.n^12 < s.t := by
  by_contra! he
  have hn := s.vertices_ge
  have hp : s.n^14 < s.n^15 :=
    Nat.pow_lt_pow_right (by omega) (by decide)
  refine hp.not_ge ((hh.trans hc).trans ?_)
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he)).trans_eq (by ring)

include hq hb in
theorem no_deficit : False := by
  have h : V₀ (baseDepth s) (ordinaryCount s P J H g e M (A₀))
      (progress s P J H g e M (A₀) (W₀) (baseDepth s))
      (Exchange.palette (normal s P J H g e M (A₀))).card :=
    ⟨_,_,_,_,phase_start s P J H g R e M hq hb,rfl,rfl,rfl⟩
  obtain ⟨L,j,b,hs,hl,_⟩ := viable_step s P J H g R e M hq hb h (Or.inl (Nat.le_add_right _ _))
  obtain ⟨u,y,c,hy,_,_,_,hg⟩ := block_path s P J H g R e M hq hb (q := 15) hs
    fun i hi v hv => Or.inl (by have := s.step_positive;omega)
  have hh : s.n^15 ≤ u := by
    have hm := Nat.mul_le_mul_left (s.n^15) (show 1 ≤ L by omega)
    rw [mul_one] at hm
    exact hm.trans hg
  have ht := large_factor s hh (viable_bound s P J H g R e M hq hb hy).2.2.2
  have := stages_left s P J H g R e M hq hb hy ht hh (duration_limit s)
  omega

include hq in
theorem fill_requests :
    ∃ M, Optimum D M ∧ ∀ x, need s P J H g e x ≤ Exchange.count D M x := by
  rcases dichotomy s P J H g e with h|⟨T,v,b,hb⟩
  · exact h
  exact False.elim (no_deficit s P J H g R e T hq hb)

end
end ListEFL.Near
end NearTermination

section NearFinishSize
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

def basis := s.B^1

end ListEFL.Sizing.Size
end NearFinishSize

section NearFinishNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem gap_budget : ((s.irregular + (s.deviation + s.del0)) * (s.t * s.n)) ≤ (s.supply ^ 2) :=
  (((((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((s.upper 1 1 (300*s.K)).shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 (300*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).times (s.tU.times s.nU)).lt (s.lower 1 1 5 (by have := s.depth; omega)).sq
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem supply_positive : 1 ≤ s.supply :=
  ((s.num 1).lt (s.lower 1 1 5 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem clean_room : (10 * (((((((s.irregular + (s.sigma * s.t)) + s.peak) + s.loadMax) + s.supply) + s.deviation) + s.del0) + s.t)) ≤ s.cap :=
  (((s.num 10).times (((((((((((((((s.upper 1 1 (8*s.K)).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (7*s.K)).shift 1 1 0 (7*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (2*s.K)).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 5).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (300*s.K)).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 4 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem cap_scaled : (10000 * s.cap) ≤ (s.t * s.n) :=
  (((s.num 10000).times (s.upper 1 1 4)).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem cap_tiny : ((10 * s.basis) * s.cap) ≤ (s.t * s.n) :=
  ((((s.num 10).times (s.powerU 1)).times (s.upper 1 1 4)).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem clean_del : (2 * s.del0) ≤ s.t :=
  (((s.num 2).times (s.upper 1 0 (110*s.K))).lt s.tL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem clean_vertices : (2 * s.sigma) ≤ s.n :=
  (((s.num 2).times (s.upper 0 1 (155*s.K))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem clean_order : (8 * s.basis) ≤ s.n :=
  (((s.num 8).times (s.powerU 1)).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem clean_support : ((20 * s.basis) * ((s.support + s.cutoff) + s.sigma)) ≤ s.n :=
  ((((s.num 20).times (s.powerU 1)).times (((((s.upper 0 1 (101*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (100*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearFinishNumbers

section NearMargins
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

def rowRoom (ρ : ℕ) := N / (4*ρ)
def colRoom (ρ : ℕ) := s.n / (4*ρ)

structure Precision (ρ : ℕ) : Prop where
  pos : 0 < ρ
  base : 1000*ρ^2 ≤ s.B

variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ

theorem pop_limit : s.B*s.popularGap ≤ s.n*N := by
  have h := Nat.mul_div_le (s.vol 1 2 0) (s.B^1)
  simpa [Sizing.Size.popularGap,Sizing.Size.cut,Sizing.Size.vol,pow_two,mul_left_comm,
    mul_comm,mul_assoc] using h

theorem total_vertices : (U).card + J.X.card = s.n := by
  rw [add_comm,card_add_card_compl,Fintype.card_fin]

theorem many_vertices : s.n ≤ 2*(U).card := by
  have := total_vertices s P J
  have := J.small
  have := s.clean_vertices
  omega

include hr in
theorem factor_lower : 1000*ρ ≤ s.B := by
  have := hr.pos
  nlinarith [hr.base]

include hr in
theorem finish_large : ρ ≤ (U).card := by
  have hh := s.clean_order
  rw [Sizing.Size.basis,pow_one] at hh
  have := factor_lower s hr
  have := many_vertices s P J
  omega

include hr in
theorem finish_windows :
    (wr)*ρ ≤ s.t*(U).card ∧ ρ*(ur) ≤ (U).card ∧ ρ*(ρ*s.cap) ≤ s.t*(U).card ∧
    s.cap ≤ wr := by
  have h₁ := Nat.mul_div_le (N) (4*ρ)
  have h₂ := Nat.mul_div_le s.n (4*ρ)
  have h₃ := s.cap_tiny
  rw [Sizing.Size.basis,pow_one] at h₃
  have h₄ := many_vertices s P J
  have h₅ := Nat.mul_le_mul_left s.t h₄
  have h₆ := Nat.mul_le_mul_right s.cap hr.base
  have h₇ := Nat.mul_le_mul_right s.cap (factor_lower s hr)
  unfold rowRoom colRoom
  refine ⟨?_,?_,?_,(Nat.le_div_iff_mul_le (by have := hr.pos;positivity)).mpr ?_⟩
  · linarith only [h₁,h₅,Nat.zero_le (s.t*s.n)]
  · linarith only [h₂,h₄,Nat.zero_le s.n]
  · linarith only [h₃,h₅,h₆,Nat.zero_le (s.t*s.n)]
  · linarith only [h₃,h₇,Nat.zero_le (s.t*s.n)]

include hr in
theorem window_lower : s.n ≤ 8*ρ*(ur) := by
  have hh := s.clean_order
  rw [Sizing.Size.basis,pow_one] at hh
  have := factor_lower s hr
  have he : s.n < (ur + 1)*(4*ρ) :=
    (Nat.div_lt_iff_lt_mul (by have := hr.pos;positivity)).mp (Nat.lt_succ_self _)
  linarith

include hr in
theorem window_product : 2*s.popularGap ≤ (wr+1)*(ur) := by
  have hp := hr.pos
  have h₁ : N ≤ (wr+1)*(4*ρ) :=
    ((Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)).le
  have h₂ := Nat.mul_le_mul (window_lower s hr) h₁
  apply Nat.le_of_mul_le_mul_left _ (show 0 < ρ^2 by positivity)
  linarith only [h₂,Nat.mul_le_mul_right s.popularGap hr.base,pop_limit s,
    Nat.zero_le (ρ^2*s.popularGap)]

end
end ListEFL.Near
end NearMargins

section NearRemainder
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

def assigned := M.image Prod.fst

def pending := (G₀) \ assigned s P M
def difficult (k : ℕ) :=
  (pending s P J M).filter fun i => k < (J.C \ J.L i).card
def lastRows (k : ℕ) := pending s P J M \ difficult s P J M k

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k

theorem regular_star (hx : x ∉ J.X) :
    Earlier.gap P x ≤ s.irregular ∧ outside P J.L J.C x ≤ s.irregular*N := by
  rw [J.exceptional_eq] at hx
  exact regular P J.L J.C hx

theorem finish_missed (hx : x ∉ J.X) : missed P J.L J.C x ≤ s.supply^2 := by
  have h := missed_limit P J.L J.C J.W J.palette J.retired J.length x
  refine h.trans ((Nat.add_le_add (regular_star s P J hx).2
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left J.few _))).trans ?_)
  rw [mul_comm (N),← add_mul]
  exact s.gap_budget

include ho in
theorem assigned_sub : (AM) ⊆ (G₀) := by
  intro i hi
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ho.pair p hp⟩,
    disjoint_left.mpr fun x hx => ((mem_filter.mp (ho.listed p hp)).2 _ hx).1⟩

include ho in
theorem assigned_star (x : Fin s.n) :
    (star P.edges (AM) x).card = Exchange.degree D M x := by
  have he : star P.edges (AM) x = (Exchange.incident D M x).image Prod.fst := by
    ext i
    constructor
    · intro h
      obtain ⟨hi,hx⟩ := mem_star.mp h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩,rfl⟩
    · intro h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨hp,hx⟩ := mem_filter.mp hp
      exact mem_star.mpr ⟨mem_image.mpr ⟨p,hp,rfl⟩,hx⟩
  rw [he,card_image_of_injOn]
  · rfl
  · exact fun p hp q hq => ho.row p (mem_filter.mp hp).1 q (mem_filter.mp hq).1

theorem graph_sub {T : Finset P.Row} (h : T ⊆ G₀) (x) :
    star P.edges T x ⊆ P.graphStar x :=
  fun _ hi => mem_star.mpr ⟨(mem_filter.mp (h (mem_star.mp hi).1)).1,(mem_star.mp hi).2⟩

theorem difficult_sub : (bad) ⊆ (G₀) := (filter_subset _ _).trans sdiff_subset

theorem last_sub : (last) ⊆ (G₀) := sdiff_subset.trans sdiff_subset

include hk in
theorem difficult_bound (hx : x ∉ J.X) : (star P.edges (bad) x).card ≤ s.supply := by
  have he (i) (hi : i ∈ star P.edges (bad) x) : s.supply ≤ (J.C \ J.L i).card := by
    have := (mem_filter.mp (mem_star.mp hi).1).2
    have := s.clean_room
    omega
  have hh := sum_le_sum he
  rw [sum_const,smul_eq_mul] at hh
  apply Nat.le_of_mul_le_mul_right _ s.supply_positive
  refine hh.trans ((sum_le_sum_of_subset (graph_sub s P J (difficult_sub s P J M) x)).trans ?_)
  rw [← sq]
  exact finish_missed s P J hx

end
end ListEFL.Near
end NearRemainder

section NearFinishDegree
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ

theorem point_small (hx : x ∉ J.X) : (old x).card ≤ s.irregular+s.sigma*s.t := by
  refine (pointwise s P J H g x hx).trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ J.small))
  have := (scarcity P x).1
  have := (regular_star s P J hx).1
  omega

include hq ho in
theorem assigned_small (x) : (star P.edges (AM) x).card ≤ s.peak+s.loadMax := by
  rw [assigned_star s P J H g e M ho]
  exact (load_bounds s P J H g R e M hq ho).2.1 _

theorem graph_tail (hx : x ∉ J.X) :
    (P.graphStar x).card ≤ (star P.edges (G₀) x).card + s.sigma*s.t := by
  refine le_trans (b := (star P.edges (G₀) x ∪
      (P.graphStar x).filter fun i => far s P x i ∈ J.X).card)
    (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left
      ((far_count s P x J.X).trans (Nat.mul_le_mul_right _ J.small)) _))
  intro i hi
  by_cases hy : far s P x i ∈ J.X
  · exact mem_union_right _ (mem_filter.mpr ⟨hi,hy⟩)
  obtain ⟨hi',hz⟩ := mem_star.mp hi
  refine mem_union_left _ (mem_star.mpr ⟨mem_filter.mpr ⟨hi',?_⟩,hz⟩)
  rw [P.edge_eq_pair (far_pair s P hi).2]
  simp [hx,hy]

theorem last_cover (x) :
    (star P.edges (G₀) x).card ≤
      (Lstar x).card + (star P.edges (bad) x).card + (star P.edges (AM) x).card := by
  refine le_trans (b := ((Lstar x ∪ star P.edges (bad) x) ∪ star P.edges (AM) x).card)
    (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  intro i hi
  obtain ⟨hi,hx⟩ := mem_star.mp hi
  by_cases hm : i ∈ AM
  · exact mem_union_right _ (mem_star.mpr ⟨hm,hx⟩)
  by_cases hb : i ∈ bad
  · exact mem_union_left _ (mem_union_right _ (mem_star.mpr ⟨hb,hx⟩))
  exact mem_union_left _ (mem_union_left _ (mem_star.mpr
    ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi,hm⟩,hb⟩,hx⟩))

include hq ho hk in
theorem last_degree (hx : x ∉ J.X) :
    N ≤ (Lstar x).card + s.cap ∧ J.C.card ≤ (Lstar x).card + k := by
  have hh := graph_tail s P J hx
  have hl := last_cover s P J M (k := k) x
  have he := difficult_bound s P J M hk hx
  have hf := assigned_small s P J H g R e M hq ho x
  have ht := (regular_star s P J hx).1
  unfold Earlier.gap at ht
  have hu : s.t*(s.n-1)+s.t = N := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel s.vertices]
  have := s.clean_room
  have := J.palette.upper
  omega

include hq ho hk in
theorem last_copies (hx : x ∉ J.X) (hc : c ∈ liveAt x) :
    s.t*(U).card ≤ 2000*((Lstar x).filter fun i => c ∈ J.L i).card := by
  have hh := card_filter_add_card_filter_not (s := P.graphStar x) (fun i => c ∈ J.L i)
  have hl := card_filter_add_card_filter_not (s := Lstar x) (fun i => c ∈ J.L i)
  have hs := card_le_card (filter_subset_filter (fun i => c ∉ J.L i)
    (graph_sub s P J (last_sub s P J M (k := k)) x))
  have hv := (mem_filter.mp hc).2
  unfold visits at hv
  have := graph_bound P x
  have := (last_degree s P J H g R e M hq ho hk hx).1
  have := s.cap_scaled
  have := Nat.mul_le_mul_left s.t (show (U).card ≤ s.n by have := total_vertices s P J;omega)
  omega

end
end ListEFL.Near
end NearFinishDegree

section NearPrescribed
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ

def prescribed (x : Fin s.n) := liveAt x \ (old x ∪ atM x)
local notation "want" => prescribed s P J H g e M

theorem star_disjoint {T : Finset P.Row} (ht : T ⊆ G₀) :
    Disjoint (pre) T := by
  refine disjoint_left.mpr fun i hi hu => ?_
  exact ((done_iff P H.A J.X H.split.sub s.cutoff_ge).mp hi).2 (ht hu)

include ho in
theorem row_partition (x) :
    (Lstar x).card + (old x).card + (atM x).card + spare s P x + s.t ≤ N := by
  have ha := assigned_sub s P J H g e M ho
  have hd : Disjoint (last) (pre) := (star_disjoint s P J H (last_sub s P J M)).symm
  have he : Disjoint ((last) ∪ (pre)) (AM) := disjoint_union_left.mpr
    ⟨disjoint_left.mpr (fun i hi => (mem_sdiff.mp (mem_sdiff.mp hi).1).2),
      star_disjoint s P J H ha⟩
  have h₁ (T S : Finset P.Row) (hh : Disjoint T S) :
      (star P.edges T x).card + (star P.edges S x).card = (star P.edges (T ∪ S) x).card := by
    unfold star
    rw [filter_union,card_union_of_disjoint (hh.mono (filter_subset _ _) (filter_subset _ _))]
  have h₂ : (Lstar x).card + (star P.edges (pre) x).card + (star P.edges (AM) x).card ≤
      (star P.edges univ x).card := by
    rw [h₁ _ _ hd,h₁ _ _ he]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  have h₃ : (atM x).card ≤ (star P.edges (AM) x).card := by
    rw [assigned_star s P J H g e M ho]
    exact card_image_le
  have h₄ : (old x).card ≤ (star P.edges (pre) x).card := card_image_le
  have h₅ := (scarcity P x).2
  rw [bound_heavy] at h₅
  have hu : s.t*(s.n-1)+s.t = N := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel s.vertices]
  unfold spare slack
  omega

include ho in
theorem available_identity (x) :
    (want x).card + (old x).card + (atM x).card =
      (liveAt x).card + (priorOutside s P J H g x).card + Exchange.count D M x := by
  have hd := (market_clear s P J H g e M ho.toLegal x).symm
  have hh : Disjoint (old x \ liveAt x) (atM x \ liveAt x) := hd.mono sdiff_subset sdiff_subset
  have hl : ((old x ∪ atM x) \ liveAt x).card =
      (priorOutside s P J H g x).card + Exchange.count D M x := by
    rw [union_sdiff_distrib,card_union_of_disjoint hh]
    have hb : atM x \ liveAt x = bank D M x := by
      ext c
      exact ⟨fun h => mem_inter.mpr ⟨(mem_sdiff.mp h).1,mem_compl.mpr (mem_sdiff.mp h).2⟩,
        fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,mem_compl.mp (mem_inter.mp h).2⟩⟩
    rw [hb,bank_size D M x ho.toLegal]
    rfl
  have h₁ := card_sdiff_add_card_inter (old x ∪ atM x) (liveAt x)
  have h₂ := card_sdiff_add_card_inter (liveAt x) (old x ∪ atM x)
  rw [hl,card_union_of_disjoint hd,inter_comm] at h₁
  unfold prescribed
  omega

include ho hd in
theorem prescribed_room (hx : x ∉ J.X) :
    (Lstar x).card + (s.t-J.j) + bonus s P J e x ≤ (want x).card := by
  have h := hd x
  rw [need,ite_eq_right hx] at h
  have := row_partition s P J H g e M ho (k := k) x
  have := available_identity s P J H g e M ho x
  have := J.length
  have := J.few
  have := s.clean_del
  omega

end
end ListEFL.Near
end NearPrescribed

section NearColumnRoom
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ
local notation "want" => prescribed s P J H g e M

include ho in
theorem used_common (hc : c ∈ J.C) :
    (users D M c).card ≤ 2*(inactive_set s P J c).card := by
  let W := Exchange.named M c
  let A (p : P.Row × P.Colour) := (P.edges p.1).filter fun x => c ∈ dead s P J x
  have hh (p) (hp : p ∈ W) : 1 ≤ (A p).card := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨x,hx,hu,_⟩ := Exchange.paid D M ho hp
    change p.2 = c at he
    rw [he] at hu
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,mem_sdiff.mpr ⟨hc,mem_compl.mp hu⟩⟩⟩
  have h₁ := sum_le_sum hh
  have h₂ : (∑ p ∈ W, (A p).card) ≤ 1*(inactive_set s P J c).card := by
    refine sum_cards_le W A _ (fun _ _ _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) ?_
    intro x _
    refine card_le_one.mpr ?_
    intro p hp q hq
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    obtain ⟨hq,hy⟩ := mem_filter.mp hq
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hq,hf⟩ := mem_filter.mp hq
    exact ho.proper _ hp _ hq x (mem_filter.mp hx).1 (mem_filter.mp hy).1 (he.trans hf.symm)
  rw [users_size D M ho.toLegal]
  exact Nat.mul_le_mul_left _ (by simpa [W] using h₁.trans h₂)

theorem inactive_scaled (hc : c ∈ J.C) :
    s.B*(inactive_set s P J c).card ≤ 2*s.n := by
  let I := (inactive_set s P J c).card
  let h := N/1000+1
  have hi : I*(N-h) < s.popularGap :=
    inactive_column P J.L J.C (h := h) J.palette hc
  have hn : N ≤ 2*(N-h) := by unfold h; have := s.large_order;omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos s.mul s.vertices)
  change s.B*I*N ≤ 2*s.n*N
  linarith only [Nat.mul_le_mul_left (s.B*I) hn, Nat.mul_le_mul_left s.B hi.le, pop_limit s]

include hr in
theorem support_room (hc : c ∈ J.C) :
    3*(inactive_set s P J c).card + (s.support+s.cutoff+J.X.card) ≤ ur := by
  have h₁ := inactive_scaled s P J hc
  have h₂ := s.clean_support
  rw [Sizing.Size.basis,pow_one] at h₂
  have h₃ := factor_lower s hr
  have h₄ := Nat.mul_le_mul_left s.B (Nat.add_le_add_left J.small (s.support+s.cutoff))
  have h₅ := Nat.mul_le_mul_right
    (3*(inactive_set s P J c).card+(s.support+s.cutoff+J.X.card)) h₃
  apply (Nat.le_div_iff_mul_le (by have := hr.pos;positivity)).mpr
  linarith only [h₁,h₂,h₄,h₅,Nat.zero_le s.n]

include hq ho hr in
theorem missing_common (hc : c ∈ J.C) :
    ((U).filter fun x => c ∉ want x).card ≤ ur := by
  have hh : ((U).filter fun x => c ∉ want x) ⊆
      inactive_set s P J c ∪ users D M c ∪ names P J.X (pre) g c := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    by_cases ha : c ∈ liveAt x
    · by_cases hm : c ∈ atM x
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hm⟩))
      refine mem_union_right _ (mem_filter.mpr ⟨hx,?_⟩)
      by_contra ho
      exact hn (mem_sdiff.mpr ⟨ha,fun h => ho ((mem_union.mp h).resolve_right hm)⟩)
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨hc,ha⟩⟩))
  refine (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans ?_) (support s P J H _ g hq.colour.placed c) |>.trans
    (support_room s P J hr hc)))
  have := used_common s P J H g e M ho hc
  omega

end
end ListEFL.Near
end NearColumnRoom

section NearFinalView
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ
local notation "want" => prescribed s P J H g e M

variable {α : Type} [DecidableEq α] (T V : Finset α)

def pull := univ.filter fun x : ↥T => x.val ∈ V

theorem pull_mem {x : ↥T} : x ∈ pull T V ↔ x.val ∈ V :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

theorem pull_eq (h : V ⊆ T) : (pull T V).card = V.card := by
  have he : (pull T V).image Subtype.val = V := by
    ext x
    refine ⟨fun hx => ?_,fun hx => mem_image.mpr ⟨⟨x,h hx⟩,(pull_mem T V).mpr hx,rfl⟩⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (pull_mem T V).mp hy
  rw [← card_image_of_injective _ Subtype.val_injective,he]

theorem pull_diff : (univ \ pull T V).card = (T \ V).card := by
  have he : univ \ pull T V = pull T (T \ V) := by
    ext x
    simp only [mem_sdiff,mem_univ,pull_mem,x.property,true_and]
  rw [he,pull_eq _ _ sdiff_subset]

theorem pull_count (f : α → Prop) [DecidablePred f] :
    (univ.filter (fun x : ↥T => f x.val)).card = (T.filter f).card := by
  have he : univ.filter (fun x : ↥T => f x.val) = pull T (T.filter f) := by
    ext x
    simp only [pull_mem,mem_filter,mem_univ,x.property,true_and]
  rw [he,pull_eq _ _ (filter_subset _ _)]

def finalView (k : ℕ) (i : ↥(lastRows s P J M k)) := pull (U) (P.edges i)
def finalList (k : ℕ) (i : ↥(lastRows s P J M k)) := pull J.C (J.L i)
def finalSet (x : ↥(U)) := pull J.C (want x)
local notation "V₁" => finalView s P J M k
local notation "W₁" => finalList s P J M k
local notation "A₁" => finalSet s P J H g e M

theorem last_inside (hi : i ∈ last) : P.edges i ⊆ U := by
  intro x hx
  exact mem_compl.mpr (disjoint_left.mp (mem_filter.mp (last_sub s P J M hi)).2 hx)

theorem last_pair (i : ↥(last)) : (V₁ i).card = 2 :=
  (pull_eq _ _ (last_inside s P J M i.2)).trans
    (mem_filter.mp (mem_filter.mp (last_sub s P J M i.2)).1).2

theorem last_codegree (x y : ↥(U)) (hne : x ≠ y) :
    (univ.filter fun i => x ∈ V₁ i ∧ y ∈ V₁ i).card ≤ s.t := by
  refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
    (P.codeg x y (fun he => hne (Subtype.ext he)))
  intro i hi
  obtain ⟨_,hx,hy⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(pull_mem _ _).mp hx,(pull_mem _ _).mp hy⟩

theorem last_meet (i j : ↥(last)) (h : (P.edges i ∩ P.edges j).Nonempty) :
    (V₁ i ∩ V₁ j).Nonempty := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨hi,hj⟩ := mem_inter.mp hx
  exact ⟨⟨x,last_inside s P J M i.2 hi⟩,mem_inter.mpr
    ⟨(pull_mem _ _).mpr hi,(pull_mem _ _).mpr hj⟩⟩

theorem last_deg (x : ↥(U)) : Orientation.deg (V₁) x = (Lstar x).card := by
  simp only [Orientation.deg,finalView,pull_mem,star]
  exact pull_count _ (fun i => x.val ∈ P.edges i)

theorem set_size (x : ↥(U)) : (A₁ x).card = (want x).card :=
  pull_eq _ _ (sdiff_subset.trans (filter_subset _ _))

theorem colour_size : Fintype.card ↥J.C = J.C.card := Fintype.card_coe _
theorem vertex_size : Fintype.card ↥(U) = (U).card := Fintype.card_coe _

end
end ListEFL.Near
end NearFinalView

section NearAvailability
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ
local notation "want" => prescribed s P J H g e M
local notation "V₁" => finalView s P J M k
local notation "W₁" => finalList s P J M k
local notation "A₁" => finalSet s P J H g e M

include hq ho hd in
theorem last_total :
    Fintype.card ↥J.C ≤ ∑ x : ↥(U), ((A₁ x).card - Orientation.deg (V₁) x) := by
  have hh (x : ↥(U)) (_ : x ∈ univ) :
      s.t-J.j+bonus s P J e x ≤ (A₁ x).card - Orientation.deg (V₁) x := by
    rw [set_size,last_deg]
    have := prescribed_room s P J H g e M ho hd (k := k) (mem_compl.mp x.2)
    omega
  refine le_trans ?_ (sum_le_sum hh)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,vertex_size,
    sum_coe_sort (U) (bonus s P J e),hq.paid,colour_size,excess]
  have he : s.t = s.t-J.j + J.j :=
    (Nat.sub_add_cancel (by have := s.clean_del;have := J.few;omega)).symm
  have hh' := congrArg (· * (U).card) he
  rw [add_mul,mul_comm (s.t-J.j)] at hh'
  omega

include hq ho hr in
theorem last_supply (c : ↥J.C) :
    Fintype.card ↥(U) ≤ (Parity.column (A₁) c).card + ur := by
  have hh : (univ.filter fun x : ↥(U) => c ∉ A₁ x).card ≤ ur := by
    simp only [finalSet,pull_mem]
    exact (pull_count _ (fun x => c.val ∉ want x)).le.trans
      (missing_common s P J H g R e M hq ho hr c.2)
  have he := card_filter_add_card_filter_not (s := univ) (fun x : ↥(U) => c ∈ A₁ x)
  rw [card_univ] at he
  unfold Parity.column
  omega

include hq ho hd hr in
theorem last_available :
    Immediate.Available (finalView s P J M (wr)) (A₁) (s.t-J.j) (wr) (ur) (wr) := by
  have hk := (finish_windows s P J hr).2.2.2
  have hv (x : ↥(U)) : Fintype.card ↥J.C ≤
      Orientation.deg (finalView s P J M (wr)) x + wr := by
    rw [colour_size,last_deg]
    exact (last_degree s P J H g R e M hq ho hk (mem_compl.mp x.2)).2
  refine ⟨?_,last_total s P J H g R e M hq ho hd,last_supply s P J H g R e M hq ho hr,hv⟩
  intro x
  refine ⟨?_,(card_le_univ _).trans (hv x)⟩
  rw [set_size,last_deg]
  exact (Nat.le_add_right _ _).trans
    (prescribed_room s P J H g e M ho hd (mem_compl.mp x.2))

end
end ListEFL.Near
end NearAvailability

section NearListed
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ
local notation "want" => prescribed s P J H g e M
local notation "V₁" => finalView s P J M k
local notation "W₁" => finalList s P J M k
local notation "A₁" => finalSet s P J H g e M

theorem final_row (i : ↥(last)) : Fintype.card ↥J.C ≤ (W₁ i).card + k := by
  have he := (mem_sdiff.mp i.2).1
  have hl : (J.C \ J.L i).card ≤ k :=
    le_of_not_gt fun h => (mem_sdiff.mp i.2).2 (mem_filter.mpr ⟨he,h⟩)
  have hh := card_sdiff_add_card_eq_card (subset_univ (W₁ i))
  rw [card_univ,finalList,pull_diff] at hh
  unfold finalList
  omega

include hk in
theorem final_stars (x : ↥(U)) :
    (∑ i ∈ univ.filter (fun i => x ∈ V₁ i), (univ \ W₁ i).card) ≤ (k+1)*s.cap := by
  have he : (∑ i ∈ univ.filter (fun i => x ∈ V₁ i), (univ \ W₁ i).card) =
      ∑ i ∈ Lstar x.val, (J.C \ J.L i).card := by
    simp only [finalList,pull_diff,finalView,pull_mem,star,sum_filter]
    exact sum_coe_sort (last) (fun i => if x.val ∈ P.edges i then (J.C \ J.L i).card else 0)
  rw [he]
  have hh : s.supply ≤ s.cap := by have := s.clean_room;omega
  exact (sum_le_sum_of_subset (graph_sub s P J (last_sub s P J M) x.val)).trans
    ((finish_missed s P J (mem_compl.mp x.2)).trans
      (by rw [sq];exact Nat.mul_le_mul (by omega) hh))

theorem omissions (c : ↥J.C) :
    2*(univ.filter fun i => c ∉ W₁ i).card ≤ s.popularGap := by
  let T := (last).filter fun i => c.val ∉ J.L i
  have he : (univ.filter fun i => c ∉ W₁ i).card = T.card := by
    simp only [finalList,pull_mem]
    exact pull_count _ (fun i => c.val ∉ J.L i)
  have hs : T ⊆ G₀ := (filter_subset _ _).trans (last_sub s P J M)
  have hg (i) (hi : i ∈ T) : (P.edges i).card = 2 :=
    (mem_filter.mp (mem_filter.mp (hs hi)).1).2
  have hh (x) (_ : x ∈ univ) :
      (T.filter fun i => x ∈ P.edges i).card ≤ N-visits P J.L x c := by
    have hl : T.filter (fun i => x ∈ P.edges i) ⊆
        (P.graphStar x).filter (fun i => c.val ∉ J.L i) :=
      fun i hi => mem_filter.mpr ⟨graph_sub s P J hs x hi,(mem_filter.mp (mem_filter.mp hi).1).2⟩
    have := card_filter_add_card_filter_not (s := P.graphStar x) (fun i => c.val ∈ J.L i)
    have := graph_bound P x
    have := card_le_card hl
    unfold visits
    omega
  rw [he,mul_comm,← smul_eq_mul,← sum_const]
  refine (sum_congr rfl fun i hi => (hg i hi).symm).le.trans ?_
  rw [sum_cards_by_columns _ _ univ (fun _ _ => subset_univ _)]
  exact (sum_le_sum hh).trans (J.palette.internal _ c.2).le

include hq ho hk in
theorem final_copies (x : ↥(U)) (c : ↥J.C) (hc : c ∈ A₁ x) :
    s.t*Fintype.card ↥(U) ≤ 2000*(Immediate.listed (V₁) (W₁) x c).card := by
  have he : (Immediate.listed (V₁) (W₁) x c).card =
      ((Lstar x.val).filter fun i => c.val ∈ J.L i).card := by
    simp only [Immediate.listed,finalList,finalView,pull_mem,star,filter_filter]
    exact pull_count _ (fun i => x.val ∈ P.edges i ∧ c.val ∈ J.L i)
  rw [he,vertex_size]
  exact last_copies s P J H g R e M hq ho hk (mem_compl.mp x.2)
    (mem_sdiff.mp ((pull_mem _ _).mp hc)).1

end
end ListEFL.Near
end NearListed

section NearFinalBounds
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ
local notation "want" => prescribed s P J H g e M
local notation "V₁" => finalView s P J M k
local notation "W₁" => finalList s P J M k
local notation "A₁" => finalSet s P J H g e M

include hk in
theorem last_scale :
    s.t*Fintype.card ↥(U) ≤ Fintype.card ↥J.C + k ∧
    Fintype.card ↥J.C ≤ s.t*Fintype.card ↥(U) + k := by
  rw [colour_size,vertex_size]
  have hl := J.palette.lower
  have hh := J.palette.upper
  have hc := Nat.mul_le_mul_right s.t J.small
  have ht := congrArg (s.t * ·) (total_vertices s P J)
  rw [mul_add,mul_comm s.t J.X.card] at ht
  have := s.clean_room
  omega

include hq ho hd hr in
theorem final_bounds :
    Immediate.Conditions (finalView s P J M (wr)) (A₁) (finalList s P J M (wr))
      s.t 2000 ρ (s.t-J.j) (ur) (wr) (wr) s.cap (ur) := by
  obtain ⟨he,hu,hs,hk⟩ := finish_windows s P J hr
  obtain ⟨h₁,h₂⟩ := last_scale s P J hk
  refine ⟨last_pair s P J M,last_codegree s P J M,?_,h₁,h₂,?_,?_,?_,le_rfl,?_,?_,
    last_available s P J H g R e M hq ho hd hr,final_row s P J M,final_stars s P J M hk,
    fun c => (omissions s P J M c).trans ?_,
    fun x c hc _ => final_copies s P J H g R e M hq ho hk x c hc⟩
  · rw [vertex_size];exact finish_large s P J hr
  · have := s.clean_del
    have := J.few
    omega
  · rw [vertex_size,mul_comm ρ];exact he
  · rw [vertex_size];exact hu
  · rw [vertex_size];exact hs
  · rw [vertex_size];exact hu
  · exact (show s.popularGap ≤ 2*s.popularGap by omega).trans (window_product s hr)

end
end ListEFL.Near
end NearFinalBounds

section NearWorking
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ
local notation "want" => prescribed s P J H g e M
local notation "V₁" => finalView s P J M k
local notation "W₁" => finalList s P J M k
local notation "A₁" => finalSet s P J H g e M

variable (T : Finset P.Row) (f : P.Row → P.Colour)

def bundle := ((pre) ∪ (AM)) ∪ T

structure Working : Prop where
  valid : Valid P J.L (bundle s P J H M T) f
  compatible : ∀ i ∈ bundle s P J H M T, ∀ x ∈ P.edges i, f i ∉ want x

include hq ho in
theorem first_work : ∃ f, Working s P J H g e M ∅ f := by
  let f (i) := if h : ∃ c, (i,c) ∈ M then h.choose else g i
  have hm (i) (hi : i ∈ AM) : (i,f i) ∈ M := by
    obtain ⟨⟨i,c⟩,hc,rfl⟩ := mem_image.mp hi
    have hh : ∃ c, (i,c) ∈ M := ⟨c,hc⟩
    simp only [f,dite_eq_left hh]
    exact hh.choose_spec
  have hp (i) (hi : i ∈ pre) : f i = g i := by
    refine dite_eq_right (fun h => ?_)
    obtain ⟨c,hc⟩ := h
    exact disjoint_left.mp (star_disjoint s P J H (assigned_sub s P J H g e M ho))
      hi (mem_image.mpr ⟨(i,c),hc,rfl⟩)
  have he (i) (hi : i ∈ pre) (x) (hx : x ∈ P.edges i) : f i ∈ old x :=
    mem_image.mpr ⟨i,mem_star.mpr ⟨hi,hx⟩,(hp i hi).symm⟩
  have ht (i) (hi : i ∈ AM) (x) (hx : x ∈ P.edges i) : f i ∈ atM x :=
    mem_image.mpr ⟨(i,f i),mem_filter.mpr ⟨hm i hi,hx⟩,rfl⟩
  have hv := hq.colour.placed.valid
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro i hi
    simp only [bundle,union_empty,mem_union] at hi
    rcases hi with hi|hi
    · rw [hp _ hi];exact hv.listed i hi
    exact (mem_filter.mp (ho.listed _ (hm i hi))).1
  · intro i hi j hj hn hs
    simp only [bundle,union_empty,mem_union] at hi hj
    obtain ⟨x,hx⟩ := hs
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · rw [hp i hi,hp j hj]
      exact hv.proper i hi j hj hn ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
    · exact fun h => disjoint_left.mp (market_clear s P J H g e M ho.toLegal x)
        (ht _ hj _ hy) (h ▸ he _ hi _ hx)
    · exact fun h => disjoint_left.mp (market_clear s P J H g e M ho.toLegal x)
        (ht _ hi _ hx) (h.symm ▸ he _ hj _ hy)
    · exact fun h => hn (congrArg Prod.fst (ho.proper _ (hm i hi) _ (hm j hj) x hx hy h))
  · intro i hi x hx hc
    apply (mem_sdiff.mp hc).2
    simp only [bundle,union_empty,mem_union] at hi
    exact mem_union.mpr (hi.imp (fun hh => he i hh x hx) fun hh => ht i hh x hx)

include hq in
theorem earlier_star (hx : x ∉ J.X) :
    (star P.edges (pre) x).card ≤ s.irregular+s.sigma*s.t := by
  have he : (old x).card = (star P.edges (pre) x).card := by
    refine card_image_of_injOn ?_
    intro i hi j hj hij
    obtain ⟨hi,hx⟩ := mem_star.mp hi
    obtain ⟨hj,hy⟩ := mem_star.mp hj
    exact by_contra fun hn => hq.colour.placed.valid.proper i hi j hj hn
      ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩ hij
  exact he.ge.trans (point_small s P J H g hx)

end
end ListEFL.Near
end NearWorking

section NearClean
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ
local notation "want" => prescribed s P J H g e M
local notation "V₁" => finalView s P J M k
local notation "W₁" => finalList s P J M k
local notation "A₁" => finalSet s P J H g e M
variable (T : Finset P.Row) (f : P.Row → P.Colour)
local notation "workRows" => bundle s P J H M
local notation "validAt" => Working s P J H g e M

include hq ho hk in
theorem trouble (hT : T ⊆ bad) (hx : x ∉ J.X) :
    (used P (workRows T) f x).card ≤ s.irregular+s.sigma*s.t + (s.peak+s.loadMax) + s.supply := by
  refine card_image_le.trans ?_
  have hh (T₁ T₂ : Finset P.Row) : (star P.edges (T₁ ∪ T₂) x).card ≤
      (star P.edges T₁ x).card + (star P.edges T₂ x).card := by
    unfold star
    rw [filter_union]
    exact card_union_le _ _
  exact (hh _ _).trans (Nat.add_le_add ((hh _ _).trans (Nat.add_le_add
    (earlier_star s P J H g R e hq hx) (assigned_small s P J H g R e M hq ho x)))
    ((card_le_card (filter_subset_filter _ hT)).trans (difficult_bound s P J M hk hx)))

include hq ho hk in
theorem outside_pick (hT : T ⊆ bad) (hi : i ∈ bad) :
    ∃ c ∈ J.L i, c ∉ J.C ∧ ∀ j ∈ workRows T, (P.edges i ∩ P.edges j).Nonempty → c ≠ f j := by
  have hh := difficult_sub s P J M hi
  obtain ⟨hg,hd⟩ := mem_filter.mp hh
  obtain ⟨x,y,_,he⟩ := card_eq_two.mp (show (P.edges i).card = 2 from (mem_filter.mp hg).2)
  have hx := trouble s P J H g R e M hq ho hk T f hT
    (x := x) (disjoint_left.mp hd (by rw [he];simp))
  have hy := trouble s P J H g R e M hq ho hk T f hT
    (x := y) (disjoint_left.mp hd (by rw [he];simp))
  let X := used P (workRows T) f
  have ht : (X x ∪ X y).card < (J.L i \ J.C).card := by
    refine (card_union_le _ _).trans_lt ?_
    have h₁ := card_sdiff_add_card_inter J.C (J.L i)
    have h₂ := card_sdiff_add_card_inter (J.L i) J.C
    rw [inter_comm,J.retired.length i] at h₂
    have := (mem_filter.mp hi).2
    have := J.palette.upper
    have := J.length
    have := J.few
    have := s.clean_room
    unfold X
    omega
  obtain ⟨b,ha,hb⟩ := exists_mem_notMem_of_card_lt_card ht
  refine ⟨b,(mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2,?_⟩
  rintro j hj ⟨z,hz⟩ rfl
  obtain ⟨hz,hj'⟩ := mem_inter.mp hz
  rw [he,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl
  · exact hb (mem_union_left _ (mem_image.mpr ⟨j,mem_star.mpr ⟨hj,hj'⟩,rfl⟩))
  exact hb (mem_union_right _ (mem_image.mpr ⟨j,mem_star.mpr ⟨hj,hj'⟩,rfl⟩))

include hq ho hk in
theorem clean_rows : ∃ f, validAt (bad) f := by
  suffices he : ∀ S ⊆ bad, ∃ f, validAt S f from he _ Subset.rfl
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ => first_work s P J H g R e M hq ho
  | @insert i S hi ih =>
    intro hs
    obtain ⟨ha,hs⟩ := insert_subset_iff.mp hs
    obtain ⟨f,hf⟩ := ih hs
    obtain ⟨b,hb,hn,ht⟩ := outside_pick s P J H g R e M hq ho hk S f hs ha
    have he : i ∉ workRows S := by
      intro h
      rcases mem_union.mp ((mem_union.mp h).resolve_right hi) with h|h
      · exact disjoint_left.mp (star_disjoint s P J H (difficult_sub s P J M)) h ha
      exact (mem_sdiff.mp (mem_filter.mp ha).1).2 h
    have hu : workRows (insert i S) = insert i (workRows S) := by
      simp [bundle]
    refine ⟨Function.update f i b,?_,?_⟩
    · rw [hu];exact update_valid P J.L _ _ hf.valid he hb ht
    · intro j hj x hx hc
      rw [hu] at hj
      by_cases h : j = i
      · subst j
        rw [Function.update_self] at hc
        exact hn (mem_filter.mp (mem_sdiff.mp hc).1).1
      rw [Function.update_of_ne h] at hc
      exact hf.compatible j ((mem_insert.mp hj).resolve_left h) x hx hc

end
end ListEFL.Near
end NearClean

section NearFront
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
variable (ho : Optimum (market s P J H g e) M)
    (hd : ∀ x, need s P J H g e x ≤ Exchange.count (market s P J H g e) M x)
    {k ρ : ℕ} (hk : s.cap ≤ k)
local notation "N" => (s.t*s.n)
local notation "U" => J.Xᶜ
local notation "G₀" => remaining P J.X
local notation "pre" => initial s P J H
local notation "old" => earlier s P J H g
local notation "atM" => colours D M

local notation "AM" => assigned s P M
local notation "PE" => pending s P J M
local notation "bad" => difficult s P J M k
local notation "last" => lastRows s P J M k
local notation "Lstar" => star P.edges (last)
local notation "liveAt" => live s P J
variable (hr : Precision s ρ)
local notation "wr" => rowRoom s ρ
local notation "ur" => colRoom s ρ
local notation "want" => prescribed s P J H g e M
local notation "V₁" => finalView s P J M k
local notation "W₁" => finalList s P J M k
local notation "A₁" => finalSet s P J H g e M
variable (T : Finset P.Row) (f : P.Row → P.Colour)
local notation "workRows" => bundle s P J H M
local notation "validAt" => Working s P J H g e M

theorem front_partition (hi : i ∉ last) (hn : i ∉ oversize P s.cutoff) :
    i ∈ workRows (bad) := by
  by_cases hh : i ∈ G₀
  · by_cases h : i ∈ AM
    · exact mem_union_left _ (mem_union_right _ h)
    exact mem_union_right _ (by
      by_contra ha
      exact hi (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hh,h⟩,ha⟩))
  exact mem_union_left _ (mem_union_left _ ((done_iff P H.A J.X H.split.sub s.cutoff_ge).mpr
    ⟨by simpa [oversize] using hn,hh⟩))

include hq ho hd hr in
theorem front : Nonempty (P.CommonStage 2000 ρ) := by
  have hk := (finish_windows s P J hr).2.2.2
  let Q := lastRows s P J M (wr)
  obtain ⟨f,hf⟩ := clean_rows s P J H g R e M hq ho hk
  obtain ⟨p,hp,hl⟩ := J.retired.assigned
  let g₁ (i : P.Row) (_ : i ∉ Q) := if h : i ∈ oversize P s.cutoff then p ⟨i,h⟩ else f i
  have hh (i : P.Row) (hi : i ∉ Q) (hn : i ∉ oversize P s.cutoff) :
      f i ∈ J.L i := hf.valid.listed _ (front_partition s P J H M hi hn)
  have hu (i : P.Row) (hi : i ∉ Q) (hn : i ∉ oversize P s.cutoff) :
      f i ∉ J.W := disjoint_left.mp (J.retired.free i) (hh i hi hn)
  have h₁ (i) (hi) : g₁ i hi ∈ P.lists i := by
    unfold g₁
    split
    next h => exact (hl ⟨i,h⟩).1
    next h => exact J.retired.small i (hh i hi h)
  have h₂ (i) (hi) (j) (hj) (hne : i ≠ j) (hs : (P.edges i ∩ P.edges j).Nonempty) :
      g₁ i hi ≠ g₁ j hj := by
    unfold g₁
    split <;> split
    next h h' => exact fun he => hne (congrArg Subtype.val (hp he))
    next h h' => exact fun he => hu j hj h' (he ▸ (hl ⟨i,h⟩).2)
    next h h' => exact fun he => hu i hi h (he.symm ▸ (hl ⟨j,h'⟩).2)
    next h h' =>
      exact hf.valid.proper i (front_partition s P J H M hi h) j
        (front_partition s P J H M hj h') hne hs
  let F : P.Front := {
    S := Q
    g := g₁
    listed := h₁
    proper := h₂
    V := ↥(U)
    H := finalView s P J M (wr)
    meet := last_meet s P J M
    B := ↥J.C
    e := ⟨Subtype.val,Subtype.val_injective⟩
  }
  refine ⟨F,s.t-J.j,ur,wr,wr,s.cap,ur,A₁,finalList s P J M (wr),?_,?_,
    final_bounds s P J H g R e M hq ho hd hr⟩
  · intro i c hc
    exact J.retired.small _ ((pull_mem _ _).mp hc)
  · rintro i j hj ⟨x,hx⟩ c hc
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    have hx' := last_inside s P J M (k := wr) i.2 hx
    have hv : c.val ∈ want x :=
      (pull_mem _ _).mp (hc ⟨x,hx'⟩ ((pull_mem _ _).mpr hx))
    change g₁ j hj ≠ c.val
    unfold g₁
    split
    next h => exact fun he => disjoint_left.mp J.free c.property (he ▸ (hl ⟨j,h⟩).2)
    next h =>
      exact fun he => hf.compatible j (front_partition s P J H M hj h) x hy (he.symm ▸ hv)

end
end ListEFL.Near
end NearFront

section CommonCompletion
namespace ListEFL

/-- The precision is chosen before the order and the multiplicity.
All earlier assignments and all hypotheses of Section 9.8 are supplied. -/
theorem common_stage_uniform (ρ : ℕ) (hr : 0 < ρ) :
    ∃ k : ℕ, ∀ {n t : ℕ}, k+1 ≤ n → 1 ≤ t → ∀ P : Instance n t,
      P.Common (tolerance k) → Nonempty (P.CommonStage 2000 ρ) := by
  let B := 1000000+1000*ρ^2
  let a := 10+ρ
  let k := B^(500*a)
  refine ⟨k,?_⟩
  intro n t hn ht P hc
  let s : Sizing.Size := ⟨B,a,t,n,Nat.le_add_right _ _,Nat.le_add_right _ _,ht,(Nat.le_succ k).trans hn⟩
  obtain ⟨J,H,g,R,e,hq⟩ := Near.requirements s P (i := k) le_rfl hc
  obtain ⟨M,ho,hd⟩ := Near.fill_requests s P J H g R e hq
  exact Near.front s P J H g R e M hq ho hd ⟨hr,Nat.le_add_left _ _⟩

theorem common_preparation : CommonPreparation := by
  intro n t P hn hc
  refine ⟨2000,by decide,?_⟩
  intro ρ hr
  obtain ⟨k,hk⟩ := common_stage_uniform ρ hr
  exact ⟨k,hk (hn k).1 (hn k).2 (P k) (hc k)⟩

/-- Uniform common-palette result conditional only on the dense design input. -/
theorem common_uniform (hD : Scale.Designs) :
    ∃ k : ℕ, ∀ {n t : ℕ}, k+1 ≤ n → 1 ≤ t → ∀ P : Instance n t,
      P.Common (tolerance k) → P.Solved := by
  obtain ⟨ρ,hr,finish⟩ := Instance.common_stage hD 2000
  obtain ⟨k,hk⟩ := common_stage_uniform ρ hr
  refine ⟨k,?_⟩
  intro n t hn ht P hc
  obtain ⟨X⟩ := hk hn ht P hc
  exact finish n t P ht X

theorem common_completion (hD : Scale.Designs) : CommonCompletion :=
  common_of_preparation hD common_preparation

theorem of_designs_and_fractional (hD : Scale.Designs) (hF : FractionalCompletion) :
    BoundedCodegree :=
  of_remaining hD common_preparation hF

theorem bounded_iff_fractional (hD : Scale.Designs) :
    BoundedCodegree ↔ FractionalCompletion :=
  ⟨fun h => (bounded_iff_common_fractional.mp h).2, of_designs_and_fractional hD⟩

end ListEFL
end CommonCompletion
