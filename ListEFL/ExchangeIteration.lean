module

public import ListEFL.RegularFactors
public import ListEFL.ExchangeProgress
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section ExchangeMisses
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

variable [Fintype V] [Fintype C]

variable (W : Finset I) (f : I → V) {t : ℕ}
    (ht : ∀ y, (W.filter fun i => f i = y).card ≤ t)
    (N : I → Finset C) {K : ℕ}
    (hn : ∀ i ∈ W, (N i).card ≤ K)
    (hu : ∀ i ∈ W, free M i ∧ f i ∈ D.edge i)
    (hf : ∀ i ∈ W, ∀ c ∈ N i, free S i → agrees D M S (f i) c → False)

include hr ht hn hu hf in
omit [Fintype C] [Fintype V] in
theorem short_loss : (∑ i ∈ W, (N i).card) ≤ t*(2*k+1)*K := by
  obtain ⟨T,_,hh,he⟩ := touched D M S hr
  refine le_trans (b := ∑ i ∈ W, if f i ∈ T then K else 0) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    split
    · exact hn i hi
    next h =>
      have hd := he (f i) h
      exact le_of_eq (card_eq_zero.mpr (eq_empty_of_forall_notMem fun c hc =>
        hf i hi c hc (same_free D M S (f i) hd (hu i hi).2 (hu i hi).1)
          (unchanged D M S (f i) hd c)))
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((traffic W f ht T).trans (Nat.mul_le_mul_left _ hh))

include hr ht hn hu hf in
theorem long_loss : (∑ i ∈ W, (N i).card) ≤ k*K+t*(4*k) := by
  let d := deviations D M S
  let F (y : V) := (d.filter fun p => p.1 = y).card
  have he : ∑ y, F y = d.card := sum_card_fiberwise_eq_card_filter (s := d)
    (t := univ) Prod.fst |>.trans (by simp)
  have hh (i) (hi : i ∈ W) : (N i).card ≤
      (if i ∈ additions M S then K else 0) + F (f i) := by
    by_cases h : i ∈ additions M S
    · rw [ite_eq_left h]
      exact (hn _ hi).trans (Nat.le_add_right _ _)
    rw [ite_eq_right h,zero_add]
    have hb := free_additions M S (hu i hi).1 h
    exact card_le_card_of_injOn (fun c => (f i,c))
      (fun c hc => mem_filter.mpr ⟨(mem_deviations D M S (f i)).mpr (hf i hi c hc hb),rfl⟩)
      (fun _ _ _ _ h => congrArg Prod.snd h)
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib,sum_ite_mem,sum_const,smul_eq_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans
    (few_additions D M S hr))) ((traffic_sum W f ht F).trans
      (Nat.mul_le_mul_left _ (he.le.trans (deviations_size D M S hr))))

include hr ht hu in
omit [Fintype C] in
theorem point_loss (b : C) (h : ∀ i ∈ W, b ∈ N i → free S i → agrees D M S (f i) b → False) :
    (W.filter fun i => b ∈ N i).card ≤ k+t*(altered D M S b).card := by
  refine le_trans (b := (additions M S ∪ W.filter (fun i => f i ∈ altered D M S b)).card)
    (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add
      (few_additions D M S hr) (traffic W f ht _)))
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  by_cases he : i ∈ additions M S
  · exact mem_union_left _ he
  exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_filter.mpr
    ⟨mem_univ _,h i hi hb (free_additions M S (hu _ hi).1 he)⟩⟩)

end
end ListEFL.Exchange
end ExchangeMisses

section NearProbe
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

def probe (x : Fin s.n) (i : P.Row) :=
  (exists_subset_card_eq (show goalAt x i ≤ (N₀ x i).card from min_le_right _ _)).choose

local notation "probeAt" => probe s P J H g e M A
local notation "target" => far s P

theorem probe_spec (x i) : probeAt x i ⊆ N₀ x i ∧ (probeAt x i).card = goalAt x i :=
  (exists_subset_card_eq (show goalAt x i ≤ (N₀ x i).card from min_le_right _ _)).choose_spec

def accepted (x : Fin s.n) (i : P.Row) :=
  (probeAt x i).filter fun c => CC' x (target x i) c

def rejected (x : Fin s.n) (i : P.Row) :=
  (probeAt x i).filter fun c => ¬ CC' x (target x i) c

def startCost (x : Fin s.n) :=
  shortfall D M x + (LM x).card + if x ∈ Reach then resource s P J H g x else 0

local notation "sourceCost" => startCost s P J H g e M A
local notation "acc" => accepted s P J H g e M A A' F'
local notation "mis" => rejected s P J H g e M A A' F'

theorem probe_count (x i) : (acc x i).card + (mis x i).card = goalAt x i :=
  (card_filter_add_card_filter_not _).trans (probe_spec s P J H g e M A x i).2

theorem start_sum : (∑ x, sourceCost x) = Δ₀ + L₀ + Q₀ := by
  unfold startCost
  rw [sum_add_distrib,sum_add_distrib,sum_ite_mem,univ_inter]
  rfl

include hg in
theorem far_selected (x y) : ((G x).filter fun i => target x i = y).card ≤ s.t :=
  (card_le_card (filter_subset_filter _ (hg.rows x))).trans (far_bound s P x y)

include hg in
theorem selected_pair (x) : ∀ i ∈ G x, Exchange.free M i ∧ target x i ∈ (D).edge i := by
  intro i hi
  refine ⟨hg.unused x i hi,?_⟩
  change target x i ∈ P.edges i
  rw [P.edge_eq_pair (far_pair s P (hg.rows x hi)).2]
  simp

include ho hp hg in
theorem probe_request (hi : i ∈ G x) (hc : c ∈ probeAt x i) :
    Request D M x (target x i) i c := by
  have hx := reached_outside s P J H g e M A ho hp.sound (hg.source x i hi)
  have hy := reached_outside s P J H g e M A ho hp.sound (hg.target x i hi)
  obtain ⟨hl,hu,_,ha,hd⟩ := trials_basic s P J H g e M A ((probe_spec s P J H g e M A x i).1 hc)
  have he := far_pair s P (hg.rows _ hi)
  exact ⟨he.1.symm,P.edge_eq_pair he.2,hg.unused x i hi,
    market_accept s P J H g e (hg.rows _ hi) hx hy hl ha hd,hu⟩

include ht in
theorem accepted_covered (hc : c ∈ acc x i) :
    canSend s P J H g e M A' x i c ∧ CC' x (target x i) c := by
  obtain ⟨hp,hh⟩ := mem_filter.mp hc
  have hv := (probe_spec s P J H g e M A x i).1 hp
  refine ⟨⟨(mem_sdiff.mp hv).1,fun h => (trials_basic s P J H g e M A hv).2.2.1 ?_⟩,hh⟩
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun ha => (mem_sdiff.mp h).2 (ht.extendsNames x ha)⟩

end
end ListEFL.Near
end NearProbe

section NearRejected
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

local notation "probeAt" => probe s P J H g e M A
local notation "target" => far s P
local notation "sourceCost" => startCost s P J H g e M A
local notation "acc" => accepted s P J H g e M A A' F'
local notation "mis" => rejected s P J H g e M A A' F'

def leftover (x : Fin s.n) (i : P.Row) := mis x i \ LM x
def named (x : Fin s.n) (i : P.Row) := mis x i ∩ LM x
local notation "newAt" => leftover s P J H g e M A A' F'
local notation "oldAt" => named s P J H g e M A A' F'

theorem split_mis (x i) : (newAt x i).card + (oldAt x i).card = (mis x i).card :=
  card_sdiff_add_card_inter _ _

theorem probe_cap (x i) : (probeAt x i).card ≤ budgetAt s P J H g e M A x :=
  ((probe_spec s P J H g e M A x i).2.le.trans (min_le_left _ _)).trans
    (target_le s P J H g e M A x i)

include hp ht in
theorem cover_start (h : coveredBy s P J H g e M (A₀) (W₀) x y c) : CC' x y c :=
  cover_mono s P J H g e M (A₀) (W₀) A' F'
    (fun x => (hp.includes x).trans (ht.extendsNames x)) (hp.first.trans ht.extendsFull) h

include hq hp ht hb hg in
theorem leftover_info (hi : i ∈ G x) (hc : c ∈ newAt x i) :
    Request D M x (target x i) i c ∧ Exchange.vacant D M x c ∧
      ¬supports s P J H g e M x ∧ ¬ CC' x (target x i) c := by
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hc
  obtain ⟨hu,hc'⟩ := mem_filter.mp hm
  have hr := probe_request s P J H g e M A hb.1 F G B dura hp hg hi hu
  have hh : ¬(SP x c ∨ (supports s P J H g e M x ∧ Exchange.vacant D M x c)) :=
    fun h => hc' (cover_start s P J H g e M A F B dura hp A' F' ht
      (special_charge s P J H g R e M hq hb hr h))
  have hv : Exchange.vacant D M x c := by
    by_contra hv
    have hl := (probe_spec s P J H g e M A x i).1 hu
    refine (trials_basic s P J H g e M A hl).2.2.1 (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨(colour_iff D M x).mpr hv,hr.useful⟩,?_⟩)
    exact fun ha => hn (mem_filter.mpr ⟨ha,fun hs => hh (Or.inl hs)⟩)
  exact ⟨hr,hv,fun hs => hh (Or.inr ⟨hs,hv⟩),hc'⟩

include hq hp ht hb hg in
theorem leftover_cap (hi : i ∈ G x) : (newAt x i).card ≤ sourceCost x := by
  by_cases he : (newAt x i).Nonempty
  · obtain ⟨c,hc⟩ := he
    have hs := (leftover_info s P J H g R e M A hq F G B dura hp A' F' hg ht hb hi hc).2.2.1
    have ha : LM x = A x := filter_eq_self.mpr fun b _ h => hs ⟨b,h⟩
    refine (card_le_card (show newAt x i ⊆ probeAt x i from sdiff_subset.trans
      (filter_subset _ _))).trans ((probe_cap s P J H g e M A x i).trans ?_)
    rw [startCost,ha,ite_eq_left (hg.source x i hi),budgetAt,Exchange.mass,resource]
    omega
  simp [not_nonempty_iff_eq_empty.mp he]

include hq hp ht hb hg in
theorem leftover_witness (x) : G x = ∅ ∨
    ∃ S, Route D M allPairs k (F.card+1) S x ∧
      ∀ i ∈ G x, ∀ c ∈ newAt x i, Exchange.free S i → agrees D M S (target x i) c → False := by
  rcases (G x).eq_empty_or_nonempty with he|⟨i,hi⟩
  · exact Or.inl he
  obtain ⟨T,hr,hh⟩ := ht.starts x (hg.source x i hi)
  refine Or.inr ⟨T,hr.1,?_⟩
  intro j hj c hc hf ha
  obtain ⟨hu,hv,_,hn⟩ := leftover_info s P J H g R e M A hq F G B dura hp A' F' hg ht hb hj hc
  exact hn (hh _ _ _ hu hv hf ha)

include hp ht hb hg in
theorem named_witness (hx : c ∈ LM x) :
    ∃ S, Exchange.witness D M S k (F.card+1) (4*baseDepth s) B dura x c ∧
      ∀ i ∈ G x, c ∈ oldAt x i → Exchange.free S i → agrees D M S (target x i) c → False := by
  obtain ⟨T,hr,hh⟩ := ht.names x c hx
  refine ⟨T,hr,?_⟩
  intro i hi hc hf ha
  obtain ⟨hu,hn⟩ := mem_filter.mp (mem_inter.mp hc).1
  exact hn (hh _ _ (probe_request s P J H g e M A hb.1 F G B dura hp hg hi hu) hf ha)

end
end ListEFL.Near
end NearRejected

section NearShortLoss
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

local notation "probeAt" => probe s P J H g e M A
local notation "target" => far s P
local notation "sourceCost" => startCost s P J H g e M A
local notation "acc" => accepted s P J H g e M A A' F'
local notation "mis" => rejected s P J H g e M A A' F'
local notation "newAt" => leftover s P J H g e M A A' F'
local notation "oldAt" => named s P J H g e M A A' F'
local notation "rate" => (s.t*(2*k+1))

include hq hg hp ht hb in
theorem row_start (x) :
    (∑ i ∈ G x, (newAt x i).card) ≤ rate*sourceCost x ∧
    (∑ i ∈ G x, (newAt x i).card) ≤ k*sourceCost x+s.t*(4*k) := by
  rcases leftover_witness s P J H g R e M A hq F G B dura hp A' F' hg ht hb x with
    he|⟨T,hr,hh⟩
  · simp [he]
  have hn (i) (hi : i ∈ G x) := leftover_cap s P J H g R e M A hq F G B dura hp A' F' hg ht hb hi
  have hu := selected_pair s P J H g e M A G hg x
  have hf := far_selected s P J H g e M A G hg x
  exact ⟨short_loss D M T hr (G x) (target x) hf (newAt x) hn hu hh,
    long_loss D M T hr (G x) (target x) hf (newAt x) hn hu hh⟩

include hg hp ht hb in
theorem row_name (hx : c ∈ LM x) :
    ((G x).filter fun i => c ∈ oldAt x i).card ≤ rate ∧
    ((G x).filter fun i => c ∈ oldAt x i).card ≤
      k+s.t*(4*baseDepth s+dura c+(if c ∈ B then s.n else 0)) := by
  obtain ⟨T,hr,hh⟩ := named_witness s P J H g e M A F G B dura hp A' F' hg ht hb hx
  have hu := selected_pair s P J H g e M A G hg x
  have hf := far_selected s P J H g e M A G hg x
  constructor
  · obtain ⟨U,_,hl,he⟩ := touched D M T hr.1
    refine (card_le_card ?_).trans ((traffic (G x) (target x) hf U).trans (Nat.mul_le_mul_left _ hl))
    intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    by_contra h
    have ha := he _ h
    exact hh i hi hc (same_free D M T _ ha (hu i hi).2 (hu i hi).1) (unchanged D M T _ ha c)
  · refine (point_loss D M T hr.1 (G x) (target x) hf (oldAt x) hu c hh).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
    split
    · exact ((card_le_univ _).trans_eq (Fintype.card_fin _)).trans (Nat.le_add_left _ _)
    next h => simpa using hr.2.2 h

theorem row_named (x) : (∑ i ∈ G x, (oldAt x i).card) =
    ∑ c ∈ LM x, ((G x).filter fun i => c ∈ oldAt x i).card :=
  sum_cards_by_columns _ _ _ (fun _ _ => inter_subset_right)

include hq hg hp ht hb in
theorem short_bound : (∑ x, ∑ i ∈ G x, (mis x i).card) ≤ rate*(Δ₀+L₀+Q₀+L₀) := by
  rw [← start_sum,ordinaryCount,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  simp_rw [← split_mis s P J H g e M A A' F' x]
  rw [sum_add_distrib,row_named,mul_add]
  refine Nat.add_le_add (row_start s P J H g R e M A hq F G B dura hp A' F' hg ht hb x).1 ?_
  rw [mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hc => (row_name s P J H g e M A F G B dura hp A' F' hg ht hb hc).1

end
end ListEFL.Near
end NearShortLoss

section NearLongLoss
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

local notation "probeAt" => probe s P J H g e M A
local notation "target" => far s P
local notation "sourceCost" => startCost s P J H g e M A
local notation "acc" => accepted s P J H g e M A A' F'
local notation "mis" => rejected s P J H g e M A A' F'
local notation "newAt" => leftover s P J H g e M A A' F'
local notation "oldAt" => named s P J H g e M A A' F'
local notation "rate" => (s.t*(2*k+1))

theorem marked_total :
    (∑ x, ∑ c ∈ LM x, if c ∈ B then s.n else 0) ≤ s.n*(B.card*s.n) := by
  have he : s.n*(B.card*s.n) = ∑ _x : Fin s.n, B.card*s.n := by simp
  rw [he]
  refine sum_le_sum fun x _ => ?_
  rw [sum_ite_mem,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)

include hp in
theorem long_cost :
    (∑ x, ∑ c ∈ LM x, (k+s.t*(4*baseDepth s+dura c+(if c ∈ B then s.n else 0)))) ≤
      L₀*k+s.t*(L₀*(4*baseDepth s)+2*s.routeBlock*L₀+s.n*(B.card*s.n)) := by
  have hh := total_age (LM) dura s.step_positive
    (show Fintype.card (Fin s.n)*s.test^2 ≤ s.routeBlock^2 from by
      rw [Fintype.card_fin];exact s.moment_room) hp.moment
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,← sum_mul]
  rw [mul_left_comm (L₀) 4]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.add_le_add_left hh _) (marked_total s P J H g e M A B))) _

include hq hg hp ht hb in
theorem long_bound : (∑ x, ∑ i ∈ G x, (mis x i).card) ≤
    k*(Δ₀+L₀+Q₀)+s.n*(s.t*(4*k)) +
      (L₀*k+s.t*(L₀*(4*baseDepth s)+2*s.routeBlock*L₀+s.n*(B.card*s.n))) := by
  have h₁ := sum_le_sum (s := univ) fun x _ =>
    (row_start s P J H g R e M A hq F G B dura hp A' F' hg ht hb x).2
  have h₂ := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := LM x) fun _ hc =>
    (row_name s P J H g e M A F G B dura hp A' F' hg ht hb hc).2
  rw [sum_add_distrib,← mul_sum,start_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h₁
  simp_rw [← split_mis s P J H g e M A A' F',sum_add_distrib,row_named]
  exact Nat.add_le_add h₁ (h₂.trans (long_cost s P J H g e M A F B dura hp))

end
end ListEFL.Near
end NearLongLoss

section NearMarginNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem loss_margin : (100 * s.touchError) ≤ s.gain :=
  (((s.num 100).times (s.upper 1 1 (1*s.K))).lt (s.lower 1 1 7 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem route_long_room : (2 * ((1 + s.t) + (s.t + (10 * s.irregular)))) ≤ s.loadMax :=
  (((s.num 2).times (((((s.num 1).shift 1 0 0 0 (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 0 0 0 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 10).times (s.upper 1 1 (8*s.K))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearMarginNumbers

section ExchangeTailError
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {n t a b k m l N L : ℕ}

theorem tail_marks (hn : 12 ≤ n) (hk : k ≤ n^2) (hm : m ≤ 8*n*k^2)
    (hl : n^15 ≤ L) : n*(4*k)+n*(m*n) ≤ L := by
  have h₁ : n*(4*k) ≤ 4*n^7 := by
    calc
      _ ≤ n*(4*n^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk)
      _ = 4*n^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have h₂ : n*(m*n) ≤ 8*n^7 := by
    refine le_trans (Nat.mul_le_mul_left n (Nat.mul_le_mul_right n
      (hm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk 2))))) ?_
    exact le_of_eq (by ring)
  have h₃ : n^8 ≤ n^15 := Nat.pow_le_pow_right (by omega) (by decide)
  linarith only [h₁,h₂,Nat.mul_le_mul_right (n^7) hn,h₃,hl]

variable {q h u z : ℕ}

theorem tail_error (hk : k ≤ t) (hb : n*(4*k)+n*(m*n) ≤ L)
    (hL : L ≤ z) (hr : 3*t+t*(4*q+2*h) ≤ u) :
    k*z+n*(t*(4*k))+(L*k+t*(L*(4*q)+2*h*L+n*(m*n))) ≤ u*z := by
  have hh : L*k ≤ z*t := Nat.mul_le_mul hL hk
  have he : (4*q+2*h)*L ≤ (4*q+2*h)*z := Nat.mul_le_mul_left _ hL
  linarith only [hh,Nat.mul_le_mul_left t (hb.trans hL),Nat.mul_le_mul_right z hk,
    Nat.mul_le_mul_left t he,Nat.mul_le_mul_right z hr]

end
end ListEFL.Exchange
end ExchangeTailError

section NearLossEstimate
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

local notation "probeAt" => probe s P J H g e M A
local notation "target" => far s P
local notation "sourceCost" => startCost s P J H g e M A
local notation "acc" => accepted s P J H g e M A A' F'
local notation "mis" => rejected s P J H g e M A A' F'
local notation "newAt" => leftover s P J H g e M A A' F'
local notation "oldAt" => named s P J H g e M A A' F'
local notation "rate" => (s.t*(2*k+1))

def permitted (k L : ℕ) :=
  k ≤ baseDepth s + 33*s.routeBlock ∨
    (k ≤ s.n^2 ∧ s.n^12 < s.t ∧ s.n^15 ≤ L)

theorem long_le (hk : k ≤ s.n^2) (ht : s.n^12 < s.t) : k ≤ s.t :=
  hk.trans ((Nat.pow_le_pow_right s.vertices (by decide : 2 ≤ 12)).trans ht.le)

theorem permitted_room {L : ℕ} (h : permitted s k L) :
    2*(1+k+(s.t+10*s.irregular)) ≤ s.loadMax := by
  rcases h with h|⟨hk,ht,_⟩
  · unfold baseDepth Sizing.Size.reachDepth at h
    have := s.stage_room
    omega
  have := long_le s hk ht
  have := s.route_long_room
  omega

theorem rate_limit (hk : k ≤ baseDepth s + 33*s.routeBlock) :
    2*rate ≤ s.touchError := by
  have hr : 100*(s.routeBlock*s.t+(baseDepth s+33*s.routeBlock)*s.t) ≤ s.touchError :=
    s.path_room
  linarith only [hr,Nat.mul_le_mul_right s.t hk,Nat.mul_le_mul_right s.t s.step_positive,
    Nat.zero_le s.t,Nat.zero_le (s.t*k),Nat.zero_le (s.t*s.routeBlock)]

theorem depth_limit :
    3*s.t+s.t*(4*baseDepth s+2*s.routeBlock) ≤ s.touchError := by
  have hr : 100*(s.routeBlock*s.t+(baseDepth s+33*s.routeBlock)*s.t) ≤ s.touchError :=
    s.path_room
  linarith only [hr,Nat.mul_le_mul_right s.t s.step_positive,Nat.zero_le (s.t*baseDepth s),
    Nat.zero_le s.t,Nat.zero_le (s.t*s.routeBlock)]

include hq hp ht hb hg in
theorem total_loss (h : permitted s k (L₀)) :
    (∑ x, ∑ i ∈ G x, (mis x i).card) ≤ s.touchError*(Δ₀+L₀+Q₀) := by
  have hl : L₀ ≤ Δ₀ + L₀ + Q₀ := by omega
  rcases h with h|⟨hk,ha,hb'⟩
  · refine (short_bound s P J H g R e M A hq F G B dura hp A' F' hg ht hb).trans ?_
    linarith only [Nat.mul_le_mul_right (Δ₀+L₀+Q₀) (rate_limit s h),Nat.mul_le_mul_left rate hl]
  · refine (long_bound s P J H g R e M A hq F G B dura hp A' F' hg ht hb).trans ?_
    exact tail_error (long_le s hk ha) (tail_marks (by have := s.many_regular;omega)
      hk hp.mark hb') hl (depth_limit s)

end
end ListEFL.Near
end NearLossEstimate

section NearBalanceStep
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

local notation "probeAt" => probe s P J H g e M A
local notation "target" => far s P
local notation "sourceCost" => startCost s P J H g e M A
local notation "acc" => accepted s P J H g e M A A' F'
local notation "mis" => rejected s P J H g e M A A' F'
local notation "newAt" => leftover s P J H g e M A A' F'
local notation "oldAt" => named s P J H g e M A A' F'
local notation "rate" => (s.t*(2*k+1))

local notation "H₀" => exceptionalCount s P J H g e M A

include hq hp ht hb in
theorem same_exceptional : exceptionalCount s P J H g e M A' = H₀ := by
  refine sum_congr rfl fun x _ => congrArg Finset.card (Subset.antisymm ?_
    (filter_subset_filter _ (ht.extendsNames x)))
  intro c hc
  have hh := (mem_filter.mp hc).2
  exact mem_filter.mpr ⟨phase_special s P J H g R e M A hq F B dura hp hb x c hh,hh⟩

include hq ht hb in
theorem next_cost : F'.card+1 ≤ s.crowded := by
  have he := card_le_card ht.full
  exact Nat.lt_of_mul_lt_mul_right (((Nat.mul_le_mul_right s.loadMax he).trans
    (full_bound D M hb.1)).trans_lt (hq.total.trans_lt s.full_room))

include hq hp ht hb hg in
theorem covered_cost : (∑ x, ∑ i ∈ G x, (acc x i).card) ≤
    H₀*regularity s + L₁*(s.t*s.n-s.gain) + L₁*s.touchError := by
  rw [← same_exceptional s P J H g R e M A hq F B dura hp A' F' ht hb]
  have hh (x) (i) (hi : i ∈ G x) : (acc x i).card ≤ s.uniformLoss :=
    (card_le_card (filter_subset _ _)).trans ((probe_cap s P J H g e M A x i).trans
      (budget_le s P J H g R e M A hq hb.1 hp.sound (hg.source x i hi)))
  exact trial_upper s P J H g R e M A' hq hb.1 ht.sound F' G hg.rows
    (fun y c h => ht.extendsNames y (phase_special s P J H g R e M A hq F B dura hp hb y c h))
    (Selected.in_bound s P M G hg) (acc) hh
    (fun _ _ _ _ hc => accepted_covered s P J H g e M A F B dura A' F' ht hc)
    ht.paid (next_cost s P J H g R e M A hq F B dura A' F' ht hb)

include hq hp ht hb in
theorem step_balance (h : permitted s k (L₀)) :
    10*(regularity s*(Δ₀+(H₀+L₀))) + Q₀*(s.t*s.n) ≤
    10*(H₀*regularity s+L₁*(s.t*s.n-s.gain)+L₁*s.touchError+s.touchError*(Δ₀+L₀+Q₀)) := by
  obtain ⟨U,hu⟩ := select_regular s P J H g R e M A hq hb.1 hp.sound hp.large
  have hl := lower_base s P J H g R e M A hq hb.1 hp.sound U hp.large hu
  rw [volume_eq,← total_count s P J H g e M A] at hl
  refine hl.trans (Nat.mul_le_mul_left 10 ?_)
  simp_rw [← probe_count s P J H g e M A A' F',sum_add_distrib]
  exact Nat.add_le_add (covered_cost s P J H g R e M A hq F U B dura hp A' F' hu ht hb)
    (total_loss s P J H g R e M A hq F U B dura hp A' F' hu ht hb h)

end
end ListEFL.Near
end NearBalanceStep

section ExchangeStepGain
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {n t a b k m l N L : ℕ}

variable {u d g D H Q q p : ℕ}

theorem step_gain (he : N ≤ d+u) (hm : 100*u ≤ g) (hn : 10*g < N)
    (hb : 10*(d*(D+(H+L))) + Q*N ≤ 10*(H*d+l*(N-g)+l*u+u*(D+L+Q))) :
    D+L ≤ l ∧ (2*N+g)*L ≤ 2*N*l := by
  have hs := Nat.sub_add_cancel (show g ≤ N by omega)
  have hh : (N-2*u)*(D+L)+g*l ≤ (N-2*u)*l+3*u*l := by
    have hx := Nat.sub_add_cancel (show 2*u ≤ N by omega)
    linarith only [hb,Nat.mul_le_mul_right (D+L) he,congrArg (· * l) hs,
      congrArg (· * (D+L)) hx,congrArg (· * l) hx,
      Nat.mul_le_mul_right Q (show 10*u ≤ N by omega)]
  have hl : D+L ≤ l := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < N-2*u by omega)
    linarith only [hh,Nat.mul_le_mul_right l (show 3*u ≤ g by omega)]
  refine ⟨hl,?_⟩
  have hf : L ≤ l := by omega
  linarith only [hb,Nat.mul_le_mul_right (D+L) he,congrArg (· * l) hs,
    Nat.mul_le_mul_right Q (show 10*u ≤ N by omega),Nat.mul_le_mul_left u hl,
    Nat.mul_le_mul_right l (show 6*u ≤ g by omega),Nat.mul_le_mul_left g hf,Nat.zero_le (D*N)]

theorem two_gains (hn : 0 < t*n) (hq : 1000*(t*n) ≤ q*g) (hp : 1000*p*t ≤ g)
    (hg : (2*(t*n)+g)*L ≤ 2*(t*n)*l) :
    (q+64)*L ≤ q*l ∧ (n+p)*L ≤ n*l := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*(t*n) by omega)
    linarith only [Nat.mul_le_mul_left q hg,Nat.mul_le_mul_right L hq,Nat.zero_le (t*n*L)]
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by
      have : 0 < t := Nat.pos_of_mul_pos_right hn
      omega)
    linarith only [hg,Nat.mul_le_mul_right L hp,Nat.zero_le (p*t*L)]

end
end ListEFL.Exchange
end ExchangeStepGain

section NearViable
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

def viable (k L j b : ℕ) :=
  ∃ A F B dura, Phase s P J H g e M A F B dura k ∧
    ordinaryCount s P J H g e M A = L ∧ progress s P J H g e M A F k = j ∧
    (Exchange.palette (normal s P J H g e M A)).card = b

variable {L j b : ℕ}

include hq hb in
theorem viable_bound (h : viable s P J H g e M k L j b) :
    j ≤ 2*s.n ∧ b ≤ L ∧ L ≤ s.n*b ∧ L ≤ s.n*(s.t*s.n) := by
  obtain ⟨U,W,_,_,hp,rfl,rfl,rfl⟩ := h
  refine ⟨ceiling s P J H g e M U W k,palette_lower _,?_,?_⟩
  · simpa only [ordinaryCount,Fintype.card_fin] using palette_upper (normal s P J H g e M U)
  · have he (x) : (normal s P J H g e M U x).card ≤ s.t*s.n := by
      refine (card_le_card ((filter_subset _ _).trans (sound_sub D M x hp.sound))).trans ?_
      rw [bank_size D M x hb.1.toLegal]
      have hh := (load_bounds s P J H g R e M hq hb.1).2.1 x
      have hu : Exchange.count D M x ≤ Exchange.degree D M x := card_filter_le _ _
      have := s.regular_room
      have := s.regular_degree
      omega
    exact (sum_le_sum (s := univ) (fun x _ => he x)).trans_eq (by simp)

include hq hb in
theorem viable_step (h : viable s P J H g e M k L j b) (hl : permitted s k L) :
    ∃ L' j' b', viable s P J H g e M (k+1) L' j' b' ∧
      L < L' ∧ (s.n+s.nearGap)*L ≤ s.n*L' ∧ j ≤ j' ∧ (j < j' ∨ b' ≤ b) := by
  obtain ⟨U,W,Z',a,hp,rfl,rfl,rfl⟩ := h
  obtain ⟨T,Y,ht⟩ := transition s P J H g e M U hb.1 W Z' a hp (permitted_room s hl)
  have he : s.t*s.n ≤ regularity s + s.touchError := by
    unfold regularity
    have := s.regular_near
    omega
  obtain ⟨hh,hg⟩ := step_gain he s.loss_margin (gain_le s).2
    (step_balance s P J H g R e M U hq W Z' a hp T Y ht hb hl)
  obtain ⟨he',hg'⟩ := two_gains (Nat.mul_pos s.mul s.vertices) s.ascent_room s.gap_ascent hg
  obtain ⟨B',a',h'⟩ := ht.finish he'
  have hd : 0 < ∑ y, shortfall D M y := by
    have hx : 0 < shortfall D M r := by
      have := hb.2.1
      unfold shortfall Exchange.served
      omega
    exact hx.trans_le (single_le_sum (f := shortfall D M)
      (fun _ _ => Nat.zero_le _) (mem_univ r))
  exact ⟨_,_,_,⟨T,Y,B',a',h',rfl,rfl,rfl⟩,by omega,hg',ht.mono,ht.strict.imp_right card_le_card⟩

end
end ListEFL.Near
end NearViable

section NearIteration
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
theorem viable_path (h : V₀ k L j b)
    (hs : ∀ i < l, ∀ u, L ≤ u → permitted s (k+i) u) :
    ∃ f : ℕ → ℕ, ∃ j' b', V₀ (k+l) (f l) j' b' ∧ j ≤ j' ∧ (j < j' ∨ b' ≤ b) ∧
      L ≤ f l ∧ f 0 = L ∧ ∀ i < l, (s.n+s.nearGap)*f i ≤ s.n*f (i+1) := by
  induction l with
  | zero => exact ⟨fun _ => L,j,b,h,le_rfl,Or.inr le_rfl,le_rfl,rfl,by simp⟩
  | succ l ih =>
    obtain ⟨f,y,c,hy,hj,hd,hl,hf,he⟩ := ih fun i hi => hs i (by omega)
    obtain ⟨u,z,d,hu,hl',hg,hz,hd'⟩ := viable_step s P J H g R e M hq hb hy
      (hs l (by omega) _ hl)
    let F (i : ℕ) := if i ≤ l then f i else u
    have hu' : F (l+1) = u := by simp [F]
    refine ⟨F,z,d,hu'.symm ▸ hu,hj.trans hz,?_,hu'.symm ▸ (hl.trans hl'.le),by simp [F,hf],?_⟩
    · omega
    · intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
      · simpa only [F,ite_eq_left hi.le,ite_eq_left (show i+1 ≤ l from hi)] using he i hi
      · rw [hu',show F i = f i by simp [F]]
        exact hg

include hq hb in
theorem block_path (h : V₀ k L j b)
    (hs : ∀ i < q*(2*s.routeBlock), ∀ u, L ≤ u → permitted s (k+i) u) :
    ∃ L' j' b', V₀ (k+q*(2*s.routeBlock)) L' j' b' ∧ j ≤ j' ∧
      (j < j' ∨ b' ≤ b) ∧ L ≤ L' ∧ s.n^q*L ≤ L' := by
  obtain ⟨f,y,c,hy,hj,hd,hl,hf,he⟩ := viable_path s P J H g R e M hq hb h hs
  refine ⟨_,y,c,hy,hj,hd,hl,?_⟩
  have hg := many_blocks f s.vertices 0 s.routeBlock q s.block_room fun i _ hi =>
    he i (by omega)
  rwa [zero_add,hf] at hg

end
end ListEFL.Near
end NearIteration
