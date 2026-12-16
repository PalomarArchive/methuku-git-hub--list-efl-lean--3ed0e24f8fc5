module

public import ListEFL.CommonPreparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section NearReserve
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

abbrev light := centres s P J s.dark
abbrev fixed := Cross.fixed (localRows P H.A) H.v H.B
abbrev free := Cross.free (localRows P H.A) H.v H.B

theorem ends (x) (y : ↥(base H.A)) :
    ((localRows P H.A x).filter fun i => H.v x i = y).card ≤ s.t :=
  receiver_bound P H.A x (H.v x) (H.ends x) y

theorem fixed_lower {x : Fin s.n} (hx : x ∈ light s P J) :
    s.minHeld ≤ (fixed s P J H x).card := H.kept x hx

theorem free_lower {x : Fin s.n} (hx : x ∈ light s P J) :
    s.t*s.n ≤ (free s P J H x).card + (s.t+s.dark+s.sigma*s.t+s.pool*s.t) := by
  have hg : gap P x ≤ s.dark := (mem_filter.mp hx).2
  unfold gap at hg
  have he := local_count P H.A H.small (x := x) (a := s.dark) (by omega) s.vertices
  have ht : (fixed s P J H x).card ≤ H.B.card*s.t :=
    Hold.card_held H.B (localRows P H.A x) (H.v x) (ends s P J H x)
  rw [H.count] at ht
  have h₃ : (free s P J H x).card + (fixed s P J H x).card = (localRows P H.A x).card :=
    Cross.count_parts _ _ _ _
  omega

theorem avoid_limit {x : Fin s.n} {d : ℕ} (hx : outside P J.L J.C x ≤ d*(s.t*s.n)) :
    (avoid s P J x).card ≤ 10*d := by
  have hh : (avoid s P J x).card*(s.t*s.n/10+1) ≤ d*(s.t*s.n) :=
    (frequent_cost P J.L J.C x).trans hx
  have hd : s.t*s.n ≤ 10*(s.t*s.n/10+1) := by omega
  have he := hh.trans (Nat.mul_le_mul_left d hd)
  rw [← mul_assoc,mul_comm d] at he
  exact Nat.le_of_mul_le_mul_right he (by omega)

theorem quiet_choices (y : ↥(base H.A)) : (avoid s P J y).card ≤ 10*s.sparse :=
  avoid_limit s P J (H.quiet _ (mem_sdiff.mp y.2).2)

theorem regular_choices {x : Fin s.n} (hx : x ∉ J.X) :
    (avoid s P J x).card ≤ 10*s.irregular := by
  rw [J.exceptional_eq] at hx
  exact avoid_limit s P J (regular P J.L J.C hx).2

end
end ListEFL.Near
end NearReserve

section NearPriority
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

def rich (x : Fin s.n) := (free s P J H x).filter fun i =>
  s.highList ≤ (J.L i \ J.C).card

theorem rich_lower {x : Fin s.n} (hx : x ∈ light s P J) :
    s.priority ≤ (rich s P J H x).card := by
  have ho : s.irregular*(s.t*s.n) < outside P J.L J.C x := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    rw [J.exceptional_eq] at ha
    exact (mem_filter.mp ha).2.resolve_left (not_lt_of_ge (hb.trans s.deep_gap))
  have hf : free s P J H x ⊆ P.graphStar x := (filter_subset _ _).trans sdiff_subset
  have hg := graph_bound P x
  have h₁ : (P.graphStar x \ free s P J H x).card ≤
      s.t+s.dark+s.sigma*s.t+s.pool*s.t := by
    rw [card_sdiff_of_subset hf]
    have := free_lower s P J H hx
    omega
  have ha (i : P.Row) : (J.L i \ J.C).card ≤ s.t*s.n :=
    (card_le_card sdiff_subset).trans ((card_le_card (J.retired.small i)).trans_eq (P.exactLists i))
  have hb := sum_le_sum (s := P.graphStar x \ free s P J H x) fun i _ => ha i
  rw [sum_const,smul_eq_mul] at hb
  have hc (i) (_ : i ∈ free s P J H x) : (J.L i \ J.C).card ≤
      (if s.highList ≤ (J.L i \ J.C).card then s.t*s.n else 0) + s.highList := by
    have := ha i
    split <;> omega
  have hd := sum_le_sum hc
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hd
  have he : (∑ i ∈ free s P J H x, (J.L i \ J.C).card) ≤
      (rich s P J H x).card*(s.t*s.n) + s.t*s.n*s.highList :=
    hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((card_le_card hf).trans hg)) _)
  by_contra! h
  have h₂ := s.rich_many
  have hw : (P.graphStar x \ free s P J H x).card + (rich s P J H x).card +
      s.highList ≤ s.irregular := by omega
  unfold outside at ho
  rw [← sum_sdiff hf] at ho
  linarith only [ho,hb,he,Nat.mul_le_mul_right (s.t*s.n) hw]

structure First (R : Fin s.n → Finset P.Row) : Prop where
  sub : ∀ x ∈ light s P J, R x ⊆ free s P J H x
  many : ∀ x ∈ light s P J, (R x).card = s.priority
  choices : ∀ x ∈ light s P J, ∀ i ∈ R x, s.highList ≤ (J.L i \ J.C).card

theorem select_first : ∃ R, First s P J H R := by
  have h (x) : ∃ U, x ∈ light s P J → U ⊆ rich s P J H x ∧ U.card = s.priority := by
    by_cases hx : x ∈ light s P J
    · obtain ⟨U,hs,hu⟩ := exists_subset_card_eq (rich_lower s P J H hx)
      exact ⟨U,fun _ => ⟨hs,hu⟩⟩
    · exact ⟨∅,fun h => (hx h).elim⟩
  choose R hr using h
  exact ⟨R,fun x hx => (hr x hx).1.trans (filter_subset _ _),fun x hx => (hr x hx).2,
    fun x hx _ hi => (mem_filter.mp ((hr x hx).1 hi)).2⟩

end
end ListEFL.Near
end NearPriority

section NearAgenda
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

abbrev core := main P J.X s.cutoff
abbrev start := prior P H.A J.X s.cutoff
abbrev initial := doneRows P H.A J.X s.cutoff

def restrictions (_ : Finset P.Row) (i : P.Row) :=
  if (P.edges i).card = 3 then (P.edges i \ J.X).biUnion (avoid s P J) else ∅

theorem safe : Higher.Restrictions P.edges J.X (core s P J) (restrictions s P J) (s.t*s.n) := by
  intro S _ i _ _
  apply Or.inl
  unfold restrictions
  split
  next hi =>
    have hx := sum_le_sum (s := P.edges i \ J.X) fun x hx =>
      regular_choices s P J (mem_sdiff.mp hx).2
    rw [sum_const,smul_eq_mul] at hx
    have hh : (P.edges i \ J.X).card ≤ 3 := (card_le_card sdiff_subset).trans_eq hi
    have hb := card_biUnion_le.trans (hx.trans (Nat.mul_le_mul_right _ hh))
    exact (Nat.mul_le_mul_left 20 hb).trans (by
      rw [← mul_assoc]
      exact s.frequent_limit)
  · simp

theorem triples {f : P.Row → P.Colour}
    (hf : Higher.Good P.edges (core s P J) J.L f (restrictions s P J) s.support s.cutoff)
    {i : P.Row} (hi : i ∈ core s P J) (he : (P.edges i).card = 3)
    {x : Fin s.n} (hx : x ∈ P.edges i) (hx' : x ∉ J.X) :
    f i ∉ avoid s P J x := by
  obtain ⟨_,_,rfl,S,_,_,hh⟩ := hf.history (· = i) ⟨i,hi,rfl⟩
  rw [restrictions,ite_eq_left he] at hh
  exact fun h => hh (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩,h⟩)

theorem core_bounds (hm : missing P.edges univ s.t ≤ s.miss) :
    (∑ i ∈ core s P J, (P.edges i).card) ≤ mass s.sigma s.t s.miss ∧
    (∑ i ∈ core s P J, (P.edges i).card^2) ≤ mass s.sigma s.t s.miss := by
  have hd : mass s.sigma s.t (missing P.edges univ s.t) ≤ mass s.sigma s.t s.miss :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 3 hm) _
  exact ⟨(main_size P J.X J.small).trans hd, (main_squares P J.X J.small).trans hd⟩

include H in
theorem agenda (hm : missing P.edges univ s.t ≤ s.miss) :
    Higher.Agenda P.edges J.X (core s P J) J.L (restrictions s P J)
      s.t (s.t*s.n) s.irregular J.M s.cutoff s.support s.block s.choices := by
  refine ⟨small_order P H.A J.X _ J.L H.split, safe s P J, fun i _ => (J.retired.length i).ge,
    fun _ hi => (mem_filter.mp hi).2.1, s.support_pos,
    (core_bounds s P J hm).1.trans s.mass_le, ?_, s.choices_pos⟩
  have := J.length
  have := J.few
  have := s.enough_room
  omega

end
end ListEFL.Near
end NearAgenda

section NearHeld
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

theorem light_size : (light s P J).card ≤ s.sigma :=
  (card_le_card (filter_subset _ _)).trans J.small

theorem variance {f : ℕ} (hf : f ≤ 2*s.n) (hm : missing P.edges univ s.t ≤ s.miss) :
    8*(f + (light s P J).card)*(∑ i ∈ core s P J, (P.edges i).card^2) ≤
    s.choices*s.target^2 := by
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (Nat.add_le_add hf (light_size s P J)))
    (core_bounds s P J hm).2).trans s.first_var

theorem reserve (hm : missing P.edges univ s.t ≤ s.miss) :
    Higher.Reserve P.edges (core s P J) (incl H.A) (light s P J) (fixed s P J H)
      H.v (fun _ => J.L) s.t J.M s.cutoff s.support s.choices s.target
      s.dept s.spread s.frontLoc s.frontCol := by
  have hy := light_size s P J
  refine ⟨fun _ _ i _ => J.retired.length i, ?_,
    (Nat.mul_le_mul_left 2 (core_bounds s P J hm).1).trans s.first_total,
    ?_, ?_, ?_, fun _ hx => s.held_room.trans (fixed_lower s P J H hx), ?_, ?_⟩
  · intro x _ y
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (ends s P J H x y)
  · simpa only [zero_add] using variance s P J (f := 0) (Nat.zero_le _) hm
  · intro y
    exact (Nat.add_le_add (main_point P H.A J.X _ J.L H.split y)
      (Nat.mul_le_mul_right s.t (Nat.mul_le_mul_left 2 hy))).trans s.held_local
  · exact (Nat.mul_le_mul_left s.t (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hy) _)).trans
      s.held_col
  · exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left s.t hy) _) s.held_thin
  · have hl : J.M ≤ s.t*s.n := by have := J.length; omega
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 hl)) _).trans s.held_big

theorem uses_eq (f : P.Row → P.Colour) :
    Held.uses (core s P J) (Higher.receivers P.edges (incl H.A)) f =
      receive P H.A (core s P J) f := by
  funext y
  unfold Held.uses receive used
  apply congrArg (Finset.image f)
  apply filter_congr
  exact fun _ _ => ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

end
end ListEFL.Near
end NearHeld

section NearTest
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable {F : Type} [Fintype F] (w : F → ↥(base H.A) → P.Colour → ℝ)
  (f g : P.Row → P.Colour)

structure Tests : Prop where
  count : Fintype.card F ≤ 2*s.n
  positive : ∀ u y c, 0 ≤ w u y c
  norm : ∀ u y, ∑ c, w u y c ≤ 1
  ignore : ∀ u, ∀ y ∈ H.B, ∀ c, w u y c = 0

def selected := Higher.Good P.edges (core s P J) J.L f (restrictions s P J)
  s.support s.cutoff

def held := Cross.Finish J.L (light s P J) (localRows P H.A) H.v H.B
  (receive P H.A (start s P J H) f) J.M

def value (T : ↥(base H.A) → Finset P.Colour) (u : F) :=
  ∑ y, ∑ c ∈ T y, w u y c

theorem transfer (hf : selected s P J f) (he : ∀ i ∈ core s P J, g i = f i) :
    selected s P J g := by
  refine ⟨fun i hi => by rw [he i hi];exact hf.listed i hi,?_,?_,?_⟩
  · intro i hi j hj hn hs
    rw [he i hi,he j hj]
    exact hf.proper i hi j hj hn hs
  · intro c
    exact le_trans (le_of_eq (sum_congr rfl (fun i hi => by rw [he i hi]))) (hf.cap c)
  · intro T ht
    obtain ⟨i,hi,hh,S,hs,hS,hc⟩ := hf.history T ht
    exact ⟨i,hi,hh,S,hs,hS,by rw [he i hi];exact hc⟩

theorem prepare (hm : missing P.edges univ s.t ≤ s.miss) (hw : Tests s P J H w) :
    ∃ f, Valid P J.L (start s P J H) f ∧ selected s P J f ∧ held s P J H f ∧
      ∀ u, value s P J H w (receive P H.A (start s P J H) f) u ≤ (s.target:ℝ) := by
  let := colour_type P (Nat.mul_pos s.mul s.vertices)
  let R := Higher.receivers P.edges (incl H.A)
  let score (u : F) := Held.price R (w u)
  have hs (u : F) (i : P.Row) (_ : i ∈ core s P J) :
      (∑ c, score u i c) ≤ (P.edges i).card :=
    (Held.price_total R (w u) (hw.norm u) i).trans
      (Nat.cast_le.mpr (Higher.receiver_count P.edges (incl H.A) i))
  obtain ⟨f,hf,hc,he⟩ := Higher.with_tests P.edges J.X (core s P J) J.L _
    (incl H.A) (light s P J) (fixed s P J H) H.v (fun _ => J.L) score
    (agenda s P J H hm) (reserve s P J H hm)
    (fun u _ _ c => sum_nonneg fun y _ => hw.positive u y c) hs (variance s P J hw.count hm)
  obtain ⟨g,hg,hh⟩ := Earlier.extend P H.A J.X _ J.L f (b := s.cutoff) H.split
    ⟨hf.listed,hf.proper⟩
  have hr : receive P H.A (start s P J H) g = Held.uses (core s P J) R f :=
    (same_uses P H.A J.X f g hh).trans (uses_eq s P J H f).symm
  refine ⟨g,hg,transfer s P J f g hf hh,?_,?_⟩
  · unfold held
    rw [hr]
    intro U hu
    obtain ⟨G,h₁,h₂,h₃⟩ := he U hu
    exact ⟨G,h₁,h₂,h₃⟩
  · intro u
    rw [hr]
    exact (Held.cost_of_uses (core s P J) R (w u) f (hw.positive u)).trans (hc u)

end
end ListEFL.Near
end NearTest

section NearSpace
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable {F : Type} [Fintype F] (w : F → ↥(base H.A) → P.Colour → ℝ)
  (f g : P.Row → P.Colour)

abbrev atX := used P (start s P J H) f
abbrev atU := receive P H.A (start s P J H) f
abbrev restricted (y : ↥(base H.A)) := avoid s P J y

theorem at_light {x : Fin s.n} (hx : x ∈ light s P J) :
    (atX s P J H f x).card ≤ s.dark + s.sigma*s.t := by
  have h₀ : (atX s P J H f x).card ≤ height P x + H.A.card*s.t :=
    card_image_le.trans (prior_count P H.A J.X H.split.sub x)
  have h₁ := (scarcity P x).1.trans (mem_filter.mp hx).2
  have h₂ := Nat.mul_le_mul_right s.t H.small
  omega

theorem space {R : Fin s.n → Finset P.Row} (hp : First s P J H R)
    (hh : held s P J H f) :
    Cross.Room J.X (localRows P H.A) R H.v J.L J.C (atX s P J H f)
      (atU s P J H f) (restricted s P J H) (light s P J) H.B
      s.t J.M s.lot s.receiverCost := by
  have hz (x) (hx : x ∈ J.X) := ends_room P H.A J.X _ J.L f
    (b := s.cutoff) H.split hx
  refine ⟨filter_subset _ _,fun x _ => ends s P J H x,hh,fun x hx => (hz x hx).1,?_,?_,?_,?_⟩
  · intro y
    have h₁ := recv_count P H.A J.X _ J.L f (b := s.cutoff) H.split y
    have h₂ := quiet_choices s P J H y
    exact (Nat.add_le_add (Nat.add_le_add h₁ h₂)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right s.t J.small))).trans s.cost_room
  · intro x hx i _ hi
    rw [hp.many x hx]
    have := at_light s P J H f hx
    have := s.rich_room.trans (hp.choices x hx i hi)
    omega
  · intro x hx i _
    have h₁ : (atX s P J H f x).card + (localRows P H.A x).card ≤ J.M :=
      (hz x (mem_filter.mp hx).1).1
    have h₂ := Cross.count_parts (localRows P H.A) H.v H.B x
    have h₃ : s.receiverCost+s.lot ≤ (Cross.fixed (localRows P H.A) H.v H.B x).card :=
      s.lot_held.trans (fixed_lower s P J H hx)
    rw [J.retired.length]
    omega
  · intro x hx i _
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
    have hg : s.dark < gap P x :=
      lt_of_not_ge fun h => hb (mem_filter.mpr ⟨ha,h⟩)
    have h₁ : 2*((atX s P J H f x).card + (localRows P H.A x).card) + gap P x ≤ 2*J.M :=
      (hz x ha).2.2
    have := s.lot_high
    rw [J.retired.length]
    omega

end
end ListEFL.Near
end NearSpace

section NearCombine
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable {F : Type} [Fintype F] (w : F → ↥(base H.A) → P.Colour → ℝ)
  (f g : P.Row → P.Colour)

variable (G : Fin s.n → P.Row → P.Colour)

abbrev taken (y : ↥(base H.A)) := used P (initial s P J H) g y
abbrev onStars := Held.previous J.X (localRows P H.A) H.v G

theorem taken_sub (hh : Agrees P H.A J.X f g G s.cutoff) (y : ↥(base H.A)) :
    taken s P J H g y ⊆ atU s P J H f y ∪ onStars s P J H G y := by
  intro c hc
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
  obtain ⟨hi,hy⟩ := mem_star.mp hi
  rcases mem_union.mp hi with hi|hi
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_star.mpr ⟨hi,hy⟩,(hh.onPrior i hi).symm⟩)
  · obtain ⟨x,hx,hi⟩ := mem_biUnion.mp hi
    rw [P.edge_eq_pair (H.ends x i hi)] at hy
    have hv : H.v x i = y := Subtype.ext (mem_singleton.mp ((mem_insert.mp hy).resolve_left
      (fun he => (mem_sdiff.mp y.2).2 (he.symm ▸ H.split.sub hx)))).symm
    exact mem_union_right _ ((Held.mem_previous _ _ _ _).mpr
      ⟨x,hx,i,hi,hv,(hh.onStar x hx i hi).symm⟩)

theorem combine_cost (hw : Tests s P J H w) (hh : Agrees P H.A J.X f g G s.cutoff)
    (h₁ : ∀ u, value s P J H w (atU s P J H f) u ≤ (s.target:ℝ))
    (h₂ : ∀ u, value s P J H w (onStars s P J H G) u ≤ 2*(s.target:ℝ)) (u : F) :
    value s P J H w (taken s P J H g) u ≤ 3*(s.target:ℝ) := by
  have hu := sum_le_sum (s := univ) fun y _ => Cross.weighted_union (w u y)
    (hw.positive u y) (taken_sub s P J H f g G hh y)
  rw [sum_add_distrib] at hu
  exact hu.trans ((add_le_add (h₁ u) (h₂ u)).trans (by linarith))

structure Permanent (R : Fin s.n → Finset P.Row) : Prop where
  valid : Valid P J.L (initial s P J H) g
  selected : Near.selected s P J g
  first : First s P J H R
  priority : ∀ x ∈ light s P J, ∀ i ∈ R x,
    g i ∉ avoid s P J (H.v x i) ∧ g i ∉ J.C
  cost : ∀ u, value s P J H w (taken s P J H g) u ≤ 3*(s.target:ℝ)
  guarded : ∀ x ∈ J.X, ∀ i ∈ free s P J H x, g i ∉ avoid s P J (H.v x i)

end
end ListEFL.Near
end NearCombine

section NearPermanent
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)
variable {F : Type} [Fintype F] (w : F → ↥(base H.A) → P.Colour → ℝ)
  (f g : P.Row → P.Colour)

/-- All retained rows incident with an exceptional centre and all retained higher
edges are coloured together. The prescribed tests may be chosen before this step. -/
theorem permanent (hm : missing P.edges univ s.t ≤ s.miss) (hw : Tests s P J H w) :
    ∃ g R, Permanent s P J H w g R := by
  let := colour_type P (Nat.mul_pos s.mul s.vertices)
  obtain ⟨R,hR⟩ := select_first s P J H
  obtain ⟨f,hf,hs,he,h₁⟩ := Near.prepare s P J H w hm hw
  have ha := space s P J H f hR he
  have hl : J.M ≤ s.t*s.n := by have := J.length; omega
  have hb := Nat.mul_le_mul J.small hl
  obtain ⟨G,hG,hp,hb',h₂⟩ := Cross.staged J.X (localRows P H.A) R H.v J.L J.C
    (atX s P J H f) (atU s P J H f) (restricted s P J H) (light s P J) H.B w ha
    s.lot_pos hw.positive hw.norm hw.ignore ((Nat.mul_le_mul_left _ hb).trans s.stage_mean)
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 8 hw.count) hb).trans s.stage_var)
  obtain ⟨g,hg⟩ := glue P H.A J.X f G s.cutoff H.split.sub
  have ht := transfer s P J f g hs (fun i hi => hg.onPrior i (mem_union_left _ hi))
  refine ⟨g,R,join_placed P H.A J.X J.L f g H.v G ⟨hf,H.ends,hG⟩ hg H.split.sub,
    ht,hR,?_,combine_cost s P J H w f g G hw hg h₁ h₂,?_⟩
  · intro x hx i hi
    have hh := hR.sub x hx hi
    rw [hg.onStar x (mem_filter.mp hx).1 i (mem_filter.mp hh).1]
    exact hp x hx i hh hi
  · intro x hx i hi
    rw [hg.onStar x hx i (mem_filter.mp hi).1]
    exact hb' x hx i hi

variable {R : Fin s.n → Finset P.Row}

omit [Fintype F] in
theorem pointwise (x : Fin s.n) (hx : x ∉ J.X) :
    (used P (initial s P J H) g x).card ≤ height P x + J.X.card*s.t :=
  point P H.A J.X g hx

omit [Fintype F] in
theorem support (hg : Permanent s P J H w g R) (c : P.Colour) :
    (names P J.X (initial s P J H) g c).card ≤ s.support+s.cutoff+J.X.card :=
  (outside_support P H.A J.X J.L g hg.valid c).trans (Nat.add_le_add_right (hg.selected.cap c) _)

end
end ListEFL.Near
end NearPermanent

section NearWeight
namespace ListEFL.Exclusions
open Finset
noncomputable section
variable {V I C : Type} [DecidableEq V] [DecidableEq C]
  (S : Finset I) (v : I → V) (P O : I → Finset C) (T : V → Finset C)
  {t N k q m u : ℕ}

def atom (U : Finset C) (c : C) : ℝ := (if c ∈ U then 1 else 0) / U.card

def raw (y : V) (c : C) : ℝ :=
  ∑ e ∈ S.filter (fun i => v i = y), ∑ f ∈ S, atom (P e \ P f) c

def weight (t N : ℕ) (y : V) (c : C) := raw S v P y c / (t*N:ℕ)

theorem atom_sum (U W : Finset C) : ∑ c ∈ W, atom U c = blocked U W := by
  unfold atom blocked
  rw [← sum_div,← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    show W.filter (fun c => c ∈ U) = U ∩ W by ext; simp [and_comm]]

theorem raw_sum (y : V) (W : Finset C) :
    (∑ c ∈ W, raw S v P y c) =
      ∑ e ∈ S.filter (fun i => v i = y), ∑ f ∈ S, blocked (P e \ P f) W := by
  unfold raw
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun f _ => atom_sum _ _

theorem weight_nonneg (t N : ℕ) (y : V) (c : C) : 0 ≤ weight S v P t N y c := by
  unfold weight raw
  refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun f _ => ?_) (by positivity)
  unfold atom
  split <;> positivity

theorem weight_sum [Fintype C] (hN : 0 < t*N) (hs : S.card ≤ N)
    (hp : ∀ y, (S.filter fun i => v i = y).card ≤ t) (y : V) :
    ∑ c, weight S v P t N y c ≤ 1 := by
  simp only [weight,← sum_div]
  rw [raw_sum,div_le_iff₀ (Nat.cast_pos.mpr hN),one_mul]
  have he (e : I) : ∑ f ∈ S, blocked (P e \ P f) univ ≤ (N:ℝ) := by
    have hh := sum_le_sum (s := S) fun f _ => blocked_le (P e \ P f) univ
    rw [sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (Nat.cast_le.mpr hs)
  have hh := sum_le_sum (s := S.filter fun i => v i = y) fun e _ => he e
  rw [sum_const,nsmul_eq_mul] at hh
  exact hh.trans (by exact_mod_cast Nat.mul_le_mul_right N (hp y))

theorem weight_identity [Fintype V] (hN : 0 < t*N) :
    (∑ y, ∑ c ∈ T y, weight S v P t N y c) * (t*N:ℕ) = test S P (fun e => T (v e)) := by
  rw [sum_mul, test, sum_comm]
  have hh (y : V) : (∑ c ∈ T y, weight S v P t N y c) * (t*N:ℕ) =
      ∑ e ∈ S.filter (fun i => v i = y), ∑ f ∈ S, blocked (P e \ P f) (T (v e)) := by
    simp only [weight, ← sum_div, div_mul_cancel₀ _ (Nat.cast_pos (α := ℝ) |>.mpr hN).ne']
    rw [raw_sum]
    exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
  simp_rw [hh]
  rw [sum_fiberwise_eq_sum_filter]
  simp

end
end ListEFL.Exclusions
end NearWeight

section NearFuture
namespace ListEFL.Exclusions
open Finset
noncomputable section
variable {V I C : Type} [DecidableEq V] [DecidableEq C]
  (S : Finset I) (v : I → V) (P O : I → Finset C) (T : V → Finset C)
  {t N k q m u : ℕ}

theorem absent_weight (t N : ℕ) (y : V) (hy : ∀ i ∈ S, v i ≠ y) (c : C) :
    weight S v P t N y c = 0 := by
  have hs : S.filter (fun i => v i = y) = ∅ :=
    eq_empty_of_forall_notMem fun i h => hy i (mem_filter.mp h).1 (mem_filter.mp h).2
  simp only [weight,raw,hs,sum_empty,zero_div]

theorem count_held [Fintype V] (hp : ∀ y, (S.filter fun i => v i = y).card ≤ t)
    (hf : ∀ c, (univ.filter fun y => c ∈ T y).card ≤ k) (c : C) :
    (S.filter fun i => c ∈ T (v i)).card ≤ k*t := by
  have hh := Hold.card_held (univ.filter fun y => c ∈ T y) S v hp
  simp only [Hold.held,mem_filter,mem_univ,true_and] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (hf c))

def loss (O U : I → Finset C) (B : Finset C) (q : ℕ) (e : I) :=
  q-B.card-(O e \ (B ∪ U e)).card

theorem after_test [Fintype V] (hN : 0 < t*N) (hu : m*(t*N) ≤ u^2)
    (hp : ∀ y, (S.filter fun i => v i = y).card ≤ t)
    (hf : ∀ c, (univ.filter fun y => c ∈ T y).card ≤ k)
    (hs : ∀ e ∈ S, (P e).card = q) (ho : ∀ e ∈ S, P e ⊆ O e)
    (hw : (∑ y, ∑ c ∈ T y, weight S v P t N y c) ≤ (m:ℝ))
    (B : Finset C) (hb : B.card < q) :
    ∑ e ∈ S, loss O (fun i => T (v i)) B q e ≤
      (q-B.card)*(2*(k*t)+2*u) := by
  have ha : test S P (fun i => T (v i)) ≤ (u:ℝ)^2 := by
    rw [← weight_identity S v P T hN]
    exact (mul_le_mul_of_nonneg_right hw (by positivity)).trans (by exact_mod_cast hu)
  have hc := future_exclusions hs ho (count_held S v T hp hf) (Nat.cast_nonneg u) ha B hb
  unfold loss
  exact_mod_cast hc

variable [DecidableEq I]
theorem add_ignored (J : Finset I) (U W : I → Finset C) (B : Finset C)
    (hs : S ⊆ J) (hm : (J \ S).card ≤ m) (hh : ∀ i ∈ S, U i = W i)
    (hc : ∑ i ∈ S, loss O W B q i ≤ (q-B.card)*k) :
    ∑ i ∈ J, loss O U B q i ≤ (q-B.card)*(m+k) := by
  have ha := sum_le_sum (s := J \ S) fun i _ =>
    (show loss O U B q i ≤ q-B.card from Nat.sub_le _ _)
  rw [sum_const,smul_eq_mul,mul_comm] at ha
  rw [← sum_sdiff hs, mul_add]
  refine Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ hm)) ?_
  exact le_trans (le_of_eq (sum_congr rfl fun i hi => by rw [loss,loss,hh i hi])) hc

end
end ListEFL.Exclusions
end NearFuture

section NearLoss
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

def trialLoss := s.cut 1 1 (11*s.K)

theorem weighted_bound : ((3 * s.target) * (s.t * (s.t * s.n))) ≤ (s.quota ^ 2) :=
  ((((s.num 3).times (s.upper 0 1 (50*s.K))).times (s.tU.times (s.tU.times s.nU))).lt (s.lower 1 1 (22*s.K) (by have := s.depth; omega)).sq
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem trial_bound : (((s.sigma * s.t) + (s.pool * s.t)) + ((2 * (((s.support + s.cutoff) + s.sigma) * s.t)) + (2 * s.quota))) ≤ s.trialLoss :=
  (((((((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (12*s.K)).times s.tU).shift 1 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((((s.num 2).times ((((((s.upper 0 1 (101*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (100*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).times s.tU)).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (22*s.K))).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (12*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (11*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearLoss

section NearBatch
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

def far (x : Fin s.n) (i : P.Row) : Fin s.n :=
  if h : i ∈ P.graphStar x then Classical.choose (other P h) else x

theorem far_pair {x : Fin s.n} {i : P.Row} (hi : i ∈ P.graphStar x) :
    far s P x i ≠ x ∧ i ∈ P.pairRows x (far s P x i) := by
  rw [far,dite_eq_left hi]
  exact Classical.choose_spec (other P hi)

theorem far_eq {x : Fin s.n} {i : P.Row} (hi : i ∈ localRows P H.A x) :
    far s P x i = (H.v x i).val := by
  obtain ⟨hn,ha⟩ := far_pair s P (mem_sdiff.mp hi).1
  have hb : far s P x i ∈ P.edges i := by rw [P.edge_eq_pair ha]; simp
  rw [P.edge_eq_pair (H.ends x i hi)] at hb
  exact mem_singleton.mp ((mem_insert.mp hb).resolve_left hn)

structure Batch where
  x : Fin s.n
  S : Finset P.Row
  O : P.Row → Finset P.Colour
  q : ℕ
  rows : S ⊆ P.graphStar x
  enough : ∀ i ∈ S, q ≤ (O i).card

variable (D : Batch s P)

def sample := D.S ∩ free s P J H D.x

theorem sample_pair (y : ↥(base H.A)) :
    ((sample s P J H D).filter fun i => H.v D.x i = y).card ≤ s.t := by
  have hs : sample s P J H D ⊆ localRows P H.A D.x :=
    inter_subset_right.trans (filter_subset _ _)
  exact (card_le_card (filter_subset_filter _ hs)).trans (ends s P J H D.x y)

theorem sample_small : (sample s P J H D).card ≤ s.t*s.n :=
  (card_le_card (inter_subset_left.trans D.rows)).trans (graph_bound P _)

theorem skipped :
    (D.S \ sample s P J H D).card ≤ s.sigma*s.t+s.pool*s.t := by
  let Q := H.A.biUnion (P.pairRows D.x)
  have h₁ : Q.card ≤ H.A.card*s.t := by
    apply le_trans card_biUnion_le
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => P.pairRows_card _ _
  have h₂ : (fixed s P J H D.x).card ≤ s.pool*s.t := by
    rw [← H.count]
    exact Hold.card_held H.B (localRows P H.A D.x) (H.v D.x) (ends s P J H D.x)
  have hs : D.S \ sample s P J H D ⊆ Q ∪ fixed s P J H D.x := by
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    by_cases h : i ∈ Q
    · exact mem_union_left _ h
    have hl : i ∈ localRows P H.A D.x := mem_sdiff.mpr ⟨D.rows ha,h⟩
    exact mem_union_right _ (mem_filter.mpr ⟨hl,by
      by_contra hn
      exact hb (mem_inter.mpr ⟨ha,mem_filter.mpr ⟨hl,hn⟩⟩)⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    (h₁.trans (Nat.mul_le_mul_right _ H.small)) h₂))

end
end ListEFL.Near
end NearBatch

section NearRisk
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

variable (D : Batch s P) (g : P.Row → P.Colour)

def draw (i : P.Row) : Finset P.Colour :=
  if hi : i ∈ D.S then Classical.choose (exists_subset_card_eq (D.enough i hi)) else ∅

theorem drawn {i : P.Row} (hi : i ∈ D.S) :
    draw s P D i ⊆ D.O i ∧ (draw s P D i).card = D.q := by
  rw [draw,dite_eq_left hi]
  exact Classical.choose_spec (exists_subset_card_eq (D.enough i hi))

def risk := Exclusions.weight (sample s P J H D) (H.v D.x) (draw s P D) s.t (s.t*s.n)

def lasts (i : P.Row) := used P (initial s P J H) g (far s P D.x i)

def Protected : Prop :=
  ∀ B : Finset P.Colour, B.card < D.q →
    ∑ i ∈ D.S, Exclusions.loss D.O (lasts s P J H D g) B D.q i ≤ (D.q-B.card)*s.trialLoss

variable {F : Type} [Fintype F] (U : F → Batch s P)

theorem risks (hc : Fintype.card F ≤ 2*s.n) :
    Tests s P J H (fun j => risk s P J H (U j)) := by
  refine ⟨hc,fun _ => Exclusions.weight_nonneg _ _ _ _ _,?_,?_⟩
  · exact fun j => Exclusions.weight_sum _ _ _ (Nat.mul_pos s.mul (Nat.mul_pos s.mul s.vertices))
      (sample_small s P J H (U j)) (sample_pair s P J H (U j))
  · intro j y hy c
    refine Exclusions.absent_weight _ _ _ _ _ y ?_ c
    intro i hi he
    exact (mem_filter.mp (mem_inter.mp hi).2).2 (he.symm ▸ hy)

omit [Fintype F] in
theorem taken_count {R : Fin s.n → Finset P.Row}
    (hg : Permanent s P J H (fun u => risk s P J H (U u)) g R) (c : P.Colour) :
    (univ.filter fun y => c ∈ taken s P J H g y).card ≤ s.support+s.cutoff+s.sigma := by
  have hb : (univ.filter fun y => c ∈ taken s P J H g y).card ≤
      (names P J.X (initial s P J H) g c).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    exact fun y hy => mem_filter.mpr ⟨mem_compl.mpr fun h => (mem_sdiff.mp y.2).2
      (H.split.sub h),(mem_filter.mp hy).2⟩
  exact hb.trans ((support s P J H _ g hg c).trans (Nat.add_le_add_left J.small _))

end
end ListEFL.Near
end NearRisk

section NearProtected
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

variable {F : Type} [Fintype F] (U : F → Batch s P) (g : P.Row → P.Colour)

omit [Fintype F] in
theorem protected_at {R : Fin s.n → Finset P.Row}
    (hg : Permanent s P J H (fun u => risk s P J H (U u)) g R) (u : F) :
    Protected s P J H (U u) g := by
  let D := U u
  intro B hb
  have hw : (∑ y, ∑ c ∈ taken s P J H g y, risk s P J H D y c) ≤ (↑(3*s.target:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact hg.cost u
  have hf := Exclusions.after_test (sample s P J H D) (H.v D.x) (draw s P D) D.O
    (taken s P J H g) (Nat.mul_pos s.mul (Nat.mul_pos s.mul s.vertices))
    s.weighted_bound (sample_pair s P J H D) (taken_count s P J H g U hg)
    (fun i hi => (drawn s P D (mem_inter.mp hi).1).2)
    (fun i hi => (drawn s P D (mem_inter.mp hi).1).1) hw B hb
  have he (i) (hi : i ∈ sample s P J H D) :
      lasts s P J H D g i = taken s P J H g (H.v D.x i) := by
    have hl : i ∈ localRows P H.A D.x := (mem_filter.mp (mem_inter.mp hi).2).1
    rw [lasts, far_eq s P J H hl]
  exact (Exclusions.add_ignored _ _ D.S _ _ B inter_subset_left
    (skipped s P J H D) he hf).trans (Nat.mul_le_mul_left _ s.trial_bound)

theorem protected_batches (hm : missing P.edges univ s.t ≤ s.miss)
    (hc : Fintype.card F ≤ 2*s.n) :
    ∃ g R, Permanent s P J H (fun u => risk s P J H (U u)) g R ∧
      ∀ u, Protected s P J H (U u) g := by
  obtain ⟨g,R,hg⟩ := permanent s P J H _ hm (risks s P J H U hc)
  exact ⟨g,R,hg,protected_at s P J H U g hg⟩

end
end ListEFL.Near
end NearProtected

section NearFamilies
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

def live (x : Fin s.n) := active P J.L J.C (s.t*s.n/1000+1) x
def dead (x : Fin s.n) := inactive P J.L J.C (s.t*s.n/1000+1) x

def offers (x : Fin s.n) (i : P.Row) := J.L i \ live s P J x
def short (x : Fin s.n) (i : P.Row) := (live s P J x \ J.L i).card
def demand (r : ℕ) (x : Fin s.n) := J.M+r-(live s P J x).card
def rows (r : ℕ) (x : Fin s.n) :=
  (P.graphStar x).filter fun i => r ≤ short s P J x i

theorem offers_exact (x : Fin s.n) (i : P.Row) :
    (offers s P J x i).card + (live s P J x).card = J.M + short s P J x i := by
  have ha := card_sdiff_add_card_inter (J.L i) (live s P J x)
  have hb := card_sdiff_add_card_inter (live s P J x) (J.L i)
  rw [inter_comm] at hb
  rw [J.retired.length] at ha
  unfold offers short
  omega

def family (r : ℕ) (x : Fin s.n) : Batch s P where
  x := x
  S := rows s P J r x
  O := offers s P J x
  q := demand s P J r x
  rows := filter_subset _ _
  enough := by
    intro i hi
    have hh : r ≤ short s P J x i := (mem_filter.mp hi).2
    have := offers_exact s P J x i
    unfold demand
    omega

def double (r : Fin s.n → ℕ) (u : Fin s.n × Bool) :=
  family s P J (if u.2 then r u.1 else 0) u.1

def ProtectedRows (g : P.Row → P.Colour) (x : Fin s.n) (r : ℕ) : Prop :=
  ∀ B : Finset P.Colour, B.card < demand s P J r x →
    ∑ i ∈ rows s P J r x, (demand s P J r x - B.card -
      (offers s P J x i \ (B ∪ used P (initial s P J H) g (far s P x i))).card) ≤
        (demand s P J r x - B.card)*s.trialLoss

structure Coloured (r : Fin s.n → ℕ) (g : P.Row → P.Colour)
    (R : Fin s.n → Finset P.Row) : Prop where
  placed : Permanent s P J H (fun u => risk s P J H (double s P J r u)) g R
  original : ∀ x, ProtectedRows s P J H g x 0
  shifted : ∀ x, ProtectedRows s P J H g x (r x)

theorem both_families (hm : missing P.edges univ s.t ≤ s.miss) (r : Fin s.n → ℕ) :
    ∃ g R, Coloured s P J H r g R := by
  obtain ⟨g,R,hg,hp⟩ := protected_batches s P J H (double s P J r) hm
    (by rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,mul_comm])
  exact ⟨g,R,hg,fun x => hp (x,false),fun x => hp (x,true)⟩

theorem prepare_common {i : ℕ} (hi : s.limit ≤ i) (hc : P.Common (tolerance i)) :
    ∃ (J : s.Start P) (H : Layout s P J), ∀ r : Fin s.n → ℕ,
      ∃ g R, Coloured s P J H r g R := by
  obtain ⟨T,_,ht⟩ := s.near_cost hi P hc
  obtain ⟨hm,⟨J⟩⟩ := s.near_start hi P hc
  obtain ⟨H⟩ := layout s P J ((cost_missing P T).trans ht)
  exact ⟨J,H,both_families s P J H hm⟩

end
end ListEFL.Near
end NearFamilies

section NearReverse
namespace ListEFL.Near
open Finset Earlier Sizing Reference
noncomputable section
open Classical
variable (s : Size) (P : Instance s.n s.t) (J : s.Start P)
variable (H : Layout s P J)

theorem on_pair {x y : Fin s.n} {i : P.Row} (hi : i ∈ P.pairRows x y) :
    i ∈ P.graphStar x ∧ far s P x i = y := by
  have ht := P.edge_eq_pair hi
  have hg : i ∈ P.graphStar x := by
    by_cases hx : x = y
    · simp [Instance.pairRows,hx] at hi
    rw [Instance.pairRows,ite_eq_right hx] at hi
    exact (mem_filter.mp hi).1
  obtain ⟨hn,ha⟩ := far_pair s P hg
  have he : far s P x i ∈ P.edges i := by rw [P.edge_eq_pair ha];simp
  rw [ht] at he
  exact ⟨hg,mem_singleton.mp ((mem_insert.mp he).resolve_left hn)⟩

theorem star_sum (x : Fin s.n) (f : P.Row → ℕ) :
    ∑ i ∈ P.graphStar x, f i = ∑ y, ∑ i ∈ P.pairRows x y, f i := by
  rw [← P.star_partition,← sum_erase_add _ _ (mem_univ x)]
  simp [Instance.pairRows]

theorem reverse (f : Fin s.n → P.Row → ℕ) :
    ∑ x, ∑ i ∈ P.graphStar x, f (far s P x i) i = ∑ y, ∑ i ∈ P.graphStar y, f y i := by
  simp_rw [star_sum s P]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  rw [← P.pairRows_symm x y]
  exact sum_congr rfl fun i hi => by rw [(on_pair s P hi).2]

def vacant (x y : Fin s.n) := s.t - (P.pairRows x y).card

theorem gap_total (x : Fin s.n) :
    (∑ y, vacant s P x y) = s.t + gap P x := by
  have ha : (∑ y, (P.pairRows x y).card) = (P.graphStar x).card := by
    simpa only [sum_const,smul_eq_mul,mul_one] using (star_sum s P x (fun _ => 1)).symm
  have hb : (∑ y, vacant s P x y) + (P.graphStar x).card = s.n*s.t := by
    rw [← ha, ← sum_add_distrib]
    simp only [vacant,Nat.sub_add_cancel (P.pairRows_card x _),sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
  have hc : s.t*(s.n-1)+s.t = s.n*s.t := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel s.vertices,mul_comm]
  have := P.graphStar_bound x
  unfold gap
  omega

theorem vacant_balance (X : Finset (Fin s.n)) :
    (∑ x ∈ X, gap P x) ≤ X.card*(X.card*s.t) + ∑ y ∈ Xᶜ, gap P y := by
  have hb (x) (_ : x ∈ X) : gap P x ≤ X.card*s.t + ∑ y ∈ Xᶜ, vacant s P x y := by
    have hi := sum_le_sum (s := X) fun y _ =>
      (show vacant s P x y ≤ s.t from Nat.sub_le _ _)
    rw [sum_const,smul_eq_mul] at hi
    have := sum_add_sum_compl X (vacant s P x)
    rw [gap_total] at this
    omega
  have hc := sum_le_sum hb
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at hc
  refine hc.trans (Nat.add_le_add_left (sum_le_sum ?_) _)
  intro y hy
  have he := sum_le_sum_of_subset (f := vacant s P y)
    (show X ⊆ univ.erase y from fun x hx =>
      mem_erase.mpr ⟨by rintro rfl; exact (mem_compl.mp hy) hx,mem_univ _⟩)
  have hr := sum_erase_add univ (vacant s P y) (mem_univ y)
  rw [gap_total] at hr
  have hd : vacant s P y y = s.t := by simp [vacant,Instance.pairRows]
  rw [hd] at hr
  refine (le_of_eq (sum_congr rfl ?_)).trans (he.trans (by omega))
  exact fun x _ => by rw [vacant,vacant,P.pairRows_symm]

end
end ListEFL.Near
end NearReverse
