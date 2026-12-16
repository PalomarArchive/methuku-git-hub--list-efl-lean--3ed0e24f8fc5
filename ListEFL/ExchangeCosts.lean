module

public import ListEFL.SpecialRequests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section ExchangeCharge
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {z : V} {k a : ℕ}

/-- An oriented initial trial before testing the route at either end. -/
structure Request (v z : V) (i : I) (d : C) : Prop where
  diff : v ≠ z
  edge : D.edge i = {v,z}
  empty : free M i
  listed : d ∈ D.allowed i
  useful : d ∈ D.useful v

def trigger (k a : ℕ) (z : V) :=
  ∃ S v i d, Route D M allPairs k a S v ∧ free M i ∧
    Trial D S v z i d ∧ vacant D S z d

def charge (k a : ℕ) (z : V) (d : C) :=
  ∃ u, linked D M u z d ∧ record D M allPairs k a u d

def accounted (k : ℕ) (v z : V) (d : C) :=
  charge D M (k+1) 0 z d ∨ trigger D M k 0 z ∨ trigger D M k 0 v ∨
    (¬vacant D M v d ∧ charge D M (k+1) 0 v d)

def preserves (z : V) (d : C) :=
  ∀ j, (j,d) ∈ M → z ∈ D.edge j → (j,d) ∈ S

omit [DecidableEq V] [DecidableEq I] [DecidableEq C] in
theorem guards (h : Legal D M) (z : V) (d : C) :
    ∃ F : Finset V, z ∈ F ∧ F.card ≤ 4 ∧
      ∀ j, (j,d) ∈ M → z ∈ D.edge j → D.edge j ⊆ F := by
  by_cases hz : vacant D M z d
  · exact ⟨{z},by simp,by simp,fun j hj he => (hz j hj he).elim⟩
  unfold vacant at hz
  push Not at hz
  obtain ⟨j,hj,he⟩ := hz
  have hc : (D.edge j).card = 2 := h.pair _ hj
  refine ⟨D.edge j,he,by omega,?_⟩
  intro i hi hx
  have he : i = j := congrArg Prod.fst (h.proper _ hi _ hj z hx he rfl)
  rw [he]

variable [Fintype V] {P : V → V → Prop}

theorem charge_or_trigger (h : Optimum D M) (hr : Route D M P k a S v)
    (ht : Trial D S v z i d) (hi : free M i) (hp : preserves D M S z d)
    (hg : vacant D M z d → vacant D S z d) :
    charge D M (k+1) a z d ∨ trigger D M k a z := by
  have hu := permit D M S hr (Q := allPairs) (fun _ _ _ => trivial)
  by_cases hv : vacant D M z d
  · exact Or.inr ⟨S,v,i,d,hu,hi,ht,hg hv⟩
  unfold vacant at hv
  push Not at hv
  obtain ⟨j,hj,he⟩ := hv
  obtain ⟨u,hs⟩ := ordinary D S (route_state D M S hr h).1.toLegal ht (hp j hj he) he
  exact Or.inl ⟨u,⟨hs.apart.symm,j,hj,hs.old.trans (pair_comm _ _)⟩,
    new_record D M S hu h hs hi hj trivial (Nat.lt_succ_self k) (by simp)⟩

variable (ht : Request D M v z i d)

include ht in
theorem forward (h : Optimum D M) (hr : Route D M P k 0 S v)
    (hd : vacant D S v d) (hi : free S i) (hp : preserves D M S z d)
    (hg : vacant D M z d → ¬vacant D S z d → accounted D M k v z d) :
    accounted D M k v z d := by
  by_cases ha : vacant D M z d → vacant D S z d
  · have he : Trial D S v z i d :=
      ⟨ht.diff,ht.edge,hi,ht.listed,ht.useful,hd,(route_state D M S hr h).2.2⟩
    exact (charge_or_trigger D M S h hr he ht.empty hp ha).imp_right Or.inl
  · push Not at ha
    exact hg ha.1 ha.2

include ht in
theorem backward_charge (h : Optimum D M) (hr : Route D M P k 0 S z)
    (hd : vacant D S z d) (hu : d ∈ D.useful z) (hi : free S i)
    (hp : preserves D M S v d) (hg : vacant D M v d → vacant D S v d) :
    accounted D M k v z d := by
  have he : Trial D S z v i d :=
    ⟨ht.diff.symm,ht.edge.trans (pair_comm _ _),hi,ht.listed,hu,hd,
      (route_state D M S hr h).2.2⟩
  refine Or.inr (Or.inr ?_)
  rcases charge_or_trigger D M S h hr he ht.empty hp hg with ha|ha
  · refine Or.inr ⟨?_,ha⟩
    obtain ⟨u,⟨_,j,hj,hf⟩,_⟩ := ha
    exact fun hv => hv j hj (by simp [hf])
  · exact Or.inl ha

end
end ListEFL.Exchange
end ExchangeCharge

section ExchangeGuard
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {z y : V} {k : ℕ} {F : Finset V} {P : V → V → Prop}
    (ht : Request D M v z i d)
    (hr : Route D M P k 0 S y)
    {b : I} (hs : Step D S y w v b c j c)

def Shelter (P : V → V → Prop) (k : ℕ) (v z : V) (i : I) (d : C) :=
  ∀ y T, Route D M P k 0 T y → free T i ∧ preserves D M T z d ∧
    preserves D M T v d ∧ (vacant D M v d → vacant D T v d)

variable (hz : z ∈ F) (hf : ∀ j, (j,d) ∈ M → z ∈ D.edge j → D.edge j ⊆ F)

include ht hz hf in
theorem protected_path (h : Legal D M) (hp : ∀ a b, P a b → prohibit F v w a b)
    (hc : vacant D M v d → ∀ a b, P a b → a ≠ v)
    (hu : ¬vacant D M v d → linked D M v w d) :
    Shelter D M P k v z i d := by
  intro x T hx
  refine ⟨keep_pair D M T hx ht.empty ht.diff ht.edge
    (fun hh => (hp v z hh).1 hz) (fun hh => (hp z v hh).2.1 rfl),?_,?_,?_⟩
  · intro j hj he
    exact keep_old D M T hx hj fun a b hab h₁ => (hp a b hab).1 (hf j hj he h₁)
  · intro j hj he
    obtain ⟨_,l,hl,hw⟩ := hu (fun hh => hh j hj he)
    have hjl : j = l := congrArg Prod.fst
      (h.proper _ hj _ hl v he (by simp [hw]) rfl)
    refine keep_old D M T hx hj fun a b hab => ?_
    rw [hjl,hw,mem_insert,mem_singleton,not_or]
    exact (hp _ _ hab).2
  · intro hv
    exact keep_vacant D M T v hx hv (fun a b hab =>
      ⟨(hc hv a b hab).symm,(hp a b hab).2.1.symm⟩)

include ht hs in
theorem final_free (hi : free S i) :
    free (change S b c j c) i := by
  intro a ha
  rcases mem_insert.mp ha with he|he
  · have hib : i = b := congrArg Prod.fst he
    have hv : v ∈ D.edge b := by rw [← hib,ht.edge];simp
    exact (show v ∉ D.edge b by simp [hs.edge,hs.different.symm,hs.apart.symm]) hv
  · exact hi _ (mem_erase.mp he).2

include ht hs in
theorem final_preserves (hp : preserves D M S z d) (hd : c = d → z ≠ w) :
    preserves D M (change S b c j c) z d := by
  intro l hl he
  refine mem_insert_of_mem (mem_erase.mpr ⟨?_,hp l hl he⟩)
  intro hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  simp only [hs.old,mem_insert,mem_singleton] at he
  exact he.elim (hd rfl) ht.diff.symm

include hs in
theorem final_vacant (hy : y ≠ z) (hd : c = d → z ≠ w)
    (hz : vacant D S z d) : vacant D (change S b c j c) z d := by
  intro l hl
  rcases mem_insert.mp hl with he|he
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp [hs.edge,hy.symm,hd rfl]
  · exact hz l (mem_erase.mp he).2

end
end ListEFL.Exchange
end ExchangeGuard

section ExchangeBackward
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {z y : V} {k : ℕ} {F : Finset V} {P : V → V → Prop}
    (ht : Request D M v z i d)
    (hr : Route D M P k 0 S y)
    {b : I} (hs : Step D S y w v b c j c)

variable [Fintype V] (hg : Shelter D M P k v z i d)

include ht hr hg in
theorem reverse_gain (h : Optimum D M) (ha : vacant D M z d)
    (hh : ¬vacant D S z d) : accounted D M (k+1) v z d := by
  obtain ⟨T,hT,hu,hv⟩ := gain_prefix D M S z hr ha hh
  obtain ⟨hi,_,hp,he⟩ := hg z T hT
  exact backward_charge D M T ht h
    (extend_limits D M T hT (Nat.le_succ _) le_rfl) hv hu hi hp he

include ht hg in
theorem direct_prefix (h : Optimum D M) (hv : Route D M P k 0 S v)
    (ha : vacant D M v d) : accounted D M (k+1) v z d := by
  obtain ⟨hi,hp,_,he⟩ := hg v S hv
  exact forward D M S ht h (extend_limits D M S hv (Nat.le_succ _) le_rfl)
    (he ha) hi hp (reverse_gain D M S ht hv hg h)

include ht hs hg hr in
theorem final_trial (h : Optimum D M) (hb : free M b) (hj : (j,c) ∈ M)
    (hy : y ≠ z) (hd : c = d → z ≠ w)
    (ha : c = d ∨ vacant D M v d) : accounted D M (k+1) v z d := by
  obtain ⟨hi,hp,_,he⟩ := hg y S hr
  have hv : vacant D (change S b c j c) v d := by
    rcases ha with rfl|ha
    · exact step_free D S hs (route_state D M S hr h).1.toLegal
    · exact vacant_insert D _ _ (vacant_sub D _ _ _ (erase_subset _ _) (he ha))
        (by simp [hs.edge,hs.different.symm,hs.apart.symm])
  have hu : Route D M allPairs (k+1) 0 (change S b c j c) v :=
    .next (permit D M S hr (fun _ _ _ => trivial)) hs hb hj trivial (by omega) (by simp)
  refine forward D M _ ht h hu hv (final_free D M S ht hs hi)
    (final_preserves D M S ht hs hp hd) ?_
  exact fun hz hn => reverse_gain D M S ht hr hg h hz
    (fun hh => hn (final_vacant D S hs hy hd hh))

include ht in
theorem charged_special (h : Optimum D M) (ha : accessible D M k v w d) :
    accounted D M (k+1) v z d := by
  by_cases he : z = w
  · subst z
    obtain ⟨S,y,b,j,_,_,hs,_,hj⟩ := ha ∅ (by simp)
    exact Or.inl ⟨v,⟨hs.apart.symm,j,hj,hs.old.trans (pair_comm _ _)⟩,
      record_mono D M v (access_record D M h ha) (fun _ _ => id) (Nat.le_succ _) le_rfl⟩
  obtain ⟨F,hz,hF,hf⟩ := guards D M h.toLegal z d
  obtain ⟨S,y,b,j,hr,hy,hs,hb,hj⟩ := ha F hF
  have hv : ¬vacant D M v d := fun hh => hh j hj (by simp [hs.old])
  have hh : Shelter D M (prohibit F v w) k v z i d :=
    protected_path D M ht hz hf h.toLegal (w := w) (fun _ _ => id)
      (fun h => (hv h).elim) (fun _ => ⟨hs.apart.symm,j,hj,hs.old.trans (pair_comm _ _)⟩)
  exact final_trial D M S ht hr hs hh h hb hj (fun e => hy (e.symm ▸ hz))
    (fun _ => he) (Or.inl rfl)

include ht in
theorem charged_absent (h : Optimum D M) (ha : accessible D M k v w c)
    (hv : vacant D M v d) : accounted D M (k+1) v z d := by
  obtain ⟨F,hz,hF,hf⟩ := guards D M h.toLegal z d
  obtain ⟨S,y,b,j,hr,hy,hs,hb,hj⟩ := ha F hF
  have hd : c ≠ d := by
    rintro rfl
    exact hv j hj (by simp [hs.old])
  have hh : Shelter D M (stopAt (prohibit F v w) v) k v z i d :=
    protected_path D M ht hz hf h.toLegal (w := w) (fun _ _ h => h.1)
      (fun _ _ _ h => h.2) (fun h => (h hv).elim)
  have hx := (loss D S hs (route_state D M S hr h).1).2.1
  rcases (before_source D M S v hr h hx).2 with ⟨hr',_⟩|⟨T,hr',_⟩
  · exact final_trial D M S ht hr' hs hh h hb hj (fun e => hy (e.symm ▸ hz))
      (fun e => (hd e).elim) (Or.inr hv)
  · exact direct_prefix D M T ht hh h hr' hv

end
end ListEFL.Exchange
end ExchangeBackward

section ExchangeActivate
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

variable [Fintype V]

omit [DecidableEq I] in
theorem receipt {R : V → Finset C} (hl : linked D M u w c) (hc : c ∈ R u)
    : c ∈ arrivals D M R w :=
  mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨hc,hl⟩⟩

theorem trigger_full (h : Optimum D M) (ht : trigger D M k a w) : full D M w := by
  obtain ⟨U,x,i,d,hr,_,hs,hv⟩ := ht
  obtain ⟨ho,hl,_⟩ := route_state D M U hr h
  exact (hl w).symm.trans (blocked D U ho hs hv)

include hr in
theorem produced (h : Optimum D M) (ht : Trial D S v w i c)
    (hi : free M i) (hv : vacant D S w c) {B : Finset C}
    (hp : (j,d) ∈ choices D M S w v B) :
    d ∉ B ∧ ∃ u, linked D M u w d ∧ Step D S v w u i c j d ∧
      record D M allPairs (k+1) (a+1) u d := by
  have ho := (route_state D M S hr h).1
  obtain ⟨hj,hd,u,hs⟩ := release D M S ho.toLegal ht hv (blocked D S ho ht hv) hp
  refine ⟨hd,u,⟨hs.apart.symm,j,hj,hs.old.trans (pair_comm _ _)⟩,hs,?_⟩
  exact new_record D M S (permit D M S hr (fun _ _ _ => trivial)) h hs hi hj
    trivial (Nat.lt_succ_self _) (by split <;> omega)

include hr in
theorem many_produced (h : Optimum D M) (ht : Trial D S v w i c)
    (hi : free M i) (hv : vacant D S w c) (B : Finset C)
    (R : V → Finset C)
    (hR : ∀ j d u, (j,d) ∈ choices D M S w v B → d ∉ B →
      linked D M u w d → Step D S v w u i c j d →
      record D M allPairs (k+1) (a+1) u d → d ∈ R u) :
    D.limit ≤ (arrivals D M R w).card + 1 + k + (towards D S w v).card + B.card := by
  have ho := (route_state D M S hr h).1
  have hf := blocked D S ho ht hv
  have hh : (choices D M S w v B).card ≤ (arrivals D M R w).card := by
    refine card_le_card_of_injOn Prod.snd ?_
      ((incident_inj D S w ho.toLegal).mono (fun _ hp => (mem_sdiff.mp hp).1))
    rintro ⟨j,d⟩ hp
    obtain ⟨hd,u,hl,hs,hc⟩ := produced D M S hr h ht hi hv hp
    exact receipt D M hl (hR j d u hp hd hl hs hc)
  have := choices_size D M S (v := v) ho.toLegal hf B
  have := (changed_size D M S hr).1
  omega

omit [DecidableEq I] in
theorem active_cap (h : Legal D M) (R : V → Finset C) (W : Finset V)
    (hw : ∀ w ∈ W, D.limit ≤ 2*(arrivals D M R w).card) :
    W.card*D.limit ≤ 2*(∑ y, (R y).card) := by
  have hs := sum_le_sum hw
  rw [sum_const,smul_eq_mul,← mul_sum] at hs
  exact hs.trans (Nat.mul_le_mul_left _ ((sum_le_sum_of_subset (subset_univ _)).trans
    (arrival_sum D M h R)))

end
end ListEFL.Exchange
end ExchangeActivate

section NearTriggerNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem trigger_room : (2 * ((1 + ((1 + (5 * (2 * s.routeBlock))) + 1)) + (s.t + (10 * s.irregular)))) ≤ s.loadMax :=
  (((s.num 2).times (((((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 5).times ((s.num 2).times (s.upper 0 1 (28*s.K)))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (28*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 10).times (s.upper 1 1 (8*s.K))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (8*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem crowded_nonempty : 1 ≤ s.crowded :=
  ((s.num 1).lt (s.lower 0 1 (140*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearTriggerNumbers

section NearTriggers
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

theorem parallel_used (h : Legal D S) (hd : x ≠ y) :
    (towards D S y x).card ≤ s.t := by
  refine le_trans (b := (P.pairRows y x).card) ?_ (P.pairRows_card y x)
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    obtain ⟨hi,hx⟩ := mem_filter.mp hp
    obtain ⟨hs,hy⟩ := mem_filter.mp hi
    rw [Instance.pairRows,ite_eq_right hd.symm]
    exact mem_filter.mpr ⟨mem_star.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h.pair p hs⟩,hy⟩,hx⟩
  · intro p hp q hq he
    exact h.row p (mem_filter.mp (mem_filter.mp hp).1).1 q
      (mem_filter.mp (mem_filter.mp hq).1).1 he

include ho in
theorem release_normal (hl : linked D M x y c) (hd : c ∉ avoid s P J y) :
    ¬special s P J H g e M x c := by
  rintro ⟨hn,_,z,he,hh⟩
  have hy := link_unique D M ho.toLegal hl he
  subst z
  have := s.cap_small
  unfold heavyAt at hh
  exact hd (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,by omega⟩)

def normal (x : Fin s.n) := (A x).filter fun c => ¬special s P J H g e M x c

include ho hr in
theorem activation (ht : Trial D S x y i c) (hi : Exchange.free M i)
    (hv : Exchange.vacant D S y c) (hk : 2*(1+k+(s.t+10*s.irregular)) ≤ s.loadMax)
    (hA : ∀ j d u, (j,d) ∈ choices D M S y x (avoid s P J y) →
      linked D M u y d → Step D S x y u i c j d →
      record D M allPairs (k+1) (a+1) u d → d ∈ A u) :
    s.loadMax ≤ 2*(arrivals D M (normal s P J H g e M A) y).card := by
  have hy : y ∉ J.X := ((mem_filter.mp ht.listed).2 y (by change y ∈ (D).edge i;rw [ht.edge];simp)).1
  rw [J.exceptional_eq] at hy
  have hh := avoid_limit s P J (regular P J.L J.C hy).2
  have hg := parallel_used s P J H g e S (route_state D M S hr ho).1.toLegal ht.diff
  have he := many_produced D M S hr ho ht hi hv (avoid s P J y) (normal s P J H g e M A)
    (fun j d u hj hd hl hs hc => mem_filter.mpr
      ⟨hA j d u hj hl hs hc,release_normal s P J H g e M ho hl hd⟩)
  change s.loadMax ≤ _ at he
  omega

def initialNames (x : Fin s.n) :=
  (bank D M x).filter (record D M allPairs (s.reachDepth+2) 1 x)

def started := univ.filter (trigger D M (s.reachDepth+1) 0)

theorem initial_sound :
    Sound D M allPairs (s.reachDepth+2) 1 (initialNames s P J H g e M) :=
  fun _ _ hc => (mem_filter.mp hc).2

include ho in
theorem activated {y} (hy : y ∈ started s P J H g e M) :
    s.loadMax ≤ 2*(arrivals D M (normal s P J H g e M (initialNames s P J H g e M)) y).card := by
  obtain ⟨S,x,i,c,hr,hi,ht,hv⟩ := (mem_filter.mp hy).2
  exact activation s P J H g e M _ ho S hr ht hi hv s.trigger_room
    fun _ _ _ _ _ _ hc => mem_filter.mpr ⟨hc.1,hc⟩

end
end ListEFL.Near
end NearTriggers

section NearStartCounts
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

local notation "A₀" => initialNames s P J H g e M
local notation "W₀" => started s P J H g e M
local notation "E₀" => special s P J H g e M

theorem initial_member (hc : record D M allPairs k a x c)
    (hk : k ≤ s.reachDepth+2) (ha : a ≤ 1) : c ∈ A₀ x :=
  mem_filter.mpr ⟨hc.1,record_mono D M x hc (fun _ _ => id) hk ha⟩

include hq in
theorem includes_special (hb : Benchmark D M r s.rankCount m)
    (hc : E₀ x c) : c ∈ A₀ x :=
  initial_member s P J H g e M (special_record s P J H g R e M hq hb hc)
    (Nat.le_succ _) (Nat.zero_le _)

include hq in
theorem start_large (hb : Benchmark D M r s.rankCount m) :
    s.n < (Exchange.active D M A₀).card + 3*s.nearGap := by
  obtain ⟨L,hL,ha⟩ := initial_expansion s P J H g R e M hq hb
  refine ha.trans_le (Nat.add_le_add_right (card_le_card ?_) _)
  intro x hx
  have hl : L x ⊆ A₀ x := fun c hc =>
    initial_member s P J H g e M (hL x c hc) (by omega) (by decide)
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2
    (Nat.add_le_add_left (card_le_card hl) _)⟩

include ho in
theorem start_full : W₀ ⊆ univ.filter (full D M) := fun _ hy =>
  mem_filter.mpr ⟨mem_univ _,trigger_full D M ho (mem_filter.mp hy).2⟩

include ho in
theorem start_cost : (W₀).card*s.loadMax ≤
    2*(∑ x, (normal s P J H g e M A₀ x).card) :=
  active_cap D M ho.toLegal _ _ (fun _ hy => activated s P J H g e M ho hy)

def supports (x : Fin s.n) := ∃ c, special s P J H g e M x c

def coveredBy (x y : Fin s.n) (c : P.Colour) :=
  c ∈ arrivals D M A y ∨ y ∈ F ∨ x ∈ F ∨
    (special s P J H g e M x c ∧ c ∈ arrivals D M A x)

theorem initial_receipt (hc : charge D M (s.reachDepth+2) 0 y c) :
    c ∈ arrivals D M A₀ y := by
  obtain ⟨u,hl,hc⟩ := hc
  exact receipt D M hl (initial_member s P J H g e M hc le_rfl (Nat.zero_le _))

include hq in
theorem special_charge (hb : Benchmark D M r s.rankCount m)
    (ht : Request D M x y i c)
    (hu : E₀ x c ∨ (supports s P J H g e M x ∧ Exchange.vacant D M x c)) :
    coveredBy s P J H g e M A₀ W₀ x y c := by
  have hh : accounted D M (s.reachDepth+1) x y c := by
    rcases hu with ⟨hc,hr,w,hl,hw⟩|⟨⟨d,hd,hr,w,hl,hw⟩,hv⟩
    · exact charged_special D M ht hb.1
        (special_access s P J H g R e M hq hb hc hr hl hw)
    · exact charged_absent D M ht hb.1
        (special_access s P J H g R e M hq hb hd hr hl hw) hv
  rcases hh with ha|ha|ha|⟨hv,ha⟩
  · exact Or.inl (initial_receipt s P J H g e M ha)
  · exact Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,ha⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_filter.mpr ⟨mem_univ _,ha⟩)))
  · exact Or.inr (Or.inr (Or.inr ⟨hu.resolve_right (fun hh => hv hh.2),
      initial_receipt s P J H g e M ha⟩))

end
end ListEFL.Near
end NearStartCounts

section ExchangeColumns
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable [Fintype V] {P : V → V → Prop} {B : Finset C} {m k t a b h n : ℕ}
    {R : V → Finset C}

def column (R : V → Finset C) (c : C) := univ.filter fun x => c ∈ R x

omit [DecidableEq V] [DecidableEq I] in
theorem column_mem : x ∈ column R c ↔ c ∈ R x := by simp [column]

omit [DecidableEq V] [DecidableEq I] in
theorem column_sum [Fintype C] (R : V → Finset C) :
    ∑ c, (column R c).card = ∑ x, (R x).card :=
  (sum_cards_by_columns univ R univ (fun _ _ => subset_univ _)).symm

theorem column_sub (hs : Sound D M P k a R) (c : C) :
    column R c ⊆ users D M c := by
  intro v hv
  exact mem_filter.mpr ⟨mem_univ _,(mem_inter.mp (hs v c ((column_mem v).mp hv)).1).1⟩

omit [DecidableEq I] in
theorem partner_sub (R : V → Finset C) (c : C) :
    column (arrivals D M R) c ⊆ users D M c := by
  intro w hw
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp ((column_mem w).mp hw)
  obtain ⟨_,j,hj,he⟩ := (mem_filter.mp hu).2
  exact mem_filter.mpr ⟨mem_univ _,(colour_iff D M w).mpr
    (fun hv => hv j hj (by simp [he]))⟩

omit [DecidableEq I] in
theorem arrival_iff : c ∈ arrivals D M R w ↔
    ∃ u, c ∈ R u ∧ linked D M u w c := by
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
    exact ⟨u,mem_filter.mp hu⟩
  · rintro ⟨u,hc,hl⟩
    exact receipt D M hl hc

theorem column_eq (h : Legal D M) (hs : Sound D M P k a R) (c : C) :
    (column (arrivals D M R) c).card = (column R c).card := by
  let T := column R c
  let Q := column (arrivals D M R) c
  have he (x) (hx : x ∈ T) : ∃ w, linked D M x w c := by
    have hg := (mem_inter.mp (hs x c ((column_mem x).mp hx)).1).1
    have hh := (colour_iff D M x).mp hg
    unfold vacant at hh
    push Not at hh
    obtain ⟨j,hj,hx⟩ := hh
    obtain ⟨w,hw,he⟩ := partner D M x h hj hx
    exact ⟨w,hw,j,hj,he⟩
  -- Use the partner map on the subtype, so the empty vertex type is allowed.
  choose f hf using fun x : ↥T => he x x.2
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    have hx := link_flip D M (hf x)
    rw [he] at hx
    exact link_unique D M h hx (link_flip D M (hf y))
  have hq : Q = T.attach.image f := by
    ext w
    constructor
    · intro hw
      obtain ⟨u,hu,hl⟩ := (arrival_iff D M).mp ((column_mem w).mp hw)
      let x : ↥T := ⟨u,(column_mem u).mpr hu⟩
      exact mem_image.mpr ⟨x,mem_attach _ _,link_unique D M h (hf x) hl⟩
    · intro hw
      obtain ⟨u,_,rfl⟩ := mem_image.mp hw
      exact (column_mem _).mpr (receipt D M (hf u) ((column_mem _).mp u.2))
  change Q.card = T.card
  rw [hq,card_image_of_injective _ hi,card_attach]

end
end ListEFL.Exchange
end ExchangeColumns

section ExchangeSavings
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {n t a b k m l N L : ℕ}

variable {V : Type} [DecidableEq V] (Q T U : Finset V) (f : V → ℕ)

omit [DecidableEq V] in
theorem column_discount (h : ∀ x ∈ Q, f x + a ≤ N) :
    ∑ x ∈ Q, f x ≤ Q.card*(N-a) := by
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun x hx => by have := h x hx;omega

theorem common_part (hq : Q ⊆ U) (ht : T ⊆ U) (he : Q.card = T.card)
    (hu : U.card ≤ Q.card+b) (hb : 3*b ≤ U.card) :
    Q.card ≤ 2*(Q ∩ T).card := by
  have h₁ := card_le_card (union_subset hq ht)
  have h₂ := card_union_add_card_inter Q T
  omega

theorem half_saving (h : ∀ x ∈ Q, f x ≤ N)
    (h₁ : ∀ x ∈ Q, x ∈ T → f x + 2*a ≤ N)
    (h₂ : Q.card ≤ 2*(Q ∩ T).card) :
    ∑ x ∈ Q, f x ≤ Q.card*(N-a) := by
  have he (x) (hx : x ∈ Q) : f x + (if x ∈ T then 2*a else 0) ≤ N := by
    split
    next hh => exact h₁ _ hx hh
    · simpa using h x hx
  have hs := sum_le_sum he
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul] at hs
  have hc := Nat.mul_le_mul_right a h₂
  rw [mul_assoc,mul_left_comm 2] at hc
  rw [Nat.mul_sub]
  omega

omit [DecidableEq V] in
theorem global_saving [Fintype V] (h : (∑ x, f x) + L ≤ n*N)
    (hq : Q.card ≤ n) (hc : n ≤ Q.card+2*b)
    (hl : n*a + 2*b*N ≤ L) :
    ∑ x ∈ Q, f x ≤ Q.card*(N-a) := by
  have hs : ∑ x ∈ Q, f x ≤ ∑ x, f x := sum_le_sum_of_subset (subset_univ _)
  have h₁ := Nat.mul_le_mul_right N hc
  have h₂ := Nat.mul_le_mul_right a hq
  rw [add_mul] at h₁
  rw [Nat.mul_sub]
  omega

theorem outside_saving [Fintype V]
    (hq : Q ⊆ U) (ht : T ⊆ U) (he : Q.card = T.card)
    (hn : Fintype.card V = n) (hu : 3*b ≤ U.card)
    (h₀ : (∑ x, f x) + L ≤ n*(t*n))
    (h₁ : ∀ x ∈ T, f x ≤ t*U.card + m)
    (h₂ : n*a + 2*b*(t*n) ≤ L)
    (h₃ : m+2*a ≤ t*b) :
    ∑ x ∈ Q, min (f x) (t*(n-U.card+T.card)) ≤ Q.card*(t*n-a) := by
  have ha : U.card ≤ n := (card_le_univ _).trans_eq hn
  have hb : Q.card ≤ U.card := card_le_card hq
  by_cases hs : T.card+b ≤ U.card
  · refine column_discount _ _ fun x _ => (Nat.add_le_add_right (min_le_right _ _) _).trans ?_
    have := Nat.mul_le_mul_left t (show n-U.card+T.card+b ≤ n by omega)
    rw [mul_add] at this
    omega
  by_cases hz : n ≤ Q.card+2*b
  · exact (sum_le_sum fun _ _ => min_le_left _ _).trans
      (global_saving Q f h₀ (hb.trans ha) hz h₂)
  have hd := Nat.mul_le_mul_left t (show U.card+b ≤ n by omega)
  rw [mul_add] at hd
  refine half_saving Q T _ ?_ ?_ (common_part Q T U hq ht he (by omega) hu)
  · intro x _
    exact (min_le_right _ _).trans (Nat.mul_le_mul_left t (by omega))
  · intro x _ hx
    exact (Nat.add_le_add_right (min_le_left _ _) _).trans (by have := h₁ x hx;omega)

end
end ListEFL.Exchange
end ExchangeSavings

section NearPrices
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

local notation "E₀" => special s P J H g e M
local notation "L₀" => normal s P J H g e M A

def price (x : Fin s.n) (c : P.Colour) :=
  if c ∈ J.C ∨ rareName s P J H g e M c then s.t*s.n-s.gain
  else min (visits P J.L x c)
    (s.t*(s.n - (users D M c).card + (column (L₀) c).card))

theorem gain_le : s.gain ≤ s.cap ∧ 10*s.gain < s.t*s.n := by
  have := s.gain_room
  have hh := s.pair_room
  rw [mul_assoc] at hh
  have := s.cap_small
  omega

theorem palette_saving :
    s.n*s.gain + 2*s.pairGap*(s.t*s.n) ≤ s.popularGap := by
  have h₁ := Nat.mul_le_mul_left s.n s.pair_room
  have h₂ := Nat.mul_le_mul_left s.n (gain_le s).1
  have h₃ := s.palette_room
  linarith only [h₁,h₂,h₃]

include hs in
theorem sound_normal : Sound D M p k a (L₀) :=
  fun x c hc => hs x c (mem_filter.mp hc).1

include hs ho hq in
theorem price_column (ha : a ≤ s.crowded) (c : P.Colour) :
    (∑ x ∈ column (arrivals D M (L₀)) c, price s P J H g e M A x c) ≤
      (column (L₀) c).card * (s.t*s.n-s.gain) := by
  have hl := sound_normal s P J H g e M A hs
  have he := column_eq D M ho.toLegal hl c
  rw [← he]
  by_cases hc : c ∈ J.C ∨ rareName s P J H g e M c
  · simp only [price,ite_eq_left hc,sum_const,smul_eq_mul,le_refl]
  simp only [price,ite_eq_right hc]
  obtain ⟨hn,hu⟩ := not_or.mp hc
  have hb : 3*s.pairGap ≤ (users D M c).card := by
    unfold rareName at hu
    have := s.gap_rare
    omega
  exact outside_saving _ _ _ (fun x => visits P J.L x c) (partner_sub D M _ c)
    (column_sub D M hl c) he (Fintype.card_fin _) hb (J.palette.external c hn)
    (fun x hx => record_visits s P J H g R e M hq ho (hl x c ((column_mem x).mp hx)) ha)
    (palette_saving s) (by have := s.gain_room;omega)

include hs ho hq in
theorem price_sum (ha : a ≤ s.crowded) :
    (∑ c, ∑ x ∈ column (arrivals D M (L₀)) c, price s P J H g e M A x c) ≤
      (∑ x, (L₀ x).card) * (s.t*s.n-s.gain) := by
  have hh := sum_le_sum (s := univ) fun c _ => price_column s P J H g R e M A hq ho hs ha c
  rw [← sum_mul,column_sum] at hh
  exact hh

end
end ListEFL.Near
end NearPrices

section NearDirect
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

def incomingRows (y : Fin s.n) :=
  (P.graphStar y).filter fun i => i ∈ G (far s P y i)

def canSend (x : Fin s.n) (i : P.Row) (c : P.Colour) :=
  c ∈ offers s P J x i ∧ c ∉ remains D M x A

def directRows (y : Fin s.n) (c : P.Colour) :=
  (incomingRows s P G y).filter fun i => canSend s P J H g e M A (far s P y i) i c

def bill (y : Fin s.n) (c : P.Colour) :=
  (directRows s P J H g e M A G y c).card +
    if SP y c then visits P J.L y c else 0

theorem direct_visits (y : Fin s.n) (c : P.Colour) :
    (directRows s P J H g e M A G y c).card ≤ visits P J.L y c := by
  refine card_le_card fun i hi => ?_
  obtain ⟨hi,hc⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_sdiff.mp hc.1).1⟩

theorem common_direct (hc : c ∈ J.C) (y : Fin s.n) :
    (directRows s P J H g e M A G y c).card ≤ s.t*s.n-s.gain := by
  have ht := inactive_size s P J hc
  have := (gain_le s).2
  refine le_trans (card_le_card ?_) ((far_count s P y (inactive_set s P J c)).trans (by omega))
  intro i hi
  obtain ⟨hi,hc'⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,mem_filter.mpr
    ⟨mem_univ _,mem_sdiff.mpr ⟨hc,(mem_sdiff.mp hc'.1).2⟩⟩⟩

theorem external_direct (hc : ¬rareName s P J H g e M c) (y : Fin s.n) :
    (directRows s P J H g e M A G y c).card ≤
    s.t*(s.n - (users D M c).card + (column (LM) c).card) := by
  let U := users D M c
  let T := column (LM) c
  have hb : (Uᶜ ∪ T).card ≤ s.n-U.card+T.card := by
    refine (card_union_le _ _).trans ?_
    rw [card_compl,Fintype.card_fin]
  rw [mul_comm]
  refine le_trans (card_le_card ?_) ((far_count s P y (Uᶜ ∪ T)).trans
    (Nat.mul_le_mul_right _ hb))
  intro i hi
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨(mem_filter.mp hi).1,?_⟩
  by_cases hv : far s P y i ∈ U
  · have hA : c ∈ A (far s P y i) := by
      by_contra hn
      exact ha.2 (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_filter.mp hv).2,
        mem_compl.mpr (mem_sdiff.mp ha.1).2⟩,hn⟩)
    exact mem_union_right _ ((column_mem _).mpr
      (mem_filter.mpr ⟨hA,fun h => hc h.2.1⟩))
  · exact mem_union_left _ (mem_compl.mpr hv)

include hq ho hs in
theorem normal_bill (hS : ∀ y c, SP y c → c ∈ A y) (ha : a ≤ s.crowded) (hA : c ∈ arrivals D M (LM) y) :
    bill s P J H g e M A G y c ≤ price s P J H g e M A y c := by
  obtain ⟨x,hx,hl⟩ := (arrival_iff D M).mp hA
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  have hh := direct_visits s P J H g e M A G y c
  unfold bill price
  by_cases he : c ∈ J.C
  · have ht : ¬SP y c := fun h => h.1 he
    rw [ite_eq_right ht,add_zero,ite_eq_left (Or.inl he)]
    exact common_direct s P J H g e M A G he y
  by_cases hu : rareName s P J H g e M c
  · rw [ite_eq_left (Or.inr hu)]
    have hg := (gain_le s).1
    split
    next hy =>
      have := rare_short s P J H g R e M hq ho (hs y c (hS y c hy)) ha hu
      omega
    · have ht : ¬heavyAt s P J y c := fun h => hn ⟨he,hu,y,hl,h⟩
      unfold heavyAt at ht
      omega
  have ht : ¬SP y c := fun h => hu h.2.1
  rw [ite_eq_right ht,add_zero,ite_eq_right (not_or.mpr ⟨he,hu⟩)]
  exact le_min hh (external_direct s P J H g e M A G hu y)

end
end ListEFL.Near
end NearDirect

section NearBills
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

local notation "costAt" => bill s P J H g e M A G
variable (hS : ∀ y c, special s P J H g e M y c → c ∈ A y)
    (hI : ∀ y, (incomingRows s P G y).card ≤ d)

def exceptionalNames (x : Fin s.n) := (A x).filter (SP x)
local notation "HM" => exceptionalNames s P J H g e M A

def exceptionalCount := ∑ x, (HM x).card
def ordinaryCount := ∑ x, (LM x).card

theorem total_count :
    exceptionalCount s P J H g e M A + ordinaryCount s P J H g e M A = ∑ x, (A x).card := by
  unfold exceptionalCount ordinaryCount
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => card_filter_add_card_filter_not _

include hs in
theorem sound_special : Sound D M p k a (HM) := fun y c hy => hs y c (mem_filter.mp hy).1

include hq ho hs hI in
theorem special_bill (ha : a ≤ s.crowded) (hy : c ∈ arrivals D M (HM) y) :
    costAt y c ≤ d := by
  obtain ⟨x,hx,hl⟩ := (arrival_iff D M).mp hy
  have hn := reverse_regular s P J H g R e M hq ho (hs x c (mem_filter.mp hx).1) ha hl
  rw [bill,ite_eq_right hn,add_zero]
  exact (card_filter_le _ _).trans (hI y)

theorem column_split (c : P.Colour) :
    column (arrivals D M A) c ⊆ column (arrivals D M (HM)) c ∪
      column (arrivals D M (LM)) c := by
  intro y hy
  obtain ⟨x,hx,hl⟩ := (arrival_iff D M).mp ((column_mem y).mp hy)
  by_cases h : SP x c
  · exact mem_union_left _ ((column_mem y).mpr (receipt D M hl (mem_filter.mpr ⟨hx,h⟩)))
  · exact mem_union_right _ ((column_mem y).mpr (receipt D M hl (mem_filter.mpr ⟨hx,h⟩)))

include hq ho hs hS hI in
theorem bill_column (ha : a ≤ s.crowded) (c : P.Colour) :
    (∑ y ∈ column (arrivals D M A) c, costAt y c) ≤
      (column (HM) c).card*d + ∑ y ∈ column (arrivals D M (LM)) c, price s P J H g e M A y c := by
  let T := column (arrivals D M (HM)) c
  let U := column (arrivals D M (LM)) c
  have h₁ : ∑ y ∈ T, costAt y c ≤ (column (HM) c).card*d := by
    rw [← column_eq D M ho.toLegal (sound_special s P J H g e M A hs) c,
      ← smul_eq_mul,← sum_const]
    exact sum_le_sum fun y hy => special_bill s P J H g R e M A hq ho hs G hI ha
      ((column_mem y).mp hy)
  have h₂ := sum_le_sum (s := U) fun y hy =>
    normal_bill s P J H g R e M A hq ho hs G hS ha ((column_mem y).mp hy)
  refine (sum_le_sum_of_subset (column_split s P J H g e M A c)).trans ?_
  refine (Nat.le_add_right _ (∑ y ∈ T ∩ U, costAt y c)).trans ?_
  rw [sum_union_inter]
  exact Nat.add_le_add h₁ h₂

include hq ho hs hS hI in
theorem bill_sum (ha : a ≤ s.crowded) :
    (∑ y, ∑ c ∈ arrivals D M A y, costAt y c) ≤
      exceptionalCount s P J H g e M A * d +
      ordinaryCount s P J H g e M A * (s.t*s.n-s.gain) := by
  have hl := sum_le_sum (s := univ) fun c _ => bill_column s P J H g R e M A hq ho hs G hS hI ha c
  rw [sum_add_distrib,← sum_mul,column_sum] at hl
  have he : (∑ y, ∑ c ∈ arrivals D M A y, costAt y c) =
      ∑ c, ∑ y ∈ column (arrivals D M A) c, costAt y c := by
    simp only [Exchange.column,Finset.sum_filter]
    rw [sum_comm]
    simp only [sum_ite_mem,univ_inter]
  rw [he]
  exact hl.trans (Nat.add_le_add_left (price_sum s P J H g R e M A hq ho hs ha) _)

end
end ListEFL.Near
end NearBills

section NearOriented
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

local notation "costAt" => bill s P J H g e M A G
variable (hS : ∀ y c, special s P J H g e M y c → c ∈ A y)
    (hI : ∀ y, (incomingRows s P G y).card ≤ d)

theorem far_back (hi : i ∈ P.graphStar x) :
    i ∈ P.graphStar (far s P x i) ∧ far s P (far s P x i) i = x := by
  have he := (far_pair s P hi).2
  rw [P.pairRows_symm] at he
  exact on_pair s P he

include hG in
theorem oriented (f : Fin s.n → P.Row → ℕ) :
    (∑ x, ∑ i ∈ G x, f x i) =
      ∑ y, ∑ i ∈ incomingRows s P G y, f (far s P y i) i := by
  have hh := reverse s P (fun x i => if i ∈ G x then f x i else 0)
  simp only [← sum_filter,filter_mem_eq_inter] at hh
  unfold incomingRows
  rw [hh]
  exact sum_congr rfl fun x _ => by rw [inter_eq_right.mpr (hG x)]

def forwardNames (x : Fin s.n) (i : P.Row) :=
  (arrivals D M A (far s P x i)).filter (fun c => canSend s P J H g e M A x i c)

def reverseNames (x : Fin s.n) (i : P.Row) :=
  (arrivals D M A x).filter fun c => SP x c ∧ c ∈ J.L i

include hG in
theorem sent_total :
    (∑ x, ∑ i ∈ G x, (forwardNames s P J H g e M A x i).card) =
    ∑ y, ∑ c ∈ arrivals D M A y, (directRows s P J H g e M A G y c).card := by
  rw [oriented s P G hG]
  refine sum_congr rfl fun y _ => ?_
  have hh (i) (hi : i ∈ incomingRows s P G y) :
      forwardNames s P J H g e M A (far s P y i) i =
        (arrivals D M A y).filter (fun c => canSend s P J H g e M A (far s P y i) i c) := by
    rw [forwardNames,(far_back s P (mem_filter.mp hi).1).2]
  rw [sum_cards_by_columns _ _ (arrivals D M A y)
    (fun i hi => (hh i hi).subset.trans (filter_subset _ _))]
  refine sum_congr rfl fun c hc => congrArg card (filter_congr ?_)
  intro i hi
  rw [hh i hi,mem_filter]
  exact and_iff_right hc

include hG in
theorem returned_total :
    (∑ x, ∑ i ∈ G x, (reverseNames s P J H g e M A x i).card) ≤
    ∑ y, ∑ c ∈ arrivals D M A y, if SP y c then visits P J.L y c else 0 := by
  refine sum_le_sum fun x _ => ?_
  rw [sum_cards_by_columns _ (reverseNames s P J H g e M A x) (arrivals D M A x) (fun _ _ => filter_subset _ _)]
  refine sum_le_sum fun c hc => ?_
  split
  · refine card_le_card fun i hi => ?_
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hG x hi,(mem_filter.mp hh).2.2⟩
  next hn =>
    simp [reverseNames,hc,hn]

include hG in
theorem receipts_total :
    (∑ x, ∑ i ∈ G x, ((forwardNames s P J H g e M A x i).card +
      (reverseNames s P J H g e M A x i).card)) ≤
    ∑ y, ∑ c ∈ arrivals D M A y, costAt y c := by
  simp only [bill,sum_add_distrib]
  rw [sent_total s P J H g e M A G hG]
  exact Nat.add_le_add_left (returned_total s P J H g e M A G hG) _

end
end ListEFL.Near
end NearOriented

section NearBillNumbers
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem activation_room : ((4 * s.uniformLoss) * (s.t * s.n)) ≤ (s.touchError * s.loadMax) :=
  ((((s.num 4).times (s.upper 1 1 (6*s.K))).times (s.tU.times s.nU)).lt ((s.lower 1 1 (1*s.K) (by have := s.depth; omega)).times (s.lower 1 1 (2*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem limit_pos : 1 ≤ s.loadMax :=
  ((s.num 1).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end NearBillNumbers

section NearFullCost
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

local notation "costAt" => bill s P J H g e M A G
variable (hS : ∀ y c, special s P J H g e M y c → c ∈ A y)
    (hI : ∀ y, (incomingRows s P G y).card ≤ d)

variable (T : Fin s.n → P.Row → Finset P.Colour)
    (hT : ∀ x, ∀ i ∈ G x, (T x i).card ≤ s.uniformLoss)
    (hC : ∀ x, ∀ i ∈ G x, ∀ c ∈ T x i,
      canSend s P J H g e M A x i c ∧ coveredBy s P J H g e M A F x (far s P x i) c)
    (hF : ∀ y ∈ F, s.loadMax ≤ 2*(arrivals (market s P J H g e) M
      (normal s P J H g e M A) y).card)

def allowanceAt (x : Fin s.n) := if x ∈ F then s.uniformLoss else 0

theorem allowance_out :
    (∑ x, ∑ _i ∈ P.graphStar x, allowanceAt s F x) ≤ F.card*(s.uniformLoss*(s.t*s.n)) := by
  refine le_trans (b := ∑ x, if x ∈ F then s.uniformLoss*(s.t*s.n) else 0) ?_ ?_
  · refine sum_le_sum fun x _ => ?_
    unfold allowanceAt
    rw [sum_const,smul_eq_mul]
    split
    · rw [mul_comm]
      exact Nat.mul_le_mul_left _ (graph_bound P x)
    · simp
  · rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul]

include hG in
theorem allowance_both :
    (∑ x, ∑ i ∈ G x, (allowanceAt s F x + allowanceAt s F (far s P x i))) ≤
      2*(F.card*(s.uniformLoss*(s.t*s.n))) := by
  refine le_trans (sum_le_sum (fun x _ => sum_le_sum_of_subset (hG x))) ?_
  simp only [sum_add_distrib]
  rw [reverse s P (fun x _ => allowanceAt s F x),two_mul]
  exact Nat.add_le_add (allowance_out s P F) (allowance_out s P F)

include ho hF in
theorem full_saving :
    2*(F.card*(s.uniformLoss*(s.t*s.n))) ≤
      ordinaryCount s P J H g e M A * s.touchError := by
  have hh : F.card*s.loadMax ≤ 2*ordinaryCount s P J H g e M A :=
    active_cap D M ho.toLegal _ F hF
  apply Nat.le_of_mul_le_mul_right _ s.limit_pos
  calc
    _ = 2*(F.card*s.loadMax)*(s.uniformLoss*(s.t*s.n)) := by ring
    _ ≤ 2*(2*ordinaryCount s P J H g e M A)*(s.uniformLoss*(s.t*s.n)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh)
    _ = ordinaryCount s P J H g e M A * (4*s.uniformLoss*(s.t*s.n)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ s.activation_room).trans_eq (by ring)

include hT hC in
theorem charge_row (hi : i ∈ G x) :
    (T x i).card ≤ (forwardNames s P J H g e M A x i).card +
      (reverseNames s P J H g e M A x i).card +
      (allowanceAt s F x + allowanceAt s F (far s P x i)) := by
  by_cases hx : x ∈ F
  · rw [allowanceAt,ite_eq_left hx]
    have := hT x i hi
    omega
  by_cases hy : far s P x i ∈ F
  · simp only [allowanceAt,ite_eq_left hy,ite_eq_right hx]
    have := hT x i hi
    omega
  refine le_trans (b := (forwardNames s P J H g e M A x i ∪
      reverseNames s P J H g e M A x i).card) (card_le_card ?_)
      ((card_union_le _ _).trans (Nat.le_add_right _ _))
  intro c hc
  obtain ⟨hs,hg⟩ := hC x i hi c hc
  rcases hg with h|h|h|⟨he,h⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨h,hs⟩)
  · exact (hy h).elim
  · exact (hx h).elim
  · exact mem_union_right _ (mem_filter.mpr ⟨h,he,(mem_sdiff.mp hs.1).1⟩)

include hq ho hs hS hF hG hI hT hC in
theorem trial_upper (ha : a ≤ s.crowded) :
    (∑ x, ∑ i ∈ G x, (T x i).card) ≤
      exceptionalCount s P J H g e M A * d +
      ordinaryCount s P J H g e M A * (s.t*s.n-s.gain) +
      ordinaryCount s P J H g e M A * s.touchError := by
  have hh := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := G x)
    fun i hi => charge_row s P J H g e M A F G T hT hC (x := x) hi
  have hb := receipts_total s P J H g e M A G hG
  have hf := allowance_both s P F G hG
  simp only [sum_add_distrib] at hh hb hf
  exact hh.trans (Nat.add_le_add
    (hb.trans (bill_sum s P J H g R e M A hq ho hs G hS hI ha))
    (hf.trans (full_saving s P J H g e M A ho F hF)))

end
end ListEFL.Near
end NearFullCost
