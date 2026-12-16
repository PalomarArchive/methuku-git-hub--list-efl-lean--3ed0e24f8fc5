module

public import ListEFL.Reduction
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section ExchangeData
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

/-- A row is available precisely in the colours in `allowed`. A colour
in `useful x` contributes towards the demand at x. -/
structure Data (I V C : Type) where
  edge : I → Finset V
  allowed : I → Finset C
  useful : V → Finset C
  need : V → ℕ
  limit : ℕ

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}

def incident := M.filter fun p => x ∈ D.edge p.1
def usefulAt := (incident D M x).filter fun p => p.2 ∈ D.useful x
def degree := (incident D M x).card
def count := (usefulAt D M x).card
def served := min (D.need x) (count D M x)
def load := degree D M x - served D M x
def shortfall := D.need x - served D M x
def full := load D M x = D.limit
def free (M : Finset (I × C)) (i : I) := ∀ c, (i,c) ∉ M
def vacant (c : C) := ∀ i, (i,c) ∈ M → x ∉ D.edge i
def colours := (incident D M x).image Prod.snd

structure Legal : Prop where
  listed : ∀ p ∈ M, p.2 ∈ D.allowed p.1
  pair : ∀ p ∈ M, (D.edge p.1).card = 2
  row : ∀ p ∈ M, ∀ q ∈ M, p.1 = q.1 → p = q
  proper : ∀ p ∈ M, ∀ q ∈ M, ∀ x ∈ D.edge p.1, x ∈ D.edge q.1 → p.2 = q.2 → p = q

structure Feasible : Prop extends Legal D M where
  bound : ∀ x, load D M x ≤ D.limit

variable [Fintype V]

def score := ∑ y, served D M y

structure Optimum : Prop extends Feasible D M where
  best : ∀ S, Feasible D S → score D S ≤ score D M
  least : ∀ S, Feasible D S → score D S = score D M → M.card ≤ S.card

omit [DecidableEq I] [Fintype V] in
theorem empty : Feasible D ∅ := by
  exact ⟨⟨by simp,by simp,by simp,by simp⟩,by simp [load,degree,incident]⟩

omit [DecidableEq I] in
theorem optimum [Fintype I] [Fintype C] : ∃ M, Optimum D M := by
  let A := (univ : Finset (Finset (I × C))).filter (Feasible D)
  have ha (S : Finset (I × C)) : S ∈ A ↔ Feasible D S := by simp [A]
  obtain ⟨M,hm,hb⟩ := exists_max_image A (fun S => score D S) ⟨∅,(ha _).mpr (empty D)⟩
  let B := A.filter fun S => score D S = score D M
  obtain ⟨U,hu,hl⟩ := exists_min_image B card ⟨M,mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨hs,he⟩ := mem_filter.mp hu
  refine ⟨U,(ha _).mp hs,fun S hS => (hb S ((ha S).mpr hS)).trans_eq he.symm,?_⟩
  exact fun S hS h => hl _ (mem_filter.mpr ⟨(ha _).mpr hS,h.trans he⟩)

end
end ListEFL.Exchange
end ExchangeData

section ExchangeBalance
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}

omit [DecidableEq I] in
theorem count_le : count D M x ≤ degree D M x := card_filter_le _ _

omit [DecidableEq I] in
theorem serve_le : served D M x ≤ degree D M x :=
  (min_le_right _ _).trans (count_le D M x)

omit [DecidableEq I] in
theorem balance : served D M x + load D M x = degree D M x :=
  Nat.add_sub_of_le (serve_le D M x)

omit [DecidableEq I] in
theorem target : served D M x + shortfall D M x = D.need x :=
  Nat.add_sub_of_le (min_le_left _ _)

omit [DecidableEq I] [DecidableEq C] in
theorem degree_sum [Fintype V] (h : Legal D M) :
    ∑ x, degree D M x = 2*M.card := by
  have he := sum_cards_by_columns M (fun p => D.edge p.1) univ (fun _ _ => subset_univ _)
  rw [sum_congr rfl h.pair, sum_const,smul_eq_mul,mul_comm] at he
  exact he.symm

omit [DecidableEq I] in
theorem load_sum [Fintype V] (h : Legal D M) :
    score D M + ∑ x, load D M x = 2*M.card := by
  rw [score, ← sum_add_distrib]
  exact (sum_congr rfl fun x _ => balance D M x).trans (degree_sum D M h)

omit [DecidableEq I] in
theorem optimum_transfer [Fintype V] (h : Optimum D M) (hs : Feasible D S)
    (he : score D M ≤ score D S) (hc : S.card ≤ M.card) :
    Optimum D S ∧ score D M = score D S ∧ M.card = S.card := by
  have ha := le_antisymm he (h.best S hs)
  have hb := le_antisymm (h.least S hs ha.symm) hc
  refine ⟨⟨hs,fun T ht => (h.best T ht).trans he,?_⟩,ha,hb⟩
  exact fun T ht he => hc.trans (h.least T ht (he.trans ha.symm))

omit [DecidableEq I] in
theorem load_transfer [Fintype V] (h : Optimum D M) (hs : Legal D S)
    (hc : M.card = S.card) (hl : ∀ x, load D S x ≤ load D M x) :
    Optimum D S ∧ ∀ x, load D S x = load D M x := by
  have hf : Feasible D S := ⟨hs,fun y => (hl y).trans (h.bound y)⟩
  have h₁ := load_sum D M h.toLegal
  have h₂ := load_sum D S hs
  have h₃ := sum_le_sum (s := univ) fun x _ => hl x
  obtain ⟨ho,he,_⟩ := optimum_transfer D M S h hf (by omega) hc.ge
  have h₄ : (∑ x, load D S x) = ∑ x, load D M x := by omega
  exact ⟨ho,fun x => (sum_eq_sum_iff_of_le (fun y _ => hl y)).mp h₄ x (mem_univ _)⟩

end
end ListEFL.Exchange
end ExchangeBalance

section ExchangeErase
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}

variable (e : I × C)

omit [DecidableEq V] [DecidableEq I] [DecidableEq C] in
theorem legal_sub (h : Legal D M) (hs : S ⊆ M) : Legal D S :=
  ⟨fun p hp => h.listed p (hs hp),fun p hp => h.pair p (hs hp),
    fun p hp q hq => h.row p (hs hp) q (hs hq),
    fun p hp q hq => h.proper p (hs hp) q (hs hq)⟩

theorem degree_insert (hn : e ∉ M) :
    degree D (insert e M) x = degree D M x + if x ∈ D.edge e.1 then 1 else 0 := by
  have hs : e ∉ incident D M x := fun h => hn (mem_filter.mp h).1
  unfold incident at hs
  by_cases hx : x ∈ D.edge e.1 <;> simp only [degree,incident,filter_insert,hx,ite_true,ite_false,
    card_insert_of_notMem hs,add_zero]

theorem count_insert (hn : e ∉ M) :
    count D (insert e M) x =
      count D M x + if x ∈ D.edge e.1 ∧ e.2 ∈ D.useful x then 1 else 0 := by
  have hs : e ∉ usefulAt D M x := fun h => hn (mem_filter.mp (mem_filter.mp h).1).1
  unfold usefulAt incident at hs
  by_cases hx : x ∈ D.edge e.1 <;> by_cases hg : e.2 ∈ D.useful x <;>
    simp [count,usefulAt,incident,filter_insert,hx,hg,hs]

theorem degree_erase (he : e ∈ M) :
    degree D M x = degree D (M.erase e) x + if x ∈ D.edge e.1 then 1 else 0 := by
  simpa only [insert_erase he] using degree_insert D (M.erase e) x e (notMem_erase _ _)

theorem count_erase (he : e ∈ M) :
    count D M x = count D (M.erase e) x +
      if x ∈ D.edge e.1 ∧ e.2 ∈ D.useful x then 1 else 0 := by
  simpa only [insert_erase he] using count_insert D (M.erase e) x e (notMem_erase _ _)

theorem load_erase (he : e ∈ M) :
    load D (M.erase e) x ≤ load D M x := by
  have hd := degree_erase D M x e he
  have hc := count_erase D M x e he
  unfold load served
  split at hd <;> split at hc <;> simp_all only [not_true_eq_false, false_and] <;> omega

theorem feasible_erase (h : Feasible D M) (he : e ∈ M) :
    Feasible D (M.erase e) :=
  ⟨legal_sub D M _ h.toLegal (erase_subset _ _),fun x => (load_erase D M x e he).trans (h.bound x)⟩

end
end ListEFL.Exchange
end ExchangeErase

section ExchangeMinimal
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}

def responsible := if count D M x ≤ D.need x then usefulAt D M x else ∅

omit [DecidableEq I] in
theorem responsible_size : (responsible D M x).card ≤ served D M x := by
  unfold responsible served count
  split
  · omega
  · simp

variable [Fintype V]

theorem credited (h : Optimum D M) {e : I × C} (he : e ∈ M) :
    ∃ x, e ∈ responsible D M x := by
  by_contra! hn
  have hr (x : V) : served D M x ≤ served D (M.erase e) x := by
    have hh := count_erase D M x e he
    unfold served
    split at hh
    next hx =>
      have hb : ¬count D M x ≤ D.need x := by
        intro hc
        apply hn x
        rw [responsible,ite_eq_left hc]
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,hx.1⟩,hx.2⟩
      omega
    · omega
  have hf := feasible_erase D M e h.toFeasible he
  have hg : score D M ≤ score D (M.erase e) := sum_le_sum fun x _ => hr x
  exact (card_erase_lt_of_mem he).not_ge (h.least _ hf (le_antisymm (h.best _ hf) hg))

theorem paid (h : Optimum D M) {e : I × C} (he : e ∈ M) :
    ∃ x ∈ D.edge e.1, e.2 ∈ D.useful x ∧ count D M x ≤ D.need x := by
  obtain ⟨x,hx⟩ := credited D M h he
  unfold responsible at hx
  split at hx
  next hc => exact ⟨x,(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2,hc⟩
  · simp at hx

theorem size_bound (h : Optimum D M) : M.card ≤ score D M := by
  have hs : M ⊆ univ.biUnion (responsible D M) := by
    intro e he
    obtain ⟨x,hx⟩ := credited D M h he
    exact mem_biUnion.mpr ⟨x,mem_univ _,hx⟩
  exact (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_sum fun x _ => responsible_size D M x))

omit [DecidableEq I] in
theorem score_bound : score D M ≤ ∑ x, D.need x :=
  sum_le_sum fun _ _ => min_le_left _ _

omit [DecidableEq I] [Fintype V] in
theorem degree_bound (h : Feasible D M) :
    degree D M x ≤ D.need x + D.limit := by
  rw [← balance]
  exact Nat.add_le_add (min_le_left _ _) (h.bound x)

theorem full_bound (h : Optimum D M) :
    (univ.filter (full D M)).card*D.limit ≤ ∑ x, D.need x := by
  have hl : (univ.filter (full D M)).card*D.limit ≤ ∑ x, load D M x := by
    have he : ∑ x ∈ univ.filter (full D M), load D M x =
        (univ.filter (full D M)).card*D.limit := by
      rw [sum_congr rfl (show ∀ x ∈ univ.filter (full D M), load D M x = D.limit from
        fun x hx => (mem_filter.mp hx).2),sum_const,smul_eq_mul]
    exact he.ge.trans (sum_le_sum_of_subset (filter_subset _ _))
  have h₁ := size_bound D M h
  have h₂ := load_sum D M h.toLegal
  have h₃ := score_bound D M
  omega

end
end ListEFL.Exchange
end ExchangeMinimal

section ExchangeTrial
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

structure Trial (v w : V) (i : I) (c : C) : Prop where
  diff : v ≠ w
  edge : D.edge i = {v,w}
  empty : free M i
  listed : c ∈ D.allowed i
  useful : c ∈ D.useful v
  absent : vacant D M v c
  need : count D M v < D.need v

omit [DecidableEq V] [DecidableEq C] [DecidableEq I] in
theorem vacant_sub (hs : S ⊆ M) (h : vacant D M x c) : vacant D S x c :=
  fun _ hi => h _ (hs hi)

omit [DecidableEq V] [DecidableEq C] [DecidableEq I] in
theorem free_sub (hs : S ⊆ M) (h : free M i) : free S i := fun _ hi => h _ (hs hi)

theorem legal_insert (h : Legal D M) (hv : v ≠ w) (hi : D.edge i = {v,w})
    (hl : c ∈ D.allowed i) (hf : free M i)
    (ha : vacant D M v c) (hb : vacant D M w c) :
    Legal D (insert (i,c) M) := by
  have aux (p : I × C) (hp : p ∈ M) (x) (hx : x ∈ D.edge i) (hy : x ∈ D.edge p.1) :
      c ≠ p.2 := by
    rintro rfl
    rw [hi] at hx
    rcases mem_insert.mp hx with rfl|he
    · exact ha _ hp hy
    · rw [mem_singleton.mp he] at hy
      exact hb _ hp hy
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hl
    · exact h.listed _ hp
  · intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · exact hi ▸ card_pair hv
    · exact h.pair _ hp
  · rintro ⟨k,a⟩ hk ⟨l,b⟩ hl he
    change k = l at he
    subst l
    rcases mem_insert.mp hk with he|hk <;> rcases mem_insert.mp hl with he'|hl
    · exact he.trans he'.symm
    · have : k = i := congrArg Prod.fst he
      exact (hf b (this ▸ hl)).elim
    · have : k = i := congrArg Prod.fst he'
      exact (hf a (this ▸ hk)).elim
    · exact h.row _ hk _ hl rfl
  · intro p hp q hq x hx hy he
    rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
    · rfl
    · exact (aux _ hq x hx hy he).elim
    · exact (aux _ hp x hy hx he.symm).elim
    · exact h.proper _ hp _ hq x hx hy he

end
end ListEFL.Exchange
end ExchangeTrial

section ExchangeBlocked
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

theorem blocked [Fintype V] (h : Optimum D M) (ht : Trial D M v w i c) (hv : vacant D M w c) :
    full D M w := by
  by_contra hn
  let S := insert (i,c) M
  have hl : Legal D S := legal_insert D M h.toLegal ht.diff ht.edge ht.listed ht.empty ht.absent hv
  have hc (x) : count D S x = count D M x +
      if (x = v ∨ x = w) ∧ c ∈ D.useful x then 1 else 0 := by
    simpa only [ht.edge,mem_insert,mem_singleton] using count_insert D M x (i,c) (ht.empty c)
  have hd (x) : degree D S x = degree D M x + if x = v ∨ x = w then 1 else 0 := by
    simpa only [ht.edge,mem_insert,mem_singleton] using degree_insert D M x (i,c) (ht.empty c)
  have hm (x) : served D M x ≤ served D S x := by
    unfold served
    rw [hc]
    exact min_le_min le_rfl (Nat.le_add_right _ _)
  have hs : served D M v < served D S v := by
    rw [served,served,hc,ite_eq_left ⟨Or.inl rfl,ht.useful⟩]
    have := ht.need
    omega
  have hf : Feasible D S := by
    refine ⟨hl,fun x => ?_⟩
    have := hm x
    have hb := h.bound x
    have h₁ := balance D M x
    have h₂ := balance D S x
    rw [hd] at h₂
    split at h₂
    next h =>
      rcases h with rfl|rfl
      · omega
      · unfold full at hn
        omega
    · omega
  have hh : score D M < score D S :=
    sum_lt_sum (fun x _ => hm x) ⟨v,mem_univ _,hs⟩
  exact (h.best S hf).not_gt hh

omit [DecidableEq V] in
theorem vacant_erase (h : Legal D M) (hj : (j,d) ∈ M) (hx : x ∈ D.edge j) :
    vacant D (M.erase (j,d)) x d := by
  intro i hi hy
  obtain ⟨hn,hi⟩ := mem_erase.mp hi
  exact hn (h.proper _ hi _ hj x hy hx rfl)

omit [DecidableEq V] in
theorem vacant_insert (h : vacant D M x d) (hx : x ∉ D.edge i) :
    vacant D (insert (i,c) M) x d := by
  intro j hj
  rcases mem_insert.mp hj with he|hj
  · have he' : j = i := congrArg Prod.fst he
    rwa [he']
  · exact h j hj

end
end ListEFL.Exchange
end ExchangeBlocked

section ExchangeStep
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

def change (i : I) (c : C) (j : I) (d : C) :=
  insert (i,c) (M.erase (j,d))

/-- Replace the row wu by vw. When changing its colour, the receiver
can release a useful colour only with a surplus of at least two. -/
structure Step (v w u : V) (i : I) (c : C) (j : I) (d : C) : Prop
    extends Trial D M v w i c where
  present : (j,d) ∈ M
  old : D.edge j = {w,u}
  apart : w ≠ u
  different : v ≠ u
  mode : c = d ∨ (vacant D M w c ∧ full D M w ∧
    (d ∉ D.useful w ∨ D.need w + 1 < count D M w))

variable (hs : Step D M v w u i c j d)

include hs in
theorem step_legal (h : Legal D M) : Legal D (change M i c j d) := by
  have hf := free_sub M (M.erase (j,d)) (erase_subset _ _) hs.empty
  refine legal_insert D _ (legal_sub D M _ h (erase_subset _ _)) hs.diff hs.edge
    hs.listed hf (vacant_sub D M _ v (erase_subset _ _) hs.absent) ?_
  rcases hs.mode with he|hh
  · rw [he]
    exact vacant_erase D M w h hs.present (by rw [hs.old];simp)
  · exact vacant_sub D M _ w (erase_subset _ _) hh.1

include hs in
theorem step_size : (change M i c j d).card = M.card := by
  have hn : (i,c) ∉ M.erase (j,d) := fun h => hs.empty c (mem_erase.mp h).2
  rw [change,card_insert_of_notMem hn,card_erase_add_one hs.present]

include hs in
theorem step_degree :
    degree D (change M i c j d) x + (if x = u then 1 else 0) =
      degree D M x + (if x = v then 1 else 0) := by
  have hn : (i,c) ∉ M.erase (j,d) := fun h => hs.empty c (mem_erase.mp h).2
  rw [change,degree_insert _ _ _ _ hn, degree_erase D M x _ hs.present]
  simp only [hs.edge,hs.old,mem_insert,mem_singleton]
  have := hs.diff
  have := hs.apart
  split_ifs <;> grind

include hs in
theorem step_count :
    count D (change M i c j d) x +
        (if (x = w ∨ x = u) ∧ d ∈ D.useful x then 1 else 0) =
      count D M x + (if (x = v ∨ x = w) ∧ c ∈ D.useful x then 1 else 0) := by
  have hn : (i,c) ∉ M.erase (j,d) := fun h => hs.empty c (mem_erase.mp h).2
  rw [change,count_insert _ _ _ _ hn, count_erase D M x _ hs.present]
  simp only [hs.edge,hs.old,mem_insert,mem_singleton]
  omega

include hs in
theorem step_free (h : Legal D M) : vacant D (change M i c j d) u d := by
  refine vacant_insert D _ _ (vacant_erase D M u h hs.present (by rw [hs.old];simp)) ?_
  simp only [hs.edge,mem_insert,mem_singleton,not_or]
  exact ⟨hs.different.symm,hs.apart.symm⟩

end
end ListEFL.Exchange
end ExchangeStep

section ExchangeMove
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable (hs : Step D M v w u i c j d)

include hs in
theorem receiver_gain :
    served D M w ≤ served D (change M i c j d) w := by
  have he := step_count D M w hs
  simp only [true_or,or_true,true_and] at he
  unfold served
  rcases hs.mode with ha|⟨_,_,hb⟩
  · subst c
    rw [Nat.add_right_cancel he]
  · rcases hb with hb|hb
    · rw [ite_eq_right hb] at he
      omega
    · split_ifs at he <;> omega

include hs in
theorem source_gain :
    served D (change M i c j d) v = served D M v + 1 := by
  have he := step_count D M v hs
  simp only [hs.diff,hs.different,hs.useful,true_or,false_or,false_and,true_and,
    ite_false,ite_true] at he
  have := hs.need
  unfold served
  omega

include hs in
theorem no_increase : load D (change M i c j d) x ≤ load D M x := by
  have h₁ := step_degree D M x hs
  have h₂ := step_count D M x hs
  have h₃ := balance D M x
  have h₄ := balance D (change M i c j d) x
  by_cases hv : x = v
  · subst x
    have := source_gain D M hs
    rw [ite_eq_right hs.different,ite_eq_left rfl] at h₁
    omega
  by_cases hw : x = w
  · subst x
    have := receiver_gain D M hs
    rw [ite_eq_right hs.apart,ite_eq_right hv] at h₁
    omega
  simp only [hw,hv,false_or,false_and,ite_false] at h₁ h₂
  unfold served at *
  split at h₁ <;> split at h₂ <;> grind

variable [Fintype V]

include hs in
theorem move (h : Optimum D M) :
    Optimum D (change M i c j d) ∧
      ∀ x, load D (change M i c j d) x = load D M x :=
  load_transfer D M _ h (step_legal D M hs h.toLegal) (step_size D M hs).symm
    (fun y => no_increase D M y hs)

include hs in
theorem move_balance (h : Optimum D M) :
    served D (change M i c j d) x + (if x = u then 1 else 0) =
      served D M x + (if x = v then 1 else 0) := by
  have h₁ := step_degree D M x hs
  have h₂ := (move D M hs h).2 x
  have h₃ := balance D M x
  have h₄ := balance D (change M i c j d) x
  omega

end
end ListEFL.Exchange
end ExchangeMove

section ExchangeRecord
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable (hs : Step D M v w u i c j d)

variable [Fintype V]

include hs in
theorem loss (h : Optimum D M) :
    d ∈ D.useful u ∧ count D M u ≤ D.need u ∧
      count D (change M i c j d) u < D.need u ∧ vacant D (change M i c j d) u d := by
  have he := move_balance D M u hs h
  have hc := step_count D M u hs
  simp only [hs.different.symm,hs.apart.symm,or_true,false_or,false_and,true_and,
    ite_true,ite_false] at he hc
  unfold served at he
  refine ⟨?_,?_,?_,step_free D M hs h.toLegal⟩
  · by_contra hn
    rw [ite_eq_right hn] at hc
    omega
  · split at hc <;> omega
  · omega

include hs in
theorem receiver_back (h : Optimum D M) (hb : count D (change M i c j d) w ≤ D.need w) :
    count D M w ≤ D.need w ∧
      ∀ b ∈ D.useful w, vacant D M w b → vacant D (change M i c j d) w b := by
  have he := move_balance D M w hs h
  have hc := step_count D M w hs
  simp only [hs.diff.symm,hs.apart,or_true,true_or,true_and,ite_false] at he hc
  unfold served at he
  have hv : c ∈ D.useful w → ¬vacant D M w c := by
    intro hu ha
    rcases hs.mode with rfl|⟨_,_,hn⟩
    · exact ha j hs.present (by rw [hs.old];simp)
    rw [ite_eq_left hu] at hc
    rcases hn with hn|hn
    · rw [ite_eq_right hn] at hc
      omega
    · split at hc <;> omega
  constructor
  · by_cases hu : c ∈ D.useful w
    · rw [ite_eq_left hu] at hc
      split at hc <;> omega
    rw [ite_eq_right hu] at hc
    rcases hs.mode with hcd|⟨_,_,hn⟩
    · rw [ite_eq_right (show d ∉ D.useful w by rwa [← hcd])] at hc
      omega
    rcases hn with hn|hn
    · rw [ite_eq_right hn] at hc
      omega
    · split at hc <;> omega
  · intro b hu ha k hk
    rcases mem_insert.mp hk with hk|hk
    · have hbc : b = c := congrArg Prod.snd hk
      subst b
      exact (hv hu ha).elim
    · exact ha _ (mem_erase.mp hk).2

include hs in
theorem backward (h : Optimum D M) (hx : x ≠ v)
    (hb : count D (change M i c j d) x ≤ D.need x) :
    count D M x ≤ D.need x ∧
      ∀ b ∈ D.useful x, vacant D M x b → vacant D (change M i c j d) x b := by
  by_cases hw : x = w
  · subst x
    exact receiver_back D M hs h hb
  refine ⟨?_,fun _ _ ha => vacant_insert D _ x (vacant_sub D M _ x
    (erase_subset _ _) ha) (by simp [hs.edge,hx,hw])⟩
  by_cases hu : x = u
  · subst x
    exact (loss D M hs h).2.1
  have hc := step_count D M x hs
  simp only [hx,hw,hu,false_or,false_and,ite_false] at hc
  omega

end
end ListEFL.Exchange
end ExchangeRecord

section ExchangePartner
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

omit [DecidableEq C] [DecidableEq I] in
theorem partner (h : Legal D M) (hp : (i,c) ∈ M) (hx : x ∈ D.edge i) :
    ∃ y, x ≠ y ∧ D.edge i = {x,y} := by
  obtain ⟨a,b,hn,he⟩ := card_eq_two.mp (h.pair (i,c) hp)
  change D.edge i = {a,b} at he
  rw [he,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨b,hn,he⟩
  · exact ⟨a,hn.symm,he.trans (pair_comm _ _)⟩

omit [DecidableEq I] [DecidableEq C] in
theorem partner_eq (h : Legal D M) (hi : (i,c) ∈ M) (he : D.edge i = {v,w}) (hn : v ≠ w)
    (hj : (j,c) ∈ M) (hf : D.edge j = {v,u}) : w = u := by
  have hij : i = j := congrArg Prod.fst
    (h.proper _ hi _ hj v (by simp [he]) (by simp [hf]) rfl)
  have hw : w ∈ D.edge i := by simp [he]
  rw [hij,hf,mem_insert,mem_singleton] at hw
  exact hw.resolve_left hn.symm

omit [DecidableEq I] [DecidableEq C] in
theorem incident_inj (h : Legal D M) : Set.InjOn (Prod.snd : I × C → C) (incident D M x : Set (I × C)) := by
  intro p hp q hq he
  obtain ⟨hp,hx⟩ := mem_filter.mp hp
  obtain ⟨hq,hy⟩ := mem_filter.mp hq
  exact h.proper p hp q hq x hx hy he

omit [DecidableEq I] in
theorem colour_iff : c ∈ colours D M x ↔ ¬vacant D M x c := by
  constructor
  · intro hc hv
    obtain ⟨⟨i,d⟩,hi,hc⟩ := mem_image.mp hc
    change d = c at hc
    subst d
    exact hv i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  · intro hh
    unfold vacant at hh
    push Not at hh
    obtain ⟨i,hp,hx⟩ := hh
    exact mem_image.mpr ⟨(i,c),mem_filter.mpr ⟨hp,hx⟩,rfl⟩

def bank := (colours D M x) ∩ D.useful x

omit [DecidableEq I] in
theorem bank_size (h : Legal D M) : (bank D M x).card = count D M x := by
  have he : bank D M x = (usefulAt D M x).image Prod.snd := by
    ext c
    simp only [bank,usefulAt,colours,mem_inter,mem_image,mem_filter]
    grind
  rw [he]
  exact card_image_of_injOn ((incident_inj D M x h).mono
    (fun _ hp => (mem_filter.mp hp).1))

omit [DecidableEq I] in
theorem ordinary (h : Legal D M) (ht : Trial D M v w i c)
    (hj : (j,c) ∈ M) (hw : w ∈ D.edge j) :
    ∃ u, Step D M v w u i c j c := by
  obtain ⟨u,hn,he⟩ := partner D M w h hj hw
  exact ⟨u,ht,hj,he,hn,fun hv => ht.absent j hj (by simp [he,hv]),Or.inl rfl⟩

end
end ListEFL.Exchange
end ExchangePartner

section ExchangeFull
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

/-- Rows of the current assignment S at w whose loss is disallowed
because of the number of useful colours there. -/
def retained := if count D S x ≤ D.need x + 1 then usefulAt D S x else ∅

omit [DecidableEq I] in
theorem retained_size : (retained D S x).card ≤ served D S x + 1 := by
  unfold retained served count
  split
  · omega
  · simp

def towards (v : V) := (incident D S x).filter fun p => v ∈ D.edge p.1
def excluded (B : Finset C) := (incident D S x).filter fun p => p.2 ∈ B

omit [DecidableEq I] in
theorem excluded_size (h : Legal D S) (B : Finset C) : (excluded D S x B).card ≤ B.card := by
  have hs : (excluded D S x B).image Prod.snd ⊆ B := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hp).2
  have he : ((excluded D S x B).image Prod.snd).card = (excluded D S x B).card :=
    card_image_of_injOn ((incident_inj D S x h).mono (fun _ hp => (mem_filter.mp hp).1))
  exact he.ge.trans (card_le_card hs)

/-- The unaltered rows available for a move at a full receiver. B contains
the colours which may not be released there. -/
def choices (v : V) (B : Finset C) :=
  incident D S x \ (retained D S x ∪ (S \ M) ∪ towards D S x v ∪ excluded D S x B)

theorem choices_size (h : Legal D S) (hf : full D S w) (B : Finset C) :
    D.limit ≤ (choices D M S w v B).card + 1 + (S \ M).card +
      (towards D S w v).card + B.card := by
  have h₁ := retained_size D S w
  have h₂ := excluded_size D S w h B
  have h₃ := balance D S w
  unfold full at hf
  let U := retained D S w ∪ (S \ M)
  let W := U ∪ towards D S w v
  have h₄ : U.card ≤ (retained D S w).card + (S \ M).card := card_union_le _ _
  have h₅ : W.card ≤ U.card + (towards D S w v).card := card_union_le _ _
  have h₆ := card_union_le W (excluded D S w B)
  have h₇ : degree D S w ≤ (choices D M S w v B).card + (W ∪ excluded D S w B).card :=
    (card_sdiff_add_card_inter (incident D S w) (W ∪ excluded D S w B)).ge.trans
      (Nat.add_le_add_left (card_le_card inter_subset_right) _)
  omega

theorem release (h : Legal D S) (ht : Trial D S v w i c) (hv : vacant D S w c)
    (hf : full D S w) {B : Finset C} (hj : (j,d) ∈ choices D M S w v B) :
    (j,d) ∈ M ∧ d ∉ B ∧ ∃ u, Step D S v w u i c j d := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
  simp only [mem_union,not_or] at hb
  obtain ⟨hp,hw⟩ := mem_filter.mp ha
  obtain ⟨u,hn,he⟩ := partner D S w h hp hw
  refine ⟨Classical.byContradiction fun hh => hb.1.1.2 (mem_sdiff.mpr ⟨hp,hh⟩),
    fun hh => hb.2 (mem_filter.mpr ⟨ha,hh⟩),u,ht,hp,he,hn,?_,Or.inr ⟨hv,hf,?_⟩⟩
  · intro hh
    exact hb.1.2 (mem_filter.mpr ⟨ha,show v ∈ D.edge j by simp [he,hh]⟩)
  · by_cases hc : count D S w ≤ D.need w + 1
    · left
      intro hd
      apply hb.1.1.1
      rw [retained,ite_eq_left hc]
      exact mem_filter.mpr ⟨ha,hd⟩
    · exact Or.inr (lt_of_not_ge hc)

end
end ListEFL.Exchange
end ExchangeFull

section ExchangeRoute
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

/-- A route starts at any deficient root. P specifies the permitted
source–receiver pairs. The two budgets bound its length and the number
of steps on which the colour changes. -/
inductive Route (P : V → V → Prop) :
    ℕ → ℕ → Finset (I × C) → V → Prop where
  | root {r k a} (h : count D M r < D.need r) : Route P k a M r
  | next {v w u : V} {i j : I} {c d : C} {S : Finset (I × C)} {n b k a : ℕ}
      (prior : Route P n b S v)
      (step : Step D S v w u i c j d) (initial : free M i) (unchanged : (j,d) ∈ M)
      (allowed : P v w) (length : n < k) (cost : b + (if c = d then 0 else 1) ≤ a) :
      Route P k a (change S i c j d) u

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

include hr in
theorem extend_limits (hl : k ≤ l) (hb : a ≤ b) : Route D M P l b S v := by
  cases hr with
  | root h => exact .root h
  | next ht hs hf hu hp hn ha =>
    exact .next ht hs hf hu hp (hn.trans_le hl) (ha.trans hb)

include hr in
theorem permit (hp : ∀ y z, P y z → Q y z) : Route D M Q k a S v := by
  induction hr with
  | root h => exact .root h
  | next _ hs hf hu hq hn ha ih =>
    exact .next ih hs hf hu (hp _ _ hq) hn ha

variable [Fintype V]

include hr in
theorem route_state (h : Optimum D M) :
    Optimum D S ∧ (∀ x, load D S x = load D M x) ∧ count D S v < D.need v := by
  induction hr with
  | root hh => exact ⟨h,fun _ => rfl,hh⟩
  | next _ hs _ _ _ _ _ ih =>
    obtain ⟨ho,hl⟩ := move D _ hs ih.1
    exact ⟨ho,fun x => (hl x).trans (ih.2.1 x),(loss D _ hs ih.1).2.2.1⟩

def stopAt (P : V → V → Prop) (x v w : V) := P v w ∧ v ≠ x

include hr in
theorem before_source (h : Optimum D M) (hx : count D S x ≤ D.need x) :
    count D M x ≤ D.need x ∧
    ((Route D M (stopAt P x) k a S v ∧
        ∀ b ∈ D.useful x, vacant D M x b → vacant D S x b) ∨
      ∃ T, Route D M (stopAt P x) k a T x ∧
        ∀ b ∈ D.useful x, vacant D M x b → vacant D T x b) := by
  induction hr with
  | root hh => exact ⟨hx,Or.inl ⟨.root hh,fun _ _ => id⟩⟩
  | @next y z r e f c d U n b k a ht hs hf hu hp hn ha ih =>
    have hl : b ≤ a := by omega
    have ho := route_state D M U ht h
    by_cases hy : x = y
    · subst y
      obtain ⟨hb,hq⟩ := ih ho.2.2.le
      refine ⟨hb,Or.inr ?_⟩
      rcases hq with ⟨hh,hv⟩|⟨T,hh,hv⟩
      · exact ⟨U,extend_limits D M U hh hn.le hl,hv⟩
      · exact ⟨T,extend_limits D M T hh hn.le hl,hv⟩
    obtain ⟨hb,hv⟩ := backward D U x hs ho.1 hy hx
    obtain ⟨hm,hq⟩ := ih hb
    refine ⟨hm,?_⟩
    rcases hq with ⟨hh,hw⟩|⟨T,hh,hw⟩
    · exact Or.inl ⟨.next hh hs hf hu ⟨hp,Ne.symm hy⟩ hn ha,
        fun b hb ht => hv b hb (hw b hb ht)⟩
    · exact Or.inr ⟨T,extend_limits D M T hh hn.le hl,hw⟩

include hr in
theorem first_visit (h : Optimum D M) :
    count D M v ≤ D.need v ∧
      ∃ T, Route D M (stopAt P v) k a T v ∧
        ∀ b ∈ D.useful v, vacant D M v b → vacant D T v b := by
  obtain ⟨hb,hq⟩ := before_source D M S v hr h (route_state D M S hr h).2.2.le
  exact ⟨hb,hq.elim (fun hh => ⟨S,hh⟩) id⟩

end
end ListEFL.Exchange
end ExchangeRoute

section ExchangeUntouched
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

omit [DecidableEq C] [DecidableEq I] in
theorem same_row (he : incident D M x = incident D S x) (hi : x ∈ D.edge i) :
    (i,c) ∈ M ↔ (i,c) ∈ S := by
  have hh : (i,c) ∈ incident D M x ↔ (i,c) ∈ incident D S x := by rw [he]
  simpa only [incident,mem_filter,hi,and_true] using hh

omit [DecidableEq C] [DecidableEq I] in
theorem same_free (he : incident D M x = incident D S x) (hi : x ∈ D.edge i)
    (hf : free M i) : free S i :=
  fun _ hp => hf _ ((same_row D M S x he hi).mpr hp)

omit [DecidableEq C] [DecidableEq I] in
theorem same_vacant (he : incident D M x = incident D S x) (hv : vacant D M x c) :
    vacant D S x c := fun _ hp hx => hv _ ((same_row D M S x he hx).mpr hp) hx

theorem untouched_change (hs : Step D S v w u i c j d) (hv : x ≠ v)
    (hw : x ≠ w) (hu : x ≠ u) :
    incident D S x = incident D (change S i c j d) x := by
  ext p
  simp only [incident,change,mem_filter,mem_insert,mem_erase]
  have hi : x ∉ D.edge i := by simp [hs.edge,hv,hw]
  have hj : x ∉ D.edge j := by simp [hs.old,hw,hu]
  grind

include hr in
theorem touched :
    ∃ T : Finset V, v ∈ T ∧ T.card ≤ 2*k+1 ∧
      ∀ x ∉ T, incident D M x = incident D S x := by
  induction hr with
  | @root r k a _ => exact ⟨{r},by simp,by simp,fun _ _ => rfl⟩
  | @next y z r e f c d U n b k a _ hs _ _ _ hn _ ih =>
    obtain ⟨T,hy,ht,he⟩ := ih
    refine ⟨insert r (insert z T),by simp,?_,?_⟩
    · have := card_insert_le r (insert z T)
      have := card_insert_le z T
      omega
    · intro x hx
      simp only [mem_insert,not_or] at hx
      exact (he x hx.2.2).trans (untouched_change D U x hs
        (fun hh => hx.2.2 (hh.symm ▸ hy)) hx.2.1 hx.1)

include hr in
theorem changed_size : (S \ M).card ≤ k ∧ (M \ S).card ≤ k := by
  induction hr with
  | root _ => simp
  | @next y z r e f c d U n b k a _ hs _ _ _ hn _ ih =>
    have h₁ : change U e c f d \ M ⊆ insert (e,c) (U \ M) := by
      intro p
      simp only [change,mem_insert,mem_sdiff,mem_erase]
      tauto
    have h₂ : M \ change U e c f d ⊆ insert (f,d) (M \ U) := by
      intro p
      simp only [change,mem_insert,mem_sdiff,mem_erase]
      tauto
    exact ⟨(card_le_card h₁).trans ((card_insert_le _ _).trans
        ((Nat.succ_le_succ ih.1).trans hn)),
      (card_le_card h₂).trans ((card_insert_le _ _).trans ((Nat.succ_le_succ ih.2).trans hn))⟩

end
end ListEFL.Exchange
end ExchangeUntouched

section ExchangeReserve
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

/- No initial assignment can be removed without using one of its endpoints
as a receiver. -/
include hr in
theorem keep_old (hj : (j,d) ∈ M)
    (ha : ∀ y z, P y z → z ∉ D.edge j) : (j,d) ∈ S := by
  induction hr with
  | root _ => exact hj
  | @next y z r e f c b U n q k a _ hs _ _ hp _ _ ih =>
    refine mem_insert_of_mem (mem_erase.mpr ⟨?_,ih⟩)
    intro he
    have hjf : j = f := congrArg Prod.fst he
    exact ha y z hp (by simp [hjf,hs.old])

include hr in
theorem keep_free (hi : free M i)
    (ha : ∀ y z, P y z → D.edge i ≠ {y,z}) : free S i := by
  induction hr with
  | root _ => exact hi
  | @next y z r e f c b U n q k a _ hs _ _ hp _ _ ih =>
    intro d hd
    rcases mem_insert.mp hd with hh|hh
    · have hie : i = e := congrArg Prod.fst hh
      exact ha y z hp (by rw [hie,hs.edge])
    · exact ih d (mem_erase.mp hh).2

omit [DecidableEq C] [DecidableEq I] in
theorem pair_split (hv : v ≠ w) {y z : V} (he : ({v,w} : Finset V) = {y,z}) :
    v = y ∧ w = z ∨ v = z ∧ w = y := by
  have h₁ : v ∈ ({y,z} : Finset V) := by rw [← he]; simp
  have h₂ : w ∈ ({y,z} : Finset V) := by rw [← he]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  grind

include hr in
theorem keep_pair (hi : free M i) {y z : V} (hy : y ≠ z) (he : D.edge i = {y,z})
    (ha : ¬ P y z) (hb : ¬ P z y) : free S i := by
  refine keep_free D M S hr hi ?_
  intro p q hp hh
  rcases pair_split hy (he.symm.trans hh) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha hp
  · exact hb hp

include hr in
theorem keep_vacant (hx : vacant D M x c)
    (ha : ∀ y z, P y z → x ≠ y ∧ x ≠ z) : vacant D S x c := by
  induction hr with
  | root _ => exact hx
  | @next y z r e f d b U n q k a _ hs _ _ hp _ _ ih =>
    obtain ⟨hy,hz⟩ := ha y z hp
    exact vacant_insert D _ x (vacant_sub D _ _ x (erase_subset _ _) ih)
      (by simp [hs.edge,hy,hz])

/-- On ordinary routes a newly used colour was gained at its source.
This identifies the prefix on which a reverse trial can be made. -/
theorem gain_prefix (hr : Route D M P k 0 S v)
    (hx : vacant D M x c) (hh : ¬vacant D S x c) :
    ∃ T, Route D M P k 0 T x ∧ c ∈ D.useful x ∧ vacant D T x c := by
  generalize he : 0 = a at hr ⊢
  induction hr with
  | root _ => exact (hh hx).elim
  | @next y z r e f d b U n q k a ht hs _ _ hp hn ha ih =>
    subst a
    have hdb : d = b := by split at ha <;> first | assumption | omega
    subst b
    have hq : q = 0 := by omega
    subst q
    by_cases hv : vacant D U x c
    · unfold vacant at hh
      push Not at hh
      obtain ⟨i,hi,hx⟩ := hh
      rcases mem_insert.mp hi with hi|hi
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
        rw [hs.edge,mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl
        · exact ⟨U,extend_limits D M U ht hn.le le_rfl,hs.useful,hv⟩
        · exact (hv f hs.present (by simp [hs.old])).elim
      · exact (hv _ (mem_erase.mp hi).2 hx).elim
    · obtain ⟨T,hT,hu,hv⟩ := ih hv rfl
      exact ⟨T,extend_limits D M T hT hn.le le_rfl,hu,hv⟩

end
end ListEFL.Exchange
end ExchangeReserve

section ExchangeSupport
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

def named (c : C) := M.filter fun p => p.2 = c

theorem named_add (d : C) (ht : (i,c) ∉ M) :
    (named (insert (i,c) M) d).card =
      (named M d).card + if c = d then 1 else 0 := by
  have ha : (i,c) ∉ named M d := fun hh => ht (mem_filter.mp hh).1
  unfold named at *
  rw [filter_insert]
  change card (if c = d then insert (i,c) _ else _) = _
  split <;> simp only [card_insert_of_notMem ha,add_zero]

theorem named_step (hs : Step D S v w u i c j d) (g : C) :
    (named (change S i c j d) g).card ≤
      (named S g).card + (if c = d then 0 else 1) := by
  have hh : (named S g).card =
      (named (S.erase (j,d)) g).card + if d = g then 1 else 0 := by
    simpa only [insert_erase hs.present] using
      named_add (S.erase (j,d)) g (notMem_erase (j,d) S)
  have hn : (i,c) ∉ S.erase (j,d) := fun hp => hs.empty c (mem_erase.mp hp).2
  rw [change,named_add _ g hn,hh]
  split_ifs <;> grind

include hr in
theorem named_route (g : C) : (named S g).card ≤ (named M g).card + a := by
  induction hr with
  | root _ => omega
  | next ht hs _ _ _ _ ha ih =>
    have := named_step D _ hs g
    omega

variable [Fintype V]

def users (c : C) := univ.filter fun x => c ∈ colours D M x

omit [DecidableEq I] in
theorem users_size (h : Legal D M) (g : C) :
    (users D M g).card = 2 * (named M g).card := by
  have hn : Legal D (named M g) := legal_sub D M _ h (filter_subset (fun p : I × C => p.2 = g) M)
  have he (x) : degree D (named M g) x = if g ∈ colours D M x then 1 else 0 := by
    have hc : colours D (named M g) x = (colours D M x).filter (· = g) := by
      ext a
      simp only [colours,incident,named,mem_image,mem_filter]
      grind
    rw [degree,← card_image_of_injOn (incident_inj D _ x hn)]
    change (colours D (named M g) x).card = _
    rw [hc]
    by_cases hb : g ∈ colours D M x
    · have hq : (colours D M x).filter (· = g) = {g} := by ext; simp; grind
      rw [hq,card_singleton,ite_eq_left hb]
    · simp [hb]
  have hs := degree_sum D (named M g) hn
  rw [sum_congr rfl (fun x _ => he x),← sum_filter,sum_const,smul_eq_mul,mul_one] at hs
  exact hs

include hr in
theorem support_growth (h : Optimum D M) (g : C) :
    (users D S g).card ≤ (users D M g).card + 2*a := by
  rw [users_size D S (route_state D M S hr h).1.toLegal,
    users_size D M h.toLegal]
  have := named_route D M S hr g
  omega

end
end ListEFL.Exchange
end ExchangeSupport

section ExchangeReach
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

/-- Every named record is backed by an actual optimum in which the
vertex is deficient and this initially used colour is free. -/
def record (P : V → V → Prop) (k a : ℕ) (x : V) (c : C) :=
  c ∈ bank D M x ∧ ∃ S, Route D M P k a S x ∧ vacant D S x c

def Sound (P : V → V → Prop) (k a : ℕ) (R : V → Finset C) :=
  ∀ x, ∀ c ∈ R x, record D M P k a x c

def mass (r : V → ℕ) (R : V → Finset C) (x : V) := r x + (R x).card

def remains (R : V → Finset C) := bank D M x \ R x

variable {R : V → Finset C} {r : V → ℕ}
variable (hs : Sound D M P k a R) (hd : ∀ y, r y ≤ shortfall D M y)

include hs in
theorem sound_sub : R x ⊆ bank D M x := fun c hc => (hs x c hc).1

include hs hd in
theorem reached (hx : 0 < mass r R x) : ∃ S, Route D M P k a S x := by
  by_cases hp : r x = 0
  · obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (R x).card by simpa [mass,hp] using hx)
    obtain ⟨S,hr,_⟩ := (hs x b hb).2
    exact ⟨S,hr⟩
  · have := hd x
    unfold shortfall served at this
    exact ⟨M,.root (by omega)⟩

theorem record_mono (hc : record D M P k a x c)
    (hh : ∀ y z, P y z → Q y z) (hk : k ≤ l) (ha : a ≤ b) : record D M Q l b x c := by
  obtain ⟨hb,S,hr,hv⟩ := hc
  exact ⟨hb,S,extend_limits D M S (permit D M S hr hh) hk ha,hv⟩

variable [Fintype V]

include hr in
theorem new_record (h : Optimum D M) (ht : Step D S v w u i c j d) (hi : free M i)
    (hj : (j,d) ∈ M) (hp : P v w) (hk : k < l) (ha : a + (if c = d then 0 else 1) ≤ b) :
    record D M P l b u d := by
  obtain ⟨hu,_,_,hv⟩ := loss D S ht (route_state D M S hr h).1
  refine ⟨mem_inter.mpr ⟨?_,hu⟩,_,.next hr ht hi hj hp hk ha,hv⟩
  exact (colour_iff D M u).mpr fun hh => hh j hj (by simp [ht.old])

include hs hd in
theorem reached_bound (h : Optimum D M) (hx : 0 < mass r R x) :
    count D M x ≤ D.need x ∧ mass r R x + (remains D M x R).card ≤ D.need x ∧
      (D.need x ≤ mass r R x + (remains D M x R).card + (shortfall D M x - r x)) := by
  obtain ⟨S,hr⟩ := reached D M x hs hd hx
  have hb := (first_visit D M S hr h).1
  have he := card_sdiff_add_card_eq_card (sound_sub D M x hs)
  rw [bank_size D M x h.toLegal] at he
  have ht := target D M x
  rw [served,min_eq_right hb] at ht
  have := hd x
  unfold mass remains
  exact ⟨hb,by omega,by omega⟩

include hs hd in
theorem common_witness (h : Optimum D M) (hx : 0 < mass r R x) :
    ∃ S, Route D M P k a S x ∧
      ∀ c ∈ D.useful x, c ∉ remains D M x R → c ∉ R x → vacant D S x c := by
  obtain ⟨S,hr⟩ := reached D M x hs hd hx
  obtain ⟨_,T,ht,hv⟩ := first_visit D M S hr h
  refine ⟨T,permit D M T ht (fun y z hh => hh.1),?_⟩
  intro c hu hb hn
  exact hv c hu (by
    by_contra hc
    exact hb (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(colour_iff D M x).mpr hc,hu⟩,hn⟩))

end
end ListEFL.Exchange
end ExchangeReach

section ExchangeOptions
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

def optionAt (v w : V) (c : C) :=
  v ≠ w ∧ c ∈ D.useful v ∧ vacant D M v c ∧
    ∃ i, D.edge i = {v,w} ∧ free M i ∧ c ∈ D.allowed i

def options (v w : V) := (D.useful v).filter (optionAt D M v w)

omit [DecidableEq I] [DecidableEq C] in
theorem option_iff : c ∈ options D M v w ↔ optionAt D M v w c :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.2.1,h⟩⟩

omit [DecidableEq I] in
theorem gives_trial (hc : c ∈ options D M v w) (hv : count D M v < D.need v) :
    ∃ i, Trial D M v w i c := by
  obtain ⟨hd,hu,ha,i,hi,hf,hl⟩ := (option_iff D M).mp hc
  exact ⟨i,hd,hi,hf,hl,hu,ha,hv⟩

omit [DecidableEq I] [DecidableEq C] in
theorem more_options
    (ha : ∀ c ∈ D.useful v, vacant D M v c → vacant D S v c)
    (hw : incident D M w = incident D S w) :
    options D M v w ⊆ options D S v w := by
  intro c hc
  obtain ⟨hd,hu,hv,i,hi,hf,hl⟩ := (option_iff D M).mp hc
  exact (option_iff D S).mpr ⟨hd,hu,ha c hu hv,i,hi,
    same_free D M S w hw (by simp [hi]) hf,hl⟩

variable [Fintype V]

def abundant (v : V) (m : ℕ) := univ.filter fun w => m ≤ (options D M v w).card

def Benchmark (r : V) (b m : ℕ) :=
  Optimum D M ∧ count D M r < D.need r ∧ b ≤ (abundant D M r m).card ∧
  ∀ S, Optimum D S → ∀ v, count D S v < D.need v → (abundant D S v (m+1)).card < b

omit [DecidableEq I] in
theorem benchmark [Fintype C] (h : Optimum D M) (hv : count D M v < D.need v)
    (hb : 0 < b) (hl : b ≤ Fintype.card V) : ∃ S r m, Benchmark D S r b m := by
  let T := (range (Fintype.card C + 1)).filter fun m =>
    ∃ S r, Optimum D S ∧ count D S r < D.need r ∧ b ≤ (abundant D S r m).card
  have hz : 0 ∈ T := mem_filter.mpr
    ⟨mem_range.mpr (Nat.succ_pos _),M,v,h,hv,by simpa [abundant]⟩
  obtain ⟨m,hm,ht⟩ := exists_max_image T id ⟨0,hz⟩
  obtain ⟨S,r,ho,hr,ha⟩ := (mem_filter.mp hm).2
  refine ⟨S,r,m,ho,hr,ha,?_⟩
  intro U hu x hx
  by_contra! hn
  obtain ⟨w,hw⟩ := card_pos.mp (hb.trans_le hn)
  have hm : m+1 ≤ Fintype.card C :=
    ((mem_filter.mp hw).2).trans (card_le_univ _)
  exact Nat.not_succ_le_self m
    (ht (m+1) (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hm),U,x,hu,hx,hn⟩))

include hr in
theorem few_high {r : V} {m : ℕ} (h : Benchmark D M r b m) :
    (abundant D M v (m+1)).card < b + (2*k+1) := by
  obtain ⟨_,T,ht,ha⟩ := first_visit D M S hr h.1
  obtain ⟨ho,_,hd⟩ := route_state D M T ht h.1
  obtain ⟨W,_,hw,he⟩ := touched D M T ht
  have hh : abundant D M v (m+1) ⊆ abundant D T v (m+1) ∪ W := by
    intro w hv
    by_cases h : w ∈ W
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
      ((mem_filter.mp hv).2).trans (card_le_card (more_options D M T ha (he w h)))⟩)
  exact (card_le_card hh).trans_lt ((card_union_le _ _).trans_lt
    (Nat.add_lt_add_of_lt_of_le (h.2.2.2 T ho v hd) hw))

end
end ListEFL.Exchange
end ExchangeOptions

section ExchangeArrivals
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

def linked (u w : V) (c : C) :=
  u ≠ w ∧ ∃ j, (j,c) ∈ M ∧ D.edge j = {u,w}

omit [DecidableEq I] [DecidableEq C] in
theorem link_unique (h : Legal D M) (ha : linked D M u v c) (hb : linked D M u w c) :
    v = w := by
  obtain ⟨hn,i,hi,he⟩ := ha
  obtain ⟨_,j,hj,hf⟩ := hb
  exact partner_eq D M h hi he hn hj hf

omit [DecidableEq I] [DecidableEq C] in
theorem link_flip (ha : linked D M u w c) : linked D M w u c := by
  obtain ⟨hn,i,hi,he⟩ := ha
  exact ⟨hn.symm,i,hi,he.trans (pair_comm _ _)⟩

def outputs (R : V → Finset C) (w u : V) := (R u).filter (linked D M u w)

variable [Fintype V]
def arrivals (R : V → Finset C) (w : V) := univ.biUnion (outputs D M R w)

omit [DecidableEq I] in
theorem arrival_sum (h : Legal D M) (R : V → Finset C) :
    ∑ w, (arrivals D M R w).card ≤ ∑ u, (R u).card := by
  have hb : ∑ w, (arrivals D M R w).card ≤ ∑ w, ∑ u, (outputs D M R w u).card :=
    sum_le_sum fun _ _ => card_biUnion_le
  rw [sum_comm] at hb
  refine hb.trans (sum_le_sum fun u _ => ?_)
  have hd : Set.PairwiseDisjoint (↑(univ : Finset V) : Set V)
      (fun w => outputs D M R w u) := by
    intro v _ w _ hn
    exact disjoint_left.mpr fun _ h₁ h₂ =>
      hn (link_unique D M h (mem_filter.mp h₁).2 (mem_filter.mp h₂).2)
  rw [← card_biUnion hd]
  refine card_le_card fun c hc => ?_
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp hc
  exact (mem_filter.mp hw).1

def levels (P : V → V → Prop) (B : Finset C) (k : ℕ) (u : V) :=
  B.filter (record D M P k 0 u)

omit [Fintype V] in
theorem levels_sound (P : V → V → Prop) (B : Finset C) (k : ℕ) :
    Sound D M P k 0 (levels D M P B k) := fun _ _ hc => (mem_filter.mp hc).2

omit [Fintype V] in
theorem levels_mono (P : V → V → Prop) (B : Finset C) (hk : k ≤ l) :
    levels D M P B k x ⊆ levels D M P B l x := by
  intro c hc
  obtain ⟨hb,hr⟩ := mem_filter.mp hc
  exact mem_filter.mpr ⟨hb,record_mono D M x hr (fun _ _ => id) hk le_rfl⟩

include hr in
theorem ordinary_exit (h : Optimum D M) (ht : Trial D S v w i c)
    (hi : free M i) (hp : P v w) (hw : incident D M w = incident D S w)
    (hf : ¬full D M w) :
    ∃ u, linked D M u w c ∧ record D M P (k+1) a u c := by
  obtain ⟨ho,hl,_⟩ := route_state D M S hr h
  have hv : ¬vacant D S w c := fun hv =>
    hf ((hl w).symm.trans (blocked D S ho ht hv))
  unfold vacant at hv
  push Not at hv
  obtain ⟨j,hj,he⟩ := hv
  obtain ⟨u,hs⟩ := ordinary D S ho.toLegal ht hj he
  have hm := (same_row D M S w hw he).mpr hj
  exact ⟨u,⟨hs.apart.symm,j,hm,hs.old.trans (pair_comm _ _)⟩,
    new_record D M S hr h hs hi hm hp (Nat.lt_succ_self _) (by simp)⟩

theorem level_exit (hr : Route D M P k 0 S v) (h : Optimum D M) (ht : Trial D S v w i c)
    (hi : free M i) (hp : P v w) (hw : incident D M w = incident D S w)
    (hf : ¬full D M w) {B : Finset C} (hb : c ∈ B) :
    c ∈ arrivals D M (levels D M P B (k+1)) w := by
  obtain ⟨u,hl,hu⟩ := ordinary_exit D M S hr h ht hi hp hw hf
  exact mem_biUnion.mpr ⟨u,mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨hb,hu⟩,hl⟩⟩

end
end ListEFL.Exchange
end ExchangeArrivals

section ExchangePool
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

variable [Fintype V] (m : ℕ)

def smallOptions (v w : V) :=
  if (options D M v w).card ≤ m then options D M v w else ∅

def pool (B : Finset C) := B ∪ univ.biUnion (fun v => univ.biUnion (smallOptions D M m v))

omit [DecidableEq I] in
theorem pool_mem {B : Finset C} (hc : c ∈ options D M v w)
    (hl : w ∉ abundant D M v (m+1)) : c ∈ pool D M m B := by
  have hs : (options D M v w).card ≤ m := by
    simp only [abundant,mem_filter,mem_univ,true_and,not_le] at hl
    omega
  exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_univ _,mem_biUnion.mpr
    ⟨w,mem_univ _,by rw [smallOptions,ite_eq_left hs];exact hc⟩⟩)

omit [DecidableEq I] in
theorem pool_size (B : Finset C) (hb : B.card = m) :
    (pool D M m B).card ≤ m + Fintype.card V * (Fintype.card V * m) := by
  refine (card_union_le _ _).trans (Nat.add_le_add hb.le (card_biUnion_le.trans ?_))
  rw [← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun y _ => card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun z _ => by unfold smallOptions; split <;> simp_all

omit [DecidableEq I] in
theorem seed {r : V} (h : Benchmark D M r b m) (Z : Finset V)
    (hf : (univ.filter (full D M)).card + Z.card < b) :
    ∃ w, w ∉ Z ∧ ¬full D M w ∧ ∃ B ⊆ options D M r w, B.card = m := by
  have hn : ¬ abundant D M r m ⊆ univ.filter (full D M) ∪ Z := fun hs =>
    hf.not_ge (h.2.2.1.trans ((card_le_card hs).trans (card_union_le _ _)))
  obtain ⟨w,hw,hh⟩ := not_subset.mp hn
  simp only [mem_union,mem_filter,mem_univ,true_and,not_or] at hh
  exact ⟨w,hh.2,hh.1,exists_subset_card_eq (mem_filter.mp hw).2⟩

theorem seed_bound {r : V} (h : Benchmark D M r b m)
    (hf : ¬full D M w) (hp : P r w) {B : Finset C}
    (hs : B ⊆ options D M r w) (hb : B.card = m) :
    m ≤ ∑ u, (levels D M P (pool D M m B) 1 u).card := by
  let R := levels D M P (pool D M m B) 1
  have hh : B ⊆ arrivals D M R w := by
    intro c hc
    obtain ⟨i,hi⟩ := gives_trial D M (hs hc) h.2.1
    exact level_exit D M M (k := 0) (.root h.2.1) h.1 hi hi.empty hp rfl hf
      (mem_union_left _ hc)
  exact hb.ge.trans ((card_le_card hh).trans ((single_le_sum
    (f := fun x => (arrivals D M R x).card) (fun _ _ => Nat.zero_le _) (mem_univ w)).trans
    (arrival_sum D M h.1.toLegal R)))

theorem records_bound (P : V → V → Prop) (B : Finset C) (hb : B.card = m) (k : ℕ) :
    ∑ u, (levels D M P (pool D M m B) k u).card ≤
      Fintype.card V * (m + Fintype.card V * (Fintype.card V * m)) := by
  rw [← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun y _ => (card_filter_le _ _).trans (pool_size D M m B hb)

end
end ListEFL.Exchange
end ExchangePool

section ExchangeTraffic
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable (W : Finset I) (f : I → V) {t : ℕ}
    (ht : ∀ y, (W.filter fun i => f i = y).card ≤ t)

include ht in
omit [DecidableEq I] [DecidableEq C] in
theorem traffic (X : Finset V) : (W.filter fun i => f i ∈ X).card ≤ t*X.card := by
  have he := sum_card_fiberwise_eq_card_filter (s := W) (t := X) f
  rw [← he,mul_comm,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => ht _

include ht in
omit [DecidableEq I] [DecidableEq C] in
theorem traffic_sum [Fintype V] (A : V → ℕ) :
    ∑ i ∈ W, A (f i) ≤ t * ∑ w, A w := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := univ) (fun i _ => mem_univ _),mul_sum]
  refine sum_le_sum fun w _ => ?_
  refine le_trans (b := ∑ _i ∈ W.filter (fun i => f i = w), A w) ?_ ?_
  · exact sum_le_sum fun i hi => le_of_eq (congrArg A (mem_filter.mp hi).2)
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (ht w)

variable (N : I → Finset C) (R : Finset C)
    (T : Finset V) (U : C → Finset V) (A : V → Finset C) {k K : ℕ}

include ht in
omit [DecidableEq I] in
theorem traffic_named (hu : ∀ c ∈ R, (U c).card ≤ k) :
    ∑ i ∈ W, (R.filter fun c => f i ∈ U c).card ≤ t*k*R.card := by
  refine sum_cards_le _ _ _ (fun _ _ => filter_subset _ _) ?_
  intro c hc
  refine le_trans (card_le_card ?_) ((traffic W f ht (U c)).trans (Nat.mul_le_mul_left _ (hu c hc)))
  exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp (mem_filter.mp hi).2).2⟩

include ht in
omit [DecidableEq I] in
theorem cover_sum [Fintype V]
    (hT : T.card ≤ k) (hU : ∀ c ∈ R, (U c).card ≤ k)
    (hh : ∀ i ∈ W, ∀ c ∈ N i, f i ∉ T → (c ∈ R → f i ∉ U c) → c ∈ A (f i)) :
    W.card * K ≤ (∑ i ∈ W, (K - (N i).card)) +
      t*k*(K + R.card) + t*(∑ w, (A w).card) := by
  have he (i) (hi : i ∈ W) : K ≤ K - (N i).card + (if f i ∈ T then K else 0) +
      (R.filter fun c => f i ∈ U c).card + (A (f i)).card := by
    by_cases hx : f i ∈ T
    · rw [ite_eq_left hx];omega
    rw [ite_eq_right hx]
    have hs : N i ⊆ (R.filter fun c => f i ∈ U c) ∪ A (f i) := by
      intro c hc
      by_cases hg : c ∈ R ∧ f i ∈ U c
      · exact mem_union_left _ (mem_filter.mpr hg)
      exact mem_union_right _ (hh i hi c hc hx fun a b => hg ⟨a,b⟩)
    have := (card_le_card hs).trans (card_union_le _ _)
    omega
  have hs := sum_le_sum he
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,
    sum_const,smul_eq_mul] at hs
  have h₁ := Nat.mul_le_mul_right K ((traffic W f ht T).trans (Nat.mul_le_mul_left _ hT))
  have h₂ := traffic_named W f ht R U hU
  have h₃ := traffic_sum W f ht (fun w => (A w).card)
  rw [mul_add]
  omega

end
end ListEFL.Exchange
end ExchangeTraffic

section ExchangeExpand
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable {P Q : V → V → Prop} {k a l b : ℕ} (hr : Route D M P k a S v)

variable [Fintype V]

/-- Initial candidates offered on a physical row. The source must be
allowed to visit the receiver, which is outside both forbidden classes. -/
structure Ready (P : V → V → Prop) (m : ℕ) (R : V → Finset C)
    (v w : V) (i : I) (N : Finset C) : Prop where
  diff : v ≠ w
  edge : D.edge i = {v,w}
  empty : free M i
  listed : ∀ c ∈ N, c ∈ D.allowed i
  useful : ∀ c ∈ N, c ∈ D.useful v
  available : ∀ c ∈ N, c ∉ remains D M v R
  permitted : P v w
  light : ¬full D M w
  small : w ∉ abundant D M v (m+1)

variable {B : Finset C} {m : ℕ} {N : Finset C} {r : V → ℕ}

theorem covered (h : Optimum D M) (hr : Route D M P k 0 S v)
    (he : incident D M w = incident D S w)
    (hh : Ready D M P m (levels D M P (pool D M m B) k) v w i N)
    (hc : c ∈ N) (hv : vacant D S v c) :
    c ∈ arrivals D M (levels D M P (pool D M m B) (k+1)) w := by
  have ht : Trial D S v w i c :=
    ⟨hh.diff,hh.edge,same_free D M S w he (by simp [hh.edge]) hh.empty,
      hh.listed c hc,hh.useful c hc,hv,(route_state D M S hr h).2.2⟩
  refine level_exit D M S hr h ht hh.empty hh.permitted he hh.light ?_
  by_cases hp : vacant D M v c
  · exact pool_mem D M m ((option_iff D M).mpr
      ⟨hh.diff,hh.useful c hc,hp,i,hh.edge,hh.empty,hh.listed c hc⟩) hh.small
  have hu : c ∈ levels D M P (pool D M m B) k v := by
    by_contra hn
    exact hh.available c hc (mem_sdiff.mpr ⟨mem_inter.mpr
      ⟨(colour_iff D M v).mpr hp,hh.useful c hc⟩,hn⟩)
  exact (mem_filter.mp hu).1

variable {R : V → Finset C}

omit [Fintype V] in
theorem witnesses (hs : Sound D M P k a R) :
    ∃ U : C → Finset V, (∀ c ∈ R v, (U c).card ≤ 2*k+1) ∧
      ∀ c ∈ R v, ∀ w ∉ U c, ∃ S, Route D M P k a S v ∧ vacant D S v c ∧
        incident D M w = incident D S w := by
  have he (c) (hc : c ∈ R v) : ∃ T : Finset V, T.card ≤ 2*k+1 ∧
      ∀ w ∉ T, ∃ S, Route D M P k a S v ∧ vacant D S v c ∧
        incident D M w = incident D S w := by
    obtain ⟨S,hr,hv⟩ := (hs v c hc).2
    obtain ⟨T,_,hh,ht⟩ := touched D M S hr
    exact ⟨T,hh,fun w hw => ⟨S,hr,hv,ht w hw⟩⟩
  choose! U hU ht using he
  exact ⟨U,hU,ht⟩

theorem expand_at (h : Optimum D M)
    (hd : ∀ y, r y ≤ shortfall D M y)
    (hv : 0 < mass r (levels D M P (pool D M m B) k) v)
    (W : Finset I) (f : I → V) {t : ℕ} (ht : ∀ y, (W.filter fun i => f i = y).card ≤ t)
    (N : I → Finset C)
    (hh : ∀ i ∈ W, Ready D M P m (levels D M P (pool D M m B) k) v (f i) i (N i)) :
    let K := mass r (levels D M P (pool D M m B) k) v
    W.card * K ≤ (∑ i ∈ W, (K - (N i).card)) + t*(2*k+1)*(K+K) +
      t * (∑ u, (levels D M P (pool D M m B) (k+1) u).card) := by
  let R := levels D M P (pool D M m B) k
  let L := levels D M P (pool D M m B) (k+1)
  let K := mass r R v
  have hs : Sound D M P k 0 R := levels_sound D M _ _ _
  obtain ⟨S,hr,ha⟩ := common_witness D M v hs hd h hv
  obtain ⟨T,_,hT,he⟩ := touched D M S hr
  obtain ⟨U,hU,hu⟩ := witnesses D M (v := v) hs
  have hx (i) (hi : i ∈ W) (c) (hc : c ∈ N i) (hf : f i ∉ T)
      (hw : c ∈ R v → f i ∉ U c) : c ∈ arrivals D M L (f i) := by
    by_cases hm : c ∈ R v
    · obtain ⟨S',hr',hv',he'⟩ := hu c hm (f i) (hw hm)
      exact covered D M S' h hr' he' (hh i hi) hc hv'
    · exact covered D M S h hr (he _ hf) (hh i hi) hc
        (ha c ((hh i hi).useful c hc) ((hh i hi).available c hc) hm)
  have hg := cover_sum W f ht N (R v) T U (arrivals D M L) (K := K) hT hU hx
  exact hg.trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_add_left _ (r v)) K)) _)
    (Nat.mul_le_mul_left _ (arrival_sum D M h.toLegal L)))

end
end ListEFL.Exchange
end ExchangeExpand

section ExchangeGrowth
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {n t a b k m l N L : ℕ}

/-- Per-source lower bounds and a bound on the sum of the missing
positions suffice. This is the integral version of weighting by N/m_v. -/
theorem local_growth {V : Type} (A : Finset V) (K d : V → ℕ)
    (hn : 0 < n) (ht : 0 < t)
    (hh : ∀ y ∈ A, t*n * K y ≤ t*L + d y * K y)
    (hd : ∀ y ∈ A, 2*d y ≤ t*n)
    (hs : ∑ y ∈ A, d y ≤ a*(t*n)) :
    n * ∑ y ∈ A, K y ≤ (A.card + 2*a)*L := by
  have hb (y) (hy : y ∈ A) : n * K y ≤ 2*L := by
    apply Nat.le_of_mul_le_mul_left _ ht
    have hx := hh y hy
    have hc := Nat.mul_le_mul_right (K y) (hd y hy)
    rw [mul_assoc] at hc
    rw [← mul_assoc,mul_left_comm t]
    omega
  have hx (y) (hy : y ∈ A) :
      (t*n)*(n * K y) ≤ (t*n)*L + d y*(2*L) := by
    refine le_trans (b := n*(t*L + d y*K y)) ?_ ?_
    · rw [mul_left_comm]
      exact Nat.mul_le_mul_left n (hh y hy)
    · rw [mul_add,mul_left_comm n (d y),mul_assoc t n,mul_left_comm n t,← mul_assoc t n]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hb y hy)) _
  have ha := sum_le_sum hx
  rw [← mul_sum,← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← sum_mul] at ha
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos ht hn)
  refine ha.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _).trans ?_)
  exact le_of_eq (by ring)

theorem growth_factor (hg : n*k ≤ (m+2*a)*l) (hm : m+3*a ≤ n) :
    (n+a)*k ≤ n*l := by
  rcases Nat.eq_zero_or_pos n with he|hn
  · have ha : a = 0 := by omega
    simp [he,ha]
  have hk : k ≤ l := Nat.le_of_mul_le_mul_left
    (hg.trans (Nat.mul_le_mul_right _ (show m+2*a ≤ n by omega))) hn
  have hl := Nat.mul_le_mul_right l hm
  have := Nat.mul_le_mul_left a hk
  rw [add_mul] at hg ⊢
  rw [add_mul] at hl
  rw [mul_assoc] at hg hl
  omega

theorem block_growth (f : ℕ → ℕ) (hn : 0 < n) (p h : ℕ)
    (hg : ∀ j, p ≤ j → j < p+h → (n+a)*f j ≤ n*f (j+1)) :
    n*f p + h*a*f p ≤ n*f (p+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hl := ih (fun j h₁ h₂ => hg j h₁ (by omega))
    have hq := hg (p+h) (by omega) (by omega)
    have hm : f p ≤ f (p+h) := Nat.le_of_mul_le_mul_left (by omega) hn
    have := Nat.mul_le_mul_left a hm
    rw [add_mul] at hq
    rw [Nat.succ_mul,add_mul,Nat.add_succ,Nat.succ_eq_add_one]
    omega

theorem double_block (f : ℕ → ℕ) (hn : 0 < n) (p h : ℕ)
    (ha : n*n*n ≤ (h*a)^2)
    (hg : ∀ j, p ≤ j → j < p+2*h → (n+a)*f j ≤ n*f (j+1)) :
    n*f p ≤ f (p+2*h) := by
  have h₁ := block_growth f hn p h (fun j h₁ h₂ => hg j h₁ (by omega))
  have h₂ := block_growth f hn (p+h) h (fun j h₁ h₂ => hg j (by omega) (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hn hn)
  rw [← mul_assoc]
  refine (Nat.mul_le_mul_right _ ha).trans ?_
  rw [sq,mul_assoc]
  refine (Nat.mul_le_mul_left _ ((Nat.le_add_left _ _).trans h₁)).trans ?_
  rw [mul_left_comm, mul_assoc n n,show p+2*h = p+h+h by omega]
  exact Nat.mul_le_mul_left n ((Nat.le_add_left _ _).trans h₂)

theorem many_blocks (f : ℕ → ℕ) (hn : 0 < n) (p h q : ℕ)
    (ha : n*n*n ≤ (h*a)^2)
    (hg : ∀ j, p ≤ j → j < p+q*(2*h) → (n+a)*f j ≤ n*f (j+1)) :
    n^q*f p ≤ f (p+q*(2*h)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,← add_assoc] at hg ⊢
    refine le_trans (b := n*f (p+q*(2*h))) ?_
      (double_block f hn _ _ ha (fun j hj hk => hg j (by omega) hk))
    rw [pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left n (ih fun j hj hk => hg j hj (by omega))

end
end ListEFL.Exchange
end ExchangeGrowth

section ExchangeSupply
namespace ListEFL.Exchange
open Finset
noncomputable section
open Classical
variable {I V C : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

variable (D : Data I V C) (M S : Finset (I × C)) (x : V) {i j : I} {c d : C}
variable {v w u : V}

variable [Fintype V] {P : V → V → Prop} {B : Finset C} {m k t a b h n : ℕ}
    {R : V → Finset C}

def active (R : V → Finset C) := univ.filter fun y => 0 < mass (shortfall D M) R y

def volume (R : V → Finset C) := ∑ y, mass (shortfall D M) R y

omit [DecidableEq I] in
theorem active_sum (R : V → Finset C) :
    ∑ y ∈ active D M R, mass (shortfall D M) R y = volume D M R := by
  refine sum_subset (filter_subset _ _) ?_
  exact fun y hy hn => Nat.eq_zero_of_not_pos fun hp => hn (mem_filter.mpr ⟨hy,hp⟩)

omit [DecidableEq I] in
theorem volume_eq (R : V → Finset C) :
    volume D M R = (∑ y, shortfall D M y) + ∑ y, (R y).card := by
  unfold volume mass
  rw [sum_add_distrib]

def supplied (P : V → V → Prop) (m k t n : ℕ) (R : V → Finset C) (v : V) (d : ℕ) :=
  ∃ (W : Finset I) (f : I → V) (N : I → Finset C) (loss : ℕ),
    (∀ y, (W.filter fun i => f i = y).card ≤ t) ∧
    (∀ i ∈ W, Ready D M P m R v (f i) i (N i)) ∧
    (∑ i ∈ W, (mass (shortfall D M) R v - (N i).card)) ≤
      loss*mass (shortfall D M) R v ∧
    t*n + loss + 2*(t*(2*k+1)) ≤ W.card + d

def Supply (P : V → V → Prop) (m k t n a : ℕ) (R : V → Finset C) :=
  ∃ d : V → ℕ, (∀ y ∈ active D M R, supplied D M P m k t n R y (d y)) ∧
    (∀ y ∈ active D M R, 2*d y ≤ t*n) ∧
    ∑ y ∈ active D M R, d y ≤ a*(t*n)

theorem local_supply (ho : Optimum D M)
    (hv : 0 < mass (shortfall D M) (levels D M P (pool D M m B) k) v)
    {d : ℕ} (hs : supplied D M P m k t n (levels D M P (pool D M m B) k) v d) :
    let K := mass (shortfall D M) (levels D M P (pool D M m B) k) v
    t*n*K ≤ t*volume D M (levels D M P (pool D M m B) (k+1)) + d*K := by
  obtain ⟨W,f,N,u,ht,hh,hl,hc⟩ := hs
  have he := expand_at D M ho (fun _ => le_rfl) hv W f ht N hh
  let K := mass (shortfall D M) (levels D M P (pool D M m B) k) v
  have hx := Nat.mul_le_mul_right K hc
  dsimp only [K] at hx
  dsimp only at he ⊢
  rw [add_mul,add_mul,add_mul, mul_assoc 2] at hx
  rw [mul_add] at he
  rw [volume_eq,mul_add]
  omega

theorem expansion_step (ho : Optimum D M) (hn : 0 < n) (ht : 0 < t)
    (hs : Supply D M P m k t n a (levels D M P (pool D M m B) k))
    (ha : (active D M (levels D M P (pool D M m B) k)).card + 3*a ≤ n) :
    (n+a) * volume D M (levels D M P (pool D M m B) k) ≤
      n * volume D M (levels D M P (pool D M m B) (k+1)) := by
  obtain ⟨d,hd,hb,hc⟩ := hs
  have hg := local_growth (active D M (levels D M P (pool D M m B) k)) _ d hn ht
    (fun y hy => local_supply D M ho (mem_filter.mp hy).2 (hd y hy)) hb hc
  rw [active_sum] at hg
  exact growth_factor hg ha

theorem active_mono (P : V → V → Prop) (B : Finset C) {l : ℕ} (hk : k ≤ l) :
    active D M (levels D M P B k) ⊆ active D M (levels D M P B l) := by
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hy).2
    (Nat.add_le_add_left (card_le_card (levels_mono D M y P B hk)) _)⟩

omit [DecidableEq V] [DecidableEq C] [DecidableEq I] [Fintype V] in
theorem polynomial_cap (hn : 2 ≤ n) {d : ℕ} (hd : 0 < d) :
    d + n*(m+n*(n*m)) < n^5*(d+m) := by
  have hl : 1 < n^5 := by
    exact lt_of_lt_of_le (by decide : 1 < (2 : ℕ)^5) (Nat.pow_le_pow_left hn _)
  have h₁ : n ≤ n^3 := by
    exact (show n = n^1 by simp).le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have h₂ : 2*n^3 ≤ n^5 := by
    rw [show n^5 = n^2*n^3 by ring]
    exact Nat.mul_le_mul_right _ (hn.trans ((show n = n^1 by simp).le.trans
      (Nat.pow_le_pow_right (by omega) (by decide))))
  rw [mul_add (n^5)]
  refine Nat.add_lt_add_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_right hl hd) ?_
  rw [show n*(m+n*(n*m)) = (n+n^3)*m by ring]
  exact Nat.mul_le_mul_right _ (by omega)

/-- All initial deficits are included. A strict lower bound on the
benchmark is unnecessary since the initial deficit is positive. -/
theorem first_expansion {r : V} (ho : Benchmark D M r b m)
    (hf : ¬full D M w) (hp : P r w) (hs : B ⊆ options D M r w) (hb : B.card = m)
    (hn : 2 ≤ n) (ht : 0 < t) (he : Fintype.card V = n) (ha : n*n*n ≤ (h*a)^2)
    (hh : ∀ j, 1 ≤ j → j < 1+5*(2*h) →
      Supply D M P m j t n a (levels D M P (pool D M m B) j)) :
    n < (active D M (levels D M P (pool D M m B) (1+5*(2*h)))).card + 3*a := by
  let f (j : ℕ) := volume D M (levels D M P (pool D M m B) j)
  by_contra! hu
  have hn' : 0 < n := by omega
  have hg (j) (hj : 1 ≤ j) (hl : j < 1+5*(2*h)) : (n+a)*f j ≤ n*f (j+1) :=
    expansion_step D M ho.1 hn' ht (hh j hj hl)
      ((Nat.add_le_add_right (card_le_card (active_mono D M _ _ hl.le)) _).trans hu)
  have hq := many_blocks f hn' 1 h 5 ha hg
  have hd : 0 < ∑ y, shortfall D M y := by
    have hx : 0 < shortfall D M r := by
      have := ho.2.1
      unfold shortfall served
      omega
    exact hx.trans_le (single_le_sum (f := shortfall D M)
      (fun _ _ => Nat.zero_le _) (mem_univ r))
  have hs₁ := seed_bound D M m ho hf hp hs hb
  have hs₂ := records_bound D M m P B hb (1+5*(2*h))
  rw [he] at hs₂
  unfold f at hq
  rw [volume_eq,volume_eq] at hq
  exact (polynomial_cap (m := m) hn hd).not_ge
    (((Nat.mul_le_mul_left _ (Nat.add_le_add_left hs₁ _)).trans hq).trans
      (Nat.add_le_add_left hs₂ _))

end
end ListEFL.Exchange
end ExchangeSupply
