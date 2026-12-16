module

public import ListEFL.CommonCompletion
public import ListEFL.Weaving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section LayerFrame
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

def block (b : C → Fin t) (r : Fin t) := univ.filter fun c => b c = r

omit [DecidableEq C] in
@[simp] theorem in_block {r : Fin t} : c ∈ block b r ↔ b c = r := by simp [block]

def lists (b : C → Fin t) (l : I → Fin t) := block b ∘ l
def allNames (V C : Type) [Fintype C] : V → Finset C := fun _ => univ

structure Frame (H : I → Finset V) (l : I → Fin t) (b : C → Fin t) : Prop where
  pair : ∀ i, (H i).card = 2
  full : ∀ x y, x ≠ y → ∀ r, ∃ i, H i = {x,y} ∧ l i = r
  unique : ∀ i j, H i = H j → l i = l j → i = j
  count : ∀ x, deg H x = nc
  size : ∀ r, (block b r).card = nv-1

structure Physical (H : I → Finset V) (E : Finset I) (D : V → Finset C)
    (W : I → Finset C) (u w : ℕ) : Prop where
  balance : ∀ x, degree H E x = (D x).card
  even : ∀ c, (column D c).card % 2 = 0
  col : ∀ c, (column D c)ᶜ.card ≤ u
  vertex : ∀ x, (D x)ᶜ.card ≤ w
  row : ∀ i ∈ E, (W i)ᶜ.card ≤ w
  incidence : ∀ x, ∀ c ∈ D x, (E.filter fun i => x ∈ H i ∧ c ∉ W i).card ≤ w

def Sparse (H : I → Finset V) (S : Finset I) (f : I → C) (k : ℕ) : Prop :=
  (∀ x, degree H S x ≤ k) ∧ ∀ c, (uses S f c).card ≤ k

def Few (H : I → Finset V) (W : I → Finset C) (k : ℕ) : Prop :=
  (∀ i, (W i)ᶜ.card ≤ k) ∧ ∀ x c, (univ.filter fun i => x ∈ H i ∧ c ∉ W i).card ≤ k

def Extend (H : I → Finset V) (B : I → Finset C) (k : ℕ) : Prop :=
  ∀ S f W, Legal H (allNames V C) B S f → Sparse H S f k → Few H W k →
    ∃ g : I → C, Legal H (allNames V C) B univ g ∧ (∀ i ∈ S, g i = f i) ∧
      ∀ i ∉ S, g i ∈ W i

def Extension : Prop :=
  ∃ T : ℕ, 0 < T ∧ ∀ (V I C : Type) [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (k : ℕ),
    4 ∣ Fintype.card V → T ≤ Fintype.card V → T*k ≤ Fintype.card V →
    Fintype.card C = Fintype.card V - 1 → (∀ i, (H i).card = 2) → Function.Injective H →
    (∀ x y, x ≠ y → ∃ i, H i = {x,y}) → Extend H (fun _ => (univ : Finset C)) k

theorem hole_degree (hf : Frame H l b) (hp : Physical H E D W u w) (x) :
    degree H Eᶜ x = (D x)ᶜ.card := by
  have h := degree_split H E x
  rw [hf.count,hp.balance] at h
  rw [card_compl]
  omega

end
end ListEFL.Layer
end LayerFrame

section LayerHoles
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

variable {s j : ℕ}
omit [DecidableEq I] in
theorem name (hf : Frame H l b) (R : Finset I) (f : I → C)
    (hb : ∀ x, degree H R x ≤ w) (hq : 0 < j) (hsize : R.card ≤ j*s)
    (hroom : 2*w+s < nv-1) (i : I) :
    ∃ c ∈ lists b l i, (∀ v ∈ H i, c ∈ allNames V C v ∧ c ∉ used H R f v) ∧
      (uses R f c).card < j := by
  let B := univ.filter fun c => j ≤ (uses R f c).card
  let X v := used H R f v
  have hX (v) : (X v).card ≤ w := card_image_le.trans (hb v)
  obtain ⟨x,y,_,he⟩ := card_eq_two.mp (hf.pair i)
  let U := X x ∪ X y ∪ B
  have hU : U.card < (lists b l i).card := by
    have hh := (card_union_le (X x ∪ X y) B).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hX x) (hX y)))
        (full_bound R f hq hsize))
    rw [lists,Function.comp_apply,hf.size]
    unfold U
    omega
  obtain ⟨c,hc,hcu⟩ := not_subset.mp
    (fun hsub : lists b l i ⊆ U => hU.not_ge (card_le_card hsub))
  simp only [U,X,B,mem_union,mem_filter,mem_univ,true_and,not_or,not_le] at hcu
  refine ⟨c,hc,?_,hcu.2⟩
  rw [he]
  intro v hv
  refine ⟨mem_univ _,?_⟩
  rcases mem_insert.mp hv with rfl|hv
  · exact hcu.1.1
  · rw [mem_singleton.mp hv]
    exact hcu.1.2

theorem preassign (hf₀ : Frame H l b) (R : Finset I) (d : C)
    (hb : ∀ x, degree H R x ≤ w) (hq : 0 < j) (hsize : R.card ≤ j*s)
    (hroom : 2*w+s < nv-1) :
    ∃ f, Legal H (allNames V C) (lists b l) R f ∧ ∀ c, (uses R f c).card ≤ j := by
  induction R using Finset.induction_on with
  | empty =>
    let c := d
    exact ⟨fun _ => c,by constructor <;> simp,by simp [uses]⟩
  | @insert i R hi ih =>
    have hsub := subset_insert i R
    have hb' (x) : degree H R x ≤ w :=
      (card_le_card (filter_subset_filter _ hsub)).trans (hb x)
    have hr := (card_le_card hsub).trans hsize
    obtain ⟨f,hf,hf'⟩ := ih hb' hr
    obtain ⟨c,hc,hv,hu⟩ := name hf₀ R f hb' hq hr hroom i
    let g := Function.update f i c
    have hgi : g i = c := Function.update_self ..
    have hgj (j) (hj : j ∈ R) : g j = f j :=
      Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    have hdiff (j) (hj : j ∈ R) (v) (hvi : v ∈ H i) (hvj : v ∈ H j) : g i ≠ g j := by
      rw [hgi,hgj _ hj]
      exact fun e => (hv v hvi).2 ((mem_used H).mpr ⟨j,hj,hvj,e.symm⟩)
    refine ⟨g,⟨?_,?_,?_⟩,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hgi.symm ▸ hc
      · rw [hgj j hj]; exact hf.row j hj
    · intro j hj v hvj
      rcases mem_insert.mp hj with rfl|hj
      · rw [hgi]; exact (hv v hvj).1
      · rw [hgj j hj]; exact hf.valid j hj v hvj
    · rintro j hj l hl hjl ⟨v,hvl⟩
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hvl
      rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hl with rfl|hl'
      · exact (hjl rfl).elim
      · exact hdiff _ hl' v h₁ h₂
      · exact (hdiff _ hj' v h₂ h₁).symm
      · rw [hgj j hj',hgj l hl']
        exact hf.proper j hj' l hl' hjl ⟨v,hvl⟩
    · intro d
      have he : uses R g d = uses R f d := filter_congr fun j hj => by rw [hgj j hj]
      unfold uses at he ⊢
      rw [filter_insert,he,hgi]
      split
      · subst d
        exact (card_insert_le _ _).trans hu
      · exact hf' d

theorem holes (hf : Frame H l b) (hp : Physical H E D W u w) (d : C)
    (ha : 0 < a) (hn : nv*w ≤ 2*(a*a)) (hr : 2*w+a < nv-1) :
    ∃ f, Legal H (allNames V C) (lists b l) Eᶜ f ∧ ∀ c, (uses Eᶜ f c).card ≤ a := by
  have hb (x) : degree H Eᶜ x ≤ w := (hole_degree hf hp x).le.trans (hp.vertex x)
  have he := sum_le_sum (s := univ) (fun x _ => hb x)
  rw [remaining_size H Eᶜ hf.pair,sum_const,smul_eq_mul,card_univ] at he
  exact preassign hf Eᶜ d hb ha (s := a) (by omega) hr

end
end ListEFL.Layer
end LayerHoles

section LayerReady
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable (hf : Frame H l b) (hp : Physical H E D W u w)
    (hg : Legal H (allNames V C) (lists b l) Eᶜ g)
    (hq : ∀ c, (uses Eᶜ g c).card ≤ a)
local notation "A" => rest H (allNames V C) Eᶜ g
local notation "P" => Weave.State.mk E (fun s => cond s D (A))
local notation "L" => fun s : Bool => cond s W (lists b l)

include hf hp in
theorem room (x : V) (f : Bool → C) (h : f true ∈ D x) :
    (Weave.possible H (L) (P) x f)ᶜ.card ≤ 2*w+1 := by
  let B := Eᶜ.filter (fun i => x ∈ H i) ∪
    E.filter (fun i => x ∈ H i ∧ f true ∉ W i)
  have hb : B.card ≤ 2*w := by
    have he := (card_union_le (Eᶜ.filter fun i => x ∈ H i)
      (E.filter fun i => x ∈ H i ∧ f true ∉ W i)).trans
        (Nat.add_le_add ((hole_degree hf hp x).le.trans (hp.vertex x)) (hp.incidence x _ h))
    exact he.trans (by omega)
  let Z := B.biUnion fun i => (H i).erase x
  have hz : Z.card ≤ B.card := by
    refine card_biUnion_le.trans ?_
    have he := sum_le_sum (s := B) (fun i hi => show ((H i).erase x).card ≤ 1 by
      have hx : x ∈ H i := (mem_union.mp hi).elim
        (fun hh => (mem_filter.mp hh).2) (fun hh => (mem_filter.mp hh).2.1)
      rw [card_erase_of_mem hx,hf.pair])
    simpa using he
  refine le_trans (card_le_card ?_) ((card_insert_le x Z).trans (by omega))
  intro y hy
  by_cases he : y = x
  · exact mem_insert.mpr (.inl he)
  obtain ⟨i,hi,hl⟩ := hf.full x y (Ne.symm he) (b (f false))
  have hi' : x ∈ H i := by simp [hi]
  have hi'' : y ∈ H i := by simp [hi]
  refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨i,?_,mem_erase.mpr ⟨he,hi''⟩⟩))
  by_cases hu : i ∈ E
  · refine mem_union_right _ (mem_filter.mpr ⟨hu,hi',?_⟩)
    intro hw
    apply mem_compl.mp hy
    refine mem_filter.mpr ⟨mem_univ _,i,hu,hi,?_⟩
    intro s
    cases s <;> simp [lists,hw,hl]
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr hu,hi'⟩)

include hf hp hg in
theorem left_over (x : V) : ((A) x).card = (D x).card := by
  rw [rest,card_sdiff_of_subset (used_sub H _ _ _ _ hg x),
    used_degree H _ _ _ _ hg,hole_degree hf hp,allNames,card_univ,card_compl]
  have := card_le_univ (D x)
  omega

include hf hg in
theorem support (c : C) : (column (A) c).card + 2*(uses Eᶜ g c).card = nv := by
  have hc : column (allNames V C) c = univ := by ext; simp [allNames]
  rw [column_split H _ _ _ _ hf.pair hg,hc,card_univ]

include hf hp hg in
theorem ready (he : 4 ∣ nv) : Weave.Live H (L) (P) (2*w+1) := by
  refine ⟨fun x => (left_over hf hp hg x).symm,?_,?_⟩
  · intro s c
    cases s
    · change (column (A) c).card % 2 = 0
      have := support hf hg c
      omega
    · exact hp.even c
  · intro x f h
    exact (room (g := g) hf hp x f (h true)).trans (Nat.le_add_right _ _)

end
end ListEFL.Layer
end LayerReady

section LayerAlign
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable (hf : Frame H l b) (hp : Physical H E D W u w)
    (hg : Legal H (allNames V C) (lists b l) Eᶜ g)
    (hq : ∀ c, (uses Eᶜ g c).card ≤ a)
local notation "A" => rest H (allNames V C) Eᶜ g
local notation "P" => Weave.State.mk E (fun s => cond s D (A))
local notation "L" => fun s : Bool => cond s W (lists b l)

structure Aligned (H : I → Finset V) (E : Finset I) (D : V → Finset C)
    (W B : I → Finset C) (g : I → C) (S : Finset I) (p q : I → C) (k : ℕ) : Prop where
  sub : S ⊆ E
  real : Legal H D W S p
  aux : Legal H (rest H (allNames V C) Eᶜ g) B S q
  equal : rest H D S p = rest H (rest H (allNames V C) Eᶜ g) S q
  bound : Sparse H S q k

include hf hp hg hq in
theorem align (he : 4 ∣ nv) (d : C) (hs : Weave.Size V (2*w+1) k)
    (h₁ : 26*w ≤ k) (h₂ : 26*(u+2*a) ≤ k) (h₃ : nv*(26*w) ≤ k*k) :
    ∃ S p q, Aligned H E D W (lists b l) g S p q k := by
  have hv (s : Bool) (x) : ((P).D s x)ᶜ.card ≤ w := by
    cases s
    · change ((A) x)ᶜ.card ≤ w
      have := hp.vertex x
      rwa [card_compl,left_over hf hp hg,← card_compl]
    · exact hp.vertex _
  have hc (s : Bool) (c) : (column ((P).D s) c)ᶜ.card ≤ u+2*a := by
    cases s
    · change (column (A) c)ᶜ.card ≤ u+2*a
      have := hq c
      have := support hf hg c
      rw [card_compl]
      omega
    · exact (hp.col c).trans (Nat.le_add_right _ _)
  obtain ⟨S,p,q,hs',hr,ht,hh,hl,_,hq'⟩ :=
    Weave.agreement hs (ready hf hp hg he) hf.pair d hv hc h₁ h₂ h₃
  exact ⟨S,p,q,hs',hr,ht,hh,hl,hq'⟩

def allowed (H : I → Finset V) (E : Finset I) (D : V → Finset C)
    (W : I → Finset C) (i : I) :=
  univ.filter fun c => i ∈ E → (∀ x ∈ H i, c ∈ D x) → c ∈ W i

omit [Fintype I] in
theorem mem_allowed : c ∈ allowed H E D W i ↔
    (i ∈ E → (∀ x ∈ H i, c ∈ D x) → c ∈ W i) := by simp [allowed]

include hp in
theorem few (hw : w ≤ k) : Few H (allowed H E D W) k := by
  constructor
  · intro i
    by_cases he : i ∈ E
    · refine le_trans (card_le_card ?_) ((hp.row i he).trans hw)
      intro c hc
      exact mem_compl.mpr fun hh => mem_compl.mp hc (mem_allowed.mpr fun _ _ => hh)
    · have : (allowed H E D W i)ᶜ = ∅ := by ext; simp [mem_allowed,he]
      simp [this]
  · intro x c
    by_cases hc : c ∈ D x
    · refine le_trans (card_le_card ?_) ((hp.incidence x c hc).trans hw)
      intro i hi
      obtain ⟨hv,hh⟩ := (mem_filter.mp hi).2
      have ht := mt mem_allowed.mpr hh
      push Not at ht
      exact mem_filter.mpr ⟨ht.1,hv,ht.2.2⟩
    · have he : (univ.filter fun i => x ∈ H i ∧ c ∉ allowed H E D W i) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hv,hh⟩ := (mem_filter.mp hi).2
        exact hh (mem_allowed.mpr fun _ hd => (hc (hd x hv)).elim)
      simp [he]

end
end ListEFL.Layer
end LayerAlign

section LayerCombine
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

omit [Fintype I] [Fintype V] [Fintype C] in
theorem combine (hf : Legal H D W S f) (hg : Legal H (rest H D S f) W R g)
    (hd : Disjoint S R) :
    ∃ h, Legal H D W (S ∪ R) h ∧ (∀ i ∈ S, h i = f i) ∧ (∀ i ∈ R, h i = g i) := by
  let h i := if i ∈ S then f i else g i
  have hl (i) (hi : i ∈ S) : h i = f i := ite_eq_left hi
  have hr (i) (hi : i ∈ R) : h i = g i := ite_eq_right (fun he => disjoint_left.mp hd he hi)
  have hx (i) (hi : i ∈ S) (j) (hj : j ∈ R) (he : (H i ∩ H j).Nonempty) :
      h i ≠ h j := by
    obtain ⟨v,hv⟩ := he
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hv
    rw [hl i hi,hr j hj]
    exact fun hh => (mem_sdiff.mp (hg.valid j hj v h₂)).2
      ((mem_used H).mpr ⟨i,hi,h₁,hh⟩)
  refine ⟨h,⟨?_,?_,?_⟩,hl,hr⟩
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rw [hl i hi]; exact hf.row i hi
    · rw [hr i hi]; exact hg.row i hi
  · intro i hi x hx
    rcases mem_union.mp hi with hi|hi
    · rw [hl i hi]; exact hf.valid i hi x hx
    · rw [hr i hi]; exact (mem_sdiff.mp (hg.valid i hi x hx)).1
  · intro i hi j hj hn he
    rcases mem_union.mp hi with h₁|h₁ <;> rcases mem_union.mp hj with h₂|h₂
    · rw [hl i h₁,hl j h₂]; exact hf.proper i h₁ j h₂ hn he
    · exact hx i h₁ j h₂ he
    · exact (hx j h₂ i h₁ (by rwa [inter_comm])).symm
    · rw [hr i h₁,hr j h₂]; exact hg.proper i h₁ j h₂ hn he

omit [Fintype I] [Fintype V] [Fintype C] in
theorem together (hs : Sparse H S f k) (hr : Sparse H R g m)
    (hl : ∀ i ∈ S, p i = f i) (hh : ∀ i ∈ R, p i = g i) :
    Sparse H (S ∪ R) p (k+m) := by
  refine ⟨fun x => (Schedule.degree_union H S R x).trans (Nat.add_le_add (hs.1 x) (hr.1 x)),?_⟩
  intro c
  have he : uses (S ∪ R) p c = uses S f c ∪ uses R g c := by
    unfold uses
    rw [filter_union,filter_congr (s := S) (q := fun i => f i = c) (fun i hi => by rw [hl i hi]),
      filter_congr (s := R) (q := fun i => g i = c) (fun i hi => by rw [hh i hi])]
  rw [he]
  exact (card_union_le _ _).trans (Nat.add_le_add (hs.2 c) (hr.2 c))

end
end ListEFL.Layer
end LayerCombine

section LayerFill
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable (hf : Frame H l b) (hp : Physical H E D W u w)
    (hg : Legal H (allNames V C) (lists b l) Eᶜ g)
    (hq : ∀ c, (uses Eᶜ g c).card ≤ a)
local notation "A" => rest H (allNames V C) Eᶜ g
local notation "P" => Weave.State.mk E (fun s => cond s D (A))
local notation "L" => fun s : Bool => cond s W (lists b l)

variable (ha : Aligned H E D W (lists b l) g S p q k)

include ha in
theorem residual (hs : Legal H (allNames V C) (lists b l) univ f)
    (h₁ : ∀ i ∈ Eᶜ, f i = g i) (h₂ : ∀ i ∈ S, f i = q i)
    (h₃ : ∀ i ∉ Eᶜ ∪ S, f i ∈ allowed H E D W i) :
    Legal H (rest H D S p) W (E \ S) f := by
  have hv (i) (hi : i ∈ E \ S) (x) (hx : x ∈ H i) : f i ∈ rest H D S p x := by
    obtain ⟨he,hn⟩ := mem_sdiff.mp hi
    rw [ha.equal]
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,?_⟩
    · intro hh
      obtain ⟨j,hj,ht,hj'⟩ := (mem_used H).mp hh
      have hji : j ≠ i := fun e => mem_compl.mp hj (e.symm ▸ he)
      exact hs.proper j (mem_univ _) i (mem_univ _) hji
        ⟨x,mem_inter.mpr ⟨ht,hx⟩⟩ ((h₁ j hj).trans hj')
    · intro hh
      obtain ⟨j,hj,ht,hj'⟩ := (mem_used H).mp hh
      have hji : j ≠ i := fun e => hn (e ▸ hj)
      exact hs.proper j (mem_univ _) i (mem_univ _) hji
        ⟨x,mem_inter.mpr ⟨ht,hx⟩⟩ ((h₂ j hj).trans hj')
  refine ⟨?_,hv,fun i _ j _ => hs.proper i (mem_univ _) j (mem_univ _)⟩
  intro i hi
  obtain ⟨he,hn⟩ := mem_sdiff.mp hi
  have hi' : i ∉ Eᶜ ∪ S := by simp [he,hn]
  exact mem_allowed.mp (h₃ i hi') he fun x hx => (mem_sdiff.mp (hv i hi x hx)).1

include hf hp hg hq ha in
theorem fill (hw : w ≤ a) (hc : Extend H (lists b l) (a+k)) :
    ∃ f, Legal H D W E f := by
  have hd : Disjoint Eᶜ S := disjoint_left.mpr fun _ hi hj => mem_compl.mp hi (ha.sub hj)
  obtain ⟨v,hv,h₁,h₂⟩ := combine hg ha.aux hd
  have hs : Sparse H Eᶜ g a :=
    ⟨fun x => (hole_degree hf hp _).le.trans ((hp.vertex x).trans hw),hq⟩
  obtain ⟨f,hl,he,hw'⟩ := hc _ _ _ hv (together hs ha.bound h₁ h₂) (few hp (by omega))
  have hh := residual ha hl
    (fun i hi => (he i (mem_union_left _ hi)).trans (h₁ i hi))
    (fun i hi => (he i (mem_union_right _ hi)).trans (h₂ i hi)) hw'
  obtain ⟨g',hg',_⟩ := combine ha.real hh (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  exact ⟨g',by rwa [union_sdiff_of_subset ha.sub] at hg'⟩

include hf hp in
theorem physical (he : 4 ∣ nv) (d : C)
    (ha' : 0 < a) (hw : w ≤ a) (hn : nv*w ≤ 2*(a*a)) (hr : 2*w+a < nv-1)
    (hs : Weave.Size V (2*w+1) k)
    (h₁ : 26*w ≤ k) (h₂ : 26*(u+2*a) ≤ k) (h₃ : nv*(26*w) ≤ k*k)
    (hc : Extend H (lists b l) (a+k)) : ∃ f, Legal H D W E f := by
  obtain ⟨g,hg,hg'⟩ := holes hf hp d ha' hn hr
  obtain ⟨S,p,q,ha⟩ := align hf hp hg hg' he d hs h₁ h₂ h₃
  exact fill hf hp hg hg' ha hw hc

end
end ListEFL.Layer
end LayerFill

section LayerRestrict
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {r : Fin t} (hf : Frame H l b)
local notation "U" => block l r
local notation "B" => block b r
local notation "G" => fun i : ↥(U) => H (Subtype.val i)
local notation "Ws" => fun i : ↥(U) => ListEFL.Near.pull (B) (W (Subtype.val i))
local notation "Ss" => ListEFL.Near.pull (U) S

omit [Fintype V] [DecidableEq I] in
theorem few_small (hw : Few H W k) :
    Few (G) (Ws) k := by
  constructor
  · intro i
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn))
      (hw.1 i.val)
    intro c hc
    exact mem_compl.mpr fun he => mem_compl.mp hc ((ListEFL.Near.pull_mem _ _).mpr he)
  · intro x c
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn))
      (hw.2 x c.val)
    intro i hi
    obtain ⟨hx,hn⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,hx,fun he => hn ((ListEFL.Near.pull_mem _ _).mpr he)⟩

variable {F : ↥(block l r) → ↥(block b r)}
    (hF : ∀ i : ↥(block l r), i.val ∈ S → (F i).val = f i.val)

include hF in
omit [Fintype V] in
theorem sparse_small (hs : Sparse H S f k) : Sparse (G) (Ss) F k := by
  constructor
  · intro x
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn))
      (hs.1 x)
    intro i hi
    obtain ⟨he,hx⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨(ListEFL.Near.pull_mem _ _).mp he,hx⟩
  · intro c
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ (Subtype.val_injective.injOn))
      (hs.2 c.val)
    intro i hi
    obtain ⟨he,hc⟩ := mem_filter.mp hi
    have hh := (ListEFL.Near.pull_mem _ _).mp he
    exact mem_filter.mpr ⟨hh,(hF i hh).symm.trans (congrArg Subtype.val hc)⟩

include hF in
omit [Fintype V] [DecidableEq C] in
theorem legal_small (hu : Legal H (allNames V C) (lists b l) S f) :
    Legal (G) (allNames V ↥(B)) (fun _ => univ) (Ss) F := by
  refine ⟨fun _ _ => mem_univ _,fun _ _ _ _ => mem_univ _,?_⟩
  intro i hi j hj hn he hh
  have hi' := (ListEFL.Near.pull_mem _ _).mp hi
  have hj' := (ListEFL.Near.pull_mem _ _).mp hj
  apply hu.proper _ hi' _ hj' (fun h => hn (Subtype.ext h)) he
  rw [← hF i hi',← hF j hj',hh]

include hf in
theorem single (hn : 2 ≤ nv) (hu : Legal H (allNames V C) (lists b l) S f)
    (hs : Sparse H S f k) (hw : Few H W k)
    (hc : Extend (G) (fun _ => (univ : Finset ↥(B))) k) :
    ∃ u : ↥(U) → C, (∀ i, b (u i) = r) ∧
      (∀ i j, i ≠ j → (H i.val ∩ H j.val).Nonempty → u i ≠ u j) ∧
      (∀ i, i.val ∈ S → u i = f i.val) ∧ ∀ i, i.val ∉ S → u i ∈ W i.val := by
  obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (B).card by rw [hf.size];omega)
  have he (i : ↥(U)) (hi : i.val ∈ S) : f i.val ∈ (B) := by
    have := hu.row _ hi
    simpa only [lists,Function.comp_apply,in_block,in_block.mp i.property] using this
  let z (i : ↥(U)) : ↥(B) := if h : i.val ∈ S then ⟨f i.val,he i h⟩ else ⟨d,hd⟩
  have hz (i : ↥(U)) (hi : i.val ∈ S) : (z i).val = f i.val := by simp [z,hi]
  obtain ⟨u,hl,hu',hw'⟩ :=
    hc _ _ _ (legal_small hz hu) (sparse_small hz hs) (few_small (l := l) (r := r) (b := b) hw)
  refine ⟨fun i => (u i).val,fun i => in_block.mp (u i).property,?_,?_,?_⟩
  · exact fun i j hij hhh hij' =>
      hl.proper i (mem_univ _) j (mem_univ _) hij hhh (Subtype.ext hij')
  · intro i hi
    dsimp only
    rw [hu' i ((ListEFL.Near.pull_mem _ _).mpr hi),hz i hi]
  · intro i hi
    exact (ListEFL.Near.pull_mem _ _).mp
      (hw' i (fun h' => hi ((ListEFL.Near.pull_mem _ _).mp h')))

end
end ListEFL.Layer
end LayerRestrict

section LayerParallel
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

def One (V : Type) [Fintype V] [DecidableEq V] (k : ℕ) : Prop :=
  ∀ (I C : Type) [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
    (H : I → Finset V),
    Fintype.card C = Fintype.card V - 1 → (∀ i, (H i).card = 2) → Function.Injective H →
    (∀ x y, x ≠ y → ∃ i, H i = {x,y}) → Extend H (fun _ => (univ : Finset C)) k

theorem parallel (hf : Frame H l b) (hn : 2 ≤ nv) (hc : One V k) :
    Extend H (lists b l) k := by
  intro S f W hu hs hw
  have one (r : Fin t) :
      Extend (fun i : ↥(block l r) => H i.val) (fun _ => (univ : Finset ↥(block b r))) k := by
    refine hc _ _ _ ?_ (fun i => hf.pair _) ?_ ?_
    · rw [Fintype.card_coe,hf.size]
    · intro i j he
      exact Subtype.ext (hf.unique _ _ he
        ((in_block.mp i.property).trans (in_block.mp j.property).symm))
    · intro x y hxy
      obtain ⟨i,he,hi⟩ := hf.full x y hxy r
      exact ⟨⟨i,in_block.mpr hi⟩,he⟩
  choose v hv hp he ha using fun r => single hf hn hu hs hw (one r)
  let g (i : I) := v (l i) ⟨i,in_block.mpr rfl⟩
  have hg (i) : b (g i) = l i := hv (l i) _
  have hg' (i r) (hi : l i = r) : g i = v r ⟨i,in_block.mpr hi⟩ := by subst r;rfl
  refine ⟨g,⟨fun i _ => in_block.mpr (hg i),fun _ _ _ _ => mem_univ _,?_⟩,?_,?_⟩
  · intro i _ j _ hn' hx hh
    have hji : l j = l i := by rw [← hg j,← hg i,hh]
    exact hp (l i) ⟨i,in_block.mpr rfl⟩ ⟨j,in_block.mpr hji⟩
      (fun h => hn' (congrArg Subtype.val h)) hx (hh.trans (hg' _ _ hji))
  · intro i hi
    exact he (l i) ⟨i,in_block.mpr rfl⟩ hi
  · intro i hi
    exact ha (l i) ⟨i,in_block.mpr rfl⟩ hi

end
end ListEFL.Layer
end LayerParallel

section LayerGrid
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

abbrev Pair (V : Type) [Fintype V] := ↥((univ : Finset V).powersetCard 2)
abbrev Cell (V : Type) [Fintype V] (t : ℕ) := Fin t × Pair V

def edge : Cell V t → Finset V := fun j => j.2.val

omit [DecidableEq V] in
theorem edge_pair (i : Cell V t) : (edge i).card = 2 := (mem_powersetCard.mp i.2.property).2

def cell (r : Fin t) (x y : V) (h : x ≠ y) : Cell V t :=
  (r,⟨{x,y},mem_powersetCard.mpr ⟨subset_univ _,by
    rw [card_insert_of_notMem (by simp [h]),card_singleton]⟩⟩)

theorem edge_deg (t : ℕ) (x : V) : deg (edge (t := t)) x = t*(nv-1) := by
  let Y := univ.erase x
  let f (p : Fin t × ↥Y) := cell p.1 x p.2.val (mem_erase.mp p.2.property).1.symm
  have hin : Function.Injective f := by
    rintro ⟨r,y⟩ ⟨s,z⟩ he
    refine Prod.ext (congrArg (fun z : Cell V t => z.1) he) (Subtype.ext ?_)
    have hh : ({x,y.val} : Finset V) = {x,z.val} := congrArg edge he
    have hm : y.val ∈ ({x,z.val} : Finset V) := by rw [← hh];simp
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mem_erase.mp y.property).1)
  have hE : (univ.filter fun i : Cell V t => x ∈ edge i) = univ.image f := by
    ext i
    constructor
    · intro hi
      have hh := (mem_filter.mp hi).2
      have hq : ((edge i).erase x).card = 1 := by rw [card_erase_of_mem hh,edge_pair]
      obtain ⟨y,hy⟩ := card_eq_one.mp hq
      have hne := (mem_erase.mp (show y ∈ (edge i).erase x by simp [hy])).1
      let z : ↥Y := ⟨y,mem_erase.mpr ⟨hne,mem_univ _⟩⟩
      refine mem_image.mpr ⟨(i.1,z),mem_univ _,Prod.ext rfl (Subtype.ext ?_)⟩
      change ({x,y} : Finset V) = edge i
      rw [← hy,insert_erase hh]
    · rintro hi
      obtain ⟨p,_,rfl⟩ := mem_image.mp hi
      exact mem_filter.mpr ⟨mem_univ _,mem_insert_self _ _⟩
  rw [deg,hE,card_image_of_injective _ hin,card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_coe,show Y = univ.erase x from rfl,
    card_erase_of_mem (mem_univ x),card_univ]

omit [DecidableEq C] in
theorem groups (hc : nc = t*n) : ∃ b : C → Fin t, ∀ r, (block b r).card = n := by
  let e : C ≃ Fin t × Fin n := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hc])
  refine ⟨fun c => (e c).1,?_⟩
  intro r
  let f (j : Fin n) := e.symm (r,j)
  have hin : Function.Injective f := fun _ _ he => congrArg Prod.snd (e.symm.injective he)
  have he : block (fun c => (e c).1) r = univ.image f := by
    ext c
    rw [in_block]
    constructor
    · intro h
      exact mem_image.mpr ⟨(e c).2,mem_univ _,by simp [f,← h]⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      simp [f]
  rw [he,card_image_of_injective _ hin,card_univ,Fintype.card_fin]

omit [DecidableEq C] in
theorem grid (hc : nc = t*(nv-1)) :
    ∃ b : C → Fin t, Frame (edge (V := V)) Prod.fst b := by
  obtain ⟨b,hb⟩ := groups hc
  refine ⟨b,edge_pair,fun x y h r => ⟨cell r x y h,rfl,rfl⟩,
    fun i j he hl => Prod.ext hl (Subtype.ext he),fun x => (edge_deg t x).trans hc.symm,hb⟩

end
end ListEFL.Layer
end LayerGrid

section LayerMap
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

omit [DecidableEq I] in
theorem embed (h : Demands.Near H D W t u w) :
    ∃ (e : I ↪ Cell V t) (U : Cell V t → Finset C),
      (∀ i, edge (e i) = H i) ∧ (∀ i, U (e i) = W i) := by
  obtain ⟨m,hm⟩ := SlotGrid.label_copies H h.pair h.cap
  let e (i : I) : Cell V t :=
    (m i,⟨H i,mem_powersetCard.mpr ⟨subset_univ _,h.pair i⟩⟩)
  have hin : Function.Injective e := fun i j he =>
    hm _ _ (congrArg edge he) (congrArg Prod.fst he)
  have ht (j) : ∃ T : Finset C, ∀ i, e i = j → T = W i := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      exact ⟨W i,fun i' he => congrArg W (hin he).symm⟩
    · exact ⟨∅,fun i hi => (hj ⟨i,hi⟩).elim⟩
  choose U hu using ht
  exact ⟨⟨e,hin⟩,U,fun _ => rfl,fun i => hu _ i rfl⟩

variable {J : Type} [Fintype J] [DecidableEq J] {G : J → Finset V} {U : J → Finset C}
    (e : I ↪ J) (he : ∀ i, G (e i) = H i) (hl : ∀ i, U (e i) = W i)
    (h : Demands.Near H D W t u w)

include he hl h in
omit [Fintype J] [DecidableEq I] in
theorem mapped : Physical G (univ.image e) D U u w := by
  refine ⟨?_,fun c => (h.supply c).1,?_,?_,?_,?_⟩
  · intro x
    rw [degree,filter_image,card_image_of_injective _ e.injective,← h.balance,deg]
    simp_rw [he]
  · intro c
    rw [card_compl]
    have := (h.supply c).2
    omega
  · intro x
    rw [card_compl]
    have := h.vertex x
    omega
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [hl,card_compl]
    have := h.row j
    omega
  · intro x c hc
    rw [filter_image,card_image_of_injective _ e.injective]
    simp_rw [he,hl]
    exact h.incidence x c hc

include he hl h in
omit [Fintype J] [DecidableEq I] in
theorem unmap {F : J → C} (hg : Legal G D U (univ.image e) F) : Exact H D W := by
  have hm (i) : e i ∈ univ.image e := mem_image_of_mem _ (mem_univ i)
  have hf : Legal H D W univ (F ∘ e) := by
    refine ⟨fun i _ => ?_,fun i _ x hx => ?_,fun i _ j _ hn hh => ?_⟩
    · rw [← hl];exact hg.row _ (hm i)
    · exact hg.valid _ (hm i) _ (by rwa [he])
    · exact hg.proper _ (hm i) _ (hm j) (fun h' => hn (e.injective h')) (by rwa [he,he])
  refine ⟨F ∘ e,fun i => hf.row _ (mem_univ i),
    fun i j => hf.proper _ (mem_univ i) _ (mem_univ j),?_⟩
  intro x c
  have hu : used H univ (F ∘ e) x = D x := by
    refine eq_of_subset_of_card_le (used_sub H D W _ _ hf x) ?_
    rw [used_degree H D W _ _ hf,← h.balance]
    exact le_rfl
  rw [← hu,mem_used]
  simp

end
end ListEFL.Layer
end LayerMap

section LayerNumbers
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

variable {T d : ℕ}

theorem scales (hd : d = 2000*(T+1)) (hn : 4*d*d ≤ n)
    (hu : 4*d*d*(u+w) ≤ n) :
    ∃ a : ℕ, 0 < a ∧ w ≤ a ∧ n*w ≤ 2*(a*a) ∧ 2*w+a < n-1 ∧
      100 ≤ 100*a ∧ 12*(100*a)+2*(2*w+1) < n ∧
      26*w ≤ 100*a ∧ 26*(u+2*a) ≤ 100*a ∧ n*(26*w) ≤ 100*a*(100*a) ∧
      T ≤ n ∧ T*(a+100*a) ≤ n := by
  have h₀ : 2000 ≤ d := by omega
  have hd' : 0 < d := by omega
  have hd'' : d ≤ 4*d*d := by
    have := Nat.le_mul_of_pos_right (4*d) hd'
    omega
  let a := n/d
  have h₁ : d*a ≤ n := Nat.mul_div_le n d
  have h₂ : 1 ≤ a := (Nat.le_div_iff_mul_le hd').mpr (by simpa using hd''.trans hn)
  have h₃ : n ≤ 2*d*a := by
    have hlt : n < d*(a+1) := Nat.lt_mul_div_succ n hd'
    have he := Nat.mul_le_mul_left d h₂
    linarith only [hlt,he]
  have h₄ : 2*d*(u+w) ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ hd'
    linarith only [hu,h₃]
  have h₅ : u+w ≤ a :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2*d by omega)).trans h₄
  have h₆ : n*w ≤ a*a := by
    have hx := Nat.mul_le_mul_left (2*d) (Nat.le_add_left w u)
    have := Nat.mul_le_mul_right a (hx.trans h₄)
    linarith only [this,Nat.mul_le_mul_right w h₃]
  have h₇ : 2000*a ≤ n := (Nat.mul_le_mul_right _ h₀).trans h₁
  have ht : T*(a+100*a) ≤ n := by
    rw [hd] at h₁
    linarith only [h₁,Nat.zero_le (T*a),Nat.zero_le a]
  refine ⟨a,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_,
    by omega,ht⟩
  linarith only [h₆,Nat.zero_le (a*a)]

end
end ListEFL.Layer
end LayerNumbers
