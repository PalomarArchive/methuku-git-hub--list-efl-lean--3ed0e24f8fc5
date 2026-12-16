module

public import ListEFL.LatinTrades
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section LatinAction
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i o : X × Y}
variable {D E I' J' : Bag X Y Z}

/-- The displayed output is reserved for the next trade. All other
output triples already satisfy the list restriction. -/
def Action (L : Square X Y Z) (A : X → Y → Z → Prop) (R : Finset (X × Y))
    (D : Bag X Y Z) := ∃ E, Trade (part L R) (D+E) ∧ Valid A E

omit [Fintype X] [Fintype Y] [Fintype Z]
section
theorem Action.join (hs : Action L A S D) (ht : Action L A T E) (hd : Disjoint S T) :
    Action L A (S ∪ T) (D+E) := by
  obtain ⟨U,hu,hU⟩ := hs
  obtain ⟨V,hv,hV⟩ := ht
  refine ⟨U+V,?_,hU.add hV⟩
  rw [part_add hd,add_add_add_comm D E U V]
  exact hu.add hv

theorem Action.open_all (L : Square X Y Z) (A : X → Y → Z → Prop) (S : Finset (X × Y)) :
    Action L A S (part L S) :=
  ⟨0,by rw [add_zero];exact Trade.refl _,by simp [Valid]⟩

theorem Action.run (ha : Action L A S D) (ht : Trade D (E+J')) (hv : Valid A J') :
    Action L A S E := by
  obtain ⟨U,hu,hU⟩ := ha
  refine ⟨J'+U,?_,hv.add hU⟩
  rw [← add_assoc]
  exact hu.trans (ht.add (Trade.refl U))

theorem Action.cast (ha : Action L A S D) (he : D = E) : Action L A S E := he ▸ ha

theorem Trade.alter (h : Trade D E) (h₁ : D = I') (h₂ : E = J') : Trade I' J' :=
  h₁ ▸ h₂ ▸ h

theorem Window.open_bottom (hw : Window L A B x u y v) :
    Action L A (rect (x,y) (u,v)) (unit u y (L x y)) := by
  refine ⟨unit x y (L u y) + unit x v (L x y) + unit u v (L u y),?_,?_⟩
  · exact hw.trade.alter rfl (by unfold four;ac_rfl)
  · exact ((valid_unit.mpr hw.rootOK).add (valid_unit.mpr hw.rightOK)).add
      (valid_unit.mpr hw.cornerOK)

theorem two_cells (hy : y ≠ v) : part L {(x,y),(x,v)} =
    unit x y (L x y) + unit x v (L x v) := by
  rw [part_insert (by simp [hy])]
  simp [part,unit,entry]

end

end
end ListEFL.Latin
end LatinAction

section LatinSwing
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o : X} {a b : Y} {s t : Z}

def base (x p q : X) (y v : Y) : Finset (X × Y) := {(x,y),(x,v),(p,y),(q,v)}

def domain (x p q o : X) (y v a b : Y) : Finset (X × Y) :=
  {(x,y),(x,v)} ∪ (rect (p,y) (o,a) ∪ rect (q,v) (o,b))

structure Pair (L : Square X Y Z) (x p q : X) (y v : Y) : Prop where
  diff : y ≠ v
  first : L p y = L x v
  second : L q v = L x y

structure Swing (L : Square X Y Z) (A : X → Y → Z → Prop) (B : X → Y → Prop)
    (x p q o : X) (y v a b : Y) : Prop where
  init : Pair L x p q y v
  distinct : x ≠ o
  step₁ : Window L A B p o y a
  step₂ : Window L A B q o v b
  ok : ¬ A x v (L x y)
  low₁ : ¬ A o y (L x y)
  low₂ : ¬ A o v (L x v)

omit [Fintype X] [Fintype Y] [Fintype Z]
section
theorem Pair.left (h : Pair L x p q y v) : x ≠ p := by
  intro hh
  subst p
  exact h.diff (L.row_inj _ h.first)

theorem Pair.right (h : Pair L x p q y v) : x ≠ q := by
  intro hh
  subst q
  exact h.diff (L.row_inj _ h.second.symm)

theorem Swing.apart (h : Swing L A B x p q o y v a b) :
    Disjoint (rect (p,y) (o,a)) (rect (q,v) (o,b)) := by
  have h₁ : L o a = L x v := h.step₁.main.symm.trans h.init.first
  have h₂ : L o b = L x y := h.step₂.main.symm.trans h.init.second
  have h₃ : v ≠ a := fun he => h.distinct (L.col_inj v (h₁.symm.trans (congrArg (L o) he.symm)))
  have h₄ : y ≠ b := fun he => h.distinct (L.col_inj y (h₂.symm.trans (congrArg (L o) he.symm)))
  have h₅ : a ≠ b := by
    rintro rfl
    exact h.init.diff (L.row_inj x (h₂.symm.trans h₁))
  have h₆ := h.init.diff
  apply disjoint_left.mpr
  rintro ⟨i,j⟩ hj hk
  simp only [rect,mem_insert,mem_singleton,Prod.mk.injEq] at hj hk
  grind

theorem Swing.clear (h : Swing L A B x p q o y v a b) :
    Disjoint ({(x,y),(x,v)} : Finset (X × Y)) (rect (p,y) (o,a) ∪ rect (q,v) (o,b)) := by
  have h₁ := h.init.left
  have h₂ := h.init.right
  have h₃ := h.distinct
  apply disjoint_left.mpr
  rintro ⟨i,j⟩ hj hk
  simp only [rect,mem_union,mem_insert,mem_singleton,Prod.mk.injEq] at hj hk
  grind

theorem Swing.action (h : Swing L A B x p q o y v a b) :
    Action L A (domain x p q o y v a b) (unit x y (L x v)) := by
  have hu := h.step₁.open_bottom.join h.step₂.open_bottom h.apart
  have hd := (Action.open_all L A _).join hu h.clear
  rw [two_cells h.init.diff,h.init.first,h.init.second] at hd
  have hr := four_swap x o y v (L x y) (L x v)
  refine hd.run (J' := unit x v (L x y) + unit o y (L x y) + unit o v (L x v))
    (hr.alter ?_ ?_) ?_
  · unfold four;ac_rfl
  · unfold four;ac_rfl
  · exact ((valid_unit.mpr h.ok).add (valid_unit.mpr h.low₁)).add (valid_unit.mpr h.low₂)
end

end
end ListEFL.Latin
end LatinSwing

section LatinStock
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o : X} {a b : Y} {s t : Z}

structure Stock (X Y Z : Type) where
  block : X → Y → Prop
  row : X → Prop
  col : Y → Prop
  sym : Z → Prop

def Stock.flip (K : Stock X Y Z) : Stock Y X Z :=
  ⟨fun y x => K.block x y,K.col,K.row,K.sym⟩

def Stock.extend (K : Stock X Y Z) (R : Finset (X × Y)) : Stock X Y Z :=
  {K with block := fun x y => K.block x y ∨ sits R x y}

def OK (L : Square X Y Z) (K : Stock X Y Z) (x : X) (y : Y) :=
  ¬ K.block x y ∧ ¬ K.row x ∧ ¬ K.col y ∧ ¬ K.sym (L x y)

def Safe (L : Square X Y Z) (K : Stock X Y Z) (R : Finset (X × Y)) :=
  ∀ i ∈ R, OK L K i.1 i.2

structure Room (L : Square X Y Z) (K : Stock X Y Z) (k : ℕ) : Prop where
  lines : Lines L K.block k
  rows : Small K.row k
  cols : Small K.col k
  syms : Small K.sym k

variable {K : Stock X Y Z}

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Safe.extend_iff : Safe L (K.extend S) T ↔ Safe L K T ∧ Disjoint T S := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_,disjoint_left.mpr (fun i hi hs => (h i hi).1 (Or.inr hs))⟩
    exact ⟨fun hh => (h i hi).1 (.inl hh),(h i hi).2⟩
  · rintro ⟨h,hd⟩ i hi
    exact ⟨fun hh => hh.elim (h i hi).1 (disjoint_left.mp hd hi),(h i hi).2⟩

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Safe.union (hs : Safe L K S) (ht : Safe L K T) : Safe L K (S ∪ T) :=
  fun i hi => (mem_union.mp hi).elim (hs i) (ht i)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Safe.sub (hs : Safe L K S) (h : T ⊆ S) : Safe L K T :=
  fun i hi => hs i (h hi)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem safe_one : Safe L K {i} ↔ OK L K i.1 i.2 := by simp [Safe]

omit [Fintype Z] in
theorem all_lines (L : Square X Y Z) (S : Finset (X × Y)) (hs : S.card ≤ k) :
    Lines L (sits S) k := by
  exact lines_iff.mpr ⟨fun _ => (card_filter_le _ _).trans hs,
    fun _ => (card_filter_le _ _).trans hs,fun _ => (card_filter_le _ _).trans hs⟩

omit [Fintype Z] in
theorem Lines.or (hB : Lines L B k) {C : X → Y → Prop} (hC : Lines L C h) :
    Lines L (fun x y => B x y ∨ C x y) (k+h) :=
  ⟨⟨fun x => (hB.row x).add (hC.row x),fun y => (hB.col y).add (hC.col y)⟩,
    fun z => (hB.trace z).add (hC.trace z)⟩

theorem Room.extend (hK : Room L K k) (S : Finset (X × Y)) (hs : S.card ≤ h) :
    Room L (K.extend S) (k+h) :=
  ⟨hK.lines.or (all_lines _ _ hs),hK.rows.weaken (by omega),hK.cols.weaken (by omega),
    hK.syms.weaken (by omega)⟩

theorem Room.flip (hK : Room L K k) : Room L.flip K.flip k :=
  ⟨hK.lines.flip,hK.cols,hK.rows,hK.syms⟩

end
end ListEFL.Latin
end LatinStock

section LatinSeed
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o : X} {a b : Y} {s t : Z}
variable {K : Stock X Y Z}
local notation "c₁" => L.cy x t
local notation "r₁" => L.rx y t
local notation "r₂" => L.rx (L.cy x t) (L x y)

def seed (L : Square X Y Z) (x : X) (y : Y) (t : Z) :=
  base x (L.rx y t) (L.rx (L.cy x t) (L x y)) y (L.cy x t)

def Accept (L : Square X Y Z) (A : X → Y → Z → Prop) (K : Stock X Y Z)
    (x : X) (y : Y) (t : Z) : Prop :=
  L x y ≠ t ∧ Safe L K (seed L x y t) ∧ ¬ A x (L.cy x t) (L x y)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Accept.pair (hh : Accept L A K x y t) :
    Pair L x (r₁) (r₂) y (c₁) := by
  refine ⟨?_,by simp,by simp⟩
  intro he
  exact hh.1 ((congrArg (L x) he).trans (L.cy_val _ _))

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Accept.extend (hh : Accept L A K x y t) (hd : Disjoint (seed L x y t) R) :
    Accept L A (K.extend R) x y t := ⟨hh.1,Safe.extend_iff.mpr ⟨hh.2.1,hd⟩,hh.2.2⟩

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem seed_size : (seed L x y t).card ≤ 4 := by
  have h₁ := card_insert_le (x,y) {(x,c₁),(r₁,y),(r₂,c₁)}
  have h₂ := card_insert_le (x,c₁) {(r₁,y),(r₂,c₁)}
  have h₃ := card_insert_le (r₁,y) {(r₂,c₁)}
  rw [card_singleton] at h₃
  unfold seed base
  omega

theorem Room.row (hK : Room L K k) (hx : ¬ K.row x) :
    Small (fun v => ¬ OK L K x v) (3*k) := by
  have hh := (hK.lines.row x).add (hK.cols.add (hK.syms.pull (L x) (L.row_inj x)))
  refine (hh.weaken (by omega : k+(k+k) ≤ 3*k)).mono ?_
  intro v hv
  by_contra! hh'
  exact hv ⟨hh'.1,hx,hh'.2⟩

theorem Room.col (hK : Room L K k) (hy : ¬ K.col y) :
    Small (fun u => ¬ OK L K u y) (3*k) := by
  have hh := (hK.lines.col y).add (hK.rows.add (hK.syms.pull _ (L.col_inj y)))
  refine (hh.weaken (by omega : k+(k+k) ≤ 3*k)).mono ?_
  intro u hu
  by_contra! hh'
  exact hu ⟨hh'.1,hh'.2.1,hy,hh'.2.2⟩

theorem Room.trace (hK : Room L K k) (hz : ¬ K.sym z) :
    Small (fun u => ¬ OK L K u (L.cy u z)) (3*k) := by
  have hh := (hK.lines.trace z).add (hK.rows.add
    (hK.cols.pull (L.trace z) (L.trace z).injective))
  refine (hh.weaken (by omega : k+(k+k) ≤ 3*k)).mono ?_
  intro u hu
  by_contra! hh'
  exact hu ⟨hh'.1,hh'.2.1,hh'.2.2,by rwa [L.cy_val]⟩

theorem Room.diagonal (hK : Room L K k) (hz : ¬ K.sym z) :
    Small (fun v => ¬ OK L K (L.rx v z) v) (3*k) := by
  have hh := (hK.trace hz).pull (L.trace z).symm (L.trace z).symm.injective
  refine hh.mono ?_
  intro v hv
  change ¬ OK L K (L.rx v z) (L.cy (L.rx v z) z)
  rw [show L.cy (L.rx v z) z = v from (L.trace _).apply_symm_apply _]
  exact hv

theorem Room.accept (hK : Room L K k) (ha : Thin A r) (hxy : OK L K x y) :
    Small (fun t => ¬ Accept L A K x y t) (9*k+r+1) := by
  have hr := (hK.row hxy.2.1).pull (L.cy x) (L.row x).symm.injective
  have hc := (hK.col hxy.2.2.1).pull (L.rx y) (L.col y).symm.injective
  have hd := (hK.diagonal hxy.2.2.2).pull (L.cy x) (L.row x).symm.injective
  have he := (ha.xz x (L x y)).pull (L.cy x) (L.row x).symm.injective
  have hh := (((hr.add hc).add hd).add he).add (singleton (L x y))
  refine (hh.weaken (show 3*k+3*k+3*k+r+1 ≤ 9*k+r+1 by omega)).mono ?_
  intro z hz
  by_contra hn
  simp only [not_or,not_not] at hn
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hn
  refine hz ⟨Ne.symm h₅,?_,h₄⟩
  intro i hi
  simp only [seed,base,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact hxy
  · exact h₁
  · exact h₂
  · exact h₃

include P in
theorem Pair.parallel (hp : Pair L x p q y v) : P.sideX p = P.sideX q := by
  have h₁ := congrArg P.sideZ hp.first
  have h₂ := congrArg P.sideZ hp.second
  rw [P.shape,P.shape] at h₁ h₂
  generalize P.sideX p = a, P.sideX q = b, P.sideX x = c, P.sideY y = e,
    P.sideY v = f at h₁ h₂ ⊢
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> simp_all

end
end ListEFL.Latin
end LatinSeed

section LatinAux
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o : X} {a b : Y} {s t : Z}
variable {K : Stock X Y Z}
local notation "c₁" => L.cy x t
local notation "r₁" => L.rx y t
local notation "r₂" => L.rx (L.cy x t) (L x y)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Window.safe (h : Window L A K.block x u y v) (hk : OK L K x y)
    (hu : ¬ K.row u) (hv : ¬ K.col v) (hz : ¬ K.sym (L u y)) :
    Safe L K (rect (x,y) (u,v)) := by
  intro i hi
  simp only [rect,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact hk
  · exact ⟨h.bottom,hu,hk.2.2.1,hz⟩
  · exact ⟨h.right,hk.2.1,hv,by simpa only [h.other] using hz⟩
  · exact ⟨h.corner,hu,hv,by simpa only [h.main] using hk.2.2.2⟩

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Swing.safe (hs : Swing L A K.block x p q o y v a b)
    (hc : Safe L K (base x p q y v)) (ho : ¬ K.row o)
    (ha : ¬ K.col a) (hb : ¬ K.col b)
    (h₁ : ¬ K.sym (L o y)) (h₂ : ¬ K.sym (L o v)) :
    Safe L K (domain x p q o y v a b) := by
  have hh (i) (hi : i ∈ ({(x,y),(x,v)} : Finset (X × Y))) : i ∈ base x p q y v := by
    simp [base] at hi ⊢
    exact hi.imp id Or.inl
  have hx := hc (p,y) (by simp [base])
  have hy := hc (q,v) (by simp [base])
  exact (hc.sub hh).union ((hs.step₁.safe hx ho ha h₁).union (hs.step₂.safe hy ho hb h₂))

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem domain_size (x p q o : X) (y v a b : Y) : (domain x p q o y v a b).card ≤ 10 := by
  unfold domain
  refine (card_union_le _ _).trans ?_
  have h₁ := (card_union_le _ _).trans
    (Nat.add_le_add (rect_card (p,y) (o,a)) (rect_card (q,v) (o,b)))
  have h₂ := card_insert_le (x,y) {(x,v)}
  rw [card_singleton] at h₂
  omega

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem core_sub (x p q o : X) (y v a b : Y) : base x p q y v ⊆ domain x p q o y v a b := by
  intro i hi
  simp only [base,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> simp [domain,rect]

include P in
theorem can_swing (ha : Thin A r) (hd : Diag L A h) (hk : Room L K k)
    (hi : Pair L x p q y v) (hv : ¬ A x v (L x y))
    (hn : m+11*k+8*r+2*h+1 < nx) :
    ∃ o a b, Swing L A K.block x p q o y v a b ∧ ¬ K.row o ∧ ¬ K.col a ∧ ¬ K.col b ∧
      ¬ K.sym (L o y) ∧ ¬ K.sym (L o v) := by
  have hs : Small (fun o => P.sideX o = P.sideX p) m := (P.rows _).le
  have h₁ := (windows P ha hd hk.lines p y).add (windows P ha hd hk.lines q v)
  have h₂ := hk.rows.add ((hk.cols.pull (L.trace (L p y)) (L.trace _).injective).add
    (hk.cols.pull (L.trace (L q v)) (L.trace _).injective))
  have h₃ := (hk.syms.pull _ (L.col_inj y)).add (hk.syms.pull _ (L.col_inj v))
  have h₄ := (ha.yz y (L x y)).add (ha.yz v (L x v))
  have hh := (hs.add h₁).add ((h₂.add h₃).add (h₄.add (singleton x)))
  obtain ⟨o,ho⟩ := hh.out (by omega)
  simp only [not_or] at ho
  obtain ⟨⟨hne,hw₁,hw₂⟩,⟨⟨hr,ha',hb'⟩,hz,hz'⟩,⟨hl,hl'⟩,hx⟩ := ho
  have hw := not_not.mp (fun ht => hw₁ ⟨Ne.symm hne,ht⟩)
  have he : P.sideX q ≠ P.sideX o := (hi.parallel P) ▸ Ne.symm hne
  have hw' := not_not.mp (fun ht => hw₂ ⟨he,ht⟩)
  exact ⟨o,_,_,⟨hi,Ne.symm hx,hw,hw',hv,hl,hl'⟩,hr,ha',hb',hz,hz'⟩

end
end ListEFL.Latin
end LatinAux

section LatinTurn
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o : X} {a b : Y} {s t : Z}
variable {K : Stock X Y Z}
local notation "c₁" => L.cy x t
local notation "r₁" => L.rx y t
local notation "r₂" => L.rx (L.cy x t) (L x y)

def turn (S : Finset (X × Y)) := S.map (⟨Prod.swap, Prod.swap_injective⟩ : X × Y ↪ Y × X)

def reflect (a : X × Y × Z) := (a.2.1,a.1,a.2.2)

def other (A : X → Y → Z → Prop) := fun y x z => A x y z

section
omit [Fintype X] [Fintype Y] [Fintype Z]
@[simp] theorem turned {i : Y × X} : i ∈ turn S ↔ i.swap ∈ S := by
  obtain ⟨v,u⟩ := i
  simp [turn,mem_map,Prod.swap]

@[simp] theorem turn_size (S : Finset (X × Y)) : (turn S).card = S.card := card_map _

@[simp] theorem turn_back (S : Finset (X × Y)) : turn (turn S) = S := by ext;simp

theorem turn_disjoint {U : Finset (Y × X)} : Disjoint (turn S) U ↔ Disjoint S (turn U) := by
  simp only [disjoint_left]
  constructor
  · intro h a ha hb
    exact h (a := a.swap) (by simpa using ha) (turned.mp hb)
  · intro h a ha hb
    exact h (turned.mp ha) (by simpa using hb)

theorem Trade.turn (ht : Trade D E) : Trade (D.map reflect) (E.map reflect) := by
  constructor
  · simp only [Multiset.map_map,show (xy ∘ reflect : X × Y × Z → Y × X) = Prod.swap ∘ xy from rfl]
    rw [← Multiset.map_map,← Multiset.map_map,ht.cell]
  · rw [Multiset.map_map,Multiset.map_map]
    exact ht.col
  · rw [Multiset.map_map,Multiset.map_map]
    exact ht.row

theorem part_turn : part L.flip (turn S) = (part L S).map reflect := by
  rw [part,turn,map_val,part,Multiset.map_map,Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  rintro ⟨x,y⟩ _
  simp [entry,reflect]

theorem Valid.turn (h : Valid A D) : Valid (other A) (D.map reflect) := by
  intro t ht
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp ht
  exact h v hv

theorem Action.turn (h : Action L A S D) : Action L.flip (other A) (turn S) (D.map reflect) := by
  obtain ⟨T,ht,hv⟩ := h
  refine ⟨_,?_,hv.turn⟩
  rw [part_turn,← Multiset.map_add]
  exact ht.turn

theorem OK.turn (hh : OK L K x y) : OK L.flip K.flip y x := by
  refine ⟨hh.1,hh.2.2.1,hh.2.1,?_⟩
  rw [L.flip_apply]
  exact hh.2.2.2

theorem Safe.turn (hh : Safe L K S) : Safe L.flip K.flip (turn S) := by
  rintro ⟨v,u⟩ hi
  exact (hh _ (turned.mp hi)).turn

theorem turn_sub (hs : S ⊆ T) : turn S ⊆ turn T :=
  fun _ h => turned.mpr (hs (turned.mp h))
end

include P in
theorem generate (ha : Thin A r) (hd : Diag L A h) (hk : Room L K k)
    (hn : m+11*k+8*r+2*h+1 < nx) (ht : Accept L A K x y t) :
    ∃ S, seed L x y t ⊆ S ∧ S.card ≤ 10 ∧ Safe L K S ∧ Action L A S (unit x y t) := by
  obtain ⟨o,a,b,hs,ho,ha',hb',h₁,h₂⟩ := can_swing P ha hd hk ht.pair ht.2.2 hn
  refine ⟨_,core_sub _ _ _ _ _ _ _ _,domain_size _ _ _ _ _ _ _ _,
    hs.safe ht.2.1 ho ha' hb' h₁ h₂,?_⟩
  exact hs.action.cast (by rw [L.cy_val])

end
end ListEFL.Latin
end LatinTurn

section LatinColumn
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o : X} {a b : Y} {s t : Z}
variable {K : Stock X Y Z}
local notation "c₁" => L.cy x t
local notation "r₁" => L.rx y t
local notation "r₂" => L.rx (L.cy x t) (L x y)

def upright (L : Square X Y Z) (x : X) (y : Y) (t : Z) := turn (seed L.flip y x t)

def Standing (L : Square X Y Z) (A : X → Y → Z → Prop)
    (K : Stock X Y Z) (x : X) (y : Y) (t : Z) :=
  Accept L.flip (other A) K.flip y x t

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem upright_size : (upright L x y t).card ≤ 4 := by
  rw [upright,turn_size]
  exact seed_size

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Standing.extend (hc : Standing L A K x y t)
    (hd : Disjoint (upright L x y t) S) : Standing L A (K.extend S) x y t := by
  have he : (K.extend S).flip = K.flip.extend (turn S) := by
    unfold Stock.flip Stock.extend
    congr 1
    funext v u
    simp [sits]
  rw [Standing,he]
  exact Accept.extend hc (turn_disjoint.mp hd)

theorem Room.standing (hK : Room L K k) (ha : Thin A r) (hxy : OK L K x y) :
    Small (fun t => ¬ Standing L A K x y t) (9*k+r+1) :=
  hK.flip.accept ha.flip hxy.turn

include P in
theorem generate_col (ha : Thin A r) (hd : Diag L A h) (hk : Room L K k)
    (hn : m+11*k+8*r+2*h+1 < ny) (ht : Standing L A K x y t) :
    ∃ S, upright L x y t ⊆ S ∧ S.card ≤ 10 ∧ Safe L K S ∧ Action L A S (unit x y t) := by
  obtain ⟨S,hs,hl,hv,he⟩ := generate P.flip ha.flip hd.flip hk.flip hn ht
  refine ⟨turn S,turn_sub hs,by rwa [turn_size],?_,?_⟩
  · exact hv.turn
  · have hh := he.turn
    rw [unit,Multiset.map_singleton] at hh
    exact hh

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem seed_rows {i : X × Y} (hi : i ∈ seed L x y t) :
    i.1 = x ∨ i.1 = L.rx y t ∨ i.1 = L.rx (L.cy x t) (L x y) := by
  simp only [seed,base,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl <;> simp

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem upright_rows {i : X × Y} (hi : i ∈ upright L x y t) :
    i.1 = x ∨ i.1 = L.rx y t := by
  have hh := turned.mp hi
  simp only [seed,base,mem_insert,mem_singleton,L.cy_flip] at hh
  rcases i with ⟨c,d⟩
  simp only [Prod.swap,Prod.mk.injEq] at hh
  exact hh.elim (fun h => .inl h.2) fun h =>
    h.elim (fun h => .inr h.2) fun h => h.elim (fun h => .inl h.2) (fun h => .inr h.2)

end
end ListEFL.Latin
end LatinColumn

section LatinJoint
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o : X} {a b : Y} {s t : Z}
variable {K : Stock X Y Z}
local notation "c₁" => L.cy x t
local notation "r₁" => L.rx y t
local notation "r₂" => L.rx (L.cy x t) (L x y)

include P in
theorem collisions (hx : x ≠ u) (hy : y ≠ v) :
    Small (fun t => ¬ Disjoint (seed L x y t) (upright L u v t)) 5 := by
  have h₁ := (singleton x).pull (L.rx v) (L.col v).symm.injective
  have h₂ := (singleton u).pull (L.rx y) (L.col y).symm.injective
  have h₃ := (singleton u).pull (fun t => L.rx (L.cy x t) (L x y))
    ((L.trace (L x y)).symm.injective.comp (L.row x).symm.injective)
  have he : L x v ≠ L x y := fun h => hy (L.row_inj x h.symm)
  have h₄ := (P.bound x v (L x y) he).pull (L.rx v) (L.col v).symm.injective
  refine (((h₁.add h₂).add h₃).add h₄).mono ?_
  intro t ht
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hn
  have hh : L.rx y t ≠ L.rx v t := by
    intro h
    have hh' := L.rx_val y t
    rw [h] at hh'
    exact hy (L.row_inj _ (hh'.trans (L.rx_val _ t).symm))
  have hg : L.rx (L.cy x t) (L x y) ≠ L.rx v t := by
    intro h
    apply hd
    exact ⟨L.cy x t,(L.cy_val _ _).trans (L.rx_val _ _).symm,
      h ▸ (L.rx_val (L.cy x t) (L x y))⟩
  apply ht
  apply disjoint_left.mpr
  intro i hi hi'
  rcases seed_rows hi with h|h|h <;> rcases upright_rows hi' with h'|h'
  · exact hx (h.symm.trans h')
  · exact ha (h'.symm.trans h)
  · exact hb (h.symm.trans h')
  · exact hh (h.symm.trans h')
  · exact hc (h.symm.trans h')
  · exact hg (h.symm.trans h')

include P in
theorem joint (ha : Thin A r) (hK : Room L K k) (hx : x ≠ u) (hy : y ≠ v)
    (h₁ : OK L K x y) (h₂ : OK L K u v)
    (hn : 18*k+4*r+7 < nz) :
    ∃ t, Accept L A K x y t ∧ Standing L A K u v t ∧
      Disjoint (seed L x y t) (upright L u v t) ∧ ¬ A x v t ∧ ¬ A u y t := by
  have ht := (hK.accept ha h₁).add ((hK.standing ha h₂).add
    ((collisions P hx hy).add ((ha.xy x v).add (ha.xy u y))))
  obtain ⟨t,hh⟩ := ht.out (by omega)
  simp only [not_or,not_not] at hh
  exact ⟨t,hh⟩

include P in
theorem together (ha : Thin A r) (hd : Diag L A h) (hk : Room L K k)
    (hn : m+11*(k+10)+8*r+2*h+1 < nx) (hn' : m+11*(k+10)+8*r+2*h+1 < ny)
    (h₁ : Accept L A K x y t) (h₂ : Standing L A K u v t)
    (ha' : Disjoint (seed L x y t) (upright L u v t)) :
    ∃ S, S.card ≤ 20 ∧ Safe L K S ∧ Action L A S (unit x y t + unit u v t) := by
  obtain ⟨D,_,hD,hD',hD''⟩ :=
    generate P ha hd (hk.extend _ upright_size) (by omega) (h₁.extend ha')
  obtain ⟨h₃,h₄⟩ := Safe.extend_iff.mp hD'
  obtain ⟨E,_,hE,hE',hE''⟩ :=
    generate_col P ha hd (hk.extend _ hD) hn' (h₂.extend h₄.symm)
  obtain ⟨h₅,h₆⟩ := Safe.extend_iff.mp hE'
  exact ⟨D ∪ E,(card_union_le _ _).trans (by omega),h₃.union h₅,hD''.join hE'' h₆.symm⟩

end
end ListEFL.Latin
end LatinJoint

section LatinRoot
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o a : X} {b c : Y} {s t w : Z}
variable {K : Stock X Y Z}

def roots (x a : X) (y b : Y) (z w : Z) : Bag X Y Z :=
  unit x y w + unit x b z + unit a y z

def centre (u p : X) (v c : Y) := ({(u,v),(u,c),(p,v)} : Finset (X × Y))

def fixup (x a u p : X) (y b v c : Y) (z w s t : Z) : Bag X Y Z :=
  roots u p v c z w + ((unit x v s + unit p b s) + (unit a c t + unit u y t))

def spare (x a u p : X) (y b v c : Y) (z w s t : Z) : Bag X Y Z :=
  unit u v z + unit a c z + unit p b z +
    (unit x v w + unit u y w) + ((unit x b s + unit p v s) + (unit a y t + unit u c t))

omit [Fintype X] [Fintype Y] [Fintype Z]
section
theorem prescription :
    Trade (roots x a y b z w + fixup x a u p y b v c z w s t)
      (unit x y z + spare x a u p y b v c z w s t) := by
  constructor <;> simp only [fixup,spare,roots,unit,Multiset.map_add,Multiset.map_singleton,xy,xz,yz] <;>
    ac_rfl

theorem valid_add : Valid A (I'+J') ↔ Valid A I' ∧ Valid A J' := by
  constructor
  · exact fun hh => ⟨fun t ht => hh t (Multiset.mem_add.mpr (.inl ht)),
      fun t ht => hh t (Multiset.mem_add.mpr (.inr ht))⟩
  · exact fun h => h.1.add h.2

theorem centre_size : (centre u p v c).card ≤ 3 := by
  have := card_insert_le (u,v) {(u,c),(p,v)}
  have := card_insert_le (u,c) {(p,v)}
  rw [card_singleton] at this
  unfold centre
  omega

theorem centre_part (h₁ : L u v = w) (h₂ : L u c = z) (h₃ : L p v = z)
    (hz : z ≠ w) : part L (centre u p v c) = roots u p v c z w := by
  have hne : u ≠ p := fun he => hz (h₃.symm.trans (he ▸ h₁))
  have hne' : v ≠ c := fun he => hz (h₂.symm.trans (he ▸ h₁))
  unfold centre
  rw [part_insert (by simp [hne,hne']),part_insert (by simp [hne])]
  have hh : part L {(p,v)} = unit p v (L p v) := by simp [part,unit,entry]
  rw [hh]
  simp only [roots,h₁,h₂,h₃,add_assoc]

theorem resolve (hc : Action L A T (fixup x a u p y b v c z w s t))
    (hs : Valid A (spare x a u p y b v c z w s t)) :
    ∃ U, Trade (roots x a y b z w + part L T) (unit x y z + U) ∧ Valid A U := by
  obtain ⟨I,hi,hv⟩ := hc
  have hh := ((Trade.refl (roots x a y b z w)).add hi)
  rw [← add_assoc] at hh
  refine ⟨_,?_,hs.add hv⟩
  rw [← add_assoc]
  exact hh.trans (prescription.add (Trade.refl I))
end

end
end ListEFL.Latin
end LatinRoot

section LatinPivot
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o a : X} {b c : Y} {s t w : Z}
variable {K : Stock X Y Z}

/-- Six special coordinates are allowed even when they have seen
many earlier replacements. -/
structure Open (K : Stock X Y Z) (x a : X) (y b : Y) (z w : Z) : Prop where
  first : ¬ K.row x
  next : ¬ K.row a
  left : ¬ K.col y
  right : ¬ K.col b
  want : ¬ K.sym z
  old : ¬ K.sym w

structure Pivot (L : Square X Y Z) (A : X → Y → Z → Prop) (K : Stock X Y Z)
    (x a u p : X) (y b v c : Y) (z w : Z) : Prop where
  main : L u v = w
  horizontal : L u c = z
  vertical : L p v = z
  cells : Safe L K (centre u p v c)
  place₁ : OK L K x v
  place₂ : OK L K p b
  place₃ : OK L K a c
  place₄ : OK L K u y
  allow₁ : ¬ A u v z
  allow₂ : ¬ A a c z
  allow₃ : ¬ A p b z
  allow₄ : ¬ A x v w
  allow₅ : ¬ A u y w
  apart₁ : x ≠ u
  apart₂ : x ≠ p
  apart₃ : a ≠ u
  apart₄ : a ≠ p
  apart₅ : y ≠ v
  apart₆ : y ≠ c
  apart₇ : b ≠ v
  apart₈ : b ≠ c

theorem pivot (ha : Thin A r) (ht : Across L A h) (hk : Room L K k)
    (ho : Open K x a y b z w) (hn : 21*k+h+4*r+8 < nx) :
    ∃ u p v c, Pivot L A K x a u p y b v c z w := by
  let V := L.trace w
  let C := L.trace z
  let D := V.trans C.symm
  have h₁ := (hk.trace ho.old).add
    ((hk.trace ho.want).add ((hk.diagonal ho.want).pull V V.injective))
  have h₂ := ((hk.row ho.first).pull V V.injective).add
    (((hk.col ho.right).pull D D.injective).add
      (((hk.row ho.next).pull C C.injective).add (hk.col ho.left)))
  have h₃ := (ht z w).add (((ha.xz a z).pull C C.injective).add
    (((ha.yz b z).pull D D.injective).add (((ha.xz x w).pull V V.injective).add (ha.yz y w))))
  have h₄ := ((singleton x).add ((singleton x).pull D D.injective)).add
    ((singleton a).add ((singleton a).pull D D.injective))
  have h₅ := (((singleton y).pull V V.injective).add ((singleton y).pull C C.injective)).add
    (((singleton b).pull V V.injective).add ((singleton b).pull C C.injective))
  have he := (h₁.add h₂).add (h₃.add (h₄.add h₅))
  obtain ⟨u,hu⟩ := he.out (by omega)
  simp only [not_or,not_not] at hu
  obtain ⟨⟨⟨h₁,h₂,h₃⟩,h₄,h₅,h₆,h₇⟩,⟨j₁,j₂,j₃,j₄,j₅⟩,⟨⟨q₁,q₂⟩,q₃,q₄⟩,⟨q₅,q₆⟩,q₇,q₈⟩ := hu
  refine ⟨u,D u,V u,C u,L.cy_val _ _,L.cy_val _ _,L.rx_val _ _,?_,
    h₄,h₅,h₆,h₇,j₁,j₂,j₃,j₄,j₅,Ne.symm q₁,Ne.symm q₂,Ne.symm q₃,Ne.symm q₄,
    Ne.symm q₅,Ne.symm q₆,Ne.symm q₇,Ne.symm q₈⟩
  intro i hi
  simp only [centre,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · exact h₁
  · exact h₂
  · exact h₃

end
end ListEFL.Latin
end LatinPivot

section LatinTwoPlaces
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o a : X} {b c : Y} {s t w : Z}
variable {K : Stock X Y Z}

structure Space (X Y Z : Type) [Fintype X] [Fintype Y] [Fintype Z] (m k r h : ℕ) : Prop where
  rows : m+11*(k+33)+8*r+2*h+1 < Fintype.card X
  cols : m+11*(k+33)+8*r+2*h+1 < Fintype.card Y
  sym : 18*(k+23)+4*r+7 < Fintype.card Z
  first : 21*k+h+4*r+8 < Fintype.card X

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem OK.extend (hx : OK L K x y) (ht : (x,y) ∉ T) : OK L (K.extend T) x y :=
  ⟨fun h => h.elim hx.1 ht,hx.2⟩

include P in
theorem two_places (ha : Thin A r) (hd : Diag L A h) (hk : Room L K k)
    (hs : Space X Y Z m k r h) (hx : x ≠ u) (hy : y ≠ v)
    (h₁ : OK L K x y) (h₂ : OK L K u v) (ht : T.card ≤ 23)
    (hx' : (x,y) ∉ T) (hu' : (u,v) ∉ T) :
    ∃ S t, S.card ≤ 20 ∧ Safe L K S ∧ Disjoint S T ∧
      Action L A S (unit x y t + unit u v t) ∧ ¬ A x v t ∧ ¬ A u y t := by
  have hh := hk.extend T ht
  obtain ⟨s,ha₁,ha₂,he,hg,hu⟩ := joint P ha hh hx hy
    (h₁.extend hx') (h₂.extend hu') hs.sym
  obtain ⟨S,hS,hS',hS''⟩ := together P ha hd hh
    (by have := hs.rows;omega) (by have := hs.cols;omega) ha₁ ha₂ he
  obtain ⟨hf,hf'⟩ := Safe.extend_iff.mp hS'
  exact ⟨S,s,hS,hf,hf',hS'',hg,hu⟩

variable (hp : Pivot L A K x a u p y b v c z w)

include P hp in
theorem four_places (ha : Thin A r) (hd : Diag L A h) (hk : Room L K k)
    (hs : Space X Y Z m k r h) (hx : x ≠ a) (hz : z ≠ w) :
    ∃ S s t, S.card ≤ 43 ∧ Safe L K S ∧
      Action L A S (fixup x a u p y b v c z w s t) ∧
      Valid A (spare x a u p y b v c z w s t) := by
  have hu : u ≠ p := fun he => hz (hp.vertical.symm.trans (he ▸ hp.main))
  have hv : v ≠ c := fun he => hz (hp.horizontal.symm.trans (he ▸ hp.main))
  let R := centre u p v c
  let E := R ∪ {(a,c),(u,y)}
  have he : E.card ≤ 23 := by
    have hn := card_insert_le (a,c) {(u,y)}
    rw [card_singleton] at hn
    have hr : R.card ≤ 3 := centre_size
    exact (card_union_le _ _).trans (by omega)
  have hx₁ : (x,v) ∉ E := by simp [E,R,centre,hp.apart₁,hp.apart₂,hx]
  have hx₂ : (p,b) ∉ E := by simp [E,R,centre,hu.symm,hp.apart₇,hp.apart₄.symm]
  obtain ⟨D,s,hD,hD',hs₁,hs₂,hs₃,hs₄⟩ :=
    two_places P ha hd hk hs hp.apart₂ hp.apart₇.symm hp.place₁ hp.place₂ he hx₁ hx₂
  have h₁ : (a,c) ∉ R ∪ D := by
    have hh : (a,c) ∉ D := fun hd' => disjoint_left.mp hs₁ hd' (by simp [E])
    simp [R,centre,hp.apart₃,hp.apart₄,hh]
  have h₂ : (u,y) ∉ R ∪ D := by
    have hh : (u,y) ∉ D := fun hd' => disjoint_left.mp hs₁ hd' (by simp [E])
    simp [R,centre,hp.apart₅,hp.apart₆,hh]
  have hcard : (R ∪ D).card ≤ 23 :=
    (card_union_le _ _).trans (Nat.add_le_add centre_size hD)
  obtain ⟨U,t,hU,hU',ht₁,ht₂,ht₃,ht₄⟩ :=
    two_places P ha hd hk hs hp.apart₃ hp.apart₆.symm hp.place₃ hp.place₄ hcard h₁ h₂
  have hd₁ : Disjoint R D := (Disjoint.mono_right (show R ⊆ E from subset_union_left) hs₁).symm
  refine ⟨(R ∪ D) ∪ U,s,t,(card_union_le _ _).trans (Nat.add_le_add hcard hU),
    (hp.cells.union hD').union hU',?_,?_⟩
  · have hh := ((Action.open_all L A R).join hs₂ hd₁).join ht₂ ht₁.symm
    rw [show R = centre u p v c from rfl,centre_part hp.main hp.horizontal hp.vertical hz,add_assoc] at hh
    exact hh
  · simp only [spare,valid_add,valid_unit]
    exact ⟨⟨⟨⟨hp.allow₁,hp.allow₂⟩,hp.allow₃⟩,hp.allow₄,hp.allow₅⟩,⟨hs₃,hs₄⟩,ht₃,ht₄⟩

end
end ListEFL.Latin
end LatinTwoPlaces

section LatinPatch
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o a : X} {b c : Y} {s t w : Z}
variable {K : Stock X Y Z}
variable {M : Square X Y Z} {W V : Finset (X × Y × Z)} {l l' : X × Y × Z}

include P in
theorem patch (ha : Thin A r) (hd : Diag L A h) (ht : Across L A h) (hk : Room L K k)
    (hs : Space X Y Z m k r h) (ho : Open K x a y b z w) (hx : x ≠ a) (hz : z ≠ w) :
    ∃ (S : Finset (X × Y)) (D : Bag X Y Z), S.card ≤ 43 ∧ Safe L K S ∧
      Trade (roots x a y b z w + part L S) (unit x y z + D) ∧ Valid A D := by
  obtain ⟨u,p,v,c,hp⟩ := pivot ha ht hk ho hs.first
  obtain ⟨S,s,t,hs',hs'',hc,he⟩ := four_places P hp ha hd hk hs hx hz
  obtain ⟨D,hD,hD'⟩ := resolve hc he
  exact ⟨S,D,hs',hs'',hD,hD'⟩

def cells (W : Finset (X × Y × Z)) (x : X) (y : Y) := ∃ z, (x,y,z) ∈ W
def inrow (W : Finset (X × Y × Z)) (x : X) (z : Z) := ∃ y, (x,y,z) ∈ W
def incol (W : Finset (X × Y × Z)) (y : Y) (z : Z) := ∃ x, (x,y,z) ∈ W

structure Partial (W : Finset (X × Y × Z)) (A : X → Y → Z → Prop) : Prop where
  cell : Set.InjOn xy (W : Set (X × Y × Z))
  row : Set.InjOn xz (W : Set (X × Y × Z))
  col : Set.InjOn yz (W : Set (X × Y × Z))
  allow : ∀ l ∈ W, ¬ A l.1 l.2.1 l.2.2

def hook (M : Square X Y Z) (l : X × Y × Z) :=
  centre l.1 (M.rx l.2.1 l.2.2) l.2.1 (M.cy l.1 l.2.2)
def anchors (M : Square X Y Z) (W : Finset (X × Y × Z)) :=
  W.biUnion (hook M)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem hook_mem : i ∈ hook M l ↔
    xy l = i ∨ xz l = xz (entry M i) ∨ yz l = yz (entry M i) := by
  rcases i with ⟨x,y⟩
  rcases l with ⟨a,b,c⟩
  simp only [hook,centre,mem_insert,mem_singleton,Prod.mk.injEq,xy,xz,yz,entry]
  rw [or_congr (and_congr eq_comm eq_comm) (or_congr _ _)]
  · constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,(M.cy_val _ _).symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,(M.row_inj _ (M.cy_val _ _)).symm⟩
  · constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨rfl,(M.rx_val _ _).symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨(M.col_inj _ (M.rx_val _ _)).symm,rfl⟩

end
end ListEFL.Latin
end LatinPatch

section LatinAnchors
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o a : X} {b c : Y} {s t w : Z}
variable {K : Stock X Y Z}
variable {M : Square X Y Z} {W V : Finset (X × Y × Z)} {l l' : X × Y × Z}
variable (hs : Stage L M A (cells W) (inrow W) (incol W) R k)
    (hw : Partial W A)

section
omit [Fintype X] [Fintype Y] [Fintype Z]
theorem has_cell (hl : l ∈ W) (he : xy l = i) : cells W i.1 i.2 := by
  subst i
  exact ⟨_,hl⟩

theorem has_row (hl : l ∈ W) (he : xz l = xz (entry M i)) : inrow W i.1 (M i.1 i.2) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  change l.1 = i.1 at h₁
  change l.2.2 = M i.1 i.2 at h₂
  rw [← h₂,← h₁]
  exact ⟨_,hl⟩

theorem has_col (hl : l ∈ W) (he : yz l = yz (entry M i)) : incol W i.2 (M i.1 i.2) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  change l.2.1 = i.2 at h₁
  change l.2.2 = M i.1 i.2 at h₂
  rw [← h₂,← h₁]
  exact ⟨_,hl⟩

theorem hook_mid : (x,y) ∈ hook M (x,y,z) := hook_mem.mpr (.inl rfl)

theorem hook_up : (M.rx y z,y) ∈ hook M (x,y,z) :=
  hook_mem.mpr (.inr (.inr (by simp [yz,entry])))

theorem hook_left : (x,M.cy x z) ∈ hook M (x,y,z) :=
  hook_mem.mpr (.inr (.inl (by simp [xz,entry])))
end

omit [Fintype Z]
section
include hs

theorem hook_inside (hl : l ∈ W) : hook M l ⊆ R := by
  intro i hi
  apply hs.contains (x := i.1) (y := i.2)
  rcases hook_mem.mp hi with h|h|h
  · exact .inl (has_cell hl h)
  · exact .inr (.inl (has_row hl h))
  · exact .inr (.inr (has_col hl h))

theorem anchors_inside (hv : V ⊆ W) : anchors M V ⊆ R := by
  intro i hi
  obtain ⟨l,hl,h⟩ := mem_biUnion.mp hi
  exact hook_inside hs (hv hl) h

theorem hook_diff (hl : (x,y,z) ∈ W) : z ≠ M x y := by
  intro he
  subst z
  exact ((hs.solo x y).2.1 ⟨_,hl⟩).1 ⟨_,hl⟩

include hw
theorem hook_disjoint (hl : l ∈ W) (hl' : l' ∈ W) (hne : l ≠ l') :
    Disjoint (hook M l) (hook M l') := by
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨_,h₁,h₂⟩ := hs.solo i.1 i.2
  rcases hook_mem.mp hi with h|h|h <;> rcases hook_mem.mp hi' with e|e|e
  · exact hne (hw.cell hl hl' (h.trans e.symm))
  · exact (h₁ (has_cell hl h)).1 (has_row hl' e)
  · exact (h₁ (has_cell hl h)).2 (has_col hl' e)
  · exact (h₁ (has_cell hl' e)).1 (has_row hl h)
  · exact hne (hw.row hl hl' (h.trans e.symm))
  · exact h₂ (has_row hl h) (has_col hl' e)
  · exact (h₁ (has_cell hl' e)).2 (has_col hl h)
  · exact h₂ (has_row hl' e) (has_col hl h)
  · exact hne (hw.col hl hl' (h.trans e.symm))

theorem hook_new (hl : l ∈ W) (hv : V ⊆ W) (hne : l ∉ V) :
    Disjoint (hook M l) (anchors M V) := by
  apply disjoint_left.mpr
  intro i hi hi'
  obtain ⟨l',hl',h⟩ := mem_biUnion.mp hi'
  exact disjoint_left.mp (hook_disjoint hs hw hl (hv hl') (by rintro rfl; contradiction)) hi h
end

include hs in
theorem Stage.after : Lines M (sits R) k := by
  refine ⟨hs.few.toLight,?_⟩
  intro z
  refine (hs.few.trace z).mono ?_
  intro x hx
  by_contra he
  have hh : M.cy x z = L.cy x z := M.row_inj x (by rw [M.cy_val,hs.equal _ _ he,L.cy_val])
  exact he (hh ▸ hx)

end
end ListEFL.Latin
end LatinAnchors

section LatinQuota
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o a : X} {b c : Y} {s t w : Z}
variable {K : Stock X Y Z}
variable {M : Square X Y Z} {W V : Finset (X × Y × Z)} {l l' : X × Y × Z}

def Cost (f g : J → U) (S T : Finset J) (d : ℕ) :=
  ∀ u, freq f S u ≤ 43*freq g T u+d+43

def busy (f g : J → U) (S R : Finset J) (d : ℕ) (u : U) :=
  d ≤ freq f S u ∧ ¬ ∃ i ∈ R, g i = u

theorem free {f g : J → U} {E H : Finset J} {i : J} {u : U}
    (hi : i ∈ H) (he : g i = u) : ¬ busy f g E H d u :=
  fun hn => hn.2 ⟨i,hi,he⟩

theorem busy_small [Fintype U] {E : Finset J} (f g : J → U) (H : Finset J)
    (he : E.card ≤ j*d) (hd : 0 < d) : Small (busy f g E H d) j :=
  (high f E he hd).mono fun _ hn => hn.1

theorem Cost.grow [DecidableEq J] {f g : J → U} {E H D T : Finset J}
    (hc : Cost f g E T d) (ha : D.card ≤ 43) (hh : Disjoint H T)
    (hs : ∀ i ∈ D, ¬ busy f g E H d (f i)) : Cost f g (D ∪ E) (H ∪ T) d := by
  intro u
  have hf : freq g (H ∪ T) u = freq g H u + freq g T u := by
    unfold freq
    rw [filter_union,card_union_of_disjoint
      (hh.mono (filter_subset _ _) (filter_subset _ _))]
  rw [hf]
  have h₁ := hc u
  have h₂ := freq_add f D E u
  have h₃ : freq f D u ≤ 43 := (card_filter_le _ _).trans ha
  by_cases h : freq f D u = 0
  · omega
  have h₄ : 0 < freq f D u := Nat.pos_of_ne_zero h
  obtain ⟨i,hi⟩ := card_pos.mp h₄
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  by_cases hd : d ≤ freq f E u
  · have hu := hs i hi
    rw [he] at hu
    have hu' : ∃ i ∈ H, g i = u := by by_contra hn;exact hu ⟨hd,hn⟩
    obtain ⟨i',hi',he'⟩ := hu'
    have : 0 < freq g H u := card_pos.mpr ⟨i',mem_filter.mpr ⟨hi',he'⟩⟩
    omega
  · omega

structure Quota (L M : Square X Y Z) (S T : Finset (X × Y)) (d : ℕ) : Prop where
  total : S.card ≤ 43*T.card
  rows : Cost Prod.fst Prod.fst S T d
  cols : Cost Prod.snd Prod.snd S T d
  syms : Cost (symb L) (symb M) S T d

def restrict (L M : Square X Y Z) (R S H : Finset (X × Y)) (d : ℕ) : Stock X Y Z where
  block := sits (R ∪ S)
  row := busy Prod.fst Prod.fst S H d
  col := busy Prod.snd Prod.snd S H d
  sym := busy (symb L) (symb M) S H d

section
omit [Fintype X] [Fintype Y] [Fintype Z]
theorem Quota.empty (L M : Square X Y Z) (d : ℕ) : Quota L M ∅ ∅ d := by
  constructor <;> simp [Cost,freq]

theorem hook_open : Open (restrict L M R S (hook M (x,y,z)) d)
    x (M.rx y z) y (M.cy x z) z (M x y) :=
  ⟨free hook_mid rfl,free hook_up rfl,free hook_mid rfl,free hook_left rfl,
    free hook_up (M.rx_val _ _),free hook_mid rfl⟩

variable {H C : Finset (X × Y)}
theorem Quota.grow (hc : Quota L M S T d) (ha : C.card ≤ 43) (hh : Disjoint H T)
    (hn : H.Nonempty) (hs : Safe L (restrict L M R S H d) C) : Quota L M (C ∪ S) (H ∪ T) d := by
  refine ⟨?_,hc.rows.grow ha hh (fun i hi => (hs i hi).2.1),
    hc.cols.grow ha hh (fun i hi => (hs i hi).2.2.1),
    hc.syms.grow ha hh (fun i hi => (hs i hi).2.2.2)⟩
  rw [card_union_of_disjoint hh]
  have := card_pos.mpr hn
  have := hc.total
  exact (card_union_le _ _).trans (by omega)

theorem disjoint_restrict (hs : Safe L (restrict L M R S H d) C) :
    Disjoint C (R ∪ S) := disjoint_left.mpr fun _ hi => (hs _ hi).1
end

omit [Fintype Z] in
theorem Quota.lines (hc : Quota L M S T d) (ht : Lines M (sits T) k) :
    Lines L (sits S) (43*k+d+43) := by
  obtain ⟨hr,hc',hs⟩ := lines_iff.mp ht
  exact lines_iff.mpr ⟨fun x => (hc.rows x).trans (by have := hr x;omega),
    fun y => (hc.cols y).trans (by have := hc' y;omega),
    fun z => (hc.syms z).trans (by have := hs z;omega)⟩

theorem Quota.room (hc : Quota L M S T d) (hr : Lines L (sits R) k) (ht : Lines M (sits T) k)
    (hd : 0 < d) (hn : 43*(nx*k) ≤ d*d) (H : Finset (X × Y)) :
    Room L (restrict L M R S H d) (k+(43*k+d+43)) := by
  have hh := hc.total.trans ((Nat.mul_le_mul_left 43 ht.total).trans hn)
  have h₀ : d ≤ k+(43*k+d+43) := by omega
  exact ⟨hr.more (hc.lines ht),(busy_small Prod.fst Prod.fst H hh hd).weaken h₀,
    (busy_small Prod.snd Prod.snd H hh hd).weaken h₀,
    (busy_small (symb L) (symb M) H hh hd).weaken h₀⟩

omit [Fintype Z] in
theorem Stage.part_eq (hs : Stage L M A B F G R k) (hd : Disjoint S R) :
    part M S = part L S := by
  apply Multiset.map_congr rfl
  intro i hi
  exact congrArg (fun z => (i.1,i.2,z)) (hs.equal i.1 i.2 (disjoint_left.mp hd hi))

end
end ListEFL.Latin
end LatinQuota

section LatinPatches
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable {L : Square X Y Z} {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}
variable (P : Pattern L m)
variable {u : X} {v : Y} {h j : ℕ} {R S T : Finset (X × Y)}
    {J U : Type} {i : X × Y}
variable {D E I' J' : Bag X Y Z}
variable {p q o a : X} {b c : Y} {s t w : Z}
variable {K : Stock X Y Z}
variable {M : Square X Y Z} {W V : Finset (X × Y × Z)} {l l' : X × Y × Z}
variable (hs : Stage L M A (cells W) (inrow W) (incol W) R k)
    (hw : Partial W A)

structure Patches (L M : Square X Y Z) (A : X → Y → Z → Prop)
    (V : Finset (X × Y × Z)) (R S : Finset (X × Y)) (D : Bag X Y Z) (d : ℕ) : Prop where
  small : Quota L M S (anchors M V) d
  apart : Disjoint S R
  swap : Trade (part M (anchors M V) + part M S) D
  valid : Valid A D
  has : ∀ l ∈ V, l ∈ D

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Patches.empty (L M : Square X Y Z) (A : X → Y → Z → Prop)
    (R : Finset (X × Y)) (d : ℕ) : Patches L M A ∅ R ∅ 0 d := by
  refine ⟨by simpa [anchors] using Quota.empty L M d,disjoint_empty_left _, ?_,by simp [Valid],by simp⟩
  simpa [anchors,part] using (Trade.refl (0 : Bag X Y Z))

variable (hc : Patches L M A V R S D d)
section
omit [Fintype Z]
include hs hw hc

theorem Patches.extend (hl : l ∈ W) (hv : V ⊆ W) (hne : l ∉ V)
    (ht : T.card ≤ 43) (ht' : Safe L (restrict L M R S (hook M l) d) T)
    (he : Trade (part M (hook M l) + part L T) E)
    (he' : Valid A E) (hl' : l ∈ E) :
    Patches L M A (insert l V) R (T ∪ S) (E + D) d := by
  have ha := hook_new hs hw hl hv hne
  have hb := disjoint_restrict ht'
  have hb₁ := hb.mono_right (show R ⊆ R ∪ S from subset_union_left)
  have hb₂ := hb.mono_right (show S ⊆ R ∪ S from subset_union_right)
  have hin : anchors M (insert l V) = hook M l ∪ anchors M V := biUnion_insert
  refine ⟨?_,disjoint_union_left.mpr ⟨hb₁,hc.apart⟩,?_,he'.add hc.valid,?_⟩
  · rw [hin]
    exact hc.small.grow ht ha ⟨_,hook_mid⟩ ht'
  · rw [hin,part_add ha,part_add hb₂,hs.part_eq hb₁,add_add_add_comm]
    exact he.add hc.swap
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi'
    · exact Multiset.mem_add.mpr (.inl hl')
    · exact Multiset.mem_add.mpr (.inr (hc.has _ hi'))
end

def Solution (A : X → Y → Z → Prop) (W : Finset (X × Y × Z)) (N : Square X Y Z) :=
  (∀ x y, ¬ A x y (N x y)) ∧ ∀ x y z, (x,y,z) ∈ W → N x y = z

include hs in
theorem finish_patches (hf : Patches L M A W R S D d) :
    ∃ N, Solution A W N := by
  have hh := hf.swap
  have he := anchors_inside hs (Subset.rfl)
  rw [← part_add (hf.apart.symm.mono_left he)] at hh
  obtain ⟨N,hN,hN'⟩ := hh.replace
  refine ⟨N,?_,?_⟩
  · intro x y
    by_cases h : (x,y) ∈ anchors M W ∪ S
    · exact hf.valid _ ((hN' _ _ _ h).mp rfl)
    · rw [hN x y h]
      exact hs.allowed x y
  · intro x y z hz
    exact (hN' _ _ _ (mem_union_left _ (mem_biUnion.mpr ⟨_,hz,hook_mid⟩))).mpr (hf.has _ hz)

end
end ListEFL.Latin
end LatinPatches
