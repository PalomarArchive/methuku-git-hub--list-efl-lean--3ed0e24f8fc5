module

public import ListEFL.LatinPreparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section LatinFlip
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

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Square.cy_flip (L : Square X Y Z) (y z) : L.flip.cy y z = L.rx y z := rfl

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Square.rx_flip (L : Square X Y Z) (x z) : L.flip.rx x z = L.cy x z := rfl

include P in
theorem opposite {u : X} {v : Y} (he : L x y = L u v) :
    P.sideX x ≠ P.sideX u ↔ P.sideY y ≠ P.sideY v := by
  have hp := congrArg P.sideZ he
  rw [P.shape,P.shape] at hp
  constructor
  · exact fun hn hh => hn (Bool.xor_left_inj.mp (by rwa [hh] at hp))
  · exact fun hn hh => hn (Bool.xor_right_inj.mp (by rwa [hh] at hp))

def Pattern.flip (P : Pattern L m) : Pattern L.flip m where
  sideX := P.sideY
  sideY := P.sideX
  sideZ := P.sideZ
  rows := P.cols
  cols := P.rows
  sym := P.sym
  shape y x := by rw [L.flip_apply,P.shape,Bool.xor_comm]
  swap y v x u hn he := by
    simp only [L.flip_apply] at he ⊢
    exact (P.swap x u y v ((opposite P he).mpr hn) he).symm
  bound y x z hn := by
    simp only [L.flip_apply] at hn ⊢
    have hb := (P.bound x y z hn).pull (fun v => L.rx y (L x v))
      ((L.col y).symm.injective.comp (L.row_inj x))
    refine hb.mono ?_
    rintro v ⟨u,he,hz⟩
    simp only [← he,L.val_rx]
    exact ⟨v,he.symm,hz⟩

theorem Thin.flip (ha : Thin A r) : Thin (fun y x z => A x y z) r :=
  ⟨fun y x => ha.xy x y,ha.yz,ha.xz⟩

omit [Fintype Z] in
theorem Lines.flip (h : Lines L B k) : Lines L.flip (fun y x => B x y) k := by
  refine ⟨⟨h.col,h.row⟩,fun z => ?_⟩
  have hh := (h.trace z).pull (L.trace z).symm (L.trace z).symm.injective
  refine hh.mono ?_
  intro y hy
  change B (L.rx y z) (L.cy (L.rx y z) z)
  rw [show L.cy (L.rx y z) z = y from (L.trace z).apply_symm_apply y]
  exact hy

def Diag (L : Square X Y Z) (A : X → Y → Z → Prop) (k : ℕ) :=
  ∀ x y, Small (fun u =>
    let v := L.cy u (L x y)
    L x v = L u y ∧ A u v (L u y)) k

omit [Fintype Z] in
theorem Prepared.diag (h : Prepared L A B F G k) : Diag L A k :=
  fun x y => (h.opposite (L x y) y).mono (fun _ hh => hh.2)

omit [Fintype Z] in
theorem Diag.flip (h : Diag L A k) : Diag L.flip (fun y x z => A x y z) k := by
  intro y x
  have hh := (h x y).pull (L.trace (L x y)).symm (L.trace (L x y)).symm.injective
  refine hh.mono ?_
  intro v hv
  simp only [L.flip_apply,L.cy_flip] at hv
  change L x (L.cy (L.rx v (L x y)) (L x y)) = L (L.rx v (L x y)) y ∧
    A (L.rx v (L x y)) (L.cy (L.rx v (L x y)) (L x y)) (L (L.rx v (L x y)) y)
  rw [show L.cy (L.rx v (L x y)) (L x y) = v from (L.trace _).apply_symm_apply v]
  exact ⟨hv.1.symm,Eq.mp (congrArg (A (L.rx v (L x y)) v) hv.1.symm) hv.2⟩

end
end ListEFL.Latin
end LatinFlip

section LatinWindow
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

variable {u : X} {v : Y} {h j : ℕ}

structure Window (L : Square X Y Z) (A : X → Y → Z → Prop)
    (B : X → Y → Prop) (x u : X) (y v : Y) : Prop where
  rows : x ≠ u
  cols : y ≠ v
  main : L x y = L u v
  other : L x v = L u y
  bottom : ¬ B u y
  right : ¬ B x v
  corner : ¬ B u v
  rootOK : ¬ A x y (L u y)
  bottomOK : ¬ A u y (L x y)
  rightOK : ¬ A x v (L x y)
  cornerOK : ¬ A u v (L u y)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Window.diff (hh : Window L A B x u y v) : L x y ≠ L u y :=
  fun e => hh.rows (L.col_inj y e)

include P in
theorem windows (ha : Thin A r) (hd : Diag L A h) (hb : Lines L B k)
    (x : X) (y : Y) :
    Small (fun u => P.sideX x ≠ P.sideX u ∧ ¬ Window L A B x u y (L.cy u (L x y)))
      (3*k+3*r+h) := by
  have hp := ((hb.col y).add (((hb.row x).pull (L.trace (L x y))
    (L.trace (L x y)).injective).add ((hb.trace (L x y)).add
      (((ha.xy x y).pull (L.col y) (L.col y).injective).add
        ((ha.yz y (L x y)).add (((ha.xz x (L x y)).pull
          (L.trace (L x y)) (L.trace (L x y)).injective).add (hd x y)))))))
  refine Small.weaken (hp.mono ?_) (by omega)
  rintro u ⟨hne,hw⟩
  by_contra hh
  simp only [not_or] at hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hh
  let v := L.cy u (L x y)
  have he : L x y = L u v := (L.cy_val _ _).symm
  have ht := P.swap x u y v hne he
  exact hw ⟨fun h => hne (congrArg P.sideX h),
    fun h => (opposite P he).mp hne (congrArg P.sideY h),he,ht,
    h₁,h₂,h₃,fun h => h₄ (by rwa [L.col_apply]),h₅,h₆,
    fun h => h₇ ⟨ht,h⟩⟩

include P in
theorem fresh_window (ha : Thin A r) (hd : Diag L A h) (hb : Lines L B k)
    (x : X) (y : Y) {U : X → Prop} {V : Y → Prop} {W : Z → Prop}
    (hx : Small U j) (hy : Small V j) (hz : Small W j)
    (hn : m+(3*k+3*r+h)+3*j < nx) :
    ∃ u v, Window L A B x u y v ∧ ¬ U u ∧ ¬ V v ∧ ¬ W (L u y) := by
  have h₀ : Small (fun u => P.sideX u = P.sideX x) m := (P.rows _).le
  have hh := (h₀.add (windows P ha hd hb x y)).add (hx.add
    ((hy.pull (L.trace (L x y)) (L.trace (L x y)).injective).add
      (hz.pull (L.col y) (L.col y).injective)))
  obtain ⟨u,hu⟩ := hh.out (by omega)
  simp only [not_or] at hu
  have he := Ne.symm hu.1.1
  have he' := not_not.mp (fun hn' => hu.1.2 ⟨he,hn'⟩)
  exact ⟨u,_,he',hu.2.1,hu.2.2.1,by simpa only [L.col_apply] using hu.2.2.2⟩

end
end ListEFL.Latin
end LatinWindow

section LatinLines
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

abbrev Tile (X Y : Type) := X × Y
def symb (L : Square X Y Z) (i : X × Y) := L i.1 i.2
def sits (R : Finset (X × Y)) (x : X) (y : Y) := (x,y) ∈ R

variable {R S : Finset (X × Y)} {J U : Type}
def freq (f : J → U) (R : Finset J) (u : U) := (R.filter fun a => f a = u).card

omit [Fintype X] in
theorem row_count (R : Finset (X × Y)) (x : X) :
    count (sits R x) = freq Prod.fst R x := by
  refine card_bij (fun y _ => (x,y)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨holds (sits R x) y hy,rfl⟩
  · intro a _ b _ he
    exact congrArg Prod.snd he
  · rintro ⟨a,b⟩ h
    obtain ⟨hi,he⟩ := mem_filter.mp h
    change a = x at he
    subst a
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

omit [Fintype Y] in
theorem col_count (R : Finset (X × Y)) (y : Y) :
    count (fun x => sits R x y) = freq Prod.snd R y := by
  refine card_bij (fun x _ => (x,y)) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨holds (fun x => sits R x y) x hx,rfl⟩
  · intro a _ b _ he
    exact congrArg Prod.fst he
  · rintro ⟨a,b⟩ h
    obtain ⟨hi,he⟩ := mem_filter.mp h
    change b = y at he
    subst b
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

omit [Fintype Y] [Fintype Z] in
theorem sym_count (R : Finset (X × Y)) (z : Z) :
    count (fun x => sits R x (L.cy x z)) = freq (symb L) R z := by
  refine card_bij (fun x _ => (x,L.cy x z)) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨holds (fun x => sits R x (L.cy x z)) x hx,L.cy_val _ _⟩
  · intro a _ b _ he
    exact congrArg Prod.fst he
  · rintro ⟨a,b⟩ h
    obtain ⟨hi,he⟩ := mem_filter.mp h
    change L a b = z at he
    subst z
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,show (a,L.cy a (L a b)) ∈ R by
      rwa [L.val_cy]⟩,by rw [L.val_cy]⟩

omit [Fintype Z] in
theorem lines_iff : Lines L (sits R) k ↔
    (∀ x, freq Prod.fst R x ≤ k) ∧ (∀ y, freq Prod.snd R y ≤ k) ∧
    ∀ z, freq (symb L) R z ≤ k := by
  simp only [← row_count,← col_count,← sym_count]
  exact ⟨fun h => ⟨h.row,h.col,h.trace⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem sum_freq [Fintype U] (f : J → U) (R : Finset J) :
    ∑ u, freq f R u = R.card := by
  unfold freq
  classical
  simpa using sum_card_fiberwise_eq_card_filter R univ f

theorem high [Fintype U] (f : J → U) (R : Finset J)
    (hn : R.card ≤ m*k) (hk : 0 < k) : Small (fun u => k ≤ freq f R u) m := by
  let T (u) := k ≤ freq f R u
  let D := @Finset.filter _ T (fun u => Classical.propDecidable (T u)) univ
  have he := sum_le_sum (s := D) fun u hu => show k ≤ freq f R u from
    holds T u hu
  rw [sum_const,smul_eq_mul] at he
  have hl := sum_le_sum_of_subset (f := freq f R) (subset_univ D)
  rw [sum_freq] at hl
  apply Nat.le_of_mul_le_mul_right _ hk
  exact (he.trans hl).trans hn

end
end ListEFL.Latin
end LatinLines

section LatinCosts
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

def rect (i o : X × Y) : Finset (X × Y) := {i,(o.1,i.2),(i.1,o.2),o}

def Meter (f : J → U) (T S : Finset J) (k : ℕ) :=
  ∀ a, freq f T a ≤ 2*freq f S a+k+2

theorem freq_add [DecidableEq J] (f : J → U) (D E : Finset J) (a : U) :
    freq f (D ∪ E) a ≤ freq f D a + freq f E a := by
  unfold freq
  rw [filter_union]
  exact card_union_le _ _

theorem freq_step [DecidableEq J] (f : J → U) (D : Finset J) (e : J) (a : U) :
    freq f (insert e D) a ≤ (if f e = a then 1 else 0) + freq f D a := by
  unfold freq
  rw [filter_insert]
  split
  · rw [Nat.add_comm]
    exact card_insert_le _ _
  · simp

theorem freq_exact [DecidableEq J] (f : J → U) (D : Finset J) (e : J) (a : U) (he : e ∉ D) :
    freq f (insert e D) a = (if f e = a then 1 else 0) + freq f D a := by
  unfold freq
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => he (mem_filter.mp h).1),Nat.add_comm]
  · simp

theorem meter [DecidableEq J] (f : J → U) {D E : Finset J} {e o : J}
    (h : Meter f D E k) (he : e ∉ E) (ho : ¬ k ≤ freq f D (f o))
    (F : Finset J) (hf : ∀ a, freq f F a ≤
      2*(if f e = a then 1 else 0) + 2*(if f o = a then 1 else 0)) :
    Meter f (F ∪ D) (insert e E) k := by
  intro a
  rw [freq_exact f E e a he]
  have hh := (freq_add f F D a).trans (Nat.add_le_add_right (hf a) _)
  by_cases hs : f o = a
  · subst a
    simp only [ite_true] at hh
    omega
  · simp only [ite_eq_right hs] at hh
    have := h a
    omega

omit [Fintype X] [Fintype Y] in
theorem rect_bound (f : X × Y → U) (hu : U)
    (he : ((if f (o.1,i.2) = hu then 1 else 0) + (if f (i.1,o.2) = hu then 1 else 0)) =
      (if f i = hu then 1 else 0) + (if f o = hu then 1 else 0)) :
    freq f (rect i o) hu ≤
      2*(if f i = hu then 1 else 0) + 2*(if f o = hu then 1 else 0) := by
  have hh := (freq_step f {(o.1,i.2),(i.1,o.2),o} i hu).trans
    (Nat.add_le_add_left ((freq_step f {(i.1,o.2),o} (o.1,i.2) hu).trans
      (Nat.add_le_add_left ((freq_step f {o} (i.1,o.2) hu).trans
        (Nat.add_le_add_left (freq_step f ∅ o hu) _)) _)) _)
  rw [show freq f ∅ hu = 0 by simp [freq]] at hh
  unfold rect
  omega

omit [Fintype X] [Fintype Y] in
theorem rect_card (i o : X × Y) : (rect i o).card ≤ 4 := by
  unfold rect
  have := card_insert_le i {(o.1,i.2),(i.1,o.2),o}
  have := card_insert_le (o.1,i.2) {(i.1,o.2),o}
  have := card_insert_le (i.1,o.2) {o}
  rw [card_singleton] at this
  omega

end
end ListEFL.Latin
end LatinCosts

section LatinReserve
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

structure Budget (L : Square X Y Z) (T S : Finset (X × Y)) (k : ℕ) : Prop where
  rows : Meter Prod.fst T S k
  cols : Meter Prod.snd T S k
  trace : Meter (symb L) T S k
  total : T.card ≤ 4*S.card

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Budget.init (L : Square X Y Z) (k : ℕ) : Budget L ∅ ∅ k := by
  constructor <;> simp [Meter,freq]

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Budget.more (ht : Budget L T S k)
    (hw : Window L A B i.1 o.1 i.2 o.2) (hi : i ∉ S)
    (hx : ¬ k ≤ freq Prod.fst T o.1) (hy : ¬ k ≤ freq Prod.snd T o.2)
    (hz : ¬ k ≤ freq (symb L) T (L o.1 i.2)) :
    Budget L (rect i o ∪ T) (insert i S) k := by
  refine ⟨meter _ ht.rows hi hx _ ?_,meter _ ht.cols hi hy _ ?_,
    meter _ ht.trace hi (o := (o.1,i.2)) hz _ ?_,?_⟩
  · intro x
    exact rect_bound Prod.fst x (by exact Nat.add_comm _ _)
  · intro y
    exact rect_bound Prod.snd y rfl
  · intro z
    have he := freq_step (symb L) {(o.1,i.2),(i.1,o.2),o} i z
    have h₁ := freq_step (symb L) {(i.1,o.2),o} (o.1,i.2) z
    have h₂ := freq_step (symb L) {o} (i.1,o.2) z
    have h₃ := freq_step (symb L) ∅ o z
    have h₄ : freq (symb L) ∅ z = 0 := by simp [freq]
    rw [insert_empty_eq,h₄] at h₃
    by_cases h₅ : L o.1 o.2 = z <;> by_cases h₆ : L o.1 i.2 = z <;>
      simp only [rect,symb,hw.main,hw.other,h₅,h₆,ite_true,ite_false] at he h₁ h₂ h₃ ⊢ <;>
      omega
  · rw [card_insert_of_notMem hi]
    exact (card_union_le _ _).trans ((Nat.add_le_add (rect_card i o) ht.total).trans (by omega))

omit [Fintype Z] in
theorem Budget.lines (ht : Budget L T S k) (hs : Lines L (sits S) h) :
    Lines L (sits T) (2*h+k+2) := by
  obtain ⟨hx,hy,hz⟩ := lines_iff.mp hs
  apply lines_iff.mpr
  exact ⟨fun x => (ht.rows x).trans (by have := hx x;omega),
    fun y => (ht.cols y).trans (by have := hy y;omega),
    fun z => (ht.trace z).trans (by have := hz z;omega)⟩

omit [Fintype Z] in
theorem Lines.more (h₁ : Lines L (sits R) r) (h₂ : Lines L (sits T) k) :
    Lines L (sits (R ∪ T)) (r+k) := by
  obtain ⟨hr,hc,ht⟩ := lines_iff.mp h₁
  obtain ⟨hr',hc',ht'⟩ := lines_iff.mp h₂
  apply lines_iff.mpr
  exact ⟨fun x => (freq_add _ _ _ _).trans (Nat.add_le_add (hr x) (hr' x)),
    fun y => (freq_add _ _ _ _).trans (Nat.add_le_add (hc y) (hc' y)),
    fun z => (freq_add _ _ _ _).trans (Nat.add_le_add (ht z) (ht' z))⟩

omit [Fintype Z] in
theorem Lines.subset (hs : Lines L (sits R) h) (hr : S ⊆ R) : Lines L (sits S) h :=
  ⟨⟨fun x => (hs.row x).mono fun _ => @hr _,fun y => (hs.col y).mono fun _ => @hr _⟩,
    fun z => (hs.trace z).mono fun _ => @hr _⟩

omit [Fintype Z] in
theorem Lines.total (hh : Lines L (sits R) h) : R.card ≤ nx*h := by
  have he := sum_le_sum (s := univ) fun x _ => (lines_iff.mp hh).1 x
  rwa [sum_freq,sum_const,smul_eq_mul,card_univ] at he

end
end ListEFL.Latin
end LatinReserve

section LatinPacking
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

def foot (S : Finset (X × Y)) (p : X × Y → X × Y) := S.biUnion fun i => rect i (p i)

structure Packing (L : Square X Y Z) (A : X → Y → Z → Prop)
    (R S : Finset (X × Y)) (p : X × Y → X × Y) : Prop where
  window : ∀ i ∈ S, Window L A (sits R) i.1 (p i).1 i.2 (p i).2
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (rect i (p i)) (rect j (p j))

variable {p : X × Y → X × Y}

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem exception (hw : Window L A (sits R) i.1 o.1 i.2 o.2)
    {a : X × Y} (ha : a ∈ rect i o) (hr : a ∈ R) : a = i := by
  simp only [rect,mem_insert,mem_singleton] at ha
  rcases ha with h|rfl|rfl|rfl
  · exact h
  · exact (hw.bottom hr).elim
  · exact (hw.right hr).elim
  · exact (hw.corner hr).elim

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Packing.unused (hp : Packing L A R S p) (hi : i ∉ S) (hr : i ∈ R) :
    i ∉ foot S p := by
  intro hh
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hh
  have := exception (i := j) (o := p j) (hp.window _ hj) h hr
  exact hi (this.symm ▸ hj)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem update_foot (i o : X × Y) (hi : i ∉ S) (p : X × Y → X × Y) :
    foot (insert i S) (Function.update p i o) = rect i o ∪ foot S p := by
  unfold foot
  rw [biUnion_insert,Function.update_self]
  congr 1
  exact biUnion_congr rfl fun j hj => by rw [Function.update_of_ne
    (show j ≠ i from fun h => hi (h ▸ hj))]

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Packing.more (hp : Packing L A R S p) (hi : i ∉ S) (hr : i ∈ R)
    (hw : Window L A (sits (R ∪ foot S p)) i.1 o.1 i.2 o.2) :
    Packing L A R (insert i S) (Function.update p i o) := by
  have hne (j) (hj : j ∈ S) : j ≠ i := fun h => hi (h ▸ hj)
  have hd (j) (hj : j ∈ S) : Disjoint (rect i o) (rect j (p j)) := by
    apply disjoint_left.mpr
    intro a ha ha'
    have ht : a ∈ foot S p := mem_biUnion.mpr ⟨j,hj,ha'⟩
    have he := exception (i := i) (o := o) hw ha (mem_union_right _ ht)
    exact hp.unused hi hr (he ▸ ht)
  constructor
  · intro j hj
    rcases mem_insert.mp hj with hj|hj
    · subst j
      rw [Function.update_self]
      exact ⟨hw.rows,hw.cols,hw.main,hw.other,fun h => hw.bottom (mem_union_left _ h),
        fun h => hw.right (mem_union_left _ h),fun h => hw.corner (mem_union_left _ h),
        hw.rootOK,hw.bottomOK,hw.rightOK,hw.cornerOK⟩
    · rw [Function.update_of_ne (hne _ hj)]
      exact hp.window _ hj
  · intro j hj v hv hne'
    rcases mem_insert.mp hj with hj|hj <;> rcases mem_insert.mp hv with hv|hv
    · exact (hne' (hj.trans hv.symm)).elim
    · subst j; rw [Function.update_self,Function.update_of_ne (hne _ hv)]
      exact hd _ hv
    · subst v; rw [Function.update_self,Function.update_of_ne (hne _ hj)]
      exact (hd _ hj).symm
    · rw [Function.update_of_ne (hne _ hj),Function.update_of_ne (hne _ hv)]
      exact hp.apart j hj v hv hne'

end
end ListEFL.Latin
end LatinPacking

section LatinPackAll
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

include P in
theorem pack (ha : Thin A r) (hd : Diag L A h) (hr : Lines L (sits R) h)
    (hk : 0 < k) (hj : 4*(nx*h) ≤ j*k)
    (hn : m+(3*(h+(2*h+k+2))+3*r+h)+3*j < nx) (hs : S ⊆ R) :
    ∃ p, Packing L A R S p ∧ Budget L (foot S p) S k := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨id,⟨by simp,by simp⟩,?_⟩
    simpa [foot] using Budget.init L k
  | @insert i S hi ih =>
    obtain ⟨h₁,h₂⟩ := insert_subset_iff.mp hs
    obtain ⟨p,hp,ht⟩ := ih h₂
    have hh := hr.more (ht.lines (hr.subset h₂))
    have hsize := ht.total.trans
      ((Nat.mul_le_mul_left 4 ((card_le_card h₂).trans hr.total)).trans hj)
    obtain ⟨u,v,hw,hx,hy,hz⟩ :=
      fresh_window P ha hd hh i.1 i.2 (high Prod.fst _ hsize hk)
        (high Prod.snd _ hsize hk) (high (symb L) _ hsize hk) hn
    refine ⟨Function.update p i (u,v),hp.more hi h₁ hw,?_⟩
    rw [update_foot i (u,v) hi p]
    exact ht.more hw hi hx hy hz

include P in
theorem pack_all (ha : Thin A r) (hd : Diag L A h) (hr : Lines L (sits R) h)
    (hk : 0 < k) (hj : 4*(nx*h) ≤ j*k)
    (hn : m+(3*(h+(2*h+k+2))+3*r+h)+3*j < nx) :
    ∃ p, Packing L A R R p ∧ Lines L (sits (foot R p)) (2*h+k+2) ∧
      R ⊆ foot R p ∧ (foot R p).card ≤ 4*R.card := by
  obtain ⟨p,hp,ht⟩ := pack P ha hd hr hk hj hn (Subset.rfl)
  refine ⟨p,hp,ht.lines hr,?_,ht.total⟩
  exact fun i hi => mem_biUnion.mpr ⟨i,hi,mem_insert_self _ _⟩

end
end ListEFL.Latin
end LatinPackAll

section LatinTrade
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

abbrev Bag (X Y Z : Type) := Multiset (X × Y × Z)

def xy (t : X × Y × Z) := (t.1,t.2.1)
def xz (t : X × Y × Z) := (t.1,t.2.2)
def yz (t : X × Y × Z) := (t.2.1,t.2.2)
def entry (L : Square X Y Z) (i : X × Y) := (i.1,i.2,L i.1 i.2)
def part (L : Square X Y Z) (R : Finset (X × Y)) : Bag X Y Z := R.val.map (entry L)
def unit (x : X) (y : Y) (z : Z) : Bag X Y Z := {(x,y,z)}

structure Trade (D E : Bag X Y Z) : Prop where
  cell : D.map xy = E.map xy
  row : D.map xz = E.map xz
  col : D.map yz = E.map yz

def Valid (A : X → Y → Z → Prop) (D : Bag X Y Z) :=
  ∀ t ∈ D, ¬ A t.1 t.2.1 t.2.2

omit [Fintype X] [Fintype Y] [Fintype Z]
section
variable {D E I' J' : Bag X Y Z}

theorem Trade.refl (D : Bag X Y Z) : Trade D D := ⟨rfl,rfl,rfl⟩

theorem Trade.add (ht : Trade D E) (hs : Trade I' J') : Trade (D+I') (E+J') := by
  constructor <;> simp only [Multiset.map_add,ht.cell,ht.row,ht.col,hs.cell,hs.row,hs.col]

theorem Trade.trans (ht : Trade D E) (hs : Trade E I') : Trade D I' :=
  ⟨ht.cell.trans hs.cell,ht.row.trans hs.row,ht.col.trans hs.col⟩

theorem Trade.cancel (ht : Trade (D+I') (E+I')) : Trade D E := by
  obtain ⟨h₁,h₂,h₃⟩ := ht
  simp only [Multiset.map_add,add_left_inj] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem Valid.add (h : Valid A D) (g : Valid A E) : Valid A (D+E) := by
  intro t ht
  exact (Multiset.mem_add.mp ht).elim (h t) (g t)

@[simp] theorem valid_unit : Valid A (unit x y z) ↔ ¬ A x y z := by simp [Valid,unit]

@[simp] theorem mem_part : (x,y,z) ∈ part L R ↔ (x,y) ∈ R ∧ L x y = z := by
  rw [part,Multiset.mem_map]
  simp [entry]

theorem part_add (hd : Disjoint R S) : part L (R ∪ S) = part L R + part L S := by
  rw [← disjUnion_eq_union _ _ hd,part,disjUnion_val,Multiset.map_add]
  rfl

@[simp] theorem part_zero : part L ∅ = 0 := by simp [part]

theorem part_cell (L : Square X Y Z) (R : Finset (X × Y)) :
    (part L R).map xy = R.val := by
  rw [part,Multiset.map_map,show xy ∘ entry L = id from rfl,Multiset.map_id]

theorem Trade.unique (ht : Trade (part L R) E) :
    ∀ t ∈ E, ∀ u ∈ E, xy t = xy u → t = u :=
  Multiset.inj_on_of_nodup_map (by rw [← ht.cell,part_cell];exact R.nodup)

theorem Trade.exists_at (ht : Trade (part L R) E) (hi : (x,y) ∈ R) :
    ∃ z, (x,y,z) ∈ E := by
  have hh : (x,y) ∈ E.map xy := by rw [← ht.cell,part_cell];exact hi
  obtain ⟨⟨u,v,z⟩,he,hv⟩ := Multiset.mem_map.mp hh
  change (u,v) = (x,y) at hv
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hv
  exact ⟨z,he⟩
end

end
end ListEFL.Latin
end LatinTrade

section LatinRealize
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

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Trade.row_injective (ht : Trade (part L R) D) :
    ∀ t ∈ D, ∀ u ∈ D, xz t = xz u → t = u := by
  apply Multiset.inj_on_of_nodup_map
  rw [← ht.row,part,Multiset.map_map]
  refine Multiset.Nodup.map ?_ R.nodup
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  change (x,L x y) = (u,L u v) at he
  obtain ⟨rfl,h⟩ := Prod.mk.inj he
  exact Prod.ext rfl (L.row_inj x h)

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem Trade.col_injective (ht : Trade (part L R) D) :
    ∀ t ∈ D, ∀ u ∈ D, yz t = yz u → t = u := by
  apply Multiset.inj_on_of_nodup_map
  rw [← ht.col,part,Multiset.map_map]
  refine Multiset.Nodup.map ?_ R.nodup
  rintro ⟨x,y⟩ ⟨u,v⟩ he
  change (y,L x y) = (v,L u v) at he
  obtain ⟨rfl,h⟩ := Prod.mk.inj he
  exact Prod.ext (L.col_inj y h) rfl

theorem Trade.square (ht : Trade (part L univ) D) :
    ∃ M : Square X Y Z, ∀ x y z, M x y = z ↔ (x,y,z) ∈ D := by
  choose f hf using fun x y => ht.exists_at (mem_univ (x,y))
  have hr (x) : Function.Bijective (f x) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,Fintype.card_congr (L.row x)⟩
    intro y v he
    exact congrArg (fun t : X × Y × Z => t.2.1)
      (ht.row_injective _ (hf x y) _ (hf x v) (Prod.ext rfl he))
  have hc (y) : Function.Bijective (fun x => f x y) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,Fintype.card_congr (L.col y)⟩
    intro x u he
    exact congrArg Prod.fst (ht.col_injective _ (hf x y) _ (hf u y) (Prod.ext rfl he))
  let M : Square X Y Z := ⟨fun x => Equiv.ofBijective _ (hr x),
    fun y => Equiv.ofBijective _ (hc y),fun _ _ => rfl⟩
  refine ⟨M,?_⟩
  intro x y z
  change f x y = z ↔ _
  exact ⟨fun he => he ▸ hf x y,fun hh => congrArg (fun t : X × Y × Z => t.2.2)
    (ht.unique _ (hf x y) _ hh rfl)⟩

theorem Trade.replace (ht : Trade (part L R) D) :
    ∃ M : Square X Y Z,
      (∀ x y, (x,y) ∉ R → M x y = L x y) ∧
      (∀ x y z, (x,y) ∈ R → (M x y = z ↔ (x,y,z) ∈ D)) := by
  have hh := ht.add (Trade.refl (part L Rᶜ))
  rw [← part_add (disjoint_compl_right),union_compl] at hh
  obtain ⟨M,hM⟩ := hh.square
  refine ⟨M,?_,?_⟩
  · intro x y hn
    exact (hM _ _ _).mpr (Multiset.mem_add.mpr (Or.inr (mem_part.mpr ⟨mem_compl.mpr hn,rfl⟩)))
  · intro x y z hi
    rw [hM,Multiset.mem_add,mem_part]
    simp [hi]

end
end ListEFL.Latin
end LatinRealize

section LatinFour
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

omit [Fintype X] [Fintype Y] [Fintype Z]
section
def four (x u : X) (y v : Y) (s t : Z) :=
  unit x y s + unit u y t + unit x v t + unit u v s

theorem four_swap (x u : X) (y v : Y) (s t : Z) :
    Trade (four x u y v s t) (four x u y v t s) := by
  constructor <;> simp only [four,unit,Multiset.map_add,Multiset.map_singleton,xy,xz,yz] <;>
    ac_rfl

theorem part_insert (hi : i ∉ R) :
    part L (insert i R) = unit i.1 i.2 (L i.1 i.2) + part L R := by
  have hd : Disjoint ({i} : Finset (X × Y)) R := disjoint_singleton_left.mpr hi
  have hh := part_add (L := L) hd
  rw [singleton_union] at hh
  rw [hh]
  simp [part,unit,entry]

theorem four_cells (hx : x ≠ u) (hy : y ≠ v)
    (h₁ : L x y = z) (h₂ : L u y = z') (h₃ : L x v = z') (h₄ : L u v = z) :
    part L (rect (x,y) (u,v)) = four x u y v z z' := by
  unfold rect
  rw [part_insert (by simp [hx,hy]),part_insert (by simp [hy,hx.symm]),
    part_insert (by simp [hx])]
  have hh : part L {(u,v)} = unit u v (L u v) := by simp [part,unit,entry]
  rw [hh]
  simp only [four,h₁,h₂,h₃,h₄,add_assoc]

theorem Window.trade (hw : Window L A B x u y v) :
    Trade (part L (rect (x,y) (u,v))) (four x u y v (L u y) (L x y)) := by
  rw [four_cells hw.rows hw.cols rfl rfl hw.other hw.main.symm]
  exact four_swap _ _ _ _ _ _

theorem four_mem {a : X} {b : Y} {c : Z} :
    (a,b,c) ∈ four x u y v z z' ↔
      (a = x ∧ b = y ∧ c = z) ∨ (a = u ∧ b = y ∧ c = z') ∨
      (a = x ∧ b = v ∧ c = z') ∨ (a = u ∧ b = v ∧ c = z) := by
  simp [four,unit]
end

end
end ListEFL.Latin
end LatinFour

section LatinSeparate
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

def Solo (A : X → Y → Z → Prop) (B : X → Y → Prop)
    (F : X → Z → Prop) (G : Y → Z → Prop) (x : X) (y : Y) (z : Z) :=
  ¬ A x y z ∧ (B x y → ¬ F x z ∧ ¬ G y z) ∧ (F x z → ¬ G y z)

def Contains (L : Square X Y Z) (A : X → Y → Z → Prop)
    (B : X → Y → Prop) (F : X → Z → Prop) (G : Y → Z → Prop) (R : Finset (X × Y)) :=
  ∀ x y, mark A B F G x y (L x y) → sits R x y

def Clear (L : Square X Y Z) (A : X → Y → Z → Prop)
    (B : X → Y → Prop) (F : X → Z → Prop) (G : Y → Z → Prop) (D : Bag X Y Z) :=
  ∀ x y z, (x,y,z) ∈ D → Solo A B F G x y z ∧ L x y ≠ z

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem clear_one (hr : Contains L A B F G R) (hw : Window L A (sits R) x u y v) :
    Clear L A B F G (four x u y v (L u y) (L x y)) := by
  have h₁ := mt (hr _ _) hw.bottom
  have h₂ := mt (hr _ _) hw.right
  have h₃ := mt (hr _ _) hw.corner
  rw [hw.other] at h₂
  rw [← hw.main] at h₃
  simp only [mark,not_or] at h₁ h₂ h₃
  intro i j s hs
  rcases four_mem.mp hs with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact ⟨⟨hw.rootOK,fun _ => ⟨h₂.2.2.1,h₁.2.2.2⟩,fun _ => h₁.2.2.2⟩,hw.diff⟩
  · exact ⟨⟨hw.bottomOK,fun h => (h₁.2.1 h).elim,fun h => (h₃.2.2.1 h).elim⟩,hw.diff.symm⟩
  · exact ⟨⟨hw.rightOK,fun h => (h₂.2.1 h).elim,fun _ => h₃.2.2.2⟩,by rw [hw.other];exact hw.diff.symm⟩
  · exact ⟨⟨hw.cornerOK,fun h => (h₃.2.1 h).elim,fun h => (h₁.2.2.1 h).elim⟩,
      by rw [← hw.main];exact hw.diff⟩

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem clear_all {p : X × Y → X × Y} (hr : Contains L A B F G R)
    (hp : Packing L A R S p) :
    ∃ D, Trade (part L (foot S p)) D ∧ Clear L A B F G D := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,Trade.refl _,?_⟩
    simp [Clear,foot]
  | @insert i S hi ih =>
    have hu (j) (hj : j ∈ S) : j ∈ insert i S := mem_insert_of_mem hj
    have hw := hp.window i (mem_insert_self _ _)
    have hd : Disjoint (rect i (p i)) (foot S p) := by
      apply disjoint_left.mpr
      intro a ha ha'
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp ha'
      exact disjoint_left.mp (hp.apart i (mem_insert_self _ _) j (hu _ hj)
        (fun hh => hi (hh.symm ▸ hj))) ha h
    obtain ⟨D,ht,hc⟩ := ih ⟨fun j hj => hp.window j (hu _ hj),
      fun j hj l hl => hp.apart j (hu _ hj) l (hu _ hl)⟩
    have he : foot (insert i S) p = rect i (p i) ∪ foot S p := by unfold foot;rw [biUnion_insert]
    rw [he,part_add hd]
    refine ⟨_,hw.trade.add ht,?_⟩
    intro x y z hh
    exact (Multiset.mem_add.mp hh).elim (clear_one hr hw x y z) (hc x y z)

end
end ListEFL.Latin
end LatinSeparate

section LatinStage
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

structure Stage (L M : Square X Y Z) (A : X → Y → Z → Prop)
    (B : X → Y → Prop) (F : X → Z → Prop) (G : Y → Z → Prop)
    (R : Finset (X × Y)) (k : ℕ) : Prop where
  few : Lines L (sits R) k
  cover : Contains L A B F G R
  equal : ∀ x y, ¬ sits R x y → M x y = L x y
  different : ∀ x y, sits R x y → M x y ≠ L x y
  solo : ∀ x y, Solo A B F G x y (M x y)

include P in
theorem separate (ha : Thin A r) (hp : Prepared L A B F G h)
    (hk : 0 < k) (hj : 4*(nx*h) ≤ j*k)
    (hn : m+(3*(h+(2*h+k+2))+3*r+h)+3*j < nx) :
    ∃ M R, Stage L M A B F G R (2*h+k+2) := by
  let S := univ.filter fun i : X × Y => mark A B F G i.1 i.2 (L i.1 i.2)
  have he : sits S = (fun x y => mark A B F G x y (L x y)) := by
    funext x y
    simp [sits,S]
  have hh : Lines L (sits S) h := by rw [he];exact hp.affected
  have hc : Contains L A B F G S := by unfold Contains; rw [he];simp
  obtain ⟨p,hq,hl,hs,_⟩ := pack_all P ha hp.diag hh hk hj hn
  obtain ⟨D,ht,hu⟩ := clear_all hc hq
  obtain ⟨M,hM,hM'⟩ := ht.replace
  have hd : Contains L A B F G (foot S p) := fun x y h => hs (hc x y h)
  refine ⟨M,foot S p,hl,hd,hM,?_,?_⟩
  · intro x y hx
    exact (hu x y _ ((hM' x y _ hx).mp rfl)).2.symm
  · intro x y
    by_cases hx : (x,y) ∈ foot S p
    · exact (hu x y _ ((hM' x y _ hx).mp rfl)).1
    · rw [hM x y hx]
      have hn' := mt (hd x y) hx
      simp only [mark,not_or] at hn'
      exact ⟨hn'.1,fun h => (hn'.2.1 h).elim,fun h => (hn'.2.2.1 h).elim⟩

variable {M : Square X Y Z}

omit [Fintype Z] in
theorem Stage.contains (hs : Stage L M A B F G R k)
    (hm : B x y ∨ F x (M x y) ∨ G y (M x y)) : sits R x y := by
  by_contra hn
  rw [hs.equal _ _ hn] at hm
  exact hn (hs.cover _ _ (.inr hm))

omit [Fintype Z] in
theorem Stage.allowed (hs : Stage L M A B F G R k) (x y) : ¬ A x y (M x y) :=
  (hs.solo x y).1

end
end ListEFL.Latin
end LatinStage
