module

public import ListEFL.LayerConstruction
public import ListEFL.LatinRepairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section LatinAssembly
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

variable (ha : Thin A r) (hd : Diag L A h) (ht : Across L A h)
    (hd' : 0 < d) (hn : 43*(Fintype.card X*k) ≤ d*d)
    (hsp : Space X Y Z m (k+(43*k+d+43)) r h)

include P hs hw ha hd ht hd' hn hsp

theorem extend_patch (hl : (x,y,z) ∈ W) (hv : V ⊆ W) (hne : (x,y,z) ∉ V)
    (hc : Patches L M A V R S D d) :
    ∃ T E, Patches L M A (insert (x,y,z) V) R T E d := by
  have hz := hook_diff hs hl
  have hx : x ≠ M.rx y z := fun he => hz ((M.rx_val y z).symm.trans (by rw [← he]))
  have hk := hc.small.room hs.few (hs.after.subset (anchors_inside hs hv)) hd' hn (hook M (x,y,z))
  obtain ⟨T,E,hT,hT',hE,hE'⟩ := patch P ha hd ht hk hsp hook_open hx hz
  have he : part M (hook M (x,y,z)) = roots x (M.rx y z) y (M.cy x z) z (M x y) :=
    centre_part rfl (M.cy_val _ _) (M.rx_val _ _) hz
  rw [← he] at hE
  exact ⟨_,_,Patches.extend hs hw hc hl hv hne hT hT' hE
    ((valid_unit.mpr (hw.allow _ hl)).add hE') (Multiset.mem_add.mpr (.inl (by simp [unit])))⟩

theorem assemble (hv : V ⊆ W) : ∃ S D, Patches L M A V R S D d := by
  induction V using Finset.induction_on with
  | empty => exact ⟨_,_,Patches.empty L M A R d⟩
  | @insert l V hne ih =>
    obtain ⟨x,y,z⟩ := l
    obtain ⟨hl,hv⟩ := insert_subset_iff.mp hv
    obtain ⟨S,D,hc⟩ := ih hv
    exact extend_patch P hs hw ha hd ht hd' hn hsp hl hv hne hc

theorem complete_stage : ∃ N, Solution A W N := by
  obtain ⟨S,D,hc⟩ := assemble P hs hw ha hd ht hd' hn hsp (Subset.rfl)
  exact finish_patches hs hc

end
end ListEFL.Latin
end LatinAssembly

section LatinPull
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
variable {X' Y' Z' : Type} [Fintype X'] [Fintype Y'] [Fintype Z']
    (ρ : X' ≃ X) (γ : Y' ≃ Y) (π : Z' ≃ Z)

def transport (A : X → Y → Z → Prop) := fun x y z => A (ρ x) (γ y) (π z)

def back (W : Finset (X × Y × Z)) :=
  univ.filter fun l : X' × Y' × Z' => (ρ l.1,γ l.2.1,π l.2.2) ∈ W

section
omit [Fintype X] [Fintype Y] [Fintype Z]

@[simp] theorem back_mem (x : X') (y : Y') (z : Z') :
    (x,y,z) ∈ back ρ γ π W ↔ (ρ x,γ y,π z) ∈ W := by simp [back]

theorem back_cells :
    cells (back ρ γ π W) = fun x y => cells W (ρ x) (γ y) := by
  funext x y
  simp only [cells,back_mem,π.surjective.exists]

theorem back_row :
    inrow (back ρ γ π W) = fun x z => inrow W (ρ x) (π z) := by
  funext x z
  simp only [inrow,back_mem,γ.surjective.exists]

theorem back_col :
    incol (back ρ γ π W) = fun y z => incol W (γ y) (π z) := by
  funext y z
  simp only [incol,back_mem,ρ.surjective.exists]

theorem Partial.backwards (hp : Partial W A) :
    Partial (back ρ γ π W) (transport ρ γ π A) := by
  constructor
  · rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have := hp.cell ((back_mem ρ γ π _ _ _).mp h) ((back_mem ρ γ π _ _ _).mp h') rfl
    exact congrArg (fun s => (x,y,s)) (π.injective (Prod.mk.inj (Prod.mk.inj this).2).2)
  · rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have := hp.row ((back_mem ρ γ π _ _ _).mp h) ((back_mem ρ γ π _ _ _).mp h') rfl
    exact congrArg (fun s => (x,s,z)) (γ.injective (Prod.mk.inj (Prod.mk.inj this).2).1)
  · rintro ⟨x,y,z⟩ h ⟨x',y',z'⟩ h' he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have := hp.col ((back_mem ρ γ π _ _ _).mp h) ((back_mem ρ γ π _ _ _).mp h') rfl
    exact congrArg (fun s => (s,y,z)) (ρ.injective (Prod.mk.inj this).1)
  · rintro ⟨x,y,z⟩ h
    exact hp.allow _ ((back_mem ρ γ π _ _ _).mp h)

def Square.into (N : Square X' Y' Z') : Square X Y Z where
  row x := (γ.symm.trans (N.row (ρ.symm x))).trans π
  col y := (ρ.symm.trans (N.col (γ.symm y))).trans π
  eqn x y := congrArg π (N.eqn (ρ.symm x) (γ.symm y))

theorem forward {N : Square X' Y' Z'}
    (hs : Solution (transport ρ γ π A) (back ρ γ π W) N) :
    Solution A W (N.into ρ γ π) := by
  constructor
  · intro x y
    change ¬ A x y (π (N (ρ.symm x) (γ.symm y)))
    simpa only [transport,Equiv.apply_symm_apply] using hs.1 (ρ.symm x) (γ.symm y)
  · intro x y z h
    have hh := hs.2 (ρ.symm x) (γ.symm y) (π.symm z) (by simpa using h)
    change π (N (ρ.symm x) (γ.symm y)) = z
    rw [hh,Equiv.apply_symm_apply]
end

theorem Thin.pull (ha : Thin A r) : Thin (transport ρ γ π A) r :=
  ⟨fun x y => (ha.xy (ρ x) (γ y)).pull π π.injective,
    fun x z => (ha.xz (ρ x) (π z)).pull γ γ.injective,
    fun y z => (ha.yz (γ y) (π z)).pull ρ ρ.injective⟩

theorem Light.pull (hb : Light B r) : Light (fun x y => B (ρ x) (γ y)) r :=
  ⟨fun x => (hb.row (ρ x)).pull γ γ.injective,fun y => (hb.col (γ y)).pull ρ ρ.injective⟩

structure Input (W : Finset (X × Y × Z)) (A : X → Y → Z → Prop) (r : ℕ) : Prop where
  proper : Partial W A
  few : Thin A r
  cell : Light (cells W) r
  row : Light (inrow W) r
  col : Light (incol W) r

theorem Input.pull (hi : Input W A r) : Input (back ρ γ π W) (transport ρ γ π A) r := by
  refine ⟨hi.proper.backwards ρ γ π,hi.few.pull ρ γ π,?_,?_,?_⟩
  · rw [back_cells];exact hi.cell.pull ρ γ
  · rw [back_row];exact hi.row.pull ρ π
  · rw [back_col];exact hi.col.pull γ π

end
end ListEFL.Latin
end LatinPull

section LatinSizes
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

def Ready (n m r a k d : ℕ) : Prop :=
  let h := 7*r+8*a
  let s := 2*h+k+2
  let e := s+(43*s+d+43)
  10 ≤ a ∧ n ≤ a^2 ∧ 0 < k ∧ 4*(n*h) ≤ k*k ∧
    m+(3*(h+s)+3*r+h)+3*k < n ∧ 0 < d ∧ 43*(n*s) ≤ d*d ∧
    m+11*(e+33)+8*r+2*h+1 < n ∧ 18*(e+23)+4*r+7 < n ∧ 21*e+h+4*r+8 < n

theorem sizes {a : ℕ} (hn : n = 2*m) (h₁ : 10^20*a ≤ n)
    (h₂ : n ≤ 2*10^20*a) (h₃ : 2*10^20 ≤ a) (hr : r ≤ a) :
    Ready n m r a (10^12*a) (10^17*a) := by
  have h₄ : n ≤ a^2 := h₂.trans (by rw [sq]; exact Nat.mul_le_mul_right _ h₃)
  have hh : 7*r+8*a ≤ 15*a := by omega
  have hs : 2*(7*r+8*a)+10^12*a+2 ≤ (10^12+32)*a := by omega
  unfold Ready
  dsimp only
  refine ⟨by omega,h₄,by omega,?_,by omega,by omega,?_,by omega,by omega,by omega⟩
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂ hh)).trans (by
      nlinarith only [Nat.zero_le (a*a)])
  · exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul h₂ hs)).trans (by
      nlinarith only [Nat.zero_le (a*a)])

def threshold : ℕ := (2*10^20)^2

theorem ready (hn : n = 2*m) (ht : threshold ≤ n) (hr : threshold*r ≤ n) :
    ∃ a k d, Ready n m r a k d := by
  let a := n / 10^20
  have h₁ : 10^20*a ≤ n := Nat.mul_div_le _ _
  have h₂ : n < 10^20*(a+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 10^20)).mp (Nat.lt_succ_self _)
  unfold threshold at ht hr
  exact ⟨_,_,_,sizes hn h₁ (by omega) (by omega) (by omega)⟩

end
end ListEFL.Latin
end LatinSizes

section LatinExtension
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
theorem from_pattern {a : ℕ} (hi : Input W A r)
    (hy : ny = nx) (hz : nz = nx) (hr : Ready nx m r a k d) :
    ∃ N, Solution A W N := by
  obtain ⟨ha,ha',hk,hk',hp,hd,hd',h₁,h₂,h₃⟩ := hr
  obtain ⟨γ,π,hu,ht⟩ := choose L hi.few hi.cell hi.row hi.col ha
    (hz ▸ ha') hz.symm (hy.trans hz.symm)
  let ρ := Equiv.refl X
  have he := hi.pull ρ γ π
  have hg : Prepared L (transport ρ γ π A) (cells (back ρ γ π W))
      (inrow (back ρ γ π W)) (incol (back ρ γ π W)) (7*r+8*a) := by
    rw [back_cells,back_row,back_col]
    exact hu
  obtain ⟨M,R,hM⟩ := separate P he.few hg hk hk' hp
  obtain ⟨N,hN⟩ := complete_stage P hM he.proper he.few hg.diag ht hd hd'
    ⟨h₁,hy.symm ▸ h₁,hz.symm ▸ h₂,h₃⟩
  exact ⟨_,forward ρ γ π hN⟩

theorem points (m : ℕ) : Fintype.card (Point m) = 2*m := by simp [Point]

theorem even_order {W : Finset (Point m × Point m × Point m)}
    {A : Point m → Point m → Point m → Prop}
    (hi : Input W A r) (hn : threshold ≤ 2*m) (hr : threshold*r ≤ 2*m) :
    ∃ N, Solution A W N := by
  have : NeZero m := ⟨by unfold threshold at hn;omega⟩
  obtain ⟨a,k,d,ha⟩ := ready rfl hn hr
  exact from_pattern (standard m) hi rfl rfl (by rwa [points])

/-- Sparse partial Latin squares of sufficiently large even order can be completed
    while avoiding a thin array of forbidden entries. -/
theorem extension (hi : Input W A r) (hn : nx = 2*m) (hy : ny = nx) (hz : nz = nx)
    (ht : threshold ≤ nx) (hr : threshold*r ≤ nx) : ∃ N, Solution A W N := by
  let ρ := Fintype.equivOfCardEq ((points m).trans hn.symm)
  let γ := Fintype.equivOfCardEq ((points m).trans (hy.trans hn).symm)
  let π := Fintype.equivOfCardEq ((points m).trans (hz.trans hn).symm)
  obtain ⟨N,hN⟩ := even_order (hi.pull ρ γ π) (hn ▸ ht) (hn ▸ hr)
  exact ⟨_,forward ρ γ π hN⟩

end
end ListEFL.Latin
end LatinExtension

section LayerCross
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
open Weave
variable {side : V → Bool} {e : Bool} {j r h : ℕ}
abbrev Bank (side : V → Bool) (e : Bool) := ↥(bank side e)
local notation "L₀" => Bank side true
local notation "R₀" => Bank side false

structure Grid (H : I → Finset V) (side : V → Bool) (n : ℕ) where
  size : ∀ e, (bank side e).card = n
  pos : (↥(bank side true) × ↥(bank side false)) ≃ I
  ends : ∀ p, H (pos p) = {p.1.val,p.2.val}

section
omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

omit [DecidableEq V] in
theorem left_side (x : L₀) : side x.val = true := mem_bank.mp x.property
omit [DecidableEq V] in
theorem right_side (y : R₀) : side y.val = false := mem_bank.mp y.property

theorem two_ends {p q : L₀ × R₀}
    (he : ({p.1.val,p.2.val} : Finset V) = {q.1.val,q.2.val}) : p = q := by
  have h₁ : p.1.val ∈ ({q.1.val,q.2.val} : Finset V) := by rw [← he]; simp
  have h₂ : p.2.val ∈ ({q.1.val,q.2.val} : Finset V) := by rw [← he]; simp
  simp only [mem_insert,mem_singleton] at h₁ h₂
  have := left_side p.1
  have := right_side p.2
  have := left_side q.1
  have := right_side q.2
  exact Prod.ext (Subtype.ext (by grind)) (Subtype.ext (by grind))

theorem grid_exists (hs : ∀ e, (bank side e).card = n) (ha : Spans H side)
    (hu : Function.Injective H) (hf : ∀ x y, side x ≠ side y → ∃ i, H i = {x,y}) :
    Nonempty (Grid H side n) := by
  have hh (p : L₀ × R₀) : ∃ i, H i = {p.1.val,p.2.val} :=
    hf _ _ (by rw [left_side p.1,right_side p.2]; decide)
  choose g hg using hh
  have hi : Function.Injective g := by
    intro p q he
    apply two_ends
    rw [← hg,← hg,he]
  have ho : Function.Surjective g := by
    intro i
    obtain ⟨x,y,he,hd⟩ := ha i
    by_cases hx : side x = true
    · have hy : side y = false := by cases e : side y <;> grind
      exact ⟨(⟨x,mem_bank.mpr hx⟩,⟨y,mem_bank.mpr hy⟩),hu ((hg _).trans he.symm)⟩
    · have hy : side y = true := by cases e : side y <;> grind
      have hx' : side x = false := by simp_all
      refine ⟨(⟨y,mem_bank.mpr hy⟩,⟨x,mem_bank.mpr hx'⟩),hu ?_⟩
      rw [hg,he]
      exact pair_comm _ _
  exact ⟨hs,Equiv.ofBijective g ⟨hi,ho⟩,hg⟩

variable (G : Grid H side n)
include G

theorem Grid.span : Spans H side := by
  intro i
  obtain ⟨p,rfl⟩ := G.pos.surjective i
  exact ⟨_,_,G.ends p,by rw [left_side p.1,right_side p.2];decide⟩

theorem Grid.order : nv = n+n := by
  have hh := split_size side univ true
  rw [univ_inter,univ_inter,G.size,G.size,card_univ] at hh
  exact hh.symm

theorem Grid.full (hd : side x ≠ side y) : ∃ i, H i = {x,y} := by
  by_cases hx : side x = true
  · have hy : side y = false := by cases e : side y <;> grind
    exact ⟨_,G.ends (⟨x,mem_bank.mpr hx⟩,⟨y,mem_bank.mpr hy⟩)⟩
  · have hy : side y = true := by cases e : side y <;> grind
    have hx' : side x = false := by simp_all
    exact ⟨_,(G.ends (⟨y,mem_bank.mpr hy⟩,⟨x,mem_bank.mpr hx'⟩)).trans (pair_comm _ _)⟩
end

end
end ListEFL.Layer
end LayerCross

section LayerCells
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
open Weave
variable {side : V → Bool} {e : Bool} {j r h : ℕ}
local notation "L₀" => Bank side true
local notation "R₀" => Bank side false
variable (G : Grid H side n)

section
omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

omit [DecidableEq V] in
theorem Bank.card (side : V → Bool) (e : Bool) :
    Fintype.card (Bank side e) = (bank side e).card := Fintype.card_coe _

theorem Grid.left (p : L₀ × R₀) : p.1.val ∈ H (G.pos p) := by rw [G.ends];simp
theorem Grid.right (p : L₀ × R₀) : p.2.val ∈ H (G.pos p) := by rw [G.ends];simp

theorem Grid.touch {p q : L₀ × R₀} (ht : (H (G.pos p) ∩ H (G.pos q)).Nonempty) :
    p.1 = q.1 ∨ p.2 = q.2 := by
  obtain ⟨v,hv⟩ := ht
  simp only [G.ends,mem_inter,mem_insert,mem_singleton] at hv
  have := left_side p.1
  have := right_side p.2
  have := left_side q.1
  have := right_side q.2
  simp only [Subtype.ext_iff]
  grind

include G
theorem Grid.unique : Function.Injective H := by
  intro i j he
  obtain ⟨p,rfl⟩ := G.pos.surjective i
  obtain ⟨q,rfl⟩ := G.pos.surjective j
  rw [G.ends,G.ends] at he
  exact congrArg _ (two_ends he)
end

omit [DecidableEq I] in
include G in
theorem Grid.count (x : V) : deg H x = n := by
  let e := !(side x)
  let U := ↥(bank side e)
  have ha (y : U) : ∃ i, H i = {x,y.val} := by
    apply G.full
    rw [mem_bank.mp y.property]
    unfold e
    cases side x <;> decide
  choose g hg using ha
  have he : univ.filter (fun i => x ∈ H i) = univ.image g := by
    ext i
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨_,hi⟩
      obtain ⟨p,q,h,hpq⟩ := G.span i
      rw [h] at hi
      rcases mem_insert.mp hi with h'|h'
      · have hq : side q = e := by unfold e;rw [h'];cases hp : side p <;> cases hq : side q <;> grind
        refine ⟨⟨q,mem_bank.mpr hq⟩,mem_univ _,G.unique ?_⟩
        rw [hg,h,h']
      · have h' := mem_singleton.mp h'
        have hp : side p = e := by unfold e;rw [h'];cases hp : side p <;> cases hq : side q <;> grind
        refine ⟨⟨p,mem_bank.mpr hp⟩,mem_univ _,G.unique ?_⟩
        rw [hg,h,h']; exact pair_comm _ _
    · rintro ⟨y,_,rfl⟩
      simp [hg]
  have hi : Function.Injective g := by
    intro p q hij
    have h₁ := hg p
    rw [hij,hg] at h₁
    have h₂ : p.val ∈ ({x,q.val} : Finset V) := by rw [h₁];simp
    have hx : p.val ≠ x := by
      intro hh
      have ht := mem_bank.mp p.property
      unfold e at ht
      rw [hh] at ht
      cases side x <;> simp_all
    exact Subtype.ext (mem_singleton.mp ((mem_insert.mp h₂).resolve_left hx))
  rw [deg,he,card_image_of_injective _ hi,card_univ,Fintype.card_coe,G.size]

end
end ListEFL.Layer
end LayerCells

section LayerProjections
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
open Weave
variable {side : V → Bool} {e : Bool} {j r h : ℕ}
local notation "L₀" => Bank side true
local notation "R₀" => Bank side false
variable (G : Grid H side n)

def Grid.triples (S : Finset I) (f : I → C) :=
  univ.filter fun t : L₀ × R₀ × C => G.pos (t.1,t.2.1) ∈ S ∧ f (G.pos (t.1,t.2.1)) = t.2.2

def Grid.avoid (S : Finset I) (W : I → Finset C) (x : L₀) (y : R₀) (c : C) :=
  G.pos (x,y) ∉ S ∧ c ∉ W (G.pos (x,y))

section
omit [Fintype I]
@[simp] theorem Grid.here (x : L₀) (y : R₀) (c : C) :
    (x,y,c) ∈ G.triples S f ↔ G.pos (x,y) ∈ S ∧ f (G.pos (x,y)) = c := by
  simp [Grid.triples]

omit [Fintype C] [DecidableEq I] in
theorem via {X : Type} [Fintype X] {P : X → Prop} (g : I → X) (h : S.card ≤ k)
    (hh : ∀ x, P x → ∃ i ∈ S, g i = x) : Latin.Small P k := by
  have he : univ.filter P ⊆ S.image g := fun x hx => mem_image.mpr (hh x (mem_filter.mp hx).2)
  exact (card_le_card he).trans (card_image_le.trans h)

theorem Grid.proper (hf : Legal H (allNames V C) (fun _ => univ) S f) :
    Latin.Partial (G.triples S f) (G.avoid S W) := by
  constructor
  · rintro ⟨p,q,c⟩ hp ⟨r,s,d⟩ hr he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have h₁ := (G.here p q c).mp hp
    have h₂ := (G.here p q d).mp hr
    rw [h₁.2.symm,h₂.2.symm]
  · rintro ⟨p,q,c⟩ hp ⟨r,s,d⟩ hr he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨h₁,h₂⟩ := (G.here p q c).mp hp
    obtain ⟨h₃,h₄⟩ := (G.here p s c).mp hr
    have h : G.pos (p,q) = G.pos (p,s) := by
      by_contra hn
      exact hf.proper _ h₁ _ h₃ hn ⟨p.val,mem_inter.mpr ⟨G.left _,G.left _⟩⟩ (h₂.trans h₄.symm)
    rw [(Prod.mk.inj (G.pos.injective h)).2]
  · rintro ⟨p,q,c⟩ hp ⟨r,s,d⟩ hr he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨h₁,h₂⟩ := (G.here p q c).mp hp
    obtain ⟨h₃,h₄⟩ := (G.here r q c).mp hr
    have h : G.pos (p,q) = G.pos (r,q) := by
      by_contra hn
      exact hf.proper _ h₁ _ h₃ hn ⟨q.val,mem_inter.mpr ⟨G.right _,G.right _⟩⟩ (h₂.trans h₄.symm)
    rw [(Prod.mk.inj (G.pos.injective h)).1]
  · rintro ⟨p,q,c⟩ hp h
    exact h.1 ((G.here p q c).mp hp).1
end

omit [Fintype I] in
theorem Grid.light (hs : Sparse H S f k) :
    Latin.Light (Latin.cells (G.triples S f)) k ∧
    Latin.Light (Latin.inrow (G.triples S f)) k ∧
    Latin.Light (Latin.incol (G.triples S f)) k := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x
    apply via (fun i => (G.pos.symm i).2) (hs.1 x.val)
    rintro y ⟨z,hz⟩
    exact ⟨_,mem_filter.mpr ⟨((G.here _ _ _).mp hz).1,G.left _⟩,by simp⟩
  · intro y
    apply via (fun i => (G.pos.symm i).1) (hs.1 y.val)
    rintro x ⟨z,hz⟩
    exact ⟨_,mem_filter.mpr ⟨((G.here _ _ _).mp hz).1,G.right _⟩,by simp⟩
  · intro x
    apply via f (hs.1 x.val)
    rintro z ⟨y,hy⟩
    obtain ⟨ht,he⟩ := (G.here _ _ _).mp hy
    exact ⟨_,mem_filter.mpr ⟨ht,G.left _⟩,he⟩
  · intro z
    apply via (fun i => (G.pos.symm i).1) (hs.2 z)
    rintro x ⟨y,hy⟩
    exact ⟨_,mem_filter.mpr ((G.here _ _ _).mp hy),by simp⟩
  · intro y
    apply via f (hs.1 y.val)
    rintro z ⟨x,hx⟩
    obtain ⟨ht,he⟩ := (G.here _ _ _).mp hx
    exact ⟨_,mem_filter.mpr ⟨ht,G.right _⟩,he⟩
  · intro z
    apply via (fun i => (G.pos.symm i).2) (hs.2 z)
    rintro y ⟨x,hx⟩
    exact ⟨_,mem_filter.mpr ((G.here _ _ _).mp hx),by simp⟩

end
end ListEFL.Layer
end LayerProjections

section LayerBipartite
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
open Weave
variable {side : V → Bool} {e : Bool} {j r h : ℕ}
local notation "L₀" => Bank side true
local notation "R₀" => Bank side false
variable (G : Grid H side n)

omit [DecidableEq I] in
theorem Grid.thin (hw : Few H W k) : Latin.Thin (G.avoid S W) k := by
  constructor
  · intro x y
    have he : Latin.Small (fun c => c ∉ W (G.pos (x,y))) k := by
      exact (card_le_card (fun z h => mem_compl.mpr (Latin.holds (fun c => c ∉ W (G.pos (x,y))) z h))).trans (hw.1 (G.pos (x,y)))
    exact he.mono fun _ h => h.2
  · intro x c
    apply via (fun i => (G.pos.symm i).2) (hw.2 x.val c)
    intro y hy
    exact ⟨G.pos (x,y),mem_filter.mpr ⟨mem_univ _,G.left _,hy.2⟩,by simp⟩
  · intro y c
    apply via (fun i => (G.pos.symm i).1) (hw.2 y.val c)
    intro x hx
    exact ⟨G.pos (x,y),mem_filter.mpr ⟨mem_univ _,G.right _,hx.2⟩,by simp⟩

def Grid.painting (N : Latin.Square L₀ R₀ C) (i : I) :=
  N (G.pos.symm i).1 (G.pos.symm i).2

omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] in
@[simp] theorem Grid.paint_at (N : Latin.Square L₀ R₀ C) (x : L₀) (y : R₀) :
    G.painting N (G.pos (x,y)) = N x y := by simp [Grid.painting]

omit [DecidableEq I] [DecidableEq C] in
theorem Grid.legal (N : Latin.Square L₀ R₀ C) :
    Legal H (allNames V C) (fun _ => univ) univ (G.painting N) := by
  refine ⟨fun _ _ => mem_univ _,fun _ _ _ _ => mem_univ _,?_⟩
  intro i _ j _ hn he
  obtain ⟨⟨x,y⟩,rfl⟩ := G.pos.surjective i
  obtain ⟨⟨x',y'⟩,rfl⟩ := G.pos.surjective j
  rw [G.paint_at,G.paint_at]
  intro hh
  apply hn
  rcases G.touch he with hx|hy
  · change x = x' at hx
    subst x'
    rw [N.row_inj _ hh]
  · change y = y' at hy
    subst y'
    rw [N.col_inj y hh]

include G in
theorem Grid.extend (hc : nc = n) (hn : n = 2*m)
    (ht : Latin.threshold ≤ n) (hr : Latin.threshold*k ≤ n) :
    Extend H (fun _ => (univ : Finset C)) k := by
  intro S f W hf hs hw
  have h₁ : Fintype.card L₀ = n := (Bank.card _ _).trans (G.size _)
  have h₂ : Fintype.card R₀ = n := (Bank.card _ _).trans (G.size _)
  obtain ⟨hxy,hxz,hyz⟩ := G.light hs
  have hi : Latin.Input (G.triples S f) (G.avoid S W) k :=
    ⟨G.proper hf,G.thin hw,hxy,hxz,hyz⟩
  obtain ⟨N,hN⟩ := Latin.extension hi (h₁.trans hn) (h₂.trans h₁.symm)
    (hc.trans h₁.symm) (by rwa [h₁]) (by rwa [h₁])
  refine ⟨_,G.legal N,?_,?_⟩
  · intro i hi
    obtain ⟨⟨x,y⟩,rfl⟩ := G.pos.surjective i
    rw [G.paint_at]
    exact hN.2 _ _ _ ((G.here _ _ _).mpr ⟨hi,rfl⟩)
  · intro i hi
    obtain ⟨⟨x,y⟩,rfl⟩ := G.pos.surjective i
    rw [G.paint_at]
    by_contra hh
    exact hN.1 x y ⟨hi,hh⟩

end
end ListEFL.Layer
end LayerBipartite

section LayerFair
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
open Weave
variable {side : V → Bool} {e : Bool} {j r h : ℕ}
local notation "L₀" => Bank side true
local notation "R₀" => Bank side false
variable (G : Grid H side n)

section
omit [Fintype I] [Fintype C]
omit [DecidableEq I] in
theorem column_bank (hf : Legal H D W R f) (c : C) (side : V → Bool) (e : Bool) :
    (column (used H R f) c ∩ bank side e).card =
      ∑ i ∈ uses R f c, (H i ∩ bank side e).card := by
  let F (i : I) := H i ∩ bank side e
  have he : column (used H R f) c ∩ bank side e = (uses R f c).biUnion F := by
    ext v
    simp only [F,mem_inter,mem_column,mem_used,mem_biUnion,uses,mem_filter]
    exact ⟨fun ⟨⟨i,hi,hv,hc⟩,hh⟩ => ⟨i,⟨hi,hc⟩,hv,hh⟩,
      fun ⟨i,⟨hi,hc⟩,hv,hh⟩ => ⟨⟨i,hi,hv,hc⟩,hh⟩⟩
  have hd : (↑(uses R f c) : Set I).PairwiseDisjoint F := by
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact disjoint_left.mpr fun v hv hv' => hf.proper _ hi _ hj hij
      ⟨v,mem_inter.mpr ⟨(mem_inter.mp hv).1,(mem_inter.mp hv').1⟩⟩ (hi'.trans hj'.symm)
  rw [he,card_biUnion hd]

omit [DecidableEq I] in
theorem fair_rest (hf : Legal H D W R f) (c : C) (hc : Fair side (column D c))
    (hd : Fair side (column (used H R f) c)) :
    Fair side (column (rest H D R f) c) := by
  have he : column (rest H D R f) c = column D c \ column (used H R f) c := by
    ext v
    simp [rest]
  rw [he]
  exact hc.remove hd (fun v hv => mem_column.mpr (used_sub H _ _ _ _ hf v (mem_column.mp hv)))

omit [DecidableEq I] in
theorem cross_fair (hf : Legal H D W R f) (c : C) (hc : Fair side (column D c))
    (hs : Spans H side) : Fair side (column (rest H D R f) c) := by
  apply fair_rest hf c hc
  intro e
  rw [column_bank hf,column_bank hf]
  exact sum_congr rfl fun i _ => hs.fair i e
end

include G in
omit [Fintype I] [DecidableEq I] in
theorem Grid.all_fair (c : C) : Fair side (column (allNames V C) c) := by
  have he : column (allNames V C) c = univ := by ext; simp [allNames]
  intro e
  rw [he,univ_inter,univ_inter,G.size,G.size]

include G in
omit [DecidableEq I] in
theorem Grid.near (hc : nc = n) :
    Near H (allNames V C) (fun _ => univ) (Fintype.card I) 0 0 := by
  refine ⟨G.span.pair,fun _ _ _ => card_le_univ _,?_,?_,?_,?_,?_⟩
  · intro x; rw [G.count,allNames,card_univ,hc]
  · intro c; exact ⟨(G.all_fair c).even,by simp [column,allNames]⟩
  · simp [allNames]
  · simp
  · simp

end
end ListEFL.Layer
end LayerFair

section LayerOpposite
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
open Weave
variable {side : V → Bool} {e : Bool} {j r h : ℕ}
local notation "L₀" => Bank side true
local notation "R₀" => Bank side false
variable (G : Grid H side n)
variable (hc : Fintype.card C = n) (hp : Physical H E D W u w)
    (hg : Legal H (allNames V C) (fun _ => univ) Eᶜ g)
    (hq : ∀ c, (uses Eᶜ g c).card ≤ a)
    (hd : ∀ c, Fair side (column D c))
local notation "U" => (fun _ : I => (univ : Finset C))
local notation "A" => rest H (allNames V C) Eᶜ g
local notation "P" => Weave.State.mk E (fun s => cond s D (A))
local notation "L" => fun s : Bool => cond s W (U)

include G hc hp in
theorem Grid.missing (x : V) : degree H Eᶜ x = (D x)ᶜ.card := by
  have h := degree_split H E x
  rw [G.count,hp.balance] at h
  rw [card_compl,hc]
  omega

include G hc hp in
theorem Grid.room (x : V) (f : Bool → C) (h : f true ∈ D x) :
    (Weave.possible H (L) (P) x f)ᶜ.card ≤ n+2*w := by
  let B := Eᶜ.filter (fun i => x ∈ H i) ∪
    E.filter (fun i => x ∈ H i ∧ f true ∉ W i)
  have hb : B.card ≤ 2*w := by
    have he := (card_union_le (Eᶜ.filter fun i => x ∈ H i)
      (E.filter fun i => x ∈ H i ∧ f true ∉ W i)).trans
        (Nat.add_le_add ((G.missing hc hp x).le.trans (hp.vertex x)) (hp.incidence x _ h))
    exact he.trans (by omega)
  let Z := B.biUnion fun i => (H i).erase x
  have hz : Z.card ≤ B.card := by
    refine card_biUnion_le.trans ?_
    have he := sum_le_sum (s := B) (fun i hi => show ((H i).erase x).card ≤ 1 by
      have hx : x ∈ H i := (mem_union.mp hi).elim
        (fun hh => (mem_filter.mp hh).2) (fun hh => (mem_filter.mp hh).2.1)
      rw [card_erase_of_mem hx,G.span.pair])
    simpa using he
  refine le_trans (card_le_card ?_) ((card_union_le (bank side (side x)) Z).trans (by rw [G.size];omega))
  intro y hy
  by_cases he : side y = side x
  · exact mem_union_left _ (mem_bank.mpr he)
  obtain ⟨i,hi⟩ := G.full (Ne.symm he)
  have hi' : x ∈ H i := by simp [hi]
  have hi'' : y ∈ H i := by simp [hi]
  refine mem_union_right _ (mem_biUnion.mpr ⟨i,?_,mem_erase.mpr ⟨fun h => he (congrArg _ h),hi''⟩⟩)
  by_cases hu : i ∈ E
  · refine mem_union_right _ (mem_filter.mpr ⟨hu,hi',?_⟩)
    intro hw
    apply mem_compl.mp hy
    refine mem_filter.mpr ⟨mem_univ _,i,hu,hi,?_⟩
    intro s
    cases s <;> simp [hw]
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr hu,hi'⟩)

include G hc hp hg in
theorem Grid.left_over (x : V) : ((A) x).card = (D x).card := by
  rw [rest,card_sdiff_of_subset (used_sub H _ _ _ _ hg x),
    used_degree H _ _ _ _ hg,G.missing hc hp,allNames,card_univ,card_compl]
  have := card_le_univ (D x)
  omega

include G hg in
theorem Grid.support (c : C) : (column (A) c).card + 2*(uses Eᶜ g c).card = nv := by
  have hc : column (allNames V C) c = univ := by ext; simp [allNames]
  rw [column_split H _ _ _ _ G.span.pair hg,hc,card_univ]

include G hc hp hg hd in
theorem Grid.ready : Twin H (L) (P) side n (2*w) := by
  have ht (s : Bool) (c : C) : Fair side (column ((P).D s) c) := by
    cases s
    · exact cross_fair hg c (G.all_fair c) G.span
    · exact hd c
  refine ⟨⟨fun x => (G.left_over hc hp hg x).symm,fun s c => (ht s c).even,?_⟩,G.size,G.span,ht⟩
  intro x f h
  exact (G.room (g := g) hc hp x f (h true)).trans (Nat.le_add_right _ _)

end
end ListEFL.Layer
end LayerOpposite

section LayerCrossFill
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
open Weave
variable {side : V → Bool} {e : Bool} {j r h : ℕ}
local notation "L₀" => Bank side true
local notation "R₀" => Bank side false
variable (G : Grid H side n)
variable (hc : Fintype.card C = n) (hp : Physical H E D W u w)
    (hg : Legal H (allNames V C) (fun _ => univ) Eᶜ g)
    (hq : ∀ c, (uses Eᶜ g c).card ≤ a)
    (hd : ∀ c, Fair side (column D c))
local notation "U" => (fun _ : I => (univ : Finset C))
local notation "A" => rest H (allNames V C) Eᶜ g
local notation "P" => Weave.State.mk E (fun s => cond s D (A))
local notation "L" => fun s : Bool => cond s W (U)

include G hc hp hg hq hd in
theorem Grid.align (d : C) (hs : Weave.Size V (2*w) k) (ht : 12*k+2*(2*w) < n)
    (h₁ : 26*w ≤ k) (h₂ : 26*(u+2*a) ≤ k) (h₃ : nv*(26*w) ≤ k*k) :
    ∃ S p q, Aligned H E D W (U) g S p q k := by
  have hv (s : Bool) (x) : ((P).D s x)ᶜ.card ≤ w := by
    cases s
    · change ((A) x)ᶜ.card ≤ w
      have := hp.vertex x
      rwa [card_compl,G.left_over hc hp hg,← card_compl]
    · exact hp.vertex _
  have hcol (s : Bool) (c) : (column ((P).D s) c)ᶜ.card ≤ u+2*a := by
    cases s
    · change (column (A) c)ᶜ.card ≤ u+2*a
      have := hq c
      have := G.support hg c
      rw [card_compl]
      omega
    · exact (hp.col c).trans (Nat.le_add_right _ _)
  obtain ⟨S,p,q,hs',hr,ht,hh,hl,_,hq'⟩ :=
    (G.ready hc hp hg hd).agreement hs ht G.span.pair d hv hcol h₁ h₂ h₃
  exact ⟨S,p,q,hs',hr,ht,hh,hl,hq'⟩


variable (ha : Aligned H E D W (fun _ => univ) g S p q k)

include ha in
theorem Grid.residual (hs : Legal H (allNames V C) (U) univ f)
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

include G hc hp hg hq ha in
theorem Grid.fill (hw : w ≤ a) (hExt : Extend H (U) (a+k)) :
    ∃ f, Legal H D W E f := by
  have hd : Disjoint Eᶜ S := disjoint_left.mpr fun _ hi hj => mem_compl.mp hi (ha.sub hj)
  obtain ⟨v,hv,h₁,h₂⟩ := combine hg ha.aux hd
  have hs : Sparse H Eᶜ g a :=
    ⟨fun x => (G.missing hc hp _).le.trans ((hp.vertex x).trans hw),hq⟩
  obtain ⟨f,hl,he,hw'⟩ := hExt _ _ _ hv (together hs ha.bound h₁ h₂) (few hp (by omega))
  have hh := Grid.residual ha hl
    (fun i hi => (he i (mem_union_left _ hi)).trans (h₁ i hi))
    (fun i hi => (he i (mem_union_right _ hi)).trans (h₂ i hi)) hw'
  obtain ⟨g',hg',_⟩ := combine ha.real hh (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  exact ⟨g',by rwa [union_sdiff_of_subset ha.sub] at hg'⟩


end
end ListEFL.Layer
end LayerCrossFill

section LayerCrossComplete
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
open Weave
variable {side : V → Bool} {e : Bool} {j r h : ℕ}
local notation "L₀" => Bank side true
local notation "R₀" => Bank side false
variable (G : Grid H side n)
variable (hc : Fintype.card C = n) (hp : Physical H E D W u w)
    (hg : Legal H (allNames V C) (fun _ => univ) Eᶜ g)
    (hq : ∀ c, (uses Eᶜ g c).card ≤ a)
    (hd : ∀ c, Fair side (column D c))
local notation "U" => (fun _ : I => (univ : Finset C))
local notation "A" => rest H (allNames V C) Eᶜ g
local notation "P" => Weave.State.mk E (fun s => cond s D (A))
local notation "L" => fun s : Bool => cond s W (U)

include G hc hp in
theorem Grid.holes (ha : 0 < a) (hn : nv*w ≤ 2*(a*a)) (hr : 2*w+a < n) :
    ∃ g, Legal H (allNames V C) (fun _ => univ) Eᶜ g ∧ ∀ c, (uses Eᶜ g c).card ≤ a := by
  have hb (x) : degree H Eᶜ x ≤ w := (G.missing hc hp _).le.trans (hp.vertex x)
  have he := sum_le_sum (s := univ) (fun x _ => hb x)
  rw [remaining_size H Eᶜ G.span.pair,sum_const,smul_eq_mul,card_univ] at he
  exact quota H _ _ (G.near hc) Eᶜ hb ha (s := a) (by omega) (by omega)

def crossScale := 2000*(Latin.threshold+1)
def crossLimit := 4*crossScale*crossScale

include G hc hp hd in
theorem Grid.complete (hn : n = 2*m) (ht : crossLimit ≤ n)
    (hu : crossLimit*(u+2*w) ≤ n) : ∃ f, Legal H D W E f := by
  obtain ⟨a,ha,hw,hq,hr,hl,hh,h₁,h₂,h₃,hT,hT'⟩ :=
    scales (T := Latin.threshold) (d := crossScale) (w := 2*w) (u := u) rfl ht hu
  have hn' := G.order
  have he : nv*w = n*(2*w) := by rw [hn'];ring
  obtain ⟨g,hg,hg'⟩ := G.holes hc hp ha (by rwa [he]) (by omega)
  obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < nc by omega)
  have hs : Weave.Size V (2*w) (100*a) := ⟨hl,by omega⟩
  have hr' : nv*(26*w) = n*(26*(2*w)) := by rw [hn'];ring
  obtain ⟨S,p,q,hal⟩ := G.align hc hp hg hg' hd c hs (by omega)
    (by omega) h₂ (by rwa [hr'])
  exact G.fill hc hp hg hg' hal (by omega) (G.extend hc hn hT hT')

end
end ListEFL.Layer
end LayerCrossComplete
