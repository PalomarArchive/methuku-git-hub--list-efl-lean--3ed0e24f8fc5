module

public import ListEFL.Weaving
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section WeaveSides
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}
variable {side : V → Bool} {A B : Finset V} {e t : Bool} {u : ℕ}

def bank (side : V → Bool) (e : Bool) := univ.filter fun v => side v = e

def Fair (side : V → Bool) (A : Finset V) :=
  ∀ e, (A ∩ bank side e).card = (A ∩ bank side (!e)).card

def Spans (H : I → Finset V) (side : V → Bool) :=
  ∀ i, ∃ x y, H i = {x,y} ∧ side x ≠ side y

structure Twin (H : I → Finset V) (W : Bool → I → Finset C) (P : State I V C)
    (side : V → Bool) (u w : ℕ) : Prop where
  live : Live H W P (u+w)
  size : ∀ e, (bank side e).card = u
  spans : Spans H side
  fair : ∀ s a, Fair side (column (P.D s) a)

section
omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
omit [DecidableEq V] in
@[simp] theorem mem_bank : x ∈ bank side e ↔ side x = e := by simp [bank]

theorem split_size (side : V → Bool) (A : Finset V) (e : Bool) :
    (A ∩ bank side e).card + (A ∩ bank side (!e)).card = A.card := by
  have hh : A ∩ bank side e ∪ A ∩ bank side (!e) = A := by
    ext v
    simp only [mem_union,mem_inter,mem_bank,← and_or_left]
    cases e <;> cases side v <;> simp
  have hd : Disjoint (A ∩ bank side e) (A ∩ bank side (!e)) := by
    apply disjoint_left.mpr
    intro v hv hv'
    have he := (mem_bank.mp (mem_inter.mp hv).2).symm.trans (mem_bank.mp (mem_inter.mp hv').2)
    cases e <;> contradiction
  rw [← card_union_of_disjoint hd,hh]

theorem Fair.even (ha : Fair side A) : A.card % 2 = 0 := by
  have := split_size side A true
  have := ha true
  omega

theorem Fair.remove (ha : Fair side A) (hb : Fair side B) (hs : B ⊆ A) :
    Fair side (A \ B) := by
  have he (e) : ((A \ B) ∩ bank side e).card =
      (A ∩ bank side e).card - (B ∩ bank side e).card := by
    rw [← card_sdiff_of_subset (inter_subset_inter_right hs)]
    congr 1
    ext v
    simp only [mem_inter,mem_sdiff]
    tauto
  intro e
  rw [he,he,ha e,hb e]

theorem fair_pair (hd : side x ≠ side y) : Fair side {x,y} := by
  have hh (e) : (({x,y} : Finset V) ∩ bank side e).card = 1 := by
    by_cases hx : side x = e
    · have hy : side y ≠ e := fun h => hd (hx.trans h.symm)
      rw [show ({x,y} : Finset V) ∩ bank side e = {x} from by
        ext v; simp only [mem_inter,mem_insert,mem_singleton,mem_bank];grind,card_singleton]
    · have hy : side y = e := by cases e <;> cases hx' : side x <;> cases hy' : side y <;> grind
      rw [show ({x,y} : Finset V) ∩ bank side e = {y} from by
        ext v; simp only [mem_inter,mem_insert,mem_singleton,mem_bank];grind,card_singleton]
  intro e
  rw [hh,hh]

theorem Spans.fair (h : Spans H side) (i : I) : Fair side (H i) := by
  obtain ⟨x,y,he,hd⟩ := h i
  rw [he]
  exact fair_pair hd

omit [Fintype V] in
theorem Spans.pair (h : Spans H side) (i : I) : (H i).card = 2 := by
  obtain ⟨x,y,he,hd⟩ := h i
  have hxy : x ≠ y := fun h => hd (congrArg _ h)
  simp [he,hxy]
end

end
end ListEFL.Weave
end WeaveSides

section WeaveTwin
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}
variable {side : V → Bool} {A B : Finset V} {e t : Bool} {u : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype V] [Fintype C] [DecidableEq C] in
theorem Spans.diff (h : Spans H side) (he : H i = {x,y}) : side x ≠ side y := by
  obtain ⟨p,q,he',hd⟩ := h i
  have hp : p ∈ ({x,y} : Finset V) := by rw [← he,he'];simp
  have hq : q ∈ ({x,y} : Finset V) := by rw [← he,he'];simp
  simp only [mem_insert,mem_singleton] at hp hq
  grind

omit [Fintype I] in
theorem Twin.step (h : Twin H W P side u w) (hi : Step H W P i f) :
    Twin H W (P.take H i f) side u w := by
  refine ⟨hi.live h.live,h.size,h.spans,?_⟩
  intro s a
  by_cases he : a = f s
  · have hs : H i ⊆ column (P.D s) a := fun v hv => mem_column.mpr (he ▸ hi.atEnd s v hv)
    have heq : column ((P.take H i f).D s) a = column (P.D s) a \ H i := by
      ext v
      by_cases hv : v ∈ H i <;> simp [State.take,hv,he]
    rw [heq]
    exact (h.fair s a).remove (h.spans.fair i) hs
  · have heq : column ((P.take H i f).D s) a = column (P.D s) a := by
      ext v
      by_cases hv : v ∈ H i <;> simp [State.take,hv,he]
    rw [heq]
    exact h.fair s a

omit [Fintype I] [DecidableEq I] in
theorem Twin.partner (h : Twin H W P side u w) (hu : Half P x s a) :
    ∃ y, y ≠ x ∧ ∃ q c, Request P y q a c ∧ (q = s ↔ side y ≠ side x) := by
  by_contra hn
  let S := column (P.D s) a
  let T := column (P.D (!s)) a
  let e := side x
  have hl : T ∩ bank side e ⊂ S ∩ bank side e := by
    constructor
    · intro y hy
      obtain ⟨ht,hb⟩ := mem_inter.mp hy
      have hyx : y ≠ x := by rintro rfl; exact hu.2 (mem_column.mp ht)
      refine mem_inter.mpr ⟨mem_column.mpr ?_,hb⟩
      by_contra he
      have hq : Half P y (!s) a := ⟨mem_column.mp ht,by simpa using he⟩
      obtain ⟨c,hc⟩ := h.live.request hq
      refine hn ⟨y,hyx,!s,c,hc,?_⟩
      simp [show side y = side x from mem_bank.mp hb]
    · intro hsub
      have h₀ : x ∈ S ∩ bank side e := mem_inter.mpr ⟨mem_column.mpr hu.1,mem_bank.mpr rfl⟩
      exact hu.2 (mem_column.mp (mem_inter.mp (hsub h₀)).1)
  have hr : S ∩ bank side (!e) ⊆ T ∩ bank side (!e) := by
    intro y hy
    obtain ⟨ht,hb⟩ := mem_inter.mp hy
    have hd : side y ≠ side x := by rw [mem_bank.mp hb];unfold e;cases side x <;> decide
    have hyx : y ≠ x := fun he => hd (congrArg _ he)
    refine mem_inter.mpr ⟨mem_column.mpr ?_,hb⟩
    by_contra he
    obtain ⟨c,hc⟩ := h.live.request (show Half P y s a from ⟨mem_column.mp ht,he⟩)
    exact hn ⟨y,hyx,s,c,hc,by simp [hd]⟩
  have ht := card_lt_card hl
  rw [h.fair (!s) a e,h.fair s a e] at ht
  exact ht.not_ge (card_le_card hr)

end
end ListEFL.Weave
end WeaveTwin

section WeaveOpposite
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}
variable {side : V → Bool} {A B : Finset V} {e t : Bool} {u : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem Twin.available (h : Twin H W P side u w) (hx : ∀ q, f q ∈ P.D q x) :
    (bank side (!(side x)) \ possible H W P x f).card ≤ w + (P.D true x)ᶜ.card := by
  have hsub : possible H W P x f ⊆ bank side (!(side x)) := by
    intro y hy
    obtain ⟨i,_,hi,_⟩ := (mem_filter.mp hy).2
    have := h.spans.diff hi
    rw [mem_bank]
    cases hx' : side x <;> cases hy' : side y <;> grind
  have he : u+u = nv := by
    have ht := split_size side univ true
    rwa [univ_inter,univ_inter,h.size,h.size,card_univ] at ht
  have hh := h.live.room x f hx
  rw [card_compl] at hh
  rw [card_sdiff_of_subset hsub,h.size]
  omega

omit [Fintype I] [DecidableEq I] in
theorem Twin.choose (hs : 12*k+2*w < u) (hl : 100 ≤ k) (h : Twin H W P side u w)
    (hr : Room P k) (hxy : side x = side y)
    (hx : ∀ q, f q ∈ P.D q x) (hy : ∀ q, g q ∈ P.D q y) (a b c : C) :
    ∃ z, load P z + 40 ≤ k ∧ Free P z a ∧ Free P z b ∧ Free P z c ∧
      z ∈ possible H W P x f ∧ z ∈ possible H W P y g := by
  let U := univ.filter fun v => k < load P v + 40
  let Z (d : C) := univ.filter fun v => ¬ Free P v d
  let X := bank side (!(side x)) \ possible H W P x f
  let Y := bank side (!(side y)) \ possible H W P y g
  have ht (d : C) : (Z d).card ≤ k+20 := (blocked P d).trans (hr.colour _)
  have hh := (card_union_le ((U ∪ Z a) ∪ Z b ∪ Z c) (X ∪ Y)).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans
        (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add (busy hl hr.total) (ht a))) (ht b))) (ht c)))
      ((card_union_le _ _).trans (Nat.add_le_add (h.available hx) (h.available hy))))
  have hz : (U ∪ Z a ∪ Z b ∪ Z c ∪ (X ∪ Y)).card < (bank side (!(side x))).card := by
    rw [h.size]
    have := (missing P true x).trans (hr.vertex _)
    have := (missing P true y).trans (hr.vertex _)
    omega
  obtain ⟨z,hz,hn⟩ := exists_mem_notMem_of_card_lt_card hz
  simp only [U,Z,X,Y,mem_union,mem_filter,mem_univ,true_and,mem_sdiff,← hxy,hz,not_or,not_not,
    not_lt] at hn
  exact ⟨z,hn.1.1.1.1,hn.1.1.1.2,hn.1.1.2,hn.1.2,hn.2⟩
end
end ListEFL.Weave
end WeaveOpposite

section WeavePaths
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}
variable {side : V → Bool} {A B : Finset V} {e t : Bool} {u : ℕ}

omit [Fintype I] in
theorem Twin.move (hs : Size V w k) (hn : 12*k+2*w < u)
    (h : Twin H W P side u w) (hr : Room P k)
    (hx : Request P x s a b) (hy : Request P y s a c) (hd : y ≠ x) :
    ∃ z Q, Reach H W P Q ∧ Twin H W Q side u w ∧ Change P Q x z a b 24 24 ∧
      load P z + 40 ≤ k ∧ Request Q z (!s) a b ∧ Request Q y s a c ∧ y ≠ z ∧ side x ≠ side z := by
  obtain ⟨z,hz,ha,hb,_,hz',_⟩ :=
    h.choose hn hs.low hr rfl (can_use hx) (can_use hx) a b b
  obtain ⟨i,he,ht,hc⟩ := fire hx (hx.block ha) hz' (ha _) (hb _)
    (fun _ => le_rfl) (fun _ => le_rfl)
  exact ⟨z,_,.step ht (.refl _),h.step ht,hc,hz,arrive P he ha hb hx.ne s,
    untouched he hd (hy.block ha) hy _,hy.block ha,h.spans.diff he⟩

omit [Fintype I] in
theorem Twin.join (hs : Size V w k) (hn : 12*k+2*w < u)
    (h : Twin H W P side u w) (hr : Room P k) (heq : side x = side y)
    (hx : Request P x s a b) (hy : Request P y (!s) a c) (hd : y ≠ x) :
    ∃ z Q R, Reach H W P R ∧ Twin H W R side u w ∧ Change P Q x z a b 24 24 ∧
      Change Q R y z a c 0 (if b = c then 0 else 24) ∧
      load P z + 40 ≤ k ∧ (b ≠ c → Request R z s b c) := by
  obtain ⟨z,hz,ha,hb,hc,hx',hy'⟩ := h.choose hn hs.low hr heq (can_use hx) (can_use hy) a b c
  obtain ⟨i,he,hi,hm⟩ := fire hx (hx.block ha) hx' (ha _) (hb _)
    (fun _ => le_rfl) (fun _ => le_rfl)
  have ht := untouched he hd (hy.block ha) hy (paint s a b)
  have hu := remains he hd (hy.block ha) hy' (paint s a b)
  have hw := arrive P he ha hb hx.ne s
  have hc' : c ∈ (P.take H i (paint s a b)).D (!(!s)) z := by
    simp [State.take,he,hy.ne.symm,hc _]
  have hbad : c ∈ (P.take H i (paint s a b)).D (!s) z → 24 ≤
      (if b = c then 0 else 24) := by
    intro hh
    split
    · rename_i heq
      subst c
      simp [State.take,he] at hh
    · exact le_rfl
  obtain ⟨j,he',hj,hm'⟩ := fire ht (hy.block ha) hu hw.left.1 hc'
    (k := 0) (fun hh => (hw.left.2 hh).elim) hbad
  exact ⟨z,_,_,.step hi (.step hj (.refl _)),(h.step hi).step hj,hm,hm',hz,
    fun hn => cross P he he' hb hc hx.ne hy.ne hn s⟩
end
end ListEFL.Weave
end WeavePaths

section WeaveBalanced
namespace ListEFL.Weave
open Finset Demands Parity Reserve
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : Bool → I → Finset C} {k m n w : ℕ}
    {x y z r : V} {a b c d : C} {s : Bool} {i : I}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C
variable {P Q R : State I V C} {f g : Bool → C}
variable {side : V → Bool} {A B : Finset V} {e t : Bool} {u : ℕ}

omit [Fintype I] in
theorem Twin.advance (hs : Size V w k) (hn : 12*k+2*w < u)
    (h : Twin H W P side u w)
    (hp : Marked P k) (ht : cost P ≤ k*k) (hh : ¬ Agreed P) :
    ∃ Q, Reach H W P Q ∧ Twin H W Q side u w ∧ Marked Q k ∧ cost Q < cost P := by
  obtain ⟨x,s,a,b,hx,hw⟩ := h.live.start hp hh
  obtain ⟨y,hd,q,c,hy,heq⟩ := h.partner hx.left
  have hl := leading hp.1 hw ht
  by_cases he : q = s
  · subst q
    obtain ⟨z,R,hr,hr',hc,hz,hrx,hry,hdy,hxz⟩ :=
      h.move hs hn (hl.room hs) hx hy hd
    have hyz : side z = side y := by
      have hxy : side y ≠ side x := heq.mp rfl
      cases hx : side x <;> cases hy : side y <;> cases hz' : side z <;> grind
    have hy' : Request R y (!(!s)) a c := by simpa using hry
    have hr₀ := hc.leading hz hp.1 hw ht
    obtain ⟨u,U,Q,hu,hq,h₁,h₂,h₃,h₄⟩ := hr'.join hs hn (hr₀.room hs) hyz hrx hy' hdy
    obtain ⟨hm,hd'⟩ := after_join h₁ h₂ hr₀ h₃ h₄
    exact ⟨Q,hr.trans hu,hq,hm,by have := hc.total;omega⟩
  · have he' : q = !s := by cases q <;> cases s <;> simp_all
    have hxy : side x = side y := (not_ne_iff.mp (mt heq.mpr he)).symm
    subst q
    obtain ⟨u,U,Q,hu,hq,h₁,h₂,h₃,h₄⟩ := h.join hs hn (hl.room hs) hxy hx hy hd
    obtain ⟨hm,hd'⟩ := after_join h₁ h₂ hl h₃ h₄
    exact ⟨Q,hu,hq,hm,by omega⟩

omit [Fintype I] in
theorem Twin.converge (hs : Size V w k) (hn : 12*k+2*w < u)
    (h : Twin H W P side u w)
    (hp : Marked P k) (ht : cost P ≤ k*k) :
    ∃ Q, Reach H W P Q ∧ Agreed Q ∧ (∀ x, load Q x ≤ k) ∧
      (∀ a, weight Q a ≤ k+12) ∧ cost Q ≤ cost P := by
  induction P using (measure (fun P : State I V C => cost P)).wf.induction with
  | h P ih =>
    by_cases hh : Agreed P
    · refine ⟨P,.refl _,hh,hp.1,?_,le_rfl⟩
      intro a
      rcases hp.2 with hw|⟨x,s,b,c,_,hw⟩
      · have := hw a;omega
      · have := hw a;split_ifs at this <;> omega
    · obtain ⟨R,hr,hr',hm,hc⟩ := h.advance hs hn hp ht hh
      obtain ⟨Q,hq,hq',hv,hw,ht'⟩ := ih R hc hr' hm (hc.le.trans ht)
      exact ⟨Q,hr.trans hq,hq',hv,hw,ht'.trans hc.le⟩

omit [Fintype I] in
theorem Twin.agreement (hs : Size V w k) (hn : 12*k+2*w < u)
    (h : Twin H W P side u w)
    (hh : ∀ i, (H i).card = 2) (d : C)
    (hv : ∀ s v, (P.D s v)ᶜ.card ≤ m)
    (hc : ∀ s a, (column (P.D s) a)ᶜ.card ≤ n)
    (h₁ : 26*m ≤ k) (h₂ : 26*n ≤ k) (h₃ : nv*(26*m) ≤ k*k) :
    ∃ (S : Finset I) (p q : I → C), S ⊆ P.keep ∧
      Legal H (P.D true) (W true) S p ∧ Legal H (P.D false) (W false) S q ∧
      rest H (P.D true) S p = rest H (P.D false) S q ∧
      (∀ x, degree H S x ≤ k) ∧
      (∀ a, (uses S p a).card ≤ k) ∧ (∀ a, (uses S q a).card ≤ k) := by
  obtain ⟨hm,ht⟩ := small hv hc h₁ h₂ h₃
  obtain ⟨Q,hr,he,hl,hw,_⟩ := h.converge hs hn hm ht
  have hk : 12 ≤ k := by have := hs.low;omega
  obtain ⟨p,hp,hep,hd,hp'⟩ := hr.extract_sparse true d hh hl hw hk
  obtain ⟨q,hq,heq,_,hq'⟩ := hr.extract_sparse false d hh hl hw hk
  exact ⟨_,p,q,sdiff_subset,hp,hq,hep.trans ((funext he).trans heq.symm),hd,hp',hq'⟩
end
end ListEFL.Weave
end WeaveBalanced

section RelabelSwap
namespace ListEFL.Relabel
open Finset
noncomputable section
open Classical
variable {X Y Z J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {s t r k d n : ℕ}
local notation "nx" => Fintype.card X

def hits (B : X → Finset X) (σ : Equiv.Perm X) := univ.filter fun i => σ i ∈ B i

def bad (B : X → Finset X) (k : ℕ) :=
  univ.filter fun σ : Equiv.Perm X => k ≤ (hits B σ).card

def switched (σ : Equiv.Perm X) (i z : X) := σ.trans (Equiv.swap (σ i) z)

theorem loss (B : X → Finset X) (σ : Equiv.Perm X) (i z : X) :
    (hits B σ).card ≤ (hits B (switched σ i z)).card + 2 := by
  have he : hits B σ ⊆ insert i (insert (σ.symm z) (hits B (switched σ i z))) := by
    intro j hj
    by_cases h : j = i
    · exact mem_insert.mpr (.inl h)
    by_cases h' : j = σ.symm z
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl h')))
    have hx : σ j ≠ z := fun e => h' ((σ.symm_apply_apply j).symm.trans (congrArg σ.symm e))
    have hu : switched σ i z j = σ j :=
      Equiv.swap_apply_of_ne_of_ne (fun hh => h (σ.injective hh)) hx
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr
      (mem_filter.mpr ⟨mem_univ _,hu.symm ▸ (mem_filter.mp hj).2⟩))))
  refine (card_le_card he).trans ((card_insert_le _ _).trans ?_)
  have := card_insert_le (σ.symm z) (hits B (switched σ i z))
  omega

def encode (u : (Σ _ : Equiv.Perm X, X) × X) : Equiv.Perm X × (Σ _ : X, X) :=
  (switched u.1.1 u.1.2 u.2,⟨u.1.2,u.1.1 u.1.2⟩)

def decode (u : Equiv.Perm X × (Σ _ : X, X)) : (Σ _ : Equiv.Perm X, X) × X :=
  (⟨u.1.trans (Equiv.swap u.2.2 (u.1 u.2.1)),u.2.1⟩,u.1 u.2.1)

omit [Fintype X] in
theorem recover : Function.LeftInverse (decode (X := X)) encode := by
  rintro ⟨⟨σ,i⟩,z⟩
  have he : (switched σ i z).trans (Equiv.swap (σ i) z) = σ := by
    ext x
    exact Equiv.swap_apply_self _ _ _
  have hz : switched σ i z i = z := Equiv.swap_apply_left _ _
  simp only [decode,encode,hz,he]

theorem switch_count (B : X → Finset X) (hb : ∀ i, (B i).card ≤ r) (k : ℕ) :
    (bad B (k+2)).card * (k+2) ≤ (bad B k).card * r := by
  let S := bad B (k+2)
  let T := bad B k
  let A := (S.sigma (hits B)) ×ˢ (univ : Finset X)
  let D := T ×ˢ (univ.sigma B)
  have h₁ : A.card ≤ D.card := by
    refine card_le_card_of_injOn encode ?_ recover.injective.injOn
    rintro ⟨⟨σ,i⟩,z⟩ h
    obtain ⟨hh,hi⟩ := mem_sigma.mp (mem_product.mp h).1
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_sigma.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩⟩
    have hm : k+2 ≤ (hits B σ).card := (mem_filter.mp hh).2
    change k ≤ (hits B (switched σ i z)).card
    have := loss B σ i z
    omega
  have h₂ := sum_le_sum (s := S) (fun σ h => show k+2 ≤ (hits B σ).card from (mem_filter.mp h).2)
  have h₃ := sum_le_sum (s := univ) (fun i _ => hb i)
  rw [sum_const,smul_eq_mul,← card_sigma] at h₂
  rw [← card_sigma,sum_const,smul_eq_mul,card_univ] at h₃
  by_cases hx : 0 < nx
  · rw [show A = _ from rfl,card_product,card_univ,show D = _ from rfl,card_product] at h₁
    refine Nat.le_of_mul_le_mul_right (((Nat.mul_le_mul_right _ h₂).trans h₁).trans ?_) hx
    rw [Nat.mul_assoc,Nat.mul_comm r]
    exact Nat.mul_le_mul_left _ h₃
  · have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hh
      have := (mem_filter.mp hh).2
      have := card_le_univ (hits B σ)
      omega
    rw [show bad B (k+2) = ∅ from he]
    simp

end
end ListEFL.Relabel
end RelabelSwap

section RelabelTail
namespace ListEFL.Relabel
open Finset
noncomputable section
open Classical
variable {X Y Z J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {s t r k d n : ℕ}
local notation "nx" => Fintype.card X

theorem tail (B : X → Finset X) (hb : ∀ i, (B i).card ≤ r) (d : ℕ) :
    (bad B (2*r+2*d)).card * 2^d ≤ Fintype.card (Equiv.Perm X) := by
  induction d with
  | zero => simpa using card_le_univ (bad B (2*r))
  | succ d ih =>
    have h := switch_count B hb (2*r+2*d)
    have hh : (bad B (2*r+2*d+2)).card * 2 ≤ (bad B (2*r+2*d)).card := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos r)
      rw [Nat.mul_assoc]
      refine le_trans (Nat.mul_le_mul_left _
        (show 2*(r+1) ≤ 2*r+2*d+2 by omega)) (h.trans ?_)
      exact Nat.mul_le_mul_left _ (Nat.le_succ r)
    rw [Nat.mul_succ 2 d,← Nat.add_assoc,pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hh).trans ih

theorem simultaneous (T : Finset J) (B : J → X → Finset X)
    (hb : ∀ j ∈ T, ∀ i, (B j i).card ≤ r) (hs : T.card < 2^d) :
    ∃ σ : Equiv.Perm X, ∀ j ∈ T, (hits (B j) σ).card < 2*r+2*d := by
  let U := T.biUnion fun j => bad (B j) (2*r+2*d)
  have h₁ := sum_le_sum (s := T) fun j hj => tail (B j) (hb j hj) d
  rw [← sum_mul,sum_const,smul_eq_mul] at h₁
  have h₂ : U.card * 2^d ≤ T.card * Fintype.card (Equiv.Perm X) :=
    (Nat.mul_le_mul_right _ card_biUnion_le).trans h₁
  have h₃ : U.card < (univ : Finset (Equiv.Perm X)).card := by
    rw [card_univ]
    by_contra! he
    have h₄ := Nat.mul_lt_mul_of_pos_right hs (Fintype.card_pos (α := Equiv.Perm X))
    rw [Nat.mul_comm (2^d)] at h₄
    exact (h₂.trans_lt h₄).not_ge (Nat.mul_le_mul_right _ he)
  obtain ⟨σ,_,hσ⟩ := exists_mem_notMem_of_card_lt_card h₃
  refine ⟨σ,fun j hj => ?_⟩
  by_contra! hn
  exact hσ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)

theorem exponential (hd : 10 ≤ d) : d^2 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

end
end ListEFL.Relabel
end RelabelTail

section LatinSquare
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z

structure Square (X Y Z : Type) where
  row : X → Y ≃ Z
  col : Y → X ≃ Z
  eqn : ∀ x y, row x y = col y x

instance : CoeFun (Square X Y Z) (fun _ => X → Y → Z) :=
  ⟨fun L x y => L.row x y⟩

variable (L : Square X Y Z)
omit [Fintype X] [Fintype Y] [Fintype Z]
section
theorem Square.row_apply (x : X) (y : Y) : L.row x y = L x y := rfl
theorem Square.col_apply (y : Y) (x : X) : L.col y x = L x y := (L.eqn x y).symm

theorem Square.row_inj (x : X) : Function.Injective (L x) := (L.row x).injective

theorem Square.col_inj (y : Y) : Function.Injective (fun x => L x y) := by
  intro a b he
  exact (L.col y).injective (by simpa only [L.col_apply] using he)

def Square.rx (y : Y) (z : Z) := (L.col y).symm z
def Square.cy (x : X) (z : Z) := (L.row x).symm z

@[simp] theorem Square.rx_val (y : Y) (z : Z) : L (L.rx y z) y = z := by
  rw [← L.col_apply]
  exact (L.col y).apply_symm_apply _
@[simp] theorem Square.cy_val (x : X) (z : Z) : L x (L.cy x z) = z :=
  (L.row x).apply_symm_apply z
@[simp] theorem Square.val_rx (x : X) (y : Y) : L.rx y (L x y) = x :=
  L.col_inj y (L.rx_val _ _)
@[simp] theorem Square.val_cy (x : X) (y : Y) : L.cy x (L x y) = y :=
  L.row_inj x (L.cy_val _ _)

def Square.trace (z : Z) : X ≃ Y where
  toFun x := L.cy x z
  invFun y := L.rx y z
  left_inv x := by
    apply L.col_inj (L.cy x z)
    simp
  right_inv y := by
    apply L.row_inj (L.rx y z)
    simp

theorem Square.trace_val (x : X) (z : Z) : L x (L.trace z x) = z := L.cy_val x z

def Square.flip : Square Y X Z :=
  ⟨L.col,L.row,fun y x => (L.eqn x y).symm⟩

@[simp] theorem Square.flip_apply (x : X) (y : Y) : L.flip y x = L x y := L.col_apply y x

def Square.rename (ρ : Equiv.Perm X) (γ : Equiv.Perm Y) (π : Equiv.Perm Z) :
    Square X Y Z where
  row x := (γ.symm.trans (L.row (ρ.symm x))).trans π
  col y := (ρ.symm.trans (L.col (γ.symm y))).trans π
  eqn x y := congrArg π (L.eqn (ρ.symm x) (γ.symm y))

@[simp] theorem Square.rename_val (ρ : Equiv.Perm X) (γ : Equiv.Perm Y)
    (π : Equiv.Perm Z) (x : X) (y : Y) :
    L.rename ρ γ π (ρ x) (γ y) = π (L x y) := by
  change π (L (ρ.symm (ρ x)) (γ.symm (γ y))) = _
  simp
end

end
end ListEFL.Latin
end LatinSquare

section LatinSmall
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z

def count (P : X → Prop) := (univ.filter P).card
def Small (P : X → Prop) (m : ℕ) := count P ≤ m

theorem holds (P : X → Prop) (x : X) (hx : x ∈ univ.filter P) : P x :=
  (mem_filter.mp hx).2

variable {P Q : X → Prop} {R : Y → Prop}

theorem Small.weaken (h : Small P m) (h' : m ≤ k) : Small P k := Nat.le_trans h h'

theorem Small.mono (h : Small P m) (he : ∀ x, Q x → P x) : Small Q m := by
  refine le_trans (card_le_card ?_) (show count P ≤ m from h)
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,he x (mem_filter.mp hx).2⟩

theorem Small.add (h : Small P m) (h' : Small Q k) :
    Small (fun x => P x ∨ Q x) (m+k) := by
  refine le_trans (card_le_card ?_) ((card_union_le (univ.filter P) (univ.filter Q)).trans
    (Nat.add_le_add h h'))
  intro x hx
  simp only [mem_union,mem_filter,mem_univ,true_and]
  exact holds (fun x => P x ∨ Q x) x hx

theorem Small.pull (h : Small R m) (f : X → Y) (hf : Function.Injective f) :
    Small (fun x => R (f x)) m := by
  apply le_trans _ (show count R ≤ m from h)
  refine card_le_card_of_injOn f ?_ hf.injOn
  exact fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩

theorem Small.push (f : X ≃ Y) (h : Small (fun x => R (f x)) m) : Small R m :=
  (h.pull _ f.symm.injective).mono fun y hy => by simpa using hy

theorem singleton (x : X) : Small (fun y => y = x) 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm

theorem Small.out (h : Small P m) (hm : m < nx) : ∃ x, ¬ P x := by
  by_contra! hh
  have he : univ.filter P = univ := by ext;simp [hh]
  unfold Small count at h
  rw [he,card_univ] at h
  omega

theorem hit_bound {J : Type} [Fintype J] (A : J → Z → Z → Prop)
    (ha : ∀ j z, Small (A j z) r) (hj : Fintype.card J < 2^d) :
    ∃ π : Equiv.Perm Z, ∀ j, Small (fun z => A j z (π z)) (2*r+2*d) := by
  let B (j : J) (z : Z) := univ.filter (A j z)
  obtain ⟨π,hπ⟩ := Relabel.simultaneous (d := d) (r := r) univ B (fun j _ z => ha j z)
    (by rwa [card_univ])
  refine ⟨π,fun j => ?_⟩
  have he := hπ j (mem_univ _)
  unfold Small count
  simpa [Relabel.hits,B] using he.le

end
end ListEFL.Latin
end LatinSmall

section LatinTests
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z

structure Thin (A : X → Y → Z → Prop) (r : ℕ) : Prop where
  xy : ∀ x y, Small (A x y) r
  xz : ∀ x z, Small (fun y => A x y z) r
  yz : ∀ y z, Small (fun x => A x y z) r

structure Light (A : X → Y → Prop) (r : ℕ) : Prop where
  row : ∀ x, Small (A x) r
  col : ∀ y, Small (fun x => A x y) r

structure Lines (L : Square X Y Z) (P : X → Y → Prop) (k : ℕ) : Prop
    extends Light P k where
  trace : ∀ z, Small (fun x => P x (L.cy x z)) k

def mark (A : X → Y → Z → Prop) (B : X → Y → Prop)
    (F : X → Z → Prop) (G : Y → Z → Prop) (x : X) (y : Y) (z : Z) :=
  A x y z ∨ B x y ∨ F x z ∨ G y z

structure Prepared (L : Square X Y Z) (A : X → Y → Z → Prop)
    (B : X → Y → Prop) (F : X → Z → Prop) (G : Y → Z → Prop) (k : ℕ) : Prop where
  affected : Lines L (fun x y => mark A B F G x y (L x y)) k
  opposite : ∀ z y, Small (fun x => A x (L.cy x z) (L x y)) k

variable (L : Square X Y Z) {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}

theorem columns (ha : Thin A r) (hb : Light B r) (hd : nz*nz < 2^d) :
    ∃ γ : Equiv.Perm Y, ∀ z z', Small (fun x =>
      A x (γ (L.cy x z)) z' ∨ B x (γ (L.cy x z))) (2*(r+r)+2*d) := by
  let T (p : Z × Z) (y y' : Y) := A (L.rx y p.1) y' p.2 ∨ B (L.rx y p.1) y'
  obtain ⟨γ,hγ⟩ := hit_bound T
    (fun p y => (ha.xz _ _).add (hb.row _)) (d := d) (by rwa [Fintype.card_prod])
  refine ⟨γ,fun z z' => ?_⟩
  have hh := (hγ (z,z')).pull (L.trace z) (L.trace z).injective
  refine hh.mono ?_
  intro x hx
  change A ((L.trace z).symm (L.trace z x)) (γ (L.cy x z)) z' ∨
    B ((L.trace z).symm (L.trace z x)) (γ (L.cy x z))
  simpa only [Equiv.symm_apply_apply] using hx

def tests (L : Square X Y Z) (A : X → Y → Z → Prop)
    (F : X → Z → Prop) (G : Y → Z → Prop)
    (γ : Equiv.Perm Y) : X ⊕ Y ⊕ (Z × Y) → Z → Z → Prop
  | .inl x => fun z v => A x (γ (L.cy x z)) v ∨ F x v ∨ G (γ (L.cy x z)) v
  | .inr (.inl y) => fun z v => A (L.rx y z) (γ y) v ∨ F (L.rx y z) v ∨ G (γ y) v
  | .inr (.inr (s,y)) => fun z v => A (L.rx y z) (γ (L.cy (L.rx y z) s)) v

theorem symbols (γ : Equiv.Perm Y) (ha : Thin A r) (hf : Light F r) (hg : Light G r)
    (hd : nx+(ny+nz*ny) < 2^d) :
    ∃ π : Equiv.Perm Z,
      (∀ x, Small (fun y => A x (γ y) (π (L x y)) ∨ F x (π (L x y)) ∨
        G (γ y) (π (L x y))) (2*(r+(r+r))+2*d)) ∧
      (∀ y, Small (fun x => A x (γ y) (π (L x y)) ∨ F x (π (L x y)) ∨
        G (γ y) (π (L x y))) (2*(r+(r+r))+2*d)) ∧
      ∀ z y, Small (fun x => A x (γ (L.cy x z)) (π (L x y))) (2*(r+(r+r))+2*d) := by
  have ht (p : X ⊕ Y ⊕ (Z × Y)) z : Small (tests L A F G γ p z) (r+(r+r)) := by
    rcases p with x|y|⟨s,y⟩
    · exact (ha.xy x _).add ((hf.row x).add (hg.row _))
    · exact (ha.xy _ (γ y)).add ((hf.row _).add (hg.row _))
    · exact (ha.xy _ _).weaken (Nat.le_add_right _ _)
  obtain ⟨π,hπ⟩ := hit_bound _ ht (d := d) (by rwa [Fintype.card_sum,Fintype.card_sum,
    Fintype.card_prod])
  refine ⟨π,?_,?_,?_⟩
  · intro x
    have hh := (hπ (.inl x)).pull (L.row x) (L.row x).injective
    refine hh.mono ?_
    intro y hy
    change A x (γ (L.cy x (L x y))) (π (L x y)) ∨ F x (π (L x y)) ∨
      G (γ (L.cy x (L x y))) (π (L x y))
    rwa [L.val_cy]
  · intro y
    have hh := (hπ (.inr (.inl y))).pull (L.col y) (L.col y).injective
    exact hh.mono fun x hx => by simpa only [tests,L.col_apply,L.val_rx] using hx
  · intro z y
    have hh := (hπ (.inr (.inr (z,y)))).pull (L.col y) (L.col y).injective
    exact hh.mono fun x hx => by simpa only [tests,L.col_apply,L.val_rx] using hx

end
end ListEFL.Latin
end LatinTests

section LatinPrepare
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z
variable (L : Square X Y Z) {A : X → Y → Z → Prop} {B : X → Y → Prop}
    {F : X → Z → Prop} {G : Y → Z → Prop}

def Across (L : Square X Y Z) (A : X → Y → Z → Prop) (k : ℕ) :=
  ∀ z w, Small (fun x => A x (L.cy x w) z) k

theorem prepare (ha : Thin A r) (hb : Light B r) (hf : Light F r) (hg : Light G r)
    (hd : nz*nz < 2^d) (hd' : nx+(ny+nz*ny) < 2^d) :
    ∃ (γ : Equiv.Perm Y) (π : Equiv.Perm Z),
      Prepared L (fun x y z => A x (γ y) (π z)) (fun x y => B x (γ y))
        (fun x z => F x (π z)) (fun y z => G (γ y) (π z)) (7*r+2*d) ∧
      Across L (fun x y z => A x (γ y) (π z)) (7*r+2*d) := by
  obtain ⟨γ,hγ⟩ := columns L ha hb hd
  obtain ⟨π,hr,hc,ho⟩ := symbols L γ ha hf hg hd'
  refine ⟨γ,π,⟨⟨⟨?_,?_⟩,?_⟩,fun z y => (ho z y).weaken (by omega)⟩,?_⟩
  · intro x
    have he := (hr x).add ((hb.row x).pull γ γ.injective)
    refine (he.weaken (show 2*(r+(r+r))+2*d+r ≤ 7*r+2*d by omega)).mono ?_
    intro y hy
    unfold mark at hy
    exact hy.elim (fun h => .inl (.inl h)) (fun h => h.elim Or.inr (fun g => .inl (.inr g)))
  · intro y
    have he := (hc y).add (hb.col (γ y))
    refine (he.weaken (show 2*(r+(r+r))+2*d+r ≤ 7*r+2*d by omega)).mono ?_
    intro x hx
    unfold mark at hx
    exact hx.elim (fun h => .inl (.inl h)) (fun h => h.elim Or.inr (fun g => .inl (.inr g)))
  · intro z
    have he := (hγ z (π z)).add ((hf.col (π z)).add
      ((hg.col (π z)).pull (fun x => γ (L.cy x z)) (γ.injective.comp (L.trace z).injective)))
    refine (he.weaken (show 2*(r+r)+2*d+(r+r) ≤ 7*r+2*d by omega)).mono ?_
    intro x hx
    simp only [mark,L.cy_val] at hx
    exact hx.elim (fun h => .inl (.inl h)) (fun h => h.elim (fun g => .inl (.inr g)) Or.inr)
  · intro z w
    exact ((hγ w (π z)).mono (fun _ hi => Or.inl hi)).weaken (by omega)

theorem tests_fit (hk : 10 ≤ k) (hn : n ≤ k^2) :
    n+(n+n*n) < 2^(4*k) := by
  have hl := hn.trans (Relabel.exponential hk)
  have ht : 4 ≤ 2^k :=
    (show 4 ≤ k^2 by nlinarith).trans (Relabel.exponential hk)
  rw [show 4*k = k*2+k*2 by omega,pow_add,pow_mul]
  nlinarith only [Nat.mul_le_mul hl hl,hl,ht,show 4*(2^k)^2 ≤ (2^k)^2*(2^k)^2 by
    apply Nat.mul_le_mul_right; nlinarith]

theorem choose (ha : Thin A r) (hb : Light B r) (hf : Light F r) (hg : Light G r)
    (hk : 10 ≤ k) (hn : nz ≤ k^2) (h₁ : nx = nz) (h₂ : ny = nz) :
    ∃ (γ : Equiv.Perm Y) (π : Equiv.Perm Z),
      Prepared L (fun x y z => A x (γ y) (π z)) (fun x y => B x (γ y))
        (fun x z => F x (π z)) (fun y z => G (γ y) (π z)) (7*r+8*k) ∧
      Across L (fun x y z => A x (γ y) (π z)) (7*r+8*k) := by
  have hh := tests_fit hk hn
  rw [show 8*k = 2*(4*k) by omega]
  exact prepare L ha hb hf hg (by omega) (by rwa [h₁,h₂])

end
end ListEFL.Latin
end LatinPrepare

section LatinCyclic
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z

structure Pattern (L : Square X Y Z) (m : ℕ) where
  sideX : X → Bool
  sideY : Y → Bool
  sideZ : Z → Bool
  rows : ∀ b, count (fun x => sideX x = b) = m
  cols : ∀ b, count (fun y => sideY y = b) = m
  sym : ∀ b, count (fun z => sideZ z = b) = m
  shape : ∀ x y, sideZ (L x y) = (sideX x ^^ sideY y)
  swap : ∀ x u y v, sideX x ≠ sideX u → L x y = L u v → L x v = L u y
  bound : ∀ x y z, L x y ≠ z → Small (fun u => ∃ v, L x v = L u y ∧ L u v = z) 2

abbrev Point (n : ℕ) := Bool × Fin n

variable [NeZero n]

def paint (x y : Point n) : Point n :=
  (x.1 ^^ y.1, if x.1 then y.2 - x.2 else x.2 - y.2)

def findRow (y z : Point n) : Point n :=
  (z.1 ^^ y.1, if z.1 ^^ y.1 then y.2 - z.2 else z.2 + y.2)

def findCol (x z : Point n) : Point n :=
  (x.1 ^^ z.1, if x.1 then z.2 + x.2 else x.2 - z.2)

theorem find_row (x y : Point n) : findRow y (paint x y) = x := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  cases a <;> cases b <;> simp [paint,findRow]

theorem paint_row (y z : Point n) : paint (findRow y z) y = z := by
  rcases z with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  cases a <;> cases b <;> simp [paint,findRow]

theorem find_col (x y : Point n) : findCol x (paint x y) = y := by
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  cases a <;> cases b <;> simp [paint,findCol]

theorem paint_col (x z : Point n) : paint x (findCol x z) = z := by
  rcases x with ⟨a,i⟩
  rcases z with ⟨b,j⟩
  cases a <;> cases b <;> simp [paint,findCol]

def cyclic (n : ℕ) [NeZero n] : Square (Point n) (Point n) (Point n) where
  row x := ⟨paint x,findCol x,find_col x,paint_col x⟩
  col y := ⟨fun x => paint x y,findRow y,fun x => find_row x y,paint_row y⟩
  eqn _ _ := rfl

theorem exchange (x u y v : Point n) (h : x.1 ≠ u.1) (he : paint x y = paint u v) :
    paint x v = paint u y := by
  rcases x with ⟨a,i⟩
  rcases u with ⟨b,j⟩
  rcases y with ⟨c,k⟩
  rcases v with ⟨d,l⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [paint] at *
  all_goals rw [sub_eq_sub_iff_add_eq_add] at he ⊢; grind

end
end ListEFL.Latin
end LatinCyclic

section LatinPattern
namespace ListEFL.Latin
open Finset
noncomputable section
open Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    {x x' : X} {y y' : Y} {z z' : Z} {n r k m d : ℕ}
local notation "nx" => Fintype.card X
local notation "ny" => Fintype.card Y
local notation "nz" => Fintype.card Z

variable [NeZero n]

theorem clash (x y z u : Point n) (hne : paint x y ≠ z)
    (h : ∃ v, paint x v = paint u y ∧ paint u v = z) :
    u.1 = x.1 ∧ u.2+u.2 = x.2+y.2+(if x.1 then -z.2 else z.2) := by
  obtain ⟨v,he,rfl⟩ := h
  have hs : u.1 = x.1 := by
    by_contra hh
    exact hne (exchange x u v y (Ne.symm hh) he)
  refine ⟨hs,?_⟩
  have ht := congrArg Prod.snd he
  simp only [paint,hs] at ht ⊢
  cases h' : x.1 <;> simp only [h',ite_true,ite_false,Bool.false_eq_true] at ht ⊢
  · rw [sub_eq_sub_iff_add_eq_add] at ht
    rw [ht]
    abel
  · rw [sub_eq_sub_iff_add_eq_add] at ht
    rw [add_comm x.2,← ht]
    abel

omit [NeZero n] in
theorem twice_val (i : Fin n) : (i+i).val =
    if i.val+i.val < n then i.val+i.val else i.val+i.val-n := by
  rw [Fin.val_add]
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]

theorem at_most_two (x y z : Point n) (hne : paint x y ≠ z) :
    Small (fun u => ∃ v, paint x v = paint u y ∧ paint u v = z) 2 := by
  let f (u : Point n) := decide (u.2.val+u.2.val < n)
  refine le_trans (card_le_card_of_injOn f (t := (univ : Finset Bool))
    (fun _ _ => mem_univ _) ?_) (by simp)
  intro u hu w hw hh
  obtain ⟨hs,he⟩ := clash x y z u hne (holds _ u hu)
  obtain ⟨ht,hg⟩ := clash x y z w hne (holds _ w hw)
  refine Prod.ext (hs.trans ht.symm) (Fin.ext ?_)
  have h₁ := congrArg Fin.val (he.trans hg.symm)
  rw [twice_val,twice_val] at h₁
  simp only [f,decide_eq_decide] at hh
  split_ifs at h₁ <;> omega

omit [NeZero n] in
theorem half_size (b : Bool) : count (fun x : Point n => x.1 = b) = n := by
  let f (i : Fin n) := ((b,i) : Point n)
  have ht : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have he (P : Point n → Prop) (h : ∀ x, P x ↔ x.1 = b) :
      count P = n := by
    have hh : univ.filter P = univ.image f := by
      ext ⟨a,i⟩
      simp [h,f,eq_comm]
    rw [count,hh,card_image_of_injective _ ht,card_univ,Fintype.card_fin]
  exact he _ (fun _ => Iff.rfl)

def standard (n : ℕ) [NeZero n] : Pattern (cyclic n) n :=
  ⟨Prod.fst,Prod.fst,Prod.fst,half_size,half_size,half_size,fun _ _ => rfl,exchange,at_most_two⟩

end
end ListEFL.Latin
end LatinPattern
