module

public import ListEFL.LatinPreparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section RelabelPairs
namespace ListEFL.Relabel
open Finset
noncomputable section
open Classical
variable {X Y Z J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {s t r k d n : ℕ}
local notation "nx" => Fintype.card X
variable (M : Equiv.Perm X) (B : X → Finset X)

def pairHits (σ : Equiv.Perm X) := univ.filter fun i => σ i ∈ B (σ (M i))

def pairBad (k : ℕ) := univ.filter fun σ : Equiv.Perm X => k ≤ (pairHits M B σ).card

omit [Fintype X] in
theorem keep (σ : Equiv.Perm X) (i z j : X) (h : j ≠ i) (h' : j ≠ σ.symm z) :
    switched σ i z j = σ j := by
  have hx : σ j ≠ z := fun e => h' ((σ.symm_apply_apply j).symm.trans (congrArg σ.symm e))
  exact Equiv.swap_apply_of_ne_of_ne (fun hh => h (σ.injective hh)) hx

theorem pair_loss (σ : Equiv.Perm X) (i z : X) :
    (pairHits M B σ).card ≤ (pairHits M B (switched σ i z)).card + 4 := by
  let E := ({i,σ.symm z,M.symm i,M.symm (σ.symm z)} : Finset X)
  have he : pairHits M B σ ⊆ pairHits M B (switched σ i z) ∪ E := by
    intro j hj
    by_cases h : j ∈ E
    · exact mem_union_right _ h
    simp only [E,mem_insert,mem_singleton,not_or] at h
    refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
    have h₁ : M j ≠ i := fun hh => h.2.2.1 (M.eq_symm_apply.mpr hh)
    have h₂ : M j ≠ σ.symm z := fun hh => h.2.2.2 (M.eq_symm_apply.mpr hh)
    rw [keep σ i z j h.1 h.2.1,keep σ i z _ h₁ h₂]
    exact (mem_filter.mp hj).2
  have h₃ : E.card ≤ 4 := by
    have := card_insert_le i {σ.symm z,M.symm i,M.symm (σ.symm z)}
    have := card_insert_le (σ.symm z) {M.symm i,M.symm (σ.symm z)}
    have := card_insert_le (M.symm i) {M.symm (σ.symm z)}
    rw [card_singleton] at this
    unfold E
    omega
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add_left h₃ _))

def possible (τ : Equiv.Perm X) (i : X) := insert (τ (M i)) (B (τ (M i)))

theorem encode_hit (hM : ∀ i, M i ≠ i) (σ : Equiv.Perm X) (i z : X) (hi : i ∈ pairHits M B σ) :
    σ i ∈ possible M B (switched σ i z) i := by
  by_cases h : M i = σ.symm z
  · have he : switched σ i z (M i) = σ i := by
      rw [h,switched,Equiv.trans_apply,σ.apply_symm_apply,Equiv.swap_apply_right]
    exact mem_insert.mpr (.inl he.symm)
  · unfold possible
    rw [keep σ i z _ (hM i) h]
    exact mem_insert.mpr (.inr (mem_filter.mp hi).2)

end
end ListEFL.Relabel
end RelabelPairs

section RelabelPairCount
namespace ListEFL.Relabel
open Finset
noncomputable section
open Classical
variable {X Y Z J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {s t r k d n : ℕ}
local notation "nx" => Fintype.card X
variable (M : Equiv.Perm X) (B : X → Finset X)

def pairEnc (u : (Σ _ : Equiv.Perm X, X) × X) : Σ _ : Equiv.Perm X, (Σ _ : X, X) :=
  ⟨(encode u).1,(encode u).2⟩

omit [Fintype X] in
theorem pairEnc_inj : Function.Injective (pairEnc (X := X)) := by
  intro x y h
  exact recover.injective (congrArg (fun p => (p.fst,p.snd)) h)

theorem pair_count (hM : ∀ i, M i ≠ i) (hb : ∀ i, (B i).card ≤ r) (k : ℕ) :
    (pairBad M B (k+4)).card * (k+4) ≤ (pairBad M B k).card * (r+1) := by
  let S := pairBad M B (k+4)
  let T := pairBad M B k
  let A := (S.sigma (pairHits M B)) ×ˢ (univ : Finset X)
  let D := T.sigma fun τ => univ.sigma (possible M B τ)
  have h₁ : A.card ≤ D.card := by
    refine card_le_card_of_injOn pairEnc ?_ pairEnc_inj.injOn
    rintro ⟨⟨σ,i⟩,z⟩ h
    obtain ⟨hh,hi⟩ := mem_sigma.mp (mem_product.mp h).1
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      mem_sigma.mpr ⟨mem_univ _,encode_hit M B hM σ i z hi⟩⟩
    have hm : k+4 ≤ (pairHits M B σ).card := (mem_filter.mp hh).2
    change k ≤ (pairHits M B (switched σ i z)).card
    have := pair_loss M B σ i z
    omega
  have h₂ := sum_le_sum (s := S) (fun σ h => show k+4 ≤ (pairHits M B σ).card from
    (mem_filter.mp h).2)
  have h₃ : D.card ≤ T.card*(nx*(r+1)) := by
    unfold D
    rw [card_sigma,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro σ _
    rw [card_sigma,← card_univ,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (hb _) _)
  rw [sum_const,smul_eq_mul,← card_sigma] at h₂
  by_cases hx : 0 < nx
  · rw [show A = _ from rfl,card_product,card_univ] at h₁
    rw [Nat.mul_comm nx,← Nat.mul_assoc] at h₃
    exact Nat.le_of_mul_le_mul_right (((Nat.mul_le_mul_right _ h₂).trans h₁).trans h₃) hx
  · have he : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro σ hh
      have := (mem_filter.mp hh).2
      have := card_le_univ (pairHits M B σ)
      omega
    rw [show pairBad M B (k+4) = ∅ from he]
    simp

end
end ListEFL.Relabel
end RelabelPairCount

section RelabelPairTail
namespace ListEFL.Relabel
open Finset
noncomputable section
open Classical
variable {X Y Z J : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [DecidableEq Z] {s t r k d n : ℕ}
local notation "nx" => Fintype.card X
variable (M : Equiv.Perm X) (B : X → Finset X)

theorem pair_tail (hM : ∀ i, M i ≠ i) (hb : ∀ i, (B i).card ≤ r) (d : ℕ) :
    (pairBad M B (2*(r+1)+4*d)).card * 2^d ≤ Fintype.card (Equiv.Perm X) := by
  induction d with
  | zero => simpa using card_le_univ (pairBad M B (2*(r+1)))
  | succ d ih =>
    have h := pair_count M B hM hb (2*(r+1)+4*d)
    have hh : (pairBad M B (2*(r+1)+4*d+4)).card * 2 ≤ (pairBad M B (2*(r+1)+4*d)).card := by
      refine Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos (r+1))
      rw [Nat.mul_assoc]
      refine le_trans (Nat.mul_le_mul_left _
        (show 2*((r+1)+1) ≤ 2*(r+1)+4*d+4 by omega)) (h.trans ?_)
      exact Nat.mul_le_mul_left _ (Nat.le_succ (r+1))
    rw [Nat.mul_succ 4 d,← Nat.add_assoc,pow_succ',← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ hh).trans ih

theorem pair_all (T : Finset J) (p : J → Equiv.Perm X) (B : J → X → Finset X)
    (hM : ∀ j i, p j i ≠ i) (hb : ∀ j ∈ T, ∀ i, (B j i).card ≤ r) (hs : T.card < 2^d) :
    ∃ σ : Equiv.Perm X, ∀ j ∈ T, (pairHits (p j) (B j) σ).card < 2*(r+1)+4*d := by
  let U := T.biUnion fun j => pairBad (p j) (B j) (2*(r+1)+4*d)
  have h₁ := sum_le_sum (s := T) fun j hj => pair_tail (p j) (B j) (hM j) (hb j hj) d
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


end
end ListEFL.Relabel
end RelabelPairTail

section RoundRobin
namespace ListEFL.Round
open Finset
noncomputable section
open Classical
variable {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {m n k r d : ℕ} {x y z : X} {a b c : C}
local notation "nx" => Fintype.card X
local notation "nc" => Fintype.card C

structure Schedule (X C : Type) where
  mate : C → Equiv.Perm X
  flip : ∀ c x, mate c (mate c x) = x
  diff : ∀ c x, mate c x ≠ x
  sep : ∀ x, Function.Injective (fun c => mate c x)

variable [NeZero n]

def partner (a : Fin n) : Option (Fin n) → Option (Fin n)
  | none => some a
  | some x => if x = a then none else some (a+a-x)

omit [NeZero n] in
theorem twice (hn : n%2 = 1) (a b : Fin n) (he : a+a = b+b) : a = b := by
  have hh := congrArg Fin.val he
  rw [Latin.twice_val,Latin.twice_val] at hh
  apply Fin.ext
  split_ifs at hh <;> omega

theorem partner_inv (a : Fin n) : Function.Involutive (partner a) := by
  intro p
  cases p with
  | none => simp [partner]
  | some x =>
    by_cases h : x = a
    · simp [partner,h]
    have hh : a+a-x ≠ a := fun he => h (by
      have := sub_eq_iff_eq_add.mp he
      exact (add_left_cancel this).symm)
    simp [partner,h,hh]

theorem partner_ne (hn : n%2 = 1) (a : Fin n) (p : Option (Fin n)) : partner a p ≠ p := by
  cases p with
  | none => simp [partner]
  | some x =>
    simp only [partner]
    split
    · simp
    · rename_i h
      intro he
      exact h (twice hn a x (sub_eq_iff_eq_add.mp (Option.some.inj he))).symm

theorem partner_inj (hn : n%2 = 1) (p : Option (Fin n)) :
    Function.Injective (fun a => partner a p) := by
  intro a b he
  cases p with
  | none => exact Option.some.inj he
  | some x =>
    simp only [partner] at he
    split_ifs at he with h h'
    · exact h.symm.trans h'
    · exact twice hn a b (sub_left_inj.mp (Option.some.inj he))

def rotation (hn : n%2 = 1) : Schedule (Option (Fin n)) (Fin n) where
  mate a := ⟨partner a,partner a,partner_inv a,partner_inv a⟩
  flip a := partner_inv a
  diff := partner_ne hn
  sep := partner_inj hn

end
end ListEFL.Round
end RoundRobin

section RoundTransport
namespace ListEFL.Round
open Finset
noncomputable section
open Classical
variable {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {m n k r d : ℕ} {x y z : X} {a b c : C}
local notation "nx" => Fintype.card X
local notation "nc" => Fintype.card C

variable {Y Z : Type} (M : Schedule X C) (ρ : X ≃ Y) (γ : C ≃ Z)

def Schedule.rename : Schedule Y Z where
  mate c := (ρ.symm.trans (M.mate (γ.symm c))).trans ρ
  flip c x := by simp [M.flip]
  diff c x := by
    simp only [Equiv.trans_apply]
    intro he
    exact M.diff (γ.symm c) (ρ.symm x) (ρ.eq_symm_apply.mpr he)
  sep y := ρ.injective.comp ((M.sep (ρ.symm y)).comp γ.symm.injective)

omit [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C] in
theorem Schedule.renamed (c : C) (x : X) :
    (M.rename ρ γ).mate (γ c) (ρ x) = ρ (M.mate c x) := by
  simp [Schedule.rename]

omit [DecidableEq X] [DecidableEq C] in
theorem exist (hc : nx = nc+1) (hn : nx = 2*m) : Nonempty (Schedule X C) := by
  have ho : nc%2 = 1 := by omega
  have : NeZero (Fintype.card C) := ⟨by omega⟩
  let f : Option (Fin (Fintype.card C)) ≃ X := Fintype.equivOfCardEq (by simp [hc])
  exact ⟨(rotation ho).rename f (Fintype.equivFin C).symm⟩

include M in
omit [DecidableEq C] in
theorem Schedule.reach (hc : nx = nc+1) (hne : x ≠ y) : ∃ c, M.mate c x = y := by
  let f (c : C) := M.mate c x
  have he : (univ.image f) = univ.erase x := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨c,_,rfl⟩ := mem_image.mp hi
      exact mem_erase.mpr ⟨M.diff _ _,mem_univ _⟩
    · rw [card_image_of_injective _ (M.sep x),card_erase_of_mem (mem_univ _),card_univ,card_univ]
      omega
  obtain ⟨c,_,hh⟩ := mem_image.mp (show y ∈ univ.image f by rw [he];simp [hne.symm])
  exact ⟨c,hh⟩

end
end ListEFL.Round
end RoundTransport

section RoundTests
namespace ListEFL.Round
open Finset
noncomputable section
open Classical
variable {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {m n k r d : ℕ} {x y z : X} {a b c : C}
local notation "nx" => Fintype.card X
local notation "nc" => Fintype.card C
open Latin
variable (M : Schedule X C) {A : X → X → C → Prop} {B : X → X → Prop} {D : X → C → Prop}

structure Limits (A : X → X → C → Prop) (B : X → X → Prop) (D : X → C → Prop) (k : ℕ) : Prop where
  bans : ∀ x y, Small (A x y) k
  localBan : ∀ x c, Small (fun y => A y x c) k
  fixed : ∀ x, Small (fun y => B y x) k
  used : Light D k

def clash (A : X → X → C → Prop) (B : X → X → Prop) (D : X → C → Prop)
    (x y : X) (c : C) := (A y x c ∨ B y x) ∨ D x c ∨ D y c

def Good (A : X → X → C → Prop) (B : X → X → Prop) (D : X → C → Prop)
    (M : Schedule X C) (k : ℕ) :=
  (∀ x, Small (fun c => clash A B D x (M.mate c x) c) k) ∧
  (∀ c, Small (fun x => clash A B D x (M.mate c x) c) k)

theorem pairs_test {J : Type} [Fintype J]
    (p : J → Equiv.Perm X) (hM : ∀ j i, p j i ≠ i)
    (F : J → X → X → Prop) (hf : ∀ j y, Small (F j y) r)
    (hj : Fintype.card J < 2^d) :
    ∃ ρ : Equiv.Perm X, ∀ j, Small (fun x => F j (ρ (p j x)) (ρ x)) (2*(r+1)+4*d) := by
  let U (j : J) (x : X) := univ.filter (F j x)
  obtain ⟨ρ,hρ⟩ := Relabel.pair_all (d := d) (r := r) univ p U hM (fun j _ x => hf j x)
    (by rwa [card_univ])
  refine ⟨ρ,fun j => ?_⟩
  have he := hρ j (mem_univ _)
  unfold Latin.Small Latin.count
  simpa [Relabel.pairHits,U] using he.le

include M in
omit [DecidableEq C] in
theorem permute_vertices (h : Limits A B D k) (hn : nc*nc < 2^d) :
    ∃ N : Schedule X C, ∀ b c, Small (fun x => A (N.mate b x) x c ∨ B (N.mate b x) x)
      (2*(k+k+1)+4*d) := by
  let J (j : C × C) := M.mate j.1
  let F (j : C × C) (x y : X) := A y x j.2 ∨ B y x
  have hh (j : C × C) (x : X) : Small (F j x) (k+k) :=
    (h.localBan x j.2).add (h.fixed x)
  obtain ⟨ρ,hρ⟩ := pairs_test (d := d) J (fun j => M.diff j.1) F hh (by rwa [Fintype.card_prod])
  refine ⟨M.rename ρ (Equiv.refl C),fun b c => ?_⟩
  apply Small.push ρ
  have hx := (hρ (b,c)).pull (M.mate b) (M.mate b).injective
  simpa only [F,J,M.flip,Schedule.rename,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.refl_symm,
    Equiv.refl_apply] using hx

omit [DecidableEq X] [DecidableEq C] in
theorem permute_names (h : Limits A B D k) (hn : nx < 2^d) :
    ∃ π : Equiv.Perm C, ∀ x, Small (fun c => A (M.mate c x) x (π c) ∨ D (M.mate c x) (π c))
      (2*(k+k)+2*d) :=
  hit_bound (fun x c b => A (M.mate c x) x b ∨ D (M.mate c x) b)
    (fun _ _ => (h.bans _ _).add (h.used.row _)) hn

end
end ListEFL.Round
end RoundTests

section RoundChoice
namespace ListEFL.Round
open Finset
noncomputable section
open Classical
variable {X C : Type} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    {m n k r d : ℕ} {x y z : X} {a b c : C}
local notation "nx" => Fintype.card X
local notation "nc" => Fintype.card C
open Latin
variable (M : Schedule X C) {A : X → X → C → Prop} {B : X → X → Prop} {D : X → C → Prop}

omit [DecidableEq C] in
theorem arrange (h : Limits A B D k) (hc : nx = nc+1) (hn : nx = 2*m)
    (hd : 10 ≤ d) (hs : nx ≤ d^2) :
    ∃ M, Good A B D M (6*k+16*d+2) := by
  obtain ⟨M⟩ := exist hc hn
  have hh := Latin.tests_fit hd hs
  obtain ⟨N,hN⟩ := permute_vertices M h (d := 4*d)
    (by have := Nat.mul_le_mul (show nc ≤ nx by omega) (show nc ≤ nx by omega);omega)
  obtain ⟨π,hπ⟩ := permute_names N h (d := 4*d) (by omega)
  let T := N.rename (Equiv.refl X) π
  have he (x c) : T.mate (π c) x = N.mate c x :=
    N.renamed (Equiv.refl X) π c x
  refine ⟨T,?_,?_⟩
  · intro x
    apply Latin.Small.push π
    have h₁ := (h.fixed x).pull (fun c => N.mate c x) (N.sep x)
    have h₂ := (h.used.row x).pull π π.injective
    refine ((hπ x).add (h₁.add h₂)).weaken (by omega) |>.mono ?_
    intro c h'
    simp only [clash,he] at h'
    rcases h' with (h'|h')|h'|h'
    · exact .inl (.inl h')
    · exact .inr (.inl h')
    · exact .inr (.inr h')
    · exact .inl (.inr h')
  · intro c
    obtain ⟨b,rfl⟩ := π.surjective c
    have h₁ := h.used.col (π b)
    have h₂ := h₁.pull (N.mate b) (N.mate b).injective
    simp only [clash,he]
    exact ((hN b (π b)).add (h₁.add h₂)).weaken (by omega)

end
end ListEFL.Round
end RoundChoice
