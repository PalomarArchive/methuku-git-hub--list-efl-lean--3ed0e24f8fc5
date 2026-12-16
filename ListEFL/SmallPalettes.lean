module

public import ListEFL.PrivateColouring
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section Residual
/-! # From a common selection to a full list colouring -/
namespace ListEFL.Demands
open Finset Orientation Parity Reserve
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (W : I → Finset B) (P : V → Finset C) (L : I → Finset C)
  (e : B ↪ C) {t h a b l K E : ℕ}

omit [Fintype V] in
theorem degree_split (S : Finset I) (v : V) :
    degree H S v + degree H Sᶜ v = deg H v := by
  unfold degree deg
  simp_rw [card_filter]
  exact sum_add_sum_compl S _

omit [Fintype V] [Fintype B] [DecidableEq B] in
theorem remaining_degree (S : Finset I) (f : ∀ i, i ∉ S → B)
    (hf : ∀ i hi j hj, i ≠ j → (H i ∩ H j).Nonempty → f i hi ≠ f j hj)
    (hd : ∀ v c, c ∈ D v ↔ ∃ i, ∃ hi : i ∉ S, v ∈ H i ∧ f i hi = c) (v : V) :
    degree H S v + (D v).card = deg H v := by
  have he : degree H Sᶜ v = (D v).card := by
    let T := Sᶜ.filter fun i => v ∈ H i
    have hm (i) (hi : i ∈ T) : i ∉ S := mem_compl.mp (mem_filter.mp hi).1
    refine card_bij (s := T) (fun i hi => f i (hm i hi)) ?_ ?_ ?_
    · intro i hi
      exact (hd _ _).mpr ⟨i,hm i hi,(mem_filter.mp hi).2,rfl⟩
    · intro i hi j hj hij
      by_contra h
      exact hf i _ j _ h ⟨v,mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩⟩ hij
    · intro c hc
      obtain ⟨i,hi,hv,he⟩ := (hd _ _).mp hc
      exact ⟨i,mem_filter.mpr ⟨mem_compl.mpr hi,hv⟩,he⟩
  rw [← he,degree_split]

omit [Fintype I] [DecidableEq I] in
theorem remaining_size (S : Finset I)
    (hH : ∀ i, (H i).card = 2) :
    ∑ v, degree H S v = 2 * S.card := by
  have he := handshake (fun i : ↥S => H i.val) (fun i => hH _)
  simpa only [restricted_degree,Fintype.card_coe] using he

omit [DecidableEq I] in
theorem restrict_bounds (S : Finset I) (hP : Private.Bounds H P L t h a b l K) :
    Private.Bounds (fun i : ↥S => H i.val) P (fun i => L i.val) t h a b l K := by
  refine ⟨fun i => hP.pairs _,?_,hP.lower,hP.sizes,hP.owners,fun i => hP.row i.val,?_,
    fun i => hP.overlap i.val,hP.budget⟩
  · intro x y hxy
    rw [restricted_card S (fun i => x ∈ H i ∧ y ∈ H i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hP.copies x y hxy)
  · intro v c hc
    rw [restricted_card S (fun i => v ∈ H i ∧ c ∉ L i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hP.column v c hc)

/-- The output includes both a proper colouring and the original demand
equalities. A noncommon colour comes from the palette of one endpoint. -/
def Result : Prop :=
  ∃ f : I → C, (∀ i, f i ∈ L i) ∧
    (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
    (∀ v c, c ∈ D v ↔ ∃ i, v ∈ H i ∧ f i = e c) ∧
    ∀ i, (∃ c, f i = e c) ∨ ∃ v ∈ H i, f i ∈ P v

omit [Fintype B] [DecidableEq B] in
theorem finish (R : Finset I)
    (hP : Private.Bounds H P L t h a b l K)
    (hL : ∀ i, ∀ c ∈ W i, e c ∈ L i) (hdis : ∀ v c, e c ∉ P v)
    (hE : E ≤ K)
    (hb : ∀ v, deg H v ≤ (D v).card + 2 * (P v).card + E ∧
      (D v).card + 2 * (P v).card ≤ deg H v + E)
    (hs : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card))
    (hc : ∀ S : Finset I, R ⊆ S → ∀ X : Finset V, min X.card Xᶜ.card * (3*E) ≤ crossing H S X)
    (hsel : Partial H D W R) : Result H D P L e := by
  obtain ⟨S,hS,g,hg,hg',hd⟩ := hsel
  have hv := remaining_degree H D S g hg' hd
  have hl : Fintype.card ↥S ≤ ∑ v, (P v).card := by
    have he := sum_congr (s₁ := univ) rfl fun v _ => hv v
    rw [sum_add_distrib,remaining_size H S hP.pairs,handshake H hP.pairs] at he
    rw [sum_add_distrib,← mul_sum] at hs
    rw [Fintype.card_coe]
    omega
  have hbal (v) : degree H S v + 2*E ≤ 2 * (P v).card + 3*E ∧
      2 * (P v).card ≤ degree H S v + E := by
    have := hv v
    obtain ⟨h1,h2⟩ := hb v
    omega
  have hu : ∑ v, (P v).card ≤ Fintype.card ↥S + Fintype.card V * E := by
    have h' := sum_le_sum (s := univ) fun v _ => (hbal v).2
    rw [← mul_sum,sum_add_distrib,remaining_size H S hP.pairs,sum_const,
      Nat.nsmul_eq_mul,card_univ] at h'
    rw [Fintype.card_coe]
    omega
  have hp := (restrict_bounds H P L S hP).expand (d := 3*E) hE hl hu
    (fun v => by rw [restricted_degree]; have := hbal v; omega)
    (fun X => by rw [restricted_cut]; exact hc S hS X)
  let U (i : ↥S) := L i.val ∩ (H i.val).biUnion P
  have hp' : Private.Finished (fun i : ↥S => H i.val) P U := by
    obtain ⟨o,p,hh,hh'⟩ := hp
    refine ⟨o,p,fun i => ?_,hh'⟩
    obtain ⟨ho,hl',hp'',hd'⟩ := hh i
    exact ⟨ho,mem_inter.mpr ⟨hl',mem_biUnion.mpr ⟨o i,ho,hp''⟩⟩,hp'',hd'⟩
  have hm (i : ↥S) (c) : e c ∉ U i := by
    intro hc'
    obtain ⟨v,_,hv'⟩ := mem_biUnion.mp (mem_inter.mp hc').2
    exact hdis _ _ hv'
  obtain ⟨f,hf,hf',hkeep,hpriv⟩ := Private.extend H L S (fun i hi => e (g i hi))
    (fun i hi => hL _ _ (hg i hi))
    (fun i hi j hj hne hm' eq => hg' i hi j hj hne hm' (e.injective eq))
    (fun _ _ h' => h') (fun _ => inter_subset_left)
    (fun i _ _ _ => hm i _) hp'
  refine ⟨f,hf,hf',?_,?_⟩
  · intro v c
    constructor
    · intro h'
      obtain ⟨i,hi,hv',hc'⟩ := (hd _ _).mp h'
      exact ⟨i,hv',by rw [hkeep i hi,hc']⟩
    · rintro ⟨i,hv',hc'⟩
      by_cases hi : i ∈ S
      · obtain ⟨w,_,hw⟩ := hpriv ⟨i,hi⟩
        exact (hdis w c (hc' ▸ (show f i ∈ P w from hw))).elim
      · exact (hd _ _).mpr ⟨i,hi,hv',e.injective ((hkeep i hi).symm.trans hc')⟩
  · intro i
    by_cases hi : i ∈ S
    · exact .inr (hpriv ⟨i,hi⟩)
    · exact .inl ⟨g i hi,hkeep _ hi⟩

end ListEFL.Demands
end Residual

section Mixed
/-! # Finite reduction of the last graph in Lemma 10.2

No design theorem is asserted here. A dense colouring input for a prescribed
palette size suffices. The auxiliary grid size, parity quotas and error
bounds are explicit integer parameters.
-/
namespace ListEFL.Demands
open Finset Orientation Parity Reserve

variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (W : I → Finset B) (P : V → Finset C) (L : I → Finset C)
  (e : B ↪ C) {t h a b l K E r k N u w M j q : ℕ}

/-- An explicit finite form of the reduction in Lemma 10.2. Here B
indexes the common names, e embeds them into the original colour type,
k is the number of temporary names, and M bounds the omissions from them. -/
theorem mixed_of_dense (ha : Dense V t N u w)
    (hP : Private.Bounds H P L t h a b l K)
    (hL : ∀ i, ∀ c ∈ W i, e c ∈ L i) (hdis : ∀ v c, e c ∉ P v)
    (hn : Fintype.card B + k = N) (hm : 2 ≤ Fintype.card V) (hv : t * Fintype.card V ≤ N)
    (hE : E ≤ K) (hnear : ∀ v, N ≤ deg H v + E ∧ deg H v ≤ N ∧
        Fintype.card B ≤ (D v).card + E)
    (hb : ∀ v, deg H v ≤ (D v).card + 2 * (P v).card + E ∧
      (D v).card + 2 * (P v).card ≤ deg H v + E)
    (hs : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card))
    (he : ∀ c, (column D c).card % 2 = 0 ∧ Fintype.card V ≤ (column D c).card + u)
    (hw : ∀ i, Fintype.card B ≤ (W i).card + w)
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (hr : 0 < r) (hcut : 8*E ≤ (Fintype.card V / (r*r)) * t)
    (hres : 2 * r * (Fintype.card V / (r*r) + 1) * t + E ≤ M)
    (hM : 2*M ≤ E * Fintype.card V) (hk : k ≤ E * Fintype.card V)
    (hl : j + 2*M ≤ k) (hq : Fintype.card V * M ≤ 2*(j*q))
    (hu : 2*q+1 ≤ u) (hmw : M ≤ w) : Result H D P L e := by
  have hD (x) : t * Fintype.card V ≤ deg H x + E := hv.trans (hnear x).1
  obtain ⟨R,hR,hc⟩ := select H hP.pairs hP.copies hD hr
    (d := 3*E) (by omega)
  have hmissing (v) : degree H Rᶜ v + E ≤ (D v).card + k ∧
      (D v).card + k ≤ degree H Rᶜ v + M ∧ N ≤ degree H Rᶜ v + w := by
    have := degree_split H R v
    have hd := card_le_univ (D v)
    obtain ⟨h1,h2⟩ := hR v
    obtain ⟨h3,h4,h5⟩ := hnear v
    omega
  have hsel := select_common H D W R ha hP.pairs hP.copies hn he hw hx hm hM hk
    hmissing hl hq hu
  exact finish H D W P L e R hP hL hdis hE hb hs hc hsel

end ListEFL.Demands
end Mixed

section Scales
/-! # Choosing the integer parameters uniformly in the multiplicity -/
namespace ListEFL.Demands

variable {s r E m t u w k N : ℕ}

/-- The grid is chosen once. All estimates below keep t as a free
parameter. The factor 16 pays for rounding down the size of a cell. -/
theorem grid_scale (hr : 0 < r) (hm : 4*(r*r) ≤ m)
    (hE : 16*(r*r)*E ≤ t*m) :
    8*E ≤ (m / (r*r))*t ∧
      r * (2*r*(m/(r*r)+1)*t + E) ≤ 4*(t*m) := by
  have hp := Nat.mul_pos hr hr
  have h1 := Nat.mul_div_le m (r*r)
  have h2 := Nat.lt_mul_div_succ m hp
  have h3 : m ≤ 2*((r*r)*(m/(r*r))) := by
    rw [Nat.mul_succ] at h2
    omega
  have h4 : 2*((r*r)*(m/(r*r)+1)) ≤ 3*m := by
    rw [Nat.mul_succ]
    omega
  have h5 : r*E ≤ t*m := by
    have hr' := Nat.le_mul_of_pos_right r hr
    exact le_trans (Nat.mul_le_mul_right E (by omega : r ≤ 16*(r*r))) hE
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hp
    have h6 := Nat.mul_le_mul_left t h3
    linarith only [hE,h6]
  · have h7 := Nat.mul_le_mul_left t h4
    linarith only [h5,h7]

/-- Fix the reciprocal tolerance s before the order and multiplicity.
The same s bounds N/k and the reciprocal tolerances of the dense input. -/
theorem scales (hs : 0 < s) (hr : 64*s*s ≤ r)
    (hm : 4*(r*r) ≤ m) (hE : 16*(r*r)*E ≤ t*m)
    (hmin : 2*t ≤ E) (hN : t*m ≤ N) (hN' : N ≤ 2*t*m)
    (hk : k ≤ N) (hgap : N ≤ s*k)
    (hv : m ≤ s*u) (hu : 3 ≤ u) (hw : N ≤ s*w) :
    0 < r ∧ 8*E ≤ (m / (r*r))*t ∧
    ∃ M j q : ℕ, 2*r*(m/(r*r)+1)*t + E ≤ M ∧
      2*M ≤ E*m ∧ k ≤ E*m ∧ j + 2*M ≤ k ∧ m*M ≤ 2*(j*q) ∧ 2*q+1 ≤ u ∧ M ≤ w := by
  let M := 2*r*(m/(r*r)+1)*t + E
  let j := k - 2*M
  let q := (u-1)/2
  have hp : 0 < r := (show 0 < 64*s*s by positivity).trans_le hr
  obtain ⟨hcut,hR⟩ := grid_scale hp hm hE
  have h0 : 64*s*s*M ≤ 4*(t*m) := (Nat.mul_le_mul_right M hr).trans hR
  have h1 : 16*s*s*M ≤ t*m := by linarith only [h0]
  have h2 : 16*s*s*M ≤ N := h1.trans hN
  have h3 : 16*s*M ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ hs
    linarith only [h2,hgap]
  have h4 : M ≤ s*M := Nat.le_mul_of_pos_left M hs
  have h5 : M ≤ w := by
    apply Nat.le_of_mul_le_mul_left _ hs
    have h6 : s*M ≤ s*(s*M) := Nat.le_mul_of_pos_left _ hs
    linarith only [h6,h2,hw]
  have h6 : k ≤ E*m := hk.trans (hN'.trans (Nat.mul_le_mul_right _ hmin))
  have h7 : 4*s*M ≤ j := by unfold j; rw [Nat.mul_assoc] at h3 ⊢; omega
  have h8 : u ≤ 4*q := by unfold q; omega
  have h9 : m*M ≤ j*q := calc
    _ ≤ (s*(4*q))*M := Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ h8))
    _ = (4*s*M)*q := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h7
  rw [Nat.mul_assoc] at h3
  exact ⟨hp,hcut,M,j,q,le_rfl,by omega,h6,by unfold j; omega,by omega,by unfold q; omega,h5⟩

/-- Explicit choices for the last graph. The dense theorem and lower
bound on the private proportion determine s, then r can be 64*s*s.
The range of E is nonempty as soon as m reaches 32*r*r. -/
theorem uniform_scale (hs : 0 < s) (hr : 64*s*s ≤ r)
    (ht : 0 < t) (hE : 16*(r*r)*E ≤ t*m) (hmin : 2*t ≤ E)
    (hN : t*m ≤ N) (hN' : N ≤ 2*t*m) (hk : k ≤ N) (hgap : N ≤ s*k)
    (hv : m ≤ s*u) (hw : N ≤ s*w) :
    2 ≤ m ∧ 0 < r ∧ 8*E ≤ (m / (r*r))*t ∧
    ∃ M j q : ℕ, 2*r*(m/(r*r)+1)*t + E ≤ M ∧
      2*M ≤ E*m ∧ k ≤ E*m ∧ j + 2*M ≤ k ∧ m*M ≤ 2*(j*q) ∧ 2*q+1 ≤ u ∧ M ≤ w := by
  have hm : 32*(r*r) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ ht
    have := (Nat.mul_le_mul_left (16*(r*r)) hmin).trans hE
    linarith only [this]
  have hp : 0 < r := (show 0 < 64*s*s by positivity).trans_le hr
  have h1 := Nat.le_mul_of_pos_right r hp
  have h2 := Nat.le_mul_of_pos_right s hs
  have h3 : 3 ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ hs
    linarith only [h2,h1,hr,hm,hv]
  exact ⟨by omega,scales hs hr (by omega) hE hmin hN hN' hk hgap hv h3 hw⟩

open Finset Orientation Parity
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (W : I → Finset B) (P : V → Finset C) (L : I → Finset C)
  (e : B ↪ C) {h a b l K : ℕ}

/-- A quantitative reduction of Lemma 10.2 to the exact-palette
case of Theorem 8.2. The grid size depends only on s. -/
theorem mixed_uniform (ha : Dense V t N u w)
    (hP : Private.Bounds H P L t h a b l K)
    (hL : ∀ i, ∀ c ∈ W i, e c ∈ L i) (hdis : ∀ v c, e c ∉ P v)
    (hn : Fintype.card B + k = N) (ht : 0 < t)
    (hN : t * Fintype.card V ≤ N) (hN' : N ≤ 2*t*Fintype.card V)
    (hE : E ≤ K) (hnear : ∀ v, N ≤ deg H v + E ∧ deg H v ≤ N ∧
        Fintype.card B ≤ (D v).card + E)
    (hb : ∀ v, deg H v ≤ (D v).card + 2 * (P v).card + E ∧
      (D v).card + 2 * (P v).card ≤ deg H v + E)
    (hs : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card))
    (he : ∀ c, (column D c).card % 2 = 0 ∧ Fintype.card V ≤ (column D c).card + u)
    (hw : ∀ i, Fintype.card B ≤ (W i).card + w)
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (hpos : 0 < s) (hgap : N ≤ s*k) (hv : Fintype.card V ≤ s*u) (hw' : N ≤ s*w)
    (hmin : 2*t ≤ E) (hsmall : 16*((64*s*s)*(64*s*s))*E ≤ t*Fintype.card V) :
    Result H D P L e := by
  obtain ⟨hm,hr,hcut,M,j,q,hres,hM,hk,hl,hq,hu,hmw⟩ :=
    uniform_scale hpos le_rfl ht hsmall hmin hN hN' (by omega) hgap hv hw'
  exact mixed_of_dense H D W P L e ha hP hL hdis hn hm hN hE hnear hb hs he hw hx
    hr hcut hres hM hk hl hq hu hmw

end ListEFL.Demands
end Scales

section Switch
/-! # A two-edge switch for a dense perfect matching -/

namespace ListEFL.Pairing
open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem pair_even (he : Fintype.card X % 2 = 0) :
    ∃ f : X → X, Function.Involutive f ∧ ∀ x, f x ≠ x := by
  let n := Fintype.card X / 2
  let e : X ≃ (Fin n ⊕ Fin n) := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_fin]; unfold n; omega)
  let g := Equiv.sumComm (Fin n) (Fin n)
  have hg (x) : g (g x) = x := by cases x <;> rfl
  have hn (x) : g x ≠ x := by cases x <;> intro h <;> cases h
  refine ⟨fun x => e.symm (g (e x)),fun x => ?_,fun x h => hn (e x) ?_⟩
  · simp only [Equiv.apply_symm_apply,hg,Equiv.symm_apply_apply]
  · exact (Equiv.symm_apply_eq e).mp h

/-- Pair all the vertices. If a pair is forbidden, replace two pairs
by two allowed ones. A maximum solution must already allow every pair. -/
theorem dense (N : X → Finset X) (he : Fintype.card X % 2 = 0)
    (hloop : ∀ x, x ∉ N x) (hs : ∀ x y, x ∈ N y → y ∈ N x)
    (hd : ∀ x, Fintype.card X ≤ 2 * (N x).card) :
    ∃ f : X → X, Function.Involutive f ∧ ∀ x, f x ∈ N x := by
  classical
  let T := univ.filter fun p : X → X => Function.Involutive p ∧ ∀ x, p x ≠ x
  let good (p : X → X) := univ.filter fun x => p x ∈ N x
  obtain ⟨f,hf⟩ := pair_even (X := X) he
  obtain ⟨p,hp,hmax⟩ := exists_max_image T (fun p => (good p).card)
    ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩
  obtain ⟨inv,fix⟩ := (mem_filter.mp hp).2
  refine ⟨p,inv,fun x => ?_⟩
  by_contra bad
  let y := p x
  have hxy : x ≠ y := (fix x).symm
  have hy : p y = x := inv x
  have hpair : ¬ Disjoint (N x) ((N y).image p) := by
    intro hh
    have hsub : N x ∪ (N y).image p ⊆ univ.erase x := by
      intro z hz
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      rcases mem_union.mp hz with hz|hz
      · exact hloop _ hz
      · obtain ⟨u,hu,heq⟩ := mem_image.mp hz
        have hu' := inv.injective (heq.trans hy.symm)
        exact hloop _ (hu' ▸ hu)
    have h := card_le_card hsub
    rw [card_union_of_disjoint hh,card_image_of_injective _ inv.injective,
      card_erase_of_mem (mem_univ x),card_univ] at h
    have := hd x
    have := hd y
    have := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
    omega
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp hpair
  have hzy : z ≠ y := fun eq => bad (show y ∈ N x from eq ▸ hz)
  have hzx : z ≠ x := fun eq => hloop x (eq ▸ hz)
  have hw : p z ∈ N y := by
    obtain ⟨u,hu,heq⟩ := mem_image.mp hz'
    rwa [← heq,inv u]
  have hwy : p z ≠ y := fun eq => hloop y (eq ▸ hw)
  let s := Equiv.swap y z
  let q (u) := s (p (s u))
  have hq : Function.Involutive q := by
    intro u
    unfold q s
    rw [Equiv.swap_apply_self,inv _,Equiv.swap_apply_self]
  have hqT : q ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,hq,fun u h => fix (s u) (s.injective ?_)⟩
    exact (show s (p (s u)) = u from h).trans (Equiv.swap_apply_self y z u).symm
  have qx : q x = z := by
    unfold q s
    rw [Equiv.swap_apply_of_ne_of_ne hxy hzx.symm]
    exact Equiv.swap_apply_left y z
  have qy : q y = p z := by
    unfold q s
    rw [Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne hwy (fix z)]
  have qz : q z = x := qx ▸ hq x
  have qw : q (p z) = y := qy ▸ hq y
  have better (u) (hu : p u ∈ N u) : q u ∈ N u := by
    by_cases h : u = y
    · rw [h,qy]; exact hw
    by_cases h' : u = z
    · rw [h',qz]; exact hs _ _ hz
    by_cases hy' : p u = y
    · have he : u = x := inv.injective hy'
      rw [he,qx]; exact hz
    by_cases hz'' : p u = z
    · have he : u = p z := inv.injective (hz''.trans (inv z).symm)
      rw [he,qw]; exact hs _ _ hw
    unfold q s
    rw [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne hy' hz'']
    exact hu
  have sub : good p ⊆ good q := fun u hu => mem_filter.mpr
    ⟨mem_univ _,better u (mem_filter.mp hu).2⟩
  have eq := eq_of_subset_of_card_le sub (hmax _ hqT)
  have hx : x ∈ good q := mem_filter.mpr ⟨mem_univ _,by rw [qx]; exact hz⟩
  exact bad (mem_filter.mp (eq.symm ▸ hx : x ∈ good p)).2

end ListEFL.Pairing
end Switch

section DenseMatching
/-! # Perfect matchings on an even demand set with few unavailable neighbours -/
namespace ListEFL.Reserve
open Finset
variable {I V : Type} [Fintype V] [DecidableEq V] [DecidableEq I]
  (H : I → Finset V) (T : Finset I) (A : Finset V) {t D : ℕ}

omit [DecidableEq I] in
theorem missing_neighbours [Fintype I] (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    {x} (hd : t * Fintype.card V ≤ degree H T x + D) :
    t * (univ.filter fun y => mult H T x y = 0).card ≤ D := by
  let S := univ.filter fun y => mult H T x y = 0
  have h : (∑ y, (t - mult H T x y)) + degree H T x = t * Fintype.card V := by
    rw [← degree_sum H T hH,← sum_add_distrib]
    simp_rw [fun y => Nat.sub_add_cancel (cap H ht T x y),sum_const,card_univ,
      Nat.nsmul_eq_mul,Nat.mul_comm]
  have he : ∑ y ∈ S, (t - mult H T x y) = S.card * t :=
    sum_const_nat fun y hy => by rw [(mem_filter.mp hy).2,Nat.sub_zero]
  have hle := sum_le_sum_of_subset (f := fun y => t - mult H T x y) (subset_univ S)
  rw [he,Nat.mul_comm] at hle
  change t * S.card ≤ D
  omega

/-- A matching uses each vertex of A once and uses no other vertices.
T is the set of available labelled copies, with multiplicity at most t. -/
theorem perfect [Fintype I] (hH : ∀ i, (H i).card = 2) (ht0 : 0 < t)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hp : A.card % 2 = 0) (hd : ∀ x ∈ A, t * Fintype.card V ≤ degree H T x + D)
    (hsize : 2*D ≤ t*A.card) :
    ∃ M ⊆ T, ∀ v, degree H M v = if v ∈ A then 1 else 0 := by
  classical
  let N (x : ↥A) := univ.filter fun y : ↥A => mult H T x.val y.val ≠ 0
  have hs (x y : ↥A) : x ∈ N y → y ∈ N x := by simp [N,symm H T x.val y.val]
  have hloop (x : ↥A) : x ∉ N x := by simp [N,mult]
  have hN (x : ↥A) : Fintype.card ↥A ≤ 2 * (N x).card := by
    let F := univ.filter fun y => mult H T x.val y = 0
    have hsub : (univ \ N x).image Subtype.val ⊆ F := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      have he := (mem_sdiff.mp hz).2
      simpa [F,N] using he
    have hh := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_coe] at hh
    have hle : 2*F.card ≤ A.card := by
      apply Nat.le_of_mul_le_mul_left _ ht0
      rw [Nat.mul_left_comm]
      exact (Nat.mul_le_mul_left 2 (missing_neighbours H T hH ht (hd x.val x.property))).trans hsize
    rw [Fintype.card_coe]
    omega
  obtain ⟨f,hf,hf'⟩ := Pairing.dense N (by rwa [Fintype.card_coe]) hloop hs hN
  let edge (x : ↥A) : Finset V := {x.val,(f x).val}
  have exists_row (x : ↥A) : ∃ i ∈ T, H i = edge x := by
    have h := card_pos.mp (Nat.pos_of_ne_zero (mem_filter.mp (hf' x)).2)
    obtain ⟨i,hi⟩ := h
    obtain ⟨hi,hne,hx,hy⟩ := mem_filter.mp hi
    exact ⟨i,hi,(eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [hH,card_pair hne])).symm⟩
  let E := univ.image edge
  have hex (p : ↥E) : ∃ i ∈ T, H i = p.val := by
    obtain ⟨x,_,hx⟩ := mem_image.mp p.property
    rw [← hx]
    exact exists_row x
  choose g hg hg' using hex
  let M := univ.image g
  refine ⟨M,?_,fun v => ?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact hg x
  have hrow (i) (hi : i ∈ M.filter fun j => v ∈ H j) :
      ∃ p : ↥E, g p = i ∧ ∃ x : ↥A, x.val = v ∧ p.val = edge x := by
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    obtain ⟨p,_,rfl⟩ := mem_image.mp hi
    refine ⟨p,rfl,?_⟩
    obtain ⟨x,_,hx⟩ := mem_image.mp p.property
    rw [hg',← hx] at hv
    simp only [edge,mem_insert,mem_singleton] at hv
    rcases hv with h|h
    · exact ⟨x,h.symm,hx.symm⟩
    · refine ⟨f x,h.symm,?_⟩
      rw [← hx]
      unfold edge
      rw [hf x,pair_comm]
  have hu : degree H M v ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨p,rfl,x,hx,hp⟩ := hrow i hi
    obtain ⟨q,rfl,y,hy,hq⟩ := hrow j hj
    have he : x = y := Subtype.ext (hx.trans hy.symm)
    exact congrArg g (Subtype.ext (hp.trans ((congrArg edge he).trans hq.symm)))
  split
  next hv =>
    let x : ↥A := ⟨v,hv⟩
    let p : ↥E := ⟨edge x,mem_image_of_mem _ (mem_univ _)⟩
    have hh : v ∈ H (g p) := by rw [hg']; exact mem_insert_self _ _
    exact Nat.le_antisymm hu (card_pos.mpr ⟨g p,mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_univ _),hh⟩⟩)
  next hv =>
    apply card_eq_zero.mpr
    refine eq_empty_of_forall_notMem fun i hi => ?_
    obtain ⟨_,_,x,hx,_⟩ := hrow i hi
    exact hv (hx ▸ x.property)

end ListEFL.Reserve
end DenseMatching

section Pack
/-! # Packing the prescribed matchings when the common palette is small -/
namespace ListEFL.Demands
open Finset Orientation Reserve Parity
variable {I V B : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] (H : I → Finset V) (D : V → Finset B)
  (W : I → Finset B) (R : Finset I) {t E w p : ℕ}

omit [Fintype V] [Fintype I] [Fintype B] in
private theorem total_used {S : Finset B} (M : B → Finset I)
    (hM : ∀ c ∈ S, ∀ v, degree H (M c) v = if c ∈ D v then 1 else 0) (v : V) :
    degree H (S.biUnion M) v ≤ S.card := by
  unfold degree
  rw [filter_biUnion]
  refine card_biUnion_le.trans ?_
  have h (c) (hc : c ∈ S) : ((M c).filter fun i => v ∈ H i).card ≤ 1 := by
    change degree H (M c) v ≤ 1
    rw [hM c hc]; split <;> omega
  exact (sum_le_sum h).trans (by simp)

omit [Fintype V] [Fintype B] in
private theorem available (U : Finset I) (v : V) (c : B) :
    deg H v ≤ degree H ((univ.filter fun i => c ∈ W i) \ (R ∪ U)) v +
      degree H R v + degree H U v + (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card := by
  let T := (univ.filter fun i => c ∈ W i) \ (R ∪ U)
  let F (S : Finset I) := S.filter fun i => v ∈ H i
  let B' := univ.filter fun i => v ∈ H i ∧ c ∉ W i
  have hh : F univ ⊆ F T ∪ F R ∪ F U ∪ B' := by
    intro i hi
    have hv := (mem_filter.mp hi).2
    by_cases hc : c ∈ W i
    · by_cases h : i ∈ R ∪ U
      · rcases mem_union.mp h with h|h
        · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hv⟩)))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hv⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hc⟩,h⟩,hv⟩)))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv,hc⟩)
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))

private theorem pack (ht0 : 0 < t)
    (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hD : ∀ x, t * Fintype.card V ≤ deg H x + E)
    (hr : ∀ v, degree H R v ≤ p)
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (he : ∀ c, (column D c).card % 2 = 0 ∧
      2 * (E + p + Fintype.card B + w) ≤ t * (column D c).card)
    (S : Finset B) :
    ∃ M : B → Finset I,
      (∀ c ∈ S, ∀ i ∈ M c, i ∉ R ∧ c ∈ W i) ∧
      (∀ c ∈ S, ∀ v, degree H (M c) v = if c ∈ D v then 1 else 0) ∧
      ∀ c ∈ S, ∀ b ∈ S, ∀ i ∈ M c, i ∈ M b → c = b := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert c S hc ih =>
    obtain ⟨M,h1,h2,h3⟩ := ih
    let U := S.biUnion M
    let T := (univ.filter fun i => c ∈ W i) \ (R ∪ U)
    have hd (v) (hv : v ∈ column D c) :
        t * Fintype.card V ≤ degree H T v + (E + p + Fintype.card B + w) := by
      have hu : degree H U v ≤ Fintype.card B :=
        (total_used H D M h2 v).trans (card_le_univ S)
      have h' := hx v c (mem_column.mp hv)
      have h'' := available H W R U v c
      have := hD v
      have := hr v
      unfold T
      omega
    obtain ⟨A,hA,ha⟩ := perfect H T (column D c) hH ht0 ht (he c).1 hd (he c).2
    let F (b) := if b = c then A else M b
    have hm (b) (hb : b ∈ S) : F b = M b := ite_eq_right (ne_of_mem_of_not_mem hb hc)
    have hn (i) (hi : i ∈ A) : i ∉ R ∧ c ∈ W i ∧ i ∉ U := by
      obtain ⟨h,h'⟩ := mem_sdiff.mp (hA hi)
      exact ⟨fun hh => h' (mem_union_left _ hh),(mem_filter.mp h).2,fun hh => h' (mem_union_right _ hh)⟩
    have hFc : F c = A := ite_eq_left rfl
    refine ⟨F,?_,?_,?_⟩
    · intro b hb i hi
      rcases mem_insert.mp hb with rfl|hb
      · rw [hFc] at hi
        exact ⟨(hn i hi).1,(hn i hi).2.1⟩
      · rw [hm b hb] at hi
        exact h1 _ hb _ hi
    · intro b hb v
      rcases mem_insert.mp hb with rfl|hb
      · simp only [hFc,ha,mem_column]
      · rw [hm b hb,h2 _ hb]
    · intro x hx0 y hy0 i hi hj
      rcases mem_insert.mp hx0 with rfl|hx <;> rcases mem_insert.mp hy0 with rfl|hy
      · rfl
      · rw [hFc] at hi
        rw [hm _ hy] at hj
        exact ((hn i hi).2.2 (mem_biUnion.mpr ⟨_,hy,hj⟩)).elim
      · rw [hFc] at hj
        rw [hm _ hx] at hi
        exact ((hn i hj).2.2 (mem_biUnion.mpr ⟨_,hx,hi⟩)).elim
      · rw [hm _ hx] at hi
        rw [hm _ hy] at hj
        exact h3 _ hx _ hy _ hi hj

/-- Simultaneously realise the common supports without using the reserved
copies. This is unconditional and needs no bound on the number of
omissions on any single row. -/
theorem small_common (ht0 : 0 < t)
    (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hD : ∀ x, t * Fintype.card V ≤ deg H x + E)
    (hr : ∀ v, degree H R v ≤ p)
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (he : ∀ c, (column D c).card % 2 = 0 ∧
      2 * (E + p + Fintype.card B + w) ≤ t * (column D c).card) :
    Partial H D W R := by
  obtain ⟨M,h1,h2,h3⟩ := pack H D W R ht0 hH ht hD hr hx he univ
  let S := (univ.biUnion M)ᶜ
  have hmem (i) : i ∉ S ↔ ∃ c, i ∈ M c := by simp [S]
  have hsub : R ⊆ S := by
    intro i hi
    by_contra hn
    obtain ⟨c,hc⟩ := (hmem i).mp hn
    exact (h1 _ (mem_univ c) _ hc).1 hi
  have hchoice (i) (hi : i ∉ S) : ∃ c, i ∈ M c := (hmem i).mp hi
  choose f hf using hchoice
  refine ⟨S,hsub,f,fun i hi => (h1 _ (mem_univ _) _ (hf i hi)).2,?_,?_⟩
  · rintro i hi j hj hne ⟨v,hv⟩ heq
    have hbound : degree H (M (f i hi)) v ≤ 1 := by rw [h2 _ (mem_univ _)]; split <;> omega
    apply hne
    exact card_le_one.mp hbound _ (mem_filter.mpr ⟨hf i hi,(mem_inter.mp hv).1⟩)
      _ (mem_filter.mpr ⟨heq.symm ▸ hf j hj,(mem_inter.mp hv).2⟩)
  · intro v c
    have hdeg := h2 c (mem_univ _) v
    constructor
    · intro hc
      rw [ite_eq_left hc] at hdeg
      obtain ⟨i,hi⟩ := card_pos.mp (show 0 < degree H (M c) v by omega)
      obtain ⟨hi',hv⟩ := mem_filter.mp hi
      have hs := (hmem i).mpr ⟨c,hi'⟩
      exact ⟨i,hs,hv,h3 _ (mem_univ _) _ (mem_univ _) i (hf i hs) hi'⟩
    · rintro ⟨i,hi,hv,rfl⟩
      have hp : 0 < degree H (M (f i hi)) v :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hf i hi,hv⟩⟩
      rw [hdeg] at hp
      split at hp
      · assumption
      · omega

end ListEFL.Demands
end Pack

section SmallCommon
/-! # An unconditional mixed colouring theorem

When the number of common colours and the losses are small enough, we
construct all common matchings and deduce expansion on the remaining
rows directly from their degrees. No reserved rows are needed here.
-/
namespace ListEFL.Demands
open Finset Orientation Reserve Parity
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (W : I → Finset B) (P : V → Finset C) (L : I → Finset C)
  (e : B ↪ C) {t h a b l K E w : ℕ}

omit [DecidableEq I] in
theorem dense_cuts (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (S : Finset I) {d z : ℕ}
    (hd : ∀ x, t * Fintype.card V ≤ degree H S x + z)
    (hz : 2*d + 2*z ≤ t * Fintype.card V) (X : Finset V) :
    min X.card Xᶜ.card * d ≤ crossing H S X := by
  refine expansion H S hH ?_ X
  intro x y
  have h (v) : mult H S x v + mult H S y v ≤ t + min (mult H S x v) (mult H S y v) := by
    have h1 := cap H ht S x v
    have h2 := cap H ht S y v
    omega
  have he := sum_le_sum (s := univ) fun v _ => h v
  rw [sum_add_distrib,sum_add_distrib,degree_sum H S hH,degree_sum H S hH,
    sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm _ t] at he
  have hx := hd x
  have hy := hd y
  omega

/-- Simultaneously colour the common and private parts. The first term
in the common-size condition pays for the total deficit at a vertex.
The second accounts for previously chosen matchings and the last for
the missing entries of the present colour. -/
theorem mixed_small_common (ht0 : 0 < t)
    (hP : Private.Bounds H P L t h a b l K)
    (hL : ∀ i, ∀ c ∈ W i, e c ∈ L i) (hdis : ∀ v c, e c ∉ P v)
    (hE : E ≤ K) (hD : ∀ v, t * Fintype.card V ≤ deg H v + E)
    (hb : ∀ v, deg H v ≤ (D v).card + 2 * (P v).card + E ∧
      (D v).card + 2 * (P v).card ≤ deg H v + E)
    (hs : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card))
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (he : ∀ c, (column D c).card % 2 = 0 ∧
      2 * (E + Fintype.card B + w) ≤ t * (column D c).card)
    (hcut : 8 * E + 2 * Fintype.card B ≤ t * Fintype.card V) :
    Result H D P L e := by
  classical
  have h0 (v) : degree H ∅ v ≤ 0 := by simp [degree]
  obtain ⟨S,_,g,hg,hg',hd⟩ := small_common H D W ∅ ht0 hP.pairs hP.copies hD h0 hx
    (fun c => by simpa using he c)
  have hd' (v) : t * Fintype.card V ≤ degree H S v + (E + Fintype.card B) := by
    have := remaining_degree H D S g hg' hd v
    have hc := card_le_univ (D v)
    have hv := hD v
    omega
  have hc (T : Finset I) (hT : S ⊆ T) (X : Finset V) :
      min X.card Xᶜ.card * (3*E) ≤ crossing H T X :=
    (dense_cuts H hP.pairs hP.copies S hd' (d := 3*E) (by omega) X).trans
      (card_le_card (filter_subset_filter _ hT))
  exact finish H D W P L e S hP hL hdis hE hb hs hc ⟨S,Subset.refl _,g,hg,hg',hd⟩

end ListEFL.Demands
end SmallCommon
