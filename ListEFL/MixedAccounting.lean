module

public import ListEFL.DeficitRepair
import Mathlib.Tactic.Linarith

@[expose] public section

section Inactive
namespace ListEFL.Mass
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (Z : V → Finset B) (T : V → Finset C) (Q : Finset C)
  (p z a : V → ℕ) (M K : ℕ) {t N d k F b l h q m n : ℕ}

def credit (i : I) (u : V) := (Z u).filter fun x =>
  e x ∉ L i ∧ ∀ y ∈ H i, x ∈ Z y → u = y

def bonus (i : I) := ∑ u ∈ H i, (credit H L e Z i u).card

omit [DecidableEq I] in
theorem interchange (G : I → V → ℕ) :
    (∑ i, ∑ v ∈ H i, G i v) = ∑ v, ∑ i ∈ univ.filter (fun i => v ∈ H i), G i v := by
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset V))]
  exact sum_congr rfl (fun i _ => by rw [← sum_filter]; simp)

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem no_double (i : I) :
    bonus H L e Z i ≤ (Trim.template H P e i \ L i).card := by
  let G u := (credit H L e Z i u).image e
  have hd : Set.PairwiseDisjoint ↑(H i) G := by
    intro u hu v hv hne
    apply disjoint_left.mpr
    intro c hc hc'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    obtain ⟨y,hy,he⟩ := mem_image.mp hc'
    have := e.injective he
    subst y
    exact hne ((mem_filter.mp hx).2.2 v hv (mem_filter.mp hy).1)
  have hs : (H i).biUnion G ⊆ Trim.template H P e i \ L i := by
    intro c hc
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hc
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr ⟨x,mem_univ _,rfl⟩),(mem_filter.mp hx).2.1⟩
  have hh := card_le_card hs
  rw [card_biUnion hd] at hh
  simpa only [bonus,G,card_image_of_injective _ e.injective] using hh

omit [DecidableEq I] [Fintype C] [Fintype B] in
theorem credited (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (u : V) (x : B) (hx : x ∈ Z u) :
    deg H u ≤ (Immediate.listed H L u (e x)).card + t*(column Z x).card +
      ((univ.filter fun i => u ∈ H i).filter fun i => x ∈ credit H L e Z i u).card := by
  classical
  let S := (univ.filter fun i => u ∈ H i)
  have hsub : S ⊆ Immediate.listed H L u (e x) ∪ Immediate.fan H u (column Z x) ∪
      S.filter (fun i => x ∈ credit H L e Z i u) := by
    intro i hi
    have hu := (mem_filter.mp hi).2
    by_cases hl : e x ∈ L i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hu,hl⟩))
    by_cases hf : i ∈ Immediate.fan H u (column Z x)
    · exact mem_union_left _ (mem_union_right _ hf)
    refine mem_union_right _ (mem_filter.mpr ⟨hi,mem_filter.mpr ⟨hx,hl,?_⟩⟩)
    intro y hy hxy
    by_contra hn
    exact hf (mem_biUnion.mpr ⟨y,mem_column.mpr hxy,mem_filter.mpr ⟨mem_univ _,hn,hu,hy⟩⟩)
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right
    ((card_union_le _ _).trans (Nat.add_le_add_left (Immediate.fan_bound H ht u _) _)) _))

omit [DecidableEq I] [Fintype C] [Fintype B] in
theorem omissions (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hz : ∀ u, ∀ x ∈ Z u, N + 2*((Immediate.listed H L u (e x)).card +
      t*(column Z x).card) ≤ 2*deg H u) :
    N*(∑ u, (Z u).card) ≤ 2*∑ i, bonus H L e Z i := by
  unfold bonus
  rw [interchange,mul_sum,mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [sum_cards_by_columns (univ.filter fun i => u ∈ H i) (fun i => credit H L e Z i u) (Z u) (fun i _ => filter_subset _ _)]
  have hh := sum_le_sum (s := Z u) fun x hx => show N ≤ 2*
      ((univ.filter fun i => u ∈ H i).filter fun i => x ∈ credit H L e Z i u).card by
    have := credited H L e Z ht u x hx
    have := hz u x hx
    omega
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,← mul_sum] at hh
  exact hh

end ListEFL.Mass
end Inactive

section CappedMass
namespace ListEFL.Mass
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (Z : V → Finset B) (T : V → Finset C) (Q : Finset C)
  (p z a : V → ℕ) (M K : ℕ) {t N d k F b l h q m n : ℕ}

omit [Fintype I] [DecidableEq I] [Fintype C] in
/-- The reference private sizes are allowed on either side of the
target. We keep the two parts of each signed deviation separate. -/
theorem row_estimate (hp : ∀ i, (H i).card = 2) (hl : ∀ i, M ≤ (L i).card)
    (hd : ∀ u, Fintype.card B + 2*(P u).card + p u ≤ M + z u) (i : I) :
    (∑ u ∈ H i, p u) + 2*bonus H L e Z i ≤
    2*(Trim.outside H P L e i).card + ∑ u ∈ H i, z u := by
  have hb := no_double H P L e Z i
  have he : (L i).card + (Trim.template H P e i \ L i).card =
      (Trim.template H P e i).card + (Trim.outside H P L e i).card := by
    have h₁ := card_sdiff_add_card_inter (L i) (Trim.template H P e i)
    have h₂ := card_sdiff_add_card_inter (Trim.template H P e i) (L i)
    rw [inter_comm] at h₂
    change (L i).card + _ = _ + (L i \ Trim.template H P e i).card
    omega
  have ht : (Trim.template H P e i).card ≤ Fintype.card B + ∑ u ∈ H i, (P u).card :=
    (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans_eq card_univ) card_biUnion_le)
  have hh := sum_le_sum (s := H i) fun u _ => hd u
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,hp,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,← mul_sum] at hh
  have := hl i
  omega

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem capped (hp : ∀ i, (H i).card = 2) (hl : ∀ i, M ≤ (L i).card)
    (hd : ∀ u, Fintype.card B + 2*(P u).card + p u ≤ M + z u)
    (hk : ∀ u, p u + 2*(Z u).card ≤ K) (i : I) :
    (∑ u ∈ H i, p u) + 2*bonus H L e Z i ≤ 2*min K (W i).card +
    2*(Trim.outside H P L e i \ W i).card + ∑ u ∈ H i, z u := by
  have h₁ := row_estimate H P L e Z p z M hp hl hd i
  have h₂ := le_card_sdiff (W i) (Trim.outside H P L e i)
  have h₃ := sum_le_sum (s := H i) fun u _ => show
      p u + 2*(credit H L e Z i u).card ≤ K from
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (card_filter_le _ _)) _).trans (hk u)
  rw [sum_const,Nat.nsmul_eq_mul,hp,sum_add_distrib,← mul_sum] at h₃
  unfold bonus at *
  omega

omit [DecidableEq I] [Fintype C] in
theorem total (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hl : ∀ i, M ≤ (L i).card)
    (hd : ∀ u, Fintype.card B + 2*(P u).card + p u ≤ M + z u)
    (hk : ∀ u, p u + 2*(Z u).card ≤ K)
    (hz : ∀ u, ∀ x ∈ Z u, N + 2*((Immediate.listed H L u (e x)).card +
      t*(column Z x).card) ≤ 2*deg H u) :
    (∑ u, deg H u*p u) + N*(∑ u, (Z u).card) ≤ 2*(∑ i, min K (W i).card) +
    2*(∑ i, (Trim.outside H P L e i \ W i).card) + ∑ u, deg H u*z u := by
  have hh := sum_le_sum (s := univ) fun i _ => capped H P L e W Z p z M K hp hl hd hk i
  have he (g : V → ℕ) : (∑ i, ∑ u ∈ H i, g u) = ∑ u, deg H u*g u := by
    rw [interchange H (fun _ u => g u)]
    simp only [sum_const,Nat.nsmul_eq_mul,deg]
  simp only [sum_add_distrib,← mul_sum,he] at hh
  exact (Nat.add_le_add_left (omissions H L e Z ht hz) _).trans hh

end ListEFL.Mass
end CappedMass

section LostNames
namespace ListEFL.Mass
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (Z : V → Finset B) (T : V → Finset C) (Q : Finset C)
  (p z a : V → ℕ) (M K : ℕ) {t N d k F b l h q m n : ℕ}

def usable (i : I) := (W i \ Q) \ (H i).biUnion T

def retired := ∑ c ∈ Q, (univ.filter fun i => c ∈ W i).card

omit [Fintype C] [DecidableEq I] in
theorem by_colour : (∑ i, (W i ∩ Q).card) = retired W Q := by
  rw [sum_cards_by_columns _ _ Q (fun i _ => inter_subset_right)]
  refine sum_congr rfl fun c hc => ?_
  simp [hc]

omit [Fintype C] [DecidableEq I] in
theorem by_vertex (ha : ∀ u c, c ∉ Q → (Immediate.listed H W u c).card ≤ a u) :
    (∑ i, ∑ u ∈ H i, ((W i \ Q) ∩ T u).card) ≤ ∑ u, a u*(T u).card := by
  rw [interchange]
  refine sum_le_sum fun u _ => ?_
  apply sum_cards_le _ _ _ (fun _ _ => inter_subset_right)
  intro c hc
  by_cases h : c ∈ Q
  · simp [h]
  apply le_trans _ (ha u c h)
  exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (mem_filter.mp hi).1).2,
    (mem_sdiff.mp (mem_inter.mp (mem_filter.mp hi).2).1).1⟩

omit [DecidableEq I] [Fintype C] in
theorem lost (ha : ∀ u c, c ∉ Q → (Immediate.listed H W u c).card ≤ a u) :
    (∑ i, (W i \ usable H W T Q i).card) ≤ retired W Q + ∑ u, a u*(T u).card := by
  rw [← by_colour]
  apply le_trans _ (Nat.add_le_add_left (by_vertex H W T Q a ha) _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hs : W i \ usable H W T Q i ⊆ W i ∩ Q ∪
      (H i).biUnion (fun u => (W i \ Q) ∩ T u) := by
    intro c hc
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hc
    by_cases h : c ∈ Q
    · exact mem_union_left _ (mem_inter.mpr ⟨hw,h⟩)
    have he : c ∈ W i \ Q := mem_sdiff.mpr ⟨hw,h⟩
    have hu : c ∈ (H i).biUnion T := by_contra fun hh => hn (mem_sdiff.mpr ⟨he,hh⟩)
    obtain ⟨u,hu,hc⟩ := mem_biUnion.mp hu
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_inter.mpr ⟨he,hc⟩⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

omit [DecidableEq I] [Fintype V] [Fintype C] in
theorem local_bound (ha : ∀ u c, c ∉ Q → (Immediate.listed H W u c).card ≤ a u)
    (hf : ∀ u, 128*a u ≤ F) (u : V) (c : C) :
    128*(Immediate.listed H (usable H W T Q) u c).card ≤ F := by
  apply le_trans _ (hf u)
  apply Nat.mul_le_mul_left
  by_cases h : c ∈ Q
  · simp [Immediate.listed,usable,h]
  apply le_trans _ (ha u c h)
  exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1,
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hi).2.2).1).1⟩

omit [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq B] in
theorem remaining (hs : ∀ v, A v ⊆ P v)
    (hl : ∀ i, (L i \ Q) \ (H i).biUnion T ⊆ W i) (i : I) :
    usable H (Trim.outside H P L e) T Q i ⊆ Trim.outside H A W e i := by
  intro c hc
  obtain ⟨hc',ht⟩ := mem_sdiff.mp hc
  obtain ⟨hc'',hq⟩ := mem_sdiff.mp hc'
  obtain ⟨hL,ho⟩ := mem_sdiff.mp hc''
  refine mem_sdiff.mpr ⟨hl i (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hL,hq⟩,ht⟩),?_⟩
  intro hh
  apply ho
  rcases mem_union.mp hh with hx | hx
  · exact mem_union_left _ hx
  obtain ⟨u,hu,hx⟩ := mem_biUnion.mp hx
  exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hs u hx⟩)

end ListEFL.Mass
end LostNames

section MassBound
namespace ListEFL.Mass
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (Z : V → Finset B) (T : V → Finset C) (Q : Finset C)
  (p z a : V → ℕ) (M K : ℕ) {t N d k F b l h q m n : ℕ}

/-- A sufficient aggregate inequality before excluding retired colours,
past assignments and large candidate lists. All deviations are doubled. -/
def Balance (N m : ℕ) :=
  N*m + 2*(∑ u, deg H u*z u) + 4*(retired (Trim.outside H P L e) Q + ∑ u, a u*(T u).card) ≤
    2*(∑ u, deg H u*p u) + 2*N*(∑ u, (Z u).card)

omit [DecidableEq I] [Fintype C] [DecidableEq B] in
theorem accounting (U X R missing matched : ℕ) (ho : U ≤ N) (hd : 3*N ≤ 4*U)
    (hs : m + (∑ u, z u) + 2*X ≤ (∑ u, p u) + (∑ u, (Z u).card) + 2*R)
    (hv : ∀ u, deg H u ≤ U)
    (hl : U*(∑ u, p u) ≤ (∑ u, deg H u*p u) + missing + matched)
    (hr : 2*retired (Trim.outside H P L e) Q + matched + 2*U*R ≤ 2*U*X)
    (hb : 4*(missing+2*(∑ u, a u*(T u).card)) ≤ N*m) :
    Balance H P L e Z T Q p z a N m := by
  have hz := sum_le_sum (s := univ) fun u _ => Nat.mul_le_mul_right (z u) (hv u)
  rw [← mul_sum] at hz
  unfold Balance
  linarith only [hz,Nat.mul_le_mul_right (∑ u, (Z u).card) ho,
    Nat.mul_le_mul_right m hd,Nat.mul_le_mul_left U hs,hl,hr,hb]

omit [DecidableEq I] [Fintype C] in
theorem lower (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hl : ∀ i, M ≤ (L i).card)
    (hd : ∀ u, Fintype.card B + 2*(P u).card + p u ≤ M + z u)
    (hk : ∀ u, p u + 2*(Z u).card ≤ K)
    (hz : ∀ u, ∀ x ∈ Z u, N + 2*((Immediate.listed H L u (e x)).card +
      t*(column Z x).card) ≤ 2*deg H u)
    (ha : ∀ u c, c ∉ Q → (Immediate.listed H (Trim.outside H P L e) u c).card ≤ a u)
    (hb : Balance H P L e Z T Q p z a N m) :
    N*m ≤ 4*∑ i, min K (usable H (Trim.outside H P L e) T Q i).card := by
  have h₁ := total H P L e (usable H (Trim.outside H P L e) T Q) Z p z M K hp ht hl hd hk hz
  have h₂ := lost H (Trim.outside H P L e) T Q a ha
  unfold Balance at hb
  linarith only [h₁,h₂,hb]

/-- Input about the reference sets and working lists of the remaining
rows, before candidate truncation and removal of previous uses. -/
structure Estimate (t N F m : ℕ) where
  raw : I → Finset C
  ref : V → Finset C
  prev : V → Finset C
  retiredNames : Finset C
  inactive : V → Finset B
  pos : V → ℕ
  neg : V → ℕ
  bound : V → ℕ
  length : ℕ
  cutoff : ℕ
  grows : ∀ u, P u ⊆ ref u
  kept : ∀ i, (raw i \ retiredNames) \ (H i).biUnion prev ⊆ L i
  size : ∀ i, length ≤ (raw i).card
  deviation : ∀ u, Fintype.card B + 2*(ref u).card + pos u ≤ length + neg u
  small : ∀ u, pos u + 2*(inactive u).card ≤ cutoff
  few : ∀ u, ∀ x ∈ inactive u, N + 2*((Immediate.listed H raw u (e x)).card +
    t*(column inactive x).card) ≤ 2*deg H u
  localCap : ∀ u c, c ∉ retiredNames →
    (Immediate.listed H (Trim.outside H ref raw e) u c).card ≤ bound u
  inc : ∀ u, 128*bound u ≤ F
  rows : 128*cutoff ≤ F
  budget : Balance H ref raw e inactive prev retiredNames pos neg bound N m

theorem candidates (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (h : m = 0 ∨ Nonempty (Estimate H P L e t N F m)) :
    ∃ Y : I → Finset C, (∀ i, Y i ⊆ Trim.outside H P L e i) ∧ N*m ≤ 4*Fintype.card ↥(choices Y) ∧
    Sparse H (fun x : ↥(choices Y) => x.val.1) (fun x => x.val.2) F := by
  rcases h with rfl | he
  · exact ⟨fun _ => ∅,fun _ => empty_subset _,by simp,sparse H (fun _ => ∅)
      (by simp) (by simp [Immediate.listed])⟩
  obtain ⟨h⟩ := he
  have hm := lower H h.ref h.raw e h.inactive h.prev h.retiredNames h.pos h.neg h.bound
    h.length h.cutoff hp ht h.size h.deviation h.small h.few h.localCap h.budget
  have hn := local_bound H _ h.prev h.retiredNames h.bound h.localCap h.inc
  obtain ⟨Y,hY,hc,hs⟩ := enough H _ h.cutoff h.rows hn hm
  exact ⟨Y,fun i => (hY i).trans (remaining H h.ref P h.raw e L h.prev h.retiredNames
    h.grows h.kept i),hc,hs⟩

end ListEFL.Mass
end MassBound

section MassStage
namespace ListEFL

namespace Instance
open Finset
variable {n t : ℕ} (J : Instance n t)

/-- Data before the exclusions in the mass calculation of Section 10.5. -/
structure MassStage (d Q : ℕ) where
  F : Front J
  [dec : DecidableEq ↥F.S]
  k : ℕ
  error : ℕ
  small : Q*error ≤ t*n
  q : ℕ
  big : 0 < q
  growth : Sampling.threshold q ≤ n
  size : 8 ≤ t*n
  b : ℕ
  l : ℕ
  h : ℕ
  m : ℕ
  D : F.V → Finset F.B
  P : F.V → Finset J.Colour
  A : F.V → Finset J.Colour
  L : ↥F.S → Finset J.Colour
  sub : ∀ i, L i ⊆ J.lists i.val
  avoid : ∀ i : ↥F.S, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty → F.g j hj ∉ L i
  data : Deficit.Input F.H D P A L F.e t (t*n) d k error b l h q m
  estimate : m = 0 ∨ Nonempty (Mass.Estimate F.H (Extras.enlarged P A) L F.e t (t*n) error m)

attribute [instance] MassStage.dec

theorem mass_stage (d Q : ℕ) (X : MassStage J d Q) : Nonempty (DeficitStage J d Q) := by
  obtain ⟨Y,hY,hc,hs⟩ := Mass.candidates X.F.H (Extras.enlarged X.P X.A) X.L X.F.e
    X.data.initial.pairs X.data.initial.cap X.estimate
  exact ⟨⟨X.F,X.k,X.error,X.small,X.q,X.big,X.growth,X.size,X.b,X.l,X.h,X.m,
    X.D,X.P,X.A,X.L,X.sub,X.avoid,X.data,↥(Mass.choices Y),fun x => x.val.1,
    fun x => x.val.2,hs,fun x => hY _ (mem_filter.mp x.property).2,hc⟩⟩

end Instance

/-- The remaining task uses the enlarged reference sets before prior uses
are removed. It includes numerical bounds on those uses. -/
def MixedEstimates : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    ∀ ε : ℝ, 0 < ε → (∀ j, (P j).Mixed ε (tolerance j)) →
    ∃ d : ℕ, 0 < d ∧ ∀ Q : ℕ, 0 < Q → ∃ j, Nonempty ((P j).MassStage d Q)

theorem candidates_of_estimates (h : MixedEstimates) : MixedCandidates := by
  intro m b P hn ε he hm
  obtain ⟨d,hd,hp⟩ := h m b P hn ε he hm
  refine ⟨d,hd,fun Q hQ => ?_⟩
  obtain ⟨j,⟨X⟩⟩ := hp Q hQ
  exact ⟨j,(P j).mass_stage d Q X⟩

theorem of_estimates (hD : Scale.Designs) (hC : CommonPreparation)
    (hM : MixedEstimates) (hF : FractionalCompletion) : BoundedCodegree :=
  of_candidates hD hC (candidates_of_estimates hM) hF

end ListEFL
end MassStage

section MaxMatching
namespace ListEFL.Matching
open Finset Reserve
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (H : I → Finset V) (T M : Finset I) {t n j : ℕ}

def vertices := M.biUnion H

structure Pack : Prop where
  subset : M ⊆ T
  unique : ∀ i ∈ M, ∀ k ∈ M, ∀ x ∈ H i, x ∈ H k → i = k

structure Maximum : Prop extends Pack H T M where
  largest : ∀ W, Pack H T W → W.card ≤ M.card

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem maximum : ∃ M, Maximum H T M := by
  classical
  let A := T.powerset.filter (Pack H T)
  have h : ∅ ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    empty_subset _,by simp⟩
  obtain ⟨M,hM,hmax⟩ := exists_max_image A card ⟨∅,h⟩
  exact ⟨M,(mem_filter.mp hM).2,fun W hw =>
    hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hw.subset,hw⟩)⟩

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem order (hp : ∀ i, (H i).card = 2) (hM : Pack H T M) :
    (vertices H M).card = 2*M.card := by
  have h : Set.PairwiseDisjoint ↑M H := by
    intro i hi k hk hne
    exact disjoint_left.mpr fun x hx hx' => hne (hM.unique i hi k hk x hx hx')
  rw [vertices,card_biUnion h]
  simp [hp,mul_comm]

omit [Fintype I] [Fintype V] in
theorem add (hM : Pack H T M) (i : I) (hi : i ∈ T)
    (h : ∀ x ∈ H i, x ∉ vertices H M) : Pack H T (insert i M) := by
  refine ⟨insert_subset hi hM.subset,?_⟩
  intro j hj k hk x hx hx'
  rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
  · rfl
  · exact (h x hx (mem_biUnion.mpr ⟨k,hk',hx'⟩)).elim
  · exact (h x hx' (mem_biUnion.mpr ⟨j,hj',hx⟩)).elim
  · exact hM.unique _ hj' _ hk' _ hx hx'

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem edge (hp : ∀ i, (H i).card = 2) (x y : V) (h : mult H T x y ≠ 0) :
    ∃ i ∈ T, x ≠ y ∧ H i = {x,y} := by
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨hi,hne,hx,hy⟩ := mem_filter.mp hi
  exact ⟨i,hi,hne,(eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [hp,card_pair hne])).symm⟩

omit [Fintype I] [Fintype V] in
theorem free (hp : ∀ i, (H i).card = 2) (hM : Maximum H T M)
    {x y : V} (hx : x ∉ vertices H M) (hy : y ∉ vertices H M) : mult H T x y = 0 := by
  by_contra hn
  obtain ⟨i,hi,_,he⟩ := edge H T hp x y hn
  have hj : i ∉ M := fun hi' => hx (mem_biUnion.mpr ⟨i,hi',by simp [he]⟩)
  have h := hM.largest _ (add H T M hM.toPack i hi (by simp [he,hx,hy]))
  rw [card_insert_of_notMem hj] at h
  omega

omit [Fintype I] [Fintype V] in
theorem expose (hp : ∀ i, (H i).card = 2) (hM : Maximum H T M)
    {i : I} (hi : i ∈ M) {x y u : V} (hxy : x ≠ y) (he : H i = {x,y})
    (hu : u ∉ vertices H M) (hx : mult H T x u ≠ 0) :
    ∃ M', Maximum H T M' ∧ y ∉ vertices H M' ∧
      (∀ v, v ∉ vertices H M → v ≠ u → v ∉ vertices H M') ∧
      ∀ k ∈ M, k ≠ i → k ∈ M' := by
  obtain ⟨j,hj,_,hj'⟩ := edge H T hp x u hx
  have hjo : j ∉ M := fun h => hu (mem_biUnion.mpr ⟨j,h,by simp [hj']⟩)
  have ho {v} (hv : v ∈ H i) : v ∉ vertices H (M.erase i) := by
    intro hh
    obtain ⟨k,hk,hvk⟩ := mem_biUnion.mp hh
    obtain ⟨hne,hkm⟩ := mem_erase.mp hk
    exact hne (hM.unique k hkm i hi v hvk hv)
  have hsub : vertices H (M.erase i) ⊆ vertices H M := by
    intro v hv
    obtain ⟨k,hk,hv⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨k,(mem_erase.mp hk).2,hv⟩
  have hd : Pack H T (M.erase i) := ⟨(erase_subset i M).trans hM.subset,
    fun a ha b hb => hM.unique a (mem_erase.mp ha).2 b (mem_erase.mp hb).2⟩
  have h₁ := ho (show x ∈ H i by simp [he])
  have h₂ := ho (show y ∈ H i by simp [he])
  have h₃ : u ∉ vertices H (M.erase i) := fun h => hu (hsub h)
  have h₄ := add H T _ hd j hj (by simp [hj',h₁,h₃])
  have hyu : y ≠ u := fun h => hu (mem_biUnion.mpr ⟨i,hi,by simp [he,h]⟩)
  refine ⟨_,⟨h₄,?_⟩,?_,?_,fun k hk hn => mem_insert_of_mem (mem_erase.mpr ⟨hn,hk⟩)⟩
  · intro W hw
    rw [card_insert_of_notMem (fun h => hjo (mem_erase.mp h).2),card_erase_of_mem hi]
    have := hM.largest W hw
    omega
  · rw [vertices,biUnion_insert,hj']
    exact fun h => (mem_union.mp h).elim (by simp [hxy.symm,hyu]) h₂
  · intro v hv hne
    have hvx : v ≠ x := fun e => hv (mem_biUnion.mpr ⟨i,hi,by simp [he,e]⟩)
    rw [vertices,biUnion_insert,hj']
    exact fun h => (mem_union.mp h).elim (by simp [hvx,hne]) (fun h' => hv (hsub h'))

end ListEFL.Matching
end MaxMatching

section RichEnds
namespace ListEFL.Matching
open Finset Reserve
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (H : I → Finset V) (T M : Finset I) {t n j : ℕ}

def partner (x y : V) := ∃ i ∈ M, x ≠ y ∧ H i = {x,y}

def rich (t : ℕ) :=
  (vertices H M).filter fun x => t < ∑ y ∈ (vertices H M)ᶜ, mult H T x y

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem mate (hp : ∀ i, (H i).card = 2) {x : V} (hx : x ∈ vertices H M) :
    ∃ y, partner H M x y := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨y,hy⟩ := card_eq_one.mp (show ((H i).erase x).card = 1 by
    rw [card_erase_of_mem hx,hp])
  exact ⟨y,i,hi,Ne.symm (mem_erase.mp (show y ∈ (H i).erase x by simp [hy])).1,
    by rw [← hy,insert_erase hx]⟩

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem injective (hM : Pack H T M) {x y v : V}
    (h : partner H M x v) (h' : partner H M y v) : x = y := by
  obtain ⟨i,hi,hx,he⟩ := h
  obtain ⟨j,hj,_,he'⟩ := h'
  have hij := hM.unique i hi j hj v (by simp [he]) (by simp [he'])
  subst j
  have hh : x ∈ ({y,v} : Finset V) := by rw [← he',he]; simp
  exact (mem_insert.mp hh).resolve_right (fun h => hx (mem_singleton.mp h))

omit [DecidableEq I] in
theorem option (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    {x} (hx : x ∈ rich H T M t) (v : V) :
    ∃ u, u ∉ vertices H M ∧ u ≠ v ∧ mult H T x u ≠ 0 := by
  by_contra! hn
  have h (u) (hu : u ∈ (vertices H M)ᶜ) :
      mult H T x u ≤ if u = v then t else 0 := by
    split
    · exact cap H ht T x u
    · rename_i h; rw [hn u (mem_compl.mp hu) h]
  have hh := sum_le_sum h
  rw [sum_ite_eq'] at hh
  have := (mem_filter.mp hx).2
  split at hh <;> omega

omit [Fintype I] [Fintype V] in
theorem isolated (hp : ∀ i, (H i).card = 2) (hM : Maximum H T M)
    {x y u v} (h : partner H M x y) (hu : u ∉ vertices H M) (hv : v ∉ vertices H M)
    (huv : u ≠ v) (hx : mult H T x u ≠ 0) : mult H T y v = 0 := by
  obtain ⟨i,hi,hxy,he⟩ := h
  obtain ⟨M',hM',hy,h',_⟩ := expose H T M hp hM hi hxy he hu hx
  exact free H T M' hp hM' hy (h' _ hv huv.symm)

theorem separated (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hM : Maximum H T M) {x y} (h : partner H M x y) (hx : x ∈ rich H T M t) :
    y ∉ rich H T M t := by
  intro hr
  obtain ⟨v,hv,_,hy⟩ := option H T M ht hr y
  obtain ⟨u,hu,hne,hx'⟩ := option H T M ht hx v
  exact hy (isolated H T M hp hM h hu hv hne hx')

theorem partners_independent (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hM : Maximum H T M) {x y a b} (h : partner H M x y) (h' : partner H M a b)
    (hx : x ∈ rich H T M t) (ha : a ∈ rich H T M t) : mult H T y b = 0 := by
  by_cases he : y = b
  · simp [mult,he]
  have hne := separated H T M hp ht hM h hx
  obtain ⟨i,hi,hxy,hi'⟩ := h
  obtain ⟨k,hk,hab,hk'⟩ := h'
  have hki : k ≠ i := by
    intro h
    subst k
    have hh : a ∈ ({x,y} : Finset V) := by rw [← hi',hk']; simp
    have hax := (mem_insert.mp hh).resolve_right fun h => hne ((mem_singleton.mp h) ▸ ha)
    have hb : b ∈ ({x,y} : Finset V) := by rw [← hi',hk']; simp
    rcases mem_insert.mp hb with h|h
    · exact hab (hax.trans h.symm)
    · exact he (mem_singleton.mp h).symm
  obtain ⟨u,hu,_,hxu⟩ := option H T M ht hx x
  obtain ⟨w,hw,hwu,haw⟩ := option H T M ht ha u
  obtain ⟨M',hM',hy,hv,hk''⟩ := expose H T M hp hM hi hxy hi' hu hxu
  have hwy : w ≠ y := fun h => hw (mem_biUnion.mpr ⟨i,hi,by simp [hi',h]⟩)
  rw [symm H T y b]
  exact isolated H T M' hp hM' ⟨k,hk'' k hk hki,hab,hk'⟩ (hv w hw hwu) hy hwy haw

/-- The partners of the matched vertices with two or more available
outside neighbours form an independent set. -/
theorem independent (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hM : Maximum H T M) :
    (rich H T M t).card ≤ M.card ∧ ∃ B ⊆ vertices H M,
      B.card = (rich H T M t).card ∧ ∀ x ∈ B, ∀ y ∈ B, mult H T x y = 0 := by
  classical
  let A := rich H T M t
  let g x := if h : x ∈ A then Classical.choose (mate H M hp (mem_filter.mp h).1) else x
  have hg (x) (hx : x ∈ A) : partner H M x (g x) := by
    unfold g
    rw [dite_eq_left hx]
    exact Classical.choose_spec (mate H M hp (mem_filter.mp hx).1)
  have he : (A.image g).card = A.card := card_image_of_injOn
    fun x hx y hy he => injective H T M hM.toPack (hg x hx) (he.symm ▸ hg y hy)
  have hsub : A.image g ⊆ vertices H M \ A := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    refine mem_sdiff.mpr ⟨?_,separated H T M hp ht hM (hg x hx) hx⟩
    obtain ⟨i,hi,_,h⟩ := hg x hx
    exact mem_biUnion.mpr ⟨i,hi,by simp [h]⟩
  refine ⟨?_,A.image g,hsub.trans sdiff_subset,he,?_⟩
  · have hh := card_le_card hsub
    rw [he,card_sdiff_of_subset (show A ⊆ vertices H M from filter_subset _ _),
      order H T M hp hM.toPack] at hh
    change A.card ≤ _
    omega
  · intro u hu v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact partners_independent H T M hp ht hM (hg x hx) (hg y hy) hx hy

end ListEFL.Matching
end RichEnds

section MatchingCount
namespace ListEFL.Matching
open Finset Reserve
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (H : I → Finset V) (T M : Finset I) {t n j : ℕ}

def block (A B : Finset V) := ∑ x ∈ A, ∑ y ∈ B, mult H T x y

omit [Fintype I] [DecidableEq I] in
theorem all_pairs (hp : ∀ i, (H i).card = 2) :
    block H T univ univ = 2*T.card := by
  have he := Orientation.handshake (fun i : ↥T => H i.val) (fun _ => hp _)
  simp only [restricted_degree,Fintype.card_coe] at he
  simp only [block,degree_sum H T hp,he]

omit [Fintype I] [DecidableEq I] in
theorem apart (hp : ∀ i, (H i).card = 2) (A : Finset V)
    (ha : ∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, mult H T x y = 0) :
    2*T.card = block H T A A + 2*block H T A Aᶜ := by
  have he : block H T Aᶜ Aᶜ = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero (ha x hx)
  have hs : block H T Aᶜ A = block H T A Aᶜ := by
    unfold block
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => Reserve.symm H T y x
  have hd (B) : block H T B univ = block H T B A + block H T B Aᶜ := by
    unfold block
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => (sum_add_sum_compl A (mult H T x)).symm
  have hh : block H T univ univ = block H T A univ + block H T Aᶜ univ :=
    (sum_add_sum_compl A _).symm
  rw [← all_pairs H T hp,hh,hd,hd,he,hs]
  omega

omit [Fintype V] [DecidableEq I] in
theorem internal (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (A B : Finset V) (hb : B ⊆ A) (hz : ∀ x ∈ B, ∀ y ∈ B, mult H T x y = 0) :
    block H T A A + t*B.card^2 ≤ t*A.card^2 := by
  have h (x) (hx : x ∈ A) : (∑ y ∈ A, mult H T x y) +
      (if x ∈ B then t*B.card else 0) ≤ t*A.card := by
    have hh := sum_le_sum (s := A) (fun y _ => cap H ht T x y)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
    by_cases h : x ∈ B
    · rw [ite_eq_left h,← sum_sdiff hb, sum_eq_zero (hz x h),Nat.add_zero]
      have hb' := sum_le_sum (s := A \ B) (fun y _ => cap H ht T x y)
      rw [sum_const,Nat.nsmul_eq_mul] at hb'
      have hc := card_sdiff_add_card_eq_card hb
      linarith only [hb',congrArg (fun z => z*t) hc]
    · simpa [h] using hh
  have hu := sum_le_sum h
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hb,
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at hu
  unfold block
  linarith only [hu]

omit [DecidableEq I] in
theorem external (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) :
    block H T (vertices H M) (vertices H M)ᶜ ≤
      (vertices H M).card*t + (rich H T M t).card*((vertices H M)ᶜ.card*t) := by
  let A := vertices H M
  have h (x) (hx : x ∈ A) : (∑ y ∈ Aᶜ, mult H T x y) ≤
      t + if x ∈ rich H T M t then Aᶜ.card*t else 0 := by
    split
    · have hh := sum_le_sum (s := Aᶜ) (fun y _ => cap H ht T x y)
      rw [sum_const,Nat.nsmul_eq_mul] at hh
      omega
    · rename_i hn
      exact (not_lt.mp fun h => hn (mem_filter.mpr ⟨hx,h⟩))
  have hu := sum_le_sum h
  have hs : rich H T M t ⊆ A := filter_subset _ _
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs,
    sum_const,sum_const,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at hu
  exact hu

omit [DecidableEq I] [Fintype I] [Fintype V] [DecidableEq V] in
theorem rectangle {u x a e : ℕ} (ha : a ≤ x) (hn : 2*x+u ≤ n)
    (hj : j ≤ x) (hu : 2*x+j ≤ n)
    (he : 2*e+t*a^2 ≤ t*(2*x)^2+2*(2*x*t+a*(u*t))) :
    2*e+t*j^2 ≤ 2*(t*n)*x+4*t*x := by
  have h₀ : 2*x+j ≤ n := hu
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h₀
  have h₁ : u ≤ j+d := by omega
  have h₂ := Nat.mul_le_mul_left (t*a) h₁
  have h₃ := Nat.mul_le_mul_left (t*d) ha
  have h₄ := Nat.mul_le_mul_left (t*j) hj
  have h₅ : 2*a*j ≤ a^2+j^2 := by nlinarith [sq_nonneg ((a:ℤ)-j)]
  rw [hd]
  linarith only [he,h₂,h₃,h₄,Nat.mul_le_mul_left t h₅]

/-- A quantitative gap for matchings in a labelled multigraph.
The ambient order n can include isolated vertices. -/
theorem gap (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hM : Maximum H T M) (hn : Fintype.card V ≤ n) (hj : j ≤ M.card)
    (hu : 2*M.card+j ≤ n) :
    2*T.card + t*j^2 ≤ 2*(t*n)*M.card + 4*t*M.card := by
  let A := vertices H M
  have hA : A.card = 2*M.card := order H T M hp hM.toPack
  have hc : A.card + Aᶜ.card = Fintype.card V := card_add_card_compl A
  obtain ⟨ha,B,hb,he,hz⟩ := independent H T M hp ht hM
  have h₁ := internal H T ht A B hb hz
  have h₂ := external H T M ht
  have h₃ := apart H T hp A fun _ hx _ hy =>
    free H T M hp hM (mem_compl.mp hx) (mem_compl.mp hy)
  refine rectangle (u := Aᶜ.card) ha (by omega) hj hu ?_
  rw [he,hA] at h₁
  change block H T A Aᶜ ≤ A.card*t + (rich H T M t).card * (Aᶜ.card*t) at h₂
  rw [hA] at h₂
  omega

end ListEFL.Matching
end MatchingCount

section Retirement
namespace ListEFL.Matching
open Finset Reserve
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  (H : I → Finset V) (T M : Finset I) {t n j : ℕ}

/-- Enough margin to assign the colour after at most D rows are lost.
The required gain G may include the full cost of its previous owners. -/
structure Margin (t n j E D G : ℕ) : Prop where
  lower : 2*(t*n)*j + D ≤ E
  upper : 2*(E+G) + t*n*j ≤ t*n*n
  cost : 2*(D+G) + 2*(t*n) ≤ t*j^2

theorem gain {E D G : ℕ} (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hM : Maximum H T M) (hn : Fintype.card V ≤ n) (hn' : 2 ≤ n) (ht' : 0 < t)
    (he : E ≤ T.card+D) (hm : Margin t n j E D G) :
    E+G ≤ t*n*M.card := by
  have h₁ : 2*M.card ≤ n := (order H T M hp hM.toPack).ge.trans ((card_le_univ _).trans hn)
  have hg := gap H T M hp ht hM hn (Nat.zero_le _) (by omega)
  have hj : j ≤ M.card := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4*(t*n) from Nat.mul_pos (by decide) (Nat.mul_pos ht' (by omega)))
    simp only [show (0:ℕ)^2 = 0 by decide,Nat.mul_zero,Nat.add_zero] at hg
    linarith only [hg,he,hm.lower,Nat.mul_le_mul_left (t*M.card) hn']
  by_cases hu : 2*M.card+j ≤ n
  · have hl := gap H T M hp ht hM hn hj hu
    linarith only [hl,he,hm.cost,Nat.mul_le_mul_left t h₁]
  · linarith only [hm.upper,Nat.mul_le_mul_left (t*n) (le_of_not_ge hu)]

variable {C : Type} [Fintype C] [DecidableEq C] (W : C → Finset I)
  (R : V → Finset C) (Q : Finset C) (G : C → ℕ)

def excluded (c : C) := (Parity.column R c).biUnion (fun u => univ.filter fun i => u ∈ H i)
def cost (t n : ℕ) (c : C) := (Parity.column R c).card*(t*n)+Q.card*(n/2)

omit [Fintype C] in
theorem exclusions (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hn : Fintype.card V ≤ n) (c : C) :
    (excluded H R c).card ≤ (Parity.column R c).card*(t*n) := by
  refine card_biUnion_le.trans ?_
  have h (u : V) (_ : u ∈ Parity.column R c) : (univ.filter fun i => u ∈ H i).card ≤ t*n := by
    have hh := sum_le_sum (s := univ) fun v _ => cap H ht univ u v
    rw [degree_sum H univ hp,sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm] at hh
    exact hh.trans (Nat.mul_le_mul_left _ hn)
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum h

structure Retired (t n : ℕ) (S : Finset C) (A : C → Finset I) : Prop where
  packs : ∀ c ∈ S, Pack H (W c) (A c)
  avoids : ∀ c ∈ S, ∀ i ∈ A c, ∀ u ∈ H i, c ∉ R u
  unique : ∀ c ∈ S, ∀ d ∈ S, ∀ i ∈ A c, i ∈ A d → c = d
  pays : ∀ c ∈ S, (W c).card + G c ≤ t*n*(A c).card

omit [Fintype C] in
theorem collect (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hn : Fintype.card V ≤ n) (hn' : 2 ≤ n) (ht' : 0 < t)
    (hm : ∀ c ∈ Q, Margin t n j (W c).card (cost R Q t n c) (G c))
    (S : Finset C) (hS : S ⊆ Q) :
    ∃ A, Retired H W R G t n S A := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by constructor <;> simp⟩
  | @insert c S hc ih =>
    obtain ⟨A,ha⟩ := ih ((subset_insert _ _).trans hS)
    let U := S.biUnion A
    let Y := W c \ (excluded H R c ∪ U)
    have hU : U.card ≤ Q.card*(n/2) := by
      apply card_biUnion_le.trans
      have hh := sum_le_sum (s := S) fun d hd => show (A d).card ≤ n/2 by
        have h : 2*(A d).card ≤ n := (order H _ _ hp (ha.packs _ hd)).ge.trans
          ((card_le_univ _).trans hn)
        omega
      rw [sum_const,Nat.nsmul_eq_mul] at hh
      exact hh.trans (Nat.mul_le_mul_right _ (card_le_card ((subset_insert _ _).trans hS)))
    have he : (W c).card ≤ Y.card + cost R Q t n c := by
      have h := (card_union_le _ _).trans (Nat.add_le_add (exclusions H R hp ht hn c) hU)
      have := le_card_sdiff (excluded H R c ∪ U) (W c)
      unfold Y cost
      omega
    obtain ⟨B,hB⟩ := maximum H Y
    let A' := fun d => if d = c then B else A d
    have h₁ : A' c = B := ite_eq_left rfl
    have h₂ (d) (hd : d ∈ S) : A' d = A d := ite_eq_right (ne_of_mem_of_not_mem hd hc)
    have h₃ (d) (hd : d ∈ S) (i) (hi : i ∈ B) (hi' : i ∈ A d) : False :=
      (mem_sdiff.mp (hB.subset hi)).2 (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,hi'⟩))
    refine ⟨A',?_,?_,?_,?_⟩
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd'
      · rw [h₁]
        exact ⟨hB.subset.trans sdiff_subset,hB.unique⟩
      · rw [h₂ d hd']; exact ha.packs _ hd'
    · intro d hd
      rcases mem_insert.mp hd with rfl | hd'
      · rw [h₁]
        intro i hi u hu hu'
        exact (mem_sdiff.mp (hB.subset hi)).2 (mem_union_left _ (mem_biUnion.mpr
          ⟨u,Parity.mem_column.mpr hu',mem_filter.mpr ⟨mem_univ _,hu⟩⟩))
      · rw [h₂ d hd']; exact ha.avoids _ hd'
    · intro d hd e he i hd' he'
      rcases mem_insert.mp hd with rfl | h₄
      · rcases mem_insert.mp he with rfl | h₅
        · rfl
        · rw [h₁] at hd'; rw [h₂ e h₅] at he'
          exact (h₃ e h₅ i hd' he').elim
      · rw [h₂ d h₄] at hd'
        rcases mem_insert.mp he with rfl | h₅
        · rw [h₁] at he'
          exact (h₃ d h₄ i he' hd').elim
        · rw [h₂ e h₅] at he'
          exact ha.unique d h₄ e h₅ i hd' he'
    · intro d hd
      rcases mem_insert.mp hd with h₄ | h₄
      · rw [h₄,h₁]
        exact gain H Y B hp ht hB hn hn' ht' he (hm c (hS (mem_insert_self ..)))
      · rw [h₂ d h₄]; exact ha.pays _ h₄

end ListEFL.Matching
end Retirement

section MixedParity
namespace ListEFL.Mass
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (Z : V → Finset B) (T : V → Finset C) (Q : Finset C)
  (p z a : V → ℕ) (M K : ℕ) {t N d k F b l h q m n : ℕ}

def taken (u : V) := univ.filter fun c => e c ∈ T u

def active (u : V) := univ \ (taken e T u ∪ Z u)

structure Prescribed (t : ℕ) : Prop where
  part : ∀ v, D v ⊆ active e Z T v
  even : ∀ c, (column D c).card % 2 = 0
  extra : ∀ c, (column (active e Z T) c).card ≤ (column D c).card + 1
  load : ∀ v, (active e Z T v).card ≤ (D v).card + t

omit [Fintype C] in
theorem prescribe (ht : Fintype.card B ≤ t*Fintype.card V)
    (he : ∀ c, Fintype.card B ≤ t*(column (active e Z T) c).card) :
    ∃ D, Prescribed D e Z T t := by
  let A := active e Z T
  let S := univ.filter fun c => (column A c).card % 2 = 1
  have h₀ (u : V) : (S \ A u).card ≤ Fintype.card B := card_le_univ _
  have h₁ (c) (_ : c ∈ S) : Fintype.card B ≤ ∑ _u ∈ column A c, t := by
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    exact he c
  have h₂ : S.card ≤ ∑ _u : V, t := by
    rw [sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm]
    exact (card_le_univ _).trans ht
  obtain ⟨Y,hy,hc⟩ := one_per_column (fun _ => t) h₀ h₁ h₂
  let D v := A v \ Y v
  have hr (c) : (column D c).card + (column Y c).card = (column A c).card := by
    have hs : column Y c ⊆ column A c :=
      fun v hv => mem_column.mpr ((hy v).1 (mem_column.mp hv))
    have hd : column D c = column A c \ column Y c := by ext; simp [D,column]
    rw [hd,card_sdiff_add_card_eq_card hs]
  refine ⟨D,fun v => sdiff_subset,?_,?_,?_⟩
  · intro c
    have h := hr c
    rw [hc] at h
    simp only [S,mem_filter,mem_univ,true_and] at h
    split at h <;> omega
  · intro c
    change (column A c).card ≤ _
    have h := hr c
    rw [hc] at h
    split at h <;> omega
  · intro u
    have h := card_sdiff_add_card_eq_card (hy u).1
    exact h.ge.trans (Nat.add_le_add_left (hy u).2 _)

omit [Fintype C] [DecidableEq V] in
theorem common_charge (hd : Prescribed D e Z T t) :
    Fintype.card V * Fintype.card B ≤ (∑ u, (D u).card) +
      (∑ u, (taken e T u).card) + (∑ u, (Z u).card) + Fintype.card B := by
  have h (u : V) (_ : u ∈ univ) : Fintype.card B ≤
      (active e Z T u).card + (taken e T u).card + (Z u).card := by
    have h₁ := le_card_sdiff (taken e T u ∪ Z u) (univ : Finset B)
    have h₂ := card_union_le (taken e T u) (Z u)
    rw [card_univ] at h₁
    unfold active
    omega
  have hh := sum_le_sum h
  rw [sum_const,Nat.nsmul_eq_mul,card_univ,sum_add_distrib,sum_add_distrib] at hh
  have he := sum_le_sum (s := univ) fun c _ => hd.extra c
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_one,total_columns,total_columns] at he
  omega

def privateCost := ∑ u, (P u ∩ T u).card
def owners := ∑ c ∈ Q, (column P c).card
def charge := (∑ u, (taken e T u).card) + 2*privateCost P T

omit [Fintype C] [DecidableEq V] in
theorem private_charge (ha : ∀ u, P u \ (T u ∪ Q) ⊆ A u) :
    (∑ u, (P u).card) ≤ (∑ u, (A u).card) + privateCost P T + owners P Q := by
  have hh (u : V) (_ : u ∈ univ) :
      (P u).card ≤ (A u).card + (P u ∩ T u).card + (P u ∩ Q).card := by
    have hs : P u ⊆ A u ∪ (P u ∩ T u) ∪ (P u ∩ Q) := by
      intro c hc
      by_cases h : c ∈ T u
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hc,h⟩))
      by_cases h' : c ∈ Q
      · exact mem_union_right _ (mem_inter.mpr ⟨hc,h'⟩)
      exact mem_union_left _ (mem_union_left _ (ha u (mem_sdiff.mpr
        ⟨hc,fun hh => (mem_union.mp hh).elim h h'⟩)))
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_right
      (card_union_le _ _) _))
  have h := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib] at h
  have he : (∑ u, (P u ∩ Q).card) = owners P Q := by
    rw [sum_cards_by_columns _ _ Q (fun _ _ => inter_subset_right)]
    exact sum_congr rfl fun c hc => by simp [column,hc]
  rw [he] at h
  exact h

end ListEFL.Mass
end MixedParity

section MixedAccounting
namespace ListEFL.Mass
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (Z : V → Finset B) (T : V → Finset C) (Q : Finset C)
  (p z a : V → ℕ) (M K : ℕ) {t N d k F b l h q m n : ℕ}

omit [DecidableEq I] [Fintype C] [DecidableEq V] in
theorem surplus (X slack : ℕ) (hd : Prescribed D e Z T t)
    (ha : ∀ u, P u \ (T u ∪ Q) ⊆ A u)
    (hp : ∀ u, M+z u ≤ Fintype.card B + 2*(P u).card + p u)
    (hs : 2*(Fintype.card I+X)+charge P e T+Fintype.card B+slack ≤ Fintype.card V*M) :
    2*Fintype.card I + slack + (∑ u, z u) + 2*X ≤
    (∑ u, ((D u).card+2*(A u).card)) + (∑ u, p u) + (∑ u, (Z u).card) + 2*owners P Q := by
  have h₁ := common_charge D e Z T hd
  have h₂ := private_charge P A T Q ha
  have h₃ := sum_le_sum (s := univ) fun u _ => hp u
  simp only [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ,← mul_sum] at h₃
  rw [sum_add_distrib,← mul_sum]
  unfold charge at hs
  omega

omit [DecidableEq I] [Fintype C] in
theorem reconcile (U X slack missing matched : ℕ) (ho : U ≤ N) (hu : 3*N ≤ 4*U)
    (hv : ∀ u, deg H u ≤ U) (hd : Prescribed D e Z T t)
    (ha : ∀ u, P u \ (T u ∪ Q) ⊆ A u)
    (hp : ∀ u, M+z u ≤ Fintype.card B + 2*(P u).card + p u)
    (hs : 2*(Fintype.card I+X)+charge P e T+Fintype.card B+slack ≤ Fintype.card V*M)
    (hl : U*(∑ u, p u) ≤ (∑ u, deg H u*p u) + missing + matched)
    (hr : 2*retired (Trim.outside H P L e) Q + matched + 2*U*owners P Q ≤ 2*U*X)
    (hb : 4*(missing+2*(∑ u, a u*(T u).card)) ≤ N*slack) :
    ∃ m : ℕ, 2 * Fintype.card I ≤ (∑ u, ((D u).card + 2*(A u).card)) + 2*m ∧
      (m = 0 ∨ Balance H P L e Z T Q p z a N m) := by
  by_cases hx : 2 * Fintype.card I ≤ ∑ u, ((D u).card + 2*(A u).card)
  · exact ⟨0,by simpa using hx,Or.inl rfl⟩
  have h := surplus (I := I) D P A e Z T Q p z M X slack hd ha hp hs
  let m := (∑ u, p u) + (∑ u, (Z u).card) + 2*owners P Q - ((∑ u, z u) + 2*X)
  have hm : slack ≤ m := by unfold m; omega
  refine ⟨m,by unfold m; omega,Or.inr ?_⟩
  exact accounting H P L e Z T Q p z a U X (owners P Q) missing matched ho hu
    (by unfold m; omega) hv hl hr (hb.trans (Nat.mul_le_mul_left _ hm))

end ListEFL.Mass
end MixedAccounting

section MixedSource
namespace ListEFL.Mass
open Finset Orientation Parity Reserve Demands Extras Candidates
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (Z : V → Finset B) (T : V → Finset C) (Q : Finset C)
  (p z a : V → ℕ) (M K : ℕ) {t N d k F b l h q m n : ℕ}

/-- Quantitative estimates on the graph remaining after the matching
assignments. They do not specify the common demands, a deficit or any
candidate lists. -/
structure Early (t N d k F b l h q : ℕ) where
  raw : I → Finset C
  ref : V → Finset C
  prev : V → Finset C
  retiredNames : Finset C
  inactive : V → Finset B
  pos : V → ℕ
  neg : V → ℕ
  bound : V → ℕ
  length₀ : ℕ
  cutoff : ℕ
  U : ℕ
  X : ℕ
  slack : ℕ
  missing : ℕ
  matched : ℕ
  grows : ∀ u, enlarged P A u ⊆ ref u
  shrink : ∀ u, ref u \ (prev u ∪ retiredNames) ⊆ enlarged P A u
  kept : ∀ i, (raw i \ retiredNames) \ (H i).biUnion prev ⊆ L i
  minimum : ∀ i, length₀ ≤ (raw i).card
  deviation : ∀ u, Fintype.card B + 2*(ref u).card + pos u = length₀ + neg u
  limit : ∀ u, pos u + 2*(inactive u).card ≤ cutoff
  few : ∀ u, ∀ x ∈ inactive u, N + 2*((Immediate.listed H raw u (e x)).card +
    t*(column inactive x).card) ≤ 2*deg H u
  localCap : ∀ u c, c ∉ retiredNames →
    (Immediate.listed H (Trim.outside H ref raw e) u c).card ≤ bound u
  inc : ∀ u, 128*bound u ≤ F
  rows : 128*cutoff ≤ F
  high : U ≤ N
  low : 3*N ≤ 4*U
  maxDegree : ∀ u, deg H u ≤ U
  totalCost : 2*(Fintype.card I+X)+charge ref e prev+Fintype.card B+slack ≤ Fintype.card V*length₀
  absent : U*(∑ u, pos u) ≤ (∑ u, deg H u*pos u) + missing + matched
  recovery : 2*retired (Trim.outside H ref raw e) retiredNames +
    matched + 2*U*owners ref retiredNames ≤ 2*U*X
  prior : 4*(missing+2*(∑ u, bound u*(prev u).card)) ≤ N*slack
  slots : ∀ c, Fintype.card B ≤ t*(column (active e inactive prev) c).card
  column : ∀ c, t*((column (active e inactive prev) c)ᶜ.card + 1) ≤ F
  vertex : ∀ u, Fintype.card B + t ≤ (active e inactive prev u).card + F
  pairs : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  order : t*Fintype.card V ≤ N
  order' : N ≤ t*Fintype.card V+F
  small : t ≤ F
  size : Fintype.card B+2*k ≤ N
  size' : N ≤ Fintype.card B+2*k+F
  gap : N ≤ d*k
  degree : ∀ v, t*(Fintype.card V-1) ≤ deg H v+F
  owners : ∀ c, t*(univ.filter fun v => c ∈ (enlarged P A) v).card ≤ F
  privateSize : ∀ v, k ≤ ((enlarged P A) v).card+F ∧ ((enlarged P A) v).card ≤ k+F
  disjoint : ∀ v c, e c ∉ (enlarged P A) v
  additions : ∀ v, b+1+(A v).card ≤ F
  ownersA : ∀ c, (Parity.column A c).card ≤ h
  quota : t*h ≤ F
  receivers : 2*(∑ v, (A v).card) ≤ (b+1)*l
  support : ∀ v, ∀ c ∈ A v, 2*(b+1+(A v).card + t*(2*h+l)) <
    (Immediate.listed H (eligible H P A L e) v c).card
  length : ∀ i, N ≤ (L i).card+F
  stars : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (Trim.template H P e i \ L i).card) ≤ F*N
  names : ∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N
  supply : ∀ v, ∀ c ∈ Trim.target (active e inactive prev) P e v, N ≤ d*(Immediate.listed H L v c).card
  growth : N ≤ q*F
  uniform : ∀ v, ∀ c ∈ A v, 8*N ≤ q*(Immediate.listed H (eligible H P A L e) v c).card


omit [DecidableEq I] [Fintype C] in
theorem prepare (Y : Early H P A L e t N d k F b l h q) :
    ∃ D m, Deficit.Input H D P A L e t N d k F b l h q m ∧
      (m = 0 ∨ Nonempty (Estimate H (enlarged P A) L e t N F m)) := by
  have hsize : Fintype.card B ≤ t*Fintype.card V := by
    by_cases hB : Nonempty B
    · obtain ⟨c⟩ := hB
      exact (Y.slots c).trans (Nat.mul_le_mul_left _ (card_le_univ _))
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hB)]
      exact Nat.zero_le _
  obtain ⟨D,hD⟩ := prescribe e Y.inactive Y.prev hsize Y.slots
  obtain ⟨m,hs,hb⟩ := reconcile H D Y.ref (enlarged P A) Y.raw e Y.inactive Y.prev
    Y.retiredNames Y.pos Y.neg Y.bound Y.length₀ Y.U Y.X Y.slack Y.missing Y.matched
    Y.high Y.low Y.maxDegree hD Y.shrink (fun u => (Y.deviation u).ge)
    Y.totalCost Y.absent Y.recovery Y.prior
  refine ⟨D,m,⟨⟨Y.pairs,Y.cap,Y.order,Y.order',Y.small,Y.size,Y.size',Y.gap,Y.degree,
    Y.owners,Y.privateSize,Y.disjoint,?_,?_,hs⟩,Y.additions,Y.ownersA,Y.quota,Y.receivers,
    Y.support,Y.length,Y.stars,Y.names,?_,Y.growth,Y.uniform⟩,?_⟩
  · intro c
    refine ⟨hD.even c,le_trans (Nat.mul_le_mul_left _ ?_) (Y.column c)⟩
    rw [card_compl,card_compl]
    have := hD.extra c
    omega
  · intro u
    have := hD.load u
    have := Y.vertex u
    omega
  · intro u c hc
    exact Y.supply u c ((union_subset_union (Subset.refl _) (image_subset_image (hD.part u))) hc)
  · rcases hb with rfl | hb'
    · exact Or.inl rfl
    exact Or.inr ⟨⟨Y.raw,Y.ref,Y.prev,Y.retiredNames,Y.inactive,Y.pos,Y.neg,Y.bound,
      Y.length₀,Y.cutoff,Y.grows,Y.kept,Y.minimum,fun u => (Y.deviation u).le,Y.limit,
      Y.few,Y.localCap,Y.inc,Y.rows,hb'⟩⟩

end ListEFL.Mass
end MixedSource

section RetirementCost
namespace ListEFL.Mass
open Finset Reserve Orientation Parity Demands Matching Extras
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (T : V → Finset C) (Q : Finset C) (R : C → Finset I)
  {t N d k F b l h q m n g U j : ℕ}

def occurrences (a : C) := univ.filter fun i => a ∈ W i

def price (N g : ℕ) (a : C) := N*(column P a).card+g

def Removed (t n g : ℕ) := Retired H (occurrences W) T (price P (t*n) g) t n Q R

omit [Fintype I] [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem disjoint_sum (h : ∀ c ∈ Q, ∀ d ∈ Q, ∀ i ∈ R c, i ∈ R d → c = d) :
    (Q.biUnion R).card = ∑ c ∈ Q, (R c).card := by
  rw [card_biUnion]
  intro c hc d hd hne
  exact disjoint_left.mpr fun i hi hi' => hne (h c hc d hd i hi hi')

omit [Fintype C] in
theorem removed_degree (hm : Removed H P W T Q R t n g) (v : V) :
    degree H (Q.biUnion R) v ≤ Q.card := by
  unfold Removed at hm
  have h (c) (hc : c ∈ Q) : ((R c).filter fun i => v ∈ H i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    exact (hm.packs _ hc).unique i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 v
      (mem_filter.mp hi).2 (mem_filter.mp hj).2
  unfold degree
  rw [filter_biUnion]
  exact card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

omit [Fintype C] in
theorem recovery (hm : Removed H P W T Q R t n g) (hp : ∀ i, (H i).card = 2)
    (hn : Fintype.card V ≤ n) (hu : U ≤ t*n) {a : ℕ}
    (ha : a+(t*n-U)*n ≤ 2*g) :
    2*retired W Q + Q.card*a + 2*U*owners P Q ≤ 2*U*(Q.biUnion R).card := by
  unfold Removed at hm
  have hh (c) (hc : c ∈ Q) :
      2*(occurrences W c).card + a + 2*U*(column P c).card ≤ 2*U*(R c).card := by
    have hd : 2*(R c).card ≤ n := (order H _ _ hp (hm.packs c hc)).ge.trans
      ((card_le_univ _).trans hn)
    have hb := Nat.mul_le_mul_left (t*n-U) hd
    have h₀ := hm.pays c hc
    unfold price at h₀
    have he : t*n-U+U = t*n := Nat.sub_add_cancel hu
    linarith only [ha,hb,h₀,Nat.mul_le_mul_right (column P c).card hu,
      congrArg (fun x => x*(R c).card) he]
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,
    ← mul_sum,← mul_sum,← mul_sum] at he
  rw [disjoint_sum Q R hm.unique]
  exact he

omit [Fintype C] in
theorem restore (hm : Removed H P W T Q R t n g) (Y : I → Finset C)
    (hW : ∀ i, W i \ (H i).biUnion T ⊆ Y i) (hY : ∀ i, L i ⊆ Y i \ Q)
    (p : ↥(Q.biUnion R)ᶜ → C) (hp : ∀ i, p i ∈ L i.val)
    (hp' : ∀ i j, i ≠ j → (H i.val ∩ H j.val).Nonempty → p i ≠ p j) :
    ∃ f : I → C, (∀ i, f i ∈ Y i) ∧
      ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  unfold Removed at hm
  let S := Q.biUnion R
  let f i := if h : i ∈ S then Classical.choose (mem_biUnion.mp h)
    else p ⟨i,mem_compl.mpr h⟩
  have h₁ (i) (hi : i ∈ S) : f i ∈ Q ∧ i ∈ R (f i) := by
    unfold f
    rw [dite_eq_left hi]
    exact Classical.choose_spec (mem_biUnion.mp hi)
  have h₂ (i : ↥Sᶜ) : f i.val = p i := dite_eq_right (mem_compl.mp i.property)
  have h₃ (i) (hi : i ∉ S) : f i ∈ Y i ∧ f i ∉ Q := by
    let x : ↥Sᶜ := ⟨i,mem_compl.mpr hi⟩
    change f x.val ∈ Y x.val ∧ f x.val ∉ Q
    rw [h₂]
    exact mem_sdiff.mp (hY _ (hp x))
  refine ⟨f,?_,?_⟩
  · intro i
    by_cases hi : i ∈ S
    · obtain ⟨hc,hr⟩ := h₁ _ hi
      apply hW i
      refine mem_sdiff.mpr ⟨(mem_filter.mp ((hm.packs _ hc).subset hr)).2,?_⟩
      intro hh
      obtain ⟨u,hu,ht⟩ := mem_biUnion.mp hh
      exact hm.avoids _ hc _ hr u hu ht
    exact (h₃ i hi).1
  · intro i j hij hmeet he
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · obtain ⟨u,hu⟩ := hmeet
      obtain ⟨hvi,hvj⟩ := mem_inter.mp hu
      exact hij ((hm.packs _ (h₁ _ hi).1).unique i (h₁ _ hi).2 j
        (by rw [he]; exact (h₁ _ hj).2) u hvi hvj)
    · exact (h₃ _ hj).2 (he ▸ (h₁ _ hi).1)
    · exact (h₃ _ hi).2 (he.symm ▸ (h₁ _ hj).1)
    · let a : ↥Sᶜ := ⟨i,mem_compl.mpr hi⟩
      let b : ↥Sᶜ := ⟨j,mem_compl.mpr hj⟩
      exact hp' a b (fun h => hij (congrArg Subtype.val h)) hmeet
        ((h₂ a).symm.trans (he.trans (h₂ b)))

end ListEFL.Mass
end RetirementCost

section BeforeRetirement
namespace ListEFL.Mass
open Finset Reserve Orientation Parity Demands Matching Extras
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (T : V → Finset C) (Q : Finset C) (R : C → Finset I)
  {t N d k F b l h q m n g U j : ℕ}
structure Starting (Y : I → Finset C) (t n N d k F b l h q : ℕ) where
  raw : I → Finset C
  ref : V → Finset C
  prev : V → Finset C
  retiredNames : Finset C
  inactive : V → Finset B
  pos : V → ℕ
  neg : V → ℕ
  bound : V → ℕ
  length₀ : ℕ
  cutoff : ℕ
  U : ℕ
  j : ℕ
  g : ℕ
  slack : ℕ
  missing : ℕ

  grows : ∀ u, enlarged P A u ⊆ ref u
  shrink : ∀ u, ref u \ (prev u ∪ retiredNames) ⊆ enlarged P A u
  earlier : ∀ i, Trim.outside H ref raw e i \ (H i).biUnion prev ⊆ Y i
  valid : ∀ i, L i ⊆ Y i \ retiredNames
  kept : ∀ i, (raw i \ retiredNames) \ (H i).biUnion prev ⊆ L i
  minimum : ∀ i, length₀ ≤ (raw i).card
  deviation : ∀ u, Fintype.card B + 2*(ref u).card + pos u = length₀ + neg u
  limit : ∀ u, pos u + 2*(inactive u).card ≤ cutoff
  few : ∀ u, ∀ x ∈ inactive u, N + 2*((Immediate.listed H raw u (e x)).card +
    t*(column inactive x).card + retiredNames.card) ≤ 2*deg H u
  localCap : ∀ u c, c ∉ retiredNames →
    (Immediate.listed H (Trim.outside H ref raw e) u c).card ≤ bound u
  inc : ∀ u, 128*bound u ≤ F
  rows : 128*cutoff ≤ F
  high : U ≤ N
  low : 3*N ≤ 4*U
  maxDegree : ∀ u, deg H u ≤ U
  totalCost : 2*Fintype.card I+charge ref e prev+Fintype.card B+slack ≤ Fintype.card V*length₀
  absent : U*(∑ u, pos u) ≤ (∑ u, deg H u*pos u) + missing
  reserve : (∑ u, pos u) + (N-U)*n ≤ 2*g
  margins : ∀ c ∈ retiredNames, Margin t n j
    (occurrences (Trim.outside H ref raw e) c).card
    (Matching.cost prev retiredNames t n c) (price ref N g c)
  prior : 4*(missing+2*(∑ u, bound u*(prev u).card)) ≤ N*slack
  slots : ∀ c, Fintype.card B ≤ t*(column (active e inactive prev) c).card
  column : ∀ c, t*((column (active e inactive prev) c)ᶜ.card + 1) ≤ F
  vertex : ∀ u, Fintype.card B + t ≤ (active e inactive prev u).card + F
  pairs : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  order : t*Fintype.card V ≤ N
  order' : N ≤ t*Fintype.card V+F
  small : t ≤ F
  size : Fintype.card B+2*k ≤ N
  size' : N ≤ Fintype.card B+2*k+F
  gap : N ≤ d*k
  degree : ∀ v, t*(Fintype.card V-1) + retiredNames.card ≤ deg H v+F
  owners : ∀ c, t*(univ.filter fun v => c ∈ (enlarged P A) v).card ≤ F
  privateSize : ∀ v, k ≤ ((enlarged P A) v).card+F ∧ ((enlarged P A) v).card ≤ k+F
  disjoint : ∀ v c, e c ∉ (enlarged P A) v
  additions : ∀ v, b+1+(A v).card ≤ F
  ownersA : ∀ c, (Parity.column A c).card ≤ h
  quota : t*h ≤ F
  receivers : 2*(∑ v, (A v).card) ≤ (b+1)*l
  support : ∀ v, ∀ c ∈ A v, 2*(b+1+(A v).card + t*(2*h+l)) + retiredNames.card <
    (Immediate.listed H (eligible H P A L e) v c).card
  length : ∀ i, N ≤ (L i).card+F
  stars : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (Trim.template H P e i \ L i).card) ≤ F*N
  names : ∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N
  supply : ∀ v, ∀ c ∈ Trim.target (active e inactive prev) P e v, N + d*retiredNames.card ≤ d*(Immediate.listed H L v c).card
  growth : N ≤ q*F
  uniform : ∀ v, ∀ c ∈ A v, 8*N + q*retiredNames.card ≤ q*(Immediate.listed H (eligible H P A L e) v c).card



omit [Fintype C] [DecidableEq I] [Fintype V] in
theorem restricted_le (S : Finset I) (p : I → Prop) [DecidablePred p] :
    (univ.filter fun i : ↥S => p i.val).card ≤ (univ.filter p).card := by
  rw [restricted_card S p]
  exact card_le_card (filter_subset_filter _ (subset_univ _))

omit [Fintype C] [Fintype V] in
theorem restricted_supply (S : Finset I) (u : V) (a : C) :
    (Immediate.listed H L u a).card ≤
      (Immediate.listed (fun i : ↥Sᶜ => H i.val) (fun i => L i.val) u a).card + degree H S u := by
  unfold Immediate.listed degree
  rw [restricted_card Sᶜ (fun i => u ∈ H i ∧ a ∈ L i)]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  have hx := (mem_filter.mp hi).2
  by_cases h : i ∈ S
  · exact mem_union_right _ (mem_filter.mpr ⟨h,hx.1⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr h,hx⟩)

omit [Fintype C] [Fintype V] [DecidableEq V] in
theorem restrict_sum (S : Finset I) (p : I → Prop) [DecidablePred p] (w : I → ℕ) :
    (∑ i ∈ univ.filter (fun i : ↥S => p i.val), w i.val) ≤
      ∑ i ∈ univ.filter p, w i := by
  rw [← sum_image Subtype.val_injective.injOn]
  apply sum_le_sum_of_subset
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩

omit [Fintype C] [DecidableEq C] in
theorem lost_weight (p : V → ℕ) (S : Finset I) (hd : ∀ u, degree H S u ≤ Q.card) :
    (∑ u, deg H u*p u) ≤ (∑ u, deg (fun i : ↥Sᶜ => H i.val) u*p u) + Q.card*(∑ u, p u) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [restricted_degree,← Nat.add_mul]
  have := degree_split H S u
  have := hd u
  exact Nat.mul_le_mul_right _ (by omega)

end ListEFL.Mass
end BeforeRetirement

section AfterRetirement
namespace ListEFL.Mass
open Finset Reserve Orientation Parity Demands Matching Extras
variable {I V B C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  (W : I → Finset C) (T : V → Finset C) (Q : Finset C) (R : C → Finset I)
  {t N d k F b l h q m n g U j : ℕ}

set_option maxHeartbeats 1000000 in
omit [Fintype C] in
theorem after (Y : I → Finset C) (ht : 0 < t)
    (s : Starting H P A L e Y t n (t*n) d k F b l h q)
    (hr : Removed H s.ref (Trim.outside H s.ref s.raw e) s.prev s.retiredNames R t n s.g) :
    Nonempty (Early (fun i : ↥(s.retiredNames.biUnion R)ᶜ => H i.val) P A
      (fun i => L i.val) e t (t*n) d k F b l h q) := by
  let S := s.retiredNames.biUnion R
  let J := fun i : ↥Sᶜ => H i.val
  let W' := fun i : ↥Sᶜ => L i.val
  have hn := Nat.le_of_mul_le_mul_left s.order ht
  have hc := removed_degree H s.ref _ s.prev s.retiredNames R hr
  have hd (v) : deg H v ≤ deg J v + s.retiredNames.card := by
    unfold J
    rw [restricted_degree]
    have h₁ := degree_split H S v
    have h₂ : degree H S v ≤ s.retiredNames.card := hc v
    omega
  have he (v a) : (Immediate.listed H (eligible H P A L e) v a).card ≤
      (Immediate.listed J (eligible J P A W' e) v a).card + s.retiredNames.card :=
    (restricted_supply H (eligible H P A L e) S v a).trans (Nat.add_le_add_left (hc v) _)
  refine ⟨⟨fun i => s.raw i.val,s.ref,s.prev,s.retiredNames,s.inactive,s.pos,s.neg,s.bound,
    s.length₀,s.cutoff,s.U,S.card,s.slack,s.missing,s.retiredNames.card*(∑ u, s.pos u),
    s.grows,s.shrink,fun i => s.kept i.val,fun i => s.minimum i.val,s.deviation,s.limit,?_,?_,
    s.inc,s.rows,s.high,s.low,?_,?_,?_,?_,s.prior,s.slots,s.column,s.vertex,fun i => s.pairs i.val,
    ?_,s.order,s.order',s.small,s.size,s.size',s.gap,?_,s.owners,s.privateSize,s.disjoint,
    s.additions,s.ownersA,s.quota,s.receivers,?_,fun i => s.length i.val,?_,?_,?_,s.growth,?_⟩⟩
  · intro u x hx
    have h₁ : (Immediate.listed J (fun i => s.raw i.val) u (e x)).card ≤
        (Immediate.listed H s.raw u (e x)).card := restricted_le Sᶜ (fun i => u ∈ H i ∧ e x ∈ s.raw i)
    have h₂ := s.few u x hx
    have h₃ := hd u
    change t*n + 2*((Immediate.listed J (fun i => s.raw i.val) u (e x)).card +
      t*(column s.inactive x).card) ≤ 2*deg J u
    omega
  · intro u c hc'
    exact (restricted_le Sᶜ (fun i => u ∈ H i ∧ c ∈ Trim.outside H s.ref s.raw e i)).trans
      (s.localCap u c hc')
  · intro v
    exact (restricted_le Sᶜ (fun i => v ∈ H i)).trans (s.maxDegree v)
  · have h : Fintype.card ↥Sᶜ + S.card = Fintype.card I := by
      rw [Fintype.card_coe,card_compl]
      exact Nat.sub_add_cancel (card_le_univ _)
    rw [h]; exact s.totalCost
  · have hh := lost_weight H s.retiredNames s.pos S hc
    exact s.absent.trans ((Nat.add_le_add_right hh _).trans_eq (Nat.add_right_comm _ _ _))
  · have h₀ := recovery H s.ref _ s.prev s.retiredNames R hr s.pairs hn s.high s.reserve
    have hh := sum_le_sum (s := s.retiredNames) fun c _ =>
      restricted_le Sᶜ (fun i => c ∈ Trim.outside H s.ref s.raw e i)
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hh) _) _).trans h₀
  · intro x y hxy
    exact (restricted_le Sᶜ (fun i => x ∈ H i ∧ y ∈ H i)).trans (s.cap x y hxy)
  · intro v
    have := hd v
    have := s.degree v
    change _ ≤ deg J v+F
    omega
  · intro v c ha
    exact Nat.lt_of_add_lt_add_right ((s.support v c ha).trans_le (he v c))
  · intro v
    exact (restrict_sum Sᶜ (fun i => v ∈ H i) (fun i => (Trim.template H P e i \ L i).card)).trans
      (s.stars v)
  · intro x
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (restricted_le Sᶜ
      (fun i => e x ∉ L i)))).trans (s.names x)
  · intro v c ha
    have h₁ := (restricted_supply H L S v c).trans (Nat.add_le_add_left (hc v) _)
    have hh := (s.supply v c ha).trans (Nat.mul_le_mul_left d h₁)
    rw [Nat.mul_add] at hh
    exact Nat.le_of_add_le_add_right hh
  · intro v c ha
    have hh := (s.uniform v c ha).trans (Nat.mul_le_mul_left q (he v c))
    rw [Nat.mul_add] at hh
    exact Nat.le_of_add_le_add_right hh

end ListEFL.Mass
end AfterRetirement
