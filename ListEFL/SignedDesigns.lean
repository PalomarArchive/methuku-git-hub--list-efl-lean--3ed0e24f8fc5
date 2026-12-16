module

public import ListEFL.RandomTransfers
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.NatInt
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section Pruned
/-! # The residual demand instance and exact extension -/
namespace ListEFL.Demands
open Finset Orientation Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t u w b q s k z : ℕ}

variable (R : Finset I) (f : I → C)

def rest (v : V) := D v \ used H R f v

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype C] in
theorem used_degree (hf : Legal H D W R f) (v : V) :
    (used H R f v).card = degree H R v := by
  refine card_image_of_injOn ?_
  intro i hi j hj he
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  obtain ⟨hj,hw⟩ := mem_filter.mp hj
  by_contra hij
  exact hf.proper i hi j hj hij ⟨v,mem_inter.mpr ⟨hv,hw⟩⟩ he

omit [Fintype V] [Fintype I] [DecidableEq I] [Fintype C] in
theorem used_sub (hf : Legal H D W R f) (v : V) : used H R f v ⊆ D v := by
  intro c hc
  obtain ⟨i,hi,hv,rfl⟩ := (mem_used H).mp hc
  exact hf.valid _ hi _ hv

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem used_column (hH : ∀ i, (H i).card = 2) (hf : Legal H D W R f) (c) :
    (column (used H R f) c).card = 2 * (uses R f c).card := by
  have he : column (used H R f) c = (uses R f c).biUnion H := by
    ext v
    simp only [mem_column,mem_used,mem_biUnion,uses,mem_filter]
    exact ⟨fun ⟨i,hi,hv,hc⟩ => ⟨i,⟨hi,hc⟩,hv⟩,fun ⟨i,⟨hi,hc⟩,hv⟩ => ⟨i,hi,hv,hc⟩⟩
  have hd : (↑(uses R f c) : Set I).PairwiseDisjoint H := by
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact disjoint_left.mpr fun v hv hv' => hf.proper _ hi _ hj hij
      ⟨v,mem_inter.mpr ⟨hv,hv'⟩⟩ (hi'.trans hj'.symm)
  rw [he,card_biUnion hd]
  simp only [hH,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem column_split (hH : ∀ i, (H i).card = 2) (hf : Legal H D W R f) (c) :
    (column (rest H D R f) c).card + 2 * (uses R f c).card = (column D c).card := by
  have he : column (rest H D R f) c = column D c \ column (used H R f) c := by
    ext
    simp only [mem_column,rest,mem_sdiff]
  have hs : column (used H R f) c ⊆ column D c :=
    fun v hv => mem_column.mpr (used_sub H D W R f hf v (mem_column.mp hv))
  rw [he,← used_column H D W R f hH hf,card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)]

theorem near_rest (h : Near H D W t u w) (hf : Legal H D W R f)
    (hb : ∀ v, degree H R v ≤ b) (hq : ∀ c, (uses R f c).card ≤ q) :
    Near (fun i : ↥Rᶜ => H i.val) (rest H D R f) (fun i => W i.val) t (u+2*q) (w+b) := by
  have hd (v) : (rest H D R f v).card + degree H R v = (D v).card := by
    have hs := used_sub H D W R f hf v
    rw [rest,← used_degree H D W R f hf,card_sdiff_of_subset hs,Nat.sub_add_cancel (card_le_card hs)]
  refine ⟨fun i => h.pair _,?_,?_,?_,?_,?_,?_⟩
  · intro x y hxy
    rw [restricted_card Rᶜ (fun i => x ∈ H i ∧ y ∈ H i)]
    exact (card_le_card (filter_subset_filter _ (subset_univ Rᶜ))).trans (h.cap x y hxy)
  · intro v
    rw [restricted_degree]
    have := hd v
    have := h.balance v
    have := degree_split H R v
    omega
  · intro c
    obtain ⟨he,hs⟩ := h.supply c
    have := column_split H D W R f h.pair hf c
    have := hq c
    constructor <;> omega
  · intro v
    have := hd v
    have := h.vertex v
    have := hb v
    omega
  · intro i
    have := h.row i.val
    omega
  · intro v c hc
    rw [restricted_card Rᶜ (fun i => v ∈ H i ∧ c ∉ W i)]
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ Rᶜ)))
      ((h.incidence v c (mem_sdiff.mp hc).1).trans (Nat.le_add_right _ _))

omit [Fintype V] [Fintype C] in
theorem restore (hf : Legal H D W R f)
    (hg : Exact (fun i : ↥Rᶜ => H i.val) (rest H D R f) (fun i => W i.val)) : Exact H D W := by
  obtain ⟨g,hg,hg',hd⟩ := hg
  let F := fun i => if hi : i ∈ R then f i else g ⟨i,mem_compl.mpr hi⟩
  have hleft (i) (hi : i ∈ R) : F i = f i := dite_eq_left hi
  have hright (i : ↥Rᶜ) : F i.val = g i := dite_eq_right (mem_compl.mp i.property)
  have hsep (i) (hi : i ∈ R) (j : ↥Rᶜ) (v) (hv : v ∈ H i) (hv' : v ∈ H j.val) :
      F i ≠ F j.val := by
    rw [hleft i hi,hright]
    have hh := (hd v (g j)).mpr ⟨j,hv',rfl⟩
    exact fun e => (mem_sdiff.mp hh).2 ((mem_used H).mpr ⟨i,hi,hv,e⟩)
  refine ⟨F,?_,?_,?_⟩
  · intro i
    by_cases hi : i ∈ R
    · rw [hleft i hi]; exact hf.row i hi
    · exact (hright ⟨i,mem_compl.mpr hi⟩).symm ▸ hg ⟨i,mem_compl.mpr hi⟩
  · rintro i j hij ⟨v,hv⟩
    obtain ⟨hvi,hvj⟩ := mem_inter.mp hv
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · rw [hleft _ hi,hleft _ hj]
      exact hf.proper i hi j hj hij ⟨v,hv⟩
    · exact hsep _ hi ⟨j,mem_compl.mpr hj⟩ v hvi hvj
    · exact (hsep _ hj ⟨i,mem_compl.mpr hi⟩ v hvj hvi).symm
    · let a : ↥Rᶜ := ⟨i,mem_compl.mpr hi⟩
      let b : ↥Rᶜ := ⟨j,mem_compl.mpr hj⟩
      change F a.val ≠ F b.val
      rw [hright,hright]
      exact hg' a b (fun e => hij (congrArg Subtype.val e)) ⟨v,hv⟩
  · intro v c
    constructor
    · intro hc
      by_cases hu : c ∈ used H R f v
      · obtain ⟨i,hi,hv,he⟩ := (mem_used H).mp hu
        exact ⟨i,hv,(hleft _ hi).trans he⟩
      · obtain ⟨i,hv,he⟩ := (hd _ _).mp (mem_sdiff.mpr ⟨hc,hu⟩)
        exact ⟨i.val,hv,(hright i).trans he⟩
    · rintro ⟨i,hv,rfl⟩
      by_cases hi : i ∈ R
      · rw [hleft _ hi]; exact hf.valid i hi _ hv
      · let a : ↥Rᶜ := ⟨i,mem_compl.mpr hi⟩
        exact (mem_sdiff.mp ((hd v (F i)).mpr ⟨a,hv,(hright a).symm⟩)).1

/-- Only the vertex tolerance grows by twice the quota. The colour
tolerance grows by at most the maximum number of deleted copies per vertex. -/
theorem remove (h : Near H D W t u w)
    (hb : ∀ v, degree H R v ≤ b) (hq : 0 < q) (hsize : Fintype.card V*b ≤ 2*(q*s))
    (hroom : 3*w + 2*b + s < Fintype.card C) :
    ∃ D' : V → Finset C, Near (fun i : ↥Rᶜ => H i.val) D' (fun i => W i.val)
        t (u+2*q) (w+b) ∧
      (Exact (fun i : ↥Rᶜ => H i.val) D' (fun i => W i.val) → Exact H D W) := by
  have hc := sum_le_sum (s := univ) fun v _ => hb v
  rw [remaining_size H R h.pair,sum_const,Nat.nsmul_eq_mul,card_univ] at hc
  obtain ⟨g,hg,hg'⟩ := quota H D W h R hb hq (s := s) (by omega) hroom
  exact ⟨_,near_rest H D W R g h hg hb hg',restore H D W R g hg⟩

end ListEFL.Demands
end Pruned

section Cutoff
/-! # Removing all copies on low-multiplicity pairs -/
namespace ListEFL.Demands
open Finset Orientation Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t u w b q s k z : ℕ}

def fibre (i : I) : Finset I := univ.filter fun j => H j = H i

def low (t k : ℕ) : Finset I :=
  univ.filter fun i => (fibre H i).card + k ≤ t

omit [Fintype V] [DecidableEq I] in
theorem copies_of_pair (hH : ∀ i, (H i).card = 2) {i : I} {x y : V} (hne : x ≠ y)
    (hx : x ∈ H i) (hy : y ∈ H i) : (fibre H i).card = mult H univ x y := by
  have he (j : I) (h : x ∈ H j) (h' : y ∈ H j) : ({x,y} : Finset V) = H j :=
    eq_of_subset_of_card_le (insert_subset h (singleton_subset_iff.mpr h'))
      (by rw [hH,card_pair hne])
  unfold fibre mult
  congr 1
  refine filter_congr fun j _ => ⟨?_,fun h => (he j h.2.1 h.2.2).symm.trans (he i hx hy)⟩
  intro h
  rw [h]
  exact ⟨hne,hx,hy⟩

omit [DecidableEq I] [Fintype V] in
theorem fibre_cap (hH : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) (i : I) :
    (fibre H i).card ≤ t := by
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp (hH i)
  rw [copies_of_pair H hH hxy (by simp [he]) (by simp [he])]
  exact Reserve.cap H ht _ _ _

omit [DecidableEq I] in
theorem low_degree (h : Near H D W t u w)
    (hz : t * Fintype.card V ≤ Fintype.card C + z)
    (hk : 0 < k) (hb : t*(w+z) ≤ k*b) (x : V) : degree H (low H t k) x ≤ b := by
  have hd (v) : t * Fintype.card V ≤ deg H v + (w+z) := by
    rw [h.balance]
    have := h.vertex v
    omega
  have hp (y) :
      k * mult H (low H t k) x y ≤ t * (t - mult H univ x y) := by
    by_cases he : mult H (low H t k) x y = 0
    · simp [he]
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    obtain ⟨hi,hxy,hx,hy⟩ := mem_filter.mp hi
    have hu := (mem_filter.mp hi).2
    rw [copies_of_pair H h.pair hxy hx hy] at hu
    rw [Nat.mul_comm t (t - _)]
    exact Nat.mul_le_mul (by omega) (Reserve.cap H h.cap _ x y)
  have hh := sum_le_sum (s := univ) fun y _ => hp y
  rw [← mul_sum,← mul_sum,degree_sum H _ h.pair] at hh
  exact Nat.le_of_mul_le_mul_left (hh.trans ((Nat.mul_le_mul_left t
    (deficit H h.pair h.cap hd x)).trans hb)) hk

omit [Fintype V] in
theorem retained (t k : ℕ) (i : ↥(low H t k)ᶜ) :
    (fibre (fun j : ↥(low H t k)ᶜ => H j.val) i).card = (fibre H i.val).card ∧
      t < (fibre H i.val).card + k := by
  have hm := mem_compl.mp i.property
  simp only [low,mem_filter,mem_univ,true_and,not_le] at hm
  refine ⟨?_,hm⟩
  unfold fibre
  rw [restricted_card _ (fun j => H j = H i.val)]
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and,and_iff_right_iff_imp]
  intro he
  apply mem_compl.mpr
  intro hj
  have hu := (mem_filter.mp hj).2
  unfold fibre at hu
  rw [he] at hu
  exact hm.not_ge hu

/-- The paper's two cutoffs are instances of the same finite statement.
The threshold k is measured in missing copies, with the diagonal included
in the comparison to t times the order. -/
theorem prune (h : Near H D W t u w)
    (hz : t * Fintype.card V ≤ Fintype.card C + z)
    (hk : 0 < k) (hb : t*(w+z) ≤ k*b)
    (hq : 0 < q) (hsize : Fintype.card V*b ≤ 2*(q*s))
    (hroom : 3*w + 2*b + s < Fintype.card C) :
    ∃ (J : Type) (_ : Fintype J) (G : J → Finset V) (D' : V → Finset C) (A : J → Finset C),
      Near G D' A t (u+2*q) (w+b) ∧
      (∀ j, t < (fibre G j).card + k ∧ (fibre G j).card ≤ t) ∧
      (Exact G D' A → Exact H D W) := by
  obtain ⟨D',hd,he⟩ := remove H D W _ h (low_degree H D W h hz hk hb) hq hsize hroom
  refine ⟨↥(low H t k)ᶜ,inferInstance,_,D',_,hd,fun i => ?_,he⟩
  rw [(retained H t k i).1]
  exact ⟨(retained H t k i).2,fibre_cap H h.pair h.cap _⟩

end ListEFL.Demands
end Cutoff

section Lattice
/-! # The integer span of allowed triangles

We work in the quotient by the generated subgroup. Differences of two
colour incidences are independent of the vertex and have order dividing
two. This gives the lattice argument even for variable physical targets.
-/
namespace ListEFL.Design
open Finset
variable {I V C G : Type} [DecidableEq V]
  {H : I → Finset V} {L : I → Finset C} {D : C → Finset V}

def Allowed (H : I → Finset V) (L : I → Finset C) (D : C → Finset V)
    (i : I) (c : C) : Prop := c ∈ L i ∧ H i ⊆ D c

/-- An edge from x to z on which both colours may be used. -/
def Joint (H : I → Finset V) (L : I → Finset C) (D : C → Finset V)
    (c d : C) (x z : V) : Prop :=
  x ≠ z ∧ ∃ i, H i = {x,z} ∧ Allowed H L D i c ∧ Allowed H L D i d

structure Rich (H : I → Finset V) (L : I → Finset C) (D : C → Finset V) : Prop where
  pair : ∀ i, (H i).card = 2
  listed : ∀ i, ∃ c, Allowed H L D i c
  triple : ∀ c d e, ∃ x, x ∈ D c ∧ x ∈ D d ∧ x ∈ D e
  joint : ∀ c d x y, x ∈ D c → x ∈ D d → y ∈ D c → y ∈ D d →
    ∃ z, Joint H L D c d x z ∧ Joint H L D c d y z

variable [AddCommGroup G] {a : I → G} {b : V → C → G}

def Relations (H : I → Finset V) (L : I → Finset C) (D : C → Finset V)
    (a : I → G) (b : V → C → G) : Prop :=
  ∀ i c, Allowed H L D i c → a i + (∑ x ∈ H i, b x c) = 0

private theorem opposite (h : Relations H L D a b) {x z : V} {c d : C}
    (hj : Joint H L D c d x z) : b x c - b x d = -(b z c - b z d) := by
  obtain ⟨hne,i,hi,hc,hd⟩ := hj
  have he := add_left_cancel ((h i c hc).trans (h i d hd).symm)
  rw [hi,sum_pair hne,sum_pair hne] at he
  calc
    _ = (b x c + b z c) - b z c - b x d := by abel
    _ = _ := by rw [he]; abel

private theorem independent (hr : Rich H L D) (h : Relations H L D a b)
    {c d : C} {x y : V} (hx : x ∈ D c) (hx' : x ∈ D d)
    (hy : y ∈ D c) (hy' : y ∈ D d) : b x c - b x d = b y c - b y d := by
  obtain ⟨z,hz,hz'⟩ := hr.joint c d x y hx hx' hy hy'
  exact (opposite h hz).trans (opposite h hz').symm

/-- Every solution to the triangle relations splits into vertex terms and
colour terms killed by doubling, on the prescribed incidences. -/
theorem split [Nonempty C] (hr : Rich H L D) (h : Relations H L D a b) :
    ∃ (r : V → G) (q : C → G), (∀ c, q c + q c = 0) ∧
      ∀ c, ∀ x ∈ D c, b x c = r x + q c := by
  classical
  let e := Classical.arbitrary C
  have hex (c : C) : ∃ x, x ∈ D c ∧ x ∈ D e := by
    obtain ⟨x,hx,hy,_⟩ := hr.triple c e e
    exact ⟨x,hx,hy⟩
  choose w hw hw' using hex
  let q := fun c => b (w c) c - b (w c) e
  have hq (c : C) {x : V} (hx : x ∈ D c) (hx' : x ∈ D e) :
      b x c - b x e = q c := independent hr h hx hx' (hw c) (hw' c)
  have h2 (c : C) : q c + q c = 0 := by
    obtain ⟨z,hj,_⟩ := hr.joint c e (w c) (w c) (hw c) (hw' c) (hw c) (hw' c)
    have hneg : q c = -(b z c - b z e) := opposite h hj
    obtain ⟨_,i,hi,hc,he⟩ := hj
    have hz : z ∈ H i := by simp [hi]
    rw [hq c (hc.2 hz) (he.2 hz)] at hneg
    exact eq_neg_iff_add_eq_zero.mp hneg
  have hd (c d : C) {x : V} (hx : x ∈ D c) (hx' : x ∈ D d) :
      b x c - b x d = q c - q d := by
    obtain ⟨y,hy,hy',hy''⟩ := hr.triple c d e
    rw [independent hr h hx hx' hy hy', ← hq c hy hy'', ← hq d hy' hy'']
    abel
  have he (x : V) : ∃ r, ∀ c, x ∈ D c → b x c = r + q c := by
    by_cases hs : ∃ d, x ∈ D d
    · obtain ⟨d,hd'⟩ := hs
      refine ⟨b x d - q d,fun c hc => ?_⟩
      calc
        _ = (b x c - b x d) + b x d := (sub_add_cancel _ _).symm
        _ = _ := by rw [hd c d hc hd']; abel
    · exact ⟨0,fun c hc => False.elim (hs ⟨c,hc⟩)⟩
  choose r hr' using he
  exact ⟨r,q,h2,fun c x hx => hr' x c hx⟩

variable [Fintype V] [Fintype I] [Fintype C]

omit [Fintype C] in
theorem sum_degrees (H : I → Finset V) (m : I → ℕ) (r : V → G) :
    (∑ i, m i • (∑ x ∈ H i, r x)) =
      ∑ x, (∑ i ∈ univ.filter (fun i => x ∈ H i), m i) • r x := by
  have hi (i : I) : m i • (∑ x ∈ H i, r x) =
      ∑ x, if x ∈ H i then m i • r x else 0 := by
    rw [sum_ite_mem,univ_inter,smul_sum]
  simp_rw [hi]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [← sum_filter, sum_smul]

variable [Nonempty C]

theorem target_zero (hr : Rich H L D) (h : Relations H L D a b) (m : I → ℕ)
    (deg : ∀ x, (∑ i ∈ univ.filter (fun i => x ∈ H i), m i) =
      (univ.filter fun c => x ∈ D c).card)
    (par : ∀ c, (D c).card % 2 = 0) :
    (∑ i, m i • a i) + (∑ c, ∑ x ∈ D c, b x c) = 0 := by
  obtain ⟨r,q,hq,hb⟩ := split hr h
  have hc (c : C) : (∑ x ∈ D c, b x c) = ∑ x ∈ D c, r x := by
    have he : (D c).card • q c = 0 := by
      have hm : (D c).card = (D c).card / 2 * 2 := by have := par c; omega
      rw [hm,mul_smul,two_nsmul,hq,smul_zero]
    rw [sum_congr rfl (hb c),sum_add_distrib,sum_const,he,add_zero]
  have ha (i : I) : a i + (∑ x ∈ H i, r x) = 0 := by
    obtain ⟨c,hc⟩ := hr.listed i
    have he := h i c hc
    rw [sum_congr rfl (fun x hx => hb c x (hc.2 hx)),sum_add_distrib,sum_const,
      hr.pair,two_nsmul,hq,add_zero] at he
    exact he
  have he : (∑ i, m i • (∑ x ∈ H i, r x)) = (∑ c, ∑ x ∈ D c, r x) := by
    rw [sum_degrees]
    simp_rw [deg]
    simpa using (sum_degrees D (fun _ => 1) r).symm
  simp_rw [hc]
  rw [← he,← sum_add_distrib]
  exact sum_eq_zero fun i _ => by rw [← smul_add,ha,smul_zero]

/-- The generated additive subgroup is the integer span of the allowed
triangles. In the coordinate group, take a and b to be the basis vectors
for physical edges and required incidences respectively. -/
theorem lattice (hr : Rich H L D) (a : I → G) (b : V → C → G) (m : I → ℕ)
    (deg : ∀ x, (∑ i ∈ univ.filter (fun i => x ∈ H i), m i) =
      (univ.filter fun c => x ∈ D c).card)
    (par : ∀ c, (D c).card % 2 = 0) :
    (∑ i, m i • a i) + (∑ c, ∑ x ∈ D c, b x c) ∈
      AddSubgroup.closure {g | ∃ i c, Allowed H L D i c ∧ g = a i + ∑ x ∈ H i, b x c} := by
  let K := AddSubgroup.closure {g | ∃ i c, Allowed H L D i c ∧ g = a i + ∑ x ∈ H i, b x c}
  let π := QuotientAddGroup.mk' K
  have h : Relations H L D (fun i => π (a i)) (fun x c => π (b x c)) := by
    intro i c hc
    rw [← map_sum,← map_add]
    apply (QuotientAddGroup.eq_zero_iff (N := K) _).mpr
    exact AddSubgroup.subset_closure ⟨i,c,hc,rfl⟩
  apply (QuotientAddGroup.eq_zero_iff (N := K) _).mp
  change π _ = 0
  simp only [map_add,map_sum,map_nsmul]
  exact target_zero hr h m deg par

end ListEFL.Design
end Lattice

section Density
/-! # Local density implies the integer-span condition -/
namespace ListEFL.Design
open Finset
variable {V C I : Type} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {H : I → Finset V} {L : I → Finset C} {D : C → Finset V}

private theorem avoid {X : Type} [DecidableEq X] [Fintype X]
    {A B E F : Finset X} {k : ℕ} (hk : 4*k < Fintype.card X)
    (ha : A.card ≤ k) (hb : B.card ≤ k) (he : E.card ≤ k) (hf : F.card ≤ k) :
    ∃ x, x ∉ A ∧ x ∉ B ∧ x ∉ E ∧ x ∉ F := by
  by_contra! h
  have hu : univ ⊆ (A ∪ B) ∪ (E ∪ F) := by
    intro x _
    simp only [mem_union]
    specialize h x
    tauto
  have ht := card_le_card hu
  rw [card_univ] at ht
  have := card_union_le A B
  have := card_union_le E F
  have := card_union_le (A ∪ B) (E ∪ F)
  omega

/-- B x c is any exceptional set containing the vertices y for which xy
does not admit c. This bound is only imposed at prescribed incidences. -/
theorem rich_of_dense {k r : ℕ} (B : V → C → Finset V)
    (hv : 4*k < Fintype.card V) (hc : 4*r < Fintype.card C)
    (hp : ∀ i, (H i).card = 2) (hi : Function.Injective H)
    (hr : ∀ i, (univ \ L i).card ≤ r)
    (hx : ∀ x, (univ.filter fun c => x ∉ D c).card ≤ r)
    (hd : ∀ c, (univ \ D c).card ≤ k)
    (hb : ∀ c, ∀ x ∈ D c, (B x c).card ≤ k)
    (he : ∀ c, ∀ x ∈ D c, ∀ y ∉ B x c, ∃ i, H i = {x,y} ∧ Allowed H L D i c) :
    Rich H L D := by
  refine ⟨hp,?_,?_,?_⟩
  · intro i
    obtain ⟨x,y,_,hxy⟩ := card_eq_two.mp (hp i)
    obtain ⟨c,hl,h₁,h₂,_⟩ := avoid hc (hr i) (hx x) (hx y) (hx y)
    simp only [mem_sdiff,mem_univ,true_and,mem_filter,not_not] at hl h₁ h₂
    refine ⟨c,hl,?_⟩
    rw [hxy]
    exact insert_subset h₁ (singleton_subset_iff.mpr h₂)
  · intro c d e
    obtain ⟨x,h₁,h₂,h₃,_⟩ := avoid hv (hd c) (hd d) (hd e) (hd e)
    simp only [mem_sdiff,mem_univ,true_and,not_not] at h₁ h₂ h₃
    exact ⟨x,h₁,h₂,h₃⟩
  · intro c d x y hxc hxd hyc hyd
    obtain ⟨z,h₁,h₂,h₃,h₄⟩ := avoid hv (hb c x hxc) (hb d x hxd) (hb c y hyc) (hb d y hyd)
    have joint (v : V) (hvc : v ∈ D c) (hvd : v ∈ D d)
        (h₁ : z ∉ B v c) (h₂ : z ∉ B v d) : Joint H L D c d v z := by
      obtain ⟨i,hi',hc⟩ := he c v hvc z h₁
      obtain ⟨j,hj',hd⟩ := he d v hvd z h₂
      have hne : v ≠ z := by
        intro h
        have hh := hp i
        simp [hi',h] at hh
      have hij := hi (hj'.trans hi'.symm)
      subst j
      exact ⟨hne,i,hi',hc,hd⟩
    exact ⟨z,joint x hxc hxd h₁ h₂,joint y hyc hyd h₃ h₄⟩

end ListEFL.Design
end Density

section Decomposition
/-! # Passing from a nonnegative decomposition to a list colouring

The physical target can vary from edge to edge. On each physical edge we
assign its selected colours bijectively to the labelled copies.
-/
namespace ListEFL.Design
open Finset
variable {V C I J : Type} [DecidableEq V] [DecidableEq C] [Fintype I] [Fintype C]
  {H : I → Finset V} {L : I → Finset C} {D : C → Finset V} {m : I → ℕ}

def Decomposition (H : I → Finset V) (L : I → Finset C) (D : C → Finset V)
    (m : I → ℕ) (w : I → C → ℕ) : Prop :=
  (∀ i c, 0 < w i c → c ∈ L i) ∧ (∀ i, ∑ c, w i c = m i) ∧
    ∀ x c, (∑ i ∈ univ.filter (fun i => x ∈ H i), w i c) = if x ∈ D c then 1 else 0

/-- Unit incidence targets force every coefficient to be binary. -/
theorem supports {w : I → C → ℕ} (hp : ∀ i, (H i).Nonempty)
    (hw : Decomposition H L D m w) :
    ∃ X : I → Finset C, (∀ i, X i ⊆ L i ∧ (X i).card = m i) ∧
      ∀ x c, (univ.filter fun i => x ∈ H i ∧ c ∈ X i).card =
        if x ∈ D c then 1 else 0 := by
  let X := fun i => univ.filter (fun c => 0 < w i c)
  have h (i c) : w i c = if c ∈ X i then 1 else 0 := by
    obtain ⟨x,hx⟩ := hp i
    have ht := single_le_sum (f := fun j => w j c) (fun j _ => Nat.zero_le _)
      (show i ∈ univ.filter (fun j => x ∈ H j) from mem_filter.mpr ⟨mem_univ _,hx⟩)
    rw [hw.2.2] at ht
    simp only [X,mem_filter,mem_univ,true_and]
    split_ifs at * <;> omega
  refine ⟨X,fun i => ⟨fun c hc => hw.1 i c (mem_filter.mp hc).2,?_⟩,?_⟩
  · rw [← hw.2.1 i]
    simp_rw [h]
    rw [sum_ite_mem,univ_inter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
  · intro x c
    rw [← hw.2.2 x c]
    simp_rw [h]
    rw [← sum_filter,filter_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_one]

variable [Fintype J] [DecidableEq I]

/-- This includes the simple case and the intersection lists for parallel copies. -/
theorem assign {w : I → C → ℕ} (hp : ∀ i, (H i).Nonempty)
    (hw : Decomposition H L D m w) (p : J → I)
    (hm : ∀ i, (univ.filter fun j => p j = i).card = m i) :
    ∃ f : J → C, (∀ j, f j ∈ L (p j)) ∧
      (∀ j k, j ≠ k → (H (p j) ∩ H (p k)).Nonempty → f j ≠ f k) ∧
      ∀ x c, x ∈ D c ↔ ∃ j, x ∈ H (p j) ∧ f j = c := by
  obtain ⟨X,hX,hcol⟩ := supports hp hw
  let U := fun i => univ.filter (fun j => p j = i)
  let e (i) : ↥(U i) ≃ ↥(X i) := equivOfCardEq ((hm i).trans (hX i).2.symm)
  let f (j : J) := (e (p j) ⟨j,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩).val
  have hf (j : J) : f j ∈ X (p j) := (e (p j) ⟨j,_⟩).property
  have hf' (i : I) (j : ↥(U i)) : f j.val = (e i j).val := by
    obtain ⟨j,hj⟩ := j
    have he := (mem_filter.mp hj).2
    subst i
    rfl
  refine ⟨f,fun j => (hX _).1 (hf j),?_,?_⟩
  · rintro j k hjk ⟨x,hx⟩ heq
    obtain ⟨hx,hy⟩ := mem_inter.mp hx
    have hle : (univ.filter fun i => x ∈ H i ∧ f j ∈ X i).card ≤ 1 := by
      rw [hcol]; split <;> omega
    have he : p j = p k := card_le_one.mp hle _ (mem_filter.mpr ⟨mem_univ _,hx,hf j⟩)
      _ (mem_filter.mpr ⟨mem_univ _,hy,heq.symm ▸ hf k⟩)
    let j' : ↥(U (p k)) := ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    let k' : ↥(U (p k)) := ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have h' : (e _ j').val = (e _ k').val :=
      (hf' _ j').symm.trans (heq.trans (hf' _ k'))
    exact hjk (congrArg Subtype.val ((e _).injective (Subtype.ext h')))
  · intro x c
    constructor
    · intro hx
      have h := hcol x c
      rw [ite_eq_left hx] at h
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (univ.filter fun i => x ∈ H i ∧ c ∈ X i).card)
      obtain ⟨hi,hi'⟩ := (mem_filter.mp hi).2
      obtain ⟨j,hj⟩ := (e i).surjective ⟨c,hi'⟩
      exact ⟨j.val,by rw [(mem_filter.mp j.property).2]; exact hi,
        (hf' i j).trans (congrArg Subtype.val hj)⟩
    · rintro ⟨j,hj,rfl⟩
      have h : 0 < (univ.filter fun i => x ∈ H i ∧ f j ∈ X i).card :=
        card_pos.mpr ⟨p j,mem_filter.mpr ⟨mem_univ _,hj,hf j⟩⟩
      rw [hcol] at h
      split at h <;> simp_all only [lt_self_iff_false]

end ListEFL.Design
end Decomposition

section Support
/-! # Simple support, common lists and labelled copies (Section 8.3) -/
namespace ListEFL.Demands
open Finset Orientation Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t u w b q s k z : ℕ}

/-- The row tolerance is kept separate because intersecting t lists
can multiply only this tolerance by t. -/
structure Simple (t u w r : ℕ) : Prop where
  pair : ∀ i, (H i).card = 2
  inj : Function.Injective H
  balance : ∀ v, t * deg H v = (D v).card
  supply : ∀ c, (column D c).card % 2 = 0 ∧ Fintype.card V ≤ (column D c).card + u
  vertex : ∀ v, Fintype.card C ≤ (D v).card + w
  row : ∀ i, Fintype.card C ≤ (W i).card + r
  incidence : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w

abbrev Pairs := ↥(univ.image H)

def proj (i : I) : Pairs H := ⟨H i,mem_image_of_mem H (mem_univ _)⟩

def copies (a : Pairs H) := univ.filter fun i => proj H i = a

def common (a : Pairs H) : Finset C := ((copies H a).biUnion fun i => (W i)ᶜ)ᶜ

omit [Fintype V] [DecidableEq I] in
theorem common_mem (a : Pairs H) (c : C) :
    c ∈ common H W a ↔ ∀ i, proj H i = a → c ∈ W i := by
  simp [common,copies]

omit [Fintype V] [DecidableEq I] in
theorem count_copies (ht : ∀ i, (fibre H i).card = t) (a : Pairs H) :
    (copies H a).card = t := by
  obtain ⟨i,_,hi⟩ := mem_image.mp a.property
  have he : copies H a = fibre H i := by
    ext j
    simp only [copies,fibre,mem_filter,mem_univ,true_and,Subtype.ext_iff,proj,hi]
  exact (congrArg Finset.card he).trans (ht i)

omit [Fintype V] [DecidableEq I] in
theorem degree_proj (ht : ∀ i, (fibre H i).card = t) (v : V) :
    t * deg (fun a : Pairs H => a.val) v = deg H v := by
  let S := univ.filter fun a : Pairs H => v ∈ a.val
  calc
    _ = ∑ _a ∈ S, t := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]; rfl
    _ = ∑ a ∈ S, (copies H a).card := sum_congr rfl fun a _ => (count_copies H ht a).symm
    _ = _ := by
      unfold copies
      rw [sum_card_fiberwise_eq_card_filter]
      simp only [S,mem_filter,mem_univ,true_and,proj,deg]

omit [DecidableEq I] in
theorem collapse (h : Near H D W t u w) (ht : ∀ i, (fibre H i).card = t) :
    Simple (fun a : Pairs H => a.val) D (common H W) t u w (t*w) := by
  refine ⟨?_,Subtype.val_injective,fun v => (degree_proj H ht v).trans (h.balance v),
    h.supply,h.vertex,?_,?_⟩
  · intro a
    obtain ⟨i,_,hi⟩ := mem_image.mp a.property
    rw [← hi,h.pair]
  · intro a
    have hh (i) (_ : i ∈ copies H a) : (W i)ᶜ.card ≤ w := by
      rw [card_compl]
      have := h.row i
      omega
    have hu := card_biUnion_le.trans (sum_le_sum hh)
    rw [sum_const,Nat.nsmul_eq_mul,count_copies H ht] at hu
    rw [common,card_compl]
    omega
  · intro v c hc
    let S := univ.filter fun i => v ∈ H i ∧ c ∉ W i
    refine le_trans (card_le_card (t := S.image (proj H)) ?_)
      (card_image_le.trans (h.incidence v c hc))
    intro a ha
    obtain ⟨hv,hm⟩ := (mem_filter.mp ha).2
    rw [common_mem] at hm
    push Not at hm
    obtain ⟨i,hi,hh⟩ := hm
    have hv' : v ∈ (proj H i).val := hi.symm ▸ hv
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hv',hh⟩,hi⟩

omit [DecidableEq I] in
theorem lift_copies (h : Near H D W t u w) (ht : ∀ i, (fibre H i).card = t)
    {a : Pairs H → C → ℕ}
    (ha : Design.Decomposition (fun e : Pairs H => e.val) (common H W)
      (column D) (fun _ => t) a) : Exact H D W := by
  have hs := collapse H D W h ht
  obtain ⟨f,hf,hp,hd⟩ := Design.assign
    (fun e => card_pos.mp (by rw [hs.pair]; decide)) ha (proj H) (count_copies H ht)
  exact ⟨f,fun i => (common_mem H W _ _).mp (hf i) i rfl,hp,
    fun v c => mem_column.symm.trans (hd v c)⟩

omit [DecidableEq I] in
theorem simple_of_one (h : Near H D W 1 u w) : Simple H D W 1 u w w := by
  refine ⟨h.pair,?_,fun v => (one_mul _).trans (h.balance v),
    h.supply,h.vertex,h.row,h.incidence⟩
  intro i j he
  exact card_le_one.mp (fibre_cap H h.pair h.cap i)
    _ (mem_filter.mpr ⟨mem_univ _,rfl⟩) _ (mem_filter.mpr ⟨mem_univ _,he.symm⟩)

end ListEFL.Demands
end Support

section Signed
/-! # Integer coefficients for the permitted triangles -/
namespace ListEFL.Design
open Finset

variable {I V C : Type} [Fintype I] [Fintype V] [Fintype C] [DecidableEq V]
  (H : I → Finset V) (L : I → Finset C) (D : C → Finset V)

/-- Every row has its prescribed sum. Every incidence has multiplicity
one or zero. The coefficients can have either sign. -/
def Signed (m : I → ℕ) (w : I → C → ℤ) : Prop :=
  (∀ i c, w i c ≠ 0 → Allowed H L D i c) ∧
  (∀ i, ∑ c, w i c = (m i : ℤ)) ∧
  ∀ v c, (∑ i ∈ univ.filter (fun i => v ∈ H i), w i c) = if v ∈ D c then 1 else 0

private abbrev Coord (I V C : Type) := (I ⊕ (V × C)) → ℤ

variable [DecidableEq I] [DecidableEq C]

private def edgeVec (i : I) : Coord I V C
  | .inl j => if i = j then 1 else 0
  | .inr _ => 0

private def flagVec (x : V) (c : C) : Coord I V C
  | .inl _ => 0
  | .inr (v,d) => if x = v then (if c = d then 1 else 0) else 0

private def expressed (z : Coord I V C) : Prop :=
  ∃ w : I → C → ℤ, (∀ i c, w i c ≠ 0 → Allowed H L D i c) ∧
    (∀ i, ∑ c, w i c = z (.inl i)) ∧
    ∀ v c, (∑ i ∈ univ.filter (fun i => v ∈ H i), w i c) = z (.inr (v,c))

omit [Fintype V] in
private theorem extract (z : Coord I V C)
    (hz : z ∈ AddSubgroup.closure {g | ∃ i c, Allowed H L D i c ∧
      g = edgeVec i + ∑ v ∈ H i, flagVec v c}) : expressed H L D z := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨i,c,hc,rfl⟩ := hz
    let w (j : I) (d : C) : ℤ := if i = j then (if c = d then 1 else 0) else 0
    refine ⟨w,?_,?_,?_⟩
    · intro j d hw
      by_cases hj : i = j
      · by_cases hd : c = d
        · exact hj ▸ hd ▸ hc
        · simp [w,hd] at hw
      · simp [w,hj] at hw
    · intro j
      by_cases hj : i = j <;> simp [w,hj,edgeVec,flagVec,sum_apply]
    · intro v d
      by_cases hd : c = d <;> simp [w,hd,edgeVec,flagVec,sum_apply]
  | zero => exact ⟨fun _ _ => 0,by simp,by simp,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,ha',ha''⟩ := hx
    obtain ⟨b,hb,hb',hb''⟩ := hy
    refine ⟨fun i c => a i c + b i c,?_,?_,?_⟩
    · intro i c h
      by_cases h' : a i c = 0
      · exact hb i c (by simpa only [h',zero_add] using h)
      · exact ha i c h'
    · intro i
      rw [sum_add_distrib,ha',hb',Pi.add_apply]
    · intro v c
      rw [sum_add_distrib,ha'',hb'',Pi.add_apply]
  | neg x _ hx =>
    obtain ⟨a,ha,ha',ha''⟩ := hx
    exact ⟨fun i c => -a i c,fun i c hi => ha i c (by simpa using hi),
      fun i => by rw [sum_neg_distrib,ha',Pi.neg_apply],
      fun v c => by rw [sum_neg_distrib,ha'',Pi.neg_apply]⟩

omit [DecidableEq I] [DecidableEq C] in
theorem signed_of_rich [Nonempty C] (hr : Rich H L D) (m : I → ℕ)
    (deg : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), m i) =
      (univ.filter fun c => v ∈ D c).card)
    (par : ∀ c, (D c).card % 2 = 0) :
    ∃ w, Signed H L D m w := by
  classical
  obtain ⟨w,hw,hrow,hcol⟩ := extract H L D _
    (lattice hr (edgeVec (V := V) (C := C)) flagVec m deg par)
  refine ⟨w,hw,fun i => ?_,fun v c => ?_⟩
  · rw [hrow]
    simp [sum_apply,edgeVec,flagVec]
  · rw [hcol]
    simp only [Pi.add_apply,sum_apply,Pi.smul_apply,flagVec,edgeVec,smul_zero,sum_const_zero,
      zero_add,sum_ite_eq']
    rw [sum_eq_single c]
    · simp
    · intro d _ hd
      simp [hd]
    · simp

omit [Fintype V] [DecidableEq I] [DecidableEq C] in
theorem of_nonnegative {m : I → ℕ} {w : I → C → ℤ}
    (hw : Signed H L D m w) (hn : ∀ i c, 0 ≤ w i c) :
    Decomposition H L D m (fun i c => (w i c).toNat) := by
  refine ⟨fun i c hp => (hw.1 i c (by intro he; simp [he] at hp)).1,?_,?_⟩
  · intro i
    apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_sum]
    simp_rw [Int.toNat_of_nonneg (hn _ _)]
    exact hw.2.1 i
  · intro v c
    apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_sum]
    simp_rw [Int.toNat_of_nonneg (hn _ _)]
    rw [hw.2.2]
    split <;> rfl

end ListEFL.Design
end Signed

section Links
/-! # Counts of extensions at the two kinds of faces -/
namespace ListEFL.Demands
open Finset Orientation Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t u w b q s k z : ℕ}

variable {r : ℕ}

def names (i : I) : Finset C := (W i).filter fun c => H i ⊆ column D c

def incident (v : V) (c : C) : Finset I :=
  univ.filter fun i => v ∈ H i ∧ c ∈ names H D W i

noncomputable def link (v : V) (c : C) : Finset V := by
  classical
  exact univ.filter fun y => ∃ i, H i = {v,y} ∧ c ∈ names H D W i

omit [DecidableEq I] [Fintype C] in
theorem mem_link {x y : V} {c : C} :
    y ∈ link H D W x c ↔ ∃ i, H i = {x,y} ∧ c ∈ names H D W i := by
  classical
  simp [link]

omit [DecidableEq I] [Fintype I] [Fintype C] in
theorem mem_names {i : I} {c : C} :
    c ∈ names H D W i ↔ Design.Allowed H W (column D) i c := mem_filter

omit [DecidableEq I] in
theorem names_bound (h : Simple H D W t u w r) (i : I) :
    (names H D W i)ᶜ.card ≤ r+2*w := by
  obtain ⟨x,y,_,he⟩ := card_eq_two.mp (h.pair i)
  have hs : (names H D W i)ᶜ ⊆ (W i)ᶜ ∪ ((D x)ᶜ ∪ (D y)ᶜ) := by
    intro c hc
    by_contra hn
    simp only [mem_union,mem_compl,not_or,not_not] at hn
    apply mem_compl.mp hc
    apply mem_filter.mpr
    rw [he]
    exact ⟨hn.1,insert_subset (mem_column.mpr hn.2.1) (singleton_subset_iff.mpr
      (mem_column.mpr hn.2.2))⟩
  refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
  have hu := card_union_le (D x)ᶜ (D y)ᶜ
  rw [card_compl,card_compl] at hu
  rw [card_compl]
  have := h.vertex x
  have := h.vertex y
  have := h.row i
  omega

omit [Fintype I] [Fintype V] [DecidableEq I] in
theorem opposite_end (hp : ∀ i, (H i).card = 2) (hi : Function.Injective H) (v : V) :
    ∃ f : I → V, (∀ i, v ∈ H i → H i = {v,f i} ∧ v ≠ f i) ∧
      ∀ i j, v ∈ H i → v ∈ H j → f i = f j → i = j := by
  have he (i) : ∃ y, v ∈ H i → H i = {v,y} ∧ v ≠ y := by
    by_cases hv : v ∈ H i
    · have hs : ((H i).erase v).card = 1 := by rw [card_erase_of_mem hv,hp]
      obtain ⟨y,hy⟩ := card_eq_one.mp hs
      refine ⟨y,fun _ => ⟨?_,?_⟩⟩
      · rw [← hy,insert_erase hv]
      · exact (mem_erase.mp (show y ∈ (H i).erase v by simp [hy])).1.symm
    · exact ⟨v,fun h => (hv h).elim⟩
  choose f hf using he
  exact ⟨f,hf,fun i j hvi hvj hij => hi (by rw [(hf _ hvi).1,(hf _ hvj).1,hij])⟩

omit [DecidableEq I] in
theorem link_count (h : Simple H D W t u w r) (v : V) (c : C) :
    (link H D W v c).card = (incident H D W v c).card := by
  obtain ⟨f,hf,hf'⟩ := opposite_end H h.pair h.inj v
  symm
  refine card_bij (fun i _ => f i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hv,hc⟩ := (mem_filter.mp hi).2
    exact (mem_link H D W).mpr ⟨i,(hf i hv).1,hc⟩
  · intro i hi j hj
    exact hf' i j (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
  · intro y hy
    obtain ⟨i,hi,hc⟩ := (mem_link H D W).mp hy
    have hv : v ∈ H i := by simp [hi]
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,hv,hc⟩,?_⟩
    obtain ⟨he,hne⟩ := hf i hv
    have hm : f i ∈ H i := by rw [he]; simp
    rw [hi] at hm
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne.symm)

omit [DecidableEq I] in
theorem link_bound (h : Simple H D W t u w r)
    (ht : 0 < t) (hz : t*Fintype.card V ≤ Fintype.card C + z)
    (v : V) (c : C) (hc : c ∈ D v) :
    (link H D W v c)ᶜ.card ≤ z + 2*w + u := by
  classical
  obtain ⟨f,hf,hf'⟩ := opposite_end H h.pair h.inj v
  let A := univ.filter fun i => v ∈ H i ∧ c ∉ W i
  let B := univ.filter fun i => v ∈ H i ∧ f i ∉ column D c
  have hB : B.card ≤ u := by
    have hi : Set.InjOn f ↑B := fun i hi j hj =>
      hf' i j (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1
    have hb : B.card ≤ (column D c)ᶜ.card := card_le_card_of_injOn f
      (fun i hi => mem_compl.mpr (mem_filter.mp hi).2.2) hi
    rw [card_compl] at hb
    have := (h.supply c).2
    omega
  have hsub : (univ.filter fun i => v ∈ H i) ⊆ incident H D W v c ∪ (A ∪ B) := by
    intro i hi
    have hv := (mem_filter.mp hi).2
    by_cases hw : c ∈ W i
    · by_cases he : f i ∈ column D c
      · apply mem_union_left
        refine mem_filter.mpr ⟨mem_univ _,hv,mem_filter.mpr ⟨hw,?_⟩⟩
        rw [(hf _ hv).1]
        exact insert_subset (mem_column.mpr hc) (singleton_subset_iff.mpr he)
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv,he⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv,hw⟩))
  have hd : deg H v ≤ (incident H D W v c).card + (w+u) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      ((card_union_le _ _).trans (Nat.add_le_add (h.incidence _ _ hc) hB)) _))
  have hv : Fintype.card V ≤ deg H v + (z+w) := by
    apply Nat.le_of_mul_le_mul_left _ ht
    rw [Nat.mul_add,h.balance]
    have := h.vertex v
    have := Nat.le_mul_of_pos_left (z+w) ht
    omega
  rw [card_compl,link_count H D W h]
  omega

end ListEFL.Demands
end Links

section DesignInput
/-! # Finite labelled triangle instances for constant physical targets -/
namespace ListEFL.Demands
open Finset Orientation Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t u w b q s k z : ℕ}

variable {r e : ℕ}

omit [DecidableEq I] in
theorem rich (h : Simple H D W t u w r)
    (ht : 0 < t) (hz : t*Fintype.card V ≤ Fintype.card C + z)
    (hv : 4*(z+2*w+u) < Fintype.card V) (hc : 4*(r+w) < Fintype.card C) :
    Design.Rich H W (column D) := by
  refine Design.rich_of_dense (fun x c => (link H D W x c)ᶜ) hv hc h.pair h.inj ?_ ?_ ?_ ?_ ?_
  · intro i
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := h.row i
    omega
  · intro v
    have he : (univ.filter fun c => v ∉ column D c) = (D v)ᶜ := by
      ext
      simp
    rw [he,card_compl]
    have := h.vertex v
    omega
  · intro c
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := (h.supply c).2
    omega
  · exact fun c v he => link_bound H D W h ht hz v c (mem_column.mp he)
  · intro c v _ y hy
    obtain ⟨i,he,hi⟩ := (mem_link H D W).mp (by simpa using hy)
    exact ⟨i,he,(mem_names H D W).mp hi⟩

omit [DecidableEq I] in
theorem signed (h : Simple H D W t u w r)
    (ht : 0 < t) (hz : t*Fintype.card V ≤ Fintype.card C + z)
    (hv : 4*(z+2*w+u) < Fintype.card V) (hc : 4*(r+w) < Fintype.card C) :
    ∃ a, Design.Signed H W (column D) (fun _ => t) a := by
  let _ : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  refine Design.signed_of_rich H W (column D) (rich H D W h ht hz hv hc)
    _ ?_ (fun c => (h.supply c).1)
  intro v
  have he : (univ.filter fun c => v ∈ column D c) = D v := by ext; simp
  rw [he,← h.balance,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  rfl

/-- The error e bounds both types of missing extension and the discrepancy
in class size. All rows of the integer matrix have the same target t. -/
structure Input (t e : ℕ) : Prop where
  pair : ∀ i, (H i).card = 2
  inj : Function.Injective H
  lower : t * Fintype.card V ≤ Fintype.card C + e
  upper : Fintype.card C ≤ t * Fintype.card V + e
  vertex : ∀ x, (D x)ᶜ.card ≤ e
  colour : ∀ c, (column D c)ᶜ.card ≤ e
  physical : ∀ i, (names H D W i)ᶜ.card ≤ e
  flag : ∀ x, ∀ c ∈ D x, (link H D W x c)ᶜ.card ≤ e
  lattice : ∃ a, Design.Signed H W (column D) (fun _ => t) a

omit [DecidableEq I] in
theorem prepare (h : Simple H D W t u w r)
    (ht : 0 < t) (hz : t*Fintype.card V ≤ Fintype.card C + z)
    (hz' : Fintype.card C ≤ t*Fintype.card V + z)
    (hv : 4*(z+2*w+u) < Fintype.card V) (hc : 4*(r+w) < Fintype.card C)
    (he : z + r + 2*w + u ≤ e) : Input H D W t e := by
  refine ⟨h.pair,h.inj,by omega,by omega,?_,?_,?_,?_,signed H D W h ht hz hv hc⟩
  · intro x
    rw [card_compl]
    have := h.vertex x
    omega
  · intro c
    rw [card_compl]
    have := (h.supply c).2
    omega
  · intro i
    exact (names_bound H D W h i).trans (by omega)
  · intro x c hx
    exact (link_bound H D W h ht hz x c hx).trans (by omega)

/-- The outstanding integral design conclusion at specified finite
parameters. This proposition makes no reference to a list colouring. -/
def Integral (V : Type) [Fintype V] [DecidableEq V] (t N e : ℕ) : Prop :=
  ∀ (I C : Type) [Fintype I] [Fintype C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C),
    Fintype.card C = N → Input H D W t e →
    ∃ a, Design.Decomposition H W (column D) (fun _ => t) a

variable {N : ℕ}

/-- No copy removal is needed for t = 1. -/
theorem simple_of_integral
    (hi : Integral V 1 N e)
    (hz : Fintype.card V ≤ N + z) (hz' : N ≤ Fintype.card V + z)
    (hv : 4*(z+2*w+u) < Fintype.card V) (hc : 4*(w+w) < N)
    (he : z + w + 2*w + u ≤ e) : Dense V 1 N u w := by
  intro J B _ _ _ G A L hn hp hm hd hs hx hr hb
  subst N
  have h : Near G A L 1 u w := ⟨hp,hm,hd,hs,hx,hr,hb⟩
  obtain ⟨a,ha⟩ := hi _ _ _ _ _ rfl (prepare G A L (simple_of_one G A L h) (by decide)
    (by simpa using hz) (by simpa using hz') hv hc he)
  classical
  obtain ⟨f,hf,hp',hd'⟩ := Design.assign (fun i => card_pos.mp (by rw [hp]; decide))
    ha id (fun i => card_eq_one.mpr ⟨i,by ext; simp⟩)
  exact ⟨f,hf,hp',fun v c => mem_column.symm.trans (hd' v c)⟩

/-- Sections 8.2 and 8.3, with the nonnegative design conclusion as
the sole remaining theorem input. All numerical conditions are explicit. -/
theorem fixed_of_integral
    (hi : Integral V t N e) (ht : 0 < t)
    (hz : t*Fintype.card V ≤ N + z) (hz' : N ≤ t*Fintype.card V + z)
    (hb : t*(w+z) ≤ b)
    (hq : 0 < q) (hsize : Fintype.card V*b ≤ 2*(q*s))
    (hroom : 3*w + 2*b + s < N)
    (hv : 4*(z+2*(w+b)+(u+2*q)) < Fintype.card V)
    (hc : 4*(t*(w+b)+(w+b)) < N)
    (he : z + t*(w+b) + 2*(w+b) + (u+2*q) ≤ e) : Dense V t N u w := by
  intro J B _ _ _ G A L hn hp hm hd hs hx hr hi'
  subst N
  have h : Near G A L t u w := ⟨hp,hm,hd,hs,hx,hr,hi'⟩
  classical
  obtain ⟨J',hJ',G',A',L',h',ht',finish⟩ := prune G A L h hz (k := 1) (by decide)
    (by simpa using hb) hq hsize hroom
  have hc' (i : J') : (fibre G' i).card = t := by have := ht' i; omega
  have hh := prepare _ _ _ (collapse G' A' L' h' hc') ht hz hz' hv hc he
  obtain ⟨a,ha⟩ := hi _ _ _ _ _ rfl hh
  exact finish (lift_copies G' A' L' h' hc' ha)

end ListEFL.Demands
end DesignInput

section Partition
/-! # A balanced partition with no upper bound on the number of groups

Deal complete rows of k names by independent permutations. A test for
a vertex and a group sees a single position in each row. The number of
tests active at a position is at most the number of vertices.
-/
namespace ListEFL.Groups
open Finset Permutations
variable {C G V : Type} [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V] {l d r : ℕ} (D : V → Finset C)

def part (p : C → G) (g : G) : Finset C := univ.filter fun c => p c = g

def wanted (D : V → Finset C) (p : C → G) (g : G) (v : V) := (D v).filter fun c => p c = g

variable (E : ((Fin l × G) ⊕ Fin d) ≃ C)

def absent (v : V) (a : Fin l) := univ.filter fun g => E (.inl (a,g)) ∉ D v

omit [Fintype V] [DecidableEq V] [DecidableEq G] in
theorem absent_total (v : V) :
    ∑ a, (absent D E v a).card ≤ (D v)ᶜ.card := by
  have he := E.sum_comp (fun c => if c ∈ (D v)ᶜ then 1 else (0 : ℕ))
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,← card_filter] at he
  have hh : (univ.filter fun c => c ∈ (D v)ᶜ) = (D v)ᶜ := by ext; simp
  rw [← card_filter,hh] at he
  rw [← he]
  refine le_trans ?_ (Nat.le_add_right _ _)
  simp only [absent,card_filter,mem_compl,le_refl]

theorem deal (hG : 0 < Fintype.card G) (hr : 0 < r)
    (hsmall : ∀ v, 12 * (D v)ᶜ.card ≤ r * Fintype.card G)
    (hcount : 16 * Fintype.card V ≤ 2^r) :
    ∃ σ : Fin l → Equiv.Perm G, ∀ (g : G) (v : V),
      (univ.filter fun a => E (.inl (a, σ a g)) ∉ D v).card ≤ r := by
  let p (t : G × V) (_ : Fin l) := t.1
  let B (t : G × V) := absent D E t.2
  have hm (t : G × V) : 12 * (∑ a, (B t a).card / (Fintype.card G : ℝ)) ≤ r := by
    simp_rw [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,← mul_assoc,← div_eq_mul_inv]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card G)]
    exact_mod_cast (Nat.mul_le_mul_left 12 (absent_total D E t.2)).trans (hsmall t.2)
  have hc (a : Fin l) (g : G) :
      16 * (univ.filter fun t => p t a = g ∧ (B t a).Nonempty).card ≤ 2^r := by
    apply le_trans _ hcount
    apply Nat.mul_le_mul_left
    rw [← card_univ]
    refine card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _) ?_
    intro t ht u hu he
    exact Prod.ext ((mem_filter.mp ht).2.1.trans (mem_filter.mp hu).2.1.symm) he
  obtain ⟨σ,_,hσ⟩ := Tests.assign (X := fun _ : Fin l => G) (r := r)
    (fun _ _ => ∅) p B (fun _ => Fintype.card_pos_iff.mp hG) hr
    (by simp) (by simp) hm hc
  exact ⟨σ,fun g v => by simpa [p,B,absent] using hσ (g,v)⟩

def index (σ : Fin l → Equiv.Perm G) (j : Fin d ↪ G) (c : C) : G :=
  Sum.elim (fun a => (σ a.1).symm a.2) j (E.symm c)

omit [DecidableEq C] [Fintype G] in
theorem sizes (σ : Fin l → Equiv.Perm G) (j : Fin d ↪ G) (g : G) :
    l ≤ (part (index E σ j) g).card ∧ (part (index E σ j) g).card ≤ l+1 := by
  let slot (c : C) : Option (Fin l) := Sum.elim (fun a => some a.1) (fun _ => none) (E.symm c)
  constructor
  · conv_lhs => rw [← Fintype.card_fin l,← card_univ]
    refine card_le_card_of_injOn (fun a => E (.inl (a,σ a g))) ?_ ?_
    · intro a _
      exact mem_filter.mpr ⟨mem_univ _,by simp [index]⟩
    · intro a _ b _ he
      exact congrArg Prod.fst (Sum.inl.inj (E.injective he))
  · conv_rhs => rw [← Fintype.card_fin l,← Fintype.card_option,← card_univ]
    refine card_le_card_of_injOn slot (fun _ _ => mem_univ _) ?_
    intro x hx y hy hxy
    have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    apply E.symm.injective
    unfold index at he
    unfold slot at hxy
    cases h₁ : E.symm x with
    | inl a =>
      obtain ⟨a,b⟩ := a
      cases h₂ : E.symm y with
      | inl a' =>
        obtain ⟨a',b'⟩ := a'
        simp only [h₁,h₂,Sum.elim_inl,Option.some.injEq] at hxy he
        subst a'
        rw [(σ a).symm.injective he]
      | inr d => simp [h₁,h₂] at hxy
    | inr e =>
      cases h₂ : E.symm y with
      | inl a => simp [h₁,h₂] at hxy
      | inr d =>
        simp only [h₁,h₂,Sum.elim_inr] at he
        rw [j.injective he]

/-- Uniform form of (8.2). Each group differs from the floor by at most one, and
each vertex demands all but at most r+1 names of each group. -/
theorem partition (G : Type) [Fintype G] [DecidableEq G] (hG : 0 < Fintype.card G)
    (hr : 0 < r) (hsmall : ∀ v, 12 * (D v)ᶜ.card ≤ r * Fintype.card G)
    (hcount : 16 * Fintype.card V ≤ 2^r) :
    ∃ p : C → G, ∀ g, Fintype.card C / Fintype.card G ≤ (part p g).card ∧
      (part p g).card ≤ Fintype.card C / Fintype.card G + 1 ∧
      ∀ v, Fintype.card C / Fintype.card G ≤ (wanted D p g v).card + r := by
  let l := Fintype.card C / Fintype.card G
  let d := Fintype.card C % Fintype.card G
  have hd : d ≤ Fintype.card G := (Nat.mod_lt _ hG).le
  let j : Fin d ↪ G := (Fin.castLEEmb hd).trans (Fintype.equivFin G).symm.toEmbedding
  let E : ((Fin l × G) ⊕ Fin d) ≃ C := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm]
    exact Nat.div_add_mod _ _)
  obtain ⟨σ,hσ⟩ := deal D E hG hr hsmall hcount
  refine ⟨index E σ j,fun g => ⟨(sizes E σ j g).1,(sizes E σ j g).2,fun v => ?_⟩⟩
  let S := univ.filter fun a => E (.inl (a,σ a g)) ∈ D v
  have hs : S.card ≤ (wanted D (index E σ j) g v).card := by
    refine card_le_card_of_injOn (fun a => E (.inl (a,σ a g))) ?_ ?_
    · intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).2,by simp [index]⟩
    · intro a _ b _ he
      exact congrArg Prod.fst (Sum.inl.inj (E.injective he))
  have hh := card_filter_add_card_filter_not (s := univ)
    (fun a => E (.inl (a,σ a g)) ∈ D v)
  rw [card_univ,Fintype.card_fin] at hh
  exact hh.ge.trans (Nat.add_le_add hs (hσ g v))

end ListEFL.Groups
end Partition

section Combine
/-! # Combining colourings on the simple group graphs -/

namespace ListEFL.Groups
open Finset Demands Orientation Parity
variable {A G V : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V] {Y : A → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  {C : G → Type} [∀ g, Fintype (C g)] [∀ g, DecidableEq (C g)]
  (H : A → Finset V) (U : A → Finset G) (D : ∀ g, V → Finset (C g))
  (L : ∀ a, Y a → ∀ g, Finset (C g))

/-- The two descriptions of a row, by pair and copy or by group and
pair, are equivalent. -/
def reindex (σ : ∀ a, ↥(U a) ≃ Y a) : (Σ g, ↥(rows U g)) ≃ (Σ a, Y a) where
  toFun i := ⟨i.2.val,σ _ (position U i.1 i.2)⟩
  invFun i := ⟨((σ i.1).symm i.2).val,
    ⟨i.1,mem_filter.mpr ⟨mem_univ _,((σ i.1).symm i.2).property⟩⟩⟩
  left_inv := by
    rintro ⟨g,i⟩
    let attach (x : ↥(U i.val)) : Σ b, ↥(rows U b) :=
      ⟨x.val,⟨i.val,mem_filter.mpr ⟨mem_univ _,x.property⟩⟩⟩
    exact congrArg attach ((σ i.val).symm_apply_apply (position U g i))
  right_inv := by
    rintro ⟨a,y⟩
    change (Sigma.mk a (σ a ((σ a).symm y)) : Σ a, Y a) = ⟨a,y⟩
    rw [Equiv.apply_symm_apply]

def original (i : Σ a, Y a) := univ.sigma (L i.1 i.2)

def demands (v : V) := univ.sigma fun g => D g v

omit [DecidableEq A] [Fintype V] [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    [∀ g, Fintype (C g)] [∀ g, DecidableEq (C g)] in
theorem combine (σ : ∀ a, ↥(U a) ≃ Y a)
    (hc : ∀ g, Exact (graph H U g) (D g) (lists U L σ g)) :
    Exact (fun i : Σ a, Y a => H i.1) (demands D) (original L) := by
  choose f hf hf' hd using hc
  let e := reindex U σ
  let colour (z : Σ g, ↥(rows U g)) : Σ g, C g := ⟨z.1,f z.1 z.2⟩
  let F (i : Σ a, Y a) := colour (e.symm i)
  have he (g) (i : ↥(rows U g)) : F (e ⟨g,i⟩) = ⟨g,f g i⟩ := by
    unfold F
    rw [Equiv.symm_apply_apply]
  refine ⟨F,?_,?_,?_⟩
  · intro j
    obtain ⟨⟨g,i⟩,rfl⟩ := e.surjective j
    rw [he]
    exact mem_sigma.mpr ⟨mem_univ _,hf g i⟩
  · intro i j hne hmeet heq
    obtain ⟨⟨g,x⟩,rfl⟩ := e.surjective i
    obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective j
    rw [he,he] at heq
    obtain ⟨rfl,hfxy⟩ := Sigma.mk.inj heq
    exact hf' g x y (by rintro rfl; exact hne rfl) hmeet (eq_of_heq hfxy)
  · rintro v ⟨g,c⟩
    constructor
    · intro hm
      obtain ⟨i,hi,heq⟩ := (hd g v c).mp (mem_sigma.mp hm).2
      exact ⟨e ⟨g,i⟩,hi,by rw [he,heq]⟩
    · rintro ⟨i,hi,heq⟩
      obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective i
      rw [he] at heq
      obtain ⟨rfl,hfxy⟩ := Sigma.mk.inj heq
      exact mem_sigma.mpr ⟨mem_univ _,(hd _ _ _).mpr ⟨y,hi,eq_of_heq hfxy⟩⟩

variable {u w r : ℕ}

/-- Reduction of the distinguishable-copy step to the simple demand
problem. The hypotheses on the included groups and their degrees have
to be supplied by the earlier grouping and correction steps. -/
theorem grouped_of_simple
    (hsimple : ∀ g, Dense V 1 (Fintype.card (C g)) u w)
    (hH : ∀ a, (H a).card = 2)
    (hm : ∀ x y, x ≠ y → (univ.filter fun a => x ∈ H a ∧ y ∈ H a).card ≤ 1)
    (hU : ∀ a, (U a).Nonempty)
    (hY : ∀ a, (U a).card = Fintype.card (Y a))
    (hr : 0 < r) (hrw : r ≤ w) (hsize : ∀ g, 32 * Fintype.card (C g) ≤ 2^r)
    (hrow : ∀ a x, 16 * (forbidden U L w a x).card ≤ (U a).card)
    (hcol : ∀ a y, 16 * (univ.filter fun x => y ∈ forbidden U L w a x).card ≤ (U a).card)
    (hmiss : ∀ g v, ∀ c ∈ D g v,
      12 * (∑ a, (misses H U L g v c a).card / ((U a).card : ℝ)) ≤ r)
    (hdeg : ∀ g v, deg (graph H U g) v = (D g v).card)
    (heven : ∀ g c, (column (D g) c).card % 2 = 0 ∧
      Fintype.card V ≤ (column (D g) c).card + u)
    (hd : ∀ g v, Fintype.card (C g) ≤ (D g v).card + w) :
    Exact (fun i : Σ a, Y a => H i.1) (demands D) (original L) := by
  obtain ⟨σ,hσ,hσ'⟩ := distribute H U D L hH hU hY hr hsize hrow hcol hmiss
  apply combine H U D L σ
  intro g
  apply hsimple g _ _ _ _ _ rfl (fun i => hH i.val) _ (hdeg g) (heven g) (hd g) (hσ g)
  · exact fun v c hc => (hσ' g v c hc).trans hrw
  · intro x y hxy
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (hm x y hxy)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩

end ListEFL.Groups
end Combine

section Suitability
/-! # Counting groups and pairs excluded by missing entries (Section 8.4) -/
namespace ListEFL.Groups
open Finset Demands Orientation Reserve Parity
variable {I V C G : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]
  (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) (p : C → G)
  {t u w b q s k z r m l : ℕ}

def loss (i : I) (g : G) := (part p g \ W i).card

def bad (s : ℕ) (i : I) := univ.filter fun g => s < loss W p i g

def rejected (s : ℕ) (a : Pairs H) (g : G) :=
  (copies H a).filter fun i => s < loss W p i g

def unsuitable (s : ℕ) (a : Pairs H) :=
  univ.filter fun g => (copies H a).card < 16 * (rejected H W p s a g).card

omit [Fintype I] [DecidableEq I] in
theorem loss_total (i : I) : ∑ g, loss W p i g = (W i)ᶜ.card := by
  have he (g) : part p g \ W i = (W i)ᶜ.filter fun c => p c = g := by
    ext
    simp [part,and_comm]
  unfold loss
  simp_rw [he]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

omit [Fintype I] [DecidableEq I] in
theorem bad_bound (s : ℕ) (i : I) : (s+1) * (bad W p s i).card ≤ (W i)ᶜ.card := by
  have hh := sum_le_sum (s := bad W p s i) fun g hg =>
    show s+1 ≤ loss W p i g from (mem_filter.mp hg).2
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
  rw [← loss_total W p]
  exact hh.trans (sum_le_sum_of_subset (subset_univ _))

omit [Fintype V] [DecidableEq I] in
theorem copies_pos (a : Pairs H) : 0 < (copies H a).card := by
  obtain ⟨i,_,hi⟩ := mem_image.mp a.property
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,Subtype.ext hi⟩⟩

omit [DecidableEq I] in
theorem unsuitable_bound (h : Near H D W t u w) (s : ℕ) (a : Pairs H) :
    (s+1) * (unsuitable H W p s a).card ≤ 16*w := by
  have he : (∑ g, (rejected H W p s a g).card) =
      ∑ i ∈ copies H a, (bad W p s i).card := by
    unfold rejected bad
    simp_rw [card_filter]
    rw [sum_comm]
  have hh := sum_le_sum (s := unsuitable H W p s a) fun g hg =>
    show (copies H a).card ≤ 16 * (rejected H W p s a g).card from (mem_filter.mp hg).2.le
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,← mul_sum] at hh
  have h' := hh.trans (Nat.mul_le_mul_left 16 (sum_le_sum_of_subset (subset_univ _)))
  rw [he] at h'
  have hh' := sum_le_sum (s := copies H a) fun i _ =>
    show (s+1)*(bad W p s i).card ≤ w from
      (bad_bound W p s i).trans (by rw [card_compl]; have := h.row i; omega)
  rw [← mul_sum,sum_const,Nat.nsmul_eq_mul] at hh'
  apply Nat.le_of_mul_le_mul_left _ (copies_pos H a)
  calc
    _ = (s+1)*((copies H a).card*(unsuitable H W p s a).card) := by ring
    _ ≤ (s+1)*(16*∑ i ∈ copies H a, (bad W p s i).card) := Nat.mul_le_mul_left _ h'
    _ = 16*((s+1)*∑ i ∈ copies H a, (bad W p s i).card) := by ring
    _ ≤ 16*((copies H a).card*w) := Nat.mul_le_mul_left _ hh'
    _ = _ := by ring

omit [DecidableEq I] [Fintype G] in
theorem incident_loss (h : Near H D W t u w) (x : V) (g : G)
    (hr : (part p g).card ≤ (wanted D p g x).card + r) :
    (∑ i ∈ univ.filter (fun i => x ∈ H i), loss W p i g) ≤
      (part p g).card*w + r*Fintype.card C := by
  let S := univ.filter fun i => x ∈ H i
  let count (c : C) := (S.filter fun i => c ∉ W i).card
  have he : (∑ i ∈ S, loss W p i g) = ∑ c ∈ part p g, count c := by
    have h' (i) : part p g \ W i = (part p g).filter fun c => c ∉ W i := by ext; simp
    unfold loss count
    simp_rw [h',card_filter]
    rw [sum_comm]
  have hw : (part p g).filter (fun c => c ∈ D x) = wanted D p g x := by
    ext
    simp [part,wanted,and_comm]
  have hm := card_filter_add_card_filter_not (s := part p g) fun c => c ∈ D x
  rw [hw] at hm
  rw [he,← sum_filter_add_sum_filter_not (part p g) (fun c => c ∈ D x)]
  apply Nat.add_le_add
  · have hu := sum_le_sum (s := (part p g).filter fun c => c ∈ D x)
      fun c hc => show count c ≤ w by
        simpa only [count,S,filter_filter] using (h.incidence x c (mem_filter.mp hc).2)
    rw [sum_const,Nat.nsmul_eq_mul] at hu
    exact hu.trans (Nat.mul_le_mul_right _ (card_filter_le _ _))
  · have hs : S.card ≤ Fintype.card C := (h.balance x).le.trans (card_le_univ _)
    have hu := sum_le_sum (s := (part p g).filter fun c => c ∉ D x)
      fun c _ => show count c ≤ Fintype.card C from (card_filter_le _ _).trans hs
    rw [sum_const,Nat.nsmul_eq_mul] at hu
    exact hu.trans (Nat.mul_le_mul_right _ (by omega))

omit [Fintype V] [DecidableEq I] in
theorem sum_pairs (x : V) (f : I → ℕ) :
    (∑ a ∈ univ.filter (fun a : Pairs H => x ∈ a.val), ∑ i ∈ copies H a, f i) =
      ∑ i ∈ univ.filter (fun i => x ∈ H i), f i := by
  unfold copies
  rw [sum_fiberwise_eq_sum_filter]
  simp [proj]

omit [DecidableEq I] in
theorem unsuitable_star (h : Near H D W t u w) (s : ℕ) (x : V) (g : G)
    (hr : (part p g).card ≤ (wanted D p g x).card + r)
    (hm : ∀ a, m ≤ (copies H a).card) :
    (univ.filter fun a : Pairs H => x ∈ a.val ∧ g ∈ unsuitable H W p s a).card * ((s+1)*m) ≤
      16*((part p g).card*w + r*Fintype.card C) := by
  let S := univ.filter fun a : Pairs H => x ∈ a.val ∧ g ∈ unsuitable H W p s a
  have hh (a) (ha : a ∈ S) : (s+1)*m ≤ 16*∑ i ∈ copies H a, loss W p i g := by
    have hu := (mem_filter.mp (mem_filter.mp ha).2.2).2
    have hl := sum_le_sum (s := rejected H W p s a g) fun i hi =>
      show s+1 ≤ loss W p i g from (mem_filter.mp hi).2
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hl
    have h' := hl.trans (sum_le_sum_of_subset (filter_subset _ _))
    refine le_trans (Nat.mul_le_mul_left (s+1) ((hm a).trans hu.le)) ?_
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ h'
  have h' := sum_le_sum hh
  rw [sum_const,Nat.nsmul_eq_mul,← mul_sum] at h'
  apply le_trans h'
  apply Nat.mul_le_mul_left
  have hL := incident_loss H D W p h x g hr
  rw [← sum_pairs H x (fun i => loss W p i g)] at hL
  exact (sum_le_sum_of_subset (fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2.1⟩)).trans hL

end ListEFL.Groups
end Suitability

section Regroup
/-! # Reindexing original rows and names in a partition -/
namespace ListEFL.Groups
open Finset Demands Orientation Reserve Parity
variable {I V C G : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]
  (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) (p : C → G)
  {t u w b q s k z r m l : ℕ}

abbrev Bucket (g : G) := ↥(part p g)

def restrict (S : Finset C) (g : G) : Finset (Bucket p g) :=
  univ.filter fun c => c.val ∈ S

def sublists (a : Pairs H) (i : ↥(copies H a)) (g : G) := restrict p (W i.val) g

def subdemands (g : G) (v : V) := restrict p (D v) g

def physical (a : Pairs H) := a.val

omit [Fintype G] in
@[simp] theorem mem_restrict {g : G} {c : Bucket p g} {S : Finset C} :
    c ∈ restrict p S g ↔ c.val ∈ S := by simp [restrict]

omit [Fintype G] in
theorem restrict_card (S : Finset C) (g : G) :
    (restrict p S g).card = (S.filter fun c => p c = g).card := by
  rw [restrict,restricted_card (part p g) (fun i => i ∈ S)]
  congr 1
  ext
  simp [part,and_comm]

omit [Fintype G] [Fintype I] [DecidableEq I] in
theorem loss_eq (i : I) (g : G) :
    loss W p i g + (restrict p (W i) g).card = Fintype.card (Bucket p g) := by
  have he : (W i).filter (fun c => p c = g) = part p g ∩ W i := by
    ext
    simp [part,and_comm]
  rw [loss,restrict_card,he,Fintype.card_coe,card_sdiff_add_card_inter]

omit [Fintype G] [DecidableEq V] in
theorem subcolumn (g : G) (c : Bucket p g) :
    column (subdemands D p g) c = column D c.val := by
  ext
  simp [subdemands]

omit [DecidableEq I] [Fintype V] in
theorem physical_pair (hp : ∀ i, (H i).card = 2) (a) : (physical H a).card = 2 := by
  obtain ⟨i,_,hi⟩ := mem_image.mp a.property
  rw [physical,← hi,hp]

omit [DecidableEq I] [Fintype V] in
theorem physical_cap (hp : ∀ i, (H i).card = 2)
    (x y : V) (hxy : x ≠ y) :
    (univ.filter fun a => x ∈ physical H a ∧ y ∈ physical H a).card ≤ 1 := by
  have he (a : Pairs H) (ha : x ∈ physical H a ∧ y ∈ physical H a) :
      ({x,y} : Finset V) = physical H a := eq_of_subset_of_card_le
    (insert_subset ha.1 (singleton_subset_iff.mpr ha.2))
    (by rw [physical_pair H hp,card_pair hxy])
  exact card_le_one.mpr fun a ha b hb =>
    Subtype.ext ((he _ (mem_filter.mp ha).2).symm.trans (he _ (mem_filter.mp hb).2))

omit [DecidableEq I] [Fintype V] in
theorem proj_of_mem (a : Pairs H) (i : ↥(copies H a)) :
    proj H i.val = a := (mem_filter.mp i.property).2

omit [Fintype G] [DecidableEq C] in
theorem bucket_eq {g : G} (c : Bucket p g) : p c.val = g := (mem_filter.mp c.property).2

/-- Splitting a finite type over its fibres, with the fibre implemented
as a finset so that copy and colour counts are literal cardinalities. -/
def splitEquiv {A B : Type} [Fintype A] [DecidableEq B] (f : A → B) :
    A ≃ (Σ b, ↥(univ.filter fun a => f a = b)) where
  toFun a := ⟨f a,⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  invFun z := z.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨b,⟨a,h⟩⟩
    have he := (mem_filter.mp h).2
    subst b
    rfl

omit [Fintype V] [DecidableEq I] in
theorem ungroup
    (he : Exact (fun i : Σ a, ↥(copies H a) => physical H i.1)
      (demands (subdemands D p)) (original (sublists H W p))) : Exact H D W := by
  let e : I ≃ (Σ a, ↥(copies H a)) := splitEquiv (proj H)
  let f : C ≃ (Σ g, Bucket p g) := splitEquiv p
  obtain ⟨a,ha,hp,hd⟩ := he
  refine ⟨fun i => f.symm (a (e i)),?_,?_,?_⟩
  · intro i
    exact (mem_restrict p).mp (mem_sigma.mp (ha (e i))).2
  · intro i j hij hmeet heq
    exact hp (e i) (e j) (e.injective.ne hij) hmeet (f.symm.injective heq)
  · intro v c
    have hv : f c ∈ demands (subdemands D p) v ↔ c ∈ D v :=
      ⟨fun h => (mem_restrict p).mp (mem_sigma.mp h).2,
        fun h => mem_sigma.mpr ⟨mem_univ _,(mem_restrict p).mpr h⟩⟩
    rw [← hv,hd]
    constructor
    · rintro ⟨j,hj,heq⟩
      obtain ⟨i,rfl⟩ := e.surjective j
      exact ⟨i,hj,(congrArg f.symm heq).trans (f.symm_apply_apply c)⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨e i,hi,(f.apply_symm_apply _).symm⟩

end ListEFL.Groups
end Regroup
