module

public import ListEFL.SignedDesigns
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section AssignGroups
/-! # Supplying all the hypotheses for distributing labelled copies -/
namespace ListEFL.Groups
open Finset Demands Orientation Reserve Parity
variable {I V C G : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]
  (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) (p : C → G)
  {t u w b q s k z r m l : ℕ}

variable (U : Pairs H → Finset G)

omit [DecidableEq I] [Fintype V] [Fintype G] in
theorem forbidden_iff (s : ℕ) (a : Pairs H) (x : ↥(U a)) (y : ↥(copies H a)) :
    y ∈ forbidden U (sublists H W p) s a x ↔ s < loss W p y.val x.val := by
  rw [forbidden,mem_filter,and_iff_right (mem_univ _),sublists]
  have := loss_eq W p y.val x.val
  omega

omit [DecidableEq I] [Fintype V] in
theorem row_feasible (hs : ∀ a g, g ∈ U a → g ∉ unsuitable H W p s a)
    (hy : ∀ a, (U a).card = (copies H a).card)
    (a : Pairs H) (x : ↥(U a)) :
    16 * (forbidden U (sublists H W p) s a x).card ≤ (U a).card := by
  have hh : (forbidden U (sublists H W p) s a x).card ≤ (rejected H W p s a x.val).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    exact fun y hy => mem_filter.mpr ⟨y.property,(forbidden_iff H W p U s a x y).mp hy⟩
  rw [hy]
  exact (Nat.mul_le_mul_left 16 hh).trans (le_of_not_gt fun hf =>
    hs a x.val x.property (mem_filter.mpr ⟨mem_univ _,hf⟩))

theorem col_feasible (h : Near H D W t u w)
    (hm : ∀ a, m ≤ (U a).card) (hs : 16*w ≤ (s+1)*m)
    (a : Pairs H) (y : ↥(copies H a)) :
    16 * (univ.filter fun x => y ∈ forbidden U (sublists H W p) s a x).card ≤ (U a).card := by
  have hh : (univ.filter fun x => y ∈ forbidden U (sublists H W p) s a x).card ≤
      (bad W p s y.val).card := by
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,
      (forbidden_iff H W p U s a x y).mp (mem_filter.mp hx).2⟩
  refine (Nat.mul_le_mul_left 16 hh).trans (le_trans ?_ (hm a))
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
  rw [Nat.mul_left_comm]
  have hb : (W y.val)ᶜ.card ≤ w := by rw [card_compl]; have := h.row y.val; omega
  exact (Nat.mul_le_mul_left 16 ((bad_bound W p s y.val).trans hb)).trans hs

omit [DecidableEq I] [Fintype G] in
theorem misses_total (h : Near H D W t u w) (g : G) (v : V) (c : Bucket p g)
    (hc : c ∈ subdemands D p g v) :
    ∑ a, (misses (physical H) U (sublists H W p) g v c a).card ≤ w := by
  let S := univ.filter fun i => v ∈ H i ∧ c.val ∉ W i
  have hS : S.card ≤ w := h.incidence _ _ ((mem_restrict p).mp hc)
  apply le_trans _ hS
  have he : ∑ a, (S.filter fun i => proj H i = a).card = S.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [← he]
  refine sum_le_sum fun a _ => ?_
  unfold misses
  split
  next ha =>
    refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
    intro i hi
    have hi' := proj_of_mem H a i
    have hv : v ∈ physical H (proj H i.val) := by rw [hi']; exact ha.2
    have hn : c.val ∉ W i.val := fun he =>
      (mem_filter.mp hi).2 ((mem_restrict p).mpr he)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hv,hn⟩,hi'⟩
  next => simp

omit [DecidableEq I] [Fintype G] in
theorem miss_feasible (h : Near H D W t u w)
    (hm : ∀ a, m ≤ (U a).card) (hm' : 0 < m) (hr : 12*w ≤ r*m)
    (g : G) (v : V) (c : Bucket p g) (hc : c ∈ subdemands D p g v) :
    12 * (∑ a, (misses (physical H) U (sublists H W p) g v c a).card /
      ((U a).card : ℝ)) ≤ r := by
  let n a := (misses (physical H) U (sublists H W p) g v c a).card
  have hh (a) : (n a : ℝ) / (U a).card ≤ (n a : ℝ) / m :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hm a)
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => hh a) (by norm_num : (0:ℝ) ≤ 12))
  simp_rw [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,← mul_assoc,← div_eq_mul_inv]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m)]
  exact_mod_cast (Nat.mul_le_mul_left 12 (misses_total H D W p U h g v c hc)).trans hr

/-- Once group memberships have the correct degrees and avoid unsuitable
pairs, the simple problems give one exact colouring of the original rows. -/
theorem grouped (h : Near H D W t u w)
    (hsimple : ∀ g, Dense V 1 (part p g).card u s)
    (hm : ∀ a, m ≤ (copies H a).card) (hm' : 0 < m)
    (hs : 16*w ≤ (s+1)*m) (hr : 12*w ≤ r*m) (hr' : 0 < r) (hrs : r ≤ s)
    (hsize : ∀ g, 32 * (part p g).card ≤ 2^r)
    (hw : ∀ g v, (part p g).card ≤ (wanted D p g v).card + s)
    (hy : ∀ a, (U a).card = (copies H a).card)
    (hu : ∀ a g, g ∈ U a → g ∉ unsuitable H W p s a)
    (hd : ∀ g v, deg (graph (physical H) U g) v = (wanted D p g v).card) : Exact H D W := by
  have hmU a : m ≤ (U a).card := (hm a).trans (hy a).ge
  apply ungroup H D W p
  refine grouped_of_simple (physical H) U (subdemands D p) (sublists H W p)
    (u := u) (w := s) (fun g => by rw [Fintype.card_coe]; exact hsimple g)
    (physical_pair H h.pair) (physical_cap H h.pair)
    (fun a => card_pos.mp (hm'.trans_le (hmU a)))
    (fun a => by rw [Fintype.card_coe]; exact hy a)
    hr' hrs (fun g => by rw [Fintype.card_coe]; exact hsize g)
    (row_feasible H W p U hu hy) (col_feasible H D W p U h hmU hs)
    (miss_feasible H D W p U h hmU hm' hr) ?_ ?_ ?_
  · intro g v
    rw [subdemands,restrict_card]
    exact hd g v
  · intro g c
    rw [subcolumn]
    exact h.supply _
  · intro g v
    rw [Fintype.card_coe,subdemands,restrict_card]
    exact hw g v

end ListEFL.Groups
end AssignGroups

section Allocation
/-! # From multiplicities to a prescribed-degree problem on simple pairs -/
namespace ListEFL.Groups
open Finset Demands Orientation Reserve Parity
variable {I V C G : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]
  (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) (p : C → G)
  {t u w b q s k z r m l : ℕ}

/-- The degree selection task in Section 8.5. E is a simple support
graph, F lists excluded groups, M is the desired number of different
groups per pair, and d prescribes the degree of each group at each
vertex. The symbols a and b bound exclusions per pair and per star.
No colours or copy lists occur in this task. -/
def Allocation (V G : Type) [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
    (m t l r a b z : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] (E : A → Finset V) (F : A → Finset G)
    (M : A → ℕ) (d : G → V → ℕ),
    (∀ i, (E i).card = 2) → Function.Injective E →
    (∀ v, Fintype.card V ≤ deg E v + z) →
    (∀ i, m ≤ M i ∧ M i ≤ t) →
    (∀ i, (F i).card ≤ a) →
    (∀ v g, (univ.filter fun i => v ∈ E i ∧ g ∈ F i).card ≤ b) →
    (∀ g v, l ≤ d g v + r ∧ d g v ≤ l+1) →
    (∀ g, (∑ v, d g v) % 2 = 0) →
    (∀ v, ∑ g, d g v = ∑ i ∈ univ.filter (fun i => v ∈ E i), M i) →
    ∃ U : A → Finset G, (∀ i, (U i).card = M i) ∧
      (∀ i g, g ∈ U i → g ∉ F i) ∧ ∀ g v, deg (graph E U g) v = d g v

omit [DecidableEq I] [Fintype G] in
theorem even_wanted (h : Near H D W t u w) (g : G) :
    (∑ v, (wanted D p g v).card) % 2 = 0 := by
  have he (v) : (wanted D p g v).card = (subdemands D p g v).card :=
    (restrict_card p _ _).symm
  simp_rw [he]
  rw [← total_columns]
  exact Nat.dvd_iff_mod_eq_zero.mp (dvd_sum fun c _ => Nat.dvd_iff_mod_eq_zero.mpr
    (by rw [subcolumn]; exact (h.supply _).1))

omit [Fintype V] [DecidableEq I] in
theorem sum_copies (v : V) :
    ∑ a ∈ univ.filter (fun a => v ∈ physical H a), (copies H a).card = deg H v := by
  unfold copies
  rw [sum_card_fiberwise_eq_card_filter]
  unfold deg
  congr 1
  exact filter_congr fun i _ => ⟨fun hi => (mem_filter.mp hi).2,
    fun hi => mem_filter.mpr ⟨mem_univ _,hi⟩⟩

omit [DecidableEq I] in
theorem group_balance (h : Near H D W t u w) (v : V) :
    ∑ g, (wanted D p g v).card =
      ∑ a ∈ univ.filter (fun a => v ∈ physical H a), (copies H a).card := by
  rw [sum_copies,h.balance]
  unfold wanted
  rw [sum_card_fiberwise_eq_card_filter]
  simp

omit [Fintype V] [DecidableEq I] in
theorem copies_card (a : Pairs H) (i : I) (hi : H i = a.val) :
    (copies H a).card = (fibre H i).card := by
  unfold copies fibre
  congr 1
  ext j
  simp only [mem_filter,mem_univ,true_and,Subtype.ext_iff,proj,hi]

omit [DecidableEq I] in
theorem copies_le (h : Near H D W t u w) (a : Pairs H) : (copies H a).card ≤ t := by
  obtain ⟨i,_,hi⟩ := mem_image.mp a.property
  rw [copies_card H a i hi]
  exact fibre_cap H h.pair h.cap i

omit [DecidableEq I] in
theorem support_degree (h : Near H D W t u w) (ht : 0 < t)
    (hz : t*Fintype.card V ≤ Fintype.card C + z)
    (hk : z + w ≤ t*k) (v : V) :
    Fintype.card V ≤ deg (physical H) v + k := by
  have hu := sum_le_sum (s := univ.filter fun a => v ∈ physical H a)
    fun a _ => copies_le H D W h a
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,sum_copies,h.balance] at hu
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [Nat.mul_add,deg]
  have := h.vertex v
  omega

variable {a : ℕ}

/-- Given the local hypotheses after pruning, all the data and side
conditions for degree selection and the simple colouring step follow. -/
theorem after_pruning (h : Near H D W t u w)
    (halloc : Allocation V G m t l r a b k)
    (hsimple : ∀ j, l ≤ j → j ≤ l+1 → Dense V 1 j u s)
    (hG : 0 < Fintype.card G) (hl : Fintype.card C / Fintype.card G = l)
    (ht : 0 < t) (hm : 0 < m) (hmin : ∀ i, m ≤ (fibre H i).card)
    (hz : t*Fintype.card V ≤ Fintype.card C + z) (hk : z+w ≤ t*k)
    (hr : 0 < r) (hrs : r+1 ≤ s)
    (hsmall : 12*w ≤ r*Fintype.card G) (hcount : 16 * Fintype.card V ≤ 2^r)
    (hsize : 32*(l+1) ≤ 2^r)
    (ha : 16*w ≤ (s+1)*a)
    (hb : 16*((l+1)*w + (r+1)*Fintype.card C) ≤ b*((s+1)*m))
    (hs : 16*w ≤ (s+1)*m) (hs' : 12*w ≤ r*m) : Exact H D W := by
  classical
  obtain ⟨p,hp⟩ := partition D G hG hr (fun v => by
    rw [card_compl]
    have := h.vertex v
    omega) hcount
  rw [hl] at hp
  have hx (g : G) (v : V) : (part p g).card ≤ (wanted D p g v).card + (r+1) := by
    obtain ⟨_,h₁,h₂⟩ := hp g
    specialize h₂ v
    omega
  have hc (i : Pairs H) : m ≤ (copies H i).card := by
    obtain ⟨j,_,hj⟩ := mem_image.mp i.property
    rw [copies_card H i j hj]
    exact hmin j
  have hf (i) : (unsuitable H W p s i).card ≤ a :=
    Nat.le_of_mul_le_mul_left ((unsuitable_bound H D W p h s i).trans ha) (Nat.succ_pos _)
  have hg (v g) :
      (univ.filter fun i => v ∈ physical H i ∧ g ∈ unsuitable H W p s i).card ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos s) hm)
    exact (unsuitable_star H D W p h s v g (hx g v) hc).trans
      ((Nat.mul_le_mul_left 16 (Nat.add_le_add_right (Nat.mul_le_mul_right w (hp g).2.1) _)).trans hb)
  have hd (g v) : l ≤ (wanted D p g v).card + r ∧ (wanted D p g v).card ≤ l+1 := by
    have hsub : wanted D p g v ⊆ part p g :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact ⟨(hp g).2.2 v,(card_le_card hsub).trans (hp g).2.1⟩
  obtain ⟨U,hy,hu,hd'⟩ := halloc _ (physical H) (unsuitable H W p s)
    (fun i => (copies H i).card) (fun g v => (wanted D p g v).card)
    (physical_pair H h.pair) Subtype.val_injective (support_degree H D W h ht hz hk)
    (fun i => ⟨hc i,copies_le H D W h i⟩) hf hg hd
    (even_wanted H D W p h) (group_balance H D W p h)
  exact grouped H D W p U h (fun g => hsimple _ (hp g).1 (hp g).2.1)
    hc hm hs hs' hr (by omega) (fun g => (Nat.mul_le_mul_left 32 (hp g).2.1).trans hsize)
    (fun g v => (hx g v).trans (Nat.add_le_add_left hrs _)) hy hu hd'

end ListEFL.Groups
end Allocation

section Many
/-! # Reduction of the large-multiplicity case of Theorem 8.2 -/
namespace ListEFL.Groups
open Finset Demands Orientation Reserve Parity
variable {I V C G : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] [Fintype G] [DecidableEq G]
  (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) (p : C → G)
  {t u w b q s k z r m l : ℕ}

variable {a N e f d B S : ℕ}

/-- The two open combinatorial inputs have different roles. Allocation
prescribes the degrees of *groups*. Integral is used only with target
one on physical pairs, for a palette of size l or l+1. The proof
includes the removal of low-multiplicity pairs and all copy assignments. -/
theorem many_of_integral
    (halloc : Allocation V G m t l r a b k)
    (hi : ∀ j, l ≤ j → j ≤ l+1 → Integral V 1 j e)
    (hG : 0 < Fintype.card G) (hl : N / Fintype.card G = l)
    (ht : 0 < t) (hm : 0 < m) (hd : 0 < d) (hmd : m+d ≤ t+1)
    (hz : t*Fintype.card V ≤ N + z)
    (hB : t*(w+z) ≤ d*B) (hq : 0 < q)
    (hsize : Fintype.card V*B ≤ 2*(q*S)) (hroom : 3*w + 2*B + S < N)
    (hk : z+(w+B) ≤ t*k)
    (hr : 0 < r) (hrs : r+1 ≤ s)
    (hsmall : 12*(w+B) ≤ r*Fintype.card G) (hcount : 16 * Fintype.card V ≤ 2^r)
    (hgroup : 32*(l+1) ≤ 2^r)
    (ha : 16*(w+B) ≤ (s+1)*a)
    (hb : 16*((l+1)*(w+B) + (r+1)*N) ≤ b*((s+1)*m))
    (hs : 16*(w+B) ≤ (s+1)*m) (hs' : 12*(w+B) ≤ r*m)
    (hf : Fintype.card V ≤ l + f) (hf' : l+1 ≤ Fintype.card V + f)
    (hv : 4*(f+2*s+(u+2*q)) < Fintype.card V) (hc : 4*(s+s) < l)
    (he : f + s + 2*s + (u+2*q) ≤ e) : Dense V t N u w := by
  intro J C _ _ _ H D W hn hp hm' hbal hsup hx hw hmiss
  subst N
  have h : Near H D W t u w := ⟨hp,hm',hbal,hsup,hx,hw,hmiss⟩
  classical
  obtain ⟨J',hJ',E,D',W',h',hfib,extend⟩ :=
    prune H D W h hz hd hB hq hsize hroom
  have hsimp (j) (hj : l ≤ j) (hj' : j ≤ l+1) : Dense V 1 j (u+2*q) s :=
    simple_of_integral (hi j hj hj') (z := f) (hf.trans (Nat.add_le_add_right hj _))
      (hj'.trans hf') hv (hc.trans_le hj) he
  exact extend (after_pruning E D' W' h' halloc hsimp hG hl ht hm
    (fun i => by have := hfib i; omega) hz hk hr hrs hsmall hcount hgroup ha hb hs hs')

end ListEFL.Groups
end Many

section Repair
/-! # Correcting approximate group degrees -/
namespace ListEFL.Schedule
open Finset Reserve Labels Orientation Groups
variable {A V G J : Type} [Fintype A] [Fintype V] [Fintype G] [Fintype J]
  [DecidableEq V] [DecidableEq G] [AddCommGroup J] [DecidableEq J]
  (E : A → Finset V) (U F : A → Finset G) (D : G → V → ℕ)
  {d b q l : ℕ}

omit [Fintype V] in
theorem group_sum (v : V) : ∑ g, deg (graph E U g) v =
    ∑ a ∈ univ.filter (fun a => v ∈ E a), (U a).card := by
  unfold graph
  simp_rw [restricted_degree,degree,rows,filter_filter,card_filter]
  rw [sum_comm]
  rw [sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : v ∈ E a <;> simp [h]

omit [Fintype G] in
theorem group_even (hp : ∀ a, (E a).card = 2) (g : G) :
    (∑ v, deg (graph E U g) v) % 2 = 0 := by
  rw [handshake (graph E U g) (fun i => hp i.val)]
  omega

/-- The numerical condition for path packing is stated separately so
that the initial approximation and the final repair use the same d. -/
def Room (V J : Type) [Fintype V] [Fintype J] (b d q l : ℕ) : Prop :=
  24*(Fintype.card V * (2*(6*(d+1)))) ≤ (q+1)*l ∧
  l + 2*(2*b+4*(q+6+6*(4*(6*(d+1))))) + 7 ≤ width V J

theorem repair (colour : A → J) (cls : G → J) (π : Shifts cls)
    (f : V → J × J) (B : G → V → Finset V)
    (hp : ∀ a, (E a).card = 2) (hinj : Function.Injective E)
    (hv : 2 ≤ Fintype.card V) (hf : Balanced f)
    (hb : ∀ g v, (B g v).card ≤ b) (hs : ∀ g v w, w ∈ B g v → v ∈ B g w)
    (he : ∀ g v w, w ∉ B g v → ∃ a, E a = {v,w} ∧
      fresh colour cls U F g a ∧ colour a = mark (f v) (f w))
    (hu : ∀ a g, g ∈ U a → g ∉ F a)
    (hbalance : ∀ v, ∑ g, D g v = ∑ a ∈ univ.filter (fun a => v ∈ E a), (U a).card)
    (heven : ∀ g, (∑ v, D g v) % 2 = 0)
    (hd : ∀ g v, D g v ≤ deg (graph E U g) v + d ∧ deg (graph E U g) v ≤ D g v + d)
    (hr : Room V J b d q l) :
    ∃ U' : A → Finset G, (∀ a, (U' a).card = (U a).card) ∧
      (∀ a g, g ∈ U' a → g ∉ F a) ∧ ∀ g v, deg (graph E U' g) v = D g v := by
  classical
  let Δ (g : G) (v : V) := (D g v : ℤ) - deg (graph E U g) v
  have hz (v) : ∑ g, Δ g v = 0 := by
    unfold Δ
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hbalance,group_sum,sub_self]
  have he' (g) : (∑ v, Δ g v) % 2 = 0 := by
    unfold Δ
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum]
    have := group_even E U hp g
    have := heven g
    omega
  have hd' (g v) : -(d : ℤ) ≤ Δ g v ∧ Δ g v ≤ d := by
    have := hd g v
    unfold Δ
    omega
  obtain ⟨I,hI,x,y,i,j,sign,hxy,hsg,hcls,hM,hm,hnet⟩ := requests cls π Δ hv hz he' hd'
  obtain ⟨U',heq,hs',h⟩ := correct E colour x y i j cls sign U F f B hp hinj hf
    hb hs he hu hxy hsg hcls hM hm hr.1 hr.2
  refine ⟨U',heq,hs',fun g v => ?_⟩
  have hh := h g v
  rw [hnet] at hh
  unfold Δ at hh
  omega

end ListEFL.Schedule
end Repair

section Initial
/-! # Restoring the prescribed number of groups per pair -/
namespace ListEFL.Schedule
open Finset Reserve Orientation
variable {A G V : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V] {k m q l : ℕ}

/-- Change a set of permitted groups without changing any membership
already at quota. -/
theorem resize (C F X : Finset G) (hs : Disjoint C F)
    (h₁ : C.card ≤ m+k) (h₂ : m ≤ C.card+k)
    (h₃ : X.card ≤ m) (h₄ : m + F.card + X.card ≤ Fintype.card G) :
    ∃ U Y : Finset G, U.card = m ∧ Disjoint U F ∧ Y.card ≤ k ∧ Disjoint Y X ∧
      ∀ g ∉ Y, g ∈ U ↔ g ∈ C := by
  by_cases h : m ≤ C.card
  · have hh := card_sdiff_add_card_inter C X
    have hi : (C ∩ X).card ≤ X.card := card_le_card inter_subset_right
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (show C.card - m ≤ (C \ X).card by omega)
    refine ⟨C \ Y,Y,?_,hs.mono_left sdiff_subset,by omega,
      disjoint_left.mpr (fun _ ha => (mem_sdiff.mp (hY ha)).2),?_⟩
    · rw [card_sdiff_of_subset (hY.trans sdiff_subset),hy]
      omega
    · intro g hg
      simp [hg]
  · have hu := (card_union_le (C ∪ F) X).trans
      (Nat.add_le_add_right (card_union_le C F) _)
    have hh : m - C.card ≤ (C ∪ F ∪ X)ᶜ.card := by rw [card_compl]; omega
    obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq hh
    have hn (g) (hg : g ∈ Y) : (g ∉ C ∧ g ∉ F) ∧ g ∉ X := by
      simpa only [mem_compl,mem_union,not_or] using hY hg
    have hc : Disjoint C Y := disjoint_left.mpr fun g hg hy => (hn g hy).1.1 hg
    refine ⟨C ∪ Y,Y,?_,?_,by omega,disjoint_left.mpr (fun g hg => (hn g hg).2),?_⟩
    · rw [card_union_of_disjoint hc,hy]; omega
    · exact disjoint_left.mpr fun g hg => (mem_union.mp hg).elim
        (fun hc' => disjoint_left.mp hs hc') (fun hy' => (hn _ hy').1.2)
    · intro g hg; simp [hg]

variable (E : A → Finset V) (Y : A → Finset G) (S : Finset A)

def count (v : V) (g : G) := (S.filter fun a => v ∈ E a ∧ g ∈ Y a).card

def full (q : ℕ) (v : V) := univ.filter fun g => q ≤ count E Y S v g

omit [DecidableEq A] in
theorem full_count (hdeg : ∀ v, deg E v ≤ Fintype.card V)
    (hk : ∀ a ∈ S, (Y a).card ≤ k) (hq : 0 < q) (hl : Fintype.card V*k ≤ q*l) (v : V) :
    (full E Y S q v).card ≤ l := by
  have ht : ∑ g, count E Y S v g = ∑ a ∈ S.filter (fun a => v ∈ E a), (Y a).card := by
    unfold count
    simp_rw [card_filter]
    rw [sum_comm,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    by_cases h : v ∈ E a <;> simp [h]
  have h := sum_le_sum (s := full E Y S q v) fun g hg =>
    show q ≤ count E Y S v g from (mem_filter.mp hg).2
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h
  have he := h.trans (sum_le_sum_of_subset (subset_univ _))
  rw [ht] at he
  have he' := he.trans (sum_le_sum (fun a ha => hk a (mem_filter.mp ha).1))
  rw [sum_const,Nat.nsmul_eq_mul] at he'
  have hv : (S.filter fun a => v ∈ E a).card ≤ Fintype.card V :=
    (card_le_card (filter_subset_filter _ (subset_univ S))).trans (hdeg v)
  exact Nat.le_of_mul_le_mul_left (he'.trans ((Nat.mul_le_mul_right k hv).trans hl)) hq

omit [Fintype A] [Fintype G] [Fintype V] in
theorem count_insert {a : A} (ha : a ∉ S) (T : Finset G) (v : V) (g : G) :
    count E (Function.update Y a T) (insert a S) v g =
    count E Y S v g + if v ∈ E a ∧ g ∈ T then 1 else 0 := by
  have he : (S.filter fun b => v ∈ E b ∧ g ∈ Function.update Y a T b) =
      S.filter fun b => v ∈ E b ∧ g ∈ Y b := by
    refine filter_congr fun b hb => ?_
    rw [Function.update_of_ne (show b ≠ a from fun h => ha (h ▸ hb))]
  unfold count
  rw [filter_insert,he,Function.update_self]
  split
  · rw [card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]
  · simp

theorem initial (C F : A → Finset G) (M : A → ℕ)
    (hp : ∀ a, (E a).card = 2) (hdeg : ∀ v, deg E v ≤ Fintype.card V)
    (h₀ : ∀ a, Disjoint (C a) (F a))
    (h₁ : ∀ a, (C a).card ≤ M a+k) (h₂ : ∀ a, M a ≤ (C a).card+k)
    (h₃ : ∀ a, 2*l ≤ M a) (h₄ : ∀ a, M a + (F a).card + 2*l ≤ Fintype.card G)
    (hq : 0 < q) (hl : Fintype.card V*k ≤ q*l) :
    ∃ U Y : A → Finset G, (∀ a ∈ S, (U a).card = M a ∧ Disjoint (U a) (F a) ∧
      (Y a).card ≤ k ∧ ∀ g ∉ Y a, g ∈ U a ↔ g ∈ C a) ∧
      ∀ v g, count E Y S v g ≤ q := by
  induction S using Finset.induction_on with
  | empty => exact ⟨C,C,by simp,by simp [count]⟩
  | @insert a S ha ih =>
    obtain ⟨U,Y,hU,hY⟩ := ih
    let X v := full E Y S q v
    have hx (v) : (X v).card ≤ l := full_count E Y S hdeg
      (fun b hb => (hU b hb).2.2.1) hq hl v
    obtain ⟨v,w,_,he⟩ := card_eq_two.mp (hp a)
    have hX : (X v ∪ X w).card ≤ 2*l := (card_union_le _ _).trans
      ((Nat.add_le_add (hx _) (hx _)).trans (by omega))
    obtain ⟨Z,T,hz,hf,ht,htx,he'⟩ := resize (C a) (F a) (X v ∪ X w) (h₀ a) (h₁ a) (h₂ a)
      (hX.trans (h₃ a)) ((Nat.add_le_add_left hX _).trans (h₄ a))
    refine ⟨Function.update U a Z,Function.update Y a T,?_,?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl|hb'
      · simp only [Function.update_self]; exact ⟨hz,hf,ht,he'⟩
      · have hn : b ≠ a := fun h => ha (h ▸ hb')
        rw [Function.update_of_ne hn,Function.update_of_ne hn]
        exact hU _ hb'
    · intro u g
      rw [count_insert E Y S ha]
      split
      next h =>
        have hn : g ∉ X u := by
          have hh := h.1
          rw [he] at hh
          simp only [mem_insert,mem_singleton] at hh
          rcases hh with rfl|rfl
          · exact fun hg => disjoint_left.mp htx h.2 (mem_union_left _ hg)
          · exact fun hg => disjoint_left.mp htx h.2 (mem_union_right _ hg)
        exact Nat.lt_of_not_ge fun h' => hn (mem_filter.mpr ⟨mem_univ _,h'⟩)
      next => simpa using hY u g

end ListEFL.Schedule
end Initial

section Fresh
/-! # Balanced labels on a simple support after the initial changes -/
namespace ListEFL.Schedule
open Finset Reserve Labels Orientation Groups Demands
variable {A V G J : Type} [Fintype A] [Fintype V] [Fintype J] [Fintype G]
  [DecidableEq V] [DecidableEq G] [AddCommGroup J] [DecidableEq J]
  (E : A → Finset V) (U F : A → Finset G) (f : V → J × J) (colour : A → J) (cls : G → J)
  {b z : ℕ}

omit [Fintype A] [Fintype V] [Fintype J] in
theorem label_edges (hp : ∀ a, (E a).card = 2) :
    ∃ colour : A → J, ∀ a v w, E a = {v,w} → colour a = mark (f v) (f w) := by
  choose x y hxy hE using fun a => card_eq_two.mp (hp a)
  refine ⟨fun a => mark (f (x a)) (f (y a)),fun a v w he => ?_⟩
  change mark (f (x a)) (f (y a)) = _
  have hv : x a ∈ ({v,w} : Finset V) := by rw [← he,hE]; simp
  have hw : y a ∈ ({v,w} : Finset V) := by rw [← he,hE]; simp
  simp only [mem_insert,mem_singleton] at hv hw
  rcases hv with hv|hv <;> rcases hw with hw|hw
  · exact (hxy _ (hv.trans hw.symm)).elim
  · rw [hv,hw]
  · rw [hv,hw,symmetric]
  · exact (hxy _ (hv.trans hw.symm)).elim

theorem degree_bound (hp : ∀ a, (E a).card = 2) (hi : Function.Injective E) (v : V) :
    deg E v ≤ Fintype.card V := by
  obtain ⟨h,_,hi'⟩ := opposite_end E hp hi v
  rw [← card_univ]
  exact card_le_card_of_injOn h (fun _ _ => mem_univ _)
    (fun a ha b hb => hi' _ _ (mem_filter.mp ha).2 (mem_filter.mp hb).2)

noncomputable def excluded (g : G) (v : V) : Finset V := by
  classical
  exact (univ.filter fun w => ∃ a, E a = {v,w} ∧ fresh colour cls U F g a)ᶜ

omit [Fintype J] [Fintype G] [AddCommGroup J] [DecidableEq G] [DecidableEq J] in
theorem outside (g : G) (v w : V) :
    w ∉ excluded E U F colour cls g v ↔ ∃ a, E a = {v,w} ∧ fresh colour cls U F g a := by
  classical
  simp [excluded]

omit [Fintype J] [Fintype G] [AddCommGroup J] [DecidableEq G] [DecidableEq J] in
theorem excluded_symm (g : G) (v w : V) (hw : w ∈ excluded E U F colour cls g v) :
    v ∈ excluded E U F colour cls g w := by
  by_contra h
  obtain ⟨a,ha,hf⟩ := (outside E U F colour cls _ _ _).mp h
  exact (outside E U F colour cls _ _ _).mpr ⟨a,ha.trans (pair_comm _ _),hf⟩ hw

omit [Fintype G] in
/-- Off a sparse exceptional set of incidences, each edge has precisely
its provisional class membership. -/
theorem fresh_counts (hp : ∀ a, (E a).card = 2) (hi : Function.Injective E)
    (hz : ∀ v, Fintype.card V ≤ deg E v + z) (hf : Balanced f)
    (hc : ∀ a v w, E a = {v,w} → colour a = mark (f v) (f w))
    (T : A → Finset G) (ht : ∀ v g, count E T univ v g ≤ b)
    (hgood : ∀ a g, g ∉ T a → fresh colour cls U F g a) (g : G) (v : V) :
    (excluded E U F colour cls g v).card ≤ z+b ∧
    Fintype.card V ≤ deg (graph E U g) v + Fintype.card J * (width V J+1) + (z+b) ∧
    deg (graph E U g) v + Fintype.card J * width V J ≤ Fintype.card V + b := by
  classical
  let S := univ.filter fun a => v ∈ E a
  let R := S.filter fun a => g ∉ T a
  let A₁ := S.filter fun a => g ∈ U a
  let A₂ := R.filter fun a => g ∈ U a
  let A₃ := R.filter fun a => g ∉ U a
  let L := univ.filter fun y => mark (f v) (f y) = cls g
  obtain ⟨h,he,h'⟩ := opposite_end E hp hi v
  have hR : S.card ≤ R.card + b := by
    have hh := card_filter_add_card_filter_not (s := S) fun a => g ∈ T a
    have hb : (S.filter fun a => g ∈ T a).card ≤ b := by
      simpa only [count,S,filter_filter] using ht v g
    unfold R
    omega
  have ha : A₁.card = deg (graph E U g) v := by
    unfold graph
    rw [restricted_degree,degree]
    unfold rows A₁ S
    rw [filter_filter,filter_filter]
    exact congrArg Finset.card (filter_congr fun _ _ => and_comm)
  have h₂ : A₂ ⊆ A₁ := fun a ha => mem_filter.mpr
    ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have h₃ : A₁.card ≤ A₂.card + b := by
    have hsub : A₁ ⊆ A₂ ∪ (S.filter fun a => g ∈ T a) := by
      intro a ha
      obtain ⟨ha,hu⟩ := mem_filter.mp ha
      by_cases hg : g ∈ T a
      · exact mem_union_right _ (mem_filter.mpr ⟨ha,hg⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hg⟩,hu⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    simpa only [count,S,filter_filter] using ht v g
  have hh (a) (ha : a ∈ R) :
      h a ∉ excluded E U F colour cls g v ∧ (g ∈ U a ↔ h a ∉ L) := by
    obtain ⟨ha,ht⟩ := mem_filter.mp ha
    have he' := (he a (mem_filter.mp ha).2).1
    have hu := hgood a g ht
    refine ⟨(outside E U F colour cls _ _ _).mpr ⟨a,he',hu⟩,?_⟩
    simpa only [L,mem_filter,mem_univ,true_and,← hc a _ _ he'] using hu.2
  have hin : Set.InjOn h ↑R := fun a ha b hb => h' _ _
    (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2
  have h₄ : R.card ≤ (excluded E U F colour cls g v)ᶜ.card :=
    card_le_card_of_injOn h (fun a ha => mem_compl.mpr (hh a ha).1) hin
  have h₅ : A₂.card ≤ Lᶜ.card := card_le_card_of_injOn h
    (fun a ha => mem_compl.mpr ((hh a (mem_filter.mp ha).1).2.mp (mem_filter.mp ha).2))
    (hin.mono (filter_subset _ _))
  have h₆ : A₃.card ≤ L.card := card_le_card_of_injOn h
    (fun a ha => by
      obtain ⟨ha,hu⟩ := mem_filter.mp ha
      by_contra hl
      exact hu ((hh a ha).2.mpr hl)) (hin.mono (filter_subset _ _))
  have h₇ : A₂.card + A₃.card = R.card := card_filter_add_card_filter_not _
  have h₈ : Fintype.card V ≤ S.card + z := hz v
  have h₉ := card_le_card h₂
  have h₁₀ : Fintype.card J * width V J ≤ L.card ∧
      L.card ≤ Fintype.card J * (width V J+1) := Labels.star f hf v (cls g)
  rw [card_compl] at h₄ h₅
  have := card_le_univ (excluded E U F colour cls g v)
  have := card_le_univ L
  omega

end ListEFL.Schedule
end Fresh

section Allocate
/-! # The group degree-selection theorem of Section 8.5 -/
namespace ListEFL.Schedule
open Finset Orientation Groups Labels
variable {A V G J : Type} [Fintype A] [Fintype V] [Fintype G] [Fintype J]
  [DecidableEq V] [DecidableEq G] [AddCommGroup J] [DecidableEq J]
  {m t l r a b z L k q h d Q R : ℕ}

omit [Fintype J] [AddCommGroup J] in
theorem provisional (cls : G → J) (e : J) (F : Finset G) (M : ℕ)
    (hcls : (univ.filter fun g => cls g = e).card = L)
    (hF : F.card ≤ a) (hM : m ≤ M ∧ M ≤ t)
    (hlo : Fintype.card G ≤ m+L+k) (hhi : t+L+a ≤ Fintype.card G+k) :
    let C := (univ.filter fun g => cls g ≠ e) \ F
    C.card ≤ M+k ∧ M ≤ C.card+k := by
  let S := univ.filter fun g => cls g ≠ e
  have he : L + S.card = Fintype.card G := by
    simpa only [hcls,card_univ] using
      (card_filter_add_card_filter_not (s := univ) fun g => cls g = e)
  have hs := card_sdiff_add_card_inter S F
  have hf := (card_le_card (inter_subset_right (s₁ := S) (s₂ := F))).trans hF
  change (S \ F).card ≤ M+k ∧ M ≤ (S \ F).card+k
  omega

omit [Fintype V] [Fintype G] in
theorem count_union (E : A → Finset V) (F Y : A → Finset G) (v : V) (g : G) :
    count E (fun i => F i ∪ Y i) univ v g ≤ count E F univ v g + count E Y univ v g := by
  classical
  unfold count
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro i hi
  obtain ⟨hv,hg⟩ := (mem_filter.mp hi).2
  exact mem_union.mpr ((mem_union.mp hg).imp
    (fun h => mem_filter.mpr ⟨mem_univ _,hv,h⟩)
    (fun h => mem_filter.mpr ⟨mem_univ _,hv,h⟩))

/-- All bounds are finite. The number of groups can be arbitrarily large
compared with the order. Parameter h limits the number of groups already
at quota at an endpoint. Parameters Q and R control the path interiors. -/
theorem allocate (V : Type) [Fintype V] [DecidableEq V] (cls : G → J) (π : Shifts cls)
    (hcls : ∀ e, (univ.filter fun g => cls g = e).card = L)
    (hv : 2 ≤ Fintype.card V)
    (hlo : Fintype.card G ≤ m+L+k) (hhi : t+L+a ≤ Fintype.card G+k)
    (h₃ : 2*h ≤ m) (h₄ : t+a+2*h ≤ Fintype.card G)
    (hq : 0 < q) (hh : Fintype.card V*k ≤ q*h)
    (h₅ : l+1 + Fintype.card J * (width V J+1) + (z+(b+q)) ≤ Fintype.card V+d)
    (h₆ : Fintype.card V + (b+q) + r ≤ l + Fintype.card J * width V J + d)
    (hr : Room V J (z+(b+q)) d Q R) :
    Allocation V G m t l r a b z := by
  classical
  intro A _ E F M D hp hinj hz hm ha hb hd heven hsum
  obtain ⟨f,hf⟩ := exists_balanced V J
  obtain ⟨colour,hc⟩ := label_edges E f hp
  let C (i : A) := (univ.filter fun g => cls g ≠ colour i) \ F i
  have hC (i) : (C i).card ≤ M i+k ∧ M i ≤ (C i).card+k :=
    provisional cls (colour i) (F i) (M i) (hcls _) (ha i) (hm i) hlo hhi
  obtain ⟨U,Y,hU,hY⟩ := initial E univ C F M hp (degree_bound E hp hinj)
    (fun i => disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    (fun i => (hC i).1) (fun i => (hC i).2) (fun i => h₃.trans (hm i).1)
    (fun i => by have := hm i; have := ha i; omega) hq hh
  have hu (i) := hU i (mem_univ i)
  let T (i : A) := F i ∪ Y i
  have ht (v g) : count E T univ v g ≤ b+q := (count_union E F Y v g).trans
    (Nat.add_le_add (hb v g) (hY v g))
  have hfr (i g) (hg : g ∉ T i) : fresh colour cls U F g i := by
    have hf' : g ∉ F i := fun h => hg (mem_union_left _ h)
    have hy : g ∉ Y i := fun h => hg (mem_union_right _ h)
    exact ⟨hf',by rw [(hu i).2.2.2 g hy]; simp [C,hf',eq_comm]⟩
  have hcnt := fresh_counts E U F f colour cls hp hinj hz hf hc T ht hfr
  let B := excluded E U F colour cls
  have hB (g v) : (B g v).card ≤ z+(b+q) := (hcnt g v).1
  have he (g v w) (hw : w ∉ B g v) :
      ∃ i, E i = {v,w} ∧ fresh colour cls U F g i ∧ colour i = mark (f v) (f w) := by
    obtain ⟨i,hi,hg⟩ := (outside E U F colour cls g v w).mp hw
    exact ⟨i,hi,hg,hc _ _ _ hi⟩
  have heq (i) : (U i).card = M i := (hu i).1
  have hsum' (v) : ∑ g, D g v = ∑ i ∈ univ.filter (fun i => v ∈ E i), (U i).card := by
    simp_rw [heq]
    exact hsum v
  have hdist (g v) : D g v ≤ deg (graph E U g) v + d ∧
      deg (graph E U g) v ≤ D g v + d := by
    have := hd g v
    have := (hcnt g v).2
    omega
  obtain ⟨U',hcard,hok,hdeg⟩ := repair E U F D colour cls π f B hp hinj hv hf hB
    (excluded_symm E U F colour cls) he
    (fun i _ hg => disjoint_left.mp (hu i).2.1 hg) hsum' heven hdist hr
  exact ⟨U',fun i => (hcard i).trans (heq i),hok,hdeg⟩

/-- Groups can be indexed by a class and a position in that class.
The two shifts only change the first coordinate. -/
def shifts (K L : ℕ) (hK : 3 ≤ K) :
    Shifts (Prod.fst : Fin K × Fin L → Fin K) := by
  let _ : NeZero K := ⟨by omega⟩
  let a : Fin K := ⟨1,by omega⟩
  let b : Fin K := ⟨2,by omega⟩
  let move (j : Fin K) := Equiv.prodCongr (Equiv.addRight j) (Equiv.refl (Fin L))
  have ha : a ≠ 0 := by intro h; have := congrArg Fin.val h; simp [a] at this
  have hb : b ≠ 0 := by intro h; have := congrArg Fin.val h; simp [b] at this
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; simp [a,b] at this
  refine ⟨move a,move b,?_,?_,?_⟩
  · intro g
    change g.1 + a ≠ g.1
    simpa using ha
  · intro g
    change g.1 + b ≠ g.1
    simpa using hb
  · intro g
    change g.1 + a ≠ g.1 + b
    exact fun he => hab (add_left_cancel he)

theorem classes (K L : ℕ) (e : Fin K) :
    (univ.filter fun g : Fin K × Fin L => g.1 = e).card = L := by
  rw [card_filter,Fintype.sum_prod_type,sum_eq_single e]
  · simp
  · intro a _ ha; simp [ha]
  · simp

/-- Fully numerical form of the degree selection theorem. -/
theorem allocation_fin (V : Type) [Fintype V] [DecidableEq V] {K : ℕ} (hK : 3 ≤ K)
    (hv : 2 ≤ Fintype.card V)
    (hlo : K*L ≤ m+L+k) (hhi : t+L+a ≤ K*L+k)
    (h₃ : 2*h ≤ m) (h₄ : t+a+2*h ≤ K*L)
    (hq : 0 < q) (hh : Fintype.card V*k ≤ q*h)
    (h₅ : l+1 + K*(Fintype.card V/(K*K)+1) + (z+(b+q)) ≤ Fintype.card V+d)
    (h₆ : Fintype.card V + (b+q) + r ≤ l + K*(Fintype.card V/(K*K)) + d)
    (h₇ : 24*(Fintype.card V * (2*(6*(d+1)))) ≤ (Q+1)*R)
    (h₈ : R + 2*(2*(z+(b+q))+4*(Q+6+6*(4*(6*(d+1))))) + 7 ≤ Fintype.card V/(K*K)) :
    Allocation V (Fin K × Fin L) m t l r a b z := by
  let _ : NeZero K := ⟨by omega⟩
  apply allocate V Prod.fst (shifts K L hK) (classes K L) hv (k := k)
    (q := q) (h := h) (d := d) (Q := Q) (R := R)
  · simpa using hlo
  · simpa using hhi
  · exact h₃
  · simpa using h₄
  · exact hq
  · exact hh
  · simpa [width] using h₅
  · simpa [width] using h₆
  · exact ⟨h₇,by simpa [width] using h₈⟩

end ListEFL.Schedule
end Allocate

section DenseReduction
/-! # Dense colourings reduced to the nonnegative triangle design input -/
namespace ListEFL.Demands
open Groups Schedule

/-- Numerical choices for the large-multiplicity argument. Here n is
the actual order of the graph. Its palette has N colours. K classes
of L groups each are used. All conditions are on natural numbers. -/
structure GroupScales (n N t u w e : ℕ) where
  K : ℕ
  L : ℕ
  m : ℕ
  l : ℕ
  r : ℕ
  a : ℕ
  b : ℕ
  k : ℕ
  s : ℕ
  d : ℕ
  z : ℕ
  B : ℕ
  q : ℕ
  S : ℕ
  f : ℕ
  k₀ : ℕ
  h : ℕ
  q₀ : ℕ
  d₀ : ℕ
  Q : ℕ
  R : ℕ
  classes : 3 ≤ K
  order : 2 ≤ n
  groups : 0 < K*L
  floor : N / (K*L) = l
  mult : 0 < t
  lower : 0 < m
  cutoff : 0 < d
  retain : m+d ≤ t+1
  near : t*n ≤ N + z
  deletion : t*(w+z) ≤ d*B
  quota : 0 < q
  total : n*B ≤ 2*(q*S)
  colours : 3*w + 2*B + S < N
  support : z+(w+B) ≤ t*k
  test : 0 < r
  row : r+1 ≤ s
  split : 12*(w+B) ≤ r*(K*L)
  vertices : 16*n ≤ 2^r
  positions : 32*(l+1) ≤ 2^r
  rejected : 16*(w+B) ≤ (s+1)*a
  star : 16*((l+1)*(w+B) + (r+1)*N) ≤ b*((s+1)*m)
  copy : 16*(w+B) ≤ (s+1)*m
  incidence : 12*(w+B) ≤ r*m
  close₁ : n ≤ l+f
  close₂ : l+1 ≤ n+f
  rich₁ : 4*(f+2*s+(u+2*q)) < n
  rich₂ : 4*(s+s) < l
  tolerance : f+s+2*s+(u+2*q) ≤ e
  adjust₁ : K*L ≤ m+L+k₀
  adjust₂ : t+L+a ≤ K*L+k₀
  shrink : 2*h ≤ m
  enlarge : t+a+2*h ≤ K*L
  initial : 0 < q₀
  charge : n*k₀ ≤ q₀*h
  deviation₁ : l+1 + K*(n/(K*K)+1) + (k+(b+q₀)) ≤ n+d₀
  deviation₂ : n + (b+q₀) + r ≤ l + K*(n/(K*K)) + d₀
  load : 24*(n*(2*(6*(d₀+1)))) ≤ (Q+1)*R
  room : R + 2*(2*(k+(b+q₀))+4*(Q+6+6*(4*(6*(d₀+1))))) + 7 ≤ n/(K*K)

variable {V : Type} [Fintype V] [DecidableEq V] {N t u w e : ℕ}

/-- For these parameters only the *unit* physical target is needed.
Both possible group sizes are covered. -/
theorem many (c : GroupScales (Fintype.card V) N t u w e)
    (hi : ∀ j, c.l ≤ j → j ≤ c.l+1 → Integral V 1 j e) : Dense V t N u w := by
  have ha := allocation_fin V c.classes c.order c.adjust₁ c.adjust₂ c.shrink c.enlarge
    c.initial c.charge c.deviation₁ c.deviation₂ c.load c.room
  exact many_of_integral ha hi (by simpa using c.groups) (by simpa using c.floor)
    c.mult c.lower c.cutoff c.retain c.near c.deletion c.quota c.total c.colours c.support
    c.test c.row (by simpa using c.split) c.vertices c.positions c.rejected c.star
    c.copy c.incidence c.close₁ c.close₂ c.rich₁ c.rich₂ c.tolerance

end ListEFL.Demands
end DenseReduction

section ScaleArithmetic
/-! # Integer estimates for the grouping parameters -/
namespace ListEFL.Scale
variable {n N t K L X Y T z w l : ℕ}

theorem grow (hT : 1000000 ≤ T) (x j : ℕ) :
    1000000 * (T^j*x) ≤ T^(j+1)*x := by
  rw [pow_succ]
  linarith only [Nat.mul_le_mul_right (T^j*x) hT]

theorem layers (hT : 1000000 ≤ T) (x : ℕ) :
    1000000*x ≤ T*x ∧ 1000000*(T*x) ≤ T^2*x ∧ 1000000*(T^2*x) ≤ T^3*x ∧
    1000000*(T^3*x) ≤ T^4*x ∧ 1000000*(T^4*x) ≤ T^5*x ∧ 1000000*(T^5*x) ≤ T^6*x ∧
    1000000*(T^6*x) ≤ T^7*x ∧ 1000000*(T^7*x) ≤ T^8*x := by
  exact ⟨Nat.mul_le_mul_right x hT,by simpa using grow hT x 1,grow hT x 2,grow hT x 3,
    grow hT x 4,grow hT x 5,grow hT x 6,grow hT x 7⟩

theorem power_lower (h : 4 ≤ X) : X*X ≤ 2^X := by
  induction X, h using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; nlinarith

theorem round_groups (hK : 100 ≤ K) (hL : L = t/(K-1)+1) :
    t + L ≤ K*L ∧ K*L ≤ t + L + K := by
  have h := Nat.mul_div_le t (K-1)
  have h' := Nat.lt_mul_div_succ t (by omega : 0 < K-1)
  have he : K*L = (K-1)*L + L := by
    rw [← Nat.succ_mul]
    exact congrArg (fun n => n*L) (by omega : K = (K-1).succ)
  have hh : (K-1)*L = (K-1)*(t/(K-1))+(K-1) := by rw [hL,Nat.mul_add,Nat.mul_one]
  rw [← hL] at h'
  omega

theorem group_size (hK : 100 ≤ K) (hX : K ≤ X) (hY : K ≤ Y) (hT : 0 < T)
    (hn : n ≤ 2*(T^8*X)) (ht : T^8*Y ≤ t) (ht' : 0 < t)
    (hL : L = t/(K-1)+1) (hl : l = N/(K*L))
    (hz : t*n ≤ N+z) (hz' : N ≤ t*n+z) (hz₀ : z ≤ X*Y) :
    n ≤ l + n/K + 5*X ∧ l + n/K ≤ n + X := by
  obtain ⟨h₁,h₂⟩ := round_groups hK hL
  let P := K*L
  have hp : 0 < P := by unfold P; omega
  have hp' : t ≤ P := by unfold P; omega
  have hl₁ : P*l ≤ N := by rw [hl]; exact Nat.mul_div_le _ _
  have hl₂ : N ≤ P*l + P := by
    rw [← Nat.mul_succ,hl]
    exact (Nat.lt_mul_div_succ N hp).le
  have hs : P*(n/K) ≤ L*n := by
    unfold P
    rw [Nat.mul_comm K L,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have hs' : L*n ≤ P*(n/K)+P := by
    rw [← Nat.mul_succ]
    unfold P
    rw [Nat.mul_comm K L,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.lt_mul_div_succ n (by omega : 0<K)).le
  have hy : Y ≤ P := (Nat.le_mul_of_pos_left _ (by positivity : 0 < T^8)).trans (ht.trans hp')
  have hZ : z ≤ P*X := hz₀.trans (by rw [Nat.mul_comm X Y]; exact Nat.mul_le_mul_right X hy)
  have hkn : K*n ≤ 2*(P*X) := by
    calc
      _ ≤ Y*(2*(T^8*X)) := Nat.mul_le_mul hY hn
      _ = 2*((T^8*Y)*X) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right X (ht.trans hp'))
  have h₃ := Nat.mul_le_mul_right n h₁
  have h₄ := Nat.mul_le_mul_right n h₂
  have h₅ := Nat.le_mul_of_pos_right P (by omega : 0 < X)
  unfold P at *
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hp <;>
    linarith only [h₃,h₄,h₅,hkn,hZ,hz,hz',hl₁,hl₂,hs,hs']

theorem grid_error (hK : 0 < K) (n : ℕ) :
    K*(n/(K*K)) ≤ n/K ∧ n/K ≤ K*(n/(K*K)) + K := by
  constructor
  · rw [Nat.le_div_iff_mul_le hK]
    have h := Nat.mul_div_le n (K*K)
    linarith only [h]
  · apply Nat.le_of_mul_le_mul_left _ hK
    have h := Nat.lt_mul_div_succ n (Nat.mul_pos hK hK)
    have hh := Nat.mul_div_le n K
    linarith only [h,hh]

end ListEFL.Scale
end ScaleArithmetic

section Pay
/-! # Paying for the pruning and copy-assignment errors -/
namespace ListEFL.Scale
variable {n N t m P X Y T z w l : ℕ}

theorem palette (hT : 1000000 ≤ T) (hx : 0 < X) (hy : 0 < Y)
    (hn : T^8*X ≤ n) (hn' : n ≤ 2*(T^8*X)) (ht : T^8*Y ≤ t) (ht' : t ≤ 2*(T^8*Y))
    (hz : t*n ≤ N+z) (hz' : N ≤ t*n+z) (hw : w+z ≤ X*Y) :
    T^15*(X*Y) + 3*w + 2*(2*(T^6*(X*Y))) < N ∧ N ≤ 5*(T^16*(X*Y)) := by
  have hl : T^16*(X*Y) ≤ t*n := by
    refine le_trans ?_ (Nat.mul_le_mul ht hn)
    exact le_of_eq (by ring)
  have hu : t*n ≤ 4*(T^16*(X*Y)) :=
    (Nat.mul_le_mul ht' hn').trans (le_of_eq (by ring))
  have h₁ : 1000000*(T^15*(X*Y)) ≤ T^16*(X*Y) := grow hT (X*Y) 15
  have h₂ := Nat.mul_le_mul_right (X*Y) (show T^6 ≤ T^15 from Nat.pow_le_pow_right
    (by omega : 0 < T) (by decide))
  have h₃ := Nat.le_mul_of_pos_left (X*Y) (show 0 < T^6 by positivity)
  have := Nat.mul_pos hx hy
  omega

theorem star_error (hT : 1000000 ≤ T) (hx : 0 < X)
    (hn : n ≤ 2*(T^8*X)) (hN : N ≤ 5*(T^16*(X*Y))) (hl : l ≤ n+X)
    (hw : w ≤ X*Y) (hm : T^8*Y ≤ 2*m) :
    16*((l+1)*(w+2*(T^6*(X*Y))) + (X+1)*N) ≤ (T^2*X)*((T^7*X+1)*m) := by
  have hl' : l+1 ≤ 4*(T^8*X) := by
    have := Nat.le_mul_of_pos_left X (show 0 < T^8 by positivity)
    omega
  have hw' : w+2*(T^6*(X*Y)) ≤ 3*(T^6*(X*Y)) := by
    have := Nat.le_mul_of_pos_left (X*Y) (show 0 < T^6 by positivity)
    omega
  have h₁ := Nat.mul_le_mul hl' hw'
  have h₂ := Nat.mul_le_mul (show X+1 ≤ 2*X by omega) hN
  have h₃ := Nat.mul_le_mul_right (X*X*Y)
    (show T^14 ≤ T^16 from Nat.pow_le_pow_right (by omega : 0 < T) (by decide))
  have h₄ : 1000000*(T^16*(X*X*Y)) ≤ T^17*(X*X*Y) := grow hT (X*X*Y) 16
  have h₅ := Nat.mul_le_mul_left (T^9*X*X) hm
  have h₆ := Nat.zero_le (T^2*X*m)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,Nat.zero_le (T^16*(X*X*Y))]

theorem charges (hT : 1000000 ≤ T)
    (hn : n ≤ 2*(T^8*X)) (ht : T^8*Y ≤ t) (ht' : t ≤ 2*(T^8*Y))
    (hp : t ≤ P) (hm : T^8*Y ≤ 2*m) (hw : w+z ≤ X*Y) :
    let B := 2*(T^6*(X*Y))
    t*(w+z) ≤ T^2*Y*B ∧ n*B ≤ 2*(X*(T^15*(X*Y))) ∧ z+(w+B) ≤ t*X ∧
    12*(w+B) ≤ X*P ∧ 16*(w+B) ≤ (T^7*X+1)*(T*Y) ∧
    16*(w+B) ≤ (T^7*X+1)*m ∧ 12*(w+B) ≤ X*m := by
  let B := 2*(T^6*(X*Y))
  have ht₀ : 0 < T := by omega
  have hw' : 32*(w+B+z) ≤ T^8*(X*Y) := by
    have := layers hT (X*Y)
    unfold B
    omega
  have h₁ : T^8*(X*Y) ≤ t*X := by linarith only [Nat.mul_le_mul_right X ht]
  have h₂ : T^8*(X*Y) ≤ 2*(X*m) := by linarith only [Nat.mul_le_mul_left X hm]
  have h₃ : X*m ≤ (T^7*X+1)*m := Nat.mul_le_mul_right _ (by
    have := Nat.le_mul_of_pos_left X (show 0 < T^7 by positivity)
    omega)
  have h₄ : T^8*(X*Y) ≤ (T^7*X+1)*(T*Y) := by linarith only [Nat.zero_le (T*Y)]
  have h₅ : t*X ≤ X*P := by rw [Nat.mul_comm t]; exact Nat.mul_le_mul_left _ hp
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact (Nat.mul_le_mul ht' hw).trans (le_of_eq (by ring))
  · have hh := Nat.mul_le_mul_right B hn
    unfold B at hh
    have hs : 1000000*(T^14*(X*X*Y)) ≤ T^15*(X*X*Y) := grow hT (X*X*Y) 14
    linarith only [hh,hs,Nat.zero_le (T^14*(X*X*Y))]
  all_goals unfold B at *; omega

end ListEFL.Scale
end Pay

section GroupSize
/-! # Controlling the initial group correction and the path packing -/
namespace ListEFL.Scale
variable {n t K L X Y T l : ℕ}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem path_cost (hT : 1000000 ≤ T) (hK : 1000000*(K*K) ≤ T)
    (hkp : 100 ≤ K) (hx : 0 < X)
    (hn : T^8*X ≤ n) (hn' : n ≤ 2*(T^8*X)) :
    let S := T^7*X
    let d := T^5*X
    24*(n*(2*(6*(d+1)))) ≤ (S+1)*S ∧
    S + 2*(2*(X+(T^2*X+4*(T^4*X)))+4*(S+6+6*(4*(6*(d+1))))) + 7 ≤ n/(K*K) := by
  have hs := layers hT X
  constructor
  · have hh := Nat.mul_le_mul hn' (show T^5*X+1 ≤ 2*(T^5*X) by omega)
    have hr : 1000000*(T^13*(X*X)) ≤ T^14*(X*X) := grow hT (X*X) 13
    linarith only [hh,hr,Nat.zero_le (T^13*(X*X)),Nat.zero_le (T^7*X)]
  · have h : 1000000*(T^7*X) ≤ n/(K*K) := by
      rw [Nat.le_div_iff_mul_le (by positivity : 0 < K*K)]
      linarith only [Nat.mul_le_mul_right (T^7*X) hK,hn]
    omega

theorem initial_cost (hT : 1000000 ≤ T) (hK : 100 ≤ K) (hk : 1000000*(K*K) ≤ T)
    (hY : K ≤ Y) (ht : T^8*Y ≤ t) (hL : L = t/(K-1)+1) (n X : ℕ)
    (hn : n ≤ 2*(T^8*X)) :
    let m := t-T^2*Y
    T^8*Y ≤ 2*m ∧ 0 < m ∧ K*L ≤ m+L+2*(T^2*Y) ∧
    t+L+T*Y ≤ K*L+2*(T^2*Y) ∧ 2*(T^6*Y) ≤ m ∧ t+T*Y+2*(T^6*Y) ≤ K*L ∧
    n*(2*(T^2*Y)) ≤ 4*(T^4*X)*(T^6*Y) := by
  obtain ⟨h₁,h₂⟩ := round_groups hK hL
  have hkt : K ≤ T := by
    have := Nat.le_mul_of_pos_right K (show 0 < K by omega)
    omega
  have hs := layers hT Y
  have h' : T^7*Y ≤ L := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < K)
    have hle := Nat.mul_le_mul_right (T^7*Y) hkt
    linarith only [h₁,ht,hle,Nat.zero_le L]
  have hcharge : n*(2*(T^2*Y)) ≤ 4*(T^4*X)*(T^6*Y) :=
    (Nat.mul_le_mul_right _ hn).trans (le_of_eq (by ring))
  dsimp
  omega

theorem group_errors (hT : 1000000 ≤ T) (hK : 100 ≤ K) (hX : K ≤ X)
    (hn : T^8*X ≤ n) (hl : n ≤ l + n/K + 5*X) (hl' : l+n/K ≤ n+X) :
    l+1+K*(n/(K*K)+1)+(X+(T^2*X+4*(T^4*X))) ≤ n+T^5*X ∧
    n+(T^2*X+4*(T^4*X))+X ≤ l+K*(n/(K*K))+T^5*X ∧
    4*(n/K+5*X+2*(T^7*X)+(X+2*X)) < n ∧ 4*(T^7*X+T^7*X) < l := by
  have hh := grid_error (by omega : 0 < K) n
  have hs := layers hT X
  have hp := (Nat.mul_le_mul_right (n/K) hK).trans (Nat.mul_div_le n K)
  rw [Nat.mul_succ]
  omega

theorem test_sizes (hT : 1000000 ≤ T) (hX : 128*T^8 ≤ X)
    (hn : n ≤ 2*(T^8*X)) (hl : l ≤ n+X) :
    16*n ≤ 2^X ∧ 32*(l+1) ≤ 2^X := by
  have h := Nat.le_mul_of_pos_left X (show 0 < T^8 by positivity)
  have h₁ : 4 ≤ X := by
    have : 0 < T^8 := by positivity
    omega
  have h₂ : 128*(T^8*X) ≤ 2^X := by
    rw [← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right X hX).trans (power_lower h₁)
  omega

end ListEFL.Scale
end GroupSize

section LargeScale
/-! # A simultaneous choice of the grouping parameters -/
namespace ListEFL.Scale
open Demands
variable {n N t u w z K T X Y : ℕ}

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem scales (hK : 100 ≤ K) (hT : 1000000 ≤ T) (hk : 1000000*(K*K) ≤ T)
    (hX : K ≤ X) (hX' : 128*T^8 ≤ X) (hY : K ≤ Y)
    (hn : T^8*X ≤ n) (hn' : n ≤ 2*(T^8*X)) (ht : T^8*Y ≤ t) (ht' : t ≤ 2*(T^8*Y))
    (hu : u ≤ X) (hw : w+z ≤ X*Y)
    (hz : t*n ≤ N+z) (hz' : N ≤ t*n+z) :
    Nonempty (GroupScales n N t u w (n/K + 10*(T^7*X))) := by
  let L := t/(K-1)+1
  let l := N/(K*L)
  let m := t-T^2*Y
  have hx : 0 < X := by omega
  have hy : 0 < Y := by omega
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) ht
  obtain ⟨hp,hp'⟩ := round_groups hK (show L = t/(K-1)+1 from rfl)
  obtain ⟨hl,hl'⟩ := group_size hK hX hY (by omega : 0 < T) hn' ht ht₀
    (show L = t/(K-1)+1 from rfl) (show l = N/(K*L) from rfl) hz hz' (by omega)
  obtain ⟨hm,hm',ha₁,ha₂,ha₃,ha₄,hcharge⟩ :=
    initial_cost hT hK hk hY ht (show L = t/(K-1)+1 from rfl) n X hn'
  obtain ⟨hpay,hN⟩ := palette hT hx hy hn hn' ht ht' hz hz' hw
  obtain ⟨hb,hb',hsup,hspl,hbad,hcopy,hinc⟩ :=
    charges hT hn' ht ht' (show t ≤ K*L by omega) hm hw
  obtain ⟨hload,hroom⟩ := path_cost hT hk hK hx hn hn'
  obtain ⟨h₅,h₆,hr₁,hr₂⟩ := group_errors hT hK hX hn hl hl'
  have hln : l ≤ n+X := (Nat.le_add_right _ _).trans hl'
  obtain ⟨hcnt,hpos⟩ := test_sizes hT hX' hn' hln
  have hstar := star_error hT hx hn' hN hln (show w ≤ X*Y by omega) hm
  have hclose : l+1 ≤ n+(n/K+5*X) := by
    refine (Nat.add_le_add_right hln 1).trans ?_
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by linarith only [hx,Nat.zero_le (n/K)] : X+1 ≤ n/K+5*X) _
  have hs := layers hT X
  have hsy := layers hT Y
  refine ⟨⟨K,L,m,l,X,T*Y,T^2*X,X,T^7*X,T^2*Y,z,2*(T^6*(X*Y)),X,T^15*(X*Y),
    n/K+5*X,2*(T^2*Y),T^6*Y,4*(T^4*X),T^5*X,T^7*X,T^7*X,
    by omega,by omega,by omega,rfl,ht₀,hm',by positivity,?_,hz,hb,hx,hb',by omega,
    hsup,hx,by omega,hspl,hcnt,hpos,hbad,hstar,hcopy,hinc,by omega,hclose,
    by omega,hr₂,by omega,ha₁,ha₂,ha₃,ha₄,by positivity,hcharge,h₅,h₆,hload,hroom⟩⟩
  unfold m
  omega

/-- The only asymptotic theorem input from the theory of labelled
designs. The reciprocal tolerance and minimum order may both depend
on the fixed physical multiplicity. -/
def Designs : Prop :=
  ∀ t : ℕ, 0 < t → ∃ D : ℕ, 0 < D ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (N e : ℕ),
      D ≤ Fintype.card V → D*e ≤ Fintype.card V → Integral V t N e

theorem enough (hK : 32*u ≤ K) (hT : K ≤ T)
    (hn : T^8*X ≤ n) :
    u * (n/K + 10*(T^7*X)) ≤ n := by
  have h₁ := (Nat.mul_le_mul_right (n/K) hK).trans (Nat.mul_div_le _ _)
  have h₂ := Nat.mul_le_mul_right (T^7*X) (hK.trans hT)
  linarith only [h₁,h₂,hn,Nat.zero_le (u*(T^7*X)),Nat.zero_le n]

end ListEFL.Scale
end LargeScale

section UniformDense
/-! # A single threshold and tolerance for all positive multiplicities -/
namespace ListEFL.Scale
open Demands
variable {n N u w t z D A K T R : ℕ}

/-- One reciprocal tolerance covers all the error terms. The same
integer also bounds the minimum order. -/
def Works (R t : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (N u w z : ℕ),
    R ≤ Fintype.card V → R*u ≤ Fintype.card V → R*(w+z) ≤ t*Fintype.card V →
    t*Fintype.card V ≤ N+z → N ≤ t*Fintype.card V+z → Dense V t N u w

theorem relax {S : ℕ} (h : Works R t) (hs : R ≤ S) : Works S t := by
  intro V _ _ N u w z hn hu hw hz hz'
  exact h V N u w z (hs.trans hn) ((Nat.mul_le_mul_right _ hs).trans hu)
    ((Nat.mul_le_mul_right _ hs).trans hw) hz hz'

theorem fixed (h : Designs) (ht : 0 < t) : ∃ R : ℕ, Works R t := by
  obtain ⟨D,hD,hi⟩ := h t ht
  let C := (t+10)*(t+1)
  let R := (D+8)*(C*t+3)
  refine ⟨R,?_⟩
  intro V _ _ N u w z hn hu hw hz hz'
  let n := Fintype.card V
  let b := t*(w+z)
  let q := 2*b+1
  let e := z + t*(w+b) + 2*(w+b) + (u+2*q)
  have hmin : D+8 ≤ R := Nat.le_mul_of_pos_right _ (by omega)
  have hn' : D+8 ≤ n := hmin.trans hn
  have h₁ : e ≤ C*(w+z) + u + 2 := by
    unfold e C q b
    linarith only [Nat.zero_le w,Nat.zero_le z,Nat.zero_le (t*w),Nat.zero_le (t*z)]
  have h₂ : (D+8)*e ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < C*t+3 by omega)
    have hx := Nat.mul_le_mul_left R h₁
    have hy := Nat.mul_le_mul_left C hw
    change R ≤ n at hn
    change R*u ≤ n at hu
    unfold R at hx hn hu hy
    linarith only [hx,hy,hu,hn]
  have h₃ : D*e ≤ n := (Nat.mul_le_mul_right _ (by omega : D ≤ D+8)).trans h₂
  have h₄ : 9*e ≤ n := (Nat.mul_le_mul_right _ (by omega : 9 ≤ D+8)).trans h₂
  have h₅ : n ≤ N+z := (Nat.le_mul_of_pos_left _ ht).trans hz
  have h₆ : n*b ≤ 2*(q*(n/2)) := by
    have h' := Nat.mul_le_mul_right b (by omega : n ≤ 4*(n/2))
    unfold q
    linarith only [h',Nat.zero_le (n/2)]
  have h₇ : w+z ≤ b := Nat.le_mul_of_pos_left _ ht
  apply fixed_of_integral (hi V N e (by omega) h₃) ht hz hz' (b := b) le_rfl
    (q := q) (by unfold q; omega) h₆
  · unfold e q at h₄; omega
  · unfold e at h₄; change _ < n; omega
  · unfold e at h₄; omega
  · exact le_rfl

theorem finite_range (h : Designs) (B : ℕ) :
    ∃ R, ∀ t, 0 < t → t < B → Works R t := by
  induction B with
  | zero => exact ⟨0,fun _ _ ht => (Nat.not_lt_zero _ ht).elim⟩
  | succ B ih =>
    obtain ⟨R,hR⟩ := ih
    by_cases hp : 0 < B
    · obtain ⟨S,hS⟩ := fixed h hp
      refine ⟨R+S,fun t ht h' => ?_⟩
      by_cases he : t = B
      · subst t; exact relax hS (by omega)
      · exact relax (hR t ht (by omega)) (by omega)
    · exact ⟨0,fun t ht h' => by omega⟩

theorem split_scale (hA : 0 < A) (hn : A ≤ n) :
    A*(n/A) ≤ n ∧ n ≤ 2*(A*(n/A)) := by
  have h : 1 ≤ n/A := Nat.div_pos hn hA
  have hu := Nat.lt_mul_div_succ n hA
  rw [Nat.mul_succ] at hu
  have := Nat.le_mul_of_pos_right A h
  exact ⟨Nat.mul_div_le _ _,by omega⟩

theorem product_scale (hA : 0 < A) (hn : A ≤ n) (ht : A ≤ t)
    (h : 4*A*A*(w+z) ≤ t*n) : w+z ≤ n/A*(t/A) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*A*A by positivity)
  have hh := h.trans (Nat.mul_le_mul (split_scale hA ht).2 (split_scale hA hn).2)
  exact hh.trans (le_of_eq (by ring))

set_option maxHeartbeats 800000 in
theorem large (h : Designs) : ∃ B R : ℕ, 0 < R ∧ ∀ t, B ≤ t → Works R t := by
  obtain ⟨D,hD,hI⟩ := h 1 (by decide)
  let K := 100+32*D
  let T := 1000000*(K*K)
  let A := T^8
  let R := 4*A*A + A*K + A*(128*A) + A + D
  have hK : 100 ≤ K := by unfold K; omega
  have hKT : K ≤ T := by
    have := Nat.le_mul_of_pos_right K (show 0 < K by omega)
    unfold T
    omega
  have hT : 1000000 ≤ T := by
    have : 0 < K*K := by positivity
    unfold T; omega
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A*K,R,by unfold R; omega,?_⟩
  intro t ht V _ _ N u w z hn hu hw hz hz'
  let n := Fintype.card V
  have ht' : A ≤ t := (Nat.le_mul_of_pos_right _ (by omega : 0 < K)).trans ht
  have hn' : A ≤ n := le_trans (by unfold R; omega : A ≤ R) hn
  have hx : K ≤ n/A :=
    (Nat.le_div_iff_mul_le hA).mpr ((Nat.mul_comm K A).le.trans
      (le_trans (by unfold R; omega : A*K ≤ R) hn))
  have hx' : 128*A ≤ n/A :=
    (Nat.le_div_iff_mul_le hA).mpr ((Nat.mul_comm _ A).le.trans
      (le_trans (by unfold R; omega : A*(128*A) ≤ R) hn))
  have hy : K ≤ t/A := (Nat.le_div_iff_mul_le hA).mpr ((Nat.mul_comm K A).le.trans ht)
  have hu' : u ≤ n/A := (Nat.le_div_iff_mul_le hA).mpr
    ((Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_right u (by unfold R; omega : A ≤ R)).trans hu))
  have hw' := product_scale hA hn' ht' ((Nat.mul_le_mul_right (w+z)
    (by unfold R; omega : 4*A*A ≤ R)).trans hw)
  obtain ⟨hn₁,hn₂⟩ := split_scale hA hn'
  obtain ⟨ht₁,ht₂⟩ := split_scale hA ht'
  obtain ⟨c⟩ := scales hK hT (le_refl T) hx hx' hy hn₁ hn₂ ht₁ ht₂ hu' hw' hz hz'
  have hd : D ≤ n := le_trans (by unfold R; omega : D ≤ R) hn
  exact many c (fun j _ _ => hI V j _ hd (enough (by unfold K; omega : 32*D ≤ K) hKT hn₁))

/-- The tolerance is now uniform in t. No chosen scale, group selection,
routing or copy-assignment assumption is left. -/
theorem uniform (h : Designs) : ∃ R : ℕ, 0 < R ∧ ∀ t, 0 < t → Works R t := by
  obtain ⟨B,R,hr,hh⟩ := large h
  obtain ⟨S,hs⟩ := finite_range h B
  refine ⟨R+S,by omega,fun t ht => ?_⟩
  rcases lt_or_ge t B with h'|h'
  · exact relax (hs t ht h') (by omega)
  · exact relax (hh t h') (by omega)

end ListEFL.Scale
end UniformDense
