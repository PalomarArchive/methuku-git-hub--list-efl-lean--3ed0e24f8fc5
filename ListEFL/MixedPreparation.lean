module

public import ListEFL.StructuralAlternative
public import ListEFL.Extension
public import ListEFL.PrivateGap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

section TheoremA
/-! # Theorem 8.2, conditional only on the fixed-target design input -/
namespace ListEFL.Scale
open Finset Demands

/-- Integer form of the tolerance in (8.1). The graph order and
the palette size may both differ from their reference sizes. -/
def TheoremA : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (n t u w : ℕ), C ≤ n → 0 < t → C*u ≤ n → C*w ≤ t*n →
    ∀ (V I B : Type) [Fintype V] [DecidableEq V] [Fintype I] [Fintype B] [DecidableEq B]
      (H : I → Finset V) (D : V → Finset B) (W : I → Finset B),
      n ≤ Fintype.card V + u → Fintype.card V ≤ n + u →
      t*n ≤ Fintype.card B + w → Fintype.card B ≤ t*n + w →
      Near H D W t u w → Exact H D W

theorem theorem_A (h : Designs) : TheoremA := by
  obtain ⟨R,hr,hR⟩ := uniform h
  refine ⟨16*R,by omega,?_⟩
  intro n t u w hn ht hu hw V I B _ _ _ _ _ H D W hv hv' hb hb' hnear
  let z := t*u+w
  have hu' : R*u ≤ Fintype.card V := by
    rw [Nat.mul_assoc] at hu
    have := Nat.le_mul_of_pos_left u hr
    omega
  have hn' : R ≤ Fintype.card V := by
    rw [Nat.mul_assoc] at hu
    have := Nat.le_mul_of_pos_left u hr
    omega
  have ha := Nat.mul_le_mul_left t hv
  have ha' := Nat.mul_le_mul_left t hv'
  have hz : t*Fintype.card V ≤ Fintype.card B + z := by
    rw [Nat.mul_add] at ha'
    unfold z
    omega
  have hz' : Fintype.card B ≤ t*Fintype.card V+z := by
    rw [Nat.mul_add] at ha
    unfold z
    omega
  have hw' : R*(w+z) ≤ t*Fintype.card V := by
    have hm := Nat.mul_le_mul_left t hu
    have hu₁ := Nat.le_mul_of_pos_left (t*u) hr
    unfold z
    linarith only [ha,hm,hw,hu₁,Nat.zero_le (t*n)]
  exact hR t ht V (Fintype.card B) u w z hn' hu' hw' hz hz' I B H D W rfl
    hnear.pair hnear.cap hnear.balance hnear.supply hnear.vertex hnear.row hnear.incidence

end ListEFL.Scale
end TheoremA

section Immediate
/-! # Serving incidences with many missing entries in Section 9.8 -/
namespace ListEFL.Immediate
open Finset Orientation Demands Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t a b h k l u w : ℕ}

def listed (x : V) (c : C) := univ.filter fun i => x ∈ H i ∧ c ∈ W i

def fan (x : V) (B : Finset V) :=
  B.biUnion fun y => univ.filter fun i => x ≠ y ∧ x ∈ H i ∧ y ∈ H i

omit [Fintype V] in
theorem fan_bound (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (x : V) (B : Finset V) : (fan H x B).card ≤ t*B.card := by
  have hh := sum_le_sum (s := B) fun y _ => Reserve.cap H ht univ x y
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
  exact card_biUnion_le.trans hh

def byVertex (S : Finset (V × C)) (x : V) := (S.filter fun p => p.1 = x).card
def byName (S : Finset (V × C)) (c : C) := (S.filter fun p => p.2 = c).card

/-- The demand and support equations at the vertex and colour sides
are kept separate. The references to S count requests already processed. -/
structure State (S : Finset (V × C)) (R : Finset I) (f : I → C) (b : ℕ) : Prop where
  legal : Legal H D W R f
  served : ∀ p ∈ S, p.2 ∈ used H R f p.1
  total : R.card ≤ S.card
  load : ∀ v, degree H R v ≤ b+1+byVertex S v
  quota : ∀ c, (uses R f c).card ≤ byName S c

omit [Fintype C] in
theorem pick (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    {S : Finset (V × C)} {R : Finset I} {f : I → C} (hs : State H D W S R f b)
    (x : V) (c : C) (hu : Fintype.card V ≤ (column D c).card + u)
    (ha : byVertex S x ≤ a) (hh : byName S c ≤ h)
    (hl : 2*S.card ≤ (b+1)*l)
    (hm : b+1+a + t*(u+2*h+l) < (listed H W x c).card) :
    ∃ i ∉ R, ∃ y, H i = {x,y} ∧ c ∈ W i ∧ c ∈ D y ∧ c ∉ used H R f y ∧ degree H R y ≤ b := by
  let T := univ.filter fun v => b < degree H R v
  let B := (column D c)ᶜ ∪ column (used H R f) c ∪ T
  have ht' : T.card ≤ l :=
    Schedule.saturated H R hp ((Nat.mul_le_mul_left 2 hs.total).trans hl)
  have hu' : (column D c)ᶜ.card ≤ u := by rw [card_compl]; omega
  have hc : (column (used H R f) c).card ≤ 2*h := by
    rw [used_column H D W _ _ hp hs.legal]
    exact Nat.mul_le_mul_left 2 ((hs.quota c).trans hh)
  have hb : B.card ≤ u+2*h+l := (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add hu' hc)) ht')
  let Z := (R.filter fun i => x ∈ H i) ∪ fan H x B
  have hz : Z.card < (listed H W x c).card :=
    lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add
      ((hs.load x).trans (Nat.add_le_add_left ha _))
      ((fan_bound H ht x B).trans (Nat.mul_le_mul_left t hb)))) hm
  obtain ⟨i,hi,hn⟩ := not_subset.mp fun hsub => hz.not_ge (card_le_card hsub)
  obtain ⟨hx,hw⟩ := (mem_filter.mp hi).2
  have he : ((H i).erase x).card = 1 := by rw [card_erase_of_mem hx,hp]
  obtain ⟨y,hy⟩ := card_eq_one.mp he
  obtain ⟨hne,hyi⟩ := mem_erase.mp (show y ∈ (H i).erase x by simp [hy])
  have hny : y ∉ B := fun h => hn (mem_union_right _
    (mem_biUnion.mpr ⟨y,h,mem_filter.mpr ⟨mem_univ _,hne.symm,hx,hyi⟩⟩))
  simp only [B,T,mem_union,mem_compl,mem_column,mem_filter,mem_univ,true_and,not_or,
    not_not,not_lt] at hny
  exact ⟨i,fun h => hn (mem_union_left _ (mem_filter.mpr ⟨h,hx⟩)),y,
    by rw [← hy,insert_erase hx],hw,hny.1.1,hny.1.2,hny.2⟩

end ListEFL.Immediate
end Immediate

section Serve
/-! # Greedy assignment for a family of requested incidences -/
namespace ListEFL.Immediate
open Finset Orientation Demands Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t a b h l u : ℕ} {S : Finset (V × C)} {R : Finset I} {f : I → C}
  {x y : V} {c : C} {i : I}

omit [Fintype I] [Fintype V] [Fintype C] in
theorem add (hs : State H D W S R f b) (hne : (x,c) ∉ S)
    (hi : i ∉ R) (he : H i = {x,y}) (hw : c ∈ W i)
    (hd : c ∈ D x) (hd' : c ∈ D y)
    (hx : c ∉ used H R f x) (hy : c ∉ used H R f y) (hb : degree H R y ≤ b) :
    State H D W (insert (x,c) S) (insert i R) (Function.update f i c) b := by
  let g := Function.update f i c
  have hi' : g i = c := Function.update_self ..
  have hj' (j) (hj : j ∈ R) : g j = f j :=
    Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
  have hv (v) (h : v ∈ H i) : c ∈ D v ∧ c ∉ used H R f v := by
    rw [he] at h
    rcases mem_insert.mp h with rfl|h
    · exact ⟨hd,hx⟩
    · rw [mem_singleton.mp h]; exact ⟨hd',hy⟩
  have hsep (j) (hj : j ∈ R) (v) (h : v ∈ H i) (h' : v ∈ H j) : g i ≠ g j := by
    rw [hi',hj' _ hj]
    exact fun he => (hv v h).2 ((mem_used H).mpr ⟨j,hj,h',he.symm⟩)
  change State H D W _ _ g _
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro j hj
    rcases mem_insert.mp hj with rfl|hj'
    · rw [hi']; exact hw
    · rw [show g j = f j from Function.update_of_ne (show j ≠ i from
        fun e => hi (e ▸ hj')) _ _]; exact hs.legal.row _ hj'
  · intro j hj v h
    rcases mem_insert.mp hj with rfl|hj₀
    · rw [hi']; exact (hv _ h).1
    · rw [hj' j hj₀]; exact hs.legal.valid j hj₀ v h
  · rintro j hj k hk hjk ⟨v,h⟩
    obtain ⟨h₁,h₂⟩ := mem_inter.mp h
    rcases mem_insert.mp hj with rfl|hj₀ <;> rcases mem_insert.mp hk with rfl|hk₀
    · exact (hjk rfl).elim
    · exact hsep k hk₀ _ h₁ h₂
    · exact (hsep j hj₀ _ h₂ h₁).symm
    · rw [hj' j hj₀,hj' k hk₀]
      exact hs.legal.proper _ hj₀ _ hk₀ hjk ⟨v,h⟩
  · intro p hp
    apply (mem_used H).mpr
    rcases mem_insert.mp hp with rfl|hp'
    · exact ⟨i,mem_insert_self _ _,by simp [he],hi'⟩
    · obtain ⟨j,hj,hv',he'⟩ := (mem_used H).mp (hs.served _ hp')
      exact ⟨j,mem_insert_of_mem hj,hv',(hj' _ hj).trans he'⟩
  · rw [card_insert_of_notMem hi,card_insert_of_notMem hne]
    exact Nat.succ_le_succ hs.total
  · intro v
    have hu := hs.load v
    have hvn : (x,c) ∉ S.filter fun p => p.1 = v := fun h => hne (mem_filter.mp h).1
    have hin : i ∉ R.filter fun j => v ∈ H j := fun h => hi (mem_filter.mp h).1
    unfold degree byVertex at hu ⊢
    rw [filter_insert,filter_insert]
    split_ifs with h₁ h₂ h₃
    · rw [card_insert_of_notMem hin,card_insert_of_notMem hvn]; omega
    · have he' : v = y := by
        rw [he] at h₁
        exact mem_singleton.mp ((mem_insert.mp h₁).resolve_left (Ne.symm h₂))
      subst v
      rw [card_insert_of_notMem hin]
      unfold degree at hb
      omega
    · rw [card_insert_of_notMem hvn]; omega
    · exact hu
  · intro d
    have heq : uses R g d = uses R f d := filter_congr fun j hj => by rw [hj' _ hj]
    have hn : (x,c) ∉ S.filter fun p => p.2 = d := fun h => hne (mem_filter.mp h).1
    unfold uses at heq ⊢
    unfold byName
    rw [filter_insert,heq,hi',filter_insert]
    by_cases h : c = d
    · rw [ite_eq_left h,ite_eq_left h,card_insert_of_notMem hn]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ (hs.quota d))
    · rw [ite_eq_right h,ite_eq_right h]
      exact hs.quota d

omit [Fintype C] in
theorem serve [Nonempty C] (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hu : ∀ c, Fintype.card V ≤ (column D c).card + u)
    (S : Finset (V × C))
    (ha : ∀ v, byVertex S v ≤ a) (hh : ∀ c, byName S c ≤ h)
    (hl : 2*S.card ≤ (b+1)*l)
    (hm : ∀ p ∈ S, p.2 ∈ D p.1 ∧ b+1+a + t*(u+2*h+l) < (listed H W p.1 p.2).card) :
    ∃ R f, State H D W S R f b := by
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨c⟩ := ‹Nonempty C›
    exact ⟨∅,fun _ => c,⟨by constructor <;> simp,by simp,by simp,
      by simp [degree],by simp [uses]⟩⟩
  | @insert p S hp' ih =>
    obtain ⟨x,c⟩ := p
    have hsub := subset_insert (x,c) S
    have hv (v) : byVertex S v ≤ byVertex (insert (x,c) S) v :=
      card_le_card (filter_subset_filter _ hsub)
    have hn (d) : byName S d ≤ byName (insert (x,c) S) d :=
      card_le_card (filter_subset_filter _ hsub)
    have hl' := (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans hl
    obtain ⟨R,f,hs⟩ := ih (fun v => (hv v).trans (ha v)) (fun d => (hn d).trans (hh d))
      hl' (fun p h => hm p (hsub h))
    by_cases h : c ∈ used H R f x
    · refine ⟨R,f,hs.legal,?_,hs.total.trans (card_le_card hsub),
        fun v => (hs.load v).trans (Nat.add_le_add_left (hv v) _),
        fun d => (hs.quota d).trans (hn d)⟩
      intro p h'
      rcases mem_insert.mp h' with rfl|h'
      · exact h
      · exact hs.served _ h'
    obtain ⟨hd,hN⟩ := hm (x,c) (mem_insert_self _ _)
    obtain ⟨i,hi,y,he,hw,hy,hy',hb⟩ := pick H D W hp ht hs x c (hu c)
      ((hv x).trans (ha x)) ((hn c).trans (hh c)) hl' hN
    exact ⟨_,_,add H D W hs hp' hi he hw hd hy h hy' hb⟩

end ListEFL.Immediate
end Serve

section AfterRequests
/-! # The remaining prescribed-incidence problem after serving the requests -/
namespace ListEFL.Immediate
open Finset Orientation Demands Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t a b h l u w k : ℕ} {S : Finset (V × C)} {R : Finset I} {f : I → C}

def misses (x : V) (c : C) := (univ.filter fun i => x ∈ H i ∧ c ∉ W i).card

def requests (k : ℕ) :=
  univ.filter fun p : V × C => p.2 ∈ D p.1 ∧ k < misses H W p.1 p.2

omit [DecidableEq I] in
@[simp] theorem mem_requests {p : V × C} : p ∈ requests H D W k ↔
    p.2 ∈ D p.1 ∧ k < misses H W p.1 p.2 := by simp [requests]

/-- The residual colour sets already have even sizes and satisfy all the
local bounds. This assertion has no design hypothesis. -/
theorem residual (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, deg H v = (D v).card)
    (hu : ∀ c, (column D c).card % 2 = 0 ∧ Fintype.card V ≤ (column D c).card + u)
    (hv : ∀ v, Fintype.card C ≤ (D v).card + w)
    (hw : ∀ i, Fintype.card C ≤ (W i).card + w) (hk : k ≤ w)
    (ha : ∀ v, byVertex S v ≤ a) (hh : ∀ c, byName S c ≤ h)
    (hsub : requests H D W k ⊆ S)
    (hs : State H D W S R f b) :
    Near (fun i : ↥Rᶜ => H i.val) (rest H D R f) (fun i => W i.val)
      t (u+2*h) (w+(b+1+a)) := by
  have h₀ : Near H D W t u (w+Fintype.card I) :=
    ⟨hp,ht,hd,hu,fun v => (hv v).trans (by omega),fun i => (hw i).trans (by omega),
      fun _ _ _ => (card_le_univ _).trans (by omega)⟩
  have h₁ (v) : degree H R v ≤ b+1+a :=
    (hs.load v).trans (Nat.add_le_add_left (ha v) _)
  have h₂ := near_rest H D W R f h₀ hs.legal h₁ (fun c => (hs.quota c).trans (hh c))
  refine ⟨h₂.pair,h₂.cap,h₂.balance,h₂.supply,?_,fun i => (hw i.val).trans (by omega),?_⟩
  · intro v
    have he := used_sub H D W R f hs.legal v
    rw [rest,card_sdiff_of_subset he,used_degree H D W R f hs.legal]
    have := h₁ v
    have := hv v
    omega
  · intro v c hc
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
    have hm : misses H W v c ≤ k := by
      by_contra! h
      exact hn (hs.served (v,c) (hsub ((mem_requests H D W).mpr ⟨hc,h⟩)))
    rw [restricted_card Rᶜ (fun i => v ∈ H i ∧ c ∉ W i)]
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ Rᶜ))) (hm.trans (by omega))

/-- The dense theorem is only applied to copies remaining after the requests.
The incident lists at an originally requested vertex can have many omissions. -/
theorem exact_requests [Nonempty C]
    (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, deg H v = (D v).card)
    (hu : ∀ c, (column D c).card % 2 = 0 ∧ Fintype.card V ≤ (column D c).card + u)
    (hv : ∀ v, Fintype.card C ≤ (D v).card + w)
    (hw : ∀ i, Fintype.card C ≤ (W i).card + w) (hk : k ≤ w)
    (ha : ∀ v, byVertex (requests H D W k) v ≤ a)
    (hh : ∀ c, byName (requests H D W k) c ≤ h)
    (hl : 2*(requests H D W k).card ≤ (b+1)*l)
    (hm : ∀ x, ∀ c ∈ D x, k < misses H W x c →
      b+1+a + t*(u+2*h+l) < (listed H W x c).card)
    (hA : Dense V t (Fintype.card C) (u+2*h) (w+(b+1+a))) : Exact H D W := by
  classical
  obtain ⟨R,f,hs⟩ := serve H D W hp ht (fun c => (hu c).2) _ ha hh hl
    (fun p h => by
      obtain ⟨hc,h'⟩ := (mem_requests H D W).mp h
      exact ⟨hc,hm _ _ hc h'⟩)
  have h := residual H D W hp ht hd hu hv hw hk ha hh (Subset.refl _) hs
  exact restore H D W R f hs.legal (hA _ C _ _ _ rfl h.pair h.cap h.balance
    h.supply h.vertex h.row h.incidence)

end ListEFL.Immediate
end AfterRequests

section OmissionCounts
/-! # Counting requested incidences from omitted entries -/
namespace ListEFL.Immediate
open Finset Orientation Demands Parity Reserve
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {a h k : ℕ}

omit [Fintype V] in
theorem star (x : V) :
    (∑ c, misses H W x c) =
      ∑ i ∈ univ.filter (fun i => x ∈ H i), (univ \ W i).card := by
  simp_rw [misses,← filter_filter]
  trans ∑ c, ∑ i ∈ univ.filter (fun i => x ∈ H i), if c ∉ W i then 1 else 0
  · simp only [sum_boole,Nat.cast_id]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [sum_boole,Nat.cast_id]
  apply congrArg Finset.card
  ext c
  simp

omit [Fintype C] in
theorem colour (hp : ∀ i, (H i).card = 2) (c : C) :
    (∑ v, misses H W v c) = 2*(univ.filter fun i => c ∉ W i).card := by
  have he (v) : misses H W v c = degree H (univ.filter fun i => c ∉ W i) v := by
    simp [misses,degree,filter_filter,and_comm]
  simp_rw [he]
  exact remaining_size H _ hp

omit [Fintype I] [Fintype C] [DecidableEq C] in
theorem total_bound (S : Finset (V × C)) (ha : ∀ x, byVertex S x ≤ a) :
    S.card ≤ Fintype.card V * a := by
  have h := sum_le_sum (s := univ) fun x _ => ha x
  unfold byVertex at h
  rw [sum_card_fiberwise_eq_card_filter,sum_const,card_univ,Nat.nsmul_eq_mul] at h
  simpa using h

private theorem threshold {α β : Type} [Fintype β] (s : Finset α) (f : α → β)
    (g : β → ℕ) (hinj : Set.InjOn f s) (hg : ∀ p ∈ s, k < g (f p))
    (hb : (∑ x, g x) ≤ (k+1)*a) : s.card ≤ a := by
  classical
  have h₁ := sum_le_sum (s := s) fun p hp => Nat.succ_le_of_lt (hg p hp)
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,← sum_image hinj] at h₁
  exact Nat.le_of_mul_le_mul_left (h₁.trans ((sum_le_sum_of_subset (subset_univ _)).trans hb))
    (Nat.succ_pos _)

theorem source_bound (x : V)
    (ha : (∑ i ∈ univ.filter (fun i => x ∈ H i), (univ \ W i).card) ≤ (k+1)*a) :
    byVertex (requests H D W k) x ≤ a := by
  apply threshold _ Prod.snd (misses H W x) _ _ ((star H W x).le.trans ha)
  · intro p hp q hq he
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
  · intro p hp
    obtain ⟨hp',hx⟩ := mem_filter.mp hp
    rw [← hx]
    exact ((mem_requests H D W).mp hp').2

theorem name_bound (hp : ∀ i, (H i).card = 2) (c : C)
    (hh : 2*(univ.filter fun i => c ∉ W i).card ≤ (k+1)*h) :
    byName (requests H D W k) c ≤ h := by
  apply threshold _ Prod.fst (fun x => misses H W x c) _ _ ((colour H W hp c).le.trans hh)
  · intro p hp q hq he
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro p hp
    obtain ⟨hp',hx⟩ := mem_filter.mp hp
    rw [← hx]
    exact ((mem_requests H D W).mp hp').2

end ListEFL.Immediate
end OmissionCounts

section Available
/-! # Parity adjustment followed by immediate requests, Section 9.8 -/
namespace ListEFL.Immediate
open Finset Orientation Demands Parity Reserve
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (A : V → Finset C) (W : I → Finset C)
  {t r M u w k a b h l L q : ℕ}

/-- The available sets A v are obtained by excluding colours used earlier.
The lower bound r on their surplus need not equal the graph multiplicity. -/
structure Available (r M u w : ℕ) : Prop where
  room : ∀ v, deg H v + r ≤ (A v).card ∧ (A v).card ≤ deg H v + M
  total : Fintype.card C ≤ ∑ v, ((A v).card - deg H v)
  supply : ∀ c, Fintype.card V ≤ (column A c).card + u
  vertex : ∀ v, Fintype.card C ≤ deg H v + w

theorem adjust_available (hp : ∀ i, (H i).card = 2) (ha : Available H A r M u w)
    (hm : 2 ≤ Fintype.card V)
    (hs : w+2*M+r*u ≤ r*Fintype.card V)
    (hl : L+2*w+2*M ≤ Fintype.card C)
    (hq : Fintype.card V*M ≤ 2*(L*q)) :
    ∃ D : V → Finset C, (∀ v, D v ⊆ A v ∧ deg H v = (D v).card) ∧
      ∀ c, (column D c).card % 2 = 0 ∧
        Fintype.card V ≤ (column D c).card + (u+(2*q+1)) := by
  let d v := (A v).card - deg H v
  have hd (v) : r ≤ d v ∧ d v ≤ M := by
    obtain ⟨hl,hu⟩ := ha.room v
    unfold d
    omega
  have hk (v) : (univ \ A v).card ≤ w := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have := ha.vertex v
    have := (ha.room v).1
    omega
  have hcol (c) : w+2*M ≤ r*(column A c).card := by
    have hh := Nat.mul_le_mul_left r (ha.supply c)
    rw [Nat.mul_add] at hh
    omega
  have he : (∑ v, d v) % 2 = (∑ c, (column A c).card) % 2 := by
    have heq : (∑ v, (d v + deg H v)) = ∑ v, (A v).card := by
      refine sum_congr rfl fun v _ => ?_
      exact Nat.sub_add_cancel (le_trans (Nat.le_add_right _ _) (ha.room v).1)
    rw [sum_add_distrib,handshake H hp] at heq
    rw [total_columns]
    omega
  have hq' := sum_le_sum (s := univ) fun v _ => (hd v).2
  rw [sum_const,Nat.nsmul_eq_mul,card_univ] at hq'
  obtain ⟨D,hD,hc⟩ := adjust_of_even A hm (by omega : 2*M ≤ r*Fintype.card V) hd hk
    (fun c _ => hcol c) ((card_le_univ _).trans ha.total) he hl
    ((Nat.sub_le _ _).trans (hq'.trans hq))
  refine ⟨D,fun v => ⟨(hD v).1,?_⟩,fun c => ⟨(hc c).1,?_⟩⟩
  · have := (ha.room v).1
    have h := (hD v).2
    unfold d at h
    omega
  · have := ha.supply c
    have := (hc c).2
    omega

/-- A proper assignment from the original lists avoiding all earlier uses. -/
def Colourable : Prop :=
  ∃ f : I → C, (∀ i, f i ∈ W i) ∧
    (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
    ∀ i, ∀ v ∈ H i, f i ∈ A v

/-- The finite completion step takes aggregate bounds for each star and colour.
The demand subsets and the preliminary colouring are both constructed here. -/
theorem finish [Nonempty C]
    (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (ha : Available H A r M u w) (hm : 2 ≤ Fintype.card V)
    (hs : w+2*M+r*u ≤ r*Fintype.card V)
    (hL : L+2*w+2*M ≤ Fintype.card C)
    (hq : Fintype.card V*M ≤ 2*(L*q))
    (hw : ∀ i, Fintype.card C ≤ (W i).card + w) (hk : k ≤ w)
    (hx : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (univ \ W i).card) ≤ (k+1)*a)
    (hc : ∀ c, 2*(univ.filter fun i => c ∉ W i).card ≤ (k+1)*h)
    (hl : 2*(Fintype.card V*a) ≤ (b+1)*l)
    (hn : ∀ v, ∀ c ∈ A v, k < misses H W v c →
      b+1+a + t*(u+(2*q+1)+2*h+l) < (listed H W v c).card)
    (hA : Dense V t (Fintype.card C) (u+(2*q+1)+2*h) (w+(b+1+a))) :
    Colourable H A W := by
  classical
  obtain ⟨D,hD,hc'⟩ := adjust_available H A hp ha hm hs hL hq
  have hv (v) : Fintype.card C ≤ (D v).card + w := by rw [← (hD v).2]; exact ha.vertex v
  have h₁ (x) := source_bound H D W x (hx x)
  have h₂ (c) := name_bound H D W hp c (hc c)
  obtain ⟨f,hf,hf',hd⟩ := exact_requests H D W hp ht (fun v => (hD v).2) hc' hv hw hk
    h₁ h₂ ((Nat.mul_le_mul_left 2 (total_bound _ h₁)).trans hl)
    (fun v c h => hn v c ((hD v).1 h)) hA
  exact ⟨f,hf,hf',fun i v hv => (hD v).1 ((hd v _).mpr ⟨i,hv,rfl⟩)⟩

end ListEFL.Immediate
end Available

section AvailableScale
/-! # Choosing all the auxiliary quotas in Section 9.8 -/
namespace ListEFL.Immediate
variable {d R B m N t g r u w h a X Y : ℕ}

theorem lower_room (hR : 100 ≤ R) (ht : t ≤ 2*r) (hu : R*u ≤ m) (hw : R*w ≤ t*m) :
    w+2*w+r*u ≤ r*m := by
  have h₁ := (Nat.mul_le_mul_right m ht)
  have h₂ := Nat.mul_le_mul_left r ((Nat.mul_le_mul_right u hR).trans hu)
  linarith only [h₁,h₂,(Nat.mul_le_mul_right w hR).trans hw,Nat.zero_le (r*m)]

theorem quota_room (hR : 100 ≤ R) (hm : R ≤ m) (ht : 0 < t)
    (hw : R*w ≤ t*m) (hg : t*m ≤ g+w) :
    (t*m)/2+2*w+2*w ≤ g ∧ m*w ≤ 2*(((t*m)/2)*(4*(m/R))) := by
  have hn := Nat.le_mul_of_pos_left m ht
  have h₁ := (Nat.mul_le_mul_right w hR).trans hw
  have h₂ := Nat.div_mul_le_self (t*m) 2
  refine ⟨by omega,?_⟩
  have hx : w ≤ t*(m/R) + t*(m/R) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < R by omega)
    have hh := Nat.mul_le_mul_left t (Scale.split_scale (by omega) hm).2
    linarith only [hw,hh]
  have hy : t*m ≤ 4*((t*m)/2) := by omega
  linarith only [Nat.mul_le_mul_left m hx,Nat.mul_le_mul_right (m/R) hy]

theorem saturation (hR : 100 ≤ R) (hm : R ≤ m) (ha : R*(R*a) ≤ N) :
    2*(m*a) ≤ (8*(N/R)+1)*(m/R) := by
  have ht : R*a ≤ N/R :=
    (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr ((Nat.mul_comm _ _).le.trans ha)
  have h₁ := Nat.mul_le_mul_right a (Scale.split_scale (by omega) hm).2
  have h₂ := Nat.mul_le_mul_right (m/R) ht
  linarith only [h₁,h₂,Nat.zero_le (m/R),Nat.zero_le ((m/R)*(N/R))]

theorem request_room (hR : 100 ≤ R) (hd : 100*d ≤ R)
    (hm : R ≤ m) (ht : 0 < t) (hu : R*u ≤ m) (hh : R*h ≤ m)
    (ha : R*(R*a) ≤ t*m) (hw : R*w ≤ t*m) (hB : 100*B ≤ R) :
    (∀ z, t*m ≤ d*z →
      8*(t*m/R)+1+a + t*(u+(2*(4*(m/R))+1)+2*h+m/R) < z) ∧
    B*(u+(2*(4*(m/R))+1)+2*h) ≤ m ∧
    B*((w+(8*(t*m/R)+1+a))+w) ≤ t*m := by
  have hR' : 0 < R := by omega
  let X := m/R
  let Y := t*m/R
  have hx : 1 ≤ X := Nat.div_pos hm hR'
  have hy : 1 ≤ Y := Nat.div_pos (hm.trans (Nat.le_mul_of_pos_left m ht)) hR'
  have hX : R*X ≤ m := Nat.mul_div_le _ _
  have hY : R*Y ≤ t*m := Nat.mul_div_le _ _
  have hs : u ≤ X := (Nat.le_div_iff_mul_le hR').mpr ((Nat.mul_comm _ _).le.trans hu)
  have hs' : h ≤ X := (Nat.le_div_iff_mul_le hR').mpr ((Nat.mul_comm _ _).le.trans hh)
  have hc : w ≤ Y := (Nat.le_div_iff_mul_le hR').mpr ((Nat.mul_comm _ _).le.trans hw)
  have ha' : a ≤ Y := (Nat.le_div_iff_mul_le hR').mpr
    ((Nat.mul_comm _ _).le.trans ((Nat.mul_le_mul_left R (Nat.le_mul_of_pos_left a hR')).trans ha))
  have ht' : t*X ≤ Y := (Nat.le_div_iff_mul_le hR').mpr (by
    linarith only [Nat.mul_le_mul_left t hX])
  have h₁ : u+(2*(4*X)+1)+2*h ≤ 12*X := by omega
  have h₂ : (w+(8*Y+1+a))+w ≤ 12*Y := by omega
  refine ⟨?_,(Nat.mul_le_mul_left B h₁).trans ?_,(Nat.mul_le_mul_left B h₂).trans ?_⟩
  · intro z hz
    have hd' : 0 < d := by
      have := Nat.le_mul_of_pos_left m ht
      by_contra! h
      rw [show d = 0 by omega,zero_mul] at hz
      omega
    apply Nat.lt_of_mul_lt_mul_left (a := d)
    have h₃ : 8*Y+1+a + t*(u+(2*(4*X)+1)+2*h+X) ≤ 23*Y := by
      have h' := Nat.mul_le_mul_left t (by omega : u+(2*(4*X)+1)+2*h+X ≤ 13*X)
      linarith only [h',ht',ha',hy]
    refine lt_of_le_of_lt (Nat.mul_le_mul_left d h₃) ?_
    linarith only [(Nat.mul_le_mul_right Y hd).trans (hY.trans hz),Nat.mul_pos hd' hy]
  · linarith only [(Nat.mul_le_mul_right X hB).trans hX,Nat.zero_le (B*X)]
  · linarith only [(Nat.mul_le_mul_right Y hB).trans hY,Nat.zero_le (B*Y)]

end ListEFL.Immediate
end AvailableScale

section UniformAvailable
/-! # Uniform form of the last graph step in Theorem 9.1 -/
namespace ListEFL.Immediate
open Finset Orientation Demands Parity Reserve
variable {I V C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (A : V → Finset C) (W : I → Finset C)
  {t d R B : ℕ}

/-- Conditions after the exchanges and removal of rows with short common
lists. Here d is the reciprocal lower bound on the proportion of copies
listing an exceptional requested colour. R controls all errors. -/
structure Conditions (t d R : ℕ) (r u w k a h : ℕ) : Prop where
  pair : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  large : R ≤ Fintype.card V
  lower : t*Fintype.card V ≤ Fintype.card C+w
  upper : Fintype.card C ≤ t*Fintype.card V+w
  surplus : t ≤ 2*r
  error : R*w ≤ t*Fintype.card V
  col : R*u ≤ Fintype.card V
  threshold : k ≤ w
  source : R*(R*a) ≤ t*Fintype.card V
  name : R*h ≤ Fintype.card V
  available : Available H A r w u w
  row : ∀ i, Fintype.card C ≤ (W i).card + w
  stars : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (univ \ W i).card) ≤ (k+1)*a
  colours : ∀ c, 2*(univ.filter fun i => c ∉ W i).card ≤ (k+1)*h
  copies : ∀ v, ∀ c ∈ A v, k < misses H W v c →
    t*Fintype.card V ≤ d*(listed H W v c).card

theorem apply_conditions (hB : Scale.Works B t) (ht : 0 < t)
    (hR : 100 ≤ R) (hd : 100*d ≤ R) (hBR : 100*B ≤ R)
    {r u w k a h : ℕ} (h₀ : Conditions H A W t d R r u w k a h) : Colourable H A W := by
  have hm := h₀.large
  have hw := h₀.error
  have hn := Nat.le_mul_of_pos_left (Fintype.card V) ht
  have hC := h₀.lower
  have : Nonempty C := Fintype.card_pos_iff.mp (by
    have := (Nat.mul_le_mul_right _ hR).trans hw
    omega)
  obtain ⟨hL,hq⟩ := quota_room hR hm ht hw hC
  obtain ⟨h₁,h₂,h₃⟩ := request_room hR hd hm ht h₀.col h₀.name h₀.source hw hBR
  exact finish H A W h₀.pair h₀.cap h₀.available (by omega)
    (lower_room hR h₀.surplus h₀.col hw) hL hq h₀.row h₀.threshold h₀.stars h₀.colours
    (saturation hR hm h₀.source) (fun v c hc h' => h₁ _ (h₀.copies _ _ hc h'))
    (hB V _ _ _ w (by omega) h₂ h₃ h₀.lower h₀.upper)

/-- The same R works simultaneously at every multiplicity. -/
theorem uniform (hD : Scale.Designs) (d : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (t : ℕ), 0 < t →
    ∀ (I V C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      (H : I → Finset V) (A : V → Finset C) (W : I → Finset C) (r u w k a h : ℕ),
      Conditions H A W t d R r u w k a h → Colourable H A W := by
  obtain ⟨B,_,hB⟩ := Scale.uniform hD
  refine ⟨100+100*d+100*B,by omega,?_⟩
  intro t ht I V C _ _ _ _ _ H A W r u w k a h h₀
  exact apply_conditions H A W (hB t ht) ht (by omega) (by omega) (by omega) h₀

end ListEFL.Immediate
end UniformAvailable

section Stages
/-! # Lifting the two last-graph theorems to the original instance -/
namespace ListEFL.Instance
open Finset
variable {n t d R : ℕ} (J : Instance n t)

/-- Earlier assignments need only be compatible on intersecting rows.
The graph on the remaining copies may have fewer vertices. -/
structure Front where
  S : Finset J.Row
  g : ∀ i, i ∉ S → J.Colour
  listed : ∀ i hi, g i hi ∈ J.lists i
  proper : ∀ i hi j hj, i ≠ j → (J.edges i ∩ J.edges j).Nonempty → g i hi ≠ g j hj
  V : Type
  [vertices : Fintype V]
  [vertexEq : DecidableEq V]
  H : ↥S → Finset V
  meet : ∀ i j : ↥S, (J.edges i.val ∩ J.edges j.val).Nonempty → (H i ∩ H j).Nonempty
  B : Type
  [colours : Fintype B]
  [colourEq : DecidableEq B]
  e : B ↪ J.Colour

attribute [instance] Front.vertices Front.vertexEq Front.colours Front.colourEq

structure MixedStage (d R : ℕ) where
  F : Front J
  k : ℕ
  error : ℕ
  small : R*error ≤ t*n
  D : F.V → Finset F.B
  P : F.V → Finset J.Colour
  L : ↥F.S → Finset J.Colour
  sub : ∀ i, L i ⊆ J.lists i.val
  avoid : ∀ i : ↥F.S, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty → F.g j hj ∉ L i
  data : LastGraph.Conditions F.H D P L F.e t (t*n) d k error

structure CommonStage (d R : ℕ) where
  F : Front J
  r : ℕ
  u : ℕ
  w : ℕ
  k : ℕ
  a : ℕ
  h : ℕ
  A : F.V → Finset F.B
  W : ↥F.S → Finset F.B
  sub : ∀ i, ∀ c ∈ W i, F.e c ∈ J.lists i.val
  avoid : ∀ i : ↥F.S, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty →
    ∀ c, (∀ v ∈ F.H i, c ∈ A v) → F.g j hj ≠ F.e c
  data : Immediate.Conditions F.H A W t d R r u w k a h

/-- Apply the unconditional private-gap theorem and restore all earlier rows. -/
theorem mixed_stage (d : ℕ) (hd : 0 < d) :
    ∃ R : ℕ, 0 < R ∧ ∀ (n t : ℕ) (J : Instance n t), 0 < t → MixedStage J d R → J.Solved := by
  classical
  obtain ⟨R,hr,h⟩ := LastGraph.private_gap d hd
  refine ⟨R,hr,?_⟩
  intro n t J ht X
  have hs := h t (t*n) X.k X.error ht X.small _ _ _ _ _ _ _ _ _ X.data
  exact J.extend_result X.F.S X.F.g X.F.listed X.F.proper X.F.meet X.sub X.avoid hs

/-- The lists W are tested before removing the used colours. Only
the final chosen colours have to be available at both endpoints. -/
theorem CommonStage.lift (X : CommonStage J d R)
    (h : Immediate.Colourable X.F.H X.A X.W) : J.Solved := by
  classical
  obtain ⟨f,hf,hp,hv⟩ := h
  let D v := (univ.filter fun i => v ∈ X.F.H i).image f
  let L (i) : Finset J.Colour := {X.F.e (f i)}
  have hsub (i) : L i ⊆ J.lists i.val := singleton_subset_iff.mpr (X.sub i _ (hf i))
  have havoid (i : ↥X.F.S) (j) (hj : j ∉ X.F.S) (hm : (J.edges i.val ∩ J.edges j).Nonempty) :
      X.F.g j hj ∉ L i := fun h' => X.avoid i j hj hm (f i) (hv i) (mem_singleton.mp h')
  apply J.extend_result X.F.S X.F.g X.F.listed X.F.proper (H := X.F.H) (D := D)
    (P := fun _ => ∅) (e := X.F.e) X.F.meet hsub havoid
  refine ⟨fun i => X.F.e (f i),fun _ => mem_singleton_self _,
    fun i j h₁ h₂ he => hp _ _ h₁ h₂ (X.F.e.injective he),?_,fun i => Or.inl ⟨_,rfl⟩⟩
  intro v c
  simp [D]

theorem common_stage (hD : Scale.Designs) (d : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (n t : ℕ) (J : Instance n t), 0 < t → CommonStage J d R → J.Solved := by
  obtain ⟨R,hr,h⟩ := Immediate.uniform hD d
  refine ⟨R,hr,?_⟩
  intro n t J ht X
  exact X.lift J (h t ht _ _ _ _ _ _ _ _ _ _ _ _ X.data)

end ListEFL.Instance
end Stages

section Preparation
/-! # Reduction to the preparation of the last graphs and the fractional branch -/
namespace ListEFL

/-- Only the earlier assignments and the estimates entering Section 9.8
are requested. The prescribed incidences and the repairs are consequences. -/
def CommonPreparation : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    (∀ j, (P j).Common (tolerance j)) →
    ∃ d : ℕ, 0 < d ∧ ∀ R : ℕ, 0 < R → ∃ j, Nonempty ((P j).CommonStage d R)

/-- The private gap is fixed before the error tolerance is prescribed. -/
def MixedPreparation : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    ∀ ε : ℝ, 0 < ε → (∀ j, (P j).Mixed ε (tolerance j)) →
    ∃ d : ℕ, 0 < d ∧ ∀ R : ℕ, 0 < R → ∃ j, Nonempty ((P j).MixedStage d R)

theorem common_of_preparation (hD : Scale.Designs) (h : CommonPreparation) :
    CommonCompletion := by
  intro m b P hn hc
  obtain ⟨d,_,hp⟩ := h m b P hn hc
  obtain ⟨R,hr,hR⟩ := Instance.common_stage hD d
  obtain ⟨j,⟨X⟩⟩ := hp R hr
  exact ⟨j,hR _ _ _ (hn j).2 X⟩

theorem mixed_of_preparation (h : MixedPreparation) : MixedCompletion := by
  intro m b P hn ε he hm
  obtain ⟨d,hd,hp⟩ := h m b P hn ε he hm
  obtain ⟨R,hr,hR⟩ := Instance.mixed_stage d hd
  obtain ⟨j,⟨X⟩⟩ := hp R hr
  exact ⟨j,hR _ _ _ (hn j).2 X⟩

/-- A sufficient list of open inputs. In this deduction only the
common branch needs the nonnegative design theorem. -/
theorem of_preparation (hD : Scale.Designs) (hC : CommonPreparation)
    (hM : MixedPreparation) (hF : FractionalCompletion) : BoundedCodegree :=
  bounded_iff_completions.mpr
    ⟨common_of_preparation hD hC,mixed_of_preparation hM,hF⟩

end ListEFL
end Preparation
