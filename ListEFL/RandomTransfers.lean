module

public import ListEFL.SmallPalettes
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section BalancedLabels
/-! # A deterministic alternative to random omitted classes

A cell has two coordinates in the additive group of classes. The label
is the sum of first coordinates, with a correction when the second
coordinates agree. Each star is balanced. The middle edge of a path
can be given any label by its shared second coordinate.
-/
namespace ListEFL.Labels
open Finset
variable {J V : Type} [AddCommGroup J] [DecidableEq J] [Fintype J]
  [Fintype V] [DecidableEq V]

def bias (i j : J) := if i = j then i else 0

def mark (x y : J × J) := x.1 + y.1 + bias x.2 y.2

omit [Fintype J] in
@[simp] theorem bias_zero (i : J) : bias i 0 = 0 := by
  unfold bias
  split <;> simp_all

omit [Fintype J] in
@[simp] theorem zero_bias (i : J) : bias 0 i = 0 := by simp [bias]

omit [Fintype J] in
@[simp] theorem bias_self (i : J) : bias i i = i := by simp [bias]

omit [Fintype J] in
theorem symmetric (x y : J × J) : mark x y = mark y x := by
  unfold mark bias
  rw [add_comm x.1 y.1]
  by_cases h : x.2 = y.2
  · simp [h]
  · simp [h,Ne.symm h]

omit [Fintype J] in
/-- Arbitrary five consecutive labels can be prescribed, including
alternating ones. The intermediate cells need not be distinct. -/
theorem five_cells (x y : J × J) (i j k l m : J) :
    ∃ a b c d, mark x a = i ∧ mark a b = j ∧ mark b c = k ∧
      mark c d = l ∧ mark d y = m := by
  let a : J × J := (i-x.1,0)
  let d : J × J := (m-y.1,0)
  let h := k - ((j-a.1)+(l-d.1))
  refine ⟨a,(j-a.1,h),(l-d.1,h),d,?_,?_,?_,?_,?_⟩ <;>
    simp only [mark,a,d,bias_zero,zero_bias,bias_self,h] <;> abel

def width (V J : Type) [Fintype V] [Fintype J] :=
  Fintype.card V / (Fintype.card J * Fintype.card J)

structure Balanced (f : V → J × J) : Prop where
  lower : ∀ a, width V J ≤ (univ.filter fun x => f x = a).card
  upper : ∀ a, (univ.filter fun x => f x = a).card ≤ width V J + 1

omit [DecidableEq V] in
theorem exists_balanced (V J : Type) [Fintype V] [Fintype J] [AddCommGroup J] [DecidableEq J] :
    ∃ f : V → J × J, Balanced f := by
  obtain ⟨f,hf⟩ := Reserve.partition V (J × J) Fintype.card_pos
  simp only [Fintype.card_prod] at hf
  exact ⟨f,fun a => (hf a).1,fun a => (hf a).2⟩

omit [DecidableEq V] in
theorem star (f : V → J × J) (hf : Balanced f) (x : V) (i : J) :
    Fintype.card J * width V J ≤ (univ.filter fun y => mark (f x) (f y) = i).card ∧
    (univ.filter fun y => mark (f x) (f y) = i).card ≤ Fintype.card J * (width V J + 1) := by
  let a (j : J) := (i - bias (f x).2 j - (f x).1,j)
  have hiff (y : V) : f y ∈ univ.image a ↔ mark (f x) (f y) = i := by
    constructor
    · intro h
      obtain ⟨j,_,he⟩ := mem_image.mp h
      rw [← he]
      simp only [mark,a]
      abel
    · intro h
      refine mem_image.mpr ⟨(f y).2,mem_univ _,Prod.ext ?_ rfl⟩
      change i - bias (f x).2 (f y).2 - (f x).1 = (f y).1
      rw [← h,mark]
      abel
  have hi : Function.Injective a := fun _ _ h => congrArg Prod.snd h
  have he := sum_card_fiberwise_eq_card_filter univ (univ.image a) f
  rw [filter_congr (fun y _ => hiff y)] at he
  have hl := sum_le_sum (s := univ.image a) fun b _ => hf.lower b
  have hu := sum_le_sum (s := univ.image a) fun b _ => hf.upper b
  rw [he,sum_const,Nat.nsmul_eq_mul,card_image_of_injective _ hi,card_univ] at hl hu
  exact ⟨hl,hu⟩

end ListEFL.Labels
end BalancedLabels

section Routes
/-! # Robust paths of prescribed labels for the degree transfers -/
namespace ListEFL.Labels
open Finset
variable {J V : Type} [AddCommGroup J] [DecidableEq J] [Fintype J]
  [Fintype V] [DecidableEq V] (f : V → J × J) (B : V → Finset V) {b : ℕ}

/-- The last vertex is prescribed. Every internal vertex is new,
avoids X and is added to the forbidden set for all later steps. -/
inductive Route (f : V → J × J) (B : V → Finset V) :
    Finset V → V → V → List J → Prop
  | last {X x y i} : y ∉ B x → mark (f x) (f y) = i → Route f B X x y [i]
  | step {X x y z i labels} : z ∉ X → z ∉ B x → mark (f x) (f z) = i →
      Route f B (insert z X) z y labels → Route f B X x y (i :: labels)

omit [AddCommGroup J] in
private theorem choose_cell (hf : Balanced f) (hb : ∀ v, (B v).card ≤ b)
    (X : Finset V) (x y : V) (a : J × J) (hx : X.card + 2*b < width V J) :
    ∃ z, z ∉ X ∧ z ∉ B x ∧ z ∉ B y ∧ f z = a := by
  have hu := (card_union_le X (B x ∪ B y)).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add (hb x) (hb y))) _)
  have hh : (X ∪ (B x ∪ B y)).card < (univ.filter fun z => f z = a).card :=
    lt_of_lt_of_le (by omega) (hf.lower a)
  obtain ⟨z,hz,hn⟩ := not_subset.mp (fun h => hh.not_ge (card_le_card h))
  simp only [mem_union,not_or] at hn
  exact ⟨z,hn.1,hn.2.1,hn.2.2,(mem_filter.mp hz).2⟩

theorem five (hf : Balanced f) (hb : ∀ v, (B v).card ≤ b)
    (hs : ∀ v w, w ∈ B v → v ∈ B w)
    (X : Finset V) (x y : V) (hx : X.card + 2*b + 4 ≤ width V J) (i j k l m : J) :
    Route f B X x y [i,j,k,l,m] := by
  obtain ⟨a,c,d,e,h₁,h₂,h₃,h₄,h₅⟩ := five_cells (f x) (f y) i j k l m
  obtain ⟨u,hu,hu',_,he⟩ := choose_cell f B hf hb X x y a (by omega)
  have hcu := card_insert_le u X
  obtain ⟨v,hv,hv',_,he'⟩ := choose_cell f B hf hb (insert u X) u y c (by omega)
  have hcv := card_insert_le v (insert u X)
  obtain ⟨w,hw,hw',_,hew⟩ := choose_cell f B hf hb (insert v (insert u X)) v y d (by omega)
  have hcw := card_insert_le w (insert v (insert u X))
  obtain ⟨z,hz,hz',hzy,hez⟩ := choose_cell f B hf hb (insert w (insert v (insert u X)))
    w y e (by omega)
  exact .step hu hu' (by rw [he,h₁]) (.step hv hv' (by rw [he,he',h₂])
    (.step hw hw' (by rw [he',hew,h₃]) (.step hz hz' (by rw [hew,hez,h₄])
      (.last (fun hy => hzy (hs _ _ hy)) (by rw [hez,h₅])))))

theorem six (hf : Balanced f) (hb : ∀ v, (B v).card ≤ b)
    (hs : ∀ v w, w ∈ B v → v ∈ B w)
    (X : Finset V) (x y : V) (hx : X.card + 2*b + 5 ≤ width V J) (i j k l m n : J) :
    Route f B X x y [i,j,k,l,m,n] := by
  obtain ⟨u,hu,hu',_,he⟩ := choose_cell f B hf hb X x y (i-(f x).1,0) (by omega)
  have hcu := card_insert_le u X
  refine .step hu hu' ?_ (five f B hf hb hs _ u y (by omega) j k l m n)
  rw [he]
  simp only [mark,bias_zero]
  abel

/-- Excluding the endpoints in advance guarantees simple paths.
Odd length gives the same transfer at both endpoints. Even length
reverses the last transfer. -/
theorem alternating (hf : Balanced f) (hb : ∀ v, (B v).card ≤ b)
    (hs : ∀ v w, w ∈ B v → v ∈ B w)
    (X : Finset V) (x y : V) (hx : X.card + 2*b + 7 ≤ width V J) (i j : J) :
    Route f B (insert x (insert y X)) x y [i,j,i,j,i] ∧
    Route f B (insert x (insert y X)) x y [i,j,i,j,i,j] := by
  have := card_insert_le x (insert y X)
  have := card_insert_le y X
  exact ⟨five f B hf hb hs _ x y (by omega) _ _ _ _ _,
    six f B hf hb hs _ x y (by omega) _ _ _ _ _ _⟩

end ListEFL.Labels
end Routes

section Moves
/-! # Endpoint changes of a transfer along an alternating path -/
namespace ListEFL.Labels
open Finset Reserve
variable {A J V : Type} [DecidableEq A] [AddCommGroup J] [DecidableEq J]
  [Fintype J] [Fintype V] [DecidableEq V] (E : A → Finset V)
  (colour : A → J) (good : A → Prop)

/-- The sets P and Q prescribe opposite transfers. Their signed degree
difference has exactly the required endpoint values. -/
structure Moves (X : Finset V) (x y : V) (i j : J) (ε : ℤ) (n : ℕ)
    (P Q : Finset A) : Prop where
  forward : ∀ a ∈ P, good a ∧ colour a = i
  backward : ∀ a ∈ Q, good a ∧ colour a = j
  avoids : ∀ a ∈ P ∪ Q, ∀ v ∈ X, v ≠ x → v ≠ y → v ∉ E a
  size : P.card + Q.card = n
  change : ∀ v, (degree E P v : ℤ) - degree E Q v =
    (if v = x then 1 else 0) + ε * (if v = y then 1 else 0)

inductive Alternates : J → J → List J → ℤ → Prop
  | one {i j} : Alternates i j [i] 1
  | next {i j L ε} : Alternates j i L ε → Alternates i j (i :: L) (-ε)

omit [Fintype V] in
theorem add_edge (P : Finset A) {a : A} (ha : a ∉ P) {x y : V} (hxy : x ≠ y)
    (he : E a = {x,y}) (v : V) :
    degree E (insert a P) v = degree E P v + (if v = x then 1 else 0) +
      (if v = y then 1 else 0) := by
  have hn : a ∉ P.filter fun b => v ∈ E b := fun h => ha (mem_filter.mp h).1
  unfold degree
  rw [filter_insert,he]
  by_cases hx : v = x
  · subst v
    simp [card_insert_of_notMem hn,hxy]
  by_cases hy : v = y
  · subst v
    simp [card_insert_of_notMem hn,hx]
  simp [hx,hy]

omit [Fintype V] [Fintype J] in
theorem realize (f : V → J × J) (B : V → Finset V)
    (he : ∀ v w, w ∉ B v → ∃ a, E a = {v,w} ∧ good a ∧ colour a = mark (f v) (f w))
    {X : Finset V} {x y : V} {L : List J} {i j : J} {ε : ℤ}
    (h : Route f B X x y L) (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (ha : Alternates i j L ε) :
    ∃ P Q, Moves E colour good X x y i j ε L.length P Q := by
  induction h generalizing i j ε with
  | @last X x y k hb hk =>
    cases ha with
    | next h => cases h
    | one =>
      obtain ⟨a,he,hg,hc⟩ := he x y hb
      refine ⟨{a},∅,?_,by simp,?_,by simp,?_⟩
      · intro b h
        rw [mem_singleton.mp h]
        exact ⟨hg,hc.trans hk⟩
      · intro b hb v _ hv hw
        have : b = a := by simpa using hb
        simp [this,he,hv,hw]
      · intro v
        have hu := add_edge E ∅ (a := a) (by simp) hxy he v
        simp only [insert_empty_eq] at hu
        rw [hu]
        simp [degree]
  | @step X x y z k L hz hb hk htail ih =>
    cases ha with
    | one => cases htail
    | next halt =>
      have hxz : x ≠ z := fun h => hz (h ▸ hx)
      have hzy : z ≠ y := fun h => hz (h.symm ▸ hy)
      obtain ⟨P,Q,hPQ⟩ := ih (mem_insert_self _ _) (mem_insert_of_mem hy) hzy halt
      obtain ⟨a,he,hg,hc⟩ := he x z hb
      have hn : a ∉ Q := fun ha => hPQ.avoids a (mem_union_right _ ha) x
        (mem_insert_of_mem hx) hxz hxy (by simp [he])
      refine ⟨insert a Q,P,?_,hPQ.forward,?_,?_,?_⟩
      · intro b h
        rcases mem_insert.mp h with rfl|h
        · exact ⟨hg,hc.trans hk⟩
        · exact hPQ.backward _ h
      · intro b h v hv hvx hvy
        have hvz : v ≠ z := fun h' => hz (h' ▸ hv)
        rw [insert_union] at h
        rcases mem_insert.mp h with rfl|h
        · simp [he,hvx,hvz]
        · exact hPQ.avoids b (by rwa [union_comm]) v (mem_insert_of_mem hv) hvz hvy
      · rw [card_insert_of_notMem hn,List.length_cons]
        have := hPQ.size
        omega
      · intro v
        rw [add_edge E Q hn hxz he v]
        have eq := hPQ.change v
        push_cast
        simp only [neg_mul]
        omega

variable {b : ℕ}

/-- Both kinds of endpoint change are available even after sparse
deletions. The two sets are disjoint whenever the labels are distinct. -/
theorem transfers (f : V → J × J) (B : V → Finset V) (hf : Balanced f)
    (hb : ∀ v, (B v).card ≤ b) (hs : ∀ v w, w ∈ B v → v ∈ B w)
    (he : ∀ v w, w ∉ B v → ∃ a, E a = {v,w} ∧ good a ∧ colour a = mark (f v) (f w))
    (X : Finset V) (x y : V) (hxy : x ≠ y)
    (hx : X.card + 2*b + 7 ≤ width V J) (i j : J) :
    (∃ P Q, Moves E colour good (insert x (insert y X)) x y i j 1 5 P Q) ∧
    (∃ P Q, Moves E colour good (insert x (insert y X)) x y i j (-1) 6 P Q) := by
  obtain ⟨h₅,h₆⟩ := alternating f B hf hb hs X x y hx i j
  exact ⟨realize E colour good f B he h₅ (by simp) (by simp) hxy
    (.next (.next (.next (.next .one)))),
    realize E colour good f B he h₆ (by simp) (by simp) hxy
    (.next (.next (.next (.next (.next .one)))))⟩

end ListEFL.Labels
end Moves

section Scheduling
/-! # Greedy packing subject to a quota at every group and vertex -/
namespace ListEFL.Schedule
open Finset Reserve

variable {I A G V : Type} [DecidableEq I] [DecidableEq G] [DecidableEq V]
  [DecidableEq A] [Fintype V]
  (E : A → Finset V) (touch : I → Finset G) (ends : I → Finset V)
  (S : Finset I) (Z : I → Finset A)
  {q d l M : ℕ}

def tasks (g : G) := S.filter fun i => g ∈ touch i

def endpoint (g : G) (v : V) := S.filter fun i => g ∈ touch i ∧ v ∈ ends i

def blocks (g : G) := (tasks touch S g).biUnion Z

omit [Fintype V] [DecidableEq G] in
theorem bi_degree (T : Finset G) (R : G → Finset A) (v : V) :
    degree E (T.biUnion R) v ≤ ∑ g ∈ T, degree E (R g) v := by
  have he : ((T.biUnion R).filter fun a => v ∈ E a) =
      T.biUnion fun g => (R g).filter fun a => v ∈ E a := by
    ext a
    simp only [mem_biUnion,mem_filter]
    exact ⟨fun ⟨⟨g,hg,ha⟩,hv⟩ => ⟨g,hg,ha,hv⟩,
      fun ⟨g,hg,ha,hv⟩ => ⟨⟨g,hg,ha⟩,hv⟩⟩
  rw [degree,he]
  exact card_biUnion_le

omit [Fintype V] in
theorem degree_union (R T : Finset A) (v : V) :
    degree E (R ∪ T) v ≤ degree E R v + degree E T v := by
  unfold degree
  rw [filter_union]
  exact card_union_le _ _

omit [DecidableEq A] in
theorem saturated (R : Finset A) (hp : ∀ a, (E a).card = 2)
    (hr : 2*R.card ≤ (q+1)*l) : (univ.filter fun v => q < degree E R v).card ≤ l := by
  let X := univ.filter fun v => q < degree E R v
  have hh := sum_le_sum (s := X) fun v hv =>
    show q+1 ≤ degree E R v from (mem_filter.mp hv).2
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
  have h' := hh.trans (sum_le_sum_of_subset (subset_univ _))
  rw [Demands.remaining_size E R hp] at h'
  exact Nat.le_of_mul_le_mul_left (h'.trans hr) (Nat.succ_pos _)

omit [Fintype V] in
theorem blocks_insert {i : I} (hi : i ∉ S) (T : Finset A) (g : G) :
    blocks touch (insert i S) (Function.update Z i T) g =
      if g ∈ touch i then T ∪ blocks touch S Z g else blocks touch S Z g := by
  have he : (tasks touch S g).biUnion (Function.update Z i T) = blocks touch S Z g := by
    apply biUnion_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ (mem_filter.mp hj).1)
    rw [Function.update_of_ne hji]
  unfold blocks tasks at he ⊢
  rw [filter_insert]
  split
  · rw [biUnion_insert,he,Function.update_self]
  · exact he

/-- A request may touch at most two groups. A new set has at most six
edges, avoids previously used edges for those groups, and avoids a small
set of vertices except at its own endpoints. -/
theorem pack (ok : I → Finset A → Prop) (hp : ∀ a, (E a).card = 2)
    (ht : ∀ i, (touch i).card ≤ 2)
    (hM : ∀ g, (tasks touch S g).card ≤ M)
    (hd : ∀ g v, (endpoint touch ends S g v).card ≤ d)
    (hl : 24*M ≤ (q+1)*l)
    (hnew : ∀ i ∈ S, ∀ (X : Finset V) (R : Finset A), X.card ≤ l →
      (∀ v, degree E R v ≤ 2*(q+6+6*d)) →
      ∃ T, ok i T ∧ T.card ≤ 6 ∧ Disjoint T R ∧
        ∀ v ∈ X, v ∉ ends i → degree E T v = 0) :
    ∃ Z : I → Finset A, (∀ i ∈ S, ok i (Z i) ∧ (Z i).card ≤ 6) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → (touch i ∩ touch j).Nonempty → Disjoint (Z i) (Z j)) ∧
      ∀ g v, degree E (blocks touch S Z g) v ≤
        q+6+6*(endpoint touch ends S g v).card := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp,by simp [blocks,tasks,degree]⟩
  | @insert i S hi ih =>
    have hs := subset_insert i S
    have hM' (g) : (tasks touch S g).card ≤ M :=
      (card_le_card (filter_subset_filter _ hs)).trans (hM g)
    have hd' (g v) : (endpoint touch ends S g v).card ≤ d :=
      (card_le_card (filter_subset_filter _ hs)).trans (hd g v)
    obtain ⟨Z,hZ,hdis,hload⟩ := ih hM' hd' (fun j hj => hnew j (hs hj))
    let R := (touch i).biUnion (blocks touch S Z)
    have hcard (g) : (blocks touch S Z g).card ≤ 6*M := by
      have hh := card_biUnion_le.trans (sum_le_sum (s := tasks touch S g)
        fun j hj => (hZ j (mem_filter.mp hj).1).2)
      rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at hh
      exact hh.trans (Nat.mul_le_mul_left 6 (hM' g))
    have hR : R.card ≤ 12*M := by
      have hh := card_biUnion_le.trans (sum_le_sum (s := touch i) fun g _ => hcard g)
      rw [sum_const,Nat.nsmul_eq_mul] at hh
      exact hh.trans ((Nat.mul_le_mul_right _ (ht i)).trans (by omega))
    have hv (v) : degree E R v ≤ 2*(q+6+6*d) := by
      have hh := (bi_degree E (touch i) (blocks touch S Z) v).trans
        (sum_le_sum (fun g _ => (hload g v).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd' g v)) _)))
      rw [sum_const,Nat.nsmul_eq_mul] at hh
      exact hh.trans (Nat.mul_le_mul_right _ (ht i))
    let X := univ.filter fun v => q < degree E R v
    have hX : X.card ≤ l := saturated E R hp (by omega : 2*R.card ≤ (q+1)*l)
    obtain ⟨T,hT,hc,htd,havoid⟩ := hnew i (mem_insert_self _ _) X R hX hv
    let Z' := Function.update Z i T
    have h₁ : Z' i = T := Function.update_self ..
    have h₂ (j) (hj : j ∈ S) : Z' j = Z j :=
      Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    have h₃ (j) (hj : j ∈ S) (h : (touch i ∩ touch j).Nonempty) :
        Disjoint (Z' i) (Z' j) := by
      obtain ⟨g,hg⟩ := h
      obtain ⟨hgi,hgj⟩ := mem_inter.mp hg
      rw [h₁,h₂ j hj]
      exact htd.mono_right (fun a ha => mem_biUnion.mpr ⟨g,hgi,mem_biUnion.mpr
        ⟨j,mem_filter.mpr ⟨hj,hgj⟩,ha⟩⟩)
    refine ⟨Z',?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj'
      · rw [h₁]; exact ⟨hT,hc⟩
      · rw [h₂ _ hj']; exact hZ _ hj'
    · intro j hj k hk hjk hmeet
      rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hk with rfl|hk'
      · exact (hjk rfl).elim
      · exact h₃ _ hk' hmeet
      · exact (h₃ _ hj' (by rwa [inter_comm])).symm
      · rw [h₂ _ hj',h₂ _ hk']; exact hdis _ hj' _ hk' hjk hmeet
    · intro g v
      unfold Z'
      rw [blocks_insert touch S Z hi]
      have ho := hload g v
      have hs' : (endpoint touch ends S g v).card ≤ (endpoint touch ends (insert i S) g v).card :=
        card_le_card (filter_subset_filter _ hs)
      split
      next hg =>
        refine (degree_union E T _ v).trans ?_
        have htv : degree E T v ≤ 6 := (card_filter_le _ _).trans hc
        by_cases he : v ∈ ends i
        · have he' : (endpoint touch ends (insert i S) g v).card =
              (endpoint touch ends S g v).card + 1 := by
            unfold endpoint
            rw [filter_insert,ite_eq_left ⟨hg,he⟩,card_insert_of_notMem
              (fun h => hi (mem_filter.mp h).1)]
          omega
        by_cases hx : v ∈ X
        · rw [havoid _ hx he]; omega
        have hr : degree E R v ≤ q := le_of_not_gt fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
        have hb : degree E (blocks touch S Z g) v ≤ degree E R v :=
          card_le_card (filter_subset_filter _ (fun a ha => mem_biUnion.mpr ⟨g,hg,ha⟩))
        omega
      next => omega

end ListEFL.Schedule
end Scheduling

section Routing
/-! # Simultaneous alternating transfers -/
namespace ListEFL.Schedule
open Finset Reserve Labels
variable {I A G V J : Type} [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq G]
  [Fintype V] [DecidableEq V] [Fintype J] [AddCommGroup J] [DecidableEq J]
  (E : A → Finset V) (colour : A → J)
  (x y : I → V) (i j : I → G) (cls : G → J) (sign : I → ℤ)
  {b d q M l : ℕ}

def adjacent (R : Finset A) (v : V) := (R.filter fun a => v ∈ E a).biUnion E

omit [Fintype V] [DecidableEq A] in
theorem adjacent_symm (R : Finset A) (v w : V) (hw : w ∈ adjacent E R v) :
    v ∈ adjacent E R w := by
  obtain ⟨a,ha,he⟩ := mem_biUnion.mp hw
  obtain ⟨ha,hv⟩ := mem_filter.mp ha
  exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩,hv⟩

omit [Fintype V] [DecidableEq A] in
theorem adjacent_bound (hp : ∀ a, (E a).card = 2) (R : Finset A) (v : V) :
    (adjacent E R v).card ≤ 2 * degree E R v := by
  exact card_biUnion_le.trans (by simp only [hp,sum_const,Nat.nsmul_eq_mul,degree,Nat.mul_comm,le_refl])

def pairOf {X : Type} [DecidableEq X] (a b : I → X) (r : I) := ({a r,b r} : Finset X)

def Working (good : I → A → Prop) (r : I) (P Q : Finset A) :=
  ∃ X : Finset V, ∃ n ≤ 6, Moves E colour (good r) X (x r) (y r) (cls (j r)) (cls (i r))
    (sign r) n P Q

/-- A base exclusion may depend on the request. Previously used edges
are added only for the two groups involved in the new transfer. -/
theorem route_all (good : I → A → Prop) (f : V → J × J) (B : I → V → Finset V)
    (hp : ∀ a, (E a).card = 2) (hf : Balanced f)
    (hb : ∀ r v, (B r v).card ≤ b) (hs : ∀ r v w, w ∈ B r v → v ∈ B r w)
    (he : ∀ r v w, w ∉ B r v →
      ∃ a, E a = {v,w} ∧ good r a ∧ colour a = mark (f v) (f w))
    (hxy : ∀ r, x r ≠ y r) (hsg : ∀ r, sign r = 1 ∨ sign r = -1)
    (hM : ∀ g, (tasks (pairOf i j) univ g).card ≤ M)
    (hd : ∀ g v, (endpoint (pairOf i j) (pairOf x y) univ g v).card ≤ d)
    (hl : 24*M ≤ (q+1)*l)
    (hroom : l + 2*(b+4*(q+6+6*d)) + 7 ≤ width V J) :
    ∃ P Q : I → Finset A,
      (∀ r, Working E colour x y i j cls sign good r (P r) (Q r)) ∧
      ∀ r s, r ≠ s → (pairOf i j r ∩ pairOf i j s).Nonempty →
        Disjoint (P r ∪ Q r) (P s ∪ Q s) := by
  let ok (r : I) (T : Finset A) :=
    ∃ P Q, T = P ∪ Q ∧ Working E colour x y i j cls sign good r P Q
  have ht (r) : (pairOf i j r).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have hnew (r : I) (_ : r ∈ (univ : Finset I)) (X : Finset V) (R : Finset A)
      (hx : X.card ≤ l) (hr : ∀ v, degree E R v ≤ 2*(q+6+6*d)) :
      ∃ T, ok r T ∧ T.card ≤ 6 ∧ Disjoint T R ∧
        ∀ v ∈ X, v ∉ pairOf x y r → degree E T v = 0 := by
    let B' v := B r v ∪ adjacent E R v
    have hB (v) : (B' v).card ≤ b+4*(q+6+6*d) := by
      have hh := adjacent_bound E hp R v
      have := hr v
      exact (card_union_le _ _).trans (Nat.add_le_add (hb r v) (by omega))
    have hsym (v w) (hw : w ∈ B' v) : v ∈ B' w := by
      exact mem_union.mpr ((mem_union.mp hw).imp (hs r v w) (adjacent_symm E R v w))
    let fresh a := good r a ∧ a ∉ R
    have hE (v w) (hw : w ∉ B' v) :
        ∃ a, E a = {v,w} ∧ fresh a ∧ colour a = mark (f v) (f w) := by
      obtain ⟨a,ha,hg,hc⟩ := he r v w (fun h => hw (mem_union_left _ h))
      refine ⟨a,ha,⟨hg,fun h => hw (mem_union_right _ ?_)⟩,hc⟩
      exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨h,by simp [ha]⟩,by simp [ha]⟩
    obtain ⟨ha,hb'⟩ := transfers E colour fresh f B' hf hB hsym hE X (x r) (y r)
      (hxy r) (by omega) (cls (j r)) (cls (i r))
    have hz : ∃ n ≤ 6, ∃ P Q, Moves E colour fresh (insert (x r) (insert (y r) X))
        (x r) (y r) (cls (j r)) (cls (i r)) (sign r) n P Q := by
      rcases hsg r with h|h
      · rw [h]; exact ⟨5,by decide,ha⟩
      · rw [h]; exact ⟨6,by decide,hb'⟩
    obtain ⟨n,hn,P,Q,hPQ⟩ := hz
    refine ⟨P ∪ Q,⟨P,Q,rfl,_,n,hn,?_,?_,hPQ.avoids,hPQ.size,hPQ.change⟩,
      (card_union_le _ _).trans (hPQ.size.le.trans hn),?_,?_⟩
    · exact fun a h => ⟨(hPQ.forward a h).1.1,(hPQ.forward a h).2⟩
    · exact fun a h => ⟨(hPQ.backward a h).1.1,(hPQ.backward a h).2⟩
    · exact disjoint_left.mpr fun a h => (mem_union.mp h).elim
        (fun h' => (hPQ.forward a h').1.2) (fun h' => (hPQ.backward a h').1.2)
    · intro v hv hn
      simp only [pairOf,mem_insert,mem_singleton,not_or] at hn
      rw [degree,card_eq_zero]
      refine eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨ha,hva⟩ := mem_filter.mp ha
      exact hPQ.avoids _ ha _ (mem_insert_of_mem (mem_insert_of_mem hv)) hn.1 hn.2 hva
  obtain ⟨Z,hZ,hdis,_⟩ := pack E (pairOf i j) (pairOf x y) univ ok hp ht hM hd hl hnew
  have hh (r) : ok r (Z r) := (hZ r (mem_univ _)).1
  unfold ok at hh
  choose P Q heq hPQ using hh
  refine ⟨P,Q,hPQ,fun r s hrs h => ?_⟩
  rw [← heq,← heq]
  exact hdis r (mem_univ _) s (mem_univ _) hrs h

end ListEFL.Schedule
end Routing

section LongEvents
/-! # Permutation events with an arbitrary number of coordinates

In Section 8.6 a single event can prescribe many images. Bound the
neighbour product separately at each coordinate. Repeated neighbours
only decrease the lower bound computed by this method.
-/
namespace ListEFL.Permutations
open Finset

variable {I A : Type} [DecidableEq I] [DecidableEq A]

private theorem union_prod (f : I → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (S T : Finset I) :
    (∏ i ∈ S, f i) * (∏ i ∈ T, f i) ≤ ∏ i ∈ S ∪ T, f i := by
  rw [← prod_union_inter]
  have hp (R : Finset I) : 0 ≤ ∏ i ∈ R, f i := prod_nonneg fun i _ => (hf i).1
  have hu (R : Finset I) : ∏ i ∈ R, f i ≤ 1 := by
    induction R using Finset.induction_on with
    | empty => simp
    | @insert i R hi ih =>
      rw [prod_insert hi]
      exact (mul_le_of_le_one_left (hp R) (hf i).2).trans ih
  exact mul_le_of_le_one_right (hp _) (hu _)

private theorem union_half (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i < 1)
    (F : A → Finset I) (hf : ∀ a, ∑ i ∈ F a, w i ≤ 1/2) (T : Finset A) :
    (1/2 : ℝ)^T.card ≤ ∏ i ∈ T.biUnion F, (1-w i) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [card_insert_of_notMem ha,pow_succ',biUnion_insert]
    have hh : (1/2 : ℝ) ≤ ∏ i ∈ F a, (1-w i) := by
      refine le_trans ?_ (product_bound w hw _)
      linarith [hf a]
    refine le_trans ?_ (union_prod (fun i => 1-w i) (fun i => ?_) (F a) (T.biUnion F))
    · exact mul_le_mul hh ih (by positivity) (by linarith)
    · exact ⟨sub_nonneg.mpr (hw i).2.le,sub_le_self _ (hw i).1⟩

variable [Fintype I] [Fintype A] {X : A → Type} [∀ a, Fintype (X a)]
  [∀ a, DecidableEq (X a)] (S : I → Finset A) (u v : I → ∀ a, X a)

noncomputable def weight (X : A → Type) [∀ a, Fintype (X a)] (s : Finset A) : ℝ :=
  ∏ a ∈ s, (2 : ℝ) / Fintype.card (X a)

/-- There is no bound on the sizes of the supports or the number of
permutations. The four in the denominator is an absolute constant. -/
theorem long_events (hS : ∀ i, (S i).Nonempty)
    (hu : ∀ a x, ∑ i ∈ loads S u a x, weight X (S i) ≤ 1/4)
    (hv : ∀ a x, ∑ i ∈ loads S v a x, weight X (S i) ≤ 1/4) :
    ∃ σ : ∀ a, Equiv.Perm (X a), ∀ i, ∃ a ∈ S i, σ a (u i a) ≠ v i a := by
  let w i := weight X (S i)
  let F i a := loads S u a (u i a) ∪ loads S v a (v i a)
  let Γ i := (S i).biUnion (F i)
  have hn (i) : 0 ≤ w i := by
    unfold w weight
    exact prod_nonneg fun a _ => by positivity
  have hw (i) : 0 ≤ w i ∧ w i < 1 := by
    obtain ⟨a,ha⟩ := hS i
    have hi : i ∈ loads S u a (u i a) := mem_filter.mpr ⟨mem_univ _,ha,rfl⟩
    have h : w i ≤ 1/4 :=
      (single_le_sum (f := w) (fun j _ => hn j) hi).trans (hu _ _)
    exact ⟨hn i,by linarith⟩
  have hF (i a) : ∑ j ∈ F i a, w j ≤ 1/2 := by
    let R := loads S u a (u i a)
    let T := loads S v a (v i a)
    have h : ∑ j ∈ F i a, w j + ∑ j ∈ R ∩ T, w j = ∑ j ∈ R, w j + ∑ j ∈ T, w j :=
      sum_union_inter
    refine (le_trans (le_add_of_nonneg_right (sum_nonneg fun j _ => hn j)) h.le).trans ?_
    exact (add_le_add (hu _ _) (hv _ _)).trans (by norm_num)
  apply exists_permutations S u v Γ w _ hw
  · intro i
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (union_half w hw (F i) (hF i) (S i)) (hn i))
    unfold w weight
    rw [Nat.cast_prod,← prod_inv_distrib,← prod_const,← prod_mul_distrib]
    apply le_of_eq
    refine prod_congr rfl fun a _ => ?_
    rw [div_eq_mul_inv]
    ring
  · intro i j _ h a ha hj
    constructor
    · exact fun he => h (mem_biUnion.mpr ⟨a,ha,mem_union_left _
        (mem_filter.mpr ⟨mem_univ _,hj,he⟩)⟩)
    · exact fun he => h (mem_biUnion.mpr ⟨a,ha,mem_union_right _
        (mem_filter.mpr ⟨mem_univ _,hj,he⟩)⟩)

end ListEFL.Permutations
end LongEvents

section SymmetricSum
/-! # Summing products over sets of coordinates -/
namespace ListEFL.Permutations
open Finset

variable {A : Type} [Fintype A] [DecidableEq A] (f : A → ℝ)

noncomputable def elem (k : ℕ) : ℝ :=
  ∑ S ∈ powersetCard k (univ : Finset A), ∏ a ∈ S, f a

omit [DecidableEq A] in
theorem elem_nonneg (hf : ∀ a, 0 ≤ f a) (k) : 0 ≤ elem f k :=
  sum_nonneg fun _ _ => prod_nonneg fun a _ => hf a

/-- Delete a distinguished coordinate. The map is injective among
all supports containing that coordinate. -/
theorem erase_sum {k : ℕ} (hf : ∀ a, 0 ≤ f a) (a : A) (T : Finset (Finset A))
    (ht : ∀ S ∈ T, a ∈ S ∧ S.card = k+1) :
    ∑ S ∈ T, ∏ b ∈ S.erase a, f b ≤ elem f k := by
  apply sum_le_sum_of_injOn (fun S => S.erase a)
  · intro S hS U hU h
    exact (insert_erase (ht S hS).1).symm.trans
      ((congrArg (insert a) h).trans (insert_erase (ht U hU).1))
  · intro U h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_erase_of_mem (ht S hS).1,(ht S hS).2]; omega⟩
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => prod_nonneg fun b _ => hf b

theorem elem_step (hf : ∀ a, 0 ≤ f a) (k : ℕ) :
    (↑(k+1 : ℕ) : ℝ) * elem f (k+1) ≤ (∑ a, f a) * elem f k := by
  let T := powersetCard (k+1) (univ : Finset A)
  let g (S : Finset A) := ∏ b ∈ S, f b
  have h (S) (hs : S ∈ T) : (↑(k+1 : ℕ) : ℝ) * g S =
      ∑ a : A, if a ∈ S then g S else 0 := by
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hs).2]
  change _ * (∑ S ∈ T, g S) ≤ _
  rw [mul_sum,sum_congr rfl h,sum_comm,sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [← sum_filter]
  let U := T.filter fun S => a ∈ S
  have e (S) (hs : S ∈ U) : g S = f a * ∏ b ∈ S.erase a, f b :=
    (mul_prod_erase S f (mem_filter.mp hs).2).symm
  rw [sum_congr rfl e,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hf a)
  refine erase_sum f hf a U fun S hs => ?_
  exact ⟨(mem_filter.mp hs).2,(mem_powersetCard.mp (mem_filter.mp hs).1).2⟩

theorem elem_bound (hf : ∀ a, 0 ≤ f a) (k : ℕ) :
    elem f k ≤ (∑ a, f a)^k / k.factorial := by
  have hp : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [le_div_iff₀ hp]
  clear hp
  induction k with
  | zero => simp [elem]
  | succ k ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ']
    calc
      _ = ((↑(k+1 : ℕ) : ℝ) * elem f (k+1)) * (k.factorial : ℝ) := by ring
      _ ≤ ((∑ a, f a) * elem f k) * (k.factorial : ℝ) :=
        mul_le_mul_of_nonneg_right (elem_step f hf k) (by positivity)
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ih (sum_nonneg fun a _ => hf a)

end ListEFL.Permutations
end SymmetricSum

section Tests
/-! # Tests for missed incidences in a product of permutations

A test specifies one position in each coordinate and a set of unwanted
images there. Empty sets turn unused coordinates off. A test with
threshold k+1 expands into events specifying k+1 distinct assignments.
-/
namespace ListEFL.Permutations.Tests
open Finset
variable {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  {X : A → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  (p : T → ∀ a, X a) (B : T → ∀ a, Finset (X a)) (k : T → ℕ)

def choices (t : T) (S : Finset A) :=
  Fintype.piFinset fun a => if a ∈ S then B t a else {p t a}

abbrev Event := {z : T × Finset A × (∀ a, X a) //
  z.2.1.card = k z.1 + 1 ∧ z.2.2 ∈ choices p B z.1 z.2.1}

noncomputable def amount (t : T) (a : A) : ℝ :=
  (B t a).card * ((2 : ℝ) / Fintype.card (X a))

noncomputable def tail (t : T) : ℝ :=
  (∑ a, amount B t a) ^ (k t) / (k t).factorial

variable {p B k}

abbrev label (z : Event p B k) := z.val.1
abbrev supp (z : Event p B k) := z.val.2.1
abbrev value (z : Event p B k) := z.val.2.2
abbrev position (z : Event p B k) := p (label z)

omit [Fintype T] [DecidableEq T] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] in
theorem target (z : Event p B k) {a} (ha : a ∈ supp z) :
    value z a ∈ B (label z) a := by
  have h := Fintype.mem_piFinset.mp z.property.2 a
  simpa only [ite_eq_left (show a ∈ z.val.2.1 from ha)] using h

omit [Fintype T] [DecidableEq T] [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)] in
private theorem fixed {R : Finset (Event p B k)} (t : T) (a : A) (y : X a) (S : Finset A)
    (hf : ∀ z ∈ R, label z = t ∧ supp z = S ∧ value z a = y) :
    R.card ≤ ∏ b ∈ S.erase a, (B t b).card := by
  classical
  have hc : (choices p B t (S.erase a)).card = ∏ b ∈ S.erase a, (B t b).card := by
    unfold choices
    rw [Fintype.card_piFinset]
    have he (b) : (if b ∈ S.erase a then B t b else {p t b}).card =
        if b ∈ S.erase a then (B t b).card else 1 := by split <;> simp
    simp_rw [he]
    rw [prod_ite_mem,univ_inter]
  rw [← hc]
  apply card_le_card_of_injOn (fun z => Function.update (value z) a (p t a))
  · intro z hz
    obtain ⟨ht,hs,_⟩ := hf z hz
    apply Fintype.mem_piFinset.mpr
    intro b
    by_cases hb : b = a
    · subst b; simp
    · simp only [Function.update_of_ne hb]
      have h := Fintype.mem_piFinset.mp z.property.2 b
      change value z b ∈ (if b ∈ supp z then B (label z) b else {p (label z) b}) at h
      rw [ht,hs] at h
      have hiff : b ∈ S.erase a ↔ b ∈ S :=
        ⟨fun he => (mem_erase.mp he).2,fun he => mem_erase.mpr ⟨hb,he⟩⟩
      simpa only [hiff] using h
  · intro z hz z' hz' he
    obtain ⟨ht,hs,hy⟩ := hf z hz
    obtain ⟨ht',hs',hy'⟩ := hf z' hz'
    refine Subtype.ext (Prod.ext (ht.trans ht'.symm) (Prod.ext (hs.trans hs'.symm) ?_))
    funext b
    by_cases hb : b = a
    · subst b; exact hy.trans hy'.symm
    · simpa only [Function.update_of_ne hb] using congrFun he b

omit [Fintype T] [DecidableEq T] [∀ a, DecidableEq (X a)] in
theorem fixed_mass (R : Finset (Event p B k)) (t : T) (a : A) (y : X a)
    (hf : ∀ z ∈ R, label z = t ∧ a ∈ supp z ∧ value z a = y) :
    ∑ z ∈ R, weight X (supp z) ≤ (2 / (Fintype.card (X a) : ℝ)) * tail B k t := by
  classical
  let U := R.image supp
  have ha (S) (hS : S ∈ U) : a ∈ S ∧ S.card = k t + 1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hS
    obtain ⟨ht,ha,_⟩ := hf z hz
    exact ⟨ha,ht ▸ (show (supp z).card = k (label z)+1 from z.property.1)⟩
  have hn (b) : 0 ≤ amount B t b := by unfold amount; positivity
  have hle := (erase_sum (amount B t) hn a U ha).trans (elem_bound (amount B t) hn (k t))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ 2 / (Fintype.card (X a) : ℝ)))
  rw [← sum_fiberwise_of_maps_to (g := supp) (t := U)
    (fun z hz => mem_image_of_mem _ hz) (fun z => weight X (supp z)),mul_sum]
  refine sum_le_sum fun S hS => ?_
  let Q := R.filter fun z => supp z = S
  have hc : Q.card ≤ ∏ b ∈ S.erase a, (B t b).card := by
    apply fixed t a y
    intro z hz
    obtain ⟨hz,hs⟩ := mem_filter.mp hz
    exact ⟨(hf z hz).1,hs,(hf z hz).2.2⟩
  have he (z) (hz : z ∈ Q) : weight X (supp z) = weight X S :=
    congrArg _ (mem_filter.mp hz).2
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
  have hp : 0 ≤ weight X S := prod_nonneg fun b _ => by positivity
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hp).trans ?_
  unfold weight amount
  rw [← mul_prod_erase S _ (ha S hS).1,prod_mul_distrib,Nat.cast_prod]
  exact le_of_eq (by ring)

/-- A finite family of tests, each asking for at most k t unwanted images.
Taking k t = 0 forbids all the indicated choices outright. The bound
on a fixed position counts all its unwanted images. The bound on a
fixed image counts the tests in which it occurs. -/
theorem simultaneous (p : T → ∀ a, X a) (B : T → ∀ a, Finset (X a)) (k : T → ℕ)
    (hr : ∀ a x, (∑ t ∈ univ.filter (fun t => p t a = x),
      (B t a).card * (2 / (Fintype.card (X a) : ℝ) * tail B k t)) ≤ 1/4)
    (hc : ∀ a y, (∑ t ∈ univ.filter (fun t => y ∈ B t a),
      2 / (Fintype.card (X a) : ℝ) * tail B k t) ≤ 1/4) :
    ∃ σ : ∀ a, Equiv.Perm (X a),
      ∀ t, (univ.filter fun a => σ a (p t a) ∈ B t a).card ≤ k t := by
  classical
  let I := Event p B k
  let S (z : I) := supp z
  let u (z : I) := position z
  let v (z : I) := value z
  let w (z : I) := weight X (S z)
  have hS (z : I) : (S z).Nonempty := by
    rw [← card_pos,show (S z).card = k (label z)+1 from z.property.1]
    omega
  have hu (a) (x : X a) : ∑ z ∈ loads S u a x, w z ≤ 1/4 := by
    let U := loads S u a x
    let J := univ.filter fun t => p t a = x
    have hJ (z) (hz : z ∈ U) : label z ∈ J :=
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.2⟩
    refine le_trans ?_ (hr a x)
    rw [← sum_fiberwise_of_maps_to hJ w]
    refine sum_le_sum fun t _ => ?_
    let Q := U.filter fun z => label z = t
    have hy (z) (hz : z ∈ Q) : v z a ∈ B t a := by
      obtain ⟨hz,ht⟩ := mem_filter.mp hz
      rw [← ht]
      exact target z (mem_filter.mp hz).2.1
    rw [← sum_fiberwise_of_maps_to (g := fun z => v z a) hy w]
    refine le_trans (sum_le_card_nsmul _ _ _ ?_) (nsmul_eq_mul _ _).le
    intro y _
    apply fixed_mass _ t a y
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    exact ⟨ht,(mem_filter.mp hz).2.1,he⟩
  have hv (a) (y : X a) : ∑ z ∈ loads S v a y, w z ≤ 1/4 := by
    let U := loads S v a y
    let J := univ.filter fun t => y ∈ B t a
    have hJ (z) (hz : z ∈ U) : label z ∈ J := by
      obtain ⟨ha,he⟩ := (mem_filter.mp hz).2
      exact mem_filter.mpr ⟨mem_univ _,he ▸ (show v z a ∈ B (label z) a from target z ha)⟩
    refine le_trans ?_ (hc a y)
    rw [← sum_fiberwise_of_maps_to hJ w]
    refine sum_le_sum fun t _ => ?_
    apply fixed_mass _ t a y
    intro z hz
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    exact ⟨ht,(mem_filter.mp hz).2⟩
  obtain ⟨σ,hσ⟩ := long_events S u v hS hu hv
  refine ⟨σ,fun t => ?_⟩
  by_contra! h
  obtain ⟨F,hF,hk⟩ := exists_subset_card_eq (Nat.succ_le_of_lt h)
  let z (a) := if a ∈ F then σ a (p t a) else p t a
  have hz : z ∈ choices p B t F := by
    apply Fintype.mem_piFinset.mpr
    intro a
    by_cases ha : a ∈ F
    · simpa [z,ha] using (mem_filter.mp (hF ha)).2
    · simp [z,ha]
  let i : I := ⟨(t,F,z),hk,hz⟩
  obtain ⟨a,ha,he⟩ := hσ i
  exact he (show σ a (p t a) = z a from (ite_eq_left (show a ∈ F from ha)).symm)

end ListEFL.Permutations.Tests
end Tests

section Rare
/-! # A quantitative permutation criterion for Section 8.6

At one participating position only the local number of tests matters.
The number of coordinates, of all tests and of symbols may be unbounded.
-/

namespace ListEFL.Permutations.Tests
open Finset

private theorem factorial_estimate {x : ℝ} {k : ℕ} (hx : 0 ≤ x)
    (hk : 6*x ≤ k) : x^k / k.factorial ≤ (1/2 : ℝ)^k := by
  calc
    _ ≤ ((1/6 : ℝ)*k)^k / k.factorial :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hx (by linarith) _) (by positivity)
    _ = (1/6 : ℝ)^k * ((k : ℝ)^k / k.factorial) := by rw [mul_pow,mul_div_assoc]
    _ ≤ (1/6 : ℝ)^k * Real.exp k :=
      mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _) (by positivity)
    _ = (1/6 * Real.exp 1)^k := by rw [mul_pow,← Real.exp_nat_mul,mul_one]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_three]) _

variable {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  {X : A → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  (p : T → ∀ a, X a) (B : T → ∀ a, Finset (X a)) (k : T → ℕ) {r : ℕ}

def active (a : A) (x : X a) :=
  univ.filter fun t => p t a = x ∧ k t ≠ 0 ∧ (B t a).Nonempty

omit [DecidableEq A] [DecidableEq T] in
private theorem tail_sum (a : A) (x : X a)
    (hk : ∀ t, k t ≠ 0 → r ≤ k t ∧ 6 * (∑ b, amount B t b) ≤ k t)
    (hc : 16 * (active p B k a x).card ≤ 2^r)
    (S : Finset T) (hs : S ⊆ active p B k a x) :
    ∑ t ∈ S, tail B k t ≤ 1/16 := by
  have h (t) (ht : t ∈ S) : tail B k t ≤ (1/2 : ℝ)^r := by
    obtain ⟨hr,hb⟩ := hk t (mem_filter.mp (hs ht)).2.2.1
    have hn : 0 ≤ ∑ b, amount B t b := sum_nonneg fun b _ => by unfold amount; positivity
    exact (factorial_estimate hn hb).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hr)
  have hcard : (16 : ℝ) * S.card ≤ 2^r := by
    exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card hs)).trans hc
  refine (sum_le_card_nsmul S _ _ h).trans ?_
  rw [nsmul_eq_mul,div_pow,one_pow,← mul_div_assoc,mul_one]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2^r)]
  linarith

private theorem normalise {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : x ≤ n / (8 : ℝ)) :
    2 / (n : ℝ) * x ≤ 1/4 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0 : ℝ) < n)]
  linarith

/-- Tests of threshold one forbid individual assignments. All other
tests tolerate k t misses. The factor 6 applies to twice the sum of
the proportions of bad images. -/
theorem rare
    (hk : ∀ t, k t ≠ 0 → r ≤ k t ∧ 6 * (∑ b, amount B t b) ≤ k t)
    (hactive : ∀ a x, 16 * (active p B k a x).card ≤ 2^r)
    (hr : ∀ a x, 16 * (∑ t ∈ univ.filter (fun t => p t a = x ∧ k t = 0),
      (B t a).card) ≤ Fintype.card (X a))
    (hc : ∀ a y, 16 * (univ.filter fun t => y ∈ B t a ∧ k t = 0).card ≤
      Fintype.card (X a)) :
    ∃ σ : ∀ a, Equiv.Perm (X a),
      ∀ t, (univ.filter fun a => σ a (p t a) ∈ B t a).card ≤ k t := by
  apply simultaneous
  · intro a x
    let R := univ.filter fun t => p t a = x
    let n : ℝ := Fintype.card (X a)
    let g (t : T) := (B t a).card * tail B k t
    have h0 : ∑ t ∈ R.filter (fun t => k t = 0), g t ≤ n/16 := by
      have eq (t) (ht : t ∈ R.filter (fun t => k t = 0)) : g t = (B t a).card := by
        simp [g,tail,(mem_filter.mp ht).2]
      rw [sum_congr rfl eq,← Nat.cast_sum]
      unfold R
      rw [filter_filter]
      have h : (16 : ℝ) * ↑(∑ t ∈ univ.filter (fun t => p t a = x ∧ k t = 0),
          (B t a).card) ≤ n := by unfold n; exact_mod_cast hr a x
      linarith
    have h1 : ∑ t ∈ R.filter (fun t => ¬ k t = 0), g t ≤ n/16 := by
      have he : ∑ t ∈ R.filter (fun t => ¬ k t = 0), g t =
          ∑ t ∈ active p B k a x, g t := by
        symm
        apply sum_subset
        · intro t ht
          obtain ⟨hu,hx,hk',_⟩ := mem_filter.mp ht
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hx⟩,hk'⟩
        · intro t ht hn
          obtain ⟨ht,hk'⟩ := mem_filter.mp ht
          have h : ¬(B t a).Nonempty := fun h => hn (mem_filter.mpr
            ⟨mem_univ _,(mem_filter.mp ht).2,hk',h⟩)
          simp [g,not_nonempty_iff_eq_empty.mp h]
      rw [he]
      have h (t) : g t ≤ n * tail B k t := by
        have hn : 0 ≤ ∑ b, amount B t b := sum_nonneg fun b _ => by unfold amount; positivity
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _))
          (by unfold tail; positivity)
      refine (sum_le_sum fun t _ => h t).trans ?_
      rw [← mul_sum,div_eq_mul_one_div n]
      exact mul_le_mul_of_nonneg_left
        (tail_sum p B k a x hk (hactive a x) _ (Subset.refl _)) (by unfold n; positivity)
    have hh : ∑ t ∈ R, g t ≤ n/8 := by
      rw [← sum_filter_add_sum_filter_not R (fun t => k t = 0)]
      linarith
    have h := normalise (n := Fintype.card (X a)) (Fintype.card_pos_iff.mpr ⟨x⟩) hh
    rw [mul_sum] at h
    refine le_trans (sum_le_sum fun t _ => le_of_eq ?_) h
    unfold g
    ring
  · intro a y
    let R := univ.filter fun t => y ∈ B t a
    let n : ℝ := Fintype.card (X a)
    have h0 : ∑ t ∈ R.filter (fun t => k t = 0), tail B k t ≤ n/16 := by
      have eq (t) (ht : t ∈ R.filter (fun t => k t = 0)) : tail B k t = 1 := by
        simp [tail,(mem_filter.mp ht).2]
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_one]
      unfold R
      rw [filter_filter]
      have h : (16 : ℝ) * (univ.filter fun t => y ∈ B t a ∧ k t = 0).card ≤ n := by
        unfold n
        exact_mod_cast hc a y
      linarith
    have h1 : ∑ t ∈ R.filter (fun t => ¬ k t = 0), tail B k t ≤ n/16 := by
      let S := R.filter fun t => ¬ k t = 0
      have hs (t) (_ : t ∈ S) : p t a ∈ (univ : Finset (X a)) := mem_univ _
      rw [← sum_fiberwise_of_maps_to (g := fun t => p t a) hs (tail B k)]
      have h (x : X a) : ∑ t ∈ S.filter (fun t => p t a = x), tail B k t ≤ 1/16 := by
        apply tail_sum p B k a x hk (hactive a x)
        intro t ht
        obtain ⟨ht,hx⟩ := mem_filter.mp ht
        obtain ⟨ht,hk'⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_univ _,hx,hk',y,(mem_filter.mp ht).2⟩
      refine (sum_le_card_nsmul _ _ _ (fun x _ => h x)).trans ?_
      rw [card_univ,nsmul_eq_mul,← div_eq_mul_one_div]
    have hh : ∑ t ∈ R, tail B k t ≤ n/8 := by
      rw [← sum_filter_add_sum_filter_not R (fun t => k t = 0)]
      linarith
    rw [← mul_sum]
    exact normalise (Fintype.card_pos_iff.mpr ⟨y⟩) hh

end ListEFL.Permutations.Tests
end Rare

section Copies
/-! # Assigning distinguishable copies, Section 8.6

There is one coordinate per positive pair, one position per included
group, and one image per copy. Tests may ignore any set of coordinates
by specifying empty sets there.
-/

namespace ListEFL.Permutations.Tests
open Finset
variable {A T : Type} [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
  {X : A → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
  (F : ∀ a, X a → Finset (X a)) (p : T → ∀ a, X a) (B : T → ∀ a, Finset (X a)) {r : ℕ}

set_option maxHeartbeats 900000 in
theorem assign (hX : ∀ a, Nonempty (X a)) (hr : 0 < r)
    (hrow : ∀ a x, 16 * (F a x).card ≤ Fintype.card (X a))
    (hcol : ∀ a y, 16 * (univ.filter fun x => y ∈ F a x).card ≤ Fintype.card (X a))
    (hmiss : ∀ t, 12 * (∑ a, (B t a).card / (Fintype.card (X a) : ℝ)) ≤ r)
    (hcnt : ∀ a x, 16 * (univ.filter fun t => p t a = x ∧ (B t a).Nonempty).card ≤ 2^r) :
    ∃ σ : ∀ a, Equiv.Perm (X a), (∀ a x, σ a x ∉ F a x) ∧
      ∀ t, (univ.filter fun a => σ a (p t a) ∈ B t a).card ≤ r := by
  classical
  let J := (Σ a, X a) ⊕ T
  let base (a) := (hX a).some
  let q : J → ∀ a, X a := Sum.elim (fun z => Function.update base z.1 z.2) p
  let C : J → ∀ a, Finset (X a) := Sum.elim
    (fun z a => if z.1 = a then F a (q (.inl z) a) else ∅) B
  let k : J → ℕ := Sum.elim (fun _ => 0) (fun _ => r)
  have hk (j : J) (hj : k j ≠ 0) : r ≤ k j ∧ 6 * (∑ b, amount C j b) ≤ k j := by
    cases j with
    | inl z => exact (hj rfl).elim
    | inr t =>
      refine ⟨le_rfl,?_⟩
      change 6 * (∑ b, amount B t b) ≤ (r : ℝ)
      have he (a) : amount B t a = 2 * ((B t a).card / (Fintype.card (X a) : ℝ)) := by
        unfold amount
        ring
      simp_rw [he,← mul_sum]
      linarith [hmiss t]
  have ha (a) (x : X a) : 16 * (active q C k a x).card ≤ 2^r := by
    let S := univ.filter fun t => p t a = x ∧ (B t a).Nonempty
    have hh : active q C k a x ⊆ S.image (Sum.inr : T → J) := by
      intro j hj
      obtain ⟨hx,hn,hb⟩ := (mem_filter.mp hj).2
      cases j with
      | inl z => exact (hn rfl).elim
      | inr t => exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hx,hb⟩,rfl⟩
    exact (Nat.mul_le_mul_left _ ((card_le_card hh).trans card_image_le)).trans (hcnt a x)
  have hu (a) (x : X a) : 16 * (∑ j ∈ univ.filter (fun j => q j a = x ∧ k j = 0),
      (C j a).card) ≤ Fintype.card (X a) := by
    rw [sum_filter,Fintype.sum_sum_type,Fintype.sum_sigma]
    have h (b) : (∑ y : X b, if q (.inl ⟨b,y⟩) a = x ∧ k (.inl ⟨b,y⟩) = 0
        then (C (.inl ⟨b,y⟩) a).card else 0) = if b = a then (F a x).card else 0 := by
      by_cases he : b = a
      · subst b; simp [C,q,k]
      · simp [C,q,he]
    simp_rw [h]
    simpa [k,hr.ne'] using hrow a x
  have hv (a) (y : X a) : 16 * (univ.filter fun j => y ∈ C j a ∧ k j = 0).card ≤
      Fintype.card (X a) := by
    rw [card_filter,Fintype.sum_sum_type,Fintype.sum_sigma]
    have h (b) : (∑ x : X b, if y ∈ C (.inl ⟨b,x⟩) a ∧ k (.inl ⟨b,x⟩) = 0
        then 1 else 0) = if b = a then (univ.filter fun x => y ∈ F a x).card else 0 := by
      by_cases he : b = a
      · subst b; simp [C,q,k]
      · simp [C,q,he]
    simp_rw [h]
    simpa [k,hr.ne'] using hcol a y
  obtain ⟨σ,hσ⟩ := rare q C k hk ha hu hv
  refine ⟨σ,fun a x hx => ?_,fun t => hσ (.inr t)⟩
  have h := hσ (.inl ⟨a,x⟩)
  have he : a ∈ univ.filter fun b => σ b (q (.inl ⟨a,x⟩) b) ∈ C (.inl ⟨a,x⟩) b := by
    simp [q,C,hx]
  exact (Nat.not_lt_of_ge h) (card_pos.mpr ⟨a,he⟩)

/-- The copy labels and group labels can be different finite types.
No identification of copies with the same list is made. -/
theorem bijections {Y : A → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    (F : ∀ a, X a → Finset (Y a)) (p : T → ∀ a, X a)
    (B : T → ∀ a, Finset (Y a))
    (hX : ∀ a, Nonempty (X a)) (heq : ∀ a, Fintype.card (X a) = Fintype.card (Y a))
    (hr : 0 < r)
    (hrow : ∀ a x, 16 * (F a x).card ≤ Fintype.card (X a))
    (hcol : ∀ a y, 16 * (univ.filter fun x => y ∈ F a x).card ≤ Fintype.card (X a))
    (hmiss : ∀ t, 12 * (∑ a, (B t a).card / (Fintype.card (X a) : ℝ)) ≤ r)
    (hcnt : ∀ a x, 16 * (univ.filter fun t => p t a = x ∧ (B t a).Nonempty).card ≤ 2^r) :
    ∃ σ : ∀ a, X a ≃ Y a, (∀ a x, σ a x ∉ F a x) ∧
      ∀ t, (univ.filter fun a => σ a (p t a) ∈ B t a).card ≤ r := by
  classical
  let e (a) := Fintype.equivOfCardEq (heq a)
  let lift (a) (S : Finset (Y a)) := S.map (e a).symm.toEmbedding
  have hl (a) (S : Finset (Y a)) (x) : x ∈ lift a S ↔ e a x ∈ S := by
    simp [lift]
  have hcard (a) (S) : (lift a S).card = S.card := card_map _
  let U (a) (x) := lift a (F a x)
  let D (t) (a) := lift a (B t a)
  have hc (a) (x) : 16 * (univ.filter fun z => x ∈ U a z).card ≤ Fintype.card (X a) := by
    simpa only [U,hl] using hcol a (e a x)
  have hD (t) : 12 * (∑ a, (D t a).card / (Fintype.card (X a) : ℝ)) ≤ r := by
    simpa only [D,hcard] using hmiss t
  have hC (a) (x) : 16 * (univ.filter fun t => p t a = x ∧ (D t a).Nonempty).card ≤ 2^r := by
    simpa only [D,← card_pos,hcard] using hcnt a x
  have hu (a) (x : X a) : 16 * (U a x).card ≤ Fintype.card (X a) := by
    simpa only [U,hcard] using hrow a x
  obtain ⟨π,hπ,ht⟩ := assign U p D hX hr hu hc hD hC
  refine ⟨fun a => (π a).trans (e a),fun a x hx => hπ a x ((hl a _ _).mpr hx),fun t => ?_⟩
  refine (card_le_card ?_).trans (ht t)
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,(hl a _ _).mpr (mem_filter.mp ha).2⟩

end ListEFL.Permutations.Tests
end Copies

section Groups
/-! # From group positions to lists on individual copies

Each physical pair contributes exactly one copy to each of its included
groups. The distribution step keeps the row and incidence tolerances
simultaneously, without a bound on the number of groups.
-/
namespace ListEFL.Groups
open Finset Demands

variable {A G V : Type} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]
  [Fintype V] [DecidableEq V] {Y : A → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  {C : G → Type} [∀ g, Fintype (C g)] [∀ g, DecidableEq (C g)]
  (H : A → Finset V) (U : A → Finset G) (D : ∀ g, V → Finset (C g))
  (L : ∀ a, Y a → ∀ g, Finset (C g))

def rows (g : G) := univ.filter fun a => g ∈ U a

def graph (g : G) (i : ↥(rows U g)) := H i.val

def position (g : G) (i : ↥(rows U g)) : ↥(U i.val) :=
  ⟨g,(mem_filter.mp i.property).2⟩

def lists (σ : ∀ a, ↥(U a) ≃ Y a) (g : G) (i : ↥(rows U g)) : Finset (C g) :=
  L i.val (σ i.val (position U g i)) g

def forbidden (w : ℕ) (a : A) (g : ↥(U a)) : Finset (Y a) :=
  univ.filter fun y => (L a y g.val).card + w < Fintype.card (C g.val)

def misses (g : G) (v : V) (c : C g) (a : A) : Finset (Y a) :=
  if g ∈ U a ∧ v ∈ H a then univ.filter fun y => c ∉ L a y g else ∅

def tests := univ.filter fun z : V × (Σ g, C g) => z.2.2 ∈ D z.2.1 z.1

variable {w r : ℕ}

/-- The sufficient bounds only refer to a physical pair, a copy, or
a single demanded incidence. The factor 32 includes the two endpoints. -/
theorem distribute (hH : ∀ a, (H a).card = 2) (hU : ∀ a, (U a).Nonempty)
    (hY : ∀ a, (U a).card = Fintype.card (Y a))
    (hr : 0 < r) (hsize : ∀ g, 32 * Fintype.card (C g) ≤ 2^r)
    (hrow : ∀ a x, 16 * (forbidden U L w a x).card ≤ (U a).card)
    (hcol : ∀ a y, 16 * (univ.filter fun x => y ∈ forbidden U L w a x).card ≤ (U a).card)
    (hmiss : ∀ g v, ∀ c ∈ D g v,
      12 * (∑ a, (misses H U L g v c a).card / ((U a).card : ℝ)) ≤ r) :
    ∃ σ : ∀ a, ↥(U a) ≃ Y a,
      (∀ g i, Fintype.card (C g) ≤ (lists U L σ g i).card + w) ∧
      ∀ g v, ∀ c ∈ D g v,
        (univ.filter fun i => v ∈ graph H U g i ∧ c ∉ lists U L σ g i).card ≤ r := by
  classical
  let X (a) : ↥(U a) := ⟨(hU a).choose,(hU a).choose_spec⟩
  let T := tests D
  let p (z : ↥T) (a) : ↥(U a) :=
    if h : z.val.2.1 ∈ U a then ⟨z.val.2.1,h⟩ else X a
  let B (z : ↥T) (a) := misses H U L z.val.2.1 z.val.1 z.val.2.2 a
  have hb (z : ↥T) :
      12 * (∑ a, (B z a).card / (Fintype.card ↥(U a) : ℝ)) ≤ r := by
    simp only [Fintype.card_coe]
    exact hmiss _ _ _ (mem_filter.mp z.property).2
  have hc (a) (x : ↥(U a)) :
      16 * (univ.filter fun z : ↥T => p z a = x ∧ (B z a).Nonempty).card ≤ 2^r := by
    let S := univ.filter fun z : ↥T => p z a = x ∧ (B z a).Nonempty
    let Q := ({x.val} : Finset G).sigma fun g => (univ : Finset (C g))
    have hsub : S.image Subtype.val ⊆ H a ×ˢ Q := by
      intro z hz
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
      obtain ⟨he,hn⟩ := (mem_filter.mp hz').2
      have h : z.val.2.1 ∈ U a ∧ z.val.1 ∈ H a := by
        by_contra h'
        simp [B,misses,h'] at hn
      have hg : z.val.2.1 = x.val := by
        simp only [p,dite_eq_left h.1] at he
        exact congrArg Subtype.val he
      exact mem_product.mpr ⟨h.2,mem_sigma.mpr ⟨mem_singleton.mpr hg,mem_univ _⟩⟩
    have hh := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective,card_product,hH] at hh
    have hg : Q.card = Fintype.card (C x.val) := by simp [Q,card_sigma]
    rw [hg] at hh
    have := hsize x.val
    change 16 * S.card ≤ _
    omega
  obtain ⟨σ,hσ,ht⟩ := Permutations.Tests.bijections (forbidden U L w) p B (fun a => ⟨X a⟩)
    (fun a => by rw [Fintype.card_coe,hY]) hr (by simpa only [Fintype.card_coe] using hrow)
    (by simpa only [Fintype.card_coe] using hcol) hb hc
  refine ⟨σ,?_,?_⟩
  · intro g i
    exact le_of_not_gt fun h => hσ i.val (position U g i) (mem_filter.mpr ⟨mem_univ _,h⟩)
  · intro g v c hd
    let z : ↥T := ⟨(v,⟨g,c⟩),mem_filter.mpr ⟨mem_univ _,hd⟩⟩
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn) (ht z)
    intro i hi
    obtain ⟨hv,hn⟩ := (mem_filter.mp hi).2
    have hgi := (mem_filter.mp i.property).2
    have he : p z i.val = position U g i := by simp [p,z,hgi,position]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [he]
    change σ i.val (position U g i) ∈ misses H U L g v c i.val
    rw [misses,ite_eq_left (And.intro hgi (show v ∈ H i.val from hv))]
    exact mem_filter.mpr ⟨mem_univ _,hn⟩

end ListEFL.Groups
end Groups

section Switches
/-! # Performing all chosen switches and computing their exact effect -/
namespace ListEFL.Schedule
open Finset Reserve Labels
variable {I A G V J : Type} [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq G]
  [Fintype V] [DecidableEq V] [Fintype J] [AddCommGroup J] [DecidableEq J]
  (E : A → Finset V) (colour : A → J)
  (x y : I → V) (i j : I → G) (cls : G → J) (sign : I → ℤ)
  {b d q M l : ℕ}

variable [Fintype A] [Fintype G]
  (U F : A → Finset G) (P Q : I → Finset A)

def bit {X : Type} [DecidableEq X] (S : Finset X) (x : X) : ℤ := if x ∈ S then 1 else 0

def shift (r : I) (g : G) : ℤ := (if g = j r then 1 else 0) - (if g = i r then 1 else 0)

def delta (r : I) (a : A) (g : G) : ℤ := shift i j r g * (bit (P r) a - bit (Q r) a)

def value (a : A) (g : G) := bit (U a) g + ∑ r, delta i j P Q r a g

def changed (a : A) := univ.filter fun g => value i j U P Q a g = 1

def Eligible (r : I) : Prop :=
  (∀ a ∈ P r, i r ∈ U a ∧ j r ∉ U a ∧ j r ∉ F a) ∧
  (∀ a ∈ Q r, j r ∈ U a ∧ i r ∉ U a ∧ i r ∉ F a)

omit [Fintype I] [DecidableEq I] [Fintype G] [Fintype A] in
theorem active {r a g} (h : delta i j P Q r a g ≠ 0) :
    g ∈ pairOf i j r ∧ a ∈ P r ∪ Q r := by
  constructor
  · by_contra hn
    simp only [pairOf,mem_insert,mem_singleton,not_or] at hn
    simp [delta,shift,hn.1,hn.2] at h
  · by_contra hn
    simp only [mem_union,not_or] at hn
    simp [delta,bit,hn.1,hn.2] at h

omit [Fintype A] [Fintype G] [DecidableEq I] in
theorem binary (hu : ∀ a g, g ∈ U a → g ∉ F a)
    (hok : ∀ r, Eligible i j U F P Q r)
    (hdis : ∀ r s, r ≠ s → (pairOf i j r ∩ pairOf i j s).Nonempty →
      Disjoint (P r ∪ Q r) (P s ∪ Q s)) (a : A) (g : G) :
    value i j U P Q a g = 0 ∨ (value i j U P Q a g = 1 ∧ g ∉ F a) := by
  unfold value
  by_cases hz : ∀ r, delta i j P Q r a g = 0
  · rw [sum_eq_zero (fun r _ => hz r),add_zero]
    by_cases h : g ∈ U a
    · exact .inr ⟨by simp [bit,h],hu _ _ h⟩
    · exact .inl (by simp [bit,h])
  push Not at hz
  obtain ⟨r,hr⟩ := hz
  obtain ⟨hg,ha⟩ := active i j P Q hr
  have hs (s) (_ : s ∈ univ) (hne : s ≠ r) : delta i j P Q s a g = 0 := by
    by_contra h
    obtain ⟨hg',ha'⟩ := active i j P Q h
    exact disjoint_left.mp (hdis s r hne ⟨g,mem_inter.mpr ⟨hg',hg⟩⟩) ha' ha
  rw [sum_eq_single r hs (by simp)]
  simp only [pairOf,mem_insert,mem_singleton] at hg
  rcases mem_union.mp ha with h|h
  · obtain ⟨hi,hj,hf⟩ := (hok r).1 a h
    have hn : a ∉ Q r := fun h' => hj ((hok r).2 a h').1
    have hne : i r ≠ j r := fun e => hj (e ▸ hi)
    rcases hg with rfl|rfl <;> simp [bit,delta,shift,hi,hj,hf,h,hn,hne,hne.symm]
  · obtain ⟨hj,hi,hf⟩ := (hok r).2 a h
    have hn : a ∉ P r := fun h' => hi ((hok r).1 a h').1
    have hne : i r ≠ j r := fun e => hi (e.symm ▸ hj)
    rcases hg with rfl|rfl <;> simp [bit,delta,shift,hi,hj,hf,h,hn,hne,hne.symm]

omit [Fintype A] [DecidableEq I] in
theorem row_sum (a : A) : ∑ g, value i j U P Q a g = ((U a).card : ℤ) := by
  unfold value
  rw [sum_add_distrib,sum_comm]
  have hz (r : I) : ∑ g, delta i j P Q r a g = 0 := by
    unfold delta shift
    rw [← sum_mul,sum_sub_distrib]
    simp
  simp_rw [hz]
  simp [bit]

omit [Fintype G] [DecidableEq I] [Fintype V] in
theorem vertex_sum (g : G) (v : V) :
    (∑ a ∈ univ.filter (fun a => v ∈ E a), value i j U P Q a g) =
    (degree E (Groups.rows U g) v : ℤ) +
      ∑ r, shift i j r g * ((degree E (P r) v : ℤ) - degree E (Q r) v) := by
  have he (S : Finset A) :
      (∑ a ∈ univ.filter (fun a => v ∈ E a), bit S a) = (degree E S v : ℤ) := by
    unfold bit
    rw [sum_ite_mem]
    have hh : (univ.filter fun a => v ∈ E a) ∩ S = S.filter fun a => v ∈ E a := by
      ext
      simp [and_comm]
    rw [hh]
    simp [degree]
  unfold value
  rw [sum_add_distrib,sum_comm (s := univ.filter fun a => v ∈ E a) (t := (univ : Finset I))]
  congr 1
  · simpa only [bit,Groups.rows,mem_filter,mem_univ,true_and] using he (Groups.rows U g)
  · refine sum_congr rfl fun r _ => ?_
    unfold delta
    rw [← mul_sum,sum_sub_distrib,he,he]

omit [Fintype V] [DecidableEq I] in
theorem switch_all (hu : ∀ a g, g ∈ U a → g ∉ F a)
    (hok : ∀ r, Eligible i j U F P Q r)
    (hdis : ∀ r s, r ≠ s → (pairOf i j r ∩ pairOf i j s).Nonempty →
      Disjoint (P r ∪ Q r) (P s ∪ Q s)) :
    ∃ U' : A → Finset G, (∀ a, (U' a).card = (U a).card) ∧
      (∀ a g, g ∈ U' a → g ∉ F a) ∧
      ∀ g v, (Orientation.deg (Groups.graph E U' g) v : ℤ) =
        Orientation.deg (Groups.graph E U g) v +
        ∑ r, shift i j r g * ((degree E (P r) v : ℤ) - degree E (Q r) v) := by
  let U' := changed i j U P Q
  have he (a g) : bit (U' a) g = value i j U P Q a g := by
    rcases binary i j U F P Q hu hok hdis a g with h|⟨h,_⟩ <;> simp [U',changed,bit,h]
  refine ⟨U',?_,?_,?_⟩
  · intro a
    have hh := row_sum i j U P Q a
    simp_rw [← he] at hh
    simpa [bit] using hh
  · intro a g hg
    have hh := (mem_filter.mp hg).2
    exact ((binary i j U F P Q hu hok hdis a g).resolve_left (by omega)).2
  · intro g v
    unfold Groups.graph
    rw [restricted_degree,restricted_degree]
    have hh := vertex_sum E i j U P Q g v
    simp_rw [← he] at hh
    rw [← hh]
    simp only [bit,sum_boole,degree,Groups.rows,filter_filter]
    congr 2
    exact filter_congr fun _ _ => and_comm

end ListEFL.Schedule
end Switches

section Correction
/-! # Degree correction given paired requests (Section 8.5.3) -/
namespace ListEFL.Schedule
open Finset Reserve Labels
variable {I A G V J : Type} [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq G]
  [Fintype V] [DecidableEq V] [Fintype J] [AddCommGroup J] [DecidableEq J]
  (E : A → Finset V) (colour : A → J)
  (x y : I → V) (i j : I → G) (cls : G → J) (sign : I → ℤ)
  {b d q M l : ℕ}

variable [Fintype A] [Fintype G] (U F : A → Finset G)

/-- At a fresh edge the current group membership agrees with the
initial omitted class, and the group is suitable. -/
def fresh (g : G) (a : A) := g ∉ F a ∧ (g ∈ U a ↔ colour a ≠ cls g)

def contribution (r : I) (g : G) (v : V) :=
  shift i j r g * ((if v = x r then 1 else 0) + sign r * (if v = y r then 1 else 0))

omit [DecidableEq G] [AddCommGroup J] [DecidableEq J]
  [Fintype G] [Fintype A] [Fintype V] [Fintype I] [DecidableEq I] [Fintype J] in
theorem eligible_of_working (r : I) {P Q : I → Finset A} (hcls : cls (i r) ≠ cls (j r))
    (h : Working E colour x y i j cls sign
      (fun s a => fresh colour cls U F (i s) a ∧ fresh colour cls U F (j s) a) r (P r) (Q r)) :
    Eligible i j U F P Q r := by
  obtain ⟨_,_,_,hh⟩ := h
  constructor
  · intro a ha
    obtain ⟨⟨hi,hj⟩,he⟩ := hh.forward a ha
    exact ⟨hi.2.mpr (he.symm ▸ hcls.symm),fun h' => hj.2.mp h' he,hj.1⟩
  · intro a ha
    obtain ⟨⟨hi,hj⟩,he⟩ := hh.backward a ha
    exact ⟨hj.2.mpr (he.symm ▸ hcls),fun h' => hi.2.mp h' he,hi.1⟩

/-- All scheduled requests are realized at once. This implication
does not require a separate hypothesis on pseudorandom edge labels. -/
theorem correct (f : V → J × J) (B : G → V → Finset V)
    (hp : ∀ a, (E a).card = 2) (hinj : Function.Injective E) (hf : Balanced f)
    (hb : ∀ g v, (B g v).card ≤ b) (hs : ∀ g v w, w ∈ B g v → v ∈ B g w)
    (he : ∀ g v w, w ∉ B g v → ∃ a, E a = {v,w} ∧
      fresh colour cls U F g a ∧ colour a = mark (f v) (f w))
    (hu : ∀ a g, g ∈ U a → g ∉ F a)
    (hxy : ∀ r, x r ≠ y r) (hsg : ∀ r, sign r = 1 ∨ sign r = -1)
    (hcls : ∀ r, cls (i r) ≠ cls (j r))
    (hM : ∀ g, (tasks (pairOf i j) univ g).card ≤ M)
    (hd : ∀ g v, (endpoint (pairOf i j) (pairOf x y) univ g v).card ≤ d)
    (hl : 24*M ≤ (q+1)*l)
    (hroom : l + 2*(2*b+4*(q+6+6*d)) + 7 ≤ width V J) :
    ∃ U' : A → Finset G, (∀ a, (U' a).card = (U a).card) ∧
      (∀ a g, g ∈ U' a → g ∉ F a) ∧
      ∀ g v, (Orientation.deg (Groups.graph E U' g) v : ℤ) =
        Orientation.deg (Groups.graph E U g) v + ∑ r, contribution x y i j sign r g v := by
  let B' (r : I) v := B (i r) v ∪ B (j r) v
  let good (r : I) a := fresh colour cls U F (i r) a ∧ fresh colour cls U F (j r) a
  have hB (r v) : (B' r v).card ≤ 2*b := (card_union_le _ _).trans
    ((Nat.add_le_add (hb _ _) (hb _ _)).trans (by omega))
  have hsym (r v w) (h : w ∈ B' r v) : v ∈ B' r w :=
    mem_union.mpr ((mem_union.mp h).imp (hs _ _ _) (hs _ _ _))
  have hE (r v w) (h : w ∉ B' r v) :
      ∃ a, E a = {v,w} ∧ good r a ∧ colour a = mark (f v) (f w) := by
    obtain ⟨a,ha,hg,hc⟩ := he (i r) v w (fun hw => h (mem_union_left _ hw))
    obtain ⟨a',ha',hg',_⟩ := he (j r) v w (fun hw => h (mem_union_right _ hw))
    have eq := hinj (ha'.trans ha.symm)
    subst a'
    exact ⟨a,ha,⟨hg,hg'⟩,hc⟩
  obtain ⟨P,Q,hPQ,hdis⟩ := route_all E colour x y i j cls sign good f B' hp hf
    hB hsym hE hxy hsg hM hd hl hroom
  obtain ⟨U',heq,hu',hd'⟩ := switch_all E i j U F P Q hu
    (fun r => eligible_of_working E colour x y i j cls sign U F r (hcls r) (hPQ r)) hdis
  refine ⟨U',heq,hu',fun g v => ?_⟩
  rw [hd']
  congr 1
  refine sum_congr rfl fun r _ => ?_
  obtain ⟨_,_,_,h⟩ := hPQ r
  rw [h.change]
  rfl

end ListEFL.Schedule
end Correction

section Prefix
/-! # Splitting degree errors on consecutive vertex pairs

For each initial segment of the vertex order, take a balanced vector
in {-1,0,1} with the parities of its group totals. This lets us use
only consecutive pairs, in place of triangulating long request cycles.
-/
namespace ListEFL.Schedule
open Finset
variable {V G : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] {d : ℕ}

theorem balanced_parity (z : G → ℤ) (hz : ∑ g, z g = 0) :
    ∃ c : G → ℤ, (∑ g, c g = 0) ∧ ∀ g, -1 ≤ c g ∧ c g ≤ 1 ∧ (c g - z g) % 2 = 0 := by
  let S := univ.filter fun g => z g % 2 = 1
  have he : ∑ g, z g % 2 = (S.card : ℤ) := by
    have hu (g) : z g % 2 = if z g % 2 = 1 then (1 : ℤ) else 0 := by split <;> omega
    exact (sum_congr rfl fun g _ => hu g).trans (sum_boole _ _)
  have hh := sum_congr (s₁ := univ) rfl fun g _ => Int.emod_add_mul_ediv (z g) 2
  rw [sum_add_distrib,← mul_sum,he,hz] at hh
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq (Nat.div_le_self S.card 2)
  refine ⟨fun g => z g % 2 - 2*bit T g,?_,?_⟩
  · have hb : ∑ g, bit T g = (T.card : ℤ) := by simp [bit]
    rw [sum_sub_distrib,← mul_sum,he,hb]
    omega
  · intro g
    by_cases hg : g ∈ T
    · have := (mem_filter.mp (hT hg)).2
      simp only [bit,ite_eq_left hg]
      omega
    · simp only [bit,ite_eq_right hg]
      omega

/-- A single cyclic ordering, and an error of at most one in each
coordinate of its prefix parities. -/
theorem prefix_data (Δ : G → V → ℤ) (hv : 2 ≤ Fintype.card V)
    (hzero : ∀ v, ∑ g, Δ g v = 0) (he : ∀ g, (∑ v, Δ g v) % 2 = 0) :
    ∃ (p : Equiv.Perm V) (c : V → G → ℤ), (∀ v, v ≠ p v) ∧
      (∀ v, ∑ g, c v g = 0) ∧ (∀ v g, -1 ≤ c v g ∧ c v g ≤ 1) ∧
      ∀ v g, (Δ g v - c v g + c (p v) g) % 2 = 0 := by
  let n := Fintype.card V - 1
  have hn : Fintype.card V = n+1 := by unfold n; omega
  let e : V ≃ Fin (n+1) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hn])
  let p := (e.trans (Equiv.addRight 1)).trans e.symm
  have hp (v : V) : e (p v) = e v + 1 := e.apply_symm_apply _
  have hval (v) : (e (p v)).val = if (e v).val = n then 0 else (e v).val + 1 := by
    rw [hp,Fin.val_add_one]
    simp only [Fin.ext_iff,Fin.val_last]
  let S (v) := univ.filter fun w => (e w).val < (e v).val
  let z (v : V) (g : G) := ∑ w ∈ S v, Δ g w
  have hz (v) : ∑ g, z v g = 0 := by
    unfold z
    rw [sum_comm]
    exact sum_eq_zero fun w _ => hzero w
  choose c hc hc' using fun v => balanced_parity (z v) (hz v)
  refine ⟨p,c,?_,hc,fun v g => ⟨(hc' v g).1,(hc' v g).2.1⟩,?_⟩
  · intro v h
    have hh := hval v
    rw [← h] at hh
    split at hh <;> omega
  · intro v g
    have hv' : v ∉ S v := by simp [S]
    have h₁ := (hc' v g).2.2
    have h₂ := (hc' (p v) g).2.2
    have heq : (∑ w ∈ insert v (S v), Δ g w) = Δ g v + z v g := sum_insert hv'
    have hw (w : V) : w ∈ insert v (S v) ↔ (e w).val ≤ (e v).val := by
      have hii : w = v ↔ (e w).val = (e v).val := by rw [← Fin.ext_iff,e.injective.eq_iff]
      simp only [mem_insert,S,mem_filter,mem_univ,true_and,hii]
      omega
    by_cases h : (e v).val = n
    · have hl : S (p v) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro w hw
        have hlt := (mem_filter.mp hw).2
        rw [hval,ite_eq_left h] at hlt
        omega
      have ha : insert v (S v) = univ := by
        ext w
        simp only [hw,mem_univ,iff_true,h]
        exact Nat.le_of_lt_succ (e w).isLt
      rw [ha] at heq
      have h₃ := he g
      have h₄ : z (p v) g = 0 := by simp [z,hl]
      omega
    · have hs : insert v (S v) = S (p v) := by
        ext w
        rw [hw]
        simp only [S,mem_filter,mem_univ,true_and,hval,ite_eq_right h,Nat.lt_succ_iff]
      rw [hs] at heq
      change z (p v) g = _ at heq
      omega

/-- A v gives equal transfers at v and p v. B v gives opposite ones.
The two vectors have sum zero separately. -/
theorem separate_signs (Δ : G → V → ℤ) (hv : 2 ≤ Fintype.card V)
    (hzero : ∀ v, ∑ g, Δ g v = 0) (he : ∀ g, (∑ v, Δ g v) % 2 = 0)
    (hd : ∀ g v, -(d : ℤ) ≤ Δ g v ∧ Δ g v ≤ d) :
    ∃ (p : Equiv.Perm V) (A B : V → G → ℤ), (∀ v, v ≠ p v) ∧
      (∀ v, ∑ g, A v g = 0) ∧ (∀ v, ∑ g, B v g = 0) ∧
      (∀ v g, (A v g).natAbs ≤ d+1 ∧ (B v g).natAbs ≤ d+1) ∧
      ∀ g v, Δ g v = A v g + B v g + A (p.symm v) g - B (p.symm v) g := by
  obtain ⟨p,c,hp,hc,hb,hpar⟩ := prefix_data Δ hv hzero he
  let A (v : V) (g : G) := (Δ g v - c v g + c (p v) g) / 2
  let B (v : V) (g : G) := (Δ g v - c v g - c (p v) g) / 2
  have ha (v g) : 2 * A v g = Δ g v - c v g + c (p v) g := by
    unfold A
    have := hpar v g
    omega
  have hb' (v g) : 2 * B v g = Δ g v - c v g - c (p v) g := by
    unfold B
    have := hpar v g
    omega
  refine ⟨p,A,B,hp,?_,?_,?_,?_⟩
  · intro v
    have h := sum_congr (s₁ := univ) rfl fun g _ => ha v g
    rw [← mul_sum,sum_add_distrib,sum_sub_distrib,hzero,hc,hc] at h
    omega
  · intro v
    have h := sum_congr (s₁ := univ) rfl fun g _ => hb' v g
    rw [← mul_sum,sum_sub_distrib,sum_sub_distrib,hzero,hc,hc] at h
    omega
  · intro v g
    have := hd g v
    have := hb v g
    have := hb (p v) g
    have := ha v g
    have := hb' v g
    omega
  · intro g v
    have h₁ := ha (p.symm v) g
    have h₂ := hb' (p.symm v) g
    rw [p.apply_symm_apply] at h₁ h₂
    have := ha v g
    have := hb' v g
    omega

end ListEFL.Schedule
end Prefix

section Flows
/-! # Writing a zero-sum vector as interclass unit transfers -/
namespace ListEFL.Schedule
open Finset

structure Flow (G : Type) where
  Index : Type
  finite : Fintype Index
  src : Index → G
  dst : Index → G

attribute [instance] Flow.finite

variable {G J : Type} [Fintype G] [DecidableEq G] [DecidableEq J] {d : ℕ}

def Flow.rate (F : Flow G) (g : G) := ∑ r, shift F.src F.dst r g

def Flow.load (F : Flow G) (g : G) := (tasks (pairOf F.src F.dst) univ g).card

theorem units (z : G → ℤ) (hz : ∑ g, z g = 0) (hb : ∀ g, (z g).natAbs ≤ d) :
    ∃ F : Flow G, (∀ g, F.rate g = z g) ∧ ∀ g, F.load g ≤ d := by
  classical
  let neg g := (-z g).toNat
  let pos g := (z g).toNat
  let A := Σ g, Fin (neg g)
  let B := Σ g, Fin (pos g)
  have hs : Fintype.card A = Fintype.card B := by
    have hh := sum_congr (s₁ := univ) rfl fun g _ =>
      show (pos g : ℤ) - neg g = z g by unfold pos neg; omega
    rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum,hz] at hh
    simp only [A,B,Fintype.card_sigma,Fintype.card_fin]
    omega
  let e : A ≃ B := Fintype.equivOfCardEq hs
  let F : Flow G := ⟨A,inferInstance,fun a => a.1,fun a => (e a).1⟩
  have hi (g) : (univ.filter fun a => g = F.src a).card = neg g := by
    change (univ.filter fun a : Σ g, Fin (neg g) => g = a.1).card = _
    rw [card_filter,Fintype.sum_sigma]
    rw [sum_eq_single g]
    · simp
    · intro a _ ha; simp [ha.symm]
    · simp
  have hj (g) : (univ.filter fun a => g = F.dst a).card = pos g := by
    rw [card_filter]
    have hh := e.sum_comp (fun a : B => if g = a.1 then 1 else (0 : ℕ))
    refine hh.trans ?_
    rw [Fintype.sum_sigma]
    rw [sum_eq_single g]
    · simp
    · intro a _ ha; simp [ha.symm]
    · simp
  refine ⟨F,?_,?_⟩
  · intro g
    rw [Flow.rate]
    unfold shift
    rw [sum_sub_distrib,sum_boole,sum_boole,hj,hi]
    unfold pos neg
    omega
  · intro g
    have hu : tasks (pairOf F.src F.dst) univ g ⊆
        (univ.filter fun a => g = F.src a) ∪ (univ.filter fun a => g = F.dst a) := by
      intro a ha
      simpa [tasks,pairOf] using ha
    refine (card_le_card hu).trans ((card_union_le _ _).trans ?_)
    rw [hi,hj]
    have := hb g
    unfold neg pos
    omega

/-- Choose a middle group with class different from both endpoints,
using two permutations. At most twice as many middle occurrences can
accumulate at a group as at the initial sources. -/
structure Shifts (cls : G → J) where
  first : Equiv.Perm G
  second : Equiv.Perm G
  left : ∀ g, cls (first g) ≠ cls g
  right : ∀ g, cls (second g) ≠ cls g
  separate : ∀ g, cls (first g) ≠ cls (second g)

omit [Fintype G] in
theorem via (cls : G → J) (π : Shifts cls) (F : Flow G) (hb : ∀ g, F.load g ≤ d) :
    ∃ F' : Flow G, (∀ g, F'.rate g = F.rate g) ∧
      (∀ g, F'.load g ≤ 6*d) ∧ ∀ a, cls (F'.src a) ≠ cls (F'.dst a) := by
  classical
  let mid (a : F.Index) :=
    if cls (π.first (F.src a)) = cls (F.dst a) then π.second (F.src a) else π.first (F.src a)
  let F' : Flow G := ⟨F.Index ⊕ F.Index,inferInstance,Sum.elim F.src mid,Sum.elim mid F.dst⟩
  have hmid (g) : (univ.filter fun a => g = mid a).card ≤ 2*d := by
    let T (x) := tasks (pairOf F.src F.dst) univ x
    have hm : (univ.filter fun a => g = mid a) ⊆ T (π.first.symm g) ∪ T (π.second.symm g) := by
      intro a ha
      have he := (mem_filter.mp ha).2
      rw [he]
      unfold mid
      split
      · apply mem_union_right
        simp [T,tasks,pairOf]
      · apply mem_union_left
        simp [T,tasks,pairOf]
    exact (card_le_card hm).trans ((card_union_le _ _).trans
      ((Nat.add_le_add (hb _) (hb _)).trans (by omega)))
  refine ⟨F',?_,?_,?_⟩
  · intro g
    change (∑ a : F.Index ⊕ F.Index, shift _ _ a g) = _
    rw [Fintype.sum_sum_type,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    change ((if g = mid a then (1:ℤ) else 0) - (if g = F.src a then 1 else 0)) +
      ((if g = F.dst a then 1 else 0) - (if g = mid a then 1 else 0)) = shift F.src F.dst a g
    unfold shift
    omega
  · intro g
    let T := tasks (pairOf F.src F.dst) univ g ∪ (univ.filter fun a => g = mid a)
    have hT : T.card ≤ d + 2*d := (card_union_le _ _).trans (Nat.add_le_add (hb g) (hmid g))
    have ht : tasks (pairOf F'.src F'.dst) univ g ⊆ T.disjSum T := by
      intro a ha
      change F.Index ⊕ F.Index at a
      cases a with
      | inl a =>
        rw [inl_mem_disjSum]
        simp only [F',tasks,pairOf,T,mem_union,mem_filter,mem_univ,true_and,
          Sum.elim_inl,mem_insert,mem_singleton] at ha ⊢
        tauto
      | inr a =>
        rw [inr_mem_disjSum]
        simp only [F',tasks,pairOf,T,mem_union,mem_filter,mem_univ,true_and,
          Sum.elim_inr,mem_insert,mem_singleton] at ha ⊢
        tauto
    refine (card_le_card ht).trans ?_
    rw [card_disjSum]; omega
  · intro a
    change F.Index ⊕ F.Index at a
    cases a with
    | inl a =>
      change cls (F.src a) ≠ cls (mid a)
      unfold mid
      split
      · exact (π.right _).symm
      · exact (π.left _).symm
    | inr a =>
      change cls (mid a) ≠ cls (F.dst a)
      unfold mid
      split
      next h => exact fun e => π.separate _ (h.trans e.symm)
      next h => exact h

theorem interclass (cls : G → J) (π : Shifts cls) (z : G → ℤ)
    (hz : ∑ g, z g = 0) (hb : ∀ g, (z g).natAbs ≤ d) :
    ∃ F : Flow G, (∀ g, F.rate g = z g) ∧
      (∀ g, F.load g ≤ 6*d) ∧ ∀ a, cls (F.src a) ≠ cls (F.dst a) := by
  obtain ⟨F,hF,hb'⟩ := units z hz hb
  obtain ⟨F',hF',hu,hc⟩ := via cls π F hb'
  exact ⟨F',fun g => (hF' g).trans (hF g),hu,hc⟩

end ListEFL.Schedule
end Flows

section Requests
/-! # Constructing the paired requests without a cycle decomposition -/
namespace ListEFL.Schedule
open Finset
variable {G J V : Type} [Fintype V] [DecidableEq V] [DecidableEq G]
  (F K : V → Flow G) (p : Equiv.Perm V) {d : ℕ}

abbrev Batch := Σ v, (F v).Index ⊕ (K v).Index

def source (r : Batch F K) := Sum.elim (F r.1).src (K r.1).src r.2
def target (r : Batch F K) := Sum.elim (F r.1).dst (K r.1).dst r.2
def polarity (r : Batch F K) : ℤ := Sum.elim (fun _ => 1) (fun _ => -1) r.2

theorem net (g : G) (v : V) :
    ∑ r, contribution Sigma.fst (fun r => p r.1) (source F K) (target F K) (polarity F K) r g v =
      (F v).rate g + (K v).rate g + (F (p.symm v)).rate g - (K (p.symm v)).rate g := by
  have he (u) :
      (∑ a : (F u).Index ⊕ (K u).Index,
        contribution Sigma.fst (fun r => p r.1) (source F K) (target F K)
          (polarity F K) ⟨u,a⟩ g v) =
        (if v = u then (F u).rate g + (K u).rate g else 0) +
        (if p.symm v = u then (F u).rate g - (K u).rate g else 0) := by
    have hiff : p.symm v = u ↔ v = p u := p.symm_apply_eq
    rw [Fintype.sum_sum_type]
    simp only [hiff]
    change (∑ a, shift (F u).src (F u).dst a g * ((if v = u then 1 else 0) +
      1 * (if v = p u then 1 else 0))) +
      (∑ a, shift (K u).src (K u).dst a g * ((if v = u then 1 else 0) +
      (-1) * (if v = p u then 1 else 0))) = _
    rw [← sum_mul,← sum_mul]
    unfold Flow.rate
    split_ifs <;> ring
  rw [Fintype.sum_sigma]
  simp_rw [he]
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left (mem_univ _),ite_eq_left (mem_univ _)]
  ring

omit [DecidableEq V] in
theorem batch_load (hF : ∀ v g, (F v).load g ≤ d) (hK : ∀ v g, (K v).load g ≤ d)
    (g : G) : (tasks (pairOf (source F K) (target F K)) univ g).card ≤
      Fintype.card V * (2*d) := by
  rw [tasks,card_filter,Fintype.sum_sigma]
  have hh (v) :
      (∑ a : (F v).Index ⊕ (K v).Index,
        if g ∈ pairOf (source F K) (target F K) ⟨v,a⟩ then 1 else 0) ≤ 2*d := by
    rw [Fintype.sum_sum_type]
    have h := Nat.add_le_add (hF v g) (hK v g)
    rw [two_mul]
    unfold Flow.load tasks at h
    rw [card_filter,card_filter] at h
    exact h
  have hu := sum_le_sum (s := univ) fun v _ => hh v
  simpa only [sum_const,Nat.nsmul_eq_mul,card_univ] using hu

theorem batch_endpoint (hF : ∀ v g, (F v).load g ≤ d) (hK : ∀ v g, (K v).load g ≤ d)
    (g : G) (v : V) :
    (endpoint (pairOf (source F K) (target F K)) (pairOf Sigma.fst (fun r => p r.1))
      univ g v).card ≤ 4*d := by
  rw [endpoint,card_filter,Fintype.sum_sigma]
  have hh (u) :
      (∑ a : (F u).Index ⊕ (K u).Index,
        if g ∈ pairOf (source F K) (target F K) ⟨u,a⟩ ∧
          v ∈ pairOf Sigma.fst (fun r => p r.1) (⟨u,a⟩ : Batch F K) then 1 else 0) ≤
      (if v = u then 2*d else 0) + (if p.symm v = u then 2*d else 0) := by
    have hiff : p.symm v = u ↔ v = p u := p.symm_apply_eq
    simp only [hiff]
    by_cases h : v = u ∨ v = p u
    · have he : v ∈ ({u,p u} : Finset V) := by simpa using h
      have h' : 2*d ≤ (if v = u then 2*d else 0) + (if v = p u then 2*d else 0) := by
        rcases h with h|h <;> simp [h]
      refine le_trans ?_ h'
      rw [Fintype.sum_sum_type,two_mul]
      have h' := Nat.add_le_add (hF u g) (hK u g)
      unfold Flow.load tasks at h'
      rw [card_filter,card_filter] at h'
      simp only [pairOf,he,and_true]
      exact h'
    · simp [pairOf,not_or.mp h |>.1,not_or.mp h |>.2]
  have hu := sum_le_sum (s := univ) fun u _ => hh u
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq,ite_eq_left (mem_univ _),ite_eq_left (mem_univ _)] at hu
  exact hu.trans (by omega)

variable [Fintype G] [DecidableEq J]

/-- The bounds are independent of the number of groups. -/
theorem requests (cls : G → J) (π : Shifts cls) (Δ : G → V → ℤ) (hv : 2 ≤ Fintype.card V)
    (hzero : ∀ v, ∑ g, Δ g v = 0) (he : ∀ g, (∑ v, Δ g v) % 2 = 0)
    (hd : ∀ g v, -(d : ℤ) ≤ Δ g v ∧ Δ g v ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (x y : I → V) (i j : I → G) (sign : I → ℤ),
      (∀ r, x r ≠ y r) ∧ (∀ r, sign r = 1 ∨ sign r = -1) ∧
      (∀ r, cls (i r) ≠ cls (j r)) ∧
      (∀ g, (tasks (pairOf i j) univ g).card ≤ Fintype.card V * (2*(6*(d+1)))) ∧
      (∀ g v, (endpoint (pairOf i j) (pairOf x y) univ g v).card ≤ 4*(6*(d+1))) ∧
      ∀ g v, (∑ r, contribution x y i j sign r g v) = Δ g v := by
  obtain ⟨p,A,B,hp,ha,hb,hbound,hnet⟩ := separate_signs Δ hv hzero he hd
  choose F hF hF' hc using fun v => interclass cls π (A v) (ha v) (fun g => (hbound v g).1)
  choose K hK hK' hc' using fun v => interclass cls π (B v) (hb v) (fun g => (hbound v g).2)
  refine ⟨Batch F K,inferInstance,Sigma.fst,fun r => p r.1,source F K,target F K,polarity F K,
    fun r => hp _,?_,?_,batch_load F K hF' hK',batch_endpoint F K p hF' hK',?_⟩
  · rintro ⟨v,a|a⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro ⟨v,a|a⟩
    · exact hc v a
    · exact hc' v a
  · intro g v
    rw [net,hF,hK,hF,hK]
    exact (hnet g v).symm

end ListEFL.Schedule
end Requests

section Prune
/-! # Colouring a sparse set of copies with quotas (Section 8.2) -/
namespace ListEFL.Demands
open Finset Orientation Parity Reserve
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset C) (W : I → Finset C)
  {t u w b q s k z : ℕ}

/-- Local hypotheses, with the error on the vertex side separated
from the error on the colour side. -/
structure Near (t u w : ℕ) : Prop where
  pair : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  balance : ∀ v, deg H v = (D v).card
  supply : ∀ c, (column D c).card % 2 = 0 ∧ Fintype.card V ≤ (column D c).card + u
  vertex : ∀ v, Fintype.card C ≤ (D v).card + w
  row : ∀ i, Fintype.card C ≤ (W i).card + w
  incidence : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w

def used (R : Finset I) (f : I → C) (v : V) : Finset C :=
  (R.filter fun i => v ∈ H i).image f

def uses (R : Finset I) (f : I → C) (c : C) : Finset I :=
  R.filter fun i => f i = c

structure Legal (R : Finset I) (f : I → C) : Prop where
  row : ∀ i ∈ R, f i ∈ W i
  valid : ∀ i ∈ R, ∀ v ∈ H i, f i ∈ D v
  proper : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j

omit [Fintype V] [DecidableEq I] [Fintype I] [Fintype C] in
@[simp] theorem mem_used {R : Finset I} {f : I → C} {v : V} {c : C} :
    c ∈ used H R f v ↔ ∃ i ∈ R, v ∈ H i ∧ f i = c := by
  simp [used,and_assoc]

omit [Fintype I] [DecidableEq I] in
theorem full_bound (R : Finset I) (f : I → C) (hq : 0 < q) (hsize : R.card ≤ q*s) :
    (univ.filter fun c => q ≤ (uses R f c).card).card ≤ s := by
  let B := univ.filter fun c => q ≤ (uses R f c).card
  have h := sum_le_sum (s := B) fun c hc => show q ≤ (R.filter fun j => f j = c).card
    from (mem_filter.mp hc).2
  rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm,sum_card_fiberwise_eq_card_filter] at h
  exact Nat.le_of_mul_le_mul_left (h.trans ((card_filter_le _ _).trans hsize)) hq

omit [DecidableEq I] in
theorem available (h : Near H D W t u w) (R : Finset I) (f : I → C)
    (hb : ∀ x, degree H R x ≤ b) (hq : 0 < q) (hsize : R.card ≤ q*s)
    (hroom : 3*w + 2*b + s < Fintype.card C) (i : I) :
    ∃ c ∈ W i, (∀ v ∈ H i, c ∈ D v ∧ c ∉ used H R f v) ∧ (uses R f c).card < q := by
  let B := univ.filter fun c => q ≤ (uses R f c).card
  let X v := (D v)ᶜ ∪ used H R f v
  have hX (v) : (X v).card ≤ w+b := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans (hb v)))
    rw [card_compl]
    have := h.vertex v
    omega
  obtain ⟨x,y,_,he⟩ := card_eq_two.mp (h.pair i)
  let U := X x ∪ X y ∪ B
  have hU : U.card < (W i).card := by
    have hh := (card_union_le (X x ∪ X y) B).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (hX x) (hX y)))
        (full_bound R f hq hsize))
    have := h.row i
    unfold U
    omega
  obtain ⟨c,hc,hcu⟩ := not_subset.mp (fun hsub : W i ⊆ U => hU.not_ge (card_le_card hsub))
  simp only [U,X,B,mem_union,mem_compl,mem_filter,mem_univ,true_and,not_or,not_not,not_le] at hcu
  refine ⟨c,hc,?_,hcu.2⟩
  rw [he]
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · exact hcu.1.1
  · rw [mem_singleton.mp hv]
    exact hcu.1.2

/-- The quota bound and the vertex degree bound are independent. -/
theorem quota (h : Near H D W t u w) (R : Finset I)
    (hb : ∀ x, degree H R x ≤ b) (hq : 0 < q) (hsize : R.card ≤ q*s)
    (hroom : 3*w + 2*b + s < Fintype.card C) :
    ∃ f, Legal H D W R f ∧ ∀ c, (uses R f c).card ≤ q := by
  induction R using Finset.induction_on with
  | empty =>
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
    exact ⟨fun _ => c,by constructor <;> simp,by simp [uses]⟩
  | @insert i R hi ih =>
    have hsub := subset_insert i R
    have hb' (x) : degree H R x ≤ b :=
      (card_le_card (filter_subset_filter _ hsub)).trans (hb x)
    have hr := (card_le_card hsub).trans hsize
    obtain ⟨f,hf,hf'⟩ := ih hb' hr
    obtain ⟨c,hc,hv,hu⟩ := available H D W h R f hb' hq hr hroom i
    let g := Function.update f i c
    have hgi : g i = c := Function.update_self ..
    have hgj (j) (hj : j ∈ R) : g j = f j :=
      Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    have hdiff (j) (hj : j ∈ R) (v) (hvi : v ∈ H i) (hvj : v ∈ H j) : g i ≠ g j := by
      rw [hgi,hgj _ hj]
      exact fun e => (hv v hvi).2 ((mem_used H).mpr ⟨j,hj,hvj,e.symm⟩)
    refine ⟨g,⟨?_,?_,?_⟩,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hgi.symm ▸ hc
      · rw [hgj j hj]; exact hf.row j hj
    · intro j hj v hvj
      rcases mem_insert.mp hj with rfl|hj
      · rw [hgi]; exact (hv v hvj).1
      · rw [hgj j hj]; exact hf.valid j hj v hvj
    · rintro j hj l hl hjl ⟨v,hvl⟩
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hvl
      rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hl with rfl|hl'
      · exact (hjl rfl).elim
      · exact hdiff _ hl' v h₁ h₂
      · exact (hdiff _ hj' v h₂ h₁).symm
      · rw [hgj j hj',hgj l hl']
        exact hf.proper j hj' l hl' hjl ⟨v,hvl⟩
    · intro d
      have he : uses R g d = uses R f d := filter_congr fun j hj => by rw [hgj j hj]
      unfold uses at he ⊢
      rw [filter_insert,he,hgi]
      split
      · subst d
        exact (card_insert_le _ _).trans hu
      · exact hf' d

end ListEFL.Demands
end Prune
