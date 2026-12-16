module

public import ListEFL.BalancedSlots
public import ListEFL.UniformDense
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

section MixedScale
/-! # Uniform choice of the parameters in Lemma 10.2 -/
namespace ListEFL.LastGraph
open Finset Orientation Demands Parity Reserve
variable {m N t F d B s k : ℕ}

def scale (s d : ℕ) := 256*((64*s*s)*(64*s*s)) + 100*d + 4*s + 4

theorem choose (hB : 8*B ≤ s) (hs : 0 < s) (hd : d ≤ s)
    (ht : 0 < t) (ht' : t ≤ F)
    (hg : N ≤ d*k) (hN : t*m ≤ N) (hN' : N ≤ t*m+F)
    (he : scale s d * F ≤ N) :
    64*F ≤ k ∧ N ≤ 2*t*m ∧ B ≤ m ∧
    B*(2*(m/s)) ≤ m ∧ B*(2*(N/s)+F) ≤ t*m ∧
    F/t ≤ 2*(m/s) ∧ F ≤ 2*(N/s) ∧ m ≤ s*(2*(m/s)) ∧ N ≤ s*(2*(N/s)) ∧
    16*((64*s*s)*(64*s*s))*(8*F) ≤ t*m := by
  have hF : 0 < F := ht.trans_le ht'
  have hx : 4*s*F + 4*F ≤ N := (Nat.mul_le_mul_right F
    (by unfold scale; omega : 4*s+4 ≤ scale s d) |>.trans he) |>.trans' (by
      rw [Nat.add_mul])
  have hn : N ≤ 2*t*m := by linarith only [hN',hx,Nat.zero_le (4*s*F)]
  have hNs : s*F ≤ t*m := by linarith only [hN',hx,Nat.zero_le F,Nat.zero_le (s*F)]
  have hm := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left s ht').trans (hNs.trans (Nat.mul_comm t m).le)) ht
  have hsn := hm.trans ((Nat.le_mul_of_pos_left m ht).trans hN)
  have hdp : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,zero_mul] at hg
    omega
  have hk : 64*F ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ hdp
    have := (Nat.mul_le_mul_right F (by unfold scale; omega : 64*d ≤ scale s d)).trans
      (he.trans hg)
    linarith only [this]
  have hv : m ≤ s*(2*(m/s)) := by
    linarith only [(Scale.split_scale hs hm).2]
  have hw : N ≤ s*(2*(N/s)) := by
    linarith only [(Scale.split_scale hs hsn).2]
  refine ⟨hk,hn,by omega,?_,?_,?_,?_,hv,hw,?_⟩
  · linarith only [(Nat.mul_le_mul_right (m/s) hB).trans (Nat.mul_div_le _ _),
      Nat.zero_le (B*(m/s))]
  · have hb := (Nat.mul_le_mul_right (N/s) hB).trans (Nat.mul_div_le _ _)
    have hb' := (Nat.mul_le_mul_right F hB).trans hNs
    linarith only [hb,hb',hn,Nat.zero_le (t*m)]
  · apply Nat.le_of_mul_le_mul_left _ hs
    apply le_trans _ hv
    apply Nat.le_of_mul_le_mul_right _ ht
    exact (Nat.mul_assoc _ _ _).le.trans ((Nat.mul_le_mul_left s (Nat.div_mul_le_self _ _)).trans
      (hNs.trans (Nat.mul_comm t m).le))
  · exact Nat.le_of_mul_le_mul_left (hNs.trans (hN.trans hw)) hs
  · have hh := (Nat.mul_le_mul_right F
      (by unfold scale; omega : 256*((64*s*s)*(64*s*s)) ≤ scale s d)).trans he
    linarith only [hh,hn]

end ListEFL.LastGraph
end MixedScale

section LastGraph
/-! # Lemma 10.2 with a single local error bound -/
namespace ListEFL.LastGraph
open Finset Orientation Demands Parity Reserve
variable {I V B C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  {d t N k F R s : ℕ}

def common (i : I) := univ.filter fun c => e c ∈ L i

/-- The quantity F is the additive error in colour units. On the vertex
side it pays t units per missing vertex or extra owner. The quantity
M in Lemma 10.2 is the size of B plus twice k. -/
structure Conditions (t N d k F : ℕ) : Prop where
  pairs : ∀ i, (H i).card = 2
  cap : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t
  order : t*Fintype.card V ≤ N
  order' : N ≤ t*Fintype.card V+F
  small : t ≤ F
  size : Fintype.card B+2*k ≤ N
  size' : N ≤ Fintype.card B+2*k+F
  gap : N ≤ d*k
  degree : ∀ v, t*(Fintype.card V-1) ≤ deg H v+F
  owners : ∀ c, t*(univ.filter fun v => c ∈ P v).card ≤ F
  privateSize : ∀ v, k ≤ (P v).card+F ∧ (P v).card ≤ k+F
  disjoint : ∀ v c, e c ∉ P v
  overlap : ∀ i, ∀ v ∈ H i, ∀ w ∈ H i, v ≠ w → (P v ∩ P w).card ≤ F
  column : ∀ c, (column D c).card % 2 = 0 ∧ t*(column D c)ᶜ.card ≤ F
  vertex : ∀ v, Fintype.card B ≤ (D v).card+F
  privateRow : ∀ i, ∀ v ∈ H i, (P v \ L i).card ≤ F
  commonRow : ∀ i, Fintype.card B ≤ (common L e i).card + F
  privateInc : ∀ v, ∀ c ∈ P v, (univ.filter fun i => v ∈ H i ∧ c ∉ L i).card ≤ F
  commonInc : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ e c ∉ L i).card ≤ F
  surplus : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card)

theorem degrees (h : Conditions H D P L e t N d k F) (v) :
    N ≤ deg H v + 3*F ∧ deg H v ≤ N := by
  have h₁ := h.degree v
  rw [Nat.mul_sub,Nat.mul_one] at h₁
  have h₂ := h.order'
  have h₃ := h.small
  have h₄ := sum_le_sum (s := univ) fun y _ => cap H h.cap univ v y
  rw [degree_sum H univ h.pairs,sum_const,Nat.nsmul_eq_mul,card_univ,Nat.mul_comm] at h₄
  exact ⟨by omega,h₄.trans h.order⟩

theorem private_bounds (h : Conditions H D P L e t N d k F)
    (ht : 0 < t) (hk : 64*F ≤ k) :
    Private.Bounds H P L t (F/t) F F F (k-F) := by
  have ht' := h.small
  refine ⟨h.pairs,h.cap,by omega,?_,?_,h.privateRow,h.privateInc,h.overlap,?_⟩
  · intro v
    have := (h.privateSize v).1
    omega
  · intro c
    exact (Nat.le_div_iff_mul_le ht).mpr ((Nat.mul_comm _ _).le.trans (h.owners c))
  · have := (Nat.mul_le_mul_left t (Nat.sub_le (F/t) 1)).trans (Nat.mul_div_le _ _)
    omega

theorem complete (hR : Scale.Works R t) (ht : 0 < t) (hs : 0 < s)
    (hr : 8*R ≤ s) (hd : d ≤ s)
    (h : Conditions H D P L e t N d k F) (he : scale s d * F ≤ N) :
    Result H D P L e := by
  classical
  obtain ⟨hk,hN',hm,hu,hw,hF,hF',hu',hw',hc⟩ := choose hr hs hd ht h.small h.gap h.order h.order' he
  have ha := hR V N _ _ F hm hu hw (h.order.trans (Nat.le_add_right _ _)) h.order'
  have hsize := h.size
  have hsize' := h.size'
  have ht' := h.small
  have hgap := h.gap.trans (Nat.mul_le_mul_right _ hd)
  refine mixed_uniform H D (common L e) P L e ha (private_bounds H D P L e h ht hk)
    (fun i c hc => (mem_filter.mp hc).2) h.disjoint
    (k := N-Fintype.card B) (by omega) ht h.order hN' (E := 8*F) (by omega)
    ?_ ?_ h.surplus ?_ ?_ ?_ hs ?_ hu' hw' (by omega) hc
  · intro v
    obtain ⟨h₁,h₂⟩ := degrees H D P L e h v
    have := h.vertex v
    exact ⟨by omega,h₂,by omega⟩
  · intro v
    obtain ⟨h₁,h₂⟩ := degrees H D P L e h v
    obtain ⟨h₃,h₄⟩ := h.privateSize v
    have := h.vertex v
    have := card_le_univ (D v)
    constructor <;> omega
  · intro c
    have hu₀ := (Nat.le_div_iff_mul_le ht).mpr
      ((Nat.mul_comm _ _).le.trans (h.column c).2)
    rw [card_compl] at hu₀
    have := hu₀.trans hF
    exact ⟨(h.column c).1,by omega⟩
  · intro i
    exact (h.commonRow i).trans (Nat.add_le_add_left hF' _)
  · intro v c hv
    simpa [common] using (h.commonInc v c hv).trans hF'
  · exact hgap.trans (Nat.mul_le_mul_left _ (by omega))

/-- Uniform finite form of Lemma 10.2. The local tolerance depends on
the reciprocal private gap d, uniformly in t. -/
theorem uniform (hD : Scale.Designs) (d : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (t N k F : ℕ), 0 < t → R*F ≤ N →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V]
      [Fintype B] [DecidableEq B] [DecidableEq C]
      (H : I → Finset V) (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C),
      Conditions H D P L e t N d k F → Result H D P L e := by
  obtain ⟨B,_,hB⟩ := Scale.uniform hD
  refine ⟨scale (8*B+d+1) d,by unfold scale; omega,?_⟩
  intro t N k F ht he I V A C _ _ _ _ _ _ H D P L e h
  exact complete H D P L e (hB t ht) ht (by omega) (by omega) (by omega) h he

end ListEFL.LastGraph
end LastGraph

section SlotColour
/-! # From the repaired matchings to a full common and private colouring -/
namespace ListEFL.LastGraph
open Finset Orientation Reserve Parity Demands SlotGrid
variable {I V B C : Type} [Fintype I] [Fintype V] [DecidableEq V]
  [Fintype B] [DecidableEq B] [DecidableEq C] (H : I → Finset V)
  (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
  {d t N k F r l a j b K X : ℕ}

/-- The number of slots is t r² l. X is the guaranteed size of a cell
after the extra positions that do not correspond to vertices are lost. -/
structure Costs (m g t k F r l a j b K X : ℕ) : Prop where
  side : 0 < r
  height : 0 < l
  large : 64*F ≤ k
  margin : 0 < K
  embed : m ≤ r*r*l
  cells : r*r*l+X ≤ m+l
  padding : t*(r*r*l) ≤ t*m+t*(r*r)
  room : g+k+b+2*r*l*t ≤ t*(r*r*l)
  few : m*(t*(r*r)+5*F) ≤ (j+1)*b
  first : 4*(g*(t*(r*r)+5*F)) ≤ k*K
  second : 2*(g*(t*(r*r)+5*F))*m ≤ k*K*K
  high : 2*(m*(2*K)) ≤ (b+1)*a
  path : 3*(t*a + (3*F+(b+1+2*K)+F)) + F + 2*t*j < t*X
  cut : 2*(3*(8*F)) + 2*(3*F+(b+1+2*K)) ≤ t*X

set_option maxHeartbeats 900000 in
theorem from_costs (h : Conditions H D P L e t N d k F) (ht : 0 < t)
    (p : Costs (Fintype.card V) (Fintype.card B) t k F r l a j b K X) :
    Result H D P L e := by
  classical
  let _ : NeZero r := ⟨p.side.ne'⟩
  let _ : NeZero l := ⟨p.height.ne'⟩
  have hcard : Fintype.card (Label t r l) = t*(r*r*l) := by
    simp [Label,SlotGrid.Group,Nat.mul_assoc]
  let π : V ↪ SlotGrid.Group r l := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa [SlotGrid.Group,Nat.mul_assoc] using p.embed))
  obtain ⟨m,hm⟩ := label_copies H h.pairs h.cap
  let s := slot H π m
  let T := spare t r l
  let R := univ.filter fun i => s i ∈ T
  let W := common L e
  have hs := proper H π m h.pairs hm
  have hframe : Frame H s R X := frame H π m h.pairs p.cells
  have hD (v) : t*Fintype.card V ≤ deg H v + 3*F := h.order.trans (degrees H D P L e h v).1
  have hd (v) : Fintype.card (Label t r l) ≤ deg H v + (t*(r*r)+3*F) := by
    rw [hcard]
    have := p.padding
    have := hD v
    omega
  have hx (v) (c) (hc : c ∈ D v) : (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ F := by
    simpa [W,common] using h.commonInc v c hc
  have ht' := h.small
  have hk := p.large
  have hT : Fintype.card B+k+b+T.card ≤ Fintype.card (Label t r l) := by
    rw [hcard]
    exact (Nat.add_le_add_left spare_size _).trans p.room
  have he : t*(r*r)+3*F+2*F = t*(r*r)+5*F := by omega
  obtain ⟨f,hi,hf,hc,hv⟩ := OpenSlots.choose H D W s T hs h.cap hd
    (fun c => (h.column c).2) hx hT (j := j) (by rw [he]; exact p.few)
    (by omega) p.margin (by rw [he]; exact p.first) (by rw [he]; exact p.second)
  have h₀ := Repair.initial H D W s R f T hs (fun i => by simp [R]) hi hf hc hv b
  obtain ⟨M,U,h₁⟩ := h₀.repair h.pairs h.cap hD hx h.column p.high p.path hframe
  have hu (v) : degree H U v ≤ b+1+2*K := (Nat.le_add_right _ _).trans (h₁.budget v)
  refine Demands.finish H D W P L e (R \ U) (private_bounds H D P L e h ht hk)
    (fun i c hc => (mem_filter.mp hc).2) h.disjoint (E := 8*F) (by omega) ?_
    h.surplus (Repair.cuts h.pairs h.cap hD hu hframe p.cut) h₁.partial
  intro v
  obtain ⟨h₁,h₂⟩ := degrees H D P L e h v
  obtain ⟨h₃,h₄⟩ := h.privateSize v
  have := h.vertex v
  have := h.size
  have := h.size'
  have := card_le_univ (D v)
  constructor <;> omega

end ListEFL.LastGraph
end SlotColour

section SlotBounds
/-! # Integral parameter bounds for the cyclic construction -/
namespace ListEFL.LastGraph
variable {d r l t m k N g F E Q X A j : ℕ}

theorem gap_size (hd : 0 < d) (hr : 16*d ≤ r) (hA : 128*(r*r) ≤ A)
    (hX : 0 < X) (hQ : Q = A*(16*A)) (hj : j = 16*A*X) (hm : Q*X ≤ m) :
    16*d*j ≤ m ∧ A*j ≤ m ∧ r*r ≤ j := by
  have hr' : 0 < r := by omega
  have h' : r ≤ r*r := Nat.le_mul_of_pos_right _ hr'
  have hh : A*j ≤ m := by rw [hj,← Nat.mul_assoc,← hQ]; exact hm
  have hA' : r*r ≤ j := by
    have := Nat.le_mul_of_pos_right (16*A) hX
    omega
  exact ⟨(Nat.mul_le_mul_right j (by omega : 16*d ≤ A)).trans hh,hh,hA'⟩

theorem labels_room (hd : 0 < d) (hr : 16*d ≤ r)
    (hg : g+2*k ≤ N) (hk : N ≤ d*k)
    (hm : t*m ≤ N) (hn : N ≤ t*m+F)
    (hl : r*r*l ≤ m+r*r) (hj : 16*d*j ≤ m) (hj' : r*r ≤ j)
    (hF : 64*F ≤ k) (h₀ : m ≤ r*r*l) :
    g+k+t*j+2*r*l*t ≤ t*(r*r*l) := by
  have hd' : 1 ≤ d := hd
  have h₁ : 16*(t*j) ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [(Nat.mul_le_mul_left t hj).trans (hm.trans hk)]
  have h₂ : 16*(2*r*l*t) ≤ 4*k := by
    have h' : j ≤ m := (Nat.le_mul_of_pos_left _ (by omega : 0 < 16*d)).trans hj
    have h₂' := Nat.mul_le_mul_right (r*l*t) hr
    have h₃ := Nat.mul_le_mul_left t (by omega : r*r*l ≤ 2*m)
    apply Nat.le_of_mul_le_mul_left _ hd
    linarith only [h₂',h₃,hm.trans hk]
  have h₃ := Nat.mul_le_mul_left t h₀
  omega

theorem energy (hd : 0 < d) (ht : 0 < t)
    (hg : g+2*k ≤ N) (hk : N ≤ d*k) (hQ : 0 < Q)
    (he : 4*Q*d*E ≤ t*X) (hm : m ≤ 2*(Q*X)) (hj : X ≤ j) :
    m*E ≤ (j+1)*(t*j) ∧ 4*(g*E) ≤ k*(t*X) ∧ 2*(g*E)*m ≤ k*(t*X)*(t*X) := by
  have hn : g ≤ d*k := by omega
  have h₁ : 4*d*E ≤ t*X := (show 4*d*E ≤ 4*Q*d*E by
    linarith only [Nat.le_mul_of_pos_left (d*E) hQ]).trans he
  have h₂ : 4*Q*E ≤ t*X := (show 4*Q*E ≤ 4*Q*d*E by
    linarith only [Nat.le_mul_of_pos_left (Q*E) hd]).trans he
  refine ⟨?_,?_,?_⟩
  · have h' := Nat.mul_le_mul_right E hm
    have h'' := Nat.mul_le_mul_right X h₂
    have h₃ := Nat.mul_le_mul (show X ≤ j+1 by omega) (Nat.mul_le_mul_left t hj)
    linarith only [h',h'',h₃,Nat.zero_le (t*X*X)]
  · linarith only [Nat.mul_le_mul_right E hn,Nat.mul_le_mul_left k h₁]
  · have h' := Nat.mul_le_mul_right (2*E) (Nat.mul_le_mul hn hm)
    have h'' := Nat.mul_le_mul_right (k*X) he
    have h₃ := Nat.le_mul_of_pos_left (k*(t*X)*X) ht
    linarith only [h',h'',h₃]

theorem height (hr : 0 < r) (hl : l = m/(r*r)+1)
    (hA : 128*(r*r) ≤ A) (hm : A*j ≤ m) (hj : r*r ≤ j) :
    m ≤ r*r*l ∧ r*r*l ≤ m+r*r ∧ r*r*l+64*j ≤ m+l := by
  have hr' := Nat.mul_pos hr hr
  have h₀ := Nat.lt_mul_div_succ m hr'
  have h₁ := Nat.mul_div_le m (r*r)
  have h₂ : 128*j ≤ m/(r*r) := (Nat.le_div_iff_mul_le hr').mpr
    (by linarith only [(Nat.mul_le_mul_right j hA).trans hm])
  subst l
  rw [Nat.mul_succ] at h₀ ⊢
  omega

theorem quotas (hQ : Q = A*(16*A)) (hj : j = 16*A*X) (hm : m ≤ 2*(Q*X))
    (hX : X ≤ j) (hf : F ≤ t*X) (hf' : 0 < F) :
    2*(m*(2*(t*X))) ≤ (t*j+1)*j ∧
    3*(t*j+(3*F+(t*j+1+2*(t*X))+F))+F+2*t*j < t*(64*j) ∧
    2*(3*(8*F))+2*(3*F+(t*j+1+2*(t*X))) ≤ t*(64*j) := by
  have hh := Nat.mul_le_mul_left t hX
  refine ⟨?_,?_,?_⟩
  · rw [hQ] at hm
    rw [hj]
    linarith only [Nat.mul_le_mul_right (t*X) hm,Nat.zero_le (A*X),Nat.zero_le (t*A*A*X*X)]
  · linarith only [hh,hf,hf']
  · linarith only [hh,hf,hf']

def tolerance (r Q d : ℕ) := 16*Q*(Q*d*(r*r+5))+64*d+2*Q+2

theorem tiny (hd : 0 < d) (hQ : 0 < Q)
    (ht : 0 < t) (ht' : t ≤ F) (hk : N ≤ d*k)
    (hn : N ≤ t*m+F) (hF : tolerance r Q d * F ≤ N) :
    64*F ≤ k ∧ Q ≤ m ∧ 4*Q*d*(t*(r*r)+5*F) ≤ t*(m/Q) := by
  have hg := (Nat.mul_le_mul_right F (by unfold tolerance; omega : 64*d ≤ tolerance r Q d)).trans
    (hF.trans hk)
  have h₀ := (Nat.mul_le_mul_right F (by unfold tolerance; omega : 2*Q+2 ≤ tolerance r Q d)).trans hF
  rw [Nat.add_mul] at h₀
  have hm : Q ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ ht
    linarith only [h₀,hn,Nat.mul_le_mul_left Q ht',Nat.zero_le F,Nat.zero_le (t*m)]
  have h₁ := (Nat.mul_le_mul_right F (by unfold tolerance; omega :
    16*Q*(Q*d*(r*r+5)) ≤ tolerance r Q d)).trans hF
  have h₂ := Nat.mul_le_mul_left t (Scale.split_scale hQ hm).2
  have h₃ : t*(r*r)+5*F ≤ (r*r+5)*F := by
    linarith only [Nat.mul_le_mul_right (r*r) ht']
  refine ⟨Nat.le_of_mul_le_mul_left (by linarith only [hg]) hd,hm,?_⟩
  refine (Nat.mul_le_mul_left (4*Q*d) h₃).trans ?_
  apply Nat.le_of_mul_le_mul_left _ hQ
  linarith only [h₀,h₁,h₂,hn,Nat.zero_le (2*Q*F)]

end ListEFL.LastGraph
end SlotBounds

section PrivateGap
/-! # Unconditional common and private colouring for every fixed private gap -/
namespace ListEFL.LastGraph
open Finset Demands

set_option maxHeartbeats 1000000 in
theorem costs (d : ℕ) (hd : 0 < d) :
    ∃ R : ℕ, 0 < R ∧ ∀ (m g t N k F : ℕ), 0 < t → t ≤ F → R*F ≤ N →
      t*m ≤ N → N ≤ t*m+F → g+2*k ≤ N → N ≤ d*k →
      ∃ r l a j b K X, Costs m g t k F r l a j b K X := by
  let r := 16*d
  let A := 128*(r*r)
  let Q := A*(16*A)
  have hr : 0 < r := by unfold r; positivity
  have hA : 0 < A := by unfold A; positivity
  have hQ : 0 < Q := by unfold Q; positivity
  refine ⟨tolerance r Q d,by unfold tolerance; omega,?_⟩
  intro m g t N k F ht ht' hF hm hn hg hk
  let X := m/Q
  let j := 16*A*X
  let l := m/(r*r)+1
  obtain ⟨h₁,h₂,h₃⟩ := tiny hd hQ ht ht' hk hn hF
  have hX : 0 < X := Nat.div_pos h₂ hQ
  obtain ⟨hm₁,hm₂⟩ := Scale.split_scale hQ h₂
  have hj : X ≤ j := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨h₄,h₅,h₆⟩ := gap_size hd (le_refl r) (le_refl A) hX
    (show Q = A*(16*A) from rfl) (show j = 16*A*X from rfl) hm₁
  obtain ⟨hl,hl',hcell⟩ := height hr (show l = m/(r*r)+1 from rfl) (le_refl A) h₅ h₆
  have hroom := labels_room hd (le_refl r) hg hk hm hn hl' h₄ h₆ h₁ hl
  obtain ⟨h₇,h₈,h₉⟩ := energy hd ht hg hk hQ h₃ hm₂ hj
  have hf : F ≤ t*X := (show F ≤ t*(r*r)+5*F by omega).trans
    ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*Q*d)).trans h₃)
  obtain ⟨hu,hp,hc⟩ := quotas (show Q = A*(16*A) from rfl) (show j = 16*A*X from rfl)
    hm₂ hj hf (ht.trans_le ht')
  have hpad := Nat.mul_le_mul_left t hl'
  rw [Nat.mul_add t m (r*r)] at hpad
  exact ⟨r,l,j,j,t*j,t*X,64*j,hr,Nat.succ_pos _,h₁,Nat.mul_pos ht hX,hl,hcell,hpad,hroom,
    h₇,h₈,h₉,hu,hp,hc⟩

/-- Lemma 10.2 in finite integer units. No bound on t and no external
matching or design theorem is required. The number of private colours
at a vertex is within F of k, with k at least N/d. -/
theorem private_gap (d : ℕ) (hd : 0 < d) :
    ∃ R : ℕ, 0 < R ∧ ∀ (t N k F : ℕ), 0 < t → R*F ≤ N →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V]
      [Fintype B] [DecidableEq B] [DecidableEq C]
      (H : I → Finset V) (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C),
      Conditions H D P L e t N d k F → Result H D P L e := by
  obtain ⟨R,hr,h⟩ := costs d hd
  refine ⟨R,hr,?_⟩
  intro t N k F ht he I V B C _ _ _ _ _ _ H D P L e h₀
  obtain ⟨r,l,a,j,b,K,X,hp⟩ := h _ _ _ _ _ _ ht h₀.small he
    h₀.order h₀.order' h₀.size h₀.gap
  exact from_costs H D P L e h₀ ht hp

end ListEFL.LastGraph
end PrivateGap
