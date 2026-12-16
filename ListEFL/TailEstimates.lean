module

public import ListEFL.WorkingLists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section TailGeometry
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

theorem num_verts : Xᶜ.card + X.card = n := by
  rw [add_comm,card_add_card_compl,Fintype.card_fin]

theorem pair_view (i : ↥(remaining P X)) : (view P X i).card = 2 := by
  have he : (view P X i).image Subtype.val = P.edges i := by
    ext x
    exact ⟨fun h => by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact (view_mem P X _ _).mp hx,fun h => mem_image.mpr
        ⟨⟨x,view_lift P X i h⟩,(view_mem P X _ _).mpr h,rfl⟩⟩
  rw [← card_image_of_injective _ Subtype.val_injective,he]
  exact (mem_filter.mp (mem_filter.mp i.2).1).2

theorem pair_cap (x y : ↥Xᶜ) (hne : x ≠ y) :
    (univ.filter fun i => x ∈ view P X i ∧ y ∈ view P X i).card ≤ t := by
  refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans
    (P.codeg x y (fun he => hne (Subtype.ext he)))
  intro i hi
  obtain ⟨_,hx,hy⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(view_mem P X _ _).mp hx,(view_mem P X _ _).mp hy⟩

theorem tail_star (x : ↥Xᶜ) :
    star P.edges (remaining P X) x = localRows P X x := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,hx⟩ := mem_star.mp hi
    obtain ⟨hg,hd⟩ := mem_filter.mp hi
    refine mem_sdiff.mpr ⟨mem_star.mpr ⟨hg,hx⟩,fun h => ?_⟩
    obtain ⟨y,hy,hp⟩ := mem_biUnion.mp h
    exact disjoint_left.mp hd (by rw [P.edge_eq_pair hp];simp) hy
  · intro hi
    obtain ⟨y,hy⟩ := has_receiver P X hi
    obtain ⟨hg,hx⟩ := mem_star.mp (mem_sdiff.mp hi).1
    refine mem_star.mpr ⟨mem_filter.mpr ⟨hg,?_⟩,hx⟩
    rw [P.edge_eq_pair hy]
    have h₁ := mem_compl.mp x.2
    have h₂ := (mem_sdiff.mp y.2).2
    simp [h₁,h₂]

theorem tail_sum (x : ↥Xᶜ) (p : P.Row → ℕ) :
    (∑ i ∈ univ.filter (fun i => x ∈ view P X i), p i.val) =
      ∑ i ∈ localRows P X x, p i := by
  rw [← tail_star,sum_filter,star,sum_filter]
  simp_rw [view_mem]
  exact sum_coe_sort (remaining P X) (fun i => if x.val ∈ P.edges i then p i else 0)

theorem degree_eq (x : ↥Xᶜ) :
    deg (view P X) x = (localRows P X x).card := by
  simpa [deg] using tail_sum P X x (fun _ => 1)

def ceiling (X : Finset (Fin n)) (t : ℕ) := t*(Xᶜ.card - 1)

theorem degree_bounds (x : ↥Xᶜ) :
    deg (view P X) x ≤ ceiling X t ∧ ceiling X t ≤ deg (view P X) x + gap P x := by
  rw [degree_eq]
  have h₀ := grouped P X x (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at h₀
  have hs : univ.erase x.val \ X = Xᶜ.erase x.val := by ext; simp [and_comm]
  have hu := sum_le_sum (s := univ.erase x.val \ X) fun y _ => P.pairRows_card x y
  rw [← h₀,sum_const,smul_eq_mul,hs,card_erase_of_mem x.2,mul_comm] at hu
  refine ⟨hu,?_⟩
  have hn := Fin.pos x.val
  have hh := local_count P X (le_refl _) (a := gap P x) (x := x)
    (by unfold gap; omega) hn
  have hc : t*n = ceiling X t + t + X.card*t := by
    have hpos : 0 < Xᶜ.card := card_pos.mpr ⟨x,x.2⟩
    unfold ceiling
    rw [← Nat.mul_succ,show (Xᶜ.card-1).succ = Xᶜ.card by omega,
      mul_comm X.card,← mul_add,num_verts]
  omega

end
end ListEFL.Earlier
end TailGeometry

section TailErrors
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

def palette (G : Finset P.Colour) : ↥G ↪ P.Colour := ⟨Subtype.val,Subtype.val_injective⟩
def priv (x : ↥Xᶜ) := R x
def model (i : P.Row) := G ∪ (P.edges i).biUnion R

theorem template_eq (i : ↥(remaining P X)) :
    Trim.template (view P X) (priv P X R) (palette P G) i = model P G R i := by
  have h₁ : univ.image (palette P G) = G := by
    ext c
    exact ⟨fun h => by obtain ⟨y,_,rfl⟩ := mem_image.mp h; exact y.2,
      fun h => mem_image.mpr ⟨⟨c,h⟩,mem_univ _,rfl⟩⟩
  rw [Trim.template,h₁,model]
  congr 1
  ext c
  constructor
  · intro hc
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨x,(view_mem P X i x).mp hx,hy⟩
  · intro hc
    obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hc
    exact mem_biUnion.mpr ⟨⟨x,view_lift P X i hx⟩,(view_mem P X _ _).mpr hx,hy⟩

theorem local_model (x : Fin n) :
    (∑ i ∈ localRows P X x, distance (L i) (model P G R i)) = localError P G R L X x := by
  rw [grouped,localError]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i hi => ?_
  rw [model,P.edge_eq_pair hi]
  simp [union_assoc]

theorem tail_errors (x : ↥Xᶜ) :
    Working.errors (view P X) (priv P X R) (lists P X L) (palette P G) x +
    Working.extraMass (view P X) (priv P X R) (lists P X L) (palette P G) x =
    localError P G R L X x := by
  have hout (i : ↥(remaining P X)) :
      Trim.outside (view P X) (priv P X R) (lists P X L) (palette P G) i =
        L i \ model P G R i := by
    rw [← template_eq P X G R i];rfl
  rw [Working.errors,Working.extraMass,← sum_add_distrib,← local_model,← tail_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hout,template_eq,add_comm];rfl

theorem tail_listed (ha : X ⊆ A) (x : ↥Xᶜ) (c : P.Colour) :
    (present P L A x c).card ≤
      (Immediate.listed (view P X) (lists P X L) x c).card := by
  have hs : localRows P A x ⊆ localRows P X x :=
    sdiff_subset_sdiff (Subset.refl _) (biUnion_subset_biUnion_of_subset_left _ ha)
  have he : (Immediate.listed (view P X) (lists P X L) x c).card = (present P L X x c).card := by
    have hh := tail_sum P X x (fun i => if c ∈ L i then 1 else 0)
    simp only [← sum_filter,sum_const,smul_eq_mul,mul_one,filter_filter] at hh
    exact hh
  rw [he]
  exact card_le_card (filter_subset_filter _ hs)

theorem owner_bound (c : P.Colour) :
    (Parity.column (priv P X R) c).card ≤ (Reference.owners P R c).card := by
  exact card_le_card_of_injOn Subtype.val
    (fun _ hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Subtype.val_injective.injOn

end
end ListEFL.Earlier
end TailErrors

section TailOmissions
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

theorem omitted_rows (c : P.Colour) :
    ((graphRows P.edges univ).filter fun i => c ∉ P.lists i).card ≤ omitted P c := by
  let w i := if c ∈ P.lists i then 0 else (1:ℕ)
  have h (x : Fin n) : (∑ i ∈ P.graphStar x, w i) ≤
      ∑ y ∈ univ.erase x, ∑ j, if c ∈ P.position x y j then 0 else 1 := by
    rw [← P.star_partition]
    refine sum_le_sum fun y _ => ?_
    rw [P.sum_position x y (fun L => if c ∈ L then 0 else (1:ℕ))]
    exact Nat.le_add_right _ _
  have hh := sum_le_sum (s := univ) fun x _ => h x
  unfold Instance.graphStar star at hh
  simp only [sum_filter] at hh
  rw [sum_comm] at hh
  have h₁ (i) (hi : i ∈ graphRows P.edges univ) :
      (if c ∉ P.lists i then 1 else 0) ≤ ∑ x, if x ∈ P.edges i then w i else 0 := by
    rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul,(mem_filter.mp hi).2]
    by_cases hc : c ∈ P.lists i <;> simp [hc,w]
  refine le_trans ?_ hh
  have h₂ := sum_le_sum h₁
  rwa [← sum_filter,sum_const,smul_eq_mul,mul_one] at h₂

def off (c : P.Colour) := univ.filter fun i : ↥(remaining P X) => c ∉ lists P X L i

theorem off_bound (hw : Released P L W₀ b j M) {c : P.Colour} (hc : c ∉ W₀) :
    (off P X L c).card ≤ omitted P c + (2*n*j+1) := by
  have hs : (remaining P X).filter (fun i => c ∉ L i) ⊆
      ((graphRows P.edges univ).filter fun i => c ∉ P.lists i) ∪ lost P L univ W₀ c := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    by_cases h : c ∈ P.lists i
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,hc⟩,hn⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩)
  unfold off lists
  rw [restricted_card (remaining P X) (fun i => c ∉ L i)]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (omitted_rows P c) (hw.balanced_loss c)))

theorem num_edges : 2*Fintype.card ↥(remaining P X) ≤ (t*n)*n := by
  have hc : 2*n.choose 2 = n*(n-1) := by
    rw [mul_comm,Nat.choose_two_right,Nat.div_mul_cancel (Nat.two_dvd_mul_sub_one _)]
  have hs : Fintype.card ↥(remaining P X) ≤ t*n.choose 2 := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans P.few
  refine (Nat.mul_le_mul_left _ hs).trans ?_
  rw [mul_left_comm,hc,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end
end ListEFL.Earlier
end TailOmissions

section TailPromote
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

def occ (c : P.Colour) := Working.graph (view P X) (priv P X R) (lists P X L) (palette P G) c

def promote (K : ℕ) := univ.filter fun c =>
  (t*n)*n < 2*(occ P X L G R c).card + K

def outsideTotal :=
  ∑ i, (Trim.outside (view P X) (priv P X R) (lists P X L) (palette P G) i).card

def minus (x : Fin n) := R x \ Z

theorem prom_bound (hk : K < (t*n)*n)
    (he : 2*outsideTotal P X L G R ≤ p*((t*n)*n-K)) :
    (promote P X L G R K).card ≤ p := by
  have h₁ (c) (hc : c ∈ promote P X L G R K) :
      (t*n)*n-K ≤ 2*(occ P X L G R c).card := by
    have := (mem_filter.mp hc).2
    omega
  have h₂ := sum_le_sum h₁
  rw [sum_const,smul_eq_mul,← mul_sum] at h₂
  unfold outsideTotal at he
  rw [sum_cards_by_columns _ _ univ (fun _ _ => subset_univ _)] at he
  exact Nat.le_of_mul_le_mul_right (h₂.trans
    ((Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (subset_univ _))).trans he)) (Nat.sub_pos_of_lt hk)

theorem prom_listed {c : P.Colour} (hc : c ∈ promote P X L G R K) :
    2*(off P X L c).card < K := by
  have hd : Disjoint (occ P X L G R c) (off P X L c) :=
    disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2 (mem_sdiff.mp (mem_filter.mp hi).2).1
  have hh := card_le_univ (occ P X L G R c ∪ off P X L c)
  rw [card_union_of_disjoint hd] at hh
  have := num_edges P X
  have := (mem_filter.mp hc).2
  omega

theorem minus_template (i : P.Row) :
    model P (G ∪ Z) (minus P R Z) i = model P G R i ∪ Z := by
  ext c
  by_cases h : c ∈ Z <;> simp [model,minus,h]

theorem prom_outside (i : ↥(remaining P X)) :
    Trim.outside (view P X) (priv P X (minus P R Z)) (lists P X L) (palette P (G ∪ Z)) i =
      Trim.outside (view P X) (priv P X R) (lists P X L) (palette P G) i \ Z := by
  change L i \ Trim.template (view P X) (priv P X (minus P R Z)) (palette P (G ∪ Z)) i =
    (L i \ Trim.template (view P X) (priv P X R) (palette P G) i) \ Z
  rw [template_eq,template_eq,minus_template]
  ext; simp [and_assoc]

theorem prom_ceiling (hk : K ≤ (t*n)*n) (hz : Z = promote P X L G R K) (c : P.Colour) :
    2*(occ P X L (G ∪ Z) (minus P R Z) c).card + K ≤ (t*n)*n := by
  by_cases hc : c ∈ Z
  · have hh : occ P X L (G ∪ Z) (minus P R Z) c = ∅ := by
      exact eq_empty_of_forall_notMem fun i hi => by
        have := (mem_filter.mp hi).2
        rw [prom_outside] at this
        exact (mem_sdiff.mp this).2 hc
    simpa [hh] using hk
  · have hh : occ P X L (G ∪ Z) (minus P R Z) c = occ P X L G R c := by
      ext i
      simp only [occ,Working.graph,Mass.occurrences,mem_filter,prom_outside,mem_sdiff,hc,not_false_eq_true,
        and_true]
    rw [hh]
    exact le_of_not_gt fun h => hc (hz.symm ▸ mem_filter.mpr ⟨mem_univ _,h⟩)

end
end ListEFL.Earlier
end TailPromote

section TailLocal
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

def errorAt (x : ↥Xᶜ) := Working.errors (view P X) (priv P X R) (lists P X L) (palette P G) x
def extraAt (x : ↥Xᶜ) := Working.extraMass (view P X) (priv P X R) (lists P X L) (palette P G) x

theorem trim_mass (x : ↥Xᶜ) :
    extraAt P X L (G ∪ Z) (minus P R Z) x ≤ localError P G R L X x := by
  rw [← tail_errors P X L G R x]
  exact le_trans (sum_le_sum fun i _ => card_le_card
    ((prom_outside P X L G R Z i).le.trans sdiff_subset)) (Nat.le_add_left _ _)

theorem trim_error (x : ↥Xᶜ) :
    errorAt P X L (G ∪ Z) (minus P R Z) x ≤ localError P G R L X x + (t*n)*Z.card := by
  have he (i : ↥(remaining P X)) (_ : x ∈ view P X i) :
      (Trim.template (view P X) (priv P X (minus P R Z)) (palette P (G ∪ Z)) i \ L i).card ≤
      (Trim.template (view P X) (priv P X R) (palette P G) i \ L i).card + Z.card := by
    rw [template_eq,template_eq,minus_template]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro c hc
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hc
    exact (mem_union.mp hc).elim (fun h => mem_union_left _ (mem_sdiff.mpr ⟨h,hn⟩)) (mem_union_right _)
  have hb := sum_le_sum (s := univ.filter fun i => x ∈ view P X i) fun i hi =>
    he i (mem_filter.mp hi).2
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hb
  have hl : deg (view P X) x ≤ t*n :=
    (degree_bounds P X x).1.trans (Nat.mul_le_mul_left _ (by have := num_verts X;omega))
  rw [← tail_errors P X L G R x]
  exact hb.trans (Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ hl))

theorem total_outside :
    2*outsideTotal P X L G R = ∑ x, extraAt P X L G R x := by
  let W i := Trim.outside (view P X) (priv P X R) (lists P X L) (palette P G) i
  unfold extraAt Working.extraMass outsideTotal
  simp only [sum_filter]
  rw [sum_comm (s := (univ : Finset ↥Xᶜ)),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul,pair_view]

theorem total_error :
    2*outsideTotal P X L G R ≤ ∑ x : ↥Xᶜ, localError P G R L X x := by
  rw [total_outside]
  exact sum_le_sum fun x _ => by
    rw [← tail_errors P X L G R x]; exact Nat.le_add_left _ _

theorem trim_total : outsideTotal P X L (G ∪ Z) (minus P R Z) ≤ outsideTotal P X L G R := by
  exact sum_le_sum fun i _ => card_le_card
    ((prom_outside P X L G R Z i).le.trans sdiff_subset)

end
end ListEFL.Earlier
end TailLocal

section TailRevision
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

def retired (w : ℕ) := Working.retire (view P X) (priv P X R) (lists P X L) (palette P G) level w
def additions (w : ℕ) :=
  Working.extra (view P X) (priv P X R) (lists P X L) (palette P G) (retired P X L G R level w) level
def revised (w : ℕ) :=
  Working.reference (view P X) (priv P X R) (lists P X L) (palette P G)
    (retired P X L G R level w) level

def extend_sets (X : Finset (Fin n)) (V : ↥Xᶜ → Finset P.Colour) (x : Fin n) :=
  if h : x ∈ Xᶜ then V ⟨x,h⟩ else ∅

theorem extend_at (V : ↥Xᶜ → Finset P.Colour) (x : ↥Xᶜ) :
    extend_sets P X V x = V x := dite_eq_left x.2

theorem new_bound (w : ℕ)
    (he : ∀ x : ↥Xᶜ, localError P G R L X x ≤ (level x+1)*scale x) (x : ↥Xᶜ) :
    (additions P X L (G ∪ Z) (minus P R Z) level w x).card ≤ scale x := by
  have hc := Working.count (view P X) (priv P X (minus P R Z)) (lists P X L)
    (palette P (G ∪ Z)) (retired P X L (G ∪ Z) (minus P R Z) level w) level x
  exact Nat.le_of_mul_le_mul_left (hc.trans ((trim_mass P X L G R Z x).trans (he x))) (Nat.succ_pos _)

theorem disjoint_after (w : ℕ) (hd : ∀ x, Disjoint G (R x)) (x : ↥Xᶜ) :
    Disjoint (G ∪ Z) (revised P X L (G ∪ Z) (minus P R Z) level w x) := by
  refine disjoint_left.mpr fun c hc h => ?_
  rcases mem_union.mp h with h|h
  · obtain ⟨hr,hn⟩ := mem_sdiff.mp h
    exact disjoint_left.mp (hd x) ((mem_union.mp hc).resolve_right hn) hr
  · have hh := Working.not_owned (view P X) (priv P X (minus P R Z)) (lists P X L)
      (palette P (G ∪ Z)) (retired P X L (G ∪ Z) (minus P R Z) level w) level x c h
    exact hh.2 ⟨c,hc⟩ rfl

theorem change (w : ℕ) (ha : X ⊆ A)
    (he : ∀ x : ↥Xᶜ, localError P G R L X x ≤ (level x+1)*scale x)
    (hs : ∀ x, G.card+2*(R x).card ≤ M)
    (hr : ∀ x : ↥Xᶜ, 50*M+100*scale x ≤ 51*(t*n))
    (hu : ∀ x : ↥Xᶜ, x.val ∉ A → a + Z.card + scale x + σ*t ≤ u) :
    let E := additions P X L (G ∪ Z) (minus P R Z) level w
    let R' := revised P X L (G ∪ Z) (minus P R Z) level w
    Change P A X G R (fun y => Z ∪ extend_sets P X E y) (G ∪ Z) (extend_sets P X R') a u σ := by
  intro E R'
  have hh := new_bound P X L G R Z scale level w he
  refine ⟨?_,?_,?_⟩
  · intro y hy
    let x : ↥Xᶜ := ⟨y,mem_compl.mpr hy⟩
    rw [show extend_sets P X R' y = R' x from extend_at P X R' x]
    have h₁ : (R' x).card ≤ (R y).card+scale x :=
      (card_union_le _ _).trans (Nat.add_le_add (card_le_card sdiff_subset) (hh x))
    have := hs y;have := hr x
    omega
  · intro y hy c hc
    let x : ↥Xᶜ := ⟨y,mem_compl.mpr (fun h => hy (ha h))⟩
    unfold tariff Stars.weight
    rw [show extend_sets P X R' y = R' x from extend_at P X R' x]
    rw [show extend_sets P X E y = E x from extend_at P X E x,mem_union,not_or] at hc
    have h₁ : c ∈ R' x ↔ c ∈ R y := by
      change c ∈ (R y \ Z ∪ E x) ↔ _
      simp [hc.1,hc.2]
    simp [h₁,hc.1]
  · intro y hy
    let x : ↥Xᶜ := ⟨y,mem_compl.mpr (fun h => hy (ha h))⟩
    rw [show extend_sets P X E y = E x from extend_at P X E x]
    have h₁ : (Z ∪ E x).card ≤ Z.card+scale x :=
      (card_union_le _ _).trans (Nat.add_le_add_left (hh x) _)
    have := hu x hy;omega

end
end ListEFL.Earlier
end TailRevision

section TailCharge
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

theorem freq (c : P.Colour) :
    (Parity.column (past P A X g b) c).card = (names P X (doneRows P A X b) g c).card := by
  exact restricted_card Xᶜ (fun x => c ∈ used P (doneRows P A X b) g x)

theorem one_tariff {x : Fin n} (hd : Disjoint G (R' x)) (T : Finset P.Colour) :
    (G ∩ T).card + 2*(R' x ∩ T).card = ∑ c ∈ T, tariff P G R' x c := by
  have hw (c) (_ : c ∈ T) : tariff P G R' x c =
      (if c ∈ G then 1 else 0) + 2*(if c ∈ R' x then 1 else 0) := by
    by_cases hc : c ∈ G
    · have hn := disjoint_left.mp hd hc
      simp [tariff,Stars.weight,hc,hn]
    · simp [tariff,Stars.weight,hc,mul_ite]
  rw [sum_congr rfl hw,sum_add_distrib,← mul_sum,sum_ite_mem,sum_ite_mem,
    inter_comm T,inter_comm T]
  simp

theorem charge_eq (V : ↥Xᶜ → Finset P.Colour) (hd : ∀ x, Disjoint G (V x)) :
    Mass.charge V (palette P G) (past P A X g b) =
      ∑ x ∈ Xᶜ, ∑ c ∈ used P (doneRows P A X b) g x, tariff P G (extend_sets P X V) x c := by
  rw [Mass.charge,Mass.privateCost,mul_sum,← sum_add_distrib,
    ← sum_coe_sort Xᶜ (fun x => ∑ c ∈ used P (doneRows P A X b) g x, tariff P G (extend_sets P X V) x c)]
  refine sum_congr rfl fun x _ => ?_
  have ht : (Mass.taken (palette P G) (past P A X g b) x).card =
      (G ∩ past P A X g b x).card := by
    unfold Mass.taken
    change (univ.filter fun c : ↥G => c.val ∈ past P A X g b x).card = _
    rw [restricted_card G (fun c => c ∈ past P A X g b x),filter_mem_eq_inter]
  have hh : Disjoint G (extend_sets P X V x) := by rw [extend_at];exact hd x
  rw [ht,← one_tariff P G (extend_sets P X V) hh,extend_at]
  rfl

end
end ListEFL.Earlier
end TailCharge

section TailSurplus
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

theorem gap_total : (∑ x : ↥Xᶜ, gap P x) ≤ 2*missing P.edges univ t := by
  rw [sum_coe_sort,← gap_sum]
  exact sum_le_sum_of_subset (subset_univ _)

theorem absent (hp : ∀ x, pos x ≤ ξ) :
    ceiling X t * (∑ x, pos x) ≤ (∑ x, deg (view P X) x * pos x) +
      2*missing P.edges univ t*ξ := by
  have hh (x : ↥Xᶜ) (_ : x ∈ univ) :
      ceiling X t * pos x ≤ deg (view P X) x*pos x + gap P x*ξ := by
    have := Nat.mul_le_mul_right (pos x) (degree_bounds P X x).2
    rw [add_mul] at this
    exact this.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hp x)) _)
  have h := sum_le_sum hh
  rw [← mul_sum,sum_add_distrib,← sum_mul] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (gap_total P X)) _)

theorem uses_weighted (hp : Paid P A X Y L g G' R' b h r) (hm : ∀ x, level x ≤ α) :
    (∑ x, level x * (past P A X g b x).card) ≤
      2*missing P.edges univ t*α + X.card*t*(∑ x, level x) := by
  have hh (x : ↥Xᶜ) (_ : x ∈ univ) :
      level x * (past P A X g b x).card ≤ gap P x*α + X.card*t*level x := by
    have hs : (past P A X g b x).card ≤ gap P x + X.card*t :=
      (hp.pointwise x (mem_compl.mp x.2)).trans
        (Nat.add_le_add_right (by have := (scarcity P x).1;omega) _)
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ hs).trans (by
      rw [add_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (hm x)) _)
  have h' := sum_le_sum hh
  rw [sum_add_distrib,← sum_mul,← mul_sum] at h'
  exact h'.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (gap_total P X)) _)

def debit (b : ℕ) := 2*Fintype.card ↥(remaining P X) +
  Mass.charge V (palette P G') (past P A X g b) + Fintype.card ↥G'

theorem surplus (hp : Paid P A X Y L g G' (extend_sets P X V) b h r)
    (hd : ∀ x, Disjoint G' (V x))
    (hn : 0 < n) (hm : M+j = t*n) (hs : G'.card+X.card*t+j*n ≤ t*n) :
    20*debit P A X g G' V b + missing P.edges univ t + 10*(Y.card*r) ≤ 20*(Xᶜ.card*M) := by
  have hh := hp.cost
  rw [← charge_eq P A X g G' V hd] at hh
  have h₁ : t*(n-1)+t = t*n := by rw [← Nat.mul_succ,show (n-1).succ = n by omega]
  have h₂ := num_verts X
  have h₃ := Nat.mul_le_mul_left j (show Xᶜ.card ≤ n by omega)
  have h₄ : Xᶜ.card*(t*(n-1)) + G'.card ≤ Xᶜ.card*M := by
    linarith only [congrArg (Xᶜ.card * ·) h₁,congrArg (Xᶜ.card * ·) hm,
      congrArg (· * t) h₂,h₃,hs]
  unfold debit
  rw [Fintype.card_coe,Fintype.card_coe]
  omega

theorem surplus_arithmetic {N D X Y u v B C : ℕ}
    (hb : 20*B + D + 10*(Y*r) ≤ 20*C) (hx : X*d ≤ 2*D + Y*r)
    (hp : 320*(ξ + 2*α) ≤ N) (hs : 640*t*v ≤ N*d)
    (hu : u ≤ 2*D*α + X*t*v) :
    B + (C-B) ≤ C ∧ 4*(2*D*ξ + 2*u) ≤ N*(C-B) := by
  have hh : D + 10*(Y*r) ≤ 20*(C-B) := by omega
  have h₁ := Nat.mul_le_mul_left D hp
  have h₂ := Nat.mul_le_mul_left X hs
  have h₃ := Nat.mul_le_mul_left N hx
  have h₄ := Nat.mul_le_mul_left N hh
  exact ⟨by omega,by linarith only [h₁,h₂,h₃,h₄,hu,Nat.zero_le (N*Y*r)]⟩

theorem adequate (ps : Split P A X Y L M a d)
    (hp : Paid P A X Y L g G' (extend_sets P X V) b h r)
    (hd : ∀ x, Disjoint G' (V x))
    (hn : 0 < n) (hm : M+j = t*n) (hs : G'.card+X.card*t+j*n ≤ t*n)
    (hr : d ≤ r) (hmax : ∀ x, level x ≤ α)
    (hξ : 320*(ξ+2*α) ≤ t*n)
    (hα : 640*t*(∑ x, level x) ≤ t*n*d) :
    ∃ slack, debit P A X g G' V b + slack ≤ Xᶜ.card*M ∧
      4*(2*missing P.edges univ t*ξ + 2*(∑ x, level x * (past P A X g b x).card)) ≤ t*n*slack := by
  have hx : X.card*d ≤ 2*missing P.edges univ t + Y.card*r := by
    rw [← card_sdiff_add_card_eq_card ps.light,add_mul]
    exact Nat.add_le_add (deep_count P _ (fun x hx => (ps.high x hx).le)) (Nat.mul_le_mul_left _ hr)
  have hh := surplus P A X Y L g G' V hp hd hn hm hs
  have hu := uses_weighted P A X Y L g G' _ level hp hmax
  exact ⟨_,surplus_arithmetic hh hx hξ hα hu⟩

end
end ListEFL.Earlier
end TailSurplus

section TailMatching
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

structure MatchLimits (n t h base r j g k K o Δ₀ : ℕ) : Prop where
  positive : 0 < base
  sum : Δ₀ ≤ k*((h+1)*base)
  lower : 2*(2*(t*n)*j+(r*n+k*(n/2))) ≤ (h+1)*base
  threshold : K ≤ (t*n)*n
  upper : 2*(t*n*o+g)+t*n*j ≤ K
  price : 2*(r*n+k*(n/2)+(t*n*o+g))+2*(t*n) ≤ t*j^2

variable {base₀ g₂ : ℕ}
theorem matching (h₀ : MatchLimits n t h base₀ r j g₂ k K o Δ₀)
    (hz : Z = promote P X L G R K)
    (hmin : ∀ x, base₀ ≤ level x+1)
    (ht : 2*outsideTotal P X L G R ≤ Δ₀)
    (ho : ∀ c, (Reference.owners P R c).card ≤ o) :
    Working.Margins (view P X) (priv P X (minus P R Z)) (lists P X L)
      (palette P (G ∪ Z)) level t n h base₀ r j g₂ k := by
  have hc (c) : Mass.price (priv P X (minus P R Z)) (t*n) g₂ c ≤ t*n*o+g₂ := by
    have hs : Parity.column (priv P X (minus P R Z)) c ⊆ Parity.column (priv P X R) c := by
      intro x hx
      exact mem_column.mpr (mem_sdiff.mp (show c ∈ R x \ Z from (mem_filter.mp hx).2)).1
    have hh := (card_le_card hs).trans ((owner_bound P X R c).trans (ho c))
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) _
  refine ⟨hmin,h₀.positive,(Nat.mul_le_mul_left 2 (trim_total P X L G R Z)).trans
    (ht.trans h₀.sum),h₀.lower,?_,?_⟩
  · intro c
    have hu := prom_ceiling P X L G R Z h₀.threshold hz c
    unfold occ at hu
    have := hc c
    have := h₀.upper
    omega
  · intro c
    have := hc c
    have := h₀.price
    omega

theorem all_omissions (hw : Released P L W₀ b j M)
    (hc : ∀ c ∈ G, c ∉ W₀ ∧ omitted P c ≤ s)
    (hz : Z = promote P X L G R K)
    (h₁ : 4*t*(s+(2*n*j+1)) ≤ t*n*k) (h₂ : 2*t*K ≤ t*n*k)
    (c : ↥(G ∪ Z)) :
    4*t*(univ.filter fun i => palette P (G ∪ Z) c ∉ lists P X L i).card ≤ t*n*k := by
  change 4*t*(off P X L c).card ≤ _
  rcases mem_union.mp c.2 with h|h
  · obtain ⟨h₃,h₄⟩ := hc c h
    have he := (off_bound P X L W₀ hw h₃).trans (Nat.add_le_add_right h₄ _)
    exact (Nat.mul_le_mul_left _ he).trans h₁
  · have hm : c.val ∈ promote P X L G R K := hz.le h
    have he := Nat.mul_le_mul_left (2*t) (prom_listed P X L G R hm).le
    linarith only [he,h₂]

end
end ListEFL.Earlier
end TailMatching

section TailProfile
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

def band (a b : ℕ) (x : ↥Xᶜ) := if x.val ∈ A then b else a

theorem band_total (ha : A.card ≤ σ) (a b : ℕ) :
    (∑ x, band A X a b x) ≤ n*a + σ*b := by
  have hb : (univ.filter (fun x : ↥Xᶜ => x.val ∈ A)).card ≤ σ :=
    (card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2)
      Subtype.val_injective.injOn).trans ha
  have hh := sum_le_sum (s := univ) fun x _ =>
    (show band A X a b x ≤ a+(if x.val ∈ A then b else 0) by unfold band; split <;> omega)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    card_univ,Fintype.card_coe] at hh
  exact hh.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by have := num_verts X;omega))
    (Nat.mul_le_mul_right _ hb))

structure Profile (M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ : ℕ) : Prop where
  size : A.card ≤ σ
  split : Split P A X Y L M a d
  released : Released P L W₀ b j M
  common : G.card ≤ g₁
  old : ∀ c ∈ G, c ∉ W₀ ∧ omitted P c ≤ s
  upper : ∀ x, G.card+2*(R x).card ≤ M
  lower : ∀ x : ↥Xᶜ, M ≤ G.card+2*(R x).card+band A X c₀ c₁ x
  error : ∀ x : ↥Xᶜ, localError P G R L X x ≤ band A X e₀ e₁ x
  supply : ∀ x : ↥Xᶜ, ∀ c ∈ R x, min m q ≤ (present P L A x c).card
  owners : ∀ c, (Reference.owners P R c).card ≤ o+σ
  disjoint : ∀ x, Disjoint G (R x)

variable (H : Finset (Fin n))
theorem profile (hr : Ready P A L v B G R U W₀ H M a d σ l q r b j p s o m ε)
    (hg : (1-ε)*(t*n:ℕ) ≤ g₁)
    (h₀ : (a+j+(j+p)+2*removed (j+p) a j)*(t*n)+2*σ*t*M ≤ e₀)
    (h₁ : 17*r*M+2*σ*t*M ≤ e₁)
    (h₂ : a+(j+p)+2*removed (j+p) a j ≤ c₀) (h₃ : 2*r+1 ≤ c₁) :
    Profile P A (A \ H) (eligible P A d \ H) L G R W₀ M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ := by
  obtain ⟨_,hG,hw,hp,hu,hs⟩ := hr
  refine ⟨hs.size,hs.split,hw,Nat.cast_le.mp (hG.trans hg),hp.common,hu.upper,?_,?_,
    fun x => hu.support x,hu.owners_bound,fun x => (hu.disjoint x).2⟩
  · intro x
    unfold band
    split
    next hx =>
      have hh : x.val ∈ H := by
        by_contra hn
        exact mem_compl.mp x.2 (mem_sdiff.mpr ⟨hx,hn⟩)
      have := (hu.recovered x hh).1;omega
    next hx => have := (hu.original x hx).1;omega
  · intro x
    unfold band
    split
    next hx =>
      have hh : x.val ∈ H := by
        by_contra hn
        exact mem_compl.mp x.2 (mem_sdiff.mpr ⟨hx,hn⟩)
      exact (hu.recovered x hh).2.2.trans h₁
    next hx => exact (hu.original x hx).2.trans h₀

end
end ListEFL.Earlier
end TailProfile

section TailLimits
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

structure Limits (n t M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ h u D₀ Q : ℕ) where
  err : ℕ
  test : ℕ
  quota : ℕ
  recv : ℕ
  own : ℕ
  bound : ℕ
  floor : ℕ
  sc₀ : ℕ
  sc₁ : ℕ
  al₀ : ℕ
  al₁ : ℕ
  promoted : ℕ
  near : ℕ
  gap : ℕ
  reserve : ℕ
  prev : ℕ
  freq : ℕ
  supply : ℕ
  omitName : ℕ
  omitRow : ℕ
  dev : ℕ
  length : M+j = t*n
  number : 2 ≤ n
  large : 8 ≤ t*n
  multiplicity : 0 < t
  cutoff : 2 ≤ b
  ceiling : 4*(σ*t+t) ≤ t*n
  small : Q*err ≤ t*n
  order : σ*t ≤ err
  positive : 0 < err
  testPos : 0 < test
  growth : Sampling.threshold test ≤ n
  growth' : t*n ≤ test*err
  close : d+bound ≤ err
  room : 2*(σ*t+t+d+supply+omitName+bound) ≤ t*n
  promotion : near < t*n*n
  promoteCount : n*e₀+σ*e₁ ≤ promoted*(t*n*n-near)
  size : g₁+promoted+σ*t+j*n ≤ t*n
  fraction : 2*(t*n) + D₀*(g₁+promoted+1) ≤ D₀*(t*n)
  pos₀ : c₀ + 2*promoted ≤ dev
  pos₁ : c₁ + 2*promoted ≤ dev
  budget : n*(c₀+2*promoted)+σ*c₁+(σ*t+t)*n ≤ 2*reserve
  prevRows : d+σ*t ≤ prev
  prevNames : t*(h+b+σ) ≤ freq
  common : g₁+promoted+freq+omitName+σ*t ≤ t*n
  commonName : freq+omitName+t ≤ err
  commonStar : prev+omitRow+t ≤ err
  losses : j+bound+2*prev ≤ err
  owners : t*(o+σ)+t*own ≤ err
  lower : j+dev+2*(prev+bound) ≤ 2*err
  upper : 1+promoted+2*sc₁ ≤ 2*err
  support : supply ≤ min m q
  spare : t*n+D₀*(bound+freq) ≤ D₀*supply
  sc : sc₀ ≤ sc₁
  al : al₀ ≤ al₁
  healthy : e₀ ≤ (al₀+1)*sc₀
  recovered : e₁ ≤ (al₁+1)*sc₁
  protect : 50*M+100*sc₁ ≤ 51*(t*n)
  change : a+promoted+sc₀+σ*t ≤ u
  add : quota+1+sc₁ ≤ err
  receivers : 2*(n*sc₀+σ*sc₁) ≤ (quota+1)*recv
  usable₀ : 2*(quota+1+sc₀+t*(2*own+recv))+bound+t*own+freq ≤ al₀
  usable₁ : 2*(quota+1+sc₁+t*(2*own+recv))+bound+t*own+freq ≤ al₁
  uniform : 8*(t*n)+test*bound+test*(t*own+freq) ≤ test*al₀
  incident₀ : 2*(e₀+(t*n)*promoted) ≤ (t*n)*omitRow
  incident₁ : 2*(e₁+(t*n)*promoted) ≤ (t*n)*omitRow
  oldNames : 4*t*(s+(2*n*j+1)) ≤ (t*n)*omitName
  newNames : 2*t*near ≤ (t*n)*omitName
  starRoom : omitRow+2*(bound+2*prev) ≤ 2*err
  nameRoom : omitName+4*freq ≤ 2*err
  inc : 128*al₁ ≤ err
  rows : 128*(dev+2*omitRow) ≤ err
  save : d ≤ r
  load : 320*(dev+2*al₁) ≤ t*n
  total : 640*t*(n*al₀+σ*al₁) ≤ t*n*d
  minimum : floor ≤ al₀+1
  margins : MatchLimits n t own floor freq gap reserve bound near (o+σ) (n*e₀+σ*e₁)

end
end ListEFL.Earlier
end TailLimits

section TailGrowth
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

variable {D₀ Q : ℕ}
  (pr : Profile P A X Y L G R W₀ M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁)
  (c : Limits n t M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ h u D₀ Q)

def levels := band A X c.al₀ c.al₁
def allowances := band A X c.sc₀ c.sc₁

include pr in
theorem raw_error :
    2*outsideTotal P X L G R ≤ n*e₀+σ*e₁ :=
  (total_error P X L G R).trans ((sum_le_sum fun x _ => pr.error x).trans
    (band_total A X pr.size _ _))

include pr c in
theorem enough_allowance (x : ↥Xᶜ) :
    localError P G R L X x ≤ (levels A X c x+1)*allowances A X c x := by
  refine (pr.error x).trans ?_
  unfold levels allowances band
  split
  · exact c.recovered
  · exact c.healthy

theorem level_bounds (x : ↥Xᶜ) :
    c.al₀ ≤ levels A X c x ∧ levels A X c x ≤ c.al₁ ∧ allowances A X c x ≤ c.sc₁ := by
  unfold levels allowances band
  split <;> have := c.sc <;> have := c.al <;> omega

include pr c in
theorem change_ok (hz : Z.card ≤ c.promoted) :
    Change P A X G R
      (fun y => Z ∪ extend_sets P X (additions P X L (G ∪ Z) (minus P R Z) (levels A X c) c.own) y)
      (G ∪ Z) (extend_sets P X (revised P X L (G ∪ Z) (minus P R Z) (levels A X c) c.own))
      a u σ := by
  apply change P A X L G R Z (allowances A X c) (levels A X c) c.own pr.split.sub
    (enough_allowance P A X Y L G R W₀ pr c) pr.upper
  · intro x
    have := (level_bounds A X c x).2.2
    have := c.protect
    omega
  · intro x hx
    rw [allowances,band,ite_eq_right hx]
    have := c.change
    omega

include pr c in
theorem tail_star_cost (hz : Z.card ≤ c.promoted) (x : ↥Xᶜ) :
    2*errorAt P X L (G ∪ Z) (minus P R Z) x ≤ t*n*c.omitRow := by
  refine (Nat.mul_le_mul_left _ ((trim_error P X L G R Z x).trans
    (Nat.add_le_add (pr.error x) (Nat.mul_le_mul_left _ hz)))).trans ?_
  unfold band
  split
  · exact c.incident₁
  · exact c.incident₀

include pr c in
theorem tail_match (hz : Z = promote P X L G R c.near) :
    Working.Margins (view P X) (priv P X (minus P R Z)) (lists P X L)
      (palette P (G ∪ Z)) (levels A X c) t n c.own c.floor c.freq c.gap c.reserve c.bound :=
  matching P X L G R Z (levels A X c) c.margins hz (fun x =>
    c.minimum.trans (Nat.add_le_add_right (level_bounds A X c x).1 _))
    (raw_error P A X Y L G R W₀ pr) pr.owners

end
end ListEFL.Earlier
end TailGrowth

section TailDeviation
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

variable {D₀ Q : ℕ}
  (pr : Profile P A X Y L G R W₀ M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁)
  (c : Limits n t M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ h u D₀ Q)

def target := (t*n-(G ∪ Z).card)/2

def finalSets := revised P X L (G ∪ Z) (minus P R Z) (levels A X c) c.own

def shortage (x : ↥Xᶜ) := M - ((G ∪ Z).card+2*(finalSets P A X L G R Z c x).card)
def excess (x : ↥Xᶜ) := (G ∪ Z).card+2*(finalSets P A X L G R Z c x).card - M

include pr c in
theorem gap_target (hz : Z.card ≤ c.promoted) :
    (G ∪ Z).card+2*target P G Z ≤ t*n ∧ t*n ≤ (G ∪ Z).card+2*target P G Z+c.err ∧
    t*n ≤ D₀*target P G Z := by
  have hg := (card_union_le G Z).trans (Nat.add_le_add pr.common hz)
  have := c.size
  have := c.positive
  unfold target
  refine ⟨by omega,by omega,?_⟩
  have ht : t*n ≤ g₁+c.promoted+1+2*((t*n-(G ∪ Z).card)/2) := by omega
  have hh := Nat.mul_le_mul_left D₀ ht
  rw [mul_add,mul_left_comm D₀ 2] at hh
  have := c.fraction
  omega

include pr c in
theorem shortage_bound (hz : Z.card ≤ c.promoted) (x : ↥Xᶜ) :
    shortage P A X L G R Z c x ≤ band A X c₀ c₁ x+2*c.promoted ∧
      shortage P A X L G R Z c x ≤ c.dev := by
  have hs : R x \ Z ⊆ finalSets P A X L G R Z c x := subset_union_left
  have hb := (le_card_sdiff Z (R x)).trans (card_le_card hs)
  have hl := pr.lower x
  have hg : G.card ≤ (G ∪ Z).card := card_le_card subset_union_left
  unfold shortage
  have ht : band A X c₀ c₁ x + 2*c.promoted ≤ c.dev := by
    unfold band; split
    · exact c.pos₁
    · exact c.pos₀
  omega

include pr c in
theorem reserve_bound (hz : Z.card ≤ c.promoted) :
    (∑ x, shortage P A X L G R Z c x) + (t*n-ceiling X t)*n ≤ 2*c.reserve := by
  have hh := sum_le_sum (s := univ) fun x _ =>
    (shortage_bound P A X Y L G R W₀ Z pr c hz x).1
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_coe] at hh
  have hx := (card_le_card pr.split.sub).trans pr.size
  have hn := num_verts X
  have hp : t*n-ceiling X t ≤ σ*t+t := by
    have ht := Nat.mul_le_mul_left t (show n ≤ Xᶜ.card-1+σ+1 by omega)
    unfold ceiling
    rw [mul_add,mul_add,mul_one,mul_comm t σ] at ht
    omega
  have h₁ := (band_total A X pr.size c₀ c₁)
  have h₂ := Nat.mul_le_mul_right (2*c.promoted) (show Xᶜ.card ≤ n by omega)
  linarith only [hh,Nat.mul_le_mul_right n hp,h₁,h₂,c.budget]

include pr c in
theorem private_sizes (hz : Z.card ≤ c.promoted) (x : ↥Xᶜ) :
    target P G Z+c.prev+c.bound ≤ (priv P X (minus P R Z) x).card+c.err ∧
    (priv P X (minus P R Z) x).card+allowances A X c x ≤ target P G Z+c.err := by
  have hl := pr.lower x
  have hu := pr.upper x
  have hd : band A X c₀ c₁ x + 2*c.promoted ≤ c.dev := by
    unfold band; split
    · exact c.pos₁
    · exact c.pos₀
  have hg := card_union_le G Z
  have hg' : G.card ≤ (G ∪ Z).card := card_le_card subset_union_left
  have hx := le_card_sdiff Z (R x)
  have hx' : (R x \ Z).card ≤ (R x).card := card_le_card sdiff_subset
  have := c.lower;have := c.upper;have := c.length;have := (level_bounds A X c x).2.2
  unfold target priv minus
  omega

end
end ListEFL.Earlier
end TailDeviation

section TailRoom
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

variable {D₀ Q : ℕ}
  (pr : Profile P A X Y L G R W₀ M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁)
  (c : Limits n t M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ h u D₀ Q)

variable (hz : Z.card ≤ c.promoted)
  (hp : Paid P A X Y L g (G ∪ Z) (extend_sets P X (finalSets P A X L G R Z c)) b h r)

include pr c in
theorem min_max :
    t*Fintype.card ↥Xᶜ ≤ t*n ∧ t*n ≤ t*Fintype.card ↥Xᶜ+c.err ∧
    ceiling X t ≤ t*n ∧ 3*(t*n) ≤ 4*ceiling X t ∧
    t*n ≤ ceiling X t + (σ*t+t) := by
  have hx := (card_le_card pr.split.sub).trans pr.size
  have hn := num_verts X
  have h₁ := Nat.mul_le_mul_left t (show n ≤ Xᶜ.card + σ by omega)
  have h₂ := Nat.mul_le_mul_left t (show n ≤ Xᶜ.card - 1 + σ + 1 by omega)
  have h₃ := Nat.mul_le_mul_left t (show Xᶜ.card-1 ≤ n by omega)
  have h₄ := Nat.mul_le_mul_left t (show Xᶜ.card ≤ n by omega)
  rw [mul_add,mul_comm t σ] at h₁
  rw [mul_add,mul_add,mul_one,mul_comm t σ] at h₂
  rw [Fintype.card_coe]
  unfold ceiling
  have := c.order;have := c.ceiling
  omega

include pr c in
theorem local_degree (x : ↥Xᶜ) :
    gap P x ≤ d ∧ t*(Fintype.card ↥Xᶜ-1)+c.bound ≤ deg (view P X) x+c.err ∧
    t*n+2*(c.supply+c.omitName+c.bound) ≤ 2*deg (view P X) x := by
  have hs : gap P x ≤ d := by
    by_cases hx : x.val ∈ A
    · exact pr.split.middle x (mem_sdiff.mpr ⟨hx,mem_compl.mp x.2⟩)
    · exact (pr.split.outer x hx).trans pr.split.small
  have hc := (min_max P A X Y L G R W₀ pr c).2.2.2.2
  have hg := (degree_bounds P X x).2
  rw [Fintype.card_coe]
  unfold ceiling at *
  have := c.close;have := c.room
  omega

include pr c hz in
theorem common_room :
    (G ∪ Z).card+X.card*t+j*n ≤ t*n ∧
    Fintype.card ↥(G ∪ Z)+c.freq+c.omitName ≤ t*Fintype.card ↥Xᶜ := by
  have hg := (card_union_le G Z).trans (Nat.add_le_add pr.common hz)
  have hx := (card_le_card pr.split.sub).trans pr.size
  have hn := num_verts X
  have h₁ := Nat.mul_le_mul_left t (show n ≤ Xᶜ.card + σ by omega)
  rw [mul_add,mul_comm t σ] at h₁
  rw [Fintype.card_coe,Fintype.card_coe]
  have := Nat.mul_le_mul_right t hx
  have := c.size;have := c.common
  omega

include pr hp in
theorem past_counts :
    (∀ x, (past P A X g b x).card ≤ c.prev) ∧
    ∀ y, t*(Parity.column (past P A X g b) y).card ≤ c.freq := by
  have hx := (card_le_card pr.split.sub).trans pr.size
  constructor
  · intro x
    have hh := (local_degree P A X Y L G R W₀ pr c x).1
    have ht : height P x ≤ d := by have := (scarcity P x).1; omega
    exact (hp.pointwise x (mem_compl.mp x.2)).trans
      ((Nat.add_le_add ht (Nat.mul_le_mul_right t hx)).trans c.prevRows)
  · intro y
    rw [freq]
    exact (Nat.mul_le_mul_left _ ((hp.support y).trans (Nat.add_le_add_left hx _))).trans c.prevNames

end
end ListEFL.Earlier
end TailRoom

section TailInputs
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

variable {D₀ Q : ℕ}
  (pr : Profile P A X Y L G R W₀ M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁)
  (c : Limits n t M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ h u D₀ Q)

variable (hz : Z.card ≤ c.promoted)
  (hp : Paid P A X Y L g (G ∪ Z) (extend_sets P X (finalSets P A X L G R Z c)) b h r)

include pr in
theorem tail_owners (Z : Finset P.Colour) (y : P.Colour) :
    t*(Parity.column (priv P X (minus P R Z)) y).card + t*c.own ≤ c.err := by
  have hs : Parity.column (priv P X (minus P R Z)) y ⊆ Parity.column (priv P X R) y := by
    intro x hx
    exact mem_column.mpr (mem_sdiff.mp (show y ∈ R x \ Z from (mem_filter.mp hx).2)).1
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ ((card_le_card hs).trans
    ((owner_bound P X R y).trans (pr.owners y)))) _).trans c.owners

include pr in
theorem tail_supply (x : ↥Xᶜ) (y : P.Colour) (hy : y ∈ priv P X (minus P R Z) x) :
    c.supply ≤ (Immediate.listed (view P X) (lists P X L) x y).card :=
  c.support.trans ((pr.supply x y (mem_sdiff.mp hy).1).trans (tail_listed P A X L pr.split.sub x y))

include pr in
theorem private_free (x : ↥Xᶜ) (y : ↥(G ∪ Z)) :
    palette P (G ∪ Z) y ∉ priv P X (minus P R Z) x := by
  intro hy
  obtain ⟨hc,hn⟩ := mem_sdiff.mp hy
  exact disjoint_left.mp (pr.disjoint x) ((mem_union.mp y.2).resolve_right hn) hc

include pr in
theorem quota_total :
    2*(∑ x, allowances A X c x) ≤ (c.quota+1)*c.recv :=
  (Nat.mul_le_mul_left 2 (band_total A X pr.size _ _)).trans c.receivers

theorem quota_room (x : ↥Xᶜ) :
    2*(c.quota+1+allowances A X c x + t*(2*c.own+c.recv))+c.bound+t*c.own+c.freq ≤
      levels A X c x := by
  unfold allowances levels band
  split
  · exact c.usable₁
  · exact c.usable₀

include pr hz hp in
theorem slack_bound :
    ∃ slack, debit P A X g (G ∪ Z) (finalSets P A X L G R Z c) b + slack ≤ Xᶜ.card*M ∧
      4*(2*missing P.edges univ t*c.dev +
        2*(∑ x, levels A X c x*(past P A X g b x).card)) ≤ t*n*slack := by
  refine adequate P A X Y L g (G ∪ Z) (levels A X c) (finalSets P A X L G R Z c)
    pr.split hp ?_ (by have := c.number;omega) c.length
    (common_room P A X Y L G R W₀ Z pr c hz).1 c.save
    (fun x => (level_bounds A X c x).2.1) c.load ?_
  · exact disjoint_after P X L G R Z _ _ pr.disjoint
  · exact (Nat.mul_le_mul_left _ (band_total A X pr.size _ _)).trans c.total

end
end ListEFL.Earlier
end TailInputs

section TailSetup
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

variable {D₀ Q : ℕ}
  (pr : Profile P A X Y L G R W₀ M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁)
  (c : Limits n t M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ h u D₀ Q)

variable (hz : Z.card ≤ c.promoted)
  (hp : Paid P A X Y L g (G ∪ Z) (extend_sets P X (finalSets P A X L G R Z c)) b h r)

include pr hz hp in
theorem setup (hz' : Z = promote P X L G R c.near) :
    Nonempty (Working.Setup (view P X) (priv P X (minus P R Z)) (lists P X L)
      (palette P (G ∪ Z)) (past P A X g b) (levels A X c) t n D₀ (target P G Z)
      c.err c.quota c.recv c.own c.test) := by
  obtain ⟨slack,hcost,hprior⟩ := slack_bound P A X Y L g G R W₀ Z pr c hz hp
  obtain ⟨ho,ho',hu,hu',_⟩ := min_max P A X Y L G R W₀ pr c
  obtain ⟨hs,hs',hg⟩ := gap_target P A X Y L G R W₀ Z pr c hz
  obtain ⟨ht,ht'⟩ := past_counts P A X Y L g G R W₀ Z pr c hp
  have hlocal := local_degree P A X Y L G R W₀ pr c
  have hpos := shortage_bound P A X Y L G R W₀ Z pr c hz
  have hlevel := level_bounds A X c
  refine ⟨⟨c.bound,c.floor,allowances A X c,shortage P A X L G R Z c,excess P A X L G R Z c,
    M,ceiling X t,c.gap,c.reserve,slack,2*missing P.edges univ t*c.dev,c.prev,c.freq,
    c.supply,c.omitName,c.omitRow,pair_view P X,pair_cap P X,ho,ho',hu,hu',
    fun x => (degree_bounds P X x).1,fun x => (hlocal x).2.1,fun x => (hlocal x).2.2,
    ?_,?_,hg,reserve_bound P A X Y L G R W₀ Z pr c hz,ht,ht',
    (common_room P A X Y L G R W₀ Z pr c hz).2,c.commonName,c.commonStar,
    fun i => (pr.released.length i).ge,?_,tail_owners P A X Y L G R W₀ pr c Z,
    private_sizes P A X Y L G R W₀ Z pr c hz,private_free P A X Y L G R W₀ Z pr,
    tail_supply P A X Y L G R W₀ Z pr c,c.spare,?_,?_,?_,
    quota_total P A X Y L G R W₀ pr c,quota_room A X c,?_,
    tail_star_cost P A X Y L G R W₀ Z pr c hz,
    all_omissions P X L G R W₀ Z pr.released pr.old hz' c.oldNames c.newNames,
    c.starRoom,c.nameRoom,c.growth',?_,?_,?_,?_,absent P X _ (fun x => (hpos x).2),
    hprior,tail_match P A X Y L G R W₀ Z pr c hz'⟩⟩
  · rwa [Fintype.card_coe]
  · rwa [Fintype.card_coe]
  · have := c.length;have := c.losses;omega
  · intro x
    exact (trim_mass P X L G R Z x).trans (enough_allowance P A X Y L G R W₀ pr c x)
  · intro x
    exact (Nat.add_le_add_left (hlevel x).2.2 _).trans c.add
  · have := c.owners;omega
  · intro x
    exact c.uniform.trans (Nat.mul_le_mul_left _ (hlevel x).1)
  · intro x
    exact (Nat.mul_le_mul_left _ (hlevel x).2.1).trans c.inc
  · intro x
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right (hpos x).2 _)).trans c.rows
  · intro x
    rw [Fintype.card_coe]
    unfold shortage excess finalSets revised retired
    omega
  · rw [Fintype.card_coe (s := Xᶜ)]
    exact hcost

end
end ListEFL.Earlier
end TailSetup

section TailFinite
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)


open Orientation Parity Reserve

variable (Z : Finset P.Colour) {K α : ℕ}

variable (scale level : ↥Xᶜ → ℕ) {w y : ℕ}

variable (V : ↥Xᶜ → Finset P.Colour) (pos : ↥Xᶜ → ℕ)
  {ξ μ τ δ : ℕ}

variable {e₀ e₁ L₀ L₁ c₀ c₁ u₀ v₀ k₀ Δ₀ : ℕ}

variable {D₀ Q : ℕ}
  (pr : Profile P A X Y L G R W₀ M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁)
  (c : Limits n t M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ h u D₀ Q)

variable (hz : Z.card ≤ c.promoted)
  (hp : Paid P A X Y L g (G ∪ Z) (extend_sets P X (finalSets P A X L G R Z c)) b h r)

variable {Δ e₂ : ℕ} (H : Finset (Fin n))
  (sc : Scales n t M a d σ b j Δ h g₀ q₀ a₀ d₀ r₀ l₀ w₀ l)
  (sv : Savings M t σ q r d l u e z)
  (mr : Reference.Margins n t M g₁ σ a j p s o m β d e₂ q r ε η)

def Accept (D₀ Q : ℕ) := ∀ (q n t k F b l h : ℕ), 0 < q → Sampling.threshold q ≤ n →
    0 < t → 2 ≤ n → 8 ≤ t*n → Q*F ≤ t*n →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C]
      (H : I → Finset V) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
      (T : V → Finset C) (a : V → ℕ), Working.Setup H P L e T a t n D₀ k F b l h q →
      ∃ f : I → C, (∀ i, f i ∈ L i ∧ ∀ v ∈ H i, f i ∉ T v) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j

include pr c in
theorem solve (had : Accept D₀ Q)
    (pay : ∀ D G' R', Change P A X G R D G' R' a u σ →
      ∃ g, Paid P A X Y L g G' R' b h r) : P.Solved := by
  let Z := promote P X L G R c.near
  have hz : Z.card ≤ c.promoted := prom_bound P X L G R c.promotion
    ((raw_error P A X Y L G R W₀ pr).trans c.promoteCount)
  obtain ⟨g,hg⟩ := pay _ _ _ (change_ok P A X Y L G R W₀ Z pr c hz)
  obtain ⟨data⟩ := setup P A X Y L g G R W₀ Z pr c hz hg rfl
  obtain ⟨p,hl,hp⟩ := had c.test n t (target P G Z) c.err c.quota c.recv c.own
    c.testPos c.growth c.multiplicity c.number c.large c.small _ _ _ _ _ _ _ _ _ _ data
  exact restore P A X L g W₀ pr.split.sub c.cutoff pr.released hg.proper p hl hp

include c sc sv mr in
theorem solve_mixed (had : Accept D₀ Q) (hm : P.Mixed ε η)
    (hΔ : η*n*(t*n:ℕ) ≤ Δ) (hβ : 16*β+σ ≤ n) (hl : l+(t+d) ≤ β*t)
    (h₀ : (a+j+(j+p)+2*removed (j+p) a j)*(t*n)+2*σ*t*M ≤ e₀)
    (h₁ : 17*r*M+2*σ*t*M ≤ e₁)
    (h₂ : a+(j+p)+2*removed (j+p) a j ≤ c₀) (h₃ : 2*r+1 ≤ c₁) : P.Solved := by
  obtain ⟨A,L,v,B,G,R,U,W₀,H,hr,hpay⟩ := paid_of_mixed P sc sv mr hm
    (Nat.cast_le.mp (hm.1.trans hΔ)) hβ hl
  have hpr := profile P A L v B G R U W₀ H hr mr.ceiling h₀ h₁ h₂ h₃
  exact solve P A _ _ L G R W₀ hpr c had hpay

end
end ListEFL.Earlier
end TailFinite

section TailScheme
namespace ListEFL.Earlier
open Finset Reference
noncomputable section
variable {n t : ℕ} (P : Instance n t) (A X Y : Finset (Fin n))
  (L : P.Row → Finset P.Colour) (J S : Finset P.Row) (f g : P.Row → P.Colour)
  {a b d M N h q r u e l k j σ : ℕ}
open Classical

variable (v : Fin n → P.Row → ↥(base A)) (B : Finset ↥(base A))
  (G : Finset P.Colour) (R D : Fin n → Finset P.Colour)
  (W : Fin n → P.Colour → ℕ) {z : ℝ}

variable (G' : Finset P.Colour) (R' : Fin n → Finset P.Colour)
  (F : Fin n → P.Row → P.Colour)
  {g₀ q₀ a₀ d₀ r₀ l₀ w₀ : ℕ}


variable {β p s o m Δ g₁ : ℕ} {ε η : ℝ}
  (U : Fin n → Finset P.Colour) (W₀ : Finset P.Colour)

variable (sc : Scales n t M a d σ b j Δ h g₀ q₀ a₀ d₀ r₀ l₀ w₀ l)
  (sv : Savings M t σ q r d l u e z)
  (sd : Selected P A X Y L v B G R M a d σ l q r)
  (ch : Change P A X G R D G' R' a u σ)

variable (H : Finset (Fin n)) {e₁ : ℕ}
  (mr : Reference.Margins n t M g₁ σ a j p s o m β d e₁ q r ε η)

structure Scheme (n t D₀ Q : ℕ) (ε η : ℝ) where
  M : ℕ
  a : ℕ
  d : ℕ
  σ : ℕ
  b : ℕ
  j : ℕ
  Δ : ℕ
  h : ℕ
  g₀ : ℕ
  q₀ : ℕ
  a₀ : ℕ
  d₀ : ℕ
  r₀ : ℕ
  l₀ : ℕ
  w₀ : ℕ
  l : ℕ
  u : ℕ
  e : ℕ
  z : ℝ
  q : ℕ
  r : ℕ
  m : ℕ
  s : ℕ
  o : ℕ
  g₁ : ℕ
  p : ℕ
  β : ℕ
  e₂ : ℕ
  e₀ : ℕ
  e₁ : ℕ
  c₀ : ℕ
  c₁ : ℕ
  scales : Scales n t M a d σ b j Δ h g₀ q₀ a₀ d₀ r₀ l₀ w₀ l
  savings : Savings M t σ q r d l u e z
  margins : Reference.Margins n t M g₁ σ a j p s o m β d e₂ q r ε η
  limits : Limits n t M a d b j σ q r m s o g₁ e₀ e₁ c₀ c₁ h u D₀ Q
  missing : η*n*(t*n:ℕ) ≤ Δ
  sample : 16*β+σ ≤ n
  held : l+(t+d) ≤ β*t
  healthy : (a+j+(j+p)+2*removed (j+p) a j)*(t*n)+2*σ*t*M ≤ e₀
  recovered : 17*r*M+2*σ*t*M ≤ e₁
  healthy_size : a+(j+p)+2*removed (j+p) a j ≤ c₀
  recovered_size : 2*r+1 ≤ c₁

theorem finite (D₀ : ℕ) (hd : 0 < D₀) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ {n t : ℕ} {ε η : ℝ} (P : Instance n t),
      P.Mixed ε η → Scheme n t D₀ Q ε η → P.Solved := by
  obtain ⟨Q,hQ,h⟩ := Working.finish D₀ hd
  refine ⟨Q,hQ,?_⟩
  intro n t ε η P hm f
  exact solve_mixed P f.limits f.scales f.savings f.margins h hm
    f.missing f.sample f.held f.healthy f.recovered f.healthy_size f.recovered_size

def Parameters : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ D₀ : ℕ, 0 < D₀ ∧ ∀ Q : ℕ, 0 < Q →
    ∃ k : ℕ, ∀ n t : ℕ, k+1 ≤ n → 1 ≤ t → Nonempty (Scheme n t D₀ Q ε (tolerance k))

theorem mixed_of_parameters (hp : Parameters) : MixedCompletion := by
  intro m t P hn ε hε hm
  obtain ⟨D₀,hd,h⟩ := hp ε hε
  obtain ⟨Q,hQ,h'⟩ := finite D₀ hd
  obtain ⟨k,hk⟩ := h Q hQ
  obtain ⟨f⟩ := hk _ _ (hn k).1 (hn k).2
  exact ⟨k,h' _ (hm k) f⟩

end
end ListEFL.Earlier
end TailScheme
