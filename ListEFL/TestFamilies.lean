module

public import ListEFL.FractionalRows
public import ListEFL.JointEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section FlowQuery
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {J : Type} [Fintype I] [Fintype J]
    {n N M α β η : ℝ} {u₀ z : ℕ}

/-- A statistic with its total size bound and the bound on the
effect of a specified entry. -/
structure Query (H : E → Finset V) where
  expr : Series E
  scale : ℝ
  cap : ℝ
  pos : 0 < cap
  regular : expr.Regular H cap scale

namespace Query
def ratio (Q : Query H) := Q.scale/Q.cap

/-- Global statistics must have enough spread for a union bound, and
enough spread relative to N to absorb any discarded weight. -/
structure Global (Q : Query H) (n N : ℝ) (u : ℕ) : Prop where
  large : n ≤ Q.ratio
  tests : N ≤ Q.ratio^u
  loss : N ≤ n^u*Q.ratio

def power (u k : ℕ) := u*u+u+k+1
variable {Q : Query H}
omit [Fintype V] in
theorem Global.expense (h : Q.Global n N u₀) (hn : 2 ≤ n) (hN : n ≤ N) :
    (2*N^u₀)*(N/(Q.ratio^(power u₀ k))) ≤ N := by
  have hn' : 1 ≤ Q.ratio := by linarith only [h.large,hn]
  have hp := zero_lt_one.trans_le hn'
  have hm : 0 < N := by linarith only [hn,hN]
  have ha : N^u₀ ≤ Q.ratio^(u₀*u₀) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hm.le h.tests _
  have hb : Q.ratio^(u₀*u₀) ≤ Q.ratio^(u₀*u₀+u₀+k) :=
    pow_le_pow_right₀ hn' (by omega)
  have hh : 2*N^u₀ ≤ Q.ratio^(power u₀ k) := by
    rw [power,pow_succ']
    exact mul_le_mul (hn.trans h.large) (ha.trans hb) (by positivity) hp.le
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm _ N]
  exact mul_le_mul_of_nonneg_left hh hm.le

omit [Fintype V] in
theorem local_expense (h : n ≤ Q.ratio) (hn : 2 ≤ n) :
    (2*n^u₀)*(1/(Q.ratio^(power u₀ k))) ≤ 1 := by
  have hn' : 1 ≤ Q.ratio := by linarith only [h,hn]
  have hp := zero_lt_one.trans_le hn'
  have hh : 2*n^u₀ ≤ Q.ratio^(power u₀ k) := by
    rw [power,pow_succ']
    apply mul_le_mul (hn.trans h) _ (pow_nonneg (by linarith) _) hp.le
    exact (pow_le_pow_left₀ (by linarith) h u₀).trans (pow_le_pow_right₀ hn' (by omega))
  rw [← mul_div_assoc,mul_one]
  exact (div_le_one (by positivity)).mpr hh

omit [Fintype V] in
theorem Global.error (h : Q.Global n N u₀) (hn : 2 ≤ n) (hN : n ≤ N)
    (hd : 2 ≤ d*n) (hd' : 0 < d) :
    2*Q.cap*(N/n^(power u₀ k)) ≤ d*Q.scale := by
  have hp : 0 < n := by linarith only [hn]
  have hn' : 1 ≤ n := by linarith only [hn]
  have hc := Q.pos
  have hh : 2*N ≤ d*Q.ratio*n^(power u₀ k) := by
    have hq := hp.trans_le h.large
    have ha := mul_le_mul hd h.loss (by linarith only [hp,hN]) (by positivity)
    have hb := pow_le_pow_right₀ hn' (show u₀+1 ≤ power u₀ k by unfold power; omega)
    rw [pow_succ] at hb
    linarith only [ha,mul_le_mul_of_nonneg_left hb (mul_pos hd' hq).le]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  have he : Q.ratio*Q.cap = Q.scale := div_mul_cancel₀ _ hc.ne'
  rw [← he]
  linarith only [mul_le_mul_of_nonneg_right hh hc.le]

end Query

end
end ListEFL.Flow
end FlowQuery

section FlowExpenses
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {J : Type} [Fintype I] [Fintype J]
    {n N M α β η : ℝ} {u₀ z : ℕ}
namespace Query
variable {F : I → Query H} {G : J → Query H}
local notation "fg" => Sum.elim F G
local notation "pay" => (Sum.elim (fun _ : I => N) (fun _ : J => (1:ℝ)))

omit [Fintype V]
theorem expenses
    (hn : 2 ≤ n) (hN : n ≤ N) (hI : (Fintype.card I : ℝ) ≤ N^u₀)
    (hJ : (Fintype.card J : ℝ) ≤ N*n^u₀)
    (hf : ∀ i, (F i).Global n N u₀) (hg : ∀ j, n ≤ (G j).ratio) :
    ∑ i, pay i/((fg i).ratio)^(power u₀ k) ≤ N := by
  have h₁ : 0 < n := by linarith only [hn]
  have h₂ := h₁.trans_le hN
  rw [Fintype.sum_sum_type]
  let a := fun i => N/(F i).ratio^(power u₀ k)
  let b := fun j => 1/(G j).ratio^(power u₀ k)
  have ha : 2*(∑ i, a i) ≤ N := by
    have hh : 2*N^u₀*(∑ i, a i) ≤ ∑ _ : I, N := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => (hf i).expense hn hN
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    apply le_of_mul_le_mul_left _ (show 0 < N^u₀ by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_right hI h₂.le]
  have hb : 2*(∑ j, b j) ≤ N := by
    have hh : 2*n^u₀*(∑ j, b j) ≤ ∑ _ : J, (1:ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun j _ => local_expense (hg j) hn
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    apply le_of_mul_le_mul_left _ (show 0 < n^u₀ by positivity)
    linarith only [hh,hJ]
  change (∑ i, a i) + (∑ j, b j) ≤ N
  linarith only [ha,hb]

omit [Fintype I] in
theorem bills (hn : 2 ≤ n) (hN : n ≤ N) {S : Finset (I ⊕ J)}
    (h : ∑ i ∈ S, pay i ≤ N/n^(power u₀ k)) :
    (∀ i, Sum.inl i ∉ S) ∧ ∃ A : Finset J, (A.card : ℝ) ≤ N/n^(power u₀ k) ∧
      ∀ j ∉ A, Sum.inr j ∉ S := by
  have hn' : 1 < n := by linarith only [hn]
  have h₀ : 0 < N := by linarith only [hn,hN]
  have h₁ : ∀ i, 0 ≤ pay i := by rintro (i|j) <;> simp [h₀.le]
  constructor
  · intro i hi
    have hu : N ≤ N/n^(power u₀ k) :=
      (single_le_sum (f := pay) (fun i _ => h₁ i) hi).trans h
    exact (div_lt_self h₀ (one_lt_pow₀ hn' (by unfold power; omega))).not_ge hu
  · let A := univ.filter fun j : J => (Sum.inr j : I ⊕ J) ∈ S
    have ha : (A.card : ℝ) ≤ ∑ i ∈ S, pay i := by
      classical
      let f : J → I ⊕ J := Sum.inr
      have hs : A.image f ⊆ S := by
        intro i hi
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
        exact (mem_filter.mp hj).2
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => h₁ i))
      rw [sum_image (show Set.InjOn f (A : Set J) from Sum.inr_injective.injOn)]
      simp [f]
    exact ⟨A,ha.trans h,fun j hj hu => hj (mem_filter.mpr ⟨mem_univ _,hu⟩)⟩

end Query

end
end ListEFL.Flow
end FlowExpenses

section FlowJoint
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {J : Type} [Fintype I] [Fintype J]
    {n N M α β η : ℝ} {u₀ z : ℕ}
namespace Query
variable {F : I → Query H} {G : J → Query H}
local notation "fg" => Sum.elim F G
local notation "pay" => (Sum.elim (fun _ : I => N) (fun _ : J => (1:ℝ)))

def Close (Q : Query H) (T : Finset E) (w : E → ℝ) (d : ℝ) :=
  |Q.expr.value (Series.coeff T) - Q.expr.value w| ≤ 15*d*Q.scale

def Joint (H : E → Finset V) (w : E → ℝ) (F : I → Query H) (G : J → Query H)
    (d a : ℝ) : Prop :=
  ∃ (T : Finset E) (A : Finset J) (y h : E → ℝ),
    Repair.Matching H T ∧ (∀ e ∈ T, 0 < w e) ∧ (∀ i, (F i).Close T w d) ∧
    (A.card : ℝ) ≤ a ∧ Bounded H y 2 ∧ (∀ e, 0 ≤ h e) ∧ (∑ e, h e) ≤ a ∧
      ∀ j ∉ A, |(G j).expr.value (Series.coeff T) - (G j).expr.value w| ≤
        14*d*(G j).scale + (G j).expr.cost y h

omit [Fintype V] [Fintype I] in
theorem extract (hn : 2 ≤ n) (hN : n ≤ N) (hd : 2 ≤ d*n) (hd' : 0 < d)
    (hf : ∀ i, (F i).Global n N u₀)
    (h : Series.Outcome H w d (N/n^(power u₀ k)) (fun i => (fg i).expr)
      (fun i => (fg i).scale) pay) :
    Joint H w F G d (N/n^(power u₀ k)) := by
  obtain ⟨T,S,y,h,hT,hl,hz,h₀,h₁,h₂⟩ := h
  have h₃ := sum_nonneg (s := univ) (fun e _ => h₀ e)
  have h₄ : 0 ≤ ∑ i ∈ S, pay i := by
    apply sum_nonneg
    rintro (i|j) _
    · exact (show (0:ℝ) ≤ N by linarith only [hn,hN])
    · exact zero_le_one
  have h₅ := (le_add_of_nonneg_right h₄).trans h₁
  obtain ⟨hg,A,hA,he⟩ := bills hn hN ((le_add_of_nonneg_left h₃).trans h₁)
  refine ⟨T,A,y,h,hT,hl,?_,hA,hz,h₀,h₅,fun j hj => h₂ (.inr j) (he j hj)⟩
  intro i
  have hu := h₂ (.inl i) (hg i)
  have hv := (Series.residual_error (F i).regular hz h₀ (F i).pos.le h₅).trans
    ((hf i).error hn hN hd hd')
  apply le_trans hu
  show 14*d*(F i).scale + (F i).expr.cost y h ≤ 15*d*(F i).scale
  linarith only [hv]

theorem joint (hr : 1 ≤ r) (hd : 0 < d) (hd' : d ≤ 1/4) (hm : 0 ≤ M) (u₀ k : ℕ) :
    ∃ n₀ : ℝ, ∀ n N : ℝ, n₀ ≤ n → n ≤ N →
      ∀ (E V I J : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
        [Fintype I] [Fintype J] (H : E → Finset V) (w : E → ℝ)
        (F : I → Query H) (G : J → Query H), (Fintype.card V : ℝ) ≤ N*n^u₀ →
        (Fintype.card I : ℝ) ≤ N^u₀ → (Fintype.card J : ℝ) ≤ N*n^u₀ →
        Shape H r → (∀ e, 0 ≤ w e) → (∀ v, load H w v ≤ 1-2*d) →
        (∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, w e ≤ M/n) →
        (∀ i, (F i).Global n N u₀) → (∀ j, n ≤ (G j).ratio) →
        Joint H w F G d (N/n^k) := by
  obtain ⟨n₀,h₀⟩ := Series.uniform hr hd hd' hm (power u₀ k)
  refine ⟨max n₀ (max 2 (2/d)),?_⟩
  intro n N hn hN E V I J _ _ _ _ _ _ H w F G hV hI hJ hH hw hu hp hf hg
  obtain ⟨hn₀,hh⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hh
  have hnn : 1 ≤ n := by linarith only [hn₁]
  have h₁ : 0 < N := zero_lt_one.trans_le (hnn.trans hN)
  have h₂ := (div_le_iff₀ hd).mp hn₂
  rw [mul_comm n] at h₂
  let Q := Sum.elim F G
  let C := Sum.elim (fun _ : I => N) (fun _ : J => (1:ℝ))
  have hpay : ∀ i, 0 ≤ C i := by rintro (i|j) <;> simp [C,h₁.le]
  have hrat : ∀ i, n ≤ (Q i).ratio := by
    rintro (i|j)
    · exact (hf i).large
    exact hg j
  have hv := hV.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hnn (show u₀ ≤ power u₀ k by unfold power; omega)) h₁.le)
  have hs := h₀ n N hn₀ hN E V (I ⊕ J) H w (fun i => (Q i).expr)
    (fun i => (Q i).scale) (fun i => (Q i).cap) C hv hH hw hu hp hpay
    (fun i => (Q i).pos) hrat (expenses hn₁ hN hI hJ hf hg) (fun i => (Q i).regular)
  obtain ⟨T,A,y,h,hT,hl,hf',hA,hy,h₃,h₄,h₅⟩ := extract hn₁ hN h₂ hd hf (G := G) hs
  have hh' : N/n^(power u₀ k) ≤ N/n^k :=
    div_le_div_of_nonneg_left h₁.le (by positivity) (pow_le_pow_right₀ hnn (by unfold power; omega))
  exact ⟨T,A,y,h,hT,hl,hf',hA.trans hh',hy,h₃,h₄.trans hh',h₅⟩

end Query

end
end ListEFL.Flow
end FlowJoint

section FlowLocal
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {J : Type} [Fintype I] [Fintype J]
    {n N M α β η : ℝ} {u₀ z : ℕ}
namespace Query
variable {F : I → Query H} {G : J → Query H}
local notation "fg" => Sum.elim F G
local notation "pay" => (Sum.elim (fun _ : I => N) (fun _ : J => (1:ℝ)))
variable {C : Type} [Fintype C] [DecidableEq C] {χ : E → C} {name : J → C} {c : C}
    {h : E → ℝ} {Q : Query H} {T : Finset E} {A : Finset C}

def fiber (χ : E → C) (c : C) := univ.filter fun e => χ e = c

def Local (Q : Query H) (χ : E → C) (c : C) :=
  ∀ y : E → ℝ, (∀ e, 0 ≤ y e) → ∀ e, χ e ≠ c → Q.expr.sensitivity y e = 0

omit [Fintype V] [Fintype C] in
theorem Local.error (hl : Q.Local χ c) (hy : Bounded H y 2)
    (hh : ∀ e, 0 ≤ h e) (hm : ∑ e ∈ fiber χ c, h e ≤ d) :
    Q.expr.cost y h ≤ 2*Q.cap*d := by
  have hc := Q.pos
  rw [Series.by_entry]
  have h₁ : ∑ e ∈ fiber χ c, Q.expr.sensitivity y e * h e =
      ∑ e, Q.expr.sensitivity y e * h e := by
    apply sum_subset (subset_univ _)
    intro e _ he
    rw [hl y hy.pos e (fun hx => he (mem_filter.mpr ⟨mem_univ _,hx⟩)),zero_mul]
  rw [← h₁]
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*Q.cap))
  rw [mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (Q.regular.influence hy e) (hh e)

omit [DecidableEq E] in
theorem by_name (χ : E → C) (h : E → ℝ) :
    ∑ c, ∑ e ∈ fiber χ c, h e = ∑ e, h e := by
  unfold fiber
  simp_rw [sum_filter]
  rw [sum_comm]
  simp

omit [DecidableEq E] [Fintype J] in
theorem except_names (χ : E → C) (name : J → C)
    (hd : 0 < d) (hn : 1+1/d ≤ n) (hN : 0 ≤ N)
    (hh : ∀ e, 0 ≤ h e) (he : ∑ e, h e ≤ N/n^(k+1))
    (S : Finset J) (hs : (S.card : ℝ) ≤ N/n^(k+1)) :
    ∃ A : Finset C, (A.card : ℝ) ≤ N/n^k ∧
      (∀ c ∉ A, ∑ e ∈ fiber χ c, h e ≤ d) ∧ ∀ j, name j ∉ A → j ∉ S := by
  let Z := univ.filter fun c => d ≤ ∑ e ∈ fiber χ c, h e
  have hz : (Z.card : ℝ)*d ≤ N/n^(k+1) := by
    have hh₁ : ∑ _ ∈ Z, d ≤ ∑ c ∈ Z, ∑ e ∈ fiber χ c, h e :=
      sum_le_sum fun c hc => (mem_filter.mp hc).2
    rw [sum_const,nsmul_eq_mul] at hh₁
    have hh₂ := sum_le_sum_of_subset_of_nonneg (subset_univ Z)
      (f := fun c => ∑ e ∈ fiber χ c, h e) (fun _ _ _ => sum_nonneg fun e _ => hh e)
    rw [by_name] at hh₂
    exact hh₁.trans (hh₂.trans he)
  refine ⟨S.image name ∪ Z,?_,?_,?_⟩
  · have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
    have hu : ((S.image name ∪ Z).card : ℝ) ≤ (S.card : ℝ) + (Z.card : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
    have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ N/n^(k+1) by positivity)
    have hn' : n*(N/n^(k+1)) = N/n^k := by rw [pow_succ]; field_simp
    rw [hn'] at hm
    have hv := (le_div_iff₀ hd).mpr hz
    rw [div_eq_mul_one_div _ d] at hv
    linarith only [hu,hs,hv,hm]
  · intro c hc
    exact le_of_not_gt fun ha => hc (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ha.le⟩))
  · exact fun j hj h => hj (mem_union_left _ (mem_image_of_mem name h))

end Query

end
end ListEFL.Flow
end FlowLocal

section FlowErase
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {J : Type} [Fintype I] [Fintype J]
    {n N M α β η : ℝ} {u₀ z : ℕ}
namespace Query
variable {F : I → Query H} {G : J → Query H}
local notation "fg" => Sum.elim F G
local notation "pay" => (Sum.elim (fun _ : I => N) (fun _ : J => (1:ℝ)))
variable {C : Type} [Fintype C] [DecidableEq C] {χ : E → C} {name : J → C} {c : C}
    {h : E → ℝ} {Q : Query H} {T : Finset E} {A : Finset C}

def erase (χ : E → C) (A : Finset C) (T : Finset E) := T.filter fun e => χ e ∉ A

omit [Fintype V] [Fintype C]

theorem bounded (ht : Repair.Matching H T) : Bounded H (Series.coeff T) 1 := by
  refine ⟨le_rfl,fun e => by unfold Series.coeff; split <;> norm_num,?_⟩
  intro v
  have hu : ((through H v).filter fun e => e ∈ T).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨hv,het⟩ := mem_filter.mp he
    obtain ⟨hv',hft⟩ := mem_filter.mp hf
    exact ht _ het _ hft v (through_iff.mp hv) (through_iff.mp hv')
  rw [load]
  unfold Series.coeff
  rw [← sum_filter]
  simpa using (Nat.cast_le (α := ℝ)).mpr hu

omit [DecidableEq V] in
theorem loss (h₀ : ∀ c, ((T.filter fun e => χ e = c).card : ℝ) ≤ n) :
    (∑ e, |Series.coeff (erase χ A T) e-Series.coeff T e|) ≤ (A.card : ℝ)*n := by
  let h := fun e => |Series.coeff (erase χ A T) e-Series.coeff T e|
  have he : ∀ e, h e = if e ∈ T ∧ χ e ∈ A then 1 else 0 := by
    intro e
    by_cases h₁ : e ∈ T <;> by_cases h₂ : χ e ∈ A <;> simp [h,Series.coeff,erase,h₁,h₂]
  have hf : ∀ c ∈ A, ∑ e ∈ T.filter (fun e => χ e = c), (1:ℝ) ≤ n := by
    intro c _
    simpa using h₀ c
  change ∑ e, h e ≤ _
  simp_rw [he]
  rw [← sum_filter]
  apply cover (A := fun c => T.filter (fun e => χ e = c)) (fun _ => zero_le_one) _ hf
  intro e he
  obtain ⟨_,ht,ha⟩ := mem_filter.mp he
  exact ⟨χ e,ha,mem_filter.mpr ⟨ht,rfl⟩⟩

theorem erase_change (ht : Repair.Matching H T)
    (h₀ : ∀ c, ((T.filter fun e => χ e = c).card : ℝ) ≤ n)
    (Q : Query H) (A : Finset C) :
    |Q.expr.value (Series.coeff (erase χ A T)) - Q.expr.value (Series.coeff T)| ≤
      Q.cap * (A.card*n) := by
  have ht' : Repair.Matching H (erase χ A T) := ht.sub (filter_subset _ _)
  have Y := bounded ht
  have Z := bounded ht'
  have hm := Series.difference Q.regular.fits Y Z (fun e => (le_refl
    |Series.coeff (erase χ A T) e-Series.coeff T e|))
  have hu := Q.expr.limit (Q.regular.influence Y)
    (fun e => abs_nonneg (Series.coeff (erase χ A T) e-Series.coeff T e))
  simp only [one_pow,one_mul] at hm hu
  exact hm.trans (hu.trans (mul_le_mul_of_nonneg_left (loss h₀) Q.pos.le))

theorem Local.unchanged (hl : Q.Local χ c) (ht : Repair.Matching H T) (hc : c ∉ A) :
    Q.expr.value (Series.coeff (erase χ A T)) = Q.expr.value (Series.coeff T) := by
  have Y := bounded ht
  have Z := bounded (T := erase χ A T) (ht.sub (filter_subset _ _))
  have hm := Series.difference Q.regular.fits Y Z (fun e => (le_refl
    |Series.coeff (erase χ A T) e-Series.coeff T e|))
  rw [Series.by_entry,sum_eq_zero,mul_zero] at hm
  · exact sub_eq_zero.mp (abs_nonpos_iff.mp hm)
  · intro e _
    by_cases h : χ e = c
    · simp [Series.coeff,erase,h,hc]
    · rw [hl _ Y.pos e h,zero_mul]

theorem Global.erased (hf : Q.Global n N u₀) (ht : Repair.Matching H T)
    (h₀ : ∀ c, ((T.filter fun e => χ e = c).card : ℝ) ≤ n)
    (hn : 2 ≤ n) (hN : n ≤ N) (hd : 2 ≤ d*n) (hd' : 0 < d)
    (hA : (A.card : ℝ) ≤ N/n^(power u₀ k+1)) (hh : Q.Close T w d) :
    |Q.expr.value (Series.coeff (erase χ A T))-Q.expr.value w| ≤ 16*d*Q.scale := by
  have hp : 0 < n := by linarith only [hn]
  have hs : 0 < N := hp.trans_le hN
  have h₁ := mul_le_mul_of_nonneg_right hA hp.le
  rw [pow_succ,show N/(n^(power u₀ k)*n)*n = N/n^(power u₀ k) by field_simp] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ Q.pos.le
  have h₃ := hf.error (k := k) hn hN hd hd'
  have h₄ : 0 ≤ Q.cap*(N/n^(power u₀ k)) :=
    mul_nonneg Q.pos.le (by positivity)
  apply le_trans (abs_sub_le _ (Q.expr.value (Series.coeff T)) _)
  unfold Close at hh
  linarith only [erase_change ht h₀ Q A,h₁,h₂,h₃,h₄,hh]

end Query

end
end ListEFL.Flow
end FlowErase

section FlowControl
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {J : Type} [Fintype I] [Fintype J]
    {n N M α β η : ℝ} {u₀ z : ℕ}
namespace Query
variable {F : I → Query H} {G : J → Query H}
local notation "fg" => Sum.elim F G
local notation "pay" => (Sum.elim (fun _ : I => N) (fun _ : J => (1:ℝ)))
variable {C : Type} [Fintype C] [DecidableEq C] {χ : E → C} {name : J → C} {c : C}
    {h : E → ℝ} {Q : Query H} {T : Finset E} {A : Finset C}

def Result (H : E → Finset V) (w : E → ℝ)
    (χ : E → C) (name : J → C) (F : I → Query H) (G : J → Query H) (d a : ℝ) : Prop :=
  ∃ (T : Finset E) (A : Finset C), Repair.Matching H T ∧
    (∀ e ∈ T, 0 < w e ∧ χ e ∉ A) ∧ (A.card : ℝ) ≤ a ∧
    (∀ i, |(F i).expr.value (Series.coeff T)-(F i).expr.value w| ≤ 16*d*(F i).scale) ∧
    (∀ j, name j ∉ A → (G j).Close T w d)

omit [Fintype V] [Fintype I] [Fintype J] in
theorem control
    (hn : 2 ≤ n) (hN : n ≤ N) (hd : 2 ≤ d*n) (hd' : 0 < d) (hm : 1+1/d ≤ n)
    (hc : ∀ T : Finset E, Repair.Matching H T →
      ∀ c, ((T.filter fun e => χ e = c).card : ℝ) ≤ n)
    (hf : ∀ i, (F i).Global n N u₀)
    (hg : ∀ j, n ≤ (G j).ratio) (hl : ∀ j, (G j).Local χ (name j))
    (hh : Joint H w F G d (N/n^(power u₀ k+1+1))) :
    Result H w χ name F G d (N/n^k) := by
  obtain ⟨T,S,y,h,hT,he,hf',hS,Y,h₀,h₁,h₂⟩ := hh
  have hn' : 1 ≤ n := by linarith only [hn]
  have hp := (zero_lt_one.trans_le hn').le.trans hN
  obtain ⟨A,hA,hhA,hj⟩ := except_names χ name hd' hm hp h₀ h₁ S hS
  refine ⟨erase χ A T,A,hT.sub (filter_subset _ _),?_,?_,?_,?_⟩
  · intro e het
    exact ⟨he _ (mem_filter.mp het).1,(mem_filter.mp het).2⟩
  · exact hA.trans (div_le_div_of_nonneg_left hp (by positivity)
      (pow_le_pow_right₀ hn' (by unfold power; omega)))
  · exact fun i => (hf i).erased hT (hc T hT) hn hN hd hd' hA (hf' i)
  · intro j ha
    rw [Close,(hl j).unchanged hT ha]
    have h₃ := h₂ j (hj j ha)
    have h₄ := (hl j).error Y h₀ (hhA (name j) ha)
    have h₅ := (le_div_iff₀ (G j).pos).mp (hn.trans (hg j))
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_left h₅ hd'.le]

/-- Global tests hold simultaneously. The local tests hold for every
colour outside a set of size at most N/n^k, and the matching uses none
of the exceptional colours. -/
theorem controlled (hr : 1 ≤ r) (hd : 0 < d) (hd' : d ≤ 1/4) (hM : 0 ≤ M) (u₀ k : ℕ) :
    ∃ n₀ : ℝ, ∀ n N : ℝ, n₀ ≤ n → n ≤ N →
      ∀ (E V I J C : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
        [Fintype I] [Fintype J] [Fintype C] [DecidableEq C] (H : E → Finset V) (w : E → ℝ)
        (χ : E → C) (name : J → C) (F : I → Query H) (G : J → Query H),
        (Fintype.card V : ℝ) ≤ N*n^u₀ → (Fintype.card I : ℝ) ≤ N^u₀ →
        (Fintype.card J : ℝ) ≤ N*n^u₀ → Shape H r → (∀ e, 0 ≤ w e) →
        (∀ v, load H w v ≤ 1-2*d) →
        (∀ v u, v ≠ u → ∑ e ∈ through H v ∩ through H u, w e ≤ M/n) →
        (∀ T : Finset E, Repair.Matching H T →
          ∀ c, ((T.filter fun e => χ e = c).card : ℝ) ≤ n) →
        (∀ i, (F i).Global n N u₀) → (∀ j, n ≤ (G j).ratio) →
        (∀ j, (G j).Local χ (name j)) →
        Result H w χ name F G d (N/n^k) := by
  obtain ⟨n₀,hh⟩ := joint hr hd hd' hM u₀ (power u₀ k+1+1)
  refine ⟨max (max n₀ 2) (max (2/d) (1+1/d)),?_⟩
  intro n N hn hN E V I J C _ _ _ _ _ _ _ _ H w χ name F G hV hI hJ hH hw hu hp hc hf hg hl
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hn
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := max_le_iff.mp h₂
  have h₇ := (div_le_iff₀ hd).mp h₅
  rw [mul_comm n] at h₇
  exact control h₄ hN h₇ hd h₆ hc hf hg hl
    (hh n N h₃ hN _ _ _ _ H w F G hV hI hJ hH hw hu hp hf hg)

end Query

end
end ListEFL.Flow
end FlowControl

section FlowScale
namespace ListEFL.Flow
open Finset
noncomputable section
open Classical
variable {E V Ω I : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype Ω]
    {H : E → Finset V} {x w y : E → ℝ} {v u : V} {e f : E} {s : Finset E}
    {p a b d r R K B L D t c : ℝ} {k : ℕ}
variable {J : Type} [Fintype I] [Fintype J]
    {n N M α β η : ℝ} {u₀ z : ℕ}
namespace Query
variable {F : I → Query H} {G : J → Query H}
local notation "fg" => Sum.elim F G
local notation "pay" => (Sum.elim (fun _ : I => N) (fun _ : J => (1:ℝ)))
variable {C : Type} [Fintype C] [DecidableEq C] {χ : E → C} {name : J → C} {c : C}
    {h : E → ℝ} {Q : Query H} {T : Finset E} {A : Finset C}

def scaleDown (d : ℝ) (w : E → ℝ) (e : E) := (1-2*d)*w e

omit [Fintype V]
omit [Fintype E] [DecidableEq E] in
theorem smaller (hd : 0 < d) (hd' : d ≤ 1/4) (hw : ∀ e, 0 ≤ w e) (e : E) :
    0 ≤ scaleDown d w e ∧ scaleDown d w e ≤ w e :=
  ⟨mul_nonneg (by linarith only [hd']) (hw e),
    mul_le_of_le_one_left (hw e) (by linarith only [hd])⟩

omit [DecidableEq E] in
theorem load_smaller (hd' : d ≤ 1/4) (h : ∀ v, load H w v ≤ 1) (v : V) :
    load H (scaleDown d w) v ≤ 1-2*d := by
  unfold load scaleDown
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by linarith only [hd']) (h v)

theorem compare (Q : Query H) (hd : 0 < d) (hd' : d ≤ 1/4)
    (hw : ∀ e, 0 ≤ w e) (h : ∀ v, load H w v ≤ 1) :
    |Q.expr.value (scaleDown d w)-Q.expr.value w| ≤ 6*d*Q.scale := by
  have S : State H w 0 w w 1 := by
    refine ⟨fun _ => Or.inl rfl,?_,?_,hw,?_,?_,?_⟩
    · intro e he; simp at he
    · intro v; simp [load]
    · intro e _ v _; simp [load]
    · intro e; simp
    · intro e; simp
  have Y : Bounded H w 1 := ⟨le_rfl,hw,h⟩
  have Z : Bounded H (scaleDown d w) 1 :=
    ⟨le_rfl,fun e => (smaller hd hd' hw e).1,fun v => (load_smaller hd' h v).trans
      (by linarith only [hd])⟩
  have hh : ∀ e, |scaleDown d w e-w e| ≤ 2*d*w e := by
    intro e
    rw [abs_of_nonpos (sub_nonpos.mpr (smaller hd hd' hw e).2)]
    unfold scaleDown
    exact le_of_eq (by ring)
  have he := Series.difference Q.regular.fits Y Z hh
  rw [one_pow,one_mul,Series.dilate] at he
  have ht := (Series.live_cost S h Q.regular.fits).trans
    (mul_le_mul_of_nonneg_left (Q.regular.mass Y) (by norm_num))
  linarith only [he,mul_le_mul_of_nonneg_left ht hd.le]

omit [Fintype I] [Fintype J] [Fintype C] [DecidableEq C] in
theorem restore (hd : 0 < d) (hd' : d ≤ 1/4)
    (hw : ∀ e, 0 ≤ w e) (h : ∀ v, load H w v ≤ 1)
    (h₁ : ∀ i, 0 ≤ (F i).scale) (h₂ : ∀ j, 0 ≤ (G j).scale)
    (hs : Result H (scaleDown d w) χ name F G d a) :
    Result H w χ name F G (2*d) a := by
  obtain ⟨T,A,hT,ht,ha,hf,hg⟩ := hs
  refine ⟨T,A,hT,fun e he => ⟨(ht e he).1.trans_le (smaller hd hd' hw e).2,(ht e he).2⟩,
    ha,?_,?_⟩
  · intro i
    apply le_trans (abs_sub_le _ ((F i).expr.value (scaleDown d w)) _)
    linarith only [hf i,compare (F i) hd hd' hw h,mul_nonneg hd.le (h₁ i)]
  · intro j hj
    unfold Close
    apply le_trans (abs_sub_le _ ((G j).expr.value (scaleDown d w)) _)
    have hu := hg j hj
    unfold Close at hu
    linarith only [hu,compare (G j) hd hd' hw h,mul_nonneg hd.le (h₂ j)]

end Query

end
end ListEFL.Flow
end FlowScale

section FlowBoard
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}

structure Weights (H : I → Finset V) (W : I → C → ℝ) (K N : ℝ) : Prop where
  nonneg : ∀ i c, 0 ≤ W i c
  bound : ∀ i c, W i c ≤ K/N
  rows : ∀ i, ∑ c, W i c ≤ 1
  columns : ∀ v c, column H W v c ≤ 1

omit [Fintype I] [Fintype C] in
theorem occurrences (hT : Repair.Matching (edge H) T) (he : ∀ i, (H i).Nonempty) (c : C) :
    (T.filter fun e => e.2 = c).card ≤ Fintype.card V := by
  choose f hf using he
  let g := fun e : I × C => f e.1
  rw [← card_univ]
  apply card_le_card_of_injOn g
  · exact fun _ _ => mem_univ _
  intro e he' a ha h
  have h₁ := mem_filter.mp he'
  have h₂ := mem_filter.mp ha
  have hu : Sum.inr (f e.1,c) ∈ edge H e := by
    change Sum.inr (f e.1,c) ∈ edge H (e.1,e.2)
    exact occ.mpr ⟨hf e.1,h₁.2.symm⟩
  have hv : Sum.inr (f e.1,c) ∈ edge H a := by
    change f e.1 = f a.1 at h
    rw [h]
    change Sum.inr (f a.1,c) ∈ edge H (a.1,a.2)
    exact occ.mpr ⟨hf a.1,h₂.2.symm⟩
  exact hT _ h₁.1 _ h₂.1 _ hu hv

omit [Fintype V] in
theorem Weights.loads (hf : Weights H W K N) : ∀ v, load (edge H) (weight W) v ≤ 1 := by
  rintro (i|⟨v,c⟩)
  · rw [tag_load]; exact hf.rows i
  · rw [occ_load]; exact hf.columns v c

theorem Weights.small (hf : Weights H W K N) (G : Geometry H r n N)
    (hd : 0 < d) (hd' : d ≤ 1/4) (hk : 0 ≤ K) :
    Small (edge H) (Query.scaleDown d (weight W)) d (K/n) := by
  have hw : ∀ e, 0 ≤ weight W e := fun e => hf.nonneg e.1 e.2
  constructor
  · exact fun e => (Query.smaller hd hd' hw e).1
  · intro v
    exact (Query.load_smaller hd' hf.loads v).trans (by linarith only [hd])
  · intro v u hne
    exact (sum_le_sum fun e _ => (Query.smaller hd hd' hw e).2).trans
      (pairs G.np G.size hk hf.nonneg hf.bound G.pair v u hne)

variable {J U' : Type} [Fintype J] [Fintype U'] {k l : ℕ}

/-- The simultaneous matching construction on the actual entries.
All choices tested against W are made on the original rows and names. -/
theorem round_weights (hr : 0 ≤ r) (hk : 0 ≤ K) (hd : 0 < d) (hd' : d ≤ 1/4)
    (l k : ℕ) (hl : 3 ≤ l) :
    ∃ n₀ : ℝ, ∀ n N : ℝ, n₀ ≤ n →
      ∀ (I V C J U' : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
        [Fintype C] [DecidableEq C] [Fintype J] [Fintype U']
        (H : I → Finset V) (W : I → C → ℝ) (name : U' → C)
        (F : J → Query (edge (C := C) H)) (G : U' → Query (edge (C := C) H)),
        Geometry H r n N → (∀ i, (H i).Nonempty) → (Fintype.card C : ℝ) ≤ n*N →
        Weights H W K N → (Fintype.card J : ℝ) ≤ N^l → (Fintype.card U' : ℝ) ≤ N*n^l →
        (∀ i, (F i).Global n N l) → (∀ j, n ≤ (G j).ratio) →
        (∀ j, (G j).Local Prod.snd (name j)) →
        Query.Result (edge H) (weight W) Prod.snd name F G (2*d) (N/n^k) := by
  obtain ⟨n₀,h₀⟩ := Query.controlled (show 1 ≤ r+1 by linarith) hd hd' hk l k
  refine ⟨n₀,?_⟩
  intro n N hn I V C J U' _ _ _ _ _ _ _ _ H W name F G D he hc hW hJ hU hf hg ha
  have hs := hW.small D hd hd' hk
  have hw : ∀ e, 0 ≤ weight W e := fun e => hW.nonneg e.1 e.2
  have hv := (D.size_aux hc).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_trans (by norm_num) D.order) hl) D.Np.le)
  have ht := h₀ n N hn D.size _ _ _ _ _ _ _ Prod.snd name F G hv hJ hU
    (shape hr D.rank) hs.nonneg (Query.load_smaller hd' hW.loads)
    hs.pairs (fun T hT c => (Nat.cast_le.mpr (occurrences hT he c)).trans D.vertices) hf hg ha
  apply Query.restore hd hd' hw hW.loads _ _ ht
  · exact fun i => (mul_pos D.np (F i).pos).le.trans
      ((le_div_iff₀ (F i).pos).mp (hf i).large)
  exact fun j => (mul_pos D.np (G j).pos).le.trans
    ((le_div_iff₀ (G j).pos).mp (hg j))

end
end ListEFL.Flow.Matrix
end FlowBoard

section FlowForms
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)

def Room (H : I → Finset V) :=
  ∀ i, ∃ v u, v ≠ u ∧ v ∉ H i ∧ u ∉ H i

omit [Fintype I] [DecidableEq I] in
theorem room_of_size (hh : ∀ i, (H i).card + 2 ≤ Fintype.card V) : Room H := by
  intro i
  let S := univ \ H i
  have hs : 1 < S.card := by
    rw [show S = univ \ H i from rfl,card_sdiff_of_subset (subset_univ _),card_univ]
    have := hh i
    omega
  obtain ⟨v,hv,u,hu,hne⟩ := one_lt_card.mp hs
  exact ⟨v,u,hne,(mem_sdiff.mp hv).2,(mem_sdiff.mp hu).2⟩

def sums (T : Finset (I × C)) (α : I × C → ℝ) : Series (I × C) where
  Idx := I × C
  support := T
  terms e := ⟨some e,∅,∅⟩
  factor := α

omit [Fintype I] [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq I] [DecidableEq C] in
theorem sums_value (T : Finset (I × C)) (α x : I × C → ℝ) :
    (sums T α).value x = ∑ e ∈ T, α e * x e := by
  simp [Series.value,sums,Term.value,Term.atom,openMass]

omit [Fintype V] in
theorem rows_mass (Y : Bounded aux x D) (h : T ⊆ A ×ˢ (univ : Finset C))
    (ha : (A.card : ℝ) ≤ N) : ∑ e ∈ T, x e ≤ D*N := by
  apply le_trans (sum_le_sum_of_subset_of_nonneg h (fun e _ _ => Y.pos e))
  have hh : ∀ i ∈ A, ∑ c, x (i,c) ≤ D := by
    intro i _
    have hi := Y.loads (.inl i)
    rw [load,tag_set,sum_product,sum_singleton] at hi
    exact hi
  rw [sum_product]
  apply le_trans (sum_le_sum hh)
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left ha (zero_le_one.trans Y.one)

omit [Fintype V] in
theorem sums_regular (hr : Room H) (h : T ⊆ A ×ˢ (univ : Finset C))
    (ha : (A.card : ℝ) ≤ N) (hg : ∀ e ∈ T, |α e| ≤ 1) :
    (sums T α).Regular aux 1 N := by
  constructor
  · rintro ⟨i,c⟩ _
    obtain ⟨v,u,hne,hv,hu⟩ := hr i
    refine ⟨.inr (v,c),.inr (u,c),by simp [hne],empty_subset _,empty_subset _,?_⟩
    intro e he
    change some (i,c) = some e at he
    cases he
    simp [hv,hu]
  · intro x D Y
    apply le_trans _ (rows_mass Y h ha)
    exact sum_le_sum fun e he => mul_le_of_le_one_left (Y.pos e) (hg e he)
  · intro x D Y e
    rw [mul_one]
    apply le_trans _ Y.one
    simp [Series.sensitivity,sums,Term.slope]
    split
    · exact hg e (by assumption)
    · exact zero_le_one

def linearQuery (hr : Room H) (h : T ⊆ A ×ˢ (univ : Finset C))
    (ha : (A.card : ℝ) ≤ N) (hg : ∀ e ∈ T, |α e| ≤ 1) :
    Query aux := ⟨sums T α,N,1,zero_lt_one,sums_regular hr h ha hg⟩

end
end ListEFL.Flow.Matrix
end FlowForms

section FlowPairs
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)

def place (H : I → Finset V) (R : Finset I) (v : V) (c : C) :=
  (through H v ∩ R) ×ˢ ({c} : Finset C)
def free (H : I → Finset V) (x : I × C → ℝ) (R : Finset I) (v : V) (c : C) :=
  openMass (place H R v c) x

omit [Fintype V]

omit [Fintype C] [DecidableEq C] in
@[simp] theorem in_place : (i,a) ∈ place H R v c ↔ v ∈ H i ∧ i ∈ R ∧ a = c := by
  simp [place,and_assoc,eq_comm]

theorem place_sub (H : I → Finset V) (R : Finset I) (v : V) (c : C) :
    place H R v c ⊆ through (edge H) (.inr (v,c)) := by
  rintro ⟨i,a⟩ ha
  obtain ⟨hv,_,rfl⟩ := in_place.mp ha
  exact through_iff.mpr (occ.mpr ⟨hv,rfl⟩)

omit [Fintype C] [DecidableEq C] in
theorem free_sum (H : I → Finset V) (x : I × C → ℝ) (R : Finset I) (v : V) (c : C) :
    free H x R v c = 1-∑ i ∈ through H v ∩ R, x (i,c) := by
  simp [free,openMass,place]

omit [Fintype C] [DecidableEq C] in
theorem free_all (H : I → Finset V) (W : I → C → ℝ) (v : V) (c : C) :
    free H (weight W) univ v c = 1-column H W v c := by
  simp [free_sum,column,weight]

omit [Fintype C] in
theorem free_matching (ht : Repair.Matching (edge H) T) (R : Finset I) (v : V) (c : C) :
    free H (Series.coeff T) R v c = if ∃ i ∈ R, v ∈ H i ∧ (i,c) ∈ T then 0 else 1 := by
  rw [free_sum]
  split
  · rename_i h
    obtain ⟨i,hi,hv,he⟩ := h
    have hh : i ∈ through H v ∩ R := mem_inter.mpr ⟨through_iff.mpr hv,hi⟩
    rw [sum_eq_single_of_mem i hh]
    · simp [Series.coeff,he]
    intro j hj hne
    have hv' := through_iff.mp (mem_inter.mp hj).1
    apply ite_eq_right
    intro h'
    exact hne (congrArg Prod.fst (ht _ h' _ he (.inr (v,c))
      (occ.mpr ⟨hv',rfl⟩) (occ.mpr ⟨hv,rfl⟩)))
  · rename_i h
    rw [sum_eq_zero,sub_zero]
    intro i hi
    obtain ⟨hv,hi⟩ := mem_inter.mp hi
    exact ite_eq_right (fun he => h ⟨i,hi,through_iff.mp hv,he⟩)

def pairsFree (H : I → Finset V) (F : Finset C) (g : C → ℝ) (v u : V) (A B : Finset I) :
    Series (I × C) where
  Idx := C
  support := F
  terms c := ⟨none,place H A v c,place H B u c⟩
  factor := g

variable {g : C → ℝ}
omit [Fintype C] [DecidableEq C] in
theorem pairs_value (H : I → Finset V) (F : Finset C) (g : C → ℝ)
    (v u : V) (A B : Finset I) (x : I × C → ℝ) :
    (pairsFree H F g v u A B).value x =
      ∑ c ∈ F, g c * (free H x A v c * free H x B u c) := by
  simp [pairsFree,Series.value,Term.value,Term.atom,free]

theorem pairs_regular (hv : v ≠ u) (A B : Finset I)
    (hF : (F.card : ℝ) ≤ N) (hg : ∀ c ∈ F, |g c| ≤ 1) :
    (pairsFree H F g v u A B).Regular aux 2 (2*N) := by
  constructor
  · change ∀ c ∈ F, (⟨none,place H A v c,place H B u c⟩ : Term (I × C)).Fits aux
    intro c _
    exact ⟨.inr (v,c),.inr (u,c),by simp [hv],place_sub H A v c,place_sub H B u c,
      by intro e h; change none = some e at h; contradiction⟩
  · intro x D Y
    have hh : ∑ c ∈ F, |g c| ≤ ∑ _c ∈ F, (1:ℝ) := sum_le_sum hg
    simp only [sum_const,nsmul_eq_mul,mul_one] at hh
    have hn := (Nat.cast_nonneg _).trans hF
    simp only [pairsFree,Series.mass,Term.atom,Option.elim,mul_one]
    linarith only [hh,hF,hn,mul_le_mul_of_nonneg_right Y.one hn]
  · rintro x D Y ⟨i,a⟩
    rw [Series.sensitivity]
    change (∑ c ∈ F, |g c| * (Term.slope ⟨none,place H A v c,place H B u c⟩ x (i,a))) ≤ D*2
    apply le_trans (b := ∑ c ∈ F, if a = c then (2:ℝ) else 0) (sum_le_sum ?_)
    · rw [sum_ite_eq]
      split <;> linarith only [Y.one]
    intro c hc
    have hh := hg c hc
    by_cases h : a = c
    · subst c
      simp [Term.slope,Term.atom]
      split_ifs <;> linarith only [hh,abs_nonneg (g a)]
    simp [Term.slope,h]

def pairQuery (hv : v ≠ u) (A B : Finset I) (hF : (F.card : ℝ) ≤ N)
    (hg : ∀ c ∈ F, |g c| ≤ 1) : Query aux :=
  ⟨pairsFree H F g v u A B,2*N,2,by norm_num,pairs_regular hv A B hF hg⟩

end
end ListEFL.Flow.Matrix
end FlowPairs

section FlowArray
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)

variable {g : V → C → ℝ} {b : ℝ}

def array (H : I → Finset V) (R : Finset I) (g : V → C → ℝ) :
    Series (I × C) where
  Idx := V × C
  support := univ
  terms a := ⟨none,place H R a.1 a.2,∅⟩
  factor a := g a.1 a.2

omit [DecidableEq C] in
theorem array_value (H : I → Finset V) (R : Finset I) (g : V → C → ℝ) (x : I × C → ℝ) :
    (array H R g).value x = ∑ v, ∑ c, g v c * free H x R v c := by
  simp [array,Series.value,Term.value,Term.atom,free,Fintype.sum_prod_type,openMass]

theorem array_influence (H : I → Finset V) (R : Finset I) (g : V → C → ℝ)
    (x : I × C → ℝ) (i : I) (a : C) :
    (array H R g).sensitivity x (i,a) ≤ ∑ v ∈ H i, |g v a| := by
  change (∑ j : V × C, |g j.1 j.2| *
    (Term.slope ⟨none,place H R j.1 j.2,∅⟩ x (i,a))) ≤ _
  have h₀ : ∑ v ∈ H i, |g v a| = ∑ v, if v ∈ H i then |g v a| else 0 := by
    rw [← sum_filter]
    simp
  rw [Fintype.sum_prod_type,h₀]
  refine sum_le_sum fun v _ => ?_
  apply le_trans (b := ∑ c, if a = c then (if v ∈ H i then |g v c| else 0) else 0)
  · refine sum_le_sum fun c _ => ?_
    by_cases hc : a = c <;> by_cases hv : v ∈ H i <;> by_cases hi : i ∈ R <;>
      simp [Term.slope,Term.atom,hc,hv,hi]
  rw [Fintype.sum_ite_eq]

theorem array_regular [Nontrivial V] (R : Finset I)
    (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (hb : 0 ≤ b)
    (hg : ∀ v, ∑ c, |g v c| ≤ 1) (hf : ∀ v c, |g v c| ≤ b) :
    (array H R g).Regular aux (r*b) (r*n) := by
  constructor
  · change ∀ j ∈ (univ : Finset (V × C)), (⟨none,place H R j.1 j.2,∅⟩ : Term (I × C)).Fits aux
    rintro ⟨v,c⟩ _
    obtain ⟨u,hu⟩ := exists_ne v
    refine ⟨.inr (v,c),.inr (u,c),by simp [hu.symm],place_sub H R v c,empty_subset _,?_⟩
    intro e he
    change none = some e at he
    contradiction
  · intro x D Y
    have hs := sum_le_sum (s := univ) fun v _ => hg v
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
    have hn := (Nat.cast_nonneg _).trans hV
    have hn₁ := le_mul_of_one_le_left hn hr
    simp only [array,Series.mass,Term.atom,Option.elim,mul_one,Fintype.sum_prod_type]
    exact (hs.trans hV).trans (hn₁.trans (le_mul_of_one_le_left (hn.trans hn₁) Y.one))
  · rintro x D Y ⟨i,a⟩
    apply le_trans (array_influence H R g x i a)
    apply le_trans (sum_le_sum fun v _ => hf v a)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (hh i) hb).trans
      (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hr) hb) Y.one)

end
end ListEFL.Flow.Matrix
end FlowArray

section FlowSizes
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)

variable {Q : Query (edge (C := C) H)} {b X₀ : ℝ}

omit [Fintype V] in
theorem global_from (hn : 1 ≤ n) (hl : k+1 ≤ l)
    (hr : n ≤ Q.ratio) (hh : N ≤ n^k*Q.ratio) : Q.Global n N l := by
  have hp := zero_le_one.trans hn
  have hq := hn.trans hr
  refine ⟨hr,?_,?_⟩
  · have h : N ≤ Q.ratio^(k+1) := by
      rw [pow_succ]
      exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hr k) (hp.trans hr))
    exact h.trans (pow_le_pow_right₀ hq hl)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hn (by omega : k ≤ l)) (hp.trans hr))

omit [Fintype V] in
theorem global_N (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l) (hq : N ≤ Q.ratio) :
    Q.Global n N l := global_from (k := 0) hn hl (hN.trans hq) (by simpa using hq)

omit [Fintype V] in
theorem global_sum (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hr : Room H) (h : T ⊆ A ×ˢ (univ : Finset C))
    (ha : (A.card : ℝ) ≤ N) (hg : ∀ e ∈ T, |α e| ≤ 1) :
    (linearQuery hr h ha hg).Global n N l :=
  global_N hn hN hl (by simp [linearQuery,Query.ratio])

omit [Fintype V] in
theorem global_pair (hn : 1 ≤ n) (hN : n ≤ N) (hl : 1 ≤ l)
    (hv : v ≠ u) (A B : Finset I) (hF : (F.card : ℝ) ≤ N) {g : C → ℝ}
    (hg : ∀ c ∈ F, |g c| ≤ 1) :
    (pairQuery (H := H) hv A B hF hg).Global n N l :=
  global_N hn hN hl (by dsimp [pairQuery,Query.ratio]; linarith)

variable [Nontrivial V] {g : V → C → ℝ}

def arrayQuery (R : Finset I)
    (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (hb : 0 < b)
    (hg : ∀ v, ∑ c, |g v c| ≤ 1) (hf : ∀ v c, |g v c| ≤ b) : Query aux :=
  ⟨array H R g,r*n,r*b,mul_pos (zero_lt_one.trans_le hr) hb,array_regular R hr hV hh hb.le hg hf⟩

theorem global_array (hn : 1 ≤ n) (hl : 4 ≤ l) (R : Finset I)
    (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (hb : 0 < b)
    (hg : ∀ v, ∑ c, |g v c| ≤ 1) (hf : ∀ v c, |g v c| ≤ b)
    (h₁ : b ≤ 1) (h₂ : N*b ≤ n^4) :
    (arrayQuery R hr hV hh hb hg hf).Global n N l := by
  have hp := zero_lt_one.trans_le hn
  have hr' := zero_lt_one.trans_le hr
  have h : (arrayQuery R hr hV hh hb hg hf).ratio = n/b := by
    dsimp [arrayQuery,Query.ratio]
    field_simp
  apply global_from (k := 3) hn hl
  · rw [h]
    exact (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hp.le h₁)
  rw [h,← mul_div_assoc]
  exact (le_div_iff₀ hb).mpr (by rw [← pow_succ]; exact h₂)

end
end ListEFL.Flow.Matrix
end FlowSizes

section FlowSingle
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)

def atName (c : C) (g : V → ℝ) (v : V) (a : C) : ℝ := if a = c then g v else 0

variable {g : V → ℝ}

omit [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] in
theorem name_total (c : C) (g : V → ℝ) (v : V) :
    ∑ a, |atName c g v a| = |g v| := by simp [atName,apply_ite abs]

theorem name_value (H : I → Finset V) (R : Finset I) (c : C) (g : V → ℝ) (x : I × C → ℝ) :
    (array H R (atName c g)).value x = ∑ v, g v * free H x R v c := by
  rw [array_value]
  simp [atName,ite_mul]

variable [Nontrivial V]
def nameQuery (R : Finset I) (c : C) (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (hg : ∀ v, |g v| ≤ 1) : Query aux :=
  arrayQuery (g := atName c g) R hr hV hh zero_lt_one
    (fun v => (name_total _ _ v).trans_le (hg v)) (by
      intro v a
      unfold atName
      split
      · exact hg _
      · simp)

theorem name_ratio (R : Finset I) (c : C) (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (hg : ∀ v, |g v| ≤ 1) :
    n ≤ (nameQuery R c hr hV hh hg).ratio := by
  have hp := zero_lt_one.trans_le hr
  dsimp [Query.ratio,nameQuery,arrayQuery]
  apply le_of_eq
  field_simp

theorem name_local (R : Finset I) (c : C) (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (hg : ∀ v, |g v| ≤ 1) :
    (nameQuery R c hr hV hh hg).Local Prod.snd c := by
  rintro x hx ⟨i,a⟩ ha
  change a ≠ c at ha
  apply le_antisymm _ (Series.sensitivity_pos _ hx _)
  apply le_trans (array_influence H R (atName c g) x i a)
  simp [atName,ha]

theorem name_close (R : Finset I) (c : C) (hr : 1 ≤ r) (hV : (Fintype.card V : ℝ) ≤ n)
    (hh : ∀ i, ((H i).card : ℝ) ≤ r) (hg : ∀ v, |g v| ≤ 1)
    (hc : (nameQuery R c hr hV hh hg).Close T x (2*d)) :
    |(∑ v, g v * free H (Series.coeff T) R v c) -
      ∑ v, g v * free H x R v c| ≤ 30*d*r*n := by
  rw [← name_value,← name_value]
  dsimp only [Query.Close,nameQuery,arrayQuery] at hc
  linarith only [hc]

end
end ListEFL.Flow.Matrix
end FlowSingle

section FlowWitness
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P : I × C → Finset (I × C)} {w : V} {t : ℝ}

/-- A row with a prescribed assignment, a test of availability at w
for the assigned name, and an optional extra test on a separate place. -/
def witness (H : I → Finset V) (T : Finset (I × C)) (P : I × C → Finset (I × C))
    (w : V) : Series (I × C) where
  Idx := I × C
  support := T
  terms e := ⟨some e,P e,place H univ w e.2⟩
  factor _ := 1

structure Routes (H : I → Finset V) (T : Finset (I × C)) (P : I × C → Finset (I × C))
    (w v : V) (M N : ℝ) : Prop where
  origin : ∀ e ∈ T, v ∈ H e.1
  outside : ∀ e ∈ T, w ∉ H e.1
  rows : ∃ A : Finset I, T ⊆ A ×ˢ univ ∧ (A.card : ℝ) ≤ N
  disjoint : ∀ e ∈ T, ∃ a, a ≠ Sum.inr (w,e.2) ∧ P e ⊆ through (edge H) a ∧ a ∉ edge H e
  limited : ∀ f, ∃ A : Finset I, (A.card : ℝ) ≤ M ∧
      ∀ e ∈ T, f ∈ P e → e.1 ∈ A

omit [Fintype V]

omit [Fintype C] [DecidableEq C] in
theorem witness_value (H : I → Finset V) (T : Finset (I × C)) (P : I × C → Finset (I × C))
    (w : V) (x : I × C → ℝ) :
    (witness H T P w).value x =
    ∑ e ∈ T, x e * openMass (P e) x * free H x univ w e.2 := by
  simp [witness,Series.value,Term.value,Term.atom,free]

namespace Routes
variable (R₀ : Routes H T P w v M N)
include R₀

theorem valid : (witness H T P w).Fits aux := by
  change ∀ e ∈ T, (⟨some e,P e,place H univ w e.2⟩ : Term (I × C)).Fits aux
  rintro ⟨i,a⟩ he
  obtain ⟨b,hb,hc,hd⟩ := R₀.disjoint _ he
  refine ⟨b,.inr (w,a),hb,hc,place_sub H univ w a,?_⟩
  intro e he'
  change some (i,a) = some e at he'
  cases he'
  exact ⟨hd,fun h => R₀.outside _ he (occ.mp h).1⟩

theorem incidence (Y : Bounded aux x D) (f : I × C) :
    (∑ e ∈ T, if f ∈ P e then x e else 0) ≤ D*M := by
  obtain ⟨A,hA,ha⟩ := R₀.limited f
  rw [← sum_filter]
  apply rows_mass Y _ hA
  intro e he
  obtain ⟨he,hf⟩ := mem_filter.mp he
  exact mem_product.mpr ⟨ha e he hf,mem_univ _⟩

theorem name (Y : Bounded aux x D) (f : I × C) :
    (∑ e ∈ T, if f ∈ place H univ w e.2 then x e else 0) ≤ D := by
  rw [← sum_filter]
  apply le_trans _ (Y.loads (.inr (v,f.2)))
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => Y.pos i)
  rintro ⟨j,c⟩ he
  obtain ⟨he,hf⟩ := mem_filter.mp he
  exact through_iff.mpr (occ.mpr ⟨R₀.origin _ he,(in_place.mp hf).2.2⟩)

theorem regular : (witness H T P w).Regular aux (2+M) N := by
  constructor
  · exact R₀.valid
  · intro x D Y
    obtain ⟨A,h,hA⟩ := R₀.rows
    simpa [witness,Series.mass,Term.atom] using rows_mass Y h hA
  · intro x D Y f
    have h₀ : (∑ e ∈ T, if e = f then (1:ℝ) else 0) ≤ 1 := by
      rw [sum_ite_eq']
      split <;> norm_num
    have h₁ := R₀.incidence Y f
    have h₂ := R₀.name Y f
    have he : (witness H T P w).sensitivity x f = ∑ e ∈ T,
        ((if e = f then 1 else 0) + (if f ∈ P e then x e else 0) +
          (if f ∈ place H univ w e.2 then x e else 0)) := by
      change (∑ e ∈ T, |(1:ℝ)| * Term.slope
        ⟨some e,P e,place H univ w e.2⟩ x f) = _
      apply sum_congr rfl
      intro e _
      simp [Term.slope,Term.atom,mul_add,mul_ite,add_assoc]
    rw [he,sum_add_distrib,sum_add_distrib]
    linarith only [h₀,h₁,h₂,Y.one]
end Routes

end
end ListEFL.Flow.Matrix
end FlowWitness

section FlowRoutes
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P : I × C → Finset (I × C)} {w : V} {t : ℝ}

def receiver (H : I → Finset V) (z : I → V) (c : C) (e : I × C) :=
  place H univ (z e.1) c

variable {z : I → V}
theorem routes_all (G : Geometry H r n N)
    (hv : ∀ e ∈ T, v ∈ H e.1) (hw : ∀ e ∈ T, w ∉ H e.1)
    (hz : ∀ e ∈ T, z e.1 ∈ H e.1) (hd : ∀ e ∈ T, z e.1 ≠ v)
    (hc : ∀ e ∈ T, e.2 ≠ c) :
    Routes H T (receiver H z c) w v (r*(N/n)) N where
  origin := hv
  outside := hw
  rows := ⟨through H v,fun e he => mem_product.mpr
    ⟨through_iff.mpr (hv e he),mem_univ _⟩,G.degree v⟩
  disjoint := by
    rintro ⟨i,a⟩ he
    have h : a ≠ c := hc _ he
    exact ⟨.inr (z i,c), by simp [h.symm], place_sub H _ _ _,
      fun hh => h (occ.mp hh).2.symm⟩
  limited := by
    rintro ⟨i,a⟩
    let A := (through H v).filter fun j => z j ∈ H i ∧ z j ≠ v ∧ z j ∈ H j
    refine ⟨A,?_,?_⟩
    · let R := fun u => if v = u then ∅ else through H v ∩ through H u
      have ha : ∀ j ∈ A, ∃ u ∈ H i, j ∈ R u := by
        intro j hj
        obtain ⟨hj,h₁,h₂,h₃⟩ := mem_filter.mp hj
        refine ⟨z j,h₁,?_⟩
        unfold R
        rw [ite_eq_right h₂.symm]
        exact mem_inter.mpr ⟨hj,through_iff.mpr h₃⟩
      have hb : ∀ u ∈ H i, ∑ _j ∈ R u, (1:ℝ) ≤ N/n := by
        intro u _
        unfold R
        split
        · simpa using (div_nonneg G.Np.le G.np.le)
        · rename_i h
          simpa using G.pair v u h
      have hh := (cover (fun _ => zero_le_one) ha hb).trans
        (mul_le_mul_of_nonneg_right (G.rank i) (div_nonneg G.Np.le G.np.le))
      simpa using hh
    · intro e he hf
      exact mem_filter.mpr ⟨through_iff.mpr (hv _ he),(in_place.mp hf).1,hd _ he,hz _ he⟩

theorem routes_one (G : Geometry H r n N) (hr : Room H) (hne : v ≠ u)
    (hv : ∀ e ∈ T, v ∈ H e.1) (hu : ∀ e ∈ T, u ∈ H e.1)
    (hw : ∀ e ∈ T, w ∉ H e.1) :
    Routes H T (fun _ => ∅) w v 0 (N/n) where
  origin := hv
  outside := hw
  rows := ⟨through H v ∩ through H u,fun e he => mem_product.mpr
    ⟨mem_inter.mpr ⟨through_iff.mpr (hv e he),through_iff.mpr (hu e he)⟩,mem_univ _⟩,G.pair v u hne⟩
  disjoint := by
    rintro ⟨i,a⟩ _
    obtain ⟨x,y,hne,hx,hy⟩ := hr i
    by_cases he : x = w
    · subst x
      exact ⟨.inr (y,a),by simp [hne.symm],empty_subset _,by simp [hy]⟩
    exact ⟨.inr (x,a),by simp [he],empty_subset _,by simp [hx]⟩
  limited := by
    intro f
    exact ⟨∅,by simp,fun e _ hf => (notMem_empty _ hf).elim⟩

def routeQuery (S : Routes H T P w v M N) (hM : 0 ≤ M) (hN : N ≤ D) :
    Query aux where
  expr := witness H T P w
  scale := D
  cap := 2+M
  pos := by positivity
  regular := by
    have hh := S.regular
    refine ⟨hh.fits,?_,hh.influence⟩
    intro y D₁ Y
    exact (hh.mass Y).trans (mul_le_mul_of_nonneg_left hN (zero_le_one.trans Y.one))

end
end ListEFL.Flow.Matrix
end FlowRoutes

section FlowRouteSizes
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P : I × C → Finset (I × C)} {w : V} {t : ℝ}

omit [Fintype V]
theorem route_all_global (S : Routes H T P w v (r*(N/n)) N)
    (hn : 2 ≤ n) (hN : n ≤ N) (hl : 17 ≤ l) (hm : N ≤ n^17)
    (h₁ : 0 ≤ r*(N/n)) (h₂ : N ≤ (2+r)*N) :
    (routeQuery S h₁ h₂).Global n N l := by
  have hp : 0 < n := by linarith only [hn]
  have hh : n ≤ (routeQuery S h₁ h₂).ratio := by
    dsimp [Query.ratio,routeQuery]
    apply (le_div_iff₀ (by positivity)).mpr
    have hg : n*(r*(N/n)) = r*N := by field_simp
    linarith only [hg,hN]
  apply global_from (k := 16) (by linarith only [hn]) hl hh
  rw [show n^17 = n^16*n by ring] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left hh (by positivity))

theorem route_one_global (S : Routes H T P w v 0 (N/n))
    (hn : 2 ≤ n) (hl : 2 ≤ l) (hm : n^2 ≤ N)
    (h₂ : N/n ≤ 2*(N/n)) :
    (routeQuery S le_rfl h₂).Global n N l := by
  have hp : 0 < n := by linarith only [hn]
  have he : (routeQuery S le_rfl h₂).ratio = N/n := by
    dsimp [Query.ratio,routeQuery]
    ring
  apply global_from (k := 1) (by linarith only [hn]) hl
  · rw [he]
    exact (le_div_iff₀ hp).mpr (by rw [← sq];exact hm)
  rw [he,pow_one,mul_div_cancel₀ _ hp.ne']

omit [Fintype C] in
/-- The simultaneous estimate gives a lower bound for the *number* of
usable helper assignments, including both nonuse requirements. -/
theorem count_witnesses (ht : Repair.Matching (edge H) T) (S : Finset (I × C))
    (z : I → V) (w : V) (c : C) :
    (witness H S (receiver H z c) w).value (Series.coeff T) =
    ((S.filter fun e => e ∈ T ∧
      (¬∃ i, z e.1 ∈ H i ∧ (i,c) ∈ T) ∧
      ¬∃ i, w ∈ H i ∧ (i,e.2) ∈ T).card : ℝ) := by
  rw [witness_value,← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  change Series.coeff T e * free H (Series.coeff T) univ (z e.1) c *
    free H (Series.coeff T) univ w e.2 = _
  rw [free_matching ht,free_matching ht]
  simp only [mem_univ,true_and]
  unfold Series.coeff
  split_ifs <;> simp_all

omit [Fintype C] in
theorem count_one (ht : Repair.Matching (edge H) T) (S : Finset (I × C)) (w : V) :
    (witness H S (fun _ => ∅) w).value (Series.coeff T) =
    ((S.filter fun e => e ∈ T ∧ ¬∃ i, w ∈ H i ∧ (i,e.2) ∈ T).card : ℝ) := by
  rw [witness_value,← sum_boole]
  refine sum_congr rfl fun e _ => ?_
  rw [free_matching ht]
  simp only [mem_univ,true_and,openMass,sum_empty,sub_zero,mul_one]
  unfold Series.coeff
  split_ifs <;> simp_all

end
end ListEFL.Flow.Matrix
end FlowRouteSizes

section FlowTasks
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}

/-- Tests are assembled as finite sets, so different requirements can
share a matching. -/
def Approx (U : Query (edge (C := C) H)) (W : I → C → ℝ) (T : Finset (I × C)) (d : ℝ) :=
  |U.expr.value (Series.coeff T) - U.expr.value (weight W)| ≤ 32*d*U.scale

def Task (H : I → Finset V) (W : I → C → ℝ) (n N d : ℝ) (l : ℕ)
    (P : Finset (I × C) → Finset C → Prop) : Prop :=
  ∃ (F : Finset (Query (edge (C := C) H))) (G : Finset (C × Query (edge (C := C) H))),
    (F.card : ℝ) ≤ N^l ∧ (G.card : ℝ) ≤ N*n^l ∧
    (∀ Q ∈ F, Q.Global n N l) ∧
    (∀ j ∈ G, n ≤ j.2.ratio ∧ j.2.Local Prod.snd j.1) ∧
    ∀ T Z, Repair.Matching (edge H) T → (∀ e ∈ T, 0 < weight W e ∧ e.2 ∉ Z) →
      (∀ Q ∈ F, Approx Q W T d) → (∀ j ∈ G, j.1 ∉ Z → j.2.Close T (weight W) (2*d)) → P T Z

namespace Task
omit [Fintype V]
theorem map (h : Task H W n N d l P) (f : ∀ T Z, P T Z → Q T Z) :
    Task H W n N d l Q := by
  obtain ⟨F,G,h₁,h₂,hf,hg,hp⟩ := h
  exact ⟨F,G,h₁,h₂,hf,hg,fun T Z ht he ha hb => f T Z (hp T Z ht he ha hb)⟩

variable {P' : J → Finset (I × C) → Finset C → Prop}
theorem global_task (hn : 0 ≤ n) (hN : 0 ≤ N) (hS : (S.card : ℝ) ≤ N^l)
    (h : ∀ i ∈ S, ∃ q : Query (edge (C := C) H), q.Global n N l ∧
      ∀ T Z, Repair.Matching (edge H) T → (∀ e ∈ T, 0 < weight W e ∧ e.2 ∉ Z) →
        Approx q W T d → P' i T Z) :
    Task H W n N d l (fun T Z => ∀ i ∈ S, P' i T Z) := by
  choose q hq using fun i : ↥S => h i.val i.property
  refine ⟨univ.image q,∅,?_,?_,?_,by simp,?_⟩
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    simpa using hS
  · simpa using (mul_nonneg hN (pow_nonneg hn l))
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (hq i).1
  · intro T Z ht he ha _ i hi
    exact (hq ⟨i,hi⟩).2 T Z ht he (ha _ (mem_image_of_mem _ (mem_univ _)))

theorem local_task (hN : 0 ≤ N) (hS : (S.card : ℝ) ≤ N*n^l)
    (h : ∀ i ∈ S, ∃ c : C, ∃ q : Query (edge (C := C) H), n ≤ q.ratio ∧ q.Local Prod.snd c ∧
      ∀ T Z, Repair.Matching (edge H) T → (∀ e ∈ T, 0 < weight W e ∧ e.2 ∉ Z) →
        (c ∉ Z → q.Close T (weight W) (2*d)) → P' i T Z) :
    Task H W n N d l (fun T Z => ∀ i ∈ S, P' i T Z) := by
  choose c q hq using fun i : ↥S => h i.val i.property
  let f := fun i => (c i,q i)
  refine ⟨∅,univ.image f,?_,?_,by simp,?_,?_⟩
  · simpa using (pow_nonneg hN l)
  · apply le_trans (Nat.cast_le.mpr card_image_le)
    simpa using hS
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨(hq i).1,(hq i).2.1⟩
  · intro T Z ht he _ ha i hi
    exact (hq ⟨i,hi⟩).2.2 T Z ht he (ha (f ⟨i,hi⟩) (mem_image_of_mem _ (mem_univ _)))

end Task

end
end ListEFL.Flow.Matrix
end FlowTasks

section FlowCollect
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}

omit [Fintype V]
theorem enlarge {q : Query (edge (C := C) H)} (h : q.Global n N k)
    (hn : 1 ≤ n) (hl : k ≤ l) : q.Global n N l := by
  have hu := hn.trans h.large
  exact ⟨h.large,h.tests.trans (pow_le_pow_right₀ hu hl),
    h.loss.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn hl) (zero_le_one.trans hu))⟩

theorem Task.raise (h : Task H W n N d k P) (hn : 1 ≤ n) (hN : 1 ≤ N) (hl : k ≤ l) :
    Task H W n N d l P := by
  obtain ⟨F,G,h₁,h₂,hf,hg,hp⟩ := h
  exact ⟨F,G,h₁.trans (pow_le_pow_right₀ hN hl),h₂.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn hl) (zero_le_one.trans hN)),
    (fun q hq => enlarge (hf q hq) hn hl),hg,hp⟩

theorem Task.join (h : Task H W n N d l P) (h' : Task H W n N d l Q)
    (hn : 2 ≤ n) (hN : n ≤ N) :
    Task H W n N d (l+1) (fun T Z => P T Z ∧ Q T Z) := by
  obtain ⟨F,G,h₁,h₂,hf,hg,hp⟩ := h
  obtain ⟨F',G',h₃,h₄,hf',hg',hp'⟩ := h'
  have ha : 1 ≤ n := by linarith only [hn]
  have hc := (zero_le_one.trans ha)
  have hb := hc.trans hN
  refine ⟨F ∪ F',G ∪ G',?_,?_,?_,?_,?_⟩
  · apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add,pow_succ]
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left (hn.trans hN) (pow_nonneg hb l)]
  · apply le_trans (Nat.cast_le.mpr (card_union_le _ _))
    rw [Nat.cast_add,pow_succ]
    linarith only [h₂,h₄,mul_le_mul_of_nonneg_left hn (mul_nonneg hb (pow_nonneg hc l))]
  · intro q hq
    rcases mem_union.mp hq with hu|hu
    · exact enlarge (hf _ hu) ha (Nat.le_succ _)
    exact enlarge (hf' _ hu) ha (Nat.le_succ _)
  · intro j hj
    exact (mem_union.mp hj).elim (hg j) (hg' j)
  · intro T Z ht he hu hv
    exact ⟨hp T Z ht he (fun q hq => hu _ (mem_union_left _ hq))
      (fun j hj => hv _ (mem_union_left _ hj)),
      hp' T Z ht he (fun q hq => hu _ (mem_union_right _ hq))
      (fun j hj => hv _ (mem_union_right _ hj))⟩

theorem Task.add (h : Task H W n N d k P) (h' : Task H W n N d l Q)
    (hn : 2 ≤ n) (hN : n ≤ N) :
    Task H W n N d (max k l + 1) (fun T Z => P T Z ∧ Q T Z) :=
  have ha : 1 ≤ n := by linarith only [hn]
  (h.raise ha (ha.trans hN) (le_max_left k l)).join
    (h'.raise ha (ha.trans hN) (le_max_right _ _)) hn hN

end
end ListEFL.Flow.Matrix
end FlowCollect

section FlowExecute
namespace ListEFL.Flow.Matrix
open Finset
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → C → ℝ} {L : I → Finset C} {U : Finset C}
    {n N K r d q ε η : ℝ} {i j : I} {v u : V} {c a : C} {s : Finset I} {T : Finset (I × C)}
variable {X : Type} [Fintype X] {x y : I × C → ℝ} {D M : ℝ} {k l : ℕ}
    {A B R : Finset I} {F : Finset C} {α : I × C → ℝ}
local notation "aux" => (edge (C := C) H)
variable {P Q : Finset (I × C) → Finset C → Prop}
    {J : Type} {Z : Finset C} {j₀ : J} {S : Finset J}

def Success (H : I → Finset V) (W : I → C → ℝ) (a : ℝ)
    (P : Finset (I × C) → Finset C → Prop) :=
  ∃ (T : Finset (I × C)) (Z : Finset C), Repair.Matching (edge H) T ∧
    (∀ e ∈ T, 0 < weight W e ∧ e.2 ∉ Z) ∧ (Z.card : ℝ) ≤ a ∧ P T Z

theorem execute (hr : 0 ≤ r) (hk : 0 ≤ K) (hd : 0 < d) (hd' : d ≤ 1/4)
    (l k : ℕ) (hl : 3 ≤ l) :
    ∃ n₀ : ℝ, ∀ n N : ℝ, n₀ ≤ n →
      ∀ (I V C : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
        [Fintype C] [DecidableEq C] (H : I → Finset V) (W : I → C → ℝ)
        (P : Finset (I × C) → Finset C → Prop), Geometry H r n N →
        (∀ i, (H i).Nonempty) → (Fintype.card C : ℝ) ≤ n*N → Weights H W K N →
        Task H W n N d l P → Success H W (N/n^k) P := by
  obtain ⟨n₀,h₀⟩ := round_weights hr hk hd hd' l k hl
  refine ⟨n₀,?_⟩
  intro n N hn I V C _ _ _ _ _ _ H W P D he hc hw ht
  obtain ⟨F,G,h₁,h₂,hf,hg,hp⟩ := ht
  let u := Fintype.equivFin ↥F
  let v := Fintype.equivFin ↥G
  let I₁ := Fin (Fintype.card ↥F)
  let I₂ := Fin (Fintype.card ↥G)
  let f := fun i : I₁ => (u.symm i).val
  let g := fun i : I₂ => (v.symm i).val.2
  let c := fun i : I₂ => (v.symm i).val.1
  have ha : (Fintype.card I₁ : ℝ) ≤ N^l := by simpa [I₁] using h₁
  have hb : (Fintype.card I₂ : ℝ) ≤ N*n^l := by simpa [I₂] using h₂
  obtain ⟨T,Z,hT,hh,hZ,hF,hG⟩ := h₀ n N hn I V C I₁ I₂ H W c f g D he hc hw ha hb
    (fun i => hf _ (u.symm i).property) (fun i => (hg _ (v.symm i).property).1)
    (fun i => (hg _ (v.symm i).property).2)
  refine ⟨T,Z,hT,hh,hZ,hp T Z hT hh ?_ ?_⟩
  · intro q hq
    have hu := hF (u ⟨q,hq⟩)
    simp only [f,Equiv.symm_apply_apply] at hu
    unfold Approx
    linarith only [hu]
  · intro j hj
    have hv := hG (v ⟨j,hj⟩)
    simpa only [c,g,Equiv.symm_apply_apply] using hv

end
end ListEFL.Flow.Matrix
end FlowExecute
