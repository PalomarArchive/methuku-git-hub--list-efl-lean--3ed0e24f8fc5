module

public import ListEFL.WorkingLists

@[expose] public section

section RawStage
namespace ListEFL

namespace Instance
open Finset
variable {n t : ℕ} (J : Instance n t)

/-- Data on initial graph lists and earlier uses. -/
structure RawStage (d Q : ℕ) where
  F : Front J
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
  order : 2 ≤ n
  a : F.V → ℕ
  P : F.V → Finset J.Colour
  T : F.V → Finset J.Colour
  L : ↥F.S → Finset J.Colour
  sub : ∀ i, L i ⊆ J.lists i.val
  prior : ∀ i : ↥F.S, ∀ j hj, (J.edges i.val ∩ J.edges j).Nonempty →
    ∃ v ∈ F.H i, F.g j hj ∈ T v
  data : Working.Setup F.H P L F.e T a t n d k error b l h q

theorem raw_stage (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (n t : ℕ) (J : Instance n t), 0 < t → RawStage J d Q → J.Solved := by
  classical
  obtain ⟨Q,hq,h⟩ := Working.finish d hd
  refine ⟨Q,hq,?_⟩
  intro n t J ht X
  obtain ⟨p,hp,hp'⟩ := h X.q n t X.k X.error X.b X.l X.h X.big X.growth
    ht X.order X.size X.small _ _ _ _ _ _ _ _ _ _ X.data
  let L i := Working.avail X.F.H X.L X.T i
  have hs (i) : L i ⊆ J.lists i.val := sdiff_subset.trans (X.sub i)
  refine J.extend_plain X.F.S X.F.g X.F.listed X.F.proper X.F.meet hs ?_ p ?_ hp'
  · intro i j hj hm hc
    obtain ⟨v,hv,hu⟩ := X.prior i j hj hm
    exact (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨v,hv,hu⟩)
  · intro i
    refine mem_sdiff.mpr ⟨(hp i).1,?_⟩
    intro hh
    obtain ⟨v,hv,hu⟩ := mem_biUnion.mp hh
    exact (hp i).2 v hv hu

end Instance

/-- The earlier colouring and quantitative estimates on the original
working lists. These must still be deduced from the hypotheses
of the mixed branch of Theorem 5.1. -/
def MixedRaw : Prop :=
  ∀ (m b : ℕ → ℕ) (P : ∀ j, Instance (m j) (b j)),
    (∀ j, j+1 ≤ m j ∧ 1 ≤ b j) →
    ∀ ε : ℝ, 0 < ε → (∀ j, (P j).Mixed ε (tolerance j)) →
    ∃ d : ℕ, 0 < d ∧ ∀ Q : ℕ, 0 < Q → ∃ j, Nonempty ((P j).RawStage d Q)

theorem mixed_of_raw (h : MixedRaw) : MixedCompletion := by
  intro m b P hn ε he hm
  obtain ⟨d,hd,hp⟩ := h m b P hn ε he hm
  obtain ⟨Q,hq,hQ⟩ := Instance.raw_stage d hd
  obtain ⟨j,⟨X⟩⟩ := hp Q hq
  exact ⟨j,hQ _ _ _ (hn j).2 X⟩

theorem of_raw (hD : Scale.Designs) (hC : CommonPreparation)
    (hM : MixedRaw) (hF : FractionalCompletion) : BoundedCodegree :=
  bounded_iff_completions.mpr
    ⟨common_of_preparation hD hC,mixed_of_raw hM,hF⟩

end ListEFL
end RawStage

section Sharpness
/-! # Matching obstruction for identical lists -/
namespace ListEFL
open Finset

/-- Every colour class has at most floor(n/r) edges, counting parallel copies. -/
theorem packing_bound {n k r : ℕ} {ι : Type} {H : ι → Finset (Fin n)} {s : Finset ι}
    (hr : 0 < r) (hh : ∀ i ∈ s, r ≤ (H i).card)
    (h : Colourable H s (fun _ => (univ : Finset (Fin k)))) :
    s.card ≤ k * (n / r) := by
  obtain ⟨f,_,hf⟩ := h
  let F (c : Fin k) := univ.filter (fun i : ↥s => f i = c)
  have cap (c : Fin k) : (F c).card ≤ n / r := by
    have hcap := sum_cards_le (k := 1) (F c) (fun i => H i.val) univ
      (fun _ _ => subset_univ _) (by
        intro x _
        apply card_le_one.mpr
        intro i hi j hj
        obtain ⟨hi,hx⟩ := mem_filter.mp hi
        obtain ⟨hj,hy⟩ := mem_filter.mp hj
        by_contra he
        exact hf i j he ⟨x,mem_inter.mpr ⟨hx,hy⟩⟩
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
    have hle := sum_le_sum (s := F c) (fun i _ => hh i.val i.property)
    rw [sum_const,Nat.nsmul_eq_mul] at hle
    rw [one_mul,card_univ,Fintype.card_fin] at hcap
    exact (Nat.le_div_iff_mul_le hr).mpr (hle.trans hcap)
  have he : ∑ c, (F c).card = s.card := by
    simp only [F,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,card_univ,Fintype.card_coe]
  have hle := sum_le_sum (s := univ) (fun c _ => cap c)
  rwa [he,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin] at hle

theorem sharp_of_many {n k : ℕ} {ι : Type} {H : ι → Finset (Fin n)} {s : Finset ι}
    (hh : ∀ i ∈ s, 2 ≤ (H i).card) (hs : k * (n / 2) < s.card) :
    ¬ Choosable H s k := by
  intro h
  exact hs.not_ge (packing_bound (by decide : 0 < 2) hh (h (Fin k) (fun _ => univ)
    fun _ _ => by rw [card_univ,Fintype.card_fin]))

end ListEFL
end Sharpness
