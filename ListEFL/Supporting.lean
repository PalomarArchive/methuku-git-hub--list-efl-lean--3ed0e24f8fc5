module

public import ListEFL.MainResult
public import ListEFL.FurtherResults

public section

/-! # Supporting results for the bounded-codegree list theorem -/

namespace ListEFL
open Finset
variable {n : ℕ} {ι C : Type}

/-- The degree-capped formulation is equivalent to the form with minimum edge size two. -/
theorem equivalent_forms : BoundedCodegree ↔ UniformCore :=
  uniform_iff_core

/-- Theorem 1.1 implies the large-order list conjecture of Faber. -/
theorem linear_corollary : BoundedCodegree → LargeFaber :=
  faber_of_bounded

/-- The list bound follows from a degree condition alone. -/
theorem bounded_degree_case {t d : ℕ} {H : ι → Finset (Fin n)} {s : Finset ι}
    (hn : 0 < n) (ht : 0 < t) (hd : DegreeLE H s d)
    (h : d * (d - 1) ≤ t * t * n) : Choosable H s (t * n) :=
  choosable_of_degree hn ht hd h

/-- The list bound follows from pair capacity if every edge is sufficiently large. -/
theorem large_edges_case {t r : ℕ} {H : ι → Finset (Fin n)} {s : Finset ι}
    (hr : ∀ i ∈ s, r ≤ (H i).card) (hr2 : 2 ≤ r)
    (hc : CodegreeLE H s t) (h : n - 1 ≤ r * (r - 1)) : Choosable H s (t * n) :=
  choosable_of_min_size hr hr2 hc h

/-- Exact reduction to a finite palette with fewer colours than rows.
There is no injectivity assumption on the row map H. -/
theorem finite_case_reduction {t : ℕ} (hn : 0 < n) (ht : 0 < t) :
    AbstractAt n t ↔
      ∀ (I D : Type) [Fintype I] [Fintype D] (H : I → Finset (Fin n)) (L : I → Finset D),
        t * n < Fintype.card I → Fintype.card I ≤ t * n.choose 2 →
        Fintype.card D < Fintype.card I → (∀ c, ∃ i, c ∈ L i) →
        (∀ i, 2 ≤ (H i).card) → CodegreeLE H univ t → (∀ i, (L i).card = t * n) →
        (∃ i, (H i).card * ((H i).card - 1) < n - 1) → Colourable H univ L := by
  rw [abstract_iff_core hn ht]
  constructor
  · intro h I D _ _ H L _ _ _ _ hs hc hl _
    exact h I H univ (fun i _ => hs i) hc D L (fun i _ => (hl i).ge)
  · intro h
    apply (abstract_iff_core hn ht).mp
    apply (abstract_iff_finite hn ht).mpr
    intro P
    exact h P.Row P.Colour P.edges P.lists P.many P.few P.smallPalette P.used
      P.size P.codeg P.exactLists P.shortEdge

/-- Either near-uniform list weights meet the specified load bounds
or nonnegative vertex-colour prices and real row prices give a strict
dual certificate. In the second alternative the first sum counts
omitted incidences and the second counts deviations on the listed entries. -/
theorem fractional_alternative {N : ℕ} [Fintype ι] [Fintype C] [DecidableEq C]
    {H : ι → Finset (Fin n)} {L : ι → Finset C} {δ : ℝ}
    (hN : 0 < N) (hd : DegreeLE H univ N) (hL : ∀ i, (L i).card = N)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (τ : ℝ) (R : Fin n → ℝ) :
    (∃ w : ι → C → ℝ, (∀ i c, c ∉ L i → w i c = 0) ∧
      (∀ i, ∑ c ∈ L i, w i c = 1) ∧
      (∀ i, ∀ c ∈ L i, (1 - δ) / N ≤ w i c ∧ w i c ≤ (1 + δ) / N) ∧
      (∀ x c, ∑ i ∈ univ.filter (fun i => x ∈ H i), w i c ≤ 1 - δ * τ * R x)) ∨
    (∃ (z : Fin n × C → ℝ) (y : ι → ℝ), (∀ p, 0 ≤ z p) ∧
      (∑ p : Fin n × C, ((N : ℝ) -
        ((univ.filter fun i => p.1 ∈ H i).filter fun i => p.2 ∈ L i).card) * z p) +
      (∑ i, ∑ c ∈ L i, |(∑ x ∈ H i, z (x,c)) - y i|) < N * τ * ∑ p, R p.1 * z p) :=
  Fractional.weights_or_certificate hN hd hL hδ hδ' τ R

/-- For m ≥ 4 and nonnegative coordinates, one rounding works simultaneously
for every array of binary observations. Each unordered pair occurs twice,
so the first estimate gives rounding cost at most 6E/m for unordered error E. -/
theorem pair_sum_rounding {α σ : Type} [DecidableEq α] {U : Finset α} {x : α → ℝ}
    (hm : 4 ≤ U.card) (hx : ∀ i ∈ U, 0 ≤ x i) :
    ∃ y : α → ℝ, ((∀ i ∈ U, y i = 1/2) ∨ (∀ i ∈ U, y i = 0 ∨ y i = 1)) ∧
      U.card * (∑ i ∈ U, |x i - y i|) ≤
        3 * ∑ i ∈ U, ∑ j ∈ U.erase i, min |x i + x j| |x i + x j - 1| ∧
      ∀ (S : Finset σ) (B : α → α → σ → ℝ),
        (∀ i ∈ U, ∀ j ∈ U.erase i, ∀ a ∈ S, B i j a = 0 ∨ B i j a = 1) →
        (∑ i ∈ U, ∑ j ∈ U.erase i, ∑ a ∈ S, |y i + y j - B i j a|) ≤
          7 * ∑ i ∈ U, ∑ j ∈ U.erase i, ∑ a ∈ S, |x i + x j - B i j a| := by
  obtain ⟨y, hp, h, h'⟩ := Rounding.round_positions (σ := σ) hm hx
  rw [Rounding.total_eq] at h
  exact ⟨y, hp, h, h'⟩

/-- One weighted test controls all later exclusions. A zero denominator contributes zero. -/
theorem future_exclusions [DecidableEq C] {s : Finset ι} {P T O : ι → Finset C}
    {k q : ℕ} (hp : ∀ e ∈ s, (P e).card = q) (ho : ∀ e ∈ s, P e ⊆ O e)
    (hk : ∀ c, (s.filter fun e => c ∈ T e).card ≤ k) {u : ℝ} (hu : 0 ≤ u)
    (ha : (∑ f ∈ s, ∑ e ∈ s,
      (↑((P e \ P f) ∩ T e).card : ℝ) / (↑(P e \ P f).card : ℝ)) ≤ u^2)
    (B : Finset C) (hb : B.card < q) :
    (∑ e ∈ s, (↑(q - B.card - (O e \ (B ∪ T e)).card : ℕ) : ℝ)) ≤
      (↑(q - B.card : ℕ) : ℝ) * (2 * k + 2 * u) := by
  exact Exclusions.future_exclusions hp ho hk hu ha B hb

/-- Delete the prescribed number of incidences at each vertex, leaving all columns even. -/
theorem parity_adjustment {V : Type} [Fintype V] [DecidableEq V]
    [Fintype C] [DecidableEq C] {b : V → ℕ} {t M k L q : ℕ}
    (A : V → Finset C) (hm : 2 ≤ Fintype.card V)
    (ht : 2*M ≤ t * Fintype.card V) (hb : ∀ v, t ≤ b v ∧ b v ≤ M)
    (hk : ∀ v, (univ \ A v).card ≤ k)
    (hs : ∀ c ∈ univ.filter (fun c => (univ.filter fun v => c ∈ A v).card % 2 = 1),
      k + 2*M ≤ t * (univ.filter fun v => c ∈ A v).card)
    (hb' : (univ.filter fun c => (univ.filter fun v => c ∈ A v).card % 2 = 1).card ≤ ∑ v, b v)
    (hpar : (∑ v, b v) % 2 = (∑ c, (univ.filter fun v => c ∈ A v).card) % 2)
    (hl : L + 2*k + 2*M ≤ Fintype.card C)
    (hq : (∑ v, b v) - (univ.filter fun c =>
      (univ.filter fun v => c ∈ A v).card % 2 = 1).card ≤ 2*(L*q)) :
    ∃ D : V → Finset C, (∀ v, D v ⊆ A v ∧ (D v).card + b v = (A v).card) ∧
      ∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
        (univ.filter fun v => c ∈ A v).card ≤ (univ.filter fun v => c ∈ D v).card + (2*q+1) := by
  exact Parity.adjust_of_even A hm ht hb hk hs hb' hpar hl hq

/-- Truncated complement count on an arbitrary vertex subset, retaining the exact second term. -/
theorem truncated_count {t s : ℕ} {E : ι → Finset (Fin n)} {A H J : Finset ι}
    (hc : CodegreeLE E J t) (ha : A ⊆ J) (hh : H ⊆ J) (hd : Disjoint A H)
    (hs : A.card + H.card ≤ s + t) (W : Finset (Fin n)) :
    W.card * (W.card - 1) * A.card +
      (∑ i ∈ H, (W ∩ E i).card * ((W ∩ E i).card - 1)) ≤
      2 * (W.card - 1) * (∑ x ∈ W, min s (A.filter fun i => x ∉ E i).card) +
        W.card * (W.card - 1) * t := by
  exact Large.truncated_count hc ha hh hd hs W

/-- The matching obstruction for equal lists, in particular at odd orders. -/
theorem sharpness {k : ℕ} {H : ι → Finset (Fin n)} {s : Finset ι}
    (hh : ∀ i ∈ s, 2 ≤ (H i).card) (hs : k * (n / 2) < s.card) :
    ¬ Choosable H s k := by
  exact sharp_of_many hh hs

/-- The degree equations and parity imply membership in the integer span under local density. -/
theorem triangle_lattice {V G : Type} [DecidableEq V] [Fintype V] [Fintype ι]
    [Fintype C] [Nonempty C] [DecidableEq C] [AddCommGroup G]
    {H : ι → Finset V} {L : ι → Finset C} {D : C → Finset V}
    {k r : ℕ} (B : V → C → Finset V)
    (hv : 4*k < Fintype.card V) (hc : 4*r < Fintype.card C)
    (hp : ∀ i, (H i).card = 2) (hi : Function.Injective H)
    (hr : ∀ i, (univ \ L i).card ≤ r)
    (hx : ∀ x, (univ.filter fun c => x ∉ D c).card ≤ r)
    (hd : ∀ c, (univ \ D c).card ≤ k)
    (hb : ∀ c, ∀ x ∈ D c, (B x c).card ≤ k)
    (he : ∀ c, ∀ x ∈ D c, ∀ y ∉ B x c, ∃ i, H i = {x,y} ∧ c ∈ L i ∧ H i ⊆ D c)
    (a : ι → G) (b : V → C → G) (m : ι → ℕ)
    (deg : ∀ x, (∑ i ∈ univ.filter (fun i => x ∈ H i), m i) =
      (univ.filter fun c => x ∈ D c).card)
    (par : ∀ c, (D c).card % 2 = 0) :
    (∑ i, m i • a i) + (∑ c, ∑ x ∈ D c, b x c) ∈
      AddSubgroup.closure {g | ∃ i c, (c ∈ L i ∧ H i ⊆ D c) ∧ g = a i + ∑ x ∈ H i, b x c} := by
  exact Design.lattice (Design.rich_of_dense B hv hc hp hi hr hx hd hb he) a b m deg par

/-- A nonnegative integral decomposition colours all labelled copies with the specified supports. -/
theorem colour_parallel {V J : Type} [DecidableEq V] [DecidableEq C] [Fintype ι]
    [Fintype C] [Fintype J] [DecidableEq ι] {H : ι → Finset V} {L : ι → Finset C}
    {D : C → Finset V} {m : ι → ℕ} {w : ι → C → ℕ}
    (hp : ∀ i, (H i).Nonempty) (hL : ∀ i c, 0 < w i c → c ∈ L i)
    (hr : ∀ i, ∑ c, w i c = m i)
    (hd : ∀ x c, (∑ i ∈ univ.filter (fun i => x ∈ H i), w i c) = if x ∈ D c then 1 else 0)
    (p : J → ι) (hm : ∀ i, (univ.filter fun j => p j = i).card = m i) :
    ∃ f : J → C, (∀ j, f j ∈ L (p j)) ∧
      (∀ j k, j ≠ k → (H (p j) ∩ H (p k)).Nonempty → f j ≠ f k) ∧
      ∀ x c, x ∈ D c ↔ ∃ j, x ∈ H (p j) ∧ f j = c := by
  exact Design.assign (w := w) hp ⟨hL,hr,hd⟩ p hm

/-- Simultaneous avoidance in a product of permutations with varying alphabet sizes. -/
theorem permutation_avoidance {A : Type} [DecidableEq ι] [Fintype ι] [Fintype A]
    [DecidableEq A] {X : A → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
    (S : ι → Finset A) (u v : ι → ∀ a, X a) (Γ : ι → Finset ι) (w : ι → ℝ)
    (hΓ : ∀ i j, j ≠ i → j ∉ Γ i → ∀ a ∈ S i, a ∈ S j →
      u j a ≠ u i a ∧ v j a ≠ v i a)
    (hw : ∀ i, 0 ≤ w i ∧ w i < 1)
    (hb : ∀ i, (↑(∏ a ∈ S i, Fintype.card (X a)) : ℝ)⁻¹ ≤
      w i * ∏ j ∈ Γ i, (1 - w j)) :
    ∃ σ : ∀ a, Equiv.Perm (X a), ∀ i, ∃ a ∈ S i, σ a (u i a) ≠ v i a := by
  exact Permutations.exists_permutations S u v Γ w hΓ hw hb

/-- Fewer than tn common omissions give a colouring for any multigraph of multiplicity at most t. -/
theorem almost_common_graph [DecidableEq C] {t : ℕ} {H : ι → Finset (Fin n)}
    {s : Finset ι} {L : ι → Finset C} {T : Finset C}
    (hn : 0 < n) (ht : 0 < t) (hc : CodegreeLE H s t)
    (hh : ∀ i ∈ s, (H i).card = 2) (hs : T.card = t*n)
    (hm : (∑ i ∈ s, (T \ L i).card) < t*n) : Colourable H s L := by
  exact common_graph hn ht hc hh hs hm

/-- Private candidates supported on pairwise intersecting edges can replace common colours. -/
theorem mixed_candidates_graph [DecidableEq C] {t k : ℕ} {H : ι → Finset (Fin n)}
    {s : Finset ι} {L P : ι → Finset C} {T : Finset C}
    (hn : 0 < n) (ht : 0 < t) (hc : CodegreeLE H s t)
    (hh : ∀ i ∈ s, (H i).card = 2) (hs : T.card + k = t*n)
    (hm : (∑ i ∈ s, (T \ L i).card) < t*n)
    (hp : ∀ i ∈ s, P i ⊆ L i \ T ∧ k ≤ (P i).card)
    (hi : ∀ i ∈ s, ∀ j ∈ s, ∀ c ∈ P i, c ∈ P j → (H i ∩ H j).Nonempty) :
    Colourable H s L := by
  exact mixed_graph hn ht hc hh hs hm hp hi

/-- Hall sufficiency for prescribed endpoint quotas on labelled rows. -/
theorem endpoint_quotas {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (H : I → Finset V) (b : V → ℕ) (ht : ∑ v, b v = Fintype.card I)
    (hX : ∀ X : Finset V, (univ.filter fun i => H i ⊆ X).card ≤ ∑ v ∈ X, b v) :
    ∃ o : I → V, (∀ i, o i ∈ H i) ∧ ∀ v, (univ.filter fun i => o i = v).card = b v := by
  exact Orientation.quotas H b ht hX

/-- A deterministic reserved graph with simultaneous lower bounds on cuts. -/
theorem reserved_cuts {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    (H : I → Finset V) {t D r d : ℕ}
    (hpairs : ∀ i, (H i).card = 2)
    (hcopies : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hD : ∀ x, t * Fintype.card V ≤ (univ.filter fun i => x ∈ H i).card + D)
    (hr : 0 < r) (hd : 2*d + 2*D ≤ (Fintype.card V / (r*r)) * t) :
    ∃ R : Finset I, (∀ v, 2*d ≤ (R.filter fun i => v ∈ H i).card ∧
      (R.filter fun i => v ∈ H i).card ≤ 2*r*(Fintype.card V / (r*r) + 1)*t) ∧
      ∀ S : Finset I, R ⊆ S → ∀ X : Finset V, min X.card Xᶜ.card * d ≤
        (S.filter fun i => (H i ∩ X).card = 1).card := by
  exact Reserve.select H hpairs hcopies hD hr hd

/-- A perfect matching on an even demand set in the available rows. -/
theorem matching_on_support {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [DecidableEq I] (H : I → Finset V) (T : Finset I) (A : Finset V)
    {t D : ℕ} (ht : 0 < t)
    (hpairs : ∀ i, (H i).card = 2)
    (hcopies : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (he : A.card % 2 = 0)
    (hd : ∀ x ∈ A, t * Fintype.card V ≤ (T.filter fun i => x ∈ H i).card + D)
    (hsize : 2*D ≤ t*A.card) :
    ∃ M ⊆ T, ∀ v, (M.filter fun i => v ∈ H i).card = if v ∈ A then 1 else 0 := by
  exact Reserve.perfect H T A hpairs ht hcopies he hd hsize

/-- Private palettes with arbitrary permitted overlap and Hall capacities. -/
theorem private_graph {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [DecidableEq C] {t h a b l K : ℕ} (H : I → Finset V) (P : V → Finset C) (L : I → Finset C)
    (hpairs : ∀ i, (H i).card = 2)
    (hcopies : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hK : 4 ≤ K) (hsizes : ∀ v, K ≤ (P v).card)
    (hh : ∀ c, (univ.filter fun v => c ∈ P v).card ≤ h)
    (hrow : ∀ i, ∀ v ∈ H i, (P v \ L i).card ≤ a)
    (hcol : ∀ v, ∀ c ∈ P v, (univ.filter fun i => v ∈ H i ∧ c ∉ L i).card ≤ b)
    (hover : ∀ v w, v ≠ w → (P v ∩ P w).card ≤ l)
    (hbudget : 8 * (a + b + l + 3 * (t * (h-1))) ≤ K)
    (hX : ∀ X : Finset V, (univ.filter fun i => H i ⊆ X).card ≤ ∑ v ∈ X, (P v).card) :
    ∃ (o : I → V) (f : I → C), (∀ i, o i ∈ H i ∧ f i ∈ L i ∧ f i ∈ P (o i) ∧
      ∀ v ∈ H i, v ≠ o i → f i ∉ P v) ∧
      ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  have hP : Private.Bounds H P L t h a b l K :=
    ⟨hpairs,hcopies,hK,hsizes,hh,hrow,hcol,fun _ v _ w _ => hover v w,hbudget⟩
  exact hP.hall hX

/-- An unconditional mixed colouring theorem with a restricted common palette. -/
theorem mixed_local_graph {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [DecidableEq I] [DecidableEq C] {B : Type} [Fintype B] [DecidableEq B]
    (H : I → Finset V) (D : V → Finset B) (W : I → Finset B)
    (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
    {t h a b l K E w : ℕ}
    (hpairs : ∀ i, (H i).card = 2)
    (hcopies : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hK : 4 ≤ K) (hsizes : ∀ v, K ≤ (P v).card)
    (hh : ∀ c, (univ.filter fun v => c ∈ P v).card ≤ h)
    (hrow : ∀ i, ∀ v ∈ H i, (P v \ L i).card ≤ a)
    (hcol : ∀ v, ∀ c ∈ P v, (univ.filter fun i => v ∈ H i ∧ c ∉ L i).card ≤ b)
    (hover : ∀ v w, v ≠ w → (P v ∩ P w).card ≤ l)
    (hbudget : 8 * (a + b + l + 3 * (t * (h-1))) ≤ K)
    (hL : ∀ i, ∀ c ∈ W i, e c ∈ L i) (hdis : ∀ v c, e c ∉ P v)
    (ht : 0 < t) (hE : E ≤ K)
    (hb : ∀ v, (univ.filter fun i => v ∈ H i).card ≤ (D v).card + 2 * (P v).card + E ∧
      (D v).card + 2 * (P v).card ≤ (univ.filter fun i => v ∈ H i).card + E)
    (hs : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card))
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (hD : ∀ v, t * Fintype.card V ≤ (univ.filter fun i => v ∈ H i).card + E)
    (he : ∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
      2 * (E + Fintype.card B + w) ≤ t * (univ.filter fun v => c ∈ D v).card)
    (hcut : 8*E + 2*Fintype.card B ≤ t*Fintype.card V) :
    ∃ f : I → C, (∀ i, f i ∈ L i) ∧
      (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
      (∀ v c, c ∈ D v ↔ ∃ i, v ∈ H i ∧ f i = e c) ∧
      ∀ i, (∃ c, f i = e c) ∨ ∃ v ∈ H i, f i ∈ P v := by
  have hP : Private.Bounds H P L t h a b l K :=
    ⟨hpairs,hcopies,hK,hsizes,hh,hrow,hcol,fun _ v _ w _ => hover v w,hbudget⟩
  exact Demands.mixed_small_common H D W P L e ht hP hL hdis hE hD hb hs hx he hcut

/-- Finite reduction of the last graph to the exact-palette case of Theorem 8.2. -/
theorem mixed_reduction {I V : Type} [Fintype I] [Fintype V] [DecidableEq V]
    [DecidableEq I] [DecidableEq C] {B : Type} [Fintype B] [DecidableEq B]
    (H : I → Finset V) (D : V → Finset B) (W : I → Finset B)
    (P : V → Finset C) (L : I → Finset C) (e : B ↪ C)
    {t h a b l K E w : ℕ}
    (hpairs : ∀ i, (H i).card = 2)
    (hcopies : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hK : 4 ≤ K) (hsizes : ∀ v, K ≤ (P v).card)
    (hh : ∀ c, (univ.filter fun v => c ∈ P v).card ≤ h)
    (hrow : ∀ i, ∀ v ∈ H i, (P v \ L i).card ≤ a)
    (hcol : ∀ v, ∀ c ∈ P v, (univ.filter fun i => v ∈ H i ∧ c ∉ L i).card ≤ b)
    (hover : ∀ v w, v ≠ w → (P v ∩ P w).card ≤ l)
    (hbudget : 8 * (a + b + l + 3 * (t * (h-1))) ≤ K)
    (hL : ∀ i, ∀ c ∈ W i, e c ∈ L i) (hdis : ∀ v c, e c ∉ P v)
    (ht : 0 < t) (hE : E ≤ K)
    (hb : ∀ v, (univ.filter fun i => v ∈ H i).card ≤ (D v).card + 2 * (P v).card + E ∧
      (D v).card + 2 * (P v).card ≤ (univ.filter fun i => v ∈ H i).card + E)
    (hs : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card))
    (hx : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    {s k N u : ℕ} (hn : Fintype.card B + k = N)
    (hN : t * Fintype.card V ≤ N) (hN' : N ≤ 2*t*Fintype.card V)
    (hnear : ∀ v, N ≤ (univ.filter fun i => v ∈ H i).card + E ∧
      (univ.filter fun i => v ∈ H i).card ≤ N ∧ Fintype.card B ≤ (D v).card + E)
    (he : ∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
      Fintype.card V ≤ (univ.filter fun v => c ∈ D v).card + u)
    (hw : ∀ i, Fintype.card B ≤ (W i).card + w)
    (hpos : 0 < s) (hgap : N ≤ s*k) (hv : Fintype.card V ≤ s*u) (hw' : N ≤ s*w)
    (hmin : 2*t ≤ E) (hsmall : 16*((64*s*s)*(64*s*s))*E ≤ t*Fintype.card V)
    (ha : ∀ (J A : Type) [Fintype J] [Fintype A] [DecidableEq A]
        (G : J → Finset V) (Z : V → Finset A) (U : J → Finset A),
      Fintype.card A = N → (∀ i, (G i).card = 2) →
      (∀ x y, x ≠ y → (univ.filter fun i => x ∈ G i ∧ y ∈ G i).card ≤ t) →
      (∀ v, (univ.filter fun i => v ∈ G i).card = (Z v).card) →
      (∀ c, (univ.filter fun v => c ∈ Z v).card % 2 = 0 ∧
        Fintype.card V ≤ (univ.filter fun v => c ∈ Z v).card + u) →
      (∀ v, N ≤ (Z v).card + w) → (∀ i, N ≤ (U i).card + w) →
      (∀ v, ∀ c ∈ Z v, (univ.filter fun i => v ∈ G i ∧ c ∉ U i).card ≤ w) →
      ∃ g : J → A, (∀ i, g i ∈ U i) ∧
        (∀ i j, i ≠ j → (G i ∩ G j).Nonempty → g i ≠ g j) ∧
        ∀ v c, c ∈ Z v ↔ ∃ i, v ∈ G i ∧ g i = c) :
    ∃ f : I → C, (∀ i, f i ∈ L i) ∧
      (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
      (∀ v c, c ∈ D v ↔ ∃ i, v ∈ H i ∧ f i = e c) ∧
      ∀ i, (∃ c, f i = e c) ∨ ∃ v ∈ H i, f i ∈ P v := by
  have hP : Private.Bounds H P L t h a b l K :=
    ⟨hpairs,hcopies,hK,hsizes,hh,hrow,hcol,fun _ v _ w _ => hover v w,hbudget⟩
  exact Demands.mixed_uniform H D W P L e ha hP hL hdis hn ht hN hN' hE hnear hb hs he hw
    hx hpos hgap hv hw' hmin hsmall

/-- Choosing distinguishable copies with simultaneous incidence bounds in Section 8.6. -/
theorem copy_bijections {A T : Type}
    [Fintype A] [DecidableEq A] [Fintype T] [DecidableEq T]
    {X Y : A → Type} [∀ a, Fintype (X a)] [∀ a, DecidableEq (X a)]
    [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {r : ℕ}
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
  exact Permutations.Tests.bijections F p B hX heq hr hrow hcol hmiss hcnt

/-- Balancing all vertex demands in a partition with arbitrarily many groups. -/
theorem balanced_groups {G V : Type}
    [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Fintype C] [DecidableEq C]
    {r : ℕ} (D : V → Finset C) (hG : 0 < Fintype.card G) (hr : 0 < r)
    (hsmall : ∀ v, 12 * (D v)ᶜ.card ≤ r * Fintype.card G)
    (hcount : 16 * Fintype.card V ≤ 2^r) :
    ∃ p : C → G, ∀ g, Fintype.card C / Fintype.card G ≤ (univ.filter fun c => p c = g).card ∧
      (univ.filter fun c => p c = g).card ≤ Fintype.card C / Fintype.card G + 1 ∧
      ∀ v, Fintype.card C / Fintype.card G ≤ ((D v).filter fun c => p c = g).card + r := by
  exact Groups.partition D G hG hr hsmall hcount

/-- Decomposing a degree error matrix into transfers with bounded endpoint loads. -/
theorem paired_transfers {V G J : Type}
    [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [DecidableEq J] {d : ℕ}
    (c : G → J) (p q : Equiv.Perm G)
    (hp : ∀ g, c (p g) ≠ c g) (hq : ∀ g, c (q g) ≠ c g) (hpq : ∀ g, c (p g) ≠ c (q g))
    (Δ : G → V → ℤ) (hv : 2 ≤ Fintype.card V)
    (hzero : ∀ v, ∑ g, Δ g v = 0) (he : ∀ g, (∑ v, Δ g v) % 2 = 0)
    (hd : ∀ g v, -(d : ℤ) ≤ Δ g v ∧ Δ g v ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (x y : I → V) (i j : I → G) (s : I → ℤ),
      (∀ r, x r ≠ y r) ∧ (∀ r, s r = 1 ∨ s r = -1) ∧ (∀ r, c (i r) ≠ c (j r)) ∧
      (∀ g, (univ.filter fun r => g ∈ ({i r,j r} : Finset G)).card ≤
        Fintype.card V * (2*(6*(d+1)))) ∧
      (∀ g v, (univ.filter fun r => g ∈ ({i r,j r} : Finset G) ∧
        v ∈ ({x r,y r} : Finset V)).card ≤ 4*(6*(d+1))) ∧
      ∀ g v, (∑ r, ((if g = j r then 1 else 0) - (if g = i r then 1 else 0)) *
        ((if v = x r then 1 else 0) + s r * (if v = y r then 1 else 0))) = Δ g v := by
  exact Schedule.requests c ⟨p,q,hp,hq,hpq⟩ Δ hv hzero he hd

/-- Exact suitable group memberships with the prescribed degrees in Section 8.5. -/
theorem prescribed_groups {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] {m t l r a b z L K k q h d Q R : ℕ}
    (hK : 3 ≤ K) (hv : 2 ≤ Fintype.card V)
    (hlo : K*L ≤ m+L+k) (hhi : t+L+a ≤ K*L+k)
    (h₃ : 2*h ≤ m) (h₄ : t+a+2*h ≤ K*L)
    (hq : 0 < q) (hh : Fintype.card V*k ≤ q*h)
    (h₅ : l+1 + K*(Fintype.card V/(K*K)+1) + (z+(b+q)) ≤ Fintype.card V+d)
    (h₆ : Fintype.card V + (b+q) + r ≤ l + K*(Fintype.card V/(K*K)) + d)
    (h₇ : 24*(Fintype.card V * (2*(6*(d+1)))) ≤ (Q+1)*R)
    (h₈ : R + 2*(2*(z+(b+q))+4*(Q+6+6*(4*(6*(d+1))))) + 7 ≤ Fintype.card V/(K*K))
    (E : A → Finset V) (F : A → Finset (Fin K × Fin L)) (M : A → ℕ)
    (D : Fin K × Fin L → V → ℕ)
    (hp : ∀ i, (E i).card = 2) (hi : Function.Injective E)
    (hz : ∀ v, Fintype.card V ≤ (univ.filter fun i => v ∈ E i).card + z)
    (hm : ∀ i, m ≤ M i ∧ M i ≤ t) (ha : ∀ i, (F i).card ≤ a)
    (hb : ∀ v g, (univ.filter fun i => v ∈ E i ∧ g ∈ F i).card ≤ b)
    (hd : ∀ g v, l ≤ D g v + r ∧ D g v ≤ l+1)
    (he : ∀ g, (∑ v, D g v) % 2 = 0)
    (hs : ∀ v, ∑ g, D g v = ∑ i ∈ univ.filter (fun i => v ∈ E i), M i) :
    ∃ U : A → Finset (Fin K × Fin L), (∀ i, (U i).card = M i) ∧
      (∀ i g, g ∈ U i → g ∉ F i) ∧
      ∀ g v, (univ.filter fun i => g ∈ U i ∧ v ∈ E i).card = D g v := by
  obtain ⟨U,hU,hF,hD⟩ := Schedule.allocation_fin V hK hv hlo hhi h₃ h₄ hq hh h₅ h₆ h₇ h₈
    A E F M D hp hi hz hm ha hb hd he hs
  refine ⟨U,hU,hF,fun g v => ?_⟩
  have hh' := hD g v
  unfold Groups.graph at hh'
  rw [Reserve.restricted_degree,Reserve.degree,Groups.rows,filter_filter] at hh'
  exact hh'

/-- Signed integer coefficients for the simple support in Sections 8.1 and 8.3. -/
theorem signed_triangles {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] [Fintype C] [DecidableEq C] {t u w r z : ℕ}
    (H : A → Finset V) (D : V → Finset C) (W : A → Finset C)
    (hp : ∀ i, (H i).card = 2) (hi : Function.Injective H)
    (hd : ∀ v, t * (univ.filter fun i => v ∈ H i).card = (D v).card)
    (hs : ∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
      Fintype.card V ≤ (univ.filter fun v => c ∈ D v).card + u)
    (hx : ∀ v, Fintype.card C ≤ (D v).card + w)
    (hr : ∀ i, Fintype.card C ≤ (W i).card + r)
    (hb : ∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w)
    (ht : 0 < t) (hz : t*Fintype.card V ≤ Fintype.card C + z)
    (hv : 4*(z+2*w+u) < Fintype.card V) (hc : 4*(r+w) < Fintype.card C) :
    ∃ a : A → C → ℤ, (∀ i c, a i c ≠ 0 → c ∈ W i ∧ ∀ v ∈ H i, c ∈ D v) ∧
      (∀ i, ∑ c, a i c = (t : ℤ)) ∧
      ∀ v c, (∑ i ∈ univ.filter (fun i => v ∈ H i), a i c) = if c ∈ D v then 1 else 0 := by
  obtain ⟨a,ha,he,he'⟩ := Demands.signed H D W (u := u) (w := w) (r := r)
    ⟨hp,hi,hd,hs,hx,hr,hb⟩ ht hz hv hc
  exact ⟨a,fun i c h => ⟨(ha i c h).1,fun v hv => Parity.mem_column.mp ((ha i c h).2 hv)⟩,
    he,fun v c => by simpa only [Parity.mem_column] using he' v c⟩

/-- Uniform dense multigraph colouring for every positive multiplicity. -/
theorem dense_case :
    ∃ R : ℕ, 0 < R ∧ ∀ n t u w : ℕ, R ≤ n → 0 < t → R*u ≤ n → R*w ≤ t*n →
      ∀ (V I B : Type) [Fintype V] [DecidableEq V] [Fintype I] [Fintype B] [DecidableEq B]
        (H : I → Finset V) (D : V → Finset B) (W : I → Finset B),
        n ≤ Fintype.card V + u → Fintype.card V ≤ n + u →
        t*n ≤ Fintype.card B + w → Fintype.card B ≤ t*n + w →
        (∀ i, (H i).card = 2) →
        (∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
        (∀ v, (univ.filter fun i => v ∈ H i).card = (D v).card) →
        (∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
          Fintype.card V ≤ (univ.filter fun v => c ∈ D v).card + u) →
        (∀ v, Fintype.card B ≤ (D v).card + w) → (∀ i, Fintype.card B ≤ (W i).card + w) →
        (∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card ≤ w) →
        ∃ f : I → B, (∀ i, f i ∈ W i) ∧
          (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
          ∀ v c, c ∈ D v ↔ ∃ i, v ∈ H i ∧ f i = c := by
  have hd : Scale.Designs := Repair.designs
  obtain ⟨R,hr,h⟩ := Scale.theorem_A hd
  refine ⟨R,hr,?_⟩
  intro n t u w hn ht hu hw V I B _ _ _ _ _ H D W h₁ h₂ h₃ h₄ hp hc hb hs hx hy hz
  exact h n t u w hn ht hu hw V I B H D W h₁ h₂ h₃ h₄ ⟨hp,hc,hb,hs,hx,hy,hz⟩

/-- Serving exceptional incidences with a degree budget and individual colour quotas. -/
theorem immediate_requests {I V : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Nonempty C] [DecidableEq C]
    (H : I → Finset V) (D : V → Finset C) (W : I → Finset C) (S : Finset (V × C))
    {t u a b h l : ℕ} (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hu : ∀ c, Fintype.card V ≤ (univ.filter fun v => c ∈ D v).card + u)
    (ha : ∀ v, (S.filter fun p => p.1 = v).card ≤ a)
    (hc : ∀ c, (S.filter fun p => p.2 = c).card ≤ h)
    (hl : 2*S.card ≤ (b+1)*l)
    (hm : ∀ p ∈ S, p.2 ∈ D p.1 ∧ b+1+a + t*(u+2*h+l) <
      (univ.filter fun i => p.1 ∈ H i ∧ p.2 ∈ W i).card) :
    ∃ (R : Finset I) (f : I → C), (∀ i ∈ R, f i ∈ W i) ∧
      (∀ i ∈ R, ∀ v ∈ H i, f i ∈ D v) ∧
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
      (∀ p ∈ S, ∃ i ∈ R, p.1 ∈ H i ∧ f i = p.2) ∧ R.card ≤ S.card ∧
      (∀ v, (R.filter fun i => v ∈ H i).card ≤ b+1+(S.filter fun p => p.1 = v).card) ∧
      ∀ c, (R.filter fun i => f i = c).card ≤ (S.filter fun p => p.2 = c).card := by
  obtain ⟨R,f,hs⟩ := Immediate.serve H D W hp ht hu S ha hc hl hm
  exact ⟨R,f,hs.legal.row,hs.legal.valid,hs.legal.proper,
    fun p h => (Demands.mem_used H).mp (hs.served _ h),hs.total,hs.load,hs.quota⟩

/-- Parity and completion after the exchanges, conditional on the specified dense input. -/
theorem common_last_graph {I V : Type}
    [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Nonempty C]
    (H : I → Finset V) (A : V → Finset C) (W : I → Finset C)
    {t r M u w k a b h l p q : ℕ} (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hd : ∀ v, (univ.filter fun i => v ∈ H i).card + r ≤ (A v).card ∧
      (A v).card ≤ (univ.filter fun i => v ∈ H i).card + M)
    (hT : Fintype.card C ≤ ∑ v, ((A v).card - (univ.filter fun i => v ∈ H i).card))
    (hu : ∀ c, Fintype.card V ≤ (univ.filter fun v => c ∈ A v).card + u)
    (hv : ∀ v, Fintype.card C ≤ (univ.filter fun i => v ∈ H i).card + w)
    (hm : 2 ≤ Fintype.card V) (hs : w+2*M+r*u ≤ r*Fintype.card V)
    (hL : p+2*w+2*M ≤ Fintype.card C) (hq : Fintype.card V*M ≤ 2*(p*q))
    (hw : ∀ i, Fintype.card C ≤ (W i).card + w) (hk : k ≤ w)
    (hx : ∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (univ \ W i).card) ≤ (k+1)*a)
    (hc : ∀ c, 2*(univ.filter fun i => c ∉ W i).card ≤ (k+1)*h)
    (hl : 2*(Fintype.card V*a) ≤ (b+1)*l)
    (hn : ∀ v, ∀ c ∈ A v, k < (univ.filter fun i => v ∈ H i ∧ c ∉ W i).card →
      b+1+a+t*(u+(2*q+1)+2*h+l) < (univ.filter fun i => v ∈ H i ∧ c ∈ W i).card)
    (dense : ∀ (J B : Type) [Fintype J] [Fintype B] [DecidableEq B]
      (G : J → Finset V) (D : V → Finset B) (L : J → Finset B),
      Fintype.card B = Fintype.card C → (∀ i, (G i).card = 2) →
      (∀ x y, x ≠ y → (univ.filter fun i => x ∈ G i ∧ y ∈ G i).card ≤ t) →
      (∀ v, (univ.filter fun i => v ∈ G i).card = (D v).card) →
      (∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
        Fintype.card V ≤ (univ.filter fun v => c ∈ D v).card + (u+(2*q+1)+2*h)) →
      (∀ v, Fintype.card C ≤ (D v).card + (w+(b+1+a))) →
      (∀ i, Fintype.card C ≤ (L i).card + (w+(b+1+a))) →
      (∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ G i ∧ c ∉ L i).card ≤ w+(b+1+a)) →
      ∃ g : J → B, (∀ i, g i ∈ L i) ∧
        (∀ i j, i ≠ j → (G i ∩ G j).Nonempty → g i ≠ g j) ∧
        ∀ v c, c ∈ D v ↔ ∃ i, v ∈ G i ∧ g i = c) :
    ∃ f : I → C, (∀ i, f i ∈ W i) ∧
      (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
      ∀ i, ∀ v ∈ H i, f i ∈ A v := by
  exact Immediate.finish H A W hp ht ⟨hd,hT,hu,hv⟩ hm hs hL hq hw hk hx hc hl hn dense

/-- An injection into slots with simultaneous bounds on the number of omissions. -/
theorem slot_injection {B V Y : Type}
    [Fintype B] [DecidableEq B] [DecidableEq Y] [Fintype V] [DecidableEq V]
    (U : B → Y → Finset V) (A : B → Finset Y) {p K E : ℕ}
    (ha : ∀ c, Fintype.card B+p ≤ (A c).card)
    (he : ∀ v, (∑ c, ((A c).filter fun y => v ∈ U c y).card) ≤ E)
    (hp : 0 < p) (hk : 0 < K)
    (h₁ : 4*E ≤ p*K) (h₂ : 2*E*Fintype.card V ≤ p*K*K) :
    ∃ f : B → Y, Function.Injective f ∧ (∀ c, f c ∈ A c) ∧
      ∀ v, (univ.filter fun c => v ∈ U c (f c)).card ≤ 2*K := by
  exact SlotEnergy.assign U A ha he hp hk h₁ h₂

/-- Uniform finite form of Lemma 10.2 for any fixed positive private gap. -/
theorem private_gap_colouring (d : ℕ) (hd : 0 < d) :
    ∃ R : ℕ, 0 < R ∧ ∀ (t N k F : ℕ), 0 < t → R*F ≤ N →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V]
      [Fintype B] [DecidableEq B] [DecidableEq C]
      (H : I → Finset V) (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C),
      (∀ i, (H i).card = 2) →
      (∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
      t*Fintype.card V ≤ N → N ≤ t*Fintype.card V+F → t ≤ F →
      Fintype.card B+2*k ≤ N → N ≤ Fintype.card B+2*k+F → N ≤ d*k →
      (∀ v, t*(Fintype.card V-1) ≤ (univ.filter fun i => v ∈ H i).card+F) →
      (∀ c, t*(univ.filter fun v => c ∈ P v).card ≤ F) →
      (∀ v, k ≤ (P v).card+F ∧ (P v).card ≤ k+F) →
      (∀ v c, e c ∉ P v) →
      (∀ i, ∀ v ∈ H i, ∀ w ∈ H i, v ≠ w → (P v ∩ P w).card ≤ F) →
      (∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
        t*(univ.filter fun v => c ∈ D v)ᶜ.card ≤ F) →
      (∀ v, Fintype.card B ≤ (D v).card+F) →
      (∀ i, ∀ v ∈ H i, (P v \ L i).card ≤ F) →
      (∀ i, Fintype.card B ≤ (univ.filter fun c => e c ∈ L i).card+F) →
      (∀ v, ∀ c ∈ P v, (univ.filter fun i => v ∈ H i ∧ c ∉ L i).card ≤ F) →
      (∀ v, ∀ c ∈ D v, (univ.filter fun i => v ∈ H i ∧ e c ∉ L i).card ≤ F) →
      2 * Fintype.card I ≤ (∑ v, ((D v).card + 2 * (P v).card)) →
      ∃ f : I → C, (∀ i, f i ∈ L i) ∧
        (∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
        (∀ v c, c ∈ D v ↔ ∃ i, v ∈ H i ∧ f i = e c) ∧
        ∀ i, (∃ c, f i = e c) ∨ ∃ v ∈ H i, f i ∈ P v := by
  obtain ⟨R,hr,h⟩ := LastGraph.private_gap d hd
  refine ⟨R,hr,?_⟩
  intro t N k F ht he I V B C _ _ _ _ _ _ H D P L e
    hp hc hn hn' hf hs hs' hg hv ho hk hdis hl hd hx hy hz hu hw hsum
  exact h t N k F ht he I V B C H D P L e
    ⟨hp,hc,hn,hn',hf,hs,hs',hg,hv,ho,hk,hdis,hl,hd,hx,hy,hz,hu,hw,hsum⟩

/-- Preliminary assignments preserve the common and private capacity inequality. -/
theorem mixed_surplus {I V B : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (H : I → Finset V) (D : V → Finset B) (P : V → Finset C)
    (L : I → Finset C) (e : B ↪ C) (R : Finset I) (f : I → C)
    (hp : ∀ i, (H i).card = 2) (hl : ∀ i ∈ R, f i ∈ L i)
    (hf : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j)
    (hd : ∀ i ∈ R, ∀ c, f i = e c → ∀ v ∈ H i, c ∈ D v)
    (hu : ∀ i ∈ R, ∀ v ∈ H i, ∀ u ∈ H i, f i ∈ P v → f i ∈ P u → v = u)
    (hdis : ∀ v c, e c ∉ P v)
    (hs : 2 * Fintype.card I ≤ ∑ v, ((D v).card + 2 * (P v).card)) :
    2 * Rᶜ.card ≤ ∑ v,
      (((D v).filter fun c => e c ∉ (R.filter fun i => v ∈ H i).image f).card +
       2 * (P v \ (R.filter fun i => v ∈ H i).image f).card) := by
  have h := Trim.surplus H D P L e R f hp
    ⟨⟨hl,fun _ _ _ _ => mem_univ _,hf⟩,hd,hu⟩ hdis hs
  rw [Fintype.card_coe] at h
  exact h

/-- Section 10.6 after the additions, with aggregate list errors and no pairwise overlap bound. -/
theorem mixed_star_colouring (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (t N k F : ℕ), 0 < t → Q*F ≤ N →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V]
      [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
      (H : I → Finset V) (D : V → Finset B) (P : V → Finset C) (L : I → Finset C) (e : B ↪ C),
      (∀ i, (H i).card = 2) →
      (∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
      t*Fintype.card V ≤ N → N ≤ t*Fintype.card V+F → t ≤ F →
      Fintype.card B+2*k ≤ N → N ≤ Fintype.card B+2*k+F → N ≤ d*k →
      (∀ v, t*(Fintype.card V-1) ≤ (univ.filter fun i => v ∈ H i).card+F) →
      (∀ c, t*(univ.filter fun v => c ∈ P v).card ≤ F) →
      (∀ v, k ≤ (P v).card+F ∧ (P v).card ≤ k+F) →
      (∀ v c, e c ∉ P v) →
      (∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
        t*(univ.filter fun v => c ∈ D v)ᶜ.card ≤ F) →
      (∀ v, Fintype.card B ≤ (D v).card+F) →
      2 * Fintype.card I ≤ (∑ v, ((D v).card + 2 * (P v).card)) →
      (∀ i, N ≤ (L i).card+F) →
      (∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i),
        ((univ.image e ∪ (H i).biUnion P) \ L i).card) ≤ F*N) →
      (∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N) →
      (∀ v, ∀ c ∈ P v ∪ (D v).image e, N ≤ d*(univ.filter fun i => v ∈ H i ∧ c ∈ L i).card) →
      ∃ g : I → C, (∀ i, g i ∈ L i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → g i ≠ g j := by
  obtain ⟨Q,hq,h⟩ := Trim.from_stars d hd
  refine ⟨Q,hq,?_⟩
  intro t N k F ht hf I V B C _ _ _ _ _ _ _ H D P L e
    hp hc hn hn' hF hs hs' hg hv ho hk hdis hd hx hsum hL hstar hnames hsupply
  exact h t N k F ht hf I V B C H D P L e
    ⟨hp,hc,hn,hn',hF,hs,hs',hg,hv,ho,hk,hdis,hd,hx,hsum⟩ hL hstar hnames hsupply

/-- Selection with conflicts and bounded integer weights at two different scales. -/
theorem two_scale_selection {X J : Type}
    [Fintype X] [DecidableEq X] [DecidableEq J] {N n q m : ℕ}
    (bad : X → Finset X) (L R : X → Finset J)
    (w : J → X → ℕ) (a B : J → ℕ) (hq : 0 < q) (hn : 32*(12*q)^3 ≤ n) (hn' : n ≤ N)
    (hN : 8 ≤ N) (hm : N*m ≤ 4*Fintype.card X)
    (hne : ∀ x, x ∉ bad x) (hc : ∀ x, 32*(bad x).card ≤ N)
    (hb : ∀ j, 0 < B j) (hw : ∀ j x, w j x ≤ B j)
    (hmean : ∀ j, 32*(∑ x, w j x) ≤ N*a j)
    (ht : ∀ x j, 0 < w j x → j ∈ L x ∪ R x)
    (hl : ∀ x, (L x).card ≤ 2*N^2) (hr : ∀ x, (R x).card ≤ 2*n^2)
    (hL : ∀ x, ∀ j ∈ L x, N*B j ≤ q*a j) (hR : ∀ x, ∀ j ∈ R x, n*B j ≤ q*a j) :
    ∃ T : Finset X, T.card = m ∧ (∀ x ∈ T, ∀ y ∈ bad x, y ∉ T) ∧
      ∀ j, (∑ y ∈ T, w j y) ≤ a j := by
  exact Sampling.two_scales bad L R w a B hq hn hn' hN hm hne hc hb hw hmean ht hl hr hL hR

/-- Section 10.5.1 through the end of Section 10 from candidate counts and local estimates. -/
theorem mixed_from_candidates (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q n t N k F b l h m : ℕ), 0 < q → 32*(12*q)^3 ≤ n →
    0 < t → t*n = N → 8 ≤ N → Q*F ≤ N →
    ∀ (I V B C X : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] [Fintype X]
      (H : I → Finset V) (D : V → Finset B) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
      (r : X → I) (f : X → C) [DecidableEq I],
      let E := fun v => P v ∪ A v
      let U := fun v c => (univ.filter fun i => v ∈ H i ∧
        c ∈ (L i \ (univ.image e ∪ (H i).biUnion P)).filter fun a =>
          ∀ x ∈ H i, ∀ y ∈ H i, a ∈ A x → a ∈ A y → x = y).card
      (∀ i, (H i).card = 2) →
      (∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
      t*Fintype.card V ≤ N → N ≤ t*Fintype.card V+F → t ≤ F →
      Fintype.card B+2*k ≤ N → N ≤ Fintype.card B+2*k+F → N ≤ d*k →
      (∀ v, t*(Fintype.card V-1) ≤ (univ.filter fun i => v ∈ H i).card+F) →
      (∀ c, t*(univ.filter fun v => c ∈ E v).card ≤ F) →
      (∀ v, k ≤ (E v).card+F ∧ (E v).card ≤ k+F) →
      (∀ v c, e c ∉ E v) →
      (∀ c, (univ.filter fun v => c ∈ D v).card % 2 = 0 ∧
        t*(univ.filter fun v => c ∈ D v)ᶜ.card ≤ F) →
      (∀ v, Fintype.card B ≤ (D v).card+F) →
      2 * Fintype.card I ≤ (∑ v, ((D v).card + 2 * (E v).card)) + 2*m →
      (∀ v, b+1+(A v).card ≤ F) → (∀ c, (univ.filter fun v => c ∈ A v).card ≤ h) →
      t*h ≤ F → 2*(∑ v, (A v).card) ≤ (b+1)*l →
      (∀ v, ∀ c ∈ A v, 2*(b+1+(A v).card + t*(2*h+l)) < U v c) →
      (∀ i, N ≤ (L i).card+F) →
      (∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i),
        ((univ.image e ∪ (H i).biUnion P) \ L i).card) ≤ F*N) →
      (∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N) →
      (∀ v, ∀ c ∈ P v ∪ (D v).image e, N ≤ d*(univ.filter fun i => v ∈ H i ∧ c ∈ L i).card) →
      N ≤ q*F → (∀ v, ∀ c ∈ A v, 8*N ≤ q*U v c) →
      (∀ i, 128*(univ.filter fun x => r x = i).card ≤ F) →
      (∀ v a, 128*((univ.filter fun x => f x = a).filter fun x => v ∈ H (r x)).card ≤ F) →
      (∀ x, f x ∈ L (r x) \ (univ.image e ∪ (H (r x)).biUnion E)) →
      N*m ≤ 4*Fintype.card X →
      ∃ g : I → C, (∀ i, g i ∈ L i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → g i ≠ g j := by
  obtain ⟨Q,hq,hfin⟩ := Deficit.finish d hd
  refine ⟨Q,hq,?_⟩
  intro q n t N k F b l h m hq hn ht he hN hF I V B C X _ _ _ _ _ _ _ _ H D P A L e r f _ E U
    hp hc hv hv' hs h₁ h₂ hg hdeg ho hk hdis hcol hx hsum ha ha' hb hl hu
    hL hstar hnames hsupply hgrowth hunif hr hf hout hm
  exact hfin q n t N k F b l h m hq hn ht he hN hF I V B C X H D P A L e r f
    ⟨⟨hp,hc,hv,hv',hs,h₁,h₂,hg,hdeg,ho,hk,hdis,hcol,hx,hsum⟩,ha,ha',hb,hl,hu,
      hL,hstar,hnames,hsupply,hgrowth,hunif⟩ ⟨hr,hf⟩ hout hm

/-- A gap in the matching bound away from both endpoints of the range. -/
theorem matching_gap {I V : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
    (H : I → Finset V) (T : Finset I) {t n : ℕ}
    (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hn : Fintype.card V ≤ n) :
    ∃ M ⊆ T, (∀ i ∈ M, ∀ k ∈ M, ∀ x ∈ H i, x ∈ H k → i = k) ∧
      ∀ j : ℕ, j ≤ M.card → 2*M.card+j ≤ n →
        2*T.card + t*j^2 ≤ 2*(t*n)*M.card + 4*t*M.card := by
  obtain ⟨M,hm⟩ := Matching.maximum H T
  exact ⟨M,hm.subset,hm.unique,fun _ hj hu => Matching.gap H T M hp ht hm hn hj hu⟩

/-- Section 10.4, packing the colours to be retired on disjoint sets of labelled rows. -/
theorem retired_colours {I V : Type}
    [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [DecidableEq C]
    (H : I → Finset V) (W : C → Finset I) (R : V → Finset C) (Q : Finset C)
    (G : C → ℕ) {t n j : ℕ}
    (hp : ∀ i, (H i).card = 2)
    (ht : ∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t)
    (hn : Fintype.card V ≤ n) (hn' : 2 ≤ n) (ht' : 0 < t)
    (hm : ∀ c ∈ Q,
      let D := (univ.filter fun v => c ∈ R v).card*(t*n)+Q.card*(n/2)
      2*(t*n)*j + D ≤ (W c).card ∧ 2*((W c).card + G c) + t*n*j ≤ t*n*n ∧
      2*(D+G c) + 2*(t*n) ≤ t*j^2) :
    ∃ A : C → Finset I, (∀ c ∈ Q, A c ⊆ W c ∧
      ∀ i ∈ A c, ∀ k ∈ A c, ∀ x ∈ H i, x ∈ H k → i = k) ∧
      (∀ c ∈ Q, ∀ i ∈ A c, ∀ u ∈ H i, c ∉ R u) ∧
      (∀ c ∈ Q, ∀ d ∈ Q, ∀ i ∈ A c, i ∈ A d → c = d) ∧
      ∀ c ∈ Q, (W c).card + G c ≤ t*n*(A c).card := by
  obtain ⟨A,ha⟩ := Matching.collect H W R Q G (j := j) hp ht hn hn' ht'
    (fun c hc => ⟨(hm c hc).1,(hm c hc).2.1,(hm c hc).2.2⟩) Q (Subset.refl _)
  exact ⟨A,fun c hc => ⟨(ha.packs c hc).subset,(ha.packs c hc).unique⟩,
    ha.avoids,ha.unique,ha.pays⟩

/-- Sections 10.4 to 10.6, from charge and local estimates to the colouring. -/
theorem mixed_from_charges (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q n t k F b l h : ℕ), 0 < q → 32*(12*q)^3 ≤ n →
    0 < t → 2 ≤ n → 8 ≤ t*n → Q*F ≤ t*n →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C]
      (H : I → Finset V) (P A : V → Finset C) (L : I → Finset C) (e : B ↪ C)
      (Y raw : I → Finset C) (R T : V → Finset C) (S : Finset C) (Z : V → Finset B)
      (p z a : V → ℕ) (M K U j g s w : ℕ),
      let N := t*n
      let E v := P v ∪ A v
      let O i := raw i \ (univ.image e ∪ (H i).biUnion R)
      let D v := univ \ (univ.filter (fun x => e x ∈ T v) ∪ Z v)
      let r v := (univ.filter fun i => v ∈ H i).card
      let H₀ := (∑ v, (univ.filter fun x => e x ∈ T v).card) + 2*(∑ v, (R v ∩ T v).card)
      let B₀ v c := (univ.filter fun i => v ∈ H i ∧
        c ∈ (L i \ (univ.image e ∪ (H i).biUnion P)).filter fun y =>
          ∀ x ∈ H i, ∀ u ∈ H i, y ∈ A x → y ∈ A u → x = u).card
      (∀ v, E v ⊆ R v) → (∀ v, R v \ (T v ∪ S) ⊆ E v) →
      (∀ i, O i \ (H i).biUnion T ⊆ Y i) → (∀ i, L i ⊆ Y i \ S) →
      (∀ i, (raw i \ S) \ (H i).biUnion T ⊆ L i) → (∀ i, M ≤ (raw i).card) →
      (∀ v, Fintype.card B + 2*(R v).card + p v = M + z v) →
      (∀ v, p v + 2*(Z v).card ≤ K) →
      (∀ v, ∀ x ∈ Z v, N + 2*((univ.filter fun i => v ∈ H i ∧ e x ∈ raw i).card +
        t*(univ.filter fun u => x ∈ Z u).card + S.card) ≤ 2*r v) →
      (∀ v c, c ∉ S → (univ.filter fun i => v ∈ H i ∧ c ∈ O i).card ≤ a v) →
      (∀ v, 128*a v ≤ F) → 128*K ≤ F → U ≤ N → 3*N ≤ 4*U → (∀ v, r v ≤ U) →
      2*Fintype.card I+H₀+Fintype.card B+s ≤ Fintype.card V*M →
      U*(∑ v, p v) ≤ (∑ v, r v*p v) + w → (∑ v, p v) + (N-U)*n ≤ 2*g →
      (∀ c ∈ S,
        let J := (univ.filter fun i => c ∈ O i).card
        let B₁ := (univ.filter fun v => c ∈ T v).card*N+S.card*(n/2)
        let G := N*(univ.filter fun v => c ∈ R v).card+g
        2*N*j+B₁ ≤ J ∧ 2*(J+G)+N*j ≤ N*n ∧ 2*(B₁+G)+2*N ≤ t*j^2) →
      4*(w+2*(∑ v, a v*(T v).card)) ≤ N*s →
      (∀ c, Fintype.card B ≤ t*(univ.filter fun v => c ∈ D v).card) →
      (∀ c, t*((univ.filter fun v => c ∈ D v)ᶜ.card + 1) ≤ F) →
      (∀ v, Fintype.card B + t ≤ (D v).card + F) →
      (∀ i, (H i).card = 2) →
      (∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
      t*Fintype.card V ≤ N → N ≤ t*Fintype.card V+F → t ≤ F →
      Fintype.card B+2*k ≤ N → N ≤ Fintype.card B+2*k+F → N ≤ d*k →
      (∀ v, t*(Fintype.card V-1) + S.card ≤ r v+F) →
      (∀ c, t*(univ.filter fun v => c ∈ E v).card ≤ F) →
      (∀ v, k ≤ (E v).card+F ∧ (E v).card ≤ k+F) →
      (∀ v c, e c ∉ E v) → (∀ v, b+1+(A v).card ≤ F) →
      (∀ c, (univ.filter fun v => c ∈ A v).card ≤ h) → t*h ≤ F →
      2*(∑ v, (A v).card) ≤ (b+1)*l →
      (∀ v, ∀ c ∈ A v, 2*(b+1+(A v).card + t*(2*h+l)) + S.card < B₀ v c) →
      (∀ i, N ≤ (L i).card+F) →
      (∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i),
        ((univ.image e ∪ (H i).biUnion P) \ L i).card) ≤ F*N) →
      (∀ x, t*(2*(univ.filter fun i => e x ∉ L i).card) ≤ F*N) →
      (∀ v, ∀ c ∈ P v ∪ (D v).image e,
        N + d*S.card ≤ d*(univ.filter fun i => v ∈ H i ∧ c ∈ L i).card) →
      N ≤ q*F → (∀ v, ∀ c ∈ A v, 8*N + q*S.card ≤ q*B₀ v c) →
      ∃ f : I → C, (∀ i, f i ∈ Y i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  obtain ⟨Q,hQ,hfin⟩ := Mass.finish d hd
  refine ⟨Q,hQ,?_⟩
  intro q n t k F b l h hq hn ht hn' hN hF I V B C _ _ _ _ _ _ _ H P A L e Y raw R T S Z
    p z a M K U j g s w N E O D r H₀ B₀
    h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ h₁₇ h₁₈ h₁₉ h₂₀ h₂₁
    h₂₂ h₂₃ h₂₄ h₂₅ h₂₆ h₂₇ h₂₈ h₂₉ h₃₀ h₃₁ h₃₂ h₃₃ h₃₄ h₃₅ h₃₆ h₃₇ h₃₈ h₃₉ h₄₀
    h₄₁ h₄₂ h₄₃ h₄₄ h₄₅ h₄₆
  exact hfin q n t k F b l h hq hn ht hn' hN hF I V B C H P A L e Y
    ⟨raw,R,T,S,Z,p,z,a,M,K,U,j,g,s,w,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,
      h₁₅,h₁₆,h₁₇,h₁₈,fun c hc => ⟨(h₁₉ c hc).1,(h₁₉ c hc).2.1,(h₁₉ c hc).2.2⟩,h₂₀,h₂₁,
      h₂₂,h₂₃,h₂₄,h₂₅,h₂₆,h₂₇,h₂₈,h₂₉,h₃₀,h₃₁,h₃₂,h₃₃,h₃₄,h₃₅,h₃₆,h₃₇,h₃₈,h₃₉,h₄₀,
      h₄₁,h₄₂,h₄₃,h₄₄,h₄₅,h₄₆⟩

/-- Mixed graph completion from the original lists and previous uses at each vertex. -/
theorem mixed_original_lists (d : ℕ) (hd : 0 < d) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (q n t k F b l h : ℕ), 0 < q → 32*(12*q)^3 ≤ n →
    0 < t → 2 ≤ n → 8 ≤ t*n → Q*F ≤ t*n →
    ∀ (I V B C : Type) [Fintype I] [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] (H : I → Finset V) (P : V → Finset C) (L : I → Finset C)
      (e : B ↪ C) (T : V → Finset C) (a : V → ℕ) (bound base : ℕ)
      (scale pos neg : V → ℕ) (M U j g slack missing w r y z u : ℕ),
      let N := t*n
      let temp i := univ.image e ∪ (H i).biUnion P
      let O i := L i \ temp i
      let G c := univ.filter fun i => c ∈ O i
      let deg v := (univ.filter fun i => v ∈ H i).card
      let freq v c := (univ.filter fun i => v ∈ H i ∧ c ∈ O i).card
      let S := univ.filter fun c => h < (univ.filter fun v => a v < freq v c).card
      let R v := P v ∪ univ.filter fun c => c ∉ S ∧ a v < freq v c
      let charge := (∑ v, (univ.filter fun x => e x ∈ T v).card) + 2*(∑ v, (R v ∩ T v).card)
      let price c := N*(univ.filter fun v => c ∈ P v).card+g
      (∀ i, (H i).card = 2) →
      (∀ x y, x ≠ y → (univ.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
      t*Fintype.card V ≤ N → N ≤ t*Fintype.card V+F → U ≤ N → 3*N ≤ 4*U →
      (∀ v, deg v ≤ U) → (∀ v, t*(Fintype.card V-1)+bound ≤ deg v+F) →
      (∀ v, N+2*(y+z+bound) ≤ 2*deg v) →
      Fintype.card B+2*k ≤ N → N ≤ Fintype.card B+2*k+F → N ≤ d*k →
      (∑ v, pos v)+(N-U)*n ≤ 2*g →
      (∀ v, (T v).card ≤ w) → (∀ c, t*(univ.filter fun v => c ∈ T v).card ≤ r) →
      Fintype.card B+r+z ≤ t*Fintype.card V → r+z+t ≤ F → w+u+t ≤ F →
      (∀ i, M ≤ (L i).card) → N+bound+2*w ≤ M+F →
      (∀ c, t*(univ.filter fun v => c ∈ P v).card + t*h ≤ F) →
      (∀ v, k+w+bound ≤ (P v).card+F ∧ (P v).card+scale v ≤ k+F) →
      (∀ v c, e c ∉ P v) →
      (∀ v, ∀ c ∈ P v, y ≤ (univ.filter fun i => v ∈ H i ∧ c ∈ L i).card) →
      N+d*(bound+r) ≤ d*y →
      (∀ v, (∑ i ∈ univ.filter (fun i => v ∈ H i), (O i).card) ≤ (a v+1)*scale v) →
      (∀ v, b+1+scale v ≤ F) → t*h ≤ F → 2*(∑ v, scale v) ≤ (b+1)*l →
      (∀ v, 2*(b+1+scale v + t*(2*h+l))+bound+t*h+r ≤ a v) →
      (∀ v, 8*N+q*bound+q*(t*h+r) ≤ q*a v) →
      (∀ v, 2*(∑ i ∈ univ.filter (fun i => v ∈ H i), (temp i \ L i).card) ≤ N*u) →
      (∀ x, 4*t*(univ.filter fun i => e x ∉ L i).card ≤ N*z) →
      u+2*(bound+2*w) ≤ 2*F → z+4*r ≤ 2*F → N ≤ q*F →
      (∀ v, 128*a v ≤ F) → (∀ v, 128*(pos v+2*u) ≤ F) →
      (∀ v, Fintype.card B + 2*(R v).card + pos v = M+neg v) →
      2*Fintype.card I+charge+Fintype.card B+slack ≤ Fintype.card V*M →
      U*(∑ v, pos v) ≤ (∑ v, deg v*pos v) + missing →
      4*(missing+2*(∑ v, a v*(T v).card)) ≤ N*slack →
      (∀ v, base ≤ a v+1) → 0 < base → 2*(∑ i, (O i).card) ≤ bound*((h+1)*base) →
      2*(2*N*j+(r*n+bound*(n/2))) ≤ (h+1)*base →
      (∀ c, 2*((G c).card+price c) + N*j ≤ N*n) →
      (∀ c, 2*(r*n+bound*(n/2)+price c) + 2*N ≤ t*j^2) →
      ∃ f : I → C, (∀ i, f i ∈ L i ∧ ∀ v ∈ H i, f i ∉ T v) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  obtain ⟨Q,hQ,hfin⟩ := Working.finish d hd
  refine ⟨Q,hQ,?_⟩
  intro q n t k F b l h hq hn ht hn' hN hF I V B C _ _ _ _ _ _ _ H P L e T a bound base scale
    pos neg M U j g slack missing w r y z u N temp O G deg freq S R charge price
    hp hc ho ho' hhigh hlow hmax hmin hroom hsize hsize' hgap hreserve hprev hfreq
    hcommon hname hvertex hminimum hlength howners hsizes hdis hprivate hprevious
    hextra hadd hquota hrec hsupp hunif hstar hnames hs hnm hg hinc hrows hdev
    hcost habsent hprior hbase hpos htot hlo hup hpayment
  exact hfin q n t k F b l h hq hn ht hn' hN hF I V B C H P L e T a
    ⟨bound,base,scale,pos,neg,M,U,j,g,slack,missing,w,r,y,z,u,hp,hc,ho,ho',hhigh,hlow,
      hmax,hmin,hroom,hsize,hsize',hgap,hreserve,hprev,hfreq,hcommon,hname,hvertex,
      hminimum,hlength,howners,hsizes,hdis,hprivate,hprevious,hextra,hadd,hquota,hrec,
      hsupp,hunif,hstar,hnames,hs,hnm,hg,hinc,hrows,hdev,hcost,habsent,hprior,
      ⟨hbase,hpos,htot,hlo,hup,hpayment⟩⟩

/-- Minimum cost bound (M6) after scaling the entries by q and doubling the prices. -/
theorem star_cost_bound {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (L : I → Finset C) (w : I → C → ℕ) (q m M : ℕ) (hq : 0 < q) (hm : Fintype.card I+q < m)
    (hl : ∀ i, m ≤ (L i).card) (hw : ∀ i c, c ∈ L i → w i c ≤ 2)
    (ht : ∀ i, (∑ c ∈ L i, w i c) ≤ M) :
    ∃ X : I → C → ℝ, (∀ i c, 0 ≤ X i c) ∧ (∀ i c, X i c ≤ 1) ∧
      (∀ i c, c ∉ L i → X i c = 0) ∧ (∀ i, (∑ c, X i c) = q) ∧ (∀ c, (∑ i, X i c) ≤ q) ∧
      (∑ i, ∑ c, X i c * (w i c:ℝ)) ≤ max ((q:ℝ)*Fintype.card I)
        ((q:ℝ)*(2*Fintype.card I - 2*(m:ℝ)+M+2*q)) := by
  obtain ⟨X,hx,hb⟩ := Stars.star_cost L w hq hm hl hw ht
  exact ⟨X,hx.lower,hx.upper,hx.listed,hx.row,hx.col,hb⟩

/-- A fractional injection on arbitrary finite lists admits a distinct assignment of no greater cost. -/
theorem star_assignment {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (L : I → Finset C) (w : I → C → ℕ) (X : I → C → ℝ)
    (hn : ∀ i c, 0 ≤ X i c) (hu : ∀ i c, X i c ≤ 1)
    (hl : ∀ i c, c ∉ L i → X i c = 0) (hr : ∀ i, (∑ c, X i c) = 1)
    (hc : ∀ c, (∑ i, X i c) ≤ 1) :
    ∃ f : I ↪ C, (∀ i, f i ∈ L i) ∧ (∑ i, (w i (f i):ℝ)) ≤ ∑ i, ∑ c, X i c * (w i c:ℝ) := by
  exact Stars.integral L w X ⟨hn,hu,hl,by simpa using hr,by simpa using hc⟩

/-- The cost bound for an actual injection after receiver-specific deletions. -/
theorem star_after_deletions {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (L : I → Finset C) (w : I → C → ℕ) (q m M : ℕ) (hq : 0 < q) (hm : Fintype.card I+q < m)
    (hl : ∀ i, (L i).card = m) (hw : ∀ i c, w i c ≤ 2)
    (ht : ∀ i, (∑ c ∈ L i, w i c) ≤ M)
    (F : I → Finset C) (h : I → ℕ) (k : ℕ) (z : ℝ) :
    k < q → (∀ i, (F i).card ≤ k + h i) → (∀ i, 2*(k + h i) ≤ q) →
    0 ≤ z → z ≤ 1 → (m:ℝ)*((q:ℝ)*k + 2*(∑ i, (h i:ℝ))) ≤ z*q*q*((m:ℝ)-Fintype.card I) →
    ∃ f : I ↪ C, (∀ i, f i ∈ L i \ F i) ∧
    (q:ℝ)*(∑ i, (w i (f i):ℝ)) ≤ max ((q:ℝ)*Fintype.card I)
      ((q:ℝ)*(2*Fintype.card I - 2*(m:ℝ)+M+2*q)) +
      (2*z*Fintype.card I*q + 2*(Fintype.card I*(k:ℝ) + (∑ i, (h i:ℝ)))) := by
  intro hk hf hh hz hu he
  exact Stars.generic_injection L w F h ⟨⟨hq,hk,hf,hh⟩,hz,hu,he⟩ hm hl hw ht

/-- Private set reconstruction or a cheap distinct assignment for every permitted later deletion. -/
theorem star_classification {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
    (L : I → Finset C) (G : Finset C) (R : I → Finset C) (M q r : ℕ)
    (hl : ∀ i, (L i).card = M) (hs : ∀ i, G.card+2*(R i).card ≤ M)
    (hg : G.card+4*q ≤ M) (hr : M+G.card+4*r+2*q < 2*Fintype.card I)
    (ha : 3*q+2*r ≤ Fintype.card I) (hq : 0 < q) (hm : Fintype.card I+q < M) :
    let w (i : I) (c : C) : ℕ := if c ∈ G then 1 else if c ∈ R i then 2 else 0
    (∃ P : Finset C, Disjoint P G ∧ G.card+2*P.card ≤ M ∧ M ≤ G.card+2*P.card+2*r+1 ∧
      (∀ c ∈ P, q ≤ (univ.filter fun i => c ∈ L i).card) ∧
      (∑ i, ((L i \ (G ∪ P ∪ R i)).card + ((G ∪ P ∪ R i) \ L i).card)) ≤ (12*r+1)*M) ∨
    ∀ (F : I → Finset C) (h : I → ℕ) (k : ℕ) (z : ℝ),
    k < q → (∀ i, (F i).card ≤ k + h i) → (∀ i, 2*(k + h i) ≤ q) →
    0 ≤ z → z ≤ 1 → (M:ℝ)*((q:ℝ)*k + 2*(∑ i, (h i:ℝ))) ≤ z*q*q*((M:ℝ)-Fintype.card I) →
    ∃ f : I ↪ C, (∀ i, f i ∈ L i \ F i) ∧
    (q:ℝ)*((∑ i, (w i (f i):ℝ)) + M + 2*(r:ℝ)) <
      (q:ℝ)*(2*Fintype.card I) + (2*z*Fintype.card I*q + 2*(Fintype.card I*(k:ℝ) + (∑ i, (h i:ℝ)))) := by
  intro w
  rcases Stars.classified_injection L G R ⟨hl,hs,hg,hr,ha,hq,hm⟩ with hp|hf
  · exact Or.inl hp
  right
  intro F h k z hk hc hh hz hu he
  exact hf F h k z ⟨⟨hq,hk,hc,hh⟩,hz,hu,he⟩

/-- Control of all private size deviations from pair sums on distinct endpoints. -/
theorem off_diagonal_sums {n : ℕ} (y : Fin n → ℝ) (hn : 4 ≤ n) :
    n*(∑ x, |y x|) ≤ 4*(∑ x, ∑ z ∈ univ.erase x, |y x + y z|) := by
  exact Reference.total_bound y hn

/-- Simultaneous estimate (M5) for every exceptional centre and all eligible palettes. -/
theorem held_receivers {I C A V : Type} [Fintype C] [DecidableEq C] [Fintype A] [Fintype V] [DecidableEq V]
    (S : Finset V) (H : A → Finset I) (L : A → I → Finset C) (R : V → Finset C)
    (G : Finset C) (v : A → I → V) (t M o d b e : ℕ)
    (hs : 0 < S.card) (hb : 16*b ≤ S.card) (he : b*Fintype.card A*(t*(3*M))^2 ≤ e^2)
    (hl : ∀ x i, i ∈ H x → (L x i).card ≤ M) (hr : ∀ y, G.card+(R y).card ≤ M)
    (ht : ∀ x y, ((H x).filter fun i => v x i = y).card ≤ t)
    (ho : ∀ c, c ∉ G → (univ.filter (fun y => c ∈ R y)).card ≤ o)
    (hm : ∀ x, 32*b*t+3*(o*t) ≤ 3*(H x).card)
    (hd : ∀ x, Fintype.card V*t ≤ (H x).card + d) :
    let err (x : A) (Z : Finset C) (i : I) :=
      (L x i \ (G ∪ Z ∪ R (v x i))).card + ((G ∪ Z ∪ R (v x i)) \ L x i).card
    ∃ B ⊆ S, B.card = b ∧ ∀ x,
      let W := (H x).filter fun i => v x i ∉ B
      b*t ≤ ((H x).filter fun i => v x i ∈ B).card + d ∧
      W.card + b*t ≤ Fintype.card V*t ∧ Fintype.card V*t ≤ W.card + b*t+d ∧
      ∀ Z : Finset C, Disjoint Z G → Z.card ≤ M →
        3*(∑ i ∈ H x, err x Z i) ≤ 4*((∑ i ∈ W, err x Z i)+e) := by
  exact Hold.hold S H L R G v ⟨hs,hb,he,hl,hr,ht,ho,hm,hd⟩

/-- Higher edges and held stars, with later choices of forbidden centre colours. -/
theorem higher_and_held {n : ℕ} {I C A B V : Type} [DecidableEq I] [Fintype C] [DecidableEq C]
    [Nonempty C] [Fintype V] [DecidableEq V] [DecidableEq A] [DecidableEq B]
    (H : I → Finset (Fin n)) (X : Finset (Fin n)) (J : Finset I) (L : I → Finset C)
    (deny : Finset I → I → Finset C) (e : V ↪ Fin n) (Y : Finset A)
    (K : A → Finset B) (v : A → B → V) (W : A → B → Finset C)
    (t N d m b h g q a D r l w : ℕ) :
    let incident (S : Finset I) (x : Fin n) := S.filter fun i => x ∈ H i
    (∀ x y, x ≠ y → (J.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
    (∀ i ∈ J, 3 ≤ (H i).card ∨ ((H i).card = 2 ∧ H i ⊆ X)) →
    (∀ x ∉ X, (∑ i ∈ incident J x, ((H i).card-1)) ≤ d) →
    n*t ≤ N → 100*(X.card*t) ≤ N → 1000*d ≤ N →
    (∀ S ⊆ J, ∀ i ∈ J, i ∉ S →
      20*(deny S i).card ≤ N ∨ (((H i).card = 3 ∧ (H i ∩ X).card ≤ 1 ∧
        ∀ x ∈ H i ∩ X, 4*(incident S x).card ≤ N) ∧ 100*(deny S i).card ≤ 51*N)) →
    (∀ i ∈ J, m ≤ (L i).card) → (∀ i ∈ J, (H i).card ≤ b) → 0 < h →
    (∑ i ∈ J, (H i).card) ≤ g*h → 5*(q+g)+4*N ≤ 5*m → 0 < q →
    (∀ x ∈ Y, ∀ i ∈ K x, (W x i).card = m) →
    (∀ x ∈ Y, ∀ y, ((K x).filter fun i => v x i = y).card ≤ t) →
    2*(∑ i ∈ J, (H i).card) ≤ q*a → 8*Y.card*(∑ i ∈ J, (H i).card^2) ≤ q*a^2 →
    (∀ y, (incident J (e y)).card+2*Y.card*t ≤ l) → t*((h+b)+2*Y.card) ≤ w →
    (∀ x ∈ Y, D+w+l+r ≤ (K x).card) → r+t*a+t*Y.card < D → 2*m*l+l*D ≤ r*D →
    ∃ f : I → C, (∀ i ∈ J, f i ∈ L i) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
      (∀ c, (∑ i ∈ J, if f i = c then (H i).card else 0) ≤ h+b) ∧
      (∀ R : I → Prop, (∃ i ∈ J, R i) →
        ∃ i ∈ J, R i ∧ ∃ S ⊆ J, (∀ j ∈ S, ¬R j) ∧ f i ∉ deny S i) ∧
      ∀ Z : A → Finset C, (∀ x ∈ Y, (Z x).card+(K x).card ≤ m) →
        ∃ F : A → B → C, (∀ x ∈ Y, Set.InjOn (F x) (K x)) ∧
          (∀ x ∈ Y, ∀ i ∈ K x, F x i ∈ W x i ∧ F x i ∉ Z x ∧
            F x i ∉ (incident J (e (v x i))).image f) ∧
          (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → ∀ i ∈ K x, ∀ j ∈ K y,
            v x i = v y j → F x i ≠ F y j) := by
  intro incident ht hs hlight hN hX hd hdeny hl hb hh hmass hq hp hlen hpair hav hvar
    hloc hcol hroom hthin hlarge
  obtain ⟨f,hf,hfinish⟩ := Higher.with_held H X J L deny e Y K v W
    ⟨⟨ht,hs,hlight,hN,hX,hd⟩,hdeny,hl,hb,hh,hmass,hq,hp⟩
    ⟨hlen,hpair,hav,hvar,hloc,hcol,hroom,hthin,hlarge⟩
  refine ⟨f,hf.listed,hf.proper,hf.cap,hf.history,?_⟩
  intro Z hz
  obtain ⟨F,hF,hc,hu⟩ := hfinish Z hz
  refine ⟨F,hF,fun x hx i hi => ?_,hu⟩
  simpa [Held.uses,Higher.receivers,incident] using hc x hx i hi

/-- Section 10.3, higher-edge assignment with an explicit saving for missing graph copies. -/
theorem higher_charge_saving {n : ℕ} {I C : Type} [DecidableEq I] [Fintype C] [DecidableEq C] [Nonempty C]
    (H : I → Finset (Fin n)) (S J : Finset I) (X : Finset (Fin n))
    (L : I → Finset C) (G : Finset C) (R : Fin n → Finset C) (t N d m b g h : ℕ) :
    J ⊆ S → (∀ x y, x ≠ y → (S.filter fun i => x ∈ H i ∧ y ∈ H i).card ≤ t) →
    (∀ i ∈ J, 3 ≤ (H i).card ∨ ((H i).card = 2 ∧ H i ⊆ X)) →
    (∀ x ∉ X, (∑ i ∈ J.filter (fun i => x ∈ H i), ((H i).card-1)) ≤ d) →
    n*t ≤ N → 100*(X.card*t) ≤ N → 1000*d ≤ N →
    (∀ y ∉ X, 100*(R y).card ≤ 51*N) →
    (∀ i ∈ J, m ≤ (L i).card) → (∀ i ∈ J, (H i).card ≤ b) → 0 < h →
    (∑ i ∈ J, (H i).card) ≤ g*h → 5*(1+g)+4*N ≤ 5*m →
    ∃ f : I → C, (∀ i ∈ J, f i ∈ L i) ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j) ∧
      (∀ c, (∑ i ∈ J, if f i = c then (H i).card else 0) ≤ h+b) ∧
      20*(∑ i ∈ J, ∑ y ∈ H i \ X, if f i ∈ G then 1 else if f i ∈ R y then 2 else 0) +
      20*(∑ i ∈ S.filter (fun i => (H i).card = 2), (H i \ X).card) +
      2*(t*n.choose 2 - (S.filter fun i => (H i).card = 2).card) ≤
      20*(Xᶜ.card*(t*(n-1))) + 11*(X.card*(X.card-1)*t) := by
  intro hs hc hsize hlight hn hx hd hr hl hb hh hmass hslack
  have ho : Higher.Order H X J t N d :=
    ⟨fun x y h => (card_le_card (filter_subset_filter _ hs)).trans (hc x y h),
      hsize,hlight,hn,hx,hd⟩
  have ha : Higher.Agenda H X J L (fun T => Higher.prevent H X T R N) t N d m b h g 1 :=
    ⟨ho,Higher.prevention H X J R hr,hl,hb,hh,hmass,hslack,by decide⟩
  obtain ⟨f,hf⟩ := Higher.colour H X J L _ ha
  exact ⟨f,hf.listed,hf.proper,hf.cap,Higher.missing_bound H X J S L f G R hc ho hf hs⟩

/-- Uniform mixed alternative with the cost expanded on actual pairs and vacancies. -/
theorem mixed_case (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ {n t : ℕ}, k+1 ≤ n → 1 ≤ t →
    ∀ {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
      (H : I → Finset (Fin n)) (L : I → Finset D),
    (∀ i, 2 ≤ (H i).card) → CodegreeLE H univ t → (∀ i, (L i).card = t*n) →
    t*n < Fintype.card I → Fintype.card I ≤ t*n.choose 2 →
    Fintype.card D < Fintype.card I → (∀ c, ∃ i, c ∈ L i) →
    (∃ i, (H i).card*((H i).card-1) < n-1) →
    let E := univ.filter fun i => (H i).card = 2
    let η := 1/((k:ℝ)+1)
    (↑(t*n.choose 2-E.card:ℕ):ℝ) ≤ η*n*(t*n:ℕ) →
    ∀ (A : Finset D) (V : Fin n → Finset D), (∀ x, Disjoint A (V x)) →
    (A.card:ℝ) ≤ (1-ε)*(t*n:ℕ) →
    (∑ x, ∑ y ∈ univ.erase x,
      let J := if x = y then ∅ else (E.filter fun i => x ∈ H i).filter fun i => y ∈ H i
      let U := A ∪ V x ∪ V y
      (∑ i ∈ J, (↑((L i \ U).card+(U \ L i).card:ℕ):ℝ)) +
        (↑(t-J.card:ℕ):ℝ)*U.card+(t:ℝ)*(V x ∩ V y).card) ≤ η*n*((t*n:ℕ):ℝ)^2 →
    Colourable H univ L := by
  obtain ⟨k,hk⟩ := mixed_uniform ε hε
  refine ⟨k, ?_⟩
  intro n t hn ht I D _ _ _ H L hs hc he hm hf hd hu hr E η hb A V ha hg hp
  let P : Instance n t := ⟨I, D, H, L, hs, hc, he, hm, hf, hd, hu, hr⟩
  apply hk hn ht P
  refine ⟨hb, A, V, ha, hg, ?_⟩
  rw [P.templateCost_split]
  exact hp

/-- Uniform common-palette alternative for every positive multiplicity. -/
theorem common_case :
    ∃ k : ℕ, ∀ {n t : ℕ}, k+1 ≤ n → 1 ≤ t →
    ∀ {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
      (H : I → Finset (Fin n)) (L : I → Finset D),
    (∀ i, 2 ≤ (H i).card) → CodegreeLE H univ t → (∀ i, (L i).card = t*n) →
    t*n < Fintype.card I → Fintype.card I ≤ t*n.choose 2 →
    Fintype.card D < Fintype.card I → (∀ c, ∃ i, c ∈ L i) →
    (∃ i, (H i).card*((H i).card-1) < n-1) →
    let E := univ.filter fun i => (H i).card = 2
    ∀ A : Finset D, A.card = t*n →
    2*(∑ i ∈ E, (↑((L i \ A).card+(A \ L i).card:ℕ):ℝ)) +
      2*(↑(t*n.choose 2-E.card:ℕ):ℝ)*(t*n:ℕ) ≤
        (1/((k:ℝ)+1))*n*((t*n:ℕ):ℝ)^2 →
    Colourable H univ L := by
  have hd : Scale.Designs := Repair.designs
  obtain ⟨k,hk⟩ := common_uniform hd
  refine ⟨k,?_⟩
  intro n t hn ht I D _ _ _ H L hs hc he hm hf hD hu hr E A ha hp
  let P : Instance n t := ⟨I,D,H,L,hs,hc,he,hm,hf,hD,hu,hr⟩
  apply hk hn ht P
  refine ⟨A,ha,?_⟩
  rw [P.commonCost_split (by omega)]
  exact hp

/-- Bounded-rank list completion from weights with a fixed positive load gap. -/
theorem fractional_finish {r K ε : ℝ}
    (hr : 0 ≤ r) (hK : 0 < K) (he : 0 < ε) (he' : ε ≤ 1/20) :
    ∃ n₀ : ℝ, ∀ (n N : ℝ), n₀ ≤ n →
    ∀ (I V D : Type) [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
      [Fintype D] [DecidableEq D] (H : I → Finset V) (L : I → Finset D) (W : I → D → ℝ),
      2 ≤ n → n ≤ N → (Fintype.card I : ℝ) ≤ n*N → (Fintype.card V : ℝ) ≤ n →
      (Fintype.card D : ℝ) ≤ n*N → (∀ i, ((H i).card : ℝ) ≤ r) →
      (∀ v, ((univ.filter fun i => v ∈ H i).card : ℝ) ≤ N) →
      (∀ v u, v ≠ u → (((univ.filter fun i => v ∈ H i) ∩
        (univ.filter fun i => u ∈ H i)).card : ℝ) ≤ N/n) →
      (∀ i c, 0 ≤ W i c) → (∀ i c, W i c ≤ K/N) → (∀ i c, 0 < W i c → c ∈ L i) →
      (∀ i, 1-ε ≤ ∑ c, W i c) → (∀ i, ∑ c, W i c ≤ 1) →
      (∀ v c, ∑ i ∈ univ.filter (fun j => v ∈ H j), W i c ≤ 1-20*ε) →
      ∃ f : I → D, (∀ i, f i ∈ L i) ∧
        ∀ i j, i ≠ j → (H i ∩ H j).Nonempty → f i ≠ f j := by
  obtain ⟨m,hm⟩ := Flow.Matrix.complete hr hK he he'
  refine ⟨m,?_⟩
  intro n N hn I V D _ _ _ _ _ _ H L W h₀ h₁ hi hv hc h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact hm n N hn I V D H L W ⟨h₀,h₁,hi,hv,h₂,h₃,h₄⟩ hc ⟨h₅,h₆,h₇,h₈,h₉,h₁₀⟩

end ListEFL
