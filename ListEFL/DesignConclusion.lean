module

public import ListEFL.BalancedDesign
public import ListEFL.LayerConstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace ListEFL.Layer
open Finset Demands Parity Reserve Orientation
noncomputable section
open Classical
variable {I V C : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {H : I → Finset V} {W : I → Finset C} {D : V → Finset C} {k m n t u w a : ℕ}
    {x y z : V} {c : C} {i : I} {E S R : Finset I} {p q f g : I → C}
    {l : I → Fin t} {b : C → Fin t}
local notation "nv" => Fintype.card V
local notation "nc" => Fintype.card C

omit [DecidableEq I] in
theorem instance_of_one (h : Demands.Near H D W t u w) (ht : 0 < t)
    (hC : nc = t*(nv-1)) (he : 4 ∣ nv)
    (ha : 0 < a) (hw : w ≤ a) (hn : nv*w ≤ 2*(a*a)) (hr : 2*w+a < nv-1)
    (hs : Weave.Size V (2*w+1) k)
    (h₁ : 26*w ≤ k) (h₂ : 26*(u+2*a) ≤ k) (h₃ : nv*(26*w) ≤ k*k)
    (hc : One V (a+k)) : Exact H D W := by
  have hv : 0 < nv-1 := by omega
  have hd : 0 < nc := by rw [hC];positivity
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp hd
  obtain ⟨b,hb⟩ := grid hC
  obtain ⟨e,U,he',hl⟩ := embed h
  obtain ⟨F,hF⟩ := physical hb (mapped e he' hl h) he d ha hw hn hr hs h₁ h₂ h₃
    (parallel hb (by omega) hc)
  exact unmap e he' hl h hF

/-- It is enough to extend sparse precolourings of simple complete
graphs of order divisible by four with sparse forbidden lists. -/
theorem normalize (h : Extension) : Balance.Normalized := by
  obtain ⟨T,_,hx⟩ := h
  let d := 2000*(T+1)
  intro t ht
  refine ⟨4*d*d,by unfold d;positivity,?_⟩
  intro n u w he hn hu I V C _ _ _ _ _ H D W hv hc hp
  subst n
  obtain ⟨a,ha,hw,hn',hr,hk,hs,h₁,h₂,h₃,ht',hz⟩ := scales (T := T) rfl hn hu
  refine instance_of_one hp ht hc he ha hw hn' hr ⟨hk,hs⟩ h₁ h₂ h₃ ?_
  intro J B _ _ _ _ G
  exact hx V J B G (a+100*a) he ht' hz

theorem designs (h : Extension) : Scale.Designs :=
  Balance.designs (normalize h)

theorem common (h : Extension) : CommonCompletion :=
  common_completion (designs h)

theorem sufficient (h : Extension) (hF : FractionalCompletion) : BoundedCodegree :=
  of_designs_and_fractional (designs h) hF

end
end ListEFL.Layer
