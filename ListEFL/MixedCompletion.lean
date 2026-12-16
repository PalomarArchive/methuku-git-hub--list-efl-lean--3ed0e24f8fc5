module

public import ListEFL.TailEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section Magnitude
namespace ListEFL.Sizing
open Finset
noncomputable section

/-- Bounds on the base, order and multiplicity for choosing integral parameters. -/
structure Size where
  B : ℕ
  K : ℕ
  t : ℕ
  n : ℕ
  big : 1000000 ≤ B
  depth : 10 ≤ K
  mul : 1 ≤ t
  order : B^(500*K) ≤ n

namespace Size
variable (s : Size)

def vol (a b e : ℕ) := s.t^a * s.n^b * s.B^e
def Up (x a b u v k : ℕ) := x*s.B^v ≤ k*s.vol a b u
def Low (x a b u v k : ℕ) := s.vol a b u ≤ k*x*s.B^v

theorem pos : 0 < s.B := by have := s.big; omega
theorem vertices : 1 ≤ s.n := (Nat.one_le_pow _ _ s.pos).trans s.order
theorem vol_pos (a b e : ℕ) : 0 < s.vol a b e := by
  have := s.pos;have := s.vertices;have := s.mul
  unfold vol;positivity

theorem vol_mul (a b u a' b' u' : ℕ) :
    s.vol (a+a') (b+b') (u+u') = s.vol a b u*s.vol a' b' u' := by
  simp only [vol,pow_add]
  ac_rfl

theorem vol_shift (a b u v : ℕ) : s.vol a b (u+v) = s.vol a b u*s.B^v := by
  simp only [vol,pow_add,mul_assoc]

variable {s : Size} {a b u v k x a' b' u' v' k' y : ℕ}

theorem compare (s : Size) (ha : a ≤ a') (hb : b ≤ b')
    (he : u ≤ u' + 500*s.K*(b'-b)) :
    s.vol a b u ≤ s.vol a' b' u' := by
  have ht := Nat.pow_le_pow_right s.mul ha
  have hp := Nat.pow_le_pow_right s.pos he
  rw [pow_add,pow_mul] at hp
  have hh := hp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left s.order _))
  unfold vol
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hh).trans_eq ?_
  rw [show s.t^a'*s.n^b*(s.B^u'*s.n^(b'-b)) =
       s.t^a'*(s.n^b*s.n^(b'-b))*s.B^u' by ac_rfl,← pow_add,Nat.add_sub_of_le hb]

theorem Up.times (h : s.Up x a b u v k) (h' : s.Up y a' b' u' v' k') :
    s.Up (x*y) (a+a') (b+b') (u+u') (v+v') (k*k') := by
  unfold Up at *
  rw [pow_add,vol_mul]
  exact le_trans (le_of_eq (by ac_rfl : x*y*(s.B^v*s.B^v') = x*s.B^v*(y*s.B^v')))
    ((Nat.mul_le_mul h h').trans_eq (by ac_rfl))

theorem Low.times (h : s.Low x a b u v k) (h' : s.Low y a' b' u' v' k') :
    s.Low (x*y) (a+a') (b+b') (u+u') (v+v') (k*k') := by
  unfold Low at *
  rw [vol_mul,pow_add]
  exact (Nat.mul_le_mul h h').trans_eq (by ac_rfl)

theorem Up.plus (h : s.Up x a b u v k) (h' : s.Up y a b u v k') :
    s.Up (x+y) a b u v (k+k') := by
  unfold Up at *
  rw [add_mul,add_mul]
  exact Nat.add_le_add h h'

theorem Up.shift (h : s.Up x a b u v k) (a' b' u' v' : ℕ)
    (ha : a ≤ a') (hb : b ≤ b') (he : u+v' ≤ u'+v+500*s.K*(b'-b)) :
    s.Up x a' b' u' v' k := by
  have hh := s.compare ha hb he
  rw [vol_shift,vol_shift] at hh
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos s.pos (n := v))
  unfold Up at h
  rw [mul_right_comm x, mul_assoc k]
  exact (Nat.mul_le_mul_right _ h).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ hh)

theorem Up.lt (h : s.Up x a b u v k) (h' : s.Low y a' b' u' v' k')
    (ha : a ≤ a') (hb : b ≤ b') (he : u+v'+1 ≤ u'+v+500*s.K*(b'-b))
    (hc : k*k' < 1000000) : x < y := by
  by_contra! hn
  have hh := s.compare ha hb he
  rw [vol_shift,vol_shift,vol_shift,pow_one] at hh
  have hy := h'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k' hn))
  have hk := Nat.mul_le_mul_right (s.B^v) hy
  have hz := Nat.mul_le_mul_left (k'*s.B^v') h
  have h₁ : s.vol a b u * s.B^v' * s.B ≤ s.vol a b u * s.B^v' * (k*k') := by
    exact hh.trans (hk.trans ((le_of_eq (by ac_rfl : k'*x*s.B^v'*s.B^v =
      k'*s.B^v'*(x*s.B^v))).trans (hz.trans_eq (by ac_rfl))))
  exact (not_le_of_gt (hc.trans_le s.big)) (Nat.le_of_mul_le_mul_left h₁
    (Nat.mul_pos (s.vol_pos _ _ _) (Nat.pow_pos s.pos)))

end Size

end
end ListEFL.Sizing
end Magnitude

section MagnitudeFloor
namespace ListEFL.Sizing
open Finset
noncomputable section

namespace Size
variable (s : Size)

def cut (a b v : ℕ) := s.vol a b 0 / s.B^v

theorem upper (a b v : ℕ) : s.Up (s.cut a b v) a b 0 v 1 := by
  unfold Up cut
  rw [one_mul]
  exact Nat.div_mul_le_self _ _

theorem next (a b v : ℕ) : s.Low (s.cut a b v+1) a b 0 v 1 := by
  unfold Low cut
  rw [one_mul,add_mul,one_mul]
  have hh := Nat.mod_lt (s.vol a b 0) (Nat.pow_pos (n := v) s.pos)
  have he := Nat.div_add_mod (s.vol a b 0) (s.B^v)
  rw [mul_comm] at he
  omega

theorem lower (a b v : ℕ) (h : v ≤ 500*s.K*b) : s.Low (s.cut a b v) a b 0 v 2 := by
  have hv : s.B^v ≤ s.vol a b 0 := by
    have hh := s.compare (Nat.zero_le a) (Nat.zero_le b)
      (show v ≤ 0+500*s.K*(b-0) by simpa using h)
    simpa [vol] using hh
  have hn : 0 < s.cut a b v := Nat.div_pos hv (Nat.pow_pos s.pos)
  exact (s.next a b v).trans (Nat.mul_le_mul_right _ (by omega))

theorem num (a : ℕ) : s.Up a 0 0 0 0 a := by simp [Up,vol]
theorem unit (a : ℕ) (h : 0 < a) : s.Low a 0 0 0 0 1 := by simpa [Low,vol] using (show 1 ≤ a from h)
theorem powerU (m : ℕ) : s.Up (s.B^m) 0 0 m 0 1 := by simp [Up,vol]
theorem powerL (m : ℕ) : s.Low (s.B^m) 0 0 m 0 1 := by simp [Low,vol]
theorem nU : s.Up s.n 0 1 0 0 1 := by simp [Up,vol]
theorem nL : s.Low s.n 0 1 0 0 1 := by simp [Low,vol]
theorem tU : s.Up s.t 1 0 0 0 1 := by simp [Up,vol]
theorem tL : s.Low s.t 1 0 0 0 1 := by simp [Low,vol]

variable {s : Size} {a b u v x y k : ℕ}
theorem Up.mono (h : s.Up x a b u v k) (he : y ≤ x) : s.Up y a b u v k :=
  (Nat.mul_le_mul_right _ he).trans h
theorem Low.mono (h : s.Low x a b u v k) (he : x ≤ y) : s.Low y a b u v k :=
  h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))

theorem Up.sq (h : s.Up x a b u v k) : s.Up (x^2) (a+a) (b+b) (u+u) (v+v) (k*k) :=
  pow_two x ▸ h.times h
theorem Low.sq (h : s.Low x a b u v k) : s.Low (x^2) (a+a) (b+b) (u+u) (v+v) (k*k) :=
  pow_two x ▸ h.times h

end Size

end
end ListEFL.Sizing
end MagnitudeFloor

section SizingChoice
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

def sample := s.cut 0 1 2
def sigma := s.cut 0 1 (155*s.K)
def owners := s.cut 0 1 (105*s.K)
def cutoff := s.cut 0 1 (100*s.K)
def support := s.cut 0 1 (101*s.K)
def testBound := s.cut 0 1 (10*s.K)
def recv := s.cut 0 1 (23*s.K)
def own := s.cut 0 1 (25*s.K)
def matchGap := s.cut 0 1 (45*s.K)
def window := s.cut 1 1 1
def held := s.cut 1 1 3
def cap := s.cut 1 1 4
def supply := s.cut 1 1 5
def err := s.cut 1 1 (2*s.K)
def omitName := s.cut 1 1 (3*s.K)
def omitRow := s.cut 1 1 (3*s.K)
def dev := s.cut 1 1 (3*s.K)
def prev := s.cut 1 1 (5*s.K)
def al1 := s.cut 1 1 (3*s.K)
def sc1 := s.cut 1 1 (5*s.K)
def save := s.cut 1 1 (10*s.K)
def dev1 := s.cut 1 1 (9*s.K)
def deep := s.cut 1 1 (13*s.K)
def al0 := s.cut 1 1 (15*s.K)
def floor := s.cut 1 1 (16*s.K)
def sc0 := s.cut 1 1 (60*s.K)
def change := s.cut 1 1 (40*s.K)
def excess := s.cut 1 1 (30*s.K)
def promoted := s.cut 1 1 (116*s.K)
def dev0 := s.cut 1 1 (142*s.K)
def bound := s.cut 1 1 (99*s.K)
def freq := s.cut 1 1 (96*s.K)
def damage := s.cut 1 1 (147*s.K)
def drop := s.cut 1 1 (147*s.K)
def block := s.cut 1 1 (4*s.K)
def choices := s.cut 1 1 (3*s.K)
def depth0 := s.cut 1 1 (1*s.K)
def width := s.cut 1 1 (2*s.K)
def localMax := s.cut 1 1 (6*s.K)
def colourMax := s.cut 1 1 (6*s.K)
def quota := s.cut 1 1 (22*s.K)
def del0 := s.cut 1 0 (110*s.K)
def miss := s.cut 1 2 (350*s.K)
def omitted := s.cut 1 2 (5*s.K)
def near := s.cut 1 2 (5*s.K)
def reserve := s.cut 1 2 (100*s.K)
def energy := s.cut 2 2 (13*s.K)
def loss1 := s.cut 2 2 (9*s.K)
def loss0 := s.cut 2 2 (142*s.K)
def factor := s.B^6
def test := s.B^(20*s.K)
def mix := s.B^(11*s.K)
def limit := s.B^(500*s.K)
def ratio := s.B^(1*s.K)

def M := s.t*s.n - s.del0
def common := s.t*s.n - s.window

theorem deletion_small : (2 * s.del0) ≤ (s.t * s.n) :=
  (((s.num 2).times (s.upper 1 0 (110*s.K))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem omit_small : s.window ≤ (s.t * s.n) :=
  ((s.upper 1 1 1).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le


theorem MU : s.Up s.M 1 1 0 0 1 := (s.tU.times s.nU).mono (Nat.sub_le _ _)
theorem ML : s.Low s.M 1 1 0 0 2 := by
  have := s.deletion_small
  simp only [M,Low,vol,pow_zero,pow_one,mul_one]
  omega

theorem Mcard : s.M+s.del0 = s.t*s.n := by
  unfold M
  have := s.deletion_small
  omega

theorem Gcard : s.common+s.window = s.t*s.n := Nat.sub_add_cancel s.omit_small

end ListEFL.Sizing.Size
end SizingChoice

section SizingFirst
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem vertices_ge : 4 ≤ s.n :=
  ((s.num 4).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem size_ge : 8 ≤ (s.t * s.n) :=
  ((s.num 8).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem cutoff_ge : 2 ≤ s.cutoff :=
  ((s.num 2).lt (s.lower 0 1 (100*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem drop_strict : (3 * s.miss) < ((s.del0 + 1) * ((s.cutoff + 1) ^ 2)) :=
  ((s.num 3).times (s.upper 1 2 (350*s.K))).lt ((s.next 1 0 (110*s.K)).times ((s.lower 0 1 (100*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1)).sq)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem drop_le : s.del0 ≤ s.t :=
  ((s.upper 1 0 (110*s.K)).lt s.tL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem light_le : s.damage ≤ s.deep :=
  ((s.upper 1 1 (147*s.K)).lt (s.lower 1 1 (13*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem few_centres : (100 * (s.sigma * s.t)) ≤ (s.t * s.n) :=
  (((s.num 100).times ((s.upper 0 1 (155*s.K)).times s.tU)).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem near_le : (1000 * s.deep) ≤ (s.t * s.n) :=
  (((s.num 1000).times (s.upper 1 1 (13*s.K))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem greedy_room : ((s.deep + (4 * (s.sigma * s.t))) + (2 * s.del0)) < (s.t * s.n) :=
  (((((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 4).times ((s.upper 0 1 (155*s.K)).times s.tU)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 0 (110*s.K))).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem support_pos : 0 < s.support :=
  (s.num 0).lt (s.lower 0 1 (101*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem choices_pos : 0 < s.choices :=
  (s.num 0).lt (s.lower 1 1 (3*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem enough_room : ((5 * (s.choices + s.block)) + (5 * s.del0)) ≤ (s.t * s.n) :=
  (((((s.num 5).times (((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (4*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 5).times (s.upper 1 0 (110*s.K))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem mass_le : ((3 * s.miss) + (2 * ((s.sigma * s.sigma) * s.t))) ≤ (s.block * s.support) :=
  (((((s.num 3).times (s.upper 1 2 (350*s.K))).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 0 1 (155*s.K)).times (s.upper 0 1 (155*s.K))).times s.tU)).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 1 1 (4*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (101*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem mean_le : (2 * ((3 * s.miss) + (2 * ((s.sigma * s.sigma) * s.t)))) ≤ (s.choices * s.testBound) :=
  (((s.num 2).times ((((s.num 3).times (s.upper 1 2 (350*s.K))).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 0 1 (155*s.K)).times (s.upper 0 1 (155*s.K))).times s.tU)).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.lower 1 1 (3*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (10*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem variance_le : ((8 * s.sigma) * ((3 * s.miss) + (2 * ((s.sigma * s.sigma) * s.t)))) ≤ (s.choices * (s.testBound ^ 2)) :=
  ((((s.num 8).times (s.upper 0 1 (155*s.K))).times ((((s.num 3).times (s.upper 1 2 (350*s.K))).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 0 1 (155*s.K)).times (s.upper 0 1 (155*s.K))).times s.tU)).shift 1 2 0 (310*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.lower 1 1 (3*s.K) (by have := s.depth; omega)).times (s.lower 0 1 (10*s.K) (by have := s.depth; omega)).sq)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem local_le : (s.damage + ((2 * s.sigma) * s.t)) ≤ s.localMax :=
  ((((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((s.num 2).times (s.upper 0 1 (155*s.K))).times s.tU).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (6*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem column_le : (s.t * ((s.support + s.cutoff) + (2 * s.sigma))) ≤ s.colourMax :=
  ((s.tU.times (((((s.upper 0 1 (101*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (100*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 0 1 (155*s.K))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (6*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem held_le : (((s.depth0 + s.colourMax) + s.localMax) + s.width) ≤ s.held :=
  ((((((((s.upper 1 1 (1*s.K)).shift 1 1 0 (1*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (6*s.K)).shift 1 1 0 (1*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (1*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (6*s.K)).shift 1 1 0 (1*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (1*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (2*s.K)).shift 1 1 0 (1*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 3 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem thin_le : ((s.width + (s.t * s.testBound)) + (s.t * s.sigma)) < s.depth0 :=
  (((((s.upper 1 1 (2*s.K)).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times (s.upper 0 1 (10*s.K))).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times (s.upper 0 1 (155*s.K))).shift 1 1 0 (2*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (1*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem large_le : (((2 * s.M) * s.localMax) + (s.localMax * s.depth0)) ≤ (s.width * s.depth0) :=
  ((((((s.num 2).times s.MU).times (s.upper 1 1 (6*s.K))).shift 2 2 0 (6*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 1 1 (6*s.K)).times (s.upper 1 1 (1*s.K))).shift 2 2 0 (6*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 1 1 (2*s.K) (by have := s.depth; omega)).times (s.lower 1 1 (1*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end SizingFirst

section SizingStars
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem small_order : s.sigma < s.n :=
  (s.upper 0 1 (155*s.K)).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem energy_le : ((s.sample * s.sigma) * ((s.t * (3 * s.M)) ^ 2)) ≤ (s.energy ^ 2) :=
  ((((s.upper 0 1 2).times (s.upper 0 1 (155*s.K))).times (s.tU.times ((s.num 3).times s.MU)).sq).lt (s.lower 2 2 (13*s.K) (by have := s.depth; omega)).sq
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem sample_size : ((((32 * s.sample) * s.t) + (3 * (s.owners * s.t))) + (3 * (((s.sigma * s.t) + s.t) + s.deep))) ≤ (3 * (s.n * s.t)) :=
  ((((((((s.num 32).times (s.upper 0 1 2)).times s.tU).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 3).times ((s.upper 0 1 (105*s.K)).times s.tU)).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 3).times ((((((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).lt ((s.unit 3 (by decide)).times (s.nL.times s.tL))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem gap_pair : ((4 * s.cap) + s.del0) ≤ s.window :=
  (((((s.num 4).times (s.upper 1 1 4)).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 1 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem sample_margin : (((4 * s.save) + (2 * s.cap)) + (2 * (((s.sample * s.t) + (s.t + s.deep)) + (s.sigma * s.t)))) < s.window :=
  ((((((s.num 4).times (s.upper 1 1 (10*s.K))).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 4)).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times ((((((s.upper 0 1 2).times s.tU).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 1 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem cap_size : (((((3 * s.cap) + (2 * s.save)) + (s.sample * s.t)) + (s.t + s.deep)) + (s.sigma * s.t)) ≤ (s.n * s.t) :=
  (((((((((((s.num 3).times (s.upper 1 1 4)).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (10*s.K))).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 2).times s.tU).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).lt (s.nL.times s.tL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem held_length : (s.cap + s.del0) < (s.sample * s.t) :=
  (((s.upper 1 1 4).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 0 1 2 (by have := s.depth; omega)).times s.tL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem energy_room : ((4 * s.M) + (4 * s.energy)) ≤ ((3 * s.save) * s.M) :=
  (((((s.num 4).times s.MU).shift 2 2 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 4).times (s.upper 2 2 (13*s.K))).shift 2 2 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (((s.unit 3 (by decide)).times (s.lower 1 1 (10*s.K) (by have := s.depth; omega))).times s.ML)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem owners_pos : 0 < s.owners :=
  (s.num 0).lt (s.lower 0 1 (105*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem damage_pos : 0 < s.damage :=
  (s.num 0).lt (s.lower 1 1 (147*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem supported : (2 * (((s.t + s.damage) + (s.sigma * s.t)) + s.cap)) ≤ (s.t * s.n) :=
  (((s.num 2).times ((((((s.tU.shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 4).shift 1 1 0 4 (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem bad_count : ((27 * s.n) * (s.t * s.n)) ≤ (s.limit * (s.sigma * s.damage)) :=
  ((((s.num 27).times s.nU).times (s.tU.times s.nU)).lt ((s.powerL (500*s.K)).times ((s.lower 0 1 (155*s.K) (by have := s.depth; omega)).times (s.lower 1 1 (147*s.K) (by have := s.depth; omega))))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem removal_count : (s.n * ((s.t * s.n) ^ 2)) ≤ (s.limit * (s.drop * (s.omitted + 1))) :=
  ((s.nU.times (s.tU.times s.nU).sq).lt ((s.powerL (500*s.K)).times ((s.lower 1 1 (147*s.K) (by have := s.depth; omega)).times ((s.lower 1 2 (5*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1))))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem overlap_count : (s.n * ((s.t * s.n) ^ 2)) ≤ (s.limit * (s.drop * (s.t * ((s.owners + 1) * s.owners)))) :=
  ((s.nU.times (s.tU.times s.nU).sq).lt ((s.powerL (500*s.K)).times ((s.lower 1 1 (147*s.K) (by have := s.depth; omega)).times (s.tL.times (((s.lower 0 1 (105*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1)).times (s.lower 0 1 (105*s.K) (by have := s.depth; omega))))))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem deficit_count : (s.n * (s.t * s.n)) ≤ (s.limit * s.miss) :=
  ((s.nU.times (s.tU.times s.nU)).lt ((s.powerL (500*s.K)).times (s.lower 1 2 (350*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem sample_room : ((16 * s.sample) + s.sigma) ≤ s.n :=
  (((((s.num 16).times (s.upper 0 1 2)).shift 0 1 0 2 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 2 (by decide) (by decide) (by have := s.depth; omega))).lt s.nL
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem held_count : (s.held + (s.t + s.deep)) ≤ (s.sample * s.t) :=
  ((((s.upper 1 1 3).shift 1 1 0 3 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 3 (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 0 1 2 (by have := s.depth; omega)).times s.tL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem healthy_loss : (((((s.damage + s.del0) + (s.del0 + s.drop)) + (2 * (((s.del0 + s.drop) + (2 * (s.damage + s.del0))) + 1))) * (s.t * s.n)) + (((2 * s.sigma) * s.t) * s.M)) ≤ s.loss0 :=
  (((((((((((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((s.upper 1 0 (110*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((((((s.upper 1 0 (110*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).times (s.tU.times s.nU)).shift 2 2 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((((s.num 2).times (s.upper 0 1 (155*s.K))).times s.tU).times s.MU).shift 2 2 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 2 2 (142*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem recovered_loss : (((17 * s.save) * s.M) + (((2 * s.sigma) * s.t) * s.M)) ≤ s.loss1 :=
  ((((((s.num 17).times (s.upper 1 1 (10*s.K))).times s.MU).shift 2 2 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((((s.num 2).times (s.upper 0 1 (155*s.K))).times s.tU).times s.MU).shift 2 2 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 2 2 (9*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem healthy_size : ((s.damage + (s.del0 + s.drop)) + (2 * (((s.del0 + s.drop) + (2 * (s.damage + s.del0))) + 1))) ≤ s.dev0 :=
  ((((((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((s.upper 1 0 (110*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((((((s.upper 1 0 (110*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 1 1 (147*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 0 (110*s.K)).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (147*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (142*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem recovered_size : ((2 * s.save) + 1) ≤ s.dev1 :=
  (((((s.num 2).times (s.upper 1 1 (10*s.K))).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (10*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (9*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end SizingStars

section SizingSave
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem cap_pos : 0 < s.cap :=
  (s.num 0).lt (s.lower 1 1 4 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem fit_small : (2 * ((s.deep + (s.sigma * s.t)) + s.change)) ≤ s.cap :=
  (((s.num 2).times (((((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (40*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 4 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem held_below : s.held ≤ s.M :=
  ((s.upper 1 1 3).lt s.ML
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem fit_slack : ((s.mix * s.M) * ((s.deep + (s.sigma * s.t)) + s.change)) ≤ (s.cap * s.held) :=
  ((((s.powerU (11*s.K)).times s.MU).times (((((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (40*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.lower 1 1 4 (by have := s.depth; omega)).times (s.lower 1 1 3 (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem fit_loss : (((2 * s.M) * s.cap) + (((2 * s.M) * ((s.deep + (s.sigma * s.t)) + s.change)) * s.mix)) ≤ ((s.cap * s.save) * s.mix) :=
  ((((((s.num 2).times s.MU).times (s.upper 1 1 4)).shift 2 2 0 4 (by decide) (by decide) (by have := s.depth; omega)).plus (((((s.num 2).times s.MU).times (((((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (40*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)))).times (s.powerU (11*s.K))).shift 2 2 0 4 (by decide) (by decide) (by have := s.depth; omega))).lt (((s.lower 1 1 4 (by have := s.depth; omega)).times (s.lower 1 1 (10*s.K) (by have := s.depth; omega))).times (s.powerL (11*s.K)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem room_left : (2 * (s.change + 2)) ≤ s.deep :=
  (((s.num 2).times (((s.upper 1 1 (40*s.K)).shift 1 1 0 (40*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 2).shift 1 1 0 (40*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (13*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem loss_le : (((s.sigma * s.t) + (2 * s.change)) + 2) ≤ s.excess :=
  (((((((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (40*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (40*s.K))).shift 1 1 0 (40*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (40*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 2).shift 1 1 0 (40*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (30*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem absorb_deep : (2 * ((31 * (s.sigma * s.t)) + (20 * s.excess))) ≤ s.deep :=
  (((s.num 2).times ((((s.num 31).times ((s.upper 0 1 (155*s.K)).times s.tU)).shift 1 1 0 (30*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 20).times (s.upper 1 1 (30*s.K))).shift 1 1 0 (30*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (13*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem absorb_low : (31 * (s.sigma * s.t)) ≤ (10 * s.save) :=
  (((s.num 31).times ((s.upper 0 1 (155*s.K)).times s.tU)).lt ((s.unit 10 (by decide)).times (s.lower 1 1 (10*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem match_min : 0 < s.floor :=
  (s.num 0).lt (s.lower 1 1 (16*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem match_sum : ((s.n * s.loss0) + (s.sigma * s.loss1)) ≤ (s.bound * ((s.own + 1) * s.floor)) :=
  ((((s.nU.times (s.upper 2 2 (142*s.K))).shift 2 3 0 (142*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times (s.upper 2 2 (9*s.K))).shift 2 3 0 (142*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 1 1 (99*s.K) (by have := s.depth; omega)).times (((s.lower 0 1 (25*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1)).times (s.lower 1 1 (16*s.K) (by have := s.depth; omega))))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem match_lower : (2 * (((2 * (s.t * s.n)) * s.matchGap) + ((s.freq * s.n) + (s.bound * (s.n / 2))))) ≤ ((s.own + 1) * s.floor) :=
  (((s.num 2).times (((((s.num 2).times (s.tU.times s.nU)).times (s.upper 0 1 (45*s.K))).shift 1 2 0 (45*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((((s.upper 1 1 (96*s.K)).times s.nU).shift 1 2 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 1 1 (99*s.K)).times (s.nU.mono (Nat.div_le_self _ 2))).shift 1 2 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (45*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (((s.lower 0 1 (25*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1)).times (s.lower 1 1 (16*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem match_upper : ((2 * (((s.t * s.n) * (s.owners + s.sigma)) + s.reserve)) + ((s.t * s.n) * s.matchGap)) ≤ s.near :=
  (((((s.num 2).times ((((s.tU.times s.nU).times (((s.upper 0 1 (105*s.K)).shift 0 1 0 (105*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (105*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 2 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 2 (100*s.K)).shift 1 2 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 2 0 (45*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.times s.nU).times (s.upper 0 1 (45*s.K))).shift 1 2 0 (45*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 2 (5*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem match_cost : ((2 * (((s.freq * s.n) + (s.bound * (s.n / 2))) + (((s.t * s.n) * (s.owners + s.sigma)) + s.reserve))) + (2 * (s.t * s.n))) ≤ (s.t * (s.matchGap ^ 2)) :=
  (((((s.num 2).times ((((((s.upper 1 1 (96*s.K)).times s.nU).shift 1 2 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 1 1 (99*s.K)).times (s.nU.mono (Nat.div_le_self _ 2))).shift 1 2 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((((s.tU.times s.nU).times (((s.upper 0 1 (105*s.K)).shift 0 1 0 (105*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (105*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 2 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 2 (100*s.K)).shift 1 2 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 2 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.tU.times s.nU)).shift 1 2 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.tL.times (s.lower 0 1 (45*s.K) (by have := s.depth; omega)).sq)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end SizingSave

section SizingScales
namespace ListEFL.Sizing
open Finset
noncomputable section

namespace Size
variable (s : Size)
open Earlier

theorem scale : Scales s.n s.t s.M s.damage s.deep s.sigma s.cutoff s.del0 s.miss
    s.support s.block s.choices s.testBound s.depth0 s.width s.localMax s.colourMax s.held := by
  have hy : s.t*(s.n-1)+s.t = s.t*s.n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel s.vertices]
  have ht := s.drop_le
  have hm := s.Mcard
  exact ⟨s.mul, s.vertices, s.cutoff_ge, hm, s.drop_strict, by omega,
    s.light_le, s.few_centres, s.near_le, by have := s.greedy_room; omega,
    s.support_pos, s.choices_pos, by have := s.enough_room; omega,
    s.mass_le, s.mean_le, s.variance_le, s.local_le, s.column_le, s.held_le, s.thin_le,
    s.large_le⟩

theorem reference : Reference.Limits s.n s.t s.M s.common s.sigma s.owners s.sample
    s.deep s.energy s.cap s.save := by
  have hm := s.Mcard
  have hg := s.Gcard
  have ht := Nat.mul_comm s.n s.t
  refine ⟨s.small_order, s.energy_le, s.sample_size, s.cap_pos, ?_, ?_, s.cap_size, ?_, ?_⟩
  · have := s.gap_pair
    omega
  · have := s.sample_margin
    omega
  · have := s.held_length
    omega
  · linarith only [s.energy_room]

theorem savings : Savings s.M s.t s.sigma s.cap s.save s.deep s.held s.change s.excess
    (1/(s.mix:ℝ)) := by
  have hp : 0 < s.mix := Nat.pow_pos s.pos
  have h : 0 < (s.mix : ℝ) := by exact_mod_cast hp
  refine ⟨⟨s.cap_pos, s.fit_small, by positivity, ?_, ?_, ?_⟩, s.room_left, s.loss_le,
    s.absorb_deep, s.absorb_low⟩
  · rw [div_le_iff₀ h, one_mul]
    exact_mod_cast hp
  · rw [Nat.cast_sub s.held_below, sub_sub_cancel]
    have hi := s.fit_slack
    have hc : (s.mix:ℝ)*s.M*(↑(s.deep+s.sigma*s.t+s.change:ℕ):ℝ) ≤ (s.cap:ℝ)*s.held :=
      by exact_mod_cast hi
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, le_div_iff₀ h]
    linarith only [hc]
  · let k := s.deep+s.sigma*s.t+s.change
    have hc : 2*(s.M:ℝ)*s.cap+2*s.M*k*s.mix ≤ (s.cap:ℝ)*s.save*s.mix :=
      by exact_mod_cast s.fit_loss
    have hm : (↑(s.M-s.held:ℕ):ℝ) ≤ s.M := by exact_mod_cast Nat.sub_le s.M s.held
    apply le_trans (b := 2*(1/(s.mix:ℝ))*s.M*s.cap+2*s.M*k)
    · exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
          (by positivity))
    · rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_mul_eq_mul_div,
        div_add' _ _ _ h.ne', div_le_iff₀ h]
      exact hc

end Size

end
end ListEFL.Sizing
end SizingScales

section SizingLocal
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem ceiling_le : (4 * ((s.sigma * s.t) + s.t)) ≤ (s.t * s.n) :=
  (((s.num 4).times ((((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem small_error : (s.ratio * s.err) ≤ (s.t * s.n) :=
  (((s.powerU (1*s.K)).times (s.upper 1 1 (2*s.K))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem order_le : (s.sigma * s.t) ≤ s.err :=
  (((s.upper 0 1 (155*s.K)).times s.tU).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem err_pos : 0 < s.err :=
  (s.num 0).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem grow_le : (s.t * s.n) ≤ (s.test * s.err) :=
  ((s.tU.times s.nU).lt ((s.powerL (20*s.K)).times (s.lower 1 1 (2*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem close_le : (s.deep + s.bound) ≤ s.err :=
  ((((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (99*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem room_le : (2 * ((((((s.sigma * s.t) + s.t) + s.deep) + s.supply) + s.omitName) + s.bound)) ≤ (s.t * s.n) :=
  (((s.num 2).times ((((((((((((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 5).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (3*s.K)).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (99*s.K)).shift 1 1 0 5 (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem near_small : s.near < ((s.t * s.n) * s.n) :=
  (s.upper 1 2 (5*s.K)).lt ((s.tL.times s.nL).times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)

theorem prom_le : (((s.n * s.loss0) + (s.sigma * s.loss1)) + (s.promoted * s.near)) ≤ (s.promoted * ((s.t * s.n) * s.n)) :=
  ((((((s.nU.times (s.upper 2 2 (142*s.K))).shift 2 3 0 (142*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times (s.upper 2 2 (9*s.K))).shift 2 3 0 (142*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 2 3 0 (121*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 1 1 (116*s.K)).times (s.upper 1 2 (5*s.K))).shift 2 3 0 (121*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.lower 1 1 (116*s.K) (by have := s.depth; omega)).times ((s.tL.times s.nL).times s.nL))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem total_common : ((s.promoted + (s.sigma * s.t)) + (s.del0 * s.n)) ≤ s.window :=
  ((((((s.upper 1 1 (116*s.K)).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (110*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 1 0 (110*s.K)).times s.nU).shift 1 1 0 (110*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 1 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem fraction_le : ((2 * (s.t * s.n)) + (s.factor * (s.promoted + 1))) ≤ (s.factor * s.window) :=
  (((((s.num 2).times (s.tU.times s.nU)).shift 1 1 0 0 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.powerU 6).times (((s.upper 1 1 (116*s.K)).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 0 (by decide) (by decide) (by have := s.depth; omega))).lt ((s.powerL 6).times (s.lower 1 1 1 (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pos0 : (s.dev0 + (2 * s.promoted)) ≤ s.dev :=
  ((((s.upper 1 1 (142*s.K)).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (116*s.K))).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (3*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem pos1 : (s.dev1 + (2 * s.promoted)) ≤ s.dev :=
  ((((s.upper 1 1 (9*s.K)).shift 1 1 0 (9*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (116*s.K))).shift 1 1 0 (9*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (3*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem budget_le : (((s.n * (s.dev0 + (2 * s.promoted))) + (s.sigma * s.dev1)) + (((s.sigma * s.t) + s.t) * s.n)) ≤ (2 * s.reserve) :=
  ((((((s.nU.times (((s.upper 1 1 (142*s.K)).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (116*s.K))).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 2 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times (s.upper 1 1 (9*s.K))).shift 1 2 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 (155*s.K) (by decide) (by decide) (by have := s.depth; omega))).times s.nU).shift 1 2 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.unit 2 (by decide)).times (s.lower 1 2 (100*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem prev_le : (s.deep + (s.sigma * s.t)) ≤ s.prev :=
  ((((s.upper 1 1 (13*s.K)).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (13*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (5*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem users_le : (s.t * ((s.support + s.cutoff) + s.sigma)) ≤ s.freq :=
  ((s.tU.times (((((s.upper 0 1 (101*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (100*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (100*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (96*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem common_room : (((s.promoted + s.freq) + s.omitName) + (s.sigma * s.t)) ≤ s.window :=
  ((((((((s.upper 1 1 (116*s.K)).shift 1 1 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (96*s.K)).shift 1 1 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 1 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem name_room : ((s.freq + s.omitName) + s.t) ≤ s.err :=
  ((((((s.upper 1 1 (96*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem star_room : ((s.prev + s.omitRow) + s.t) ≤ s.err :=
  ((((((s.upper 1 1 (5*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (s.tU.shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem losses : ((s.del0 + s.bound) + (2 * s.prev)) ≤ s.err :=
  ((((((s.upper 1 0 (110*s.K)).shift 1 1 0 (99*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (99*s.K)).shift 1 1 0 (99*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (5*s.K))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem owner_room : ((s.t * (s.owners + s.sigma)) + (s.t * s.own)) ≤ s.err :=
  ((((s.tU.times (((s.upper 0 1 (105*s.K)).shift 0 1 0 (105*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (155*s.K)).shift 0 1 0 (105*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (25*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times (s.upper 0 1 (25*s.K))).shift 1 1 0 (25*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem lower_le : ((s.del0 + s.dev) + (2 * (s.prev + s.bound))) ≤ (2 * s.err) :=
  ((((((s.upper 1 0 (110*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 1 1 (5*s.K)).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (99*s.K)).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.unit 2 (by decide)).times (s.lower 1 1 (2*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem upper_le : ((1 + s.promoted) + (2 * s.sc1)) ≤ (2 * s.err) :=
  ((((((s.num 1).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (116*s.K)).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (5*s.K))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.unit 2 (by decide)).times (s.lower 1 1 (2*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end SizingLocal

section SizingSupport
namespace ListEFL.Sizing.Size
open Earlier
variable (s : Size)

theorem supply_le : s.supply ≤ s.cap :=
  ((s.upper 1 1 5).lt (s.lower 1 1 4 (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem spare_le : ((s.t * s.n) + (s.factor * (s.bound + s.freq))) ≤ (s.factor * s.supply) :=
  ((((s.tU.times s.nU).shift 1 1 0 0 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.powerU 6).times (((s.upper 1 1 (99*s.K)).shift 1 1 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (96*s.K)).shift 1 1 0 (96*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 0 (by decide) (by decide) (by have := s.depth; omega))).lt ((s.powerL 6).times (s.lower 1 1 5 (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem scale_le : s.sc0 ≤ s.sc1 :=
  ((s.upper 1 1 (60*s.K)).lt (s.lower 1 1 (5*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem level_le : s.al0 ≤ s.al1 :=
  ((s.upper 1 1 (15*s.K)).lt (s.lower 1 1 (3*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem healthy_le : s.loss0 ≤ ((s.al0 + 1) * s.sc0) :=
  ((s.upper 2 2 (142*s.K)).lt (((s.lower 1 1 (15*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1)).times (s.lower 1 1 (60*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem recovered_le : s.loss1 ≤ ((s.al1 + 1) * s.sc1) :=
  ((s.upper 2 2 (9*s.K)).lt (((s.lower 1 1 (3*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1)).times (s.lower 1 1 (5*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem protect_le : (100 * s.sc1) ≤ (s.t * s.n) :=
  (((s.num 100).times (s.upper 1 1 (5*s.K))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem change_le : (((s.damage + s.promoted) + s.sc0) + (s.sigma * s.t)) ≤ s.change :=
  ((((((((s.upper 1 1 (147*s.K)).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (116*s.K)).shift 1 1 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (60*s.K)).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times s.tU).shift 1 1 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (40*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem addition_le : ((s.quota + 1) + s.sc1) ≤ s.err :=
  ((((((s.upper 1 1 (22*s.K)).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (5*s.K)).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem receiver_le : (2 * ((s.n * s.sc0) + (s.sigma * s.sc1))) ≤ ((s.quota + 1) * s.recv) :=
  (((s.num 2).times (((s.nU.times (s.upper 1 1 (60*s.K))).shift 1 2 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times (s.upper 1 1 (5*s.K))).shift 1 2 0 (60*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (((s.lower 1 1 (22*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1)).times (s.lower 0 1 (23*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem usable0 : ((((2 * (((s.quota + 1) + s.sc0) + (s.t * ((2 * s.own) + s.recv)))) + s.bound) + (s.t * s.own)) + s.freq) ≤ s.al0 :=
  (((((((((s.num 2).times (((((((s.upper 1 1 (22*s.K)).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (60*s.K)).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times ((((s.num 2).times (s.upper 0 1 (25*s.K))).shift 0 1 0 (23*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (23*s.K)).shift 0 1 0 (23*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (99*s.K)).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times (s.upper 0 1 (25*s.K))).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (96*s.K)).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (15*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem usable1 : ((((2 * (((s.quota + 1) + s.sc1) + (s.t * ((2 * s.own) + s.recv)))) + s.bound) + (s.t * s.own)) + s.freq) ≤ s.al1 :=
  (((((((((s.num 2).times (((((((s.upper 1 1 (22*s.K)).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (22*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (5*s.K)).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times ((((s.num 2).times (s.upper 0 1 (25*s.K))).shift 0 1 0 (23*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 0 1 (23*s.K)).shift 0 1 0 (23*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (99*s.K)).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.tU.times (s.upper 0 1 (25*s.K))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (96*s.K)).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt (s.lower 1 1 (3*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem uniform_le : (((8 * (s.t * s.n)) + (s.test * s.bound)) + (s.test * ((s.t * s.own) + s.freq))) ≤ (s.test * s.al0) :=
  (((((((s.num 8).times (s.tU.times s.nU)).shift 1 1 0 0 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.powerU (20*s.K)).times (s.upper 1 1 (99*s.K))).shift 1 1 0 0 (by decide) (by decide) (by have := s.depth; omega))).shift 1 1 0 0 (by decide) (by decide) (by have := s.depth; omega)).plus (((s.powerU (20*s.K)).times (((s.tU.times (s.upper 0 1 (25*s.K))).shift 1 1 0 (25*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.upper 1 1 (96*s.K)).shift 1 1 0 (25*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 0 (by decide) (by decide) (by have := s.depth; omega))).lt ((s.powerL (20*s.K)).times (s.lower 1 1 (15*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem incident0 : (2 * (s.loss0 + ((s.t * s.n) * s.promoted))) ≤ ((s.t * s.n) * s.omitRow) :=
  (((s.num 2).times (((s.upper 2 2 (142*s.K)).shift 2 2 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.times s.nU).times (s.upper 1 1 (116*s.K))).shift 2 2 0 (116*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.tL.times s.nL).times (s.lower 1 1 (3*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem incident1 : (2 * (s.loss1 + ((s.t * s.n) * s.promoted))) ≤ ((s.t * s.n) * s.omitRow) :=
  (((s.num 2).times (((s.upper 2 2 (9*s.K)).shift 2 2 0 (9*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.tU.times s.nU).times (s.upper 1 1 (116*s.K))).shift 2 2 0 (9*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.tL.times s.nL).times (s.lower 1 1 (3*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem old_le : ((4 * s.t) * (s.omitted + (((2 * s.n) * s.del0) + 1))) ≤ ((s.t * s.n) * s.omitName) :=
  ((((s.num 4).times s.tU).times (((s.upper 1 2 (5*s.K)).shift 1 2 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((((((s.num 2).times s.nU).times (s.upper 1 0 (110*s.K))).shift 1 1 0 (110*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus ((s.num 1).shift 1 1 0 (110*s.K) (by decide) (by decide) (by have := s.depth; omega))).shift 1 2 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.tL.times s.nL).times (s.lower 1 1 (3*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem new_le : ((2 * s.t) * s.near) ≤ ((s.t * s.n) * s.omitName) :=
  ((((s.num 2).times s.tU).times (s.upper 1 2 (5*s.K))).lt ((s.tL.times s.nL).times (s.lower 1 1 (3*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem star_le : (s.omitRow + (2 * (s.bound + (2 * s.prev)))) ≤ (2 * s.err) :=
  ((((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (((s.upper 1 1 (99*s.K)).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (5*s.K))).shift 1 1 0 (5*s.K) (by decide) (by decide) (by have := s.depth; omega)))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.unit 2 (by decide)).times (s.lower 1 1 (2*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem name_le : (s.omitName + (4 * s.freq)) ≤ (2 * s.err) :=
  ((((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 4).times (s.upper 1 1 (96*s.K))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega))).lt ((s.unit 2 (by decide)).times (s.lower 1 1 (2*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem inc_le : (128 * s.al1) ≤ s.err :=
  (((s.num 128).times (s.upper 1 1 (3*s.K))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem rows_le : (128 * (s.dev + (2 * s.omitRow))) ≤ s.err :=
  (((s.num 128).times (((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (3*s.K))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.lower 1 1 (2*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem deep_le : s.deep ≤ s.save :=
  ((s.upper 1 1 (13*s.K)).lt (s.lower 1 1 (10*s.K) (by have := s.depth; omega))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem load_le : (320 * (s.dev + (2 * s.al1))) ≤ (s.t * s.n) :=
  (((s.num 320).times (((s.upper 1 1 (3*s.K)).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.num 2).times (s.upper 1 1 (3*s.K))).shift 1 1 0 (3*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt (s.tL.times s.nL)
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem total_le : ((640 * s.t) * ((s.n * s.al0) + (s.sigma * s.al1))) ≤ ((s.t * s.n) * s.deep) :=
  ((((s.num 640).times s.tU).times (((s.nU.times (s.upper 1 1 (15*s.K))).shift 1 2 0 (15*s.K) (by decide) (by decide) (by have := s.depth; omega)).plus (((s.upper 0 1 (155*s.K)).times (s.upper 1 1 (3*s.K))).shift 1 2 0 (15*s.K) (by decide) (by decide) (by have := s.depth; omega)))).lt ((s.tL.times s.nL).times (s.lower 1 1 (13*s.K) (by have := s.depth; omega)))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

theorem floor_le : s.floor ≤ (s.al0 + 1) :=
  ((s.upper 1 1 (16*s.K)).lt ((s.lower 1 1 (15*s.K) (by have := s.depth; omega)).mono (Nat.le_add_right _ 1))
    (by decide) (by decide) (by have := s.depth; omega) (by decide)).le

end ListEFL.Sizing.Size
end SizingSupport

section SizingLimits
namespace ListEFL.Sizing
open Finset
noncomputable section

namespace Size
variable (s : Size)
open Earlier

def finalLimits (Q : ℕ) (hQ : Q ≤ s.ratio) (hthreshold : Sampling.threshold s.test ≤ s.n) :
    Earlier.Limits s.n s.t s.M s.damage s.deep s.cutoff s.del0 s.sigma s.cap s.save s.cap
      s.omitted s.owners s.common s.loss0 s.loss1 s.dev0 s.dev1 s.support s.change s.factor Q := by
  have hm := s.Mcard
  have hg := s.Gcard
  refine ⟨s.err, s.test, s.quota, s.recv, s.own, s.bound, s.floor, s.sc0, s.sc1, s.al0, s.al1,
    s.promoted, s.near, s.matchGap, s.reserve, s.prev, s.freq, s.supply, s.omitName, s.omitRow,
    s.dev, hm, (by have := s.vertices_ge; omega), s.size_ge, s.mul, s.cutoff_ge, s.ceiling_le,
    (Nat.mul_le_mul_right _ hQ).trans s.small_error, s.order_le, s.err_pos, Nat.pow_pos s.pos,
    hthreshold, s.grow_le, s.close_le, s.room_le, s.near_small, ?_, ?_, ?_, s.pos0, s.pos1,
    s.budget_le, s.prev_le, s.users_le, ?_, s.name_room, s.star_room, s.losses, s.owner_room,
    s.lower_le, s.upper_le, le_min s.supply_le s.supply_le, s.spare_le, s.scale_le,
    s.level_le, s.healthy_le, s.recovered_le, ?_, s.change_le, s.addition_le, s.receiver_le,
    s.usable0, s.usable1, s.uniform_le, s.incident0, s.incident1, s.old_le, s.new_le,
    s.star_le, s.name_le, s.inc_le, s.rows_le, s.deep_le, s.load_le, s.total_le, s.floor_le,
    ⟨s.match_min, s.match_sum, s.match_lower, s.near_small.le, s.match_upper, s.match_cost⟩⟩
  · rw [Nat.mul_sub]
    have := s.prom_le
    omega
  · have := s.total_common
    omega
  · linarith only [s.fraction_le, congrArg (s.factor * ·) hg]
  · have := s.common_room
    omega
  · have := s.protect_le
    omega

end Size

end
end ListEFL.Sizing
end SizingLimits

section SizingMargins
namespace ListEFL.Sizing
open Finset
noncomputable section

namespace Size
variable (s : Size)
open Earlier

theorem at_limit {i x y : ℕ} (hi : s.limit ≤ i) (h : x ≤ s.limit*y) :
    tolerance i * (x:ℝ) ≤ y := by
  have hu := h.trans (Nat.mul_le_mul_right y (hi.trans (Nat.le_succ i)))
  unfold tolerance
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity), mul_comm (y:ℝ)]
  exact_mod_cast hu

theorem window_cost {ε : ℝ} (hε : 0 < ε) (hb : 1 ≤ ε*s.B) :
    (1-ε)*(s.t*s.n:ℕ) ≤ (s.common:ℝ) := by
  have hn : s.window*s.B ≤ s.t*s.n := by
    simpa only [window, Up, vol, pow_zero, pow_one, mul_one, one_mul] using s.upper 1 1 1
  have hm : (s.window:ℝ)*s.B ≤ ↑(s.t*s.n:ℕ) := by exact_mod_cast hn
  have hg : (s.common:ℝ)+s.window = ↑(s.t*s.n:ℕ) := by exact_mod_cast s.Gcard
  linarith only [hg, mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) s.window),
    mul_le_mul_of_nonneg_left hm hε.le]

theorem margins {ε : ℝ} (hε : 0 < ε) (hb : 1 ≤ ε*s.B) {i : ℕ} (hi : s.limit ≤ i) :
    Reference.Margins s.n s.t s.M s.common s.sigma s.damage s.del0 s.drop s.omitted
      s.owners s.cap s.sample s.deep s.energy s.cap s.save ε (tolerance i) := by
  have hm := s.Mcard
  refine ⟨s.reference, s.vertices_ge, s.mul, s.owners_pos, s.damage_pos, s.window_cost hε hb,
    by omega, hm.ge, s.supported, ?_, ?_⟩
  · have h := s.at_limit hi s.bad_count
    push_cast at h ⊢
    linarith only [h]
  · have ha : s.n*(s.t*s.n)^2 ≤
        s.limit*(s.drop*min (s.omitted+1) (s.t*((s.owners+1)*s.owners))) := by
      rw [min_def]
      split
      · exact s.removal_count
      · exact s.overlap_count
    rw [mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul]
    exact s.at_limit hi ha

def scheme {ε : ℝ} (hε : 0 < ε) (hb : 1 ≤ ε*s.B) {i : ℕ} (hi : s.limit ≤ i)
    (Q : ℕ) (hQ : Q ≤ s.ratio) (ht : Sampling.threshold s.test ≤ s.n) :
    Scheme s.n s.t s.factor Q ε (tolerance i) := by
  refine ⟨s.M, s.damage, s.deep, s.sigma, s.cutoff, s.del0, s.miss, s.support, s.block, s.choices,
    s.testBound, s.depth0, s.width, s.localMax, s.colourMax, s.held, s.change, s.excess,
    1/(s.mix:ℝ), s.cap, s.save, s.cap, s.omitted, s.owners, s.common, s.drop, s.sample,
    s.energy, s.loss0, s.loss1, s.dev0, s.dev1, s.scale, s.savings, s.margins hε hb hi,
    s.finalLimits Q hQ ht, ?_, s.sample_room, s.held_count, s.healthy_loss, s.recovered_loss,
    s.healthy_size, s.recovered_size⟩
  rw [mul_assoc, ← Nat.cast_mul]
  exact s.at_limit hi s.deficit_count

end Size

end
end ListEFL.Sizing
end SizingMargins

section MixedCompletion
namespace ListEFL

/-- The base depends only on the private gap. The exponent may then depend on the
accuracy requested by the last colouring step. Neither depends on the multiplicity. -/
theorem mixed_parameters : Earlier.Parameters := by
  intro ε hε
  obtain ⟨b,hb⟩ := exists_nat_gt (1/ε)
  let B := 1000000+b
  have hB : 1000000 ≤ B := Nat.le_add_right _ _
  have hgap : 1 ≤ ε*(B:ℝ) := by
    have hb' : 1/ε < (B:ℝ) := hb.trans_le (by exact_mod_cast Nat.le_add_left b 1000000)
    rw [mul_comm]
    exact ((div_lt_iff₀ hε).mp hb').le
  refine ⟨B^6, Nat.pow_pos (by omega), ?_⟩
  intro Q _
  let K := 10+Q
  have hQ : Q ≤ B^(1*K) := by
    rw [one_mul]
    exact (Nat.le_add_left Q 10).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by omega) K))
  let k := B^(500*K)+Sampling.threshold (B^(20*K))
  refine ⟨k, ?_⟩
  intro n t hn ht
  have hm : B^(500*K) ≤ k := Nat.le_add_right _ _
  have hx : Sampling.threshold (B^(20*K)) ≤ k := Nat.le_add_left _ _
  have hk : k ≤ n := (Nat.le_succ k).trans hn
  let s : Sizing.Size := ⟨B, K, t, n, hB, Nat.le_add_right _ _, ht, hm.trans hk⟩
  exact ⟨s.scheme hε hgap hm Q hQ (hx.trans hk)⟩

/-- A single positive tolerance and a single order threshold suffice for all
multiplicities in the mixed alternative of Theorem 5.1. -/
theorem mixed_uniform (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ {n t : ℕ}, k+1 ≤ n → 1 ≤ t → ∀ P : Instance n t,
      P.Mixed ε (tolerance k) → P.Solved := by
  obtain ⟨D, hd, h⟩ := mixed_parameters ε hε
  obtain ⟨Q, hQ, finish⟩ := Earlier.finite D hd
  obtain ⟨k, hk⟩ := h Q hQ
  refine ⟨k, ?_⟩
  intro n t hn ht P hm
  obtain ⟨f⟩ := hk n t hn ht
  exact finish P hm f

theorem mixed_completion : MixedCompletion :=
  Earlier.mixed_of_parameters mixed_parameters

/-- The two outstanding alternatives are individually necessary and jointly sufficient. -/
theorem bounded_iff_common_fractional :
    BoundedCodegree ↔ CommonCompletion ∧ FractionalCompletion :=
  bounded_iff_completions.trans
    ⟨fun ⟨hc, _, hf⟩ => ⟨hc, hf⟩, fun ⟨hc, hf⟩ => ⟨hc, mixed_completion, hf⟩⟩

theorem of_remaining (hD : Scale.Designs) (hC : CommonPreparation) (hF : FractionalCompletion) :
    BoundedCodegree :=
  bounded_iff_common_fractional.mpr ⟨common_of_preparation hD hC, hF⟩

end ListEFL
end MixedCompletion
