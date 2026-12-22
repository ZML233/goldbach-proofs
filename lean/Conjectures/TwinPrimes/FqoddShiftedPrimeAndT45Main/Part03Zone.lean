import Conjectures.TwinPrimes.FqoddShiftedPrimeAndT45Main.Part01Sheet
-- SPDX-License-Identifier: Apache-2.0

-- Zone
namespace ShiftFactor
open Filter Real
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q n : ℕ} {r : Regime p q}

def Regime.zone (r : Regime p q) (n : ℕ) := n/(r.order n)^6
def Regime.depth (r : Regime p q) (n : ℕ) := q*r.order n^3
def Regime.limit (r : Regime p q) (n : ℕ) := r.depth n*r.zone n

structure WideStage (r : Regime p q) (n : ℕ)  : Prop extends Stage r n where
  high : 10000000*(q+r.B*q+r.Z+1) ≤ r.order n
  wide : p.C*r.order n^6 ≤ p.width (p.level n)

lemma Regime.after (r : Regime p q) : ∀ᶠ n : ℕ in atTop, WideStage r n := by
  filter_upwards [r.ready,r.grows.eventually (eventually_ge_atTop _),r.outgrows_nat p.C 6]
    with n hs hu hw
  exact ⟨hs,hu,hw⟩

namespace WideStage
variable (s : WideStage r n)
include s

lemma many : 10000000 ≤ r.order n := by have := s.high;omega

lemma layer : p.degree (p.level n) ≤ r.zone n := by
  rw [Regime.zone,Nat.le_div_iff_mul_le (by have := s.one;positivity)]
  rw [Plan.degree_eq,mul_right_comm]
  refine (Nat.mul_le_mul_right _ s.wide).trans ?_
  rw [←pow_succ']
  exact (Nat.pow_le_pow_right (p.width_pos _) (by unfold Plan.sizePow;omega :
    p.t+1+1 ≤ p.sizePow)).trans (p.lower s.pos)

lemma width : p.width (p.level n) ≤ r.zone n := by
  refine le_trans ?_ s.layer
  rw [Plan.degree_eq]
  exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ p.cpos)

lemma zone_positive : 1 ≤ r.zone n := (p.width_pos _).trans s.width

omit s in
lemma zone_upper : r.zone n ≤ n := Nat.div_le_self _ _

lemma barrier : r.barrier (r.order n) ≤ r.zone n := by
  refine le_trans ?_ s.width
  rw [Regime.barrier]
  have hm : r.Z ≤ r.order n := by have := s.high;omega
  exact (Nat.mul_le_mul_left _ hm).trans (by
    rw [←sq]
    exact (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 100000)).trans s.room)

lemma depth_pos : 1 ≤ r.depth n :=
  Nat.mul_pos (by have := r.qlarge;omega) (Nat.one_le_pow _ _ s.one)

omit s in
lemma zone_le : r.zone n*r.order n^6 ≤ n := Nat.div_mul_le_self _ _

lemma cost : 10000000*r.limit n ≤ n := by
  rw [Regime.limit,Regime.depth,←mul_assoc,←mul_assoc,mul_comm _ (r.zone n)]
  refine le_trans (Nat.mul_le_mul_left _ ?_) zone_le
  rw [show (6:ℕ)=3+3 by decide,pow_add]
  exact Nat.mul_le_mul_right _ ((show 10000000*q ≤ r.order n by have := s.high;omega).trans
    (Nat.le_self_pow (by decide) _))

end WideStage

end
end ShiftFactor

-- ZoneCosts
namespace ShiftFactor
open Filter Real
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q n : ℕ} {r : Regime p q}

namespace WideStage
variable (s : WideStage r n)
include s

lemma zone_power : (n:ℝ) ≤ ((r.zone n:ℝ)+1)*(r.order n:ℝ)^6 := by
  have hc := (Nat.div_lt_iff_lt_mul (show 0 < r.order n^6 by have := s.one;positivity)).mp
    (Nat.lt_succ_self (r.zone n))
  exact_mod_cast hc.le

lemma log_n : log (n:ℝ) ≤ (r.order n:ℝ)^2 := by
  have hn := s.pos
  have h1 : (n:ℝ) ≤ (q:ℝ)^(r.B*r.order n) := by
    exact_mod_cast (Nat.le_succ n).trans (r.small_n s.one)
  refine (log_le_log (by positivity) h1).trans ?_
  rw [log_pow]
  refine (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans ?_
  rw [Nat.cast_mul,mul_right_comm,sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r.B*q ≤ r.order n by have := s.high;omega))
    (Nat.cast_nonneg _)

lemma rank : 8*(1+log (r.zone n:ℝ)) ≤ (r.depth n:ℝ) := by
  have hz : 0 < r.zone n := s.zone_positive
  have hu := log_le_log (by positivity : (0:ℝ) < r.zone n) (Nat.cast_le.mpr (zone_upper (r:=r)))
  have hv : 1 ≤ (r.order n:ℝ)^2 := by exact_mod_cast s.quad_one
  refine le_trans (b:=16*(r.order n:ℝ)^2) (by linarith [s.log_n]) ?_
  have ht : 16*r.order n^2 ≤ r.depth n := by
    rw [Regime.depth,pow_succ' (r.order n) 2,←mul_assoc]
    exact Nat.mul_le_mul_right _ (le_trans (by have := s.many;omega : 16 ≤ r.order n)
      (Nat.le_mul_of_pos_left _ (by have := r.qlarge;omega)))
  exact_mod_cast ht

lemma fits {a : ℕ} (ha : n ≤ 100*a) : (2*r.depth n+1)*r.zone n ≤ a := by
  have h1 := s.depth_pos
  have h2 := s.cost
  rw [Regime.limit] at h2
  have hh : (2*r.depth n+1)*r.zone n ≤ 3*(r.depth n*r.zone n) := by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

lemma big_zone : 100000*r.quad n ≤ r.zone n := s.room.trans s.width

lemma small_zone : 10000000*r.zone n ≤ n :=
  (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ s.depth_pos)).trans s.cost

end WideStage

lemma Regime.tiny_poly (r : Regime p q) {ε : ℝ} (he : 0 < ε) (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, (r.order n:ℝ)^d ≤ (n:ℝ)^ε := by
  have hq : (1:ℝ)<q := by exact_mod_cast r.qlarge
  have ht := Real.one_lt_rpow hq he
  filter_upwards [r.grows.eventually (Plan.powers_vs_exp zero_lt_one ht zero_lt_one d),
    r.ready] with n hh hn
  rw [one_mul,one_mul] at hh
  have hv : (q:ℝ)^(r.order n/2) ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_right (by have := r.qlarge;omega : 0<q)
      (by omega : r.order n/2 ≤ 1000*r.order n)).trans
      ((r.large_width n).trans (Regime.width_le p hn.pos))
  rw [←Real.rpow_mul_natCast (by positivity : 0 ≤ (q:ℝ)),mul_comm ε,Real.rpow_natCast_mul (by positivity)] at hh
  exact hh.trans (Real.rpow_le_rpow (by positivity) hv he.le)

end
end ShiftFactor

-- ScaleCube
namespace ShiftFactor.WideStage
open Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {p : Plan} {q n j : ℕ} {r : Regime p q} (t : WideStage r n)
include t

lemma zone_cube : 100000*r.order n^3 ≤ r.zone n := t.space.trans t.width

lemma cube_factor :
    r.factor n^10000000 ≤ (q:ℝ)^(r.order n^3) := by
  rw [←r.factor_pow,Regime.quad,pow_succ' (r.order n) 2]
  exact pow_le_pow_right₀ r.rq1 (Nat.mul_le_mul_right _ t.many)

lemma zone_factor :
    r.factor n^10000000 ≤ (q:ℝ)^r.zone n := by
  refine t.cube_factor.trans (pow_le_pow_right₀ r.rq1 ?_)
  have := t.zone_cube
  omega

lemma depth_factor :
    r.factor n^10000000 ≤ (2:ℝ)^r.depth n := by
  refine t.cube_factor.trans ?_
  rw [Regime.depth,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le) _

lemma room_sum (hj : n ≤ 100*j) : 10*(r.limit n+r.order n^3) ≤ j := by
  have h1 := t.zone_cube
  have h2 := t.small_zone
  have h3 := t.cost
  omega

lemma fits_short (hj : n ≤ 100*j) : r.limit n ≤ j := by have := t.room_sum hj;omega

lemma exponent_bound : Real.exp (4*(1+Real.log (r.zone n:ℝ))) ≤ r.factor n^12 := by
  have hq := t.factor_pos
  have hn : (r.zone n:ℝ) ≤ r.factor n := (Nat.cast_le.mpr zone_upper).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) t.n_size)
  have hx : Real.exp 1 ≤ r.factor n^2 :=
    Real.exp_one_lt_three.le.trans (by nlinarith [t.factor_big])
  have hz := t.zone_positive
  rw [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_add,
    Real.exp_log (by positivity),show (12:ℕ)=3*4 by decide,pow_mul,pow_succ _ 2]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul hx hn (by positivity) (by positivity)) _

end
end ShiftFactor.WideStage

-- ScaledBounds
namespace ShiftFactor
open Filter
open scoped Classical ComplexConjugate
noncomputable section

variable {X Y Z L : ℝ} {k b d : ℕ}

lemma scaled_le (hz : 1 ≤ Z) (hx : 0 ≤ X) (hl : Z^(b+d) ≤ L)
    (hy : Y ≤ Z^b) : X*Y/L ≤ X/Z^d := by
  have h0 : 0<L := lt_of_lt_of_le (by positivity) hl
  rw [div_le_div_iff₀ h0 (by positivity),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hy (by positivity)).trans
    (by rw [←pow_add];exact hl)) hx

lemma scaled_add (hz : 2 ≤ Z) (hx : 0 ≤ X) (hd : d+1 ≤ k) :
    X/Z^k + X/Z^k ≤ X/Z^d := by
  have hz' : 1 ≤ Z := by linarith
  rw [←add_div,←two_mul,mul_comm]
  exact scaled_le hz' hx (b:=1)
    (pow_le_pow_right₀ hz' (by omega)) (by rw [pow_one];exact hz)

lemma scaled_mul (hz : 1 ≤ Z) (hx : 0 ≤ X)
    (hw : Y ≤ Z^b) (hd : b+d ≤ k) : Y*(X/Z^k) ≤ X/Z^d := by
  rw [←mul_div_assoc,mul_comm Y]
  exact scaled_le hz hx (pow_le_pow_right₀ hz hd) hw

lemma scaled_drop (hz : 1 ≤ Z) (hx : 0 ≤ X) (hd : d ≤ k) :
    X/Z^k ≤ X/Z^d := by
  exact div_le_div_of_nonneg_left hx (by positivity) (pow_le_pow_right₀ hz hd)

variable {p : Plan} {q n j : ℕ} {r : Regime p q}

lemma WideStage.sieve_error (t : WideStage r n) {N W : ℝ}
    (hN : N ≤ (q:ℝ)^r.limit n*r.factor n^12)
    (hW : (2:ℝ)^r.depth n*W ≤ r.factor n^12) :
    N*((q:ℝ)^j/(q:ℝ)^(r.limit n+r.order n^3)) + (q:ℝ)^j*W ≤
      (q:ℝ)^j/r.factor n^100020 := by
  have hq := r.rq1
  have hz := t.factor_one
  refine le_trans (add_le_add ?_ ?_) (scaled_add (k:=100021) t.factor_big
    (by positivity) (by decide))
  · refine (mul_le_mul_of_nonneg_right hN (by positivity)).trans ?_
    rw [←mul_div_assoc,pow_add,mul_assoc,mul_div_mul_left _ _ (by positivity),mul_comm]
    exact scaled_le hz (by positivity)
      ((pow_le_pow_right₀ hz (by decide : 12+100021 ≤ 10000000)).trans t.cube_factor) le_rfl
  rw [mul_comm] at hW
  refine (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hW) (by positivity)).trans ?_
  rw [←mul_div_assoc]
  exact scaled_le hz (by positivity)
    ((pow_le_pow_right₀ hz (by decide : 12+100021 ≤ 10000000)).trans t.depth_factor) le_rfl

end
end ShiftFactor
