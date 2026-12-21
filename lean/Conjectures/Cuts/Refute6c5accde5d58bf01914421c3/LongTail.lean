import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Geometry
import Conjectures.Cuts.Refute6c5accde5d58bf01914421c3.Finite

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Uniform weights with d = 6√m. Here each position earns at least
twice its own mass. Even coarse estimates for the factorial and
primorial suffice once the interval has at least 325 terms.
-/
noncomputable section
namespace Neighbours.Sieve
open Real Finset
variable {a m i : ℕ} {d : ℝ}

lemma topLog_lb (a m b : ℕ) (h : 2^b ≤ a+m) :
    0.693*b ≤ topLog a m := by
  have hw : (2:ℝ)^b ≤ ((a+m:ℕ):ℝ) := by exact_mod_cast h
  have hl := log_le_log (by positivity) hw
  rw [log_pow] at hl
  unfold topLog
  rw [mul_comm]
  refine le_trans ?_ hl
  exact mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (by positivity)

lemma Run.topLog_sq (h : Run a (m+1)) (hm : 0 < m) : 2*log m ≤ topLog a m := by
  have hx := h.above
  rw [Nat.add_sub_cancel] at hx
  have ht : (m:ℝ)^2 ≤ ((a+m:ℕ):ℝ) := by exact_mod_cast (show m^2 ≤ a+m by nlinarith)
  have hu := log_le_log (by positivity) ht
  rw [log_pow,Nat.cast_ofNat] at hu
  exact hu

lemma Run.tail_loss (h : Run a (m+1)) (hm : 324 ≤ m) (ht : 12 ≤ topLog a m) :
    losses m ≤ 0.625*m*topLog a m := by
  have hm' : (324:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < m := by omega
  have u : overhead m ≤ m^m*4^m :=
    Nat.mul_le_mul (Nat.factorial_le_pow m) (primorial_le_four_pow m)
  have hu := log_le_log (show (0:ℝ) < overhead m by exact_mod_cast overhead_pos m)
    (show ((overhead m):ℝ) ≤ (m:ℝ)^m*4^m by exact_mod_cast u)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat] at hu
  have hc : (m:ℝ)*(log m+2*log 2) ≤ (m:ℝ)*(topLog a m/2+1.388) :=
    mul_le_mul_of_nonneg_left (by linarith [h.topLog_sq hm0,log_two_lt_d9]) (by positivity)
  unfold losses
  linarith only [hu,hc,hm',mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) m)]

lemma tailGain (hm : 0 < m) (he : d^2 = 36*m) (hi : i ≤ m) :
    2 ≤ gain d (radius m i) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv : ((m:ℝ)-2*i)^2 ≤ (m:ℝ)^2 := by
    have hi' : (i:ℝ) ≤ m := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_left hi' (Nat.cast_nonneg (α:=ℝ) i)]
  have hu : radius m i ≤ 9*d^2/256 := by
    have := div_le_div_of_nonneg_right hv hm'.le
    rw [show (m:ℝ)^2 = m*m by ring] at this
    rw [mul_div_cancel_right₀ _ hm'.ne'] at this
    rw [he,radius]
    nlinarith
  unfold gain rate137
  linarith only [log_le_log (radius_pos hm i) hu]

lemma tailReward (a : ℕ) (hm : 0 < m) (he : d^2 = 36*m) :
    2*totalMass a m ≤ reward a m d := by
  rw [totalMass,mul_sum,reward]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
    (tailGain hm he (Nat.lt_succ_iff.mp (mem_range.mp hi))) (mass_nonneg ..))

lemma tailLog (hm : 0 < m) (he : d^2 = 36*m) : log (4*d^2/m) ≤ 6 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  rw [he,← mul_assoc,mul_div_cancel_right₀ _ hm'.ne']
  have h := log_le_log (by norm_num) (show (4:ℝ)*36 ≤ 2^8 by norm_num)
  rw [log_pow,Nat.cast_ofNat] at h
  linarith only [h,log_two_lt_d9]

end Neighbours.Sieve
end

/-
The entire infinite range.
-/
noncomputable section
namespace Neighbours.Sieve
open Real
variable {a m : ℕ}

lemma contradictTail {M H D A d T : ℝ} (hm : 324 ≤ M) (ht : 12 ≤ H) (hd : 14 ≤ d)
    (hd' : d ≤ M/3) (hu : D ≤ 0.625*M*H)
    (hl : (M+1)*H-D ≤ A)
    (hc : d-1 < A-2*H → 2*A ≤ (d-1)*(2*H+T) - 3.93*d)
    (hv : T ≤ 6) : False := by
  have hm0 : 0 ≤ M := by linarith
  have hh : 0 ≤ H := by linarith
  have hw := mul_le_mul_of_nonneg_left ht hm0
  have hs : d-1 < A-2*H := by
    have hh' := mul_le_mul_of_nonneg_right hm hh
    linarith only [hu,hl,hd',hw,hh',hm]
  have hi := mul_le_mul_of_nonneg_left hv (show 0 ≤ d-1 by linarith)
  have hr := mul_le_mul_of_nonneg_right hd' hh
  linarith only [hc hs,hi,hr,hd',ht,hu,hl,hm,hw]

lemma Run.finite (h : Run a (m+1)) : m < 324 := by
  by_contra! hma
  have hm : 0 < m := by omega
  have hm' : (324:ℝ) ≤ m := by exact_mod_cast hma
  have ht : 12 ≤ topLog a m := by
    have h0 := h.initial
    have := topLog_lb a m 19 (by omega)
    norm_num at this
    linarith
  let d : ℝ := 6*√(m:ℝ)
  have he : d^2 = 36*m := by
    rw [show d = 6*√(m:ℝ) from rfl,mul_pow,sq_sqrt (by positivity)]
    norm_num
  have hd0 : 0 ≤ d := by unfold d; positivity
  have hd : 14 ≤ d := by nlinarith
  have hd' : d ≤ m/3 := by nlinarith
  refine contradictTail hm' ht hd hd' (h.tail_loss hma ht) h.lower ?_ (tailLog hm he)
  intro hs
  have s : Setup a m d := ⟨h.pos,hm,hd,hs⟩
  exact (tailReward a hm he).trans s.compare

end Neighbours.Sieve
end
