import Mathlib

/- Coefficients in units of the half-window model. This checks the calculus of
   a one-step linear sieve estimate. It does not assert a distribution theorem. -/
namespace QuarterBuchstab
open Set
noncomputable section

def lower (a : ℝ) := 4 * Real.log ((1 - 2*a) / (2*a))
def charge (t : ℝ) := 4 / (t * (1 - 2*t))
def loss (a b : ℝ) := ∫ t in a..b, charge t

theorem charge_deriv {t : ℝ} (ht : 0 < t) (hu : t < 1/2) :
    HasDerivAt (fun x => -lower x) (charge t) t := by
  have h : 0 < 1 - 2*t := by linarith
  have hd := (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hr := ((hd.const_sub 1).div hd (by positivity)).log (by
    change (1 - 2*t) / (2*t) ≠ 0
    positivity)
  unfold lower charge
  convert (hr.const_mul 4).neg using 1
  simp only [Pi.div_apply]
  field_simp
  ring

theorem balance {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1/2) :
    lower a - loss a b = lower b := by
  have hi : ContinuousOn charge (uIcc a b) := by
    rw [uIcc_of_le hab]
    unfold charge
    have hc : Continuous (fun t : ℝ => t * (1 - 2*t)) :=
      continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id))
    refine continuousOn_const.div hc.continuousOn ?_
    intro t ht
    have ht₀ := ha.trans_le ht.1
    have ht₁ : 0 < 1 - 2*t := by linarith [ht.2]
    exact (mul_pos ht₀ ht₁).ne'
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun x => -lower x) (charge t) t := by
    rw [uIcc_of_le hab]
    exact fun t ht => charge_deriv (ha.trans_le ht.1) (ht.2.trans_lt hb)
  unfold loss
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi.intervalIntegrable]
  ring

theorem fifth : lower (1/5) = 4 * Real.log (3/2) := by
  unfold lower
  norm_num

theorem sixth : lower (1/6) = 4 * Real.log 2 := by
  unfold lower
  norm_num

theorem sixth_loss : loss (1/6) (1/5) = 4 * Real.log (4/3) := by
  have h := balance (a := 1/6) (b := 1/5) (by norm_num) (by norm_num) (by norm_num)
  rw [sixth, fifth] at h
  rw [show (4/3 : ℝ) = 2 / (3/2) by norm_num, Real.log_div (by norm_num) (by norm_num)]
  linarith

theorem fifth_upper : lower (1/5) < 1.621861 := by
  have h := Real.log_div_le_sum_range_add (x := 1/5) (by norm_num) (by norm_num) 6
  rw [show (1 + (1/5 : ℝ)) / (1 - 1/5) = 3/2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  rw [fifth]
  linarith

/-- Necessary net improvement over the stated model, not over the true count. -/
theorem required_gain {a gain : ℝ} (ha : 1/6 ≤ a) (hb : a ≤ 1/5)
    (h : 2.6 ≤ lower a - loss a (1/5) + gain) : 0.978139 < gain := by
  rw [balance (by linarith : 0 < a) hb (by norm_num)] at h
  linarith [fifth_upper]

end
end QuarterBuchstab
#print axioms QuarterBuchstab.sixth_loss
#print axioms QuarterBuchstab.required_gain

