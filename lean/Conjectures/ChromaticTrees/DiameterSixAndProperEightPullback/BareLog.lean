module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Series
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

section

public section

namespace DiameterSix.BareWings
open Finset DiameterSix.Series
open scoped BigOperators
noncomputable section

abbrev deriv := PowerSeries.derivative (R := ℚ)
abbrev cc := PowerSeries.constantCoeff (R := ℚ)
private def expCoeff (n : ℕ) : PS :=
  PowerSeries.C (R := ℚ) ((-1 : ℚ)^n / (Nat.factorial n : ℚ))

private theorem coeff_step (n : ℕ) : expCoeff (n+1) * (n+1 : ℕ) = - expCoeff n := by
  have h : ((-1 : ℚ)^(n+1) / ((n+1).factorial : ℚ)) * (n+1 : ℕ) =
      -((-1 : ℚ)^n / (n.factorial : ℚ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    have hn : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
  simpa [expCoeff] using congrArg (PowerSeries.C (R := ℚ)) h

private theorem derivative_partial (x : PS) (n : ℕ) :
    deriv (partialSubst expCoeff x (n+1)) = -deriv x * partialSubst expCoeff x n := by
  induction n with
  | zero => simp [partialSubst, expCoeff]
  | succ n ih =>
    have step (r : ℕ) : partialSubst expCoeff x (r+1) =
        partialSubst expCoeff x r + expCoeff r * x ^ r := Finset.sum_range_succ _ _
    rw [step (n+1), map_add, ih, step n]
    have hz : deriv (expCoeff (n+1)) = 0 := PowerSeries.derivative_C
    rw [Derivation.leibniz, hz, smul_zero, add_zero, Derivation.leibniz_pow,
      Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (x ^ n * deriv x) * coeff_step n

private theorem const_negativeExp (x : PS) : cc (negativeExp x) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [negativeExp, substitute, partialSubst, PowerSeries.coeff_mk,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem derivative_negativeExp (x : PS) (hx : cc x = 0) :
    deriv (negativeExp x) = - deriv x * negativeExp x := by
  apply PowerSeries.ext
  intro m
  have h1 := PowerSeries.X_pow_dvd_iff.mp (substitute_mod expCoeff hx (m+2)) (m+1)
    (Nat.lt_succ_self _)
  have h2 := PowerSeries.X_pow_dvd_iff.mp
    (dvd_mul_of_dvd_right (substitute_mod expCoeff hx (m+1)) (- deriv x)) m (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h1
  rw [mul_sub, map_sub, sub_eq_zero] at h2
  change PowerSeries.coeff (R := ℚ) m (deriv (substitute expCoeff x)) =
    PowerSeries.coeff (R := ℚ) m (-deriv x * substitute expCoeff x)
  rw [h2, ← derivative_partial, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, h1]


abbrev primitive (f : PS) : PS := PowerSeries.mk (fun n => match n with
  | 0 => 0
  | j+1 => PowerSeries.coeff (R := ℚ) j f / (j+1 : ℕ))

@[simp] theorem const_primitive (f : PS) : cc (primitive f) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, primitive, PowerSeries.coeff_mk]

@[simp] theorem derivative_primitive (f : PS) : deriv (primitive f) = f := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, primitive, PowerSeries.coeff_mk]
  simp only [Nat.cast_add, Nat.cast_one]
  exact div_mul_cancel₀ _ (by positivity)


abbrev unitLog (P : PS) : PS := primitive (deriv P * P⁻¹)

theorem exp_log_product (P : PS) (hP : cc P = 1) : negativeExp (unitLog P) * P = 1 := by
  have hInv := MvPowerSeries.inv_mul_cancel P (by change cc P ≠ 0; simp [hP])
  apply PowerSeries.derivative.ext
  · rw [Derivation.leibniz, derivative_negativeExp (unitLog P) (const_primitive _), unitLog,
      derivative_primitive, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul]
    linear_combination (-negativeExp (primitive (deriv P * P⁻¹)) * deriv P) * hInv
  · rw [map_mul, const_negativeExp, hP, one_mul, map_one]

theorem exp_log (P : PS) (hP : cc P = 1) : negativeExp (unitLog P) = P⁻¹ := by
  calc
    _ = (negativeExp (unitLog P) * P) * P⁻¹ := by
      rw [mul_assoc, MvPowerSeries.mul_inv_cancel P (by change cc P ≠ 0; simp [hP]), mul_one]
    _ = _ := by rw [exp_log_product P hP, one_mul]

theorem unitLog_mul (P Q : PS) (hP : cc P = 1) (hQ : cc Q = 1) :
    unitLog (P * Q) = unitLog P + unitLog Q := by
  have hnP : PowerSeries.constantCoeff (R := ℚ) P ≠ 0 := by change cc P ≠ 0; simp [hP]
  have hnQ : PowerSeries.constantCoeff (R := ℚ) Q ≠ 0 := by change cc Q ≠ 0; simp [hQ]
  have hnPQ : PowerSeries.constantCoeff (R := ℚ) (P*Q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hnP hnQ
  have hiP := MvPowerSeries.inv_mul_cancel P hnP
  have hiQ := MvPowerSeries.inv_mul_cancel Q hnQ
  have hiPQ := MvPowerSeries.inv_mul_cancel (P*Q) hnPQ
  apply PowerSeries.derivative.ext
  · rw [map_add, unitLog, unitLog, unitLog, derivative_primitive, derivative_primitive,
      derivative_primitive, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hPQne : P*Q ≠ 0 := fun h => hnPQ (by simp [h])
    apply mul_right_cancel₀ hPQne
    linear_combination (P * deriv Q + Q * deriv P) * hiPQ -
      (Q * deriv P) * hiP - (P * deriv Q) * hiQ
  · change cc (unitLog (P*Q)) = cc (unitLog P + unitLog Q)
    simp [unitLog]

theorem unitLog_injective {P Q : PS} (hP : cc P = 1) (hQ : cc Q = 1)
    (h : unitLog P = unitLog Q) : P = Q := by
  have hz : negativeExp (unitLog P) ≠ 0 := fun he => by
    have hc := const_negativeExp (unitLog P)
    simp [he] at hc
  apply mul_left_cancel₀ hz
  calc
    _ = 1 := exp_log_product P hP
    _ = _ := by rw [h, exp_log_product Q hQ]

end
end DiameterSix.BareWings
end
end
