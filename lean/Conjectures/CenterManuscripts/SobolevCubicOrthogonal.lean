import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial
open scoped Interval

namespace SobolevForm

noncomputable def value (g h : ℝ) (p q : ℝ[X]) : ℝ :=
  (∫ x in (-1 : ℝ)..1, p.eval x * q.eval x) / 2 +
    g * (p.eval 1 * q.eval 1 + p.eval (-1) * q.eval (-1)) +
    h * (p.derivative.eval 1 * q.derivative.eval 1 +
      p.derivative.eval (-1) * q.derivative.eval (-1))

theorem add_right (g h : ℝ) (p q r : ℝ[X]) :
    value g h p (q + r) = value g h p q + value g h p r := by
  simp only [value, eval_add, derivative_add, mul_add]
  rw [intervalIntegral.integral_add
    (f := fun x => p.eval x * q.eval x) (g := fun x => p.eval x * r.eval x)
    ((p.continuous.mul q.continuous).intervalIntegrable (-1) 1)
    ((p.continuous.mul r.continuous).intervalIntegrable (-1) 1)]
  ring

theorem symm (g h : ℝ) (p q : ℝ[X]) :
    value g h p q = value g h q p := by
  simp only [value, mul_comm (p.eval _) _, mul_comm (p.derivative.eval _) _]

theorem add_left (g h : ℝ) (p q r : ℝ[X]) :
    value g h (p + q) r = value g h p r + value g h q r := by
  rw [symm g h (p + q), add_right, symm g h r p, symm g h r q]

theorem zero_right (g h : ℝ) (p : ℝ[X]) : value g h p 0 = 0 := by
  simp [value]

theorem sum_right {ι : Type*} (g h : ℝ) (p : ℝ[X]) (s : Finset ι) (q : ι → ℝ[X]) :
    value g h p (∑ i ∈ s, q i) = ∑ i ∈ s, value g h p (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_right]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_right, ih]

theorem low_degree (g h : ℝ) (p : ℝ[X]) (n : ℕ)
    (basis : ∀ i < n, ∀ a, value g h p (monomial i a) = 0) :
    ∀ q : ℝ[X], q.natDegree < n → value g h p q = 0 := by
  intro q hq
  conv_lhs => rw [q.as_sum_range]
  rw [sum_right, Finset.sum_eq_zero]
  intro i hi
  exact basis i ((Finset.mem_range.mp hi).trans_le hq) _

theorem monomial_value (g h u v : ℝ) (i j : ℕ) :
    value g h (monomial i u) (monomial j v) =
      u * v * (((1 - (-1 : ℝ) ^ (i + j + 1)) / (i + j + 1)) / 2 +
        g * (1 + (-1 : ℝ) ^ i * (-1 : ℝ) ^ j) +
        h * (i * j + (i * j) * (-1 : ℝ) ^ (i - 1) * (-1 : ℝ) ^ (j - 1))) := by
  have hfun (x : ℝ) : (monomial i u).eval x * (monomial j v).eval x =
      (u * v) * x ^ (i + j) := by
    simp only [eval_monomial, pow_add]
    ring
  have hint : (∫ x in (-1 : ℝ)..1, (monomial i u).eval x * (monomial j v).eval x) =
      (u * v) * ((1 - (-1 : ℝ) ^ (i+j+1)) / (i+j+1)) := by
    simp only [hfun]
    rw [intervalIntegral.integral_const_mul]
    have hpow := integral_pow (a := (-1 : ℝ)) (b := 1) (n := i+j)
    rw [hpow]
    simp
  rw [value, hint]
  simp only [derivative_monomial, eval_monomial, one_pow, mul_one]
  ring

end SobolevForm







theorem Conjectures.CenterManuscripts.SobolevCubicOrthogonal : (by
  classical
  exact let O := fun (g h : ℝ) (n : ℕ) (p : Polynomial ℝ) => p.Monic ∧ p.natDegree = n ∧ ∀ q : Polynomial ℝ, q.natDegree < n → (∫ x in (-1 : ℝ)..1, p.eval x * q.eval x) / 2 + g * (p.eval 1 * q.eval 1 + p.eval (-1) * q.eval (-1)) + h * ((Polynomial.derivative p).eval 1 * (Polynomial.derivative q).eval 1 + (Polynomial.derivative p).eval (-1) * (Polynomial.derivative q).eval (-1)) = 0; O 0 (1/60) 3 (Polynomial.X^3 - Polynomial.C (9/11) * Polynomial.X)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    exact (Polynomial.degree_C_mul_X_le _).trans_lt (by norm_num)
  · rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_C_mul_X (9/11 : ℝ) (by norm_num)]; decide
  · apply SobolevForm.low_degree
    intro i hi a
    have hp : (X ^ 3 - C (9/11) * X : ℝ[X]) = monomial 3 1 + monomial 1 (-(9/11)) := by
      simp [← C_mul_X_pow_eq_monomial, sub_eq_add_neg]
    rw [hp, SobolevForm.add_left, SobolevForm.monomial_value, SobolevForm.monomial_value]
    interval_cases i <;> norm_num <;> ring
