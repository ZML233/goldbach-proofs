import Conjectures.Erdos.P114.M0305
import Conjectures.Erdos.P114.M0299
noncomputable section
open Polynomial Filter
open scoped Topology
namespace EHP
theorem continuous_polynomial_power_coeff {E : Type*} [TopologicalSpace E]
    (P : E → ℂ[X]) (hc : ∀ j, Continuous (fun x => (P x).coeff j))
    (k j : ℕ) : Continuous (fun x => ((P x) ^ k).coeff j) := by
  induction k generalizing j with
  | zero => simp only [pow_zero]; exact continuous_const
  | succ k ih =>
    simp only [pow_succ, coeff_mul]
    exact continuous_finsetSum _ (fun a _ => (ih a.1).mul (hc a.2))
theorem continuous_realSlice_coeff (p : ℂ[X]) (j : ℕ) :
    Continuous (fun t : ℝ × ℝ =>
      (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2).coeff j) := by
  let q : ℝ × ℝ → ℂ[X] := fun t =>
    C (Complex.exp ((t.1 : ℂ) * Complex.I)) * X +
      C (Complex.exp ((t.1 : ℂ) * Complex.I) * (t.2 : ℂ) * Complex.I)
  have hq (i : ℕ) : Continuous (fun t => (q t).coeff i) := by
    dsimp only [q]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
    split_ifs <;> fun_prop
  have hcomp : Continuous (fun t => (p.comp (q t)).coeff j) := by
    simp_rw [coeff_comp_eq_sum_of_degree_le p _ p.natDegree j le_rfl]
    exact continuous_finsetSum _ (fun i _ => continuous_const.mul
      (continuous_polynomial_power_coeff q hq i j))
  exact Complex.continuous_im.comp hcomp
theorem continuous_realSlice_derivative_coeff (p : ℂ[X]) (m j : ℕ) :
    Continuous (fun t : ℝ × ℝ =>
      (derivative^[m] (realSlice p (Complex.exp ((t.1 : ℂ) * Complex.I)) t.2)).coeff j) := by
  simp only [coeff_iterate_derivative, nsmul_eq_mul]
  exact continuous_const.mul (continuous_realSlice_coeff p (j + m))
@[simp] theorem realSlice_zero_coeff (p : ℂ[X]) (u : ℂ) (j : ℕ) :
    (realSlice p u 0).coeff j = (p.coeff j * u ^ j).im := by
  simp only [realSlice, Complex.ofReal_zero, mul_zero, zero_mul, map_zero, add_zero, imaginaryPart_coeff, comp_C_mul_X_coeff]
end EHP
