import Conjectures.Erdos.P114.M0431
import Conjectures.Erdos.P114.M0421
import Conjectures.Erdos.P114.M0419
noncomputable section
open Polynomial Complex Finset
namespace EHP
def rotatedFirstDerivative (p : ℂ[X]) (u : ℂ) : ℂ[X] :=
  C (((p.natDegree : ℝ)⁻¹ : ℝ) : ℂ) * (p.comp (C u * X)).derivative
theorem rotatedFirstDerivative_coeff (p : ℂ[X]) (u : ℂ) (j : ℕ) :
    (rotatedFirstDerivative p u).coeff j =
      ((j+1:ℕ):ℂ) / (p.natDegree:ℂ) * p.coeff (j+1) * u^(j+1) := by
  simp only [rotatedFirstDerivative, coeff_C_mul, coeff_derivative, comp_C_mul_X_coeff,
    Complex.ofReal_inv, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  ring
theorem rotatedFirstDerivative_natDegree_le (p : ℂ[X]) (u : ℂ) :
    (rotatedFirstDerivative p u).natDegree ≤ p.natDegree-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [rotatedFirstDerivative_coeff, coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < j+1)]
  ring
theorem normalizedSliceDerivative_coeff_hasse (p : ℂ[X]) (u : ℂ) (h : ℝ) (j : ℕ) :
    (normalizedSliceDerivative p u h).coeff j =
      ((hasseDeriv j (rotatedFirstDerivative p u)).eval ((h:ℂ)*I)).im := by
  let v := (h:ℂ)*I
  have hS : realSlice p u h = imaginaryPart ((p.comp (C u*X)).comp (X+C v)) := by
    rw [realSlice, comp_assoc, mul_comp, C_comp, X_comp, mul_add, ← C_mul]
    simp [v, mul_assoc]
  rw [←taylor_coeff, taylor_apply, rotatedFirstDerivative, mul_comp, C_comp,
    ←imaginaryPart_coeff, imaginaryPart_C_ofReal_mul, normalizedSliceDerivative, hS,
    imaginaryPart_derivative, derivative_comp]
  simp [v]
theorem normalizedSliceDerivative_coeff_sum (p : ℂ[X]) (u : ℂ) (h : ℝ) (j M : ℕ)
    (hM : p.natDegree ≤ j+M+1) :
    (normalizedSliceDerivative p u h).coeff j =
      (∑ l ∈ range (M+1), (((l+j).choose j : ℂ) *
        (rotatedFirstDerivative p u).coeff (l+j)) * ((h:ℂ)*I)^l).im := by
  have hdeg := natDegree_hasseDeriv_le (rotatedFirstDerivative p u) j
  have hrot := rotatedFirstDerivative_natDegree_le p u
  rw [normalizedSliceDerivative_coeff_hasse, Polynomial.eval_eq_sum_range' (by omega :
    (hasseDeriv j (rotatedFirstDerivative p u)).natDegree < M+1)]
  simp only [hasseDeriv_coeff]
theorem normalizedSliceDerivative_coeff_error (p : ℂ[X]) (u : ℂ) (h H : ℝ)
    (hh : |h| ≤ H) (j : ℕ) (hj : j < p.natDegree) (B : ℕ → ℝ)
    (hB : ∀ t, j < t → t < p.natDegree → ‖(rotatedFirstDerivative p u).coeff t‖ ≤ B t) :
    |(normalizedSliceDerivative p u h).coeff j - ((rotatedFirstDerivative p u).coeff j).im| ≤
      ∑ l ∈ range (p.natDegree-1-j), ((l+1+j).choose j : ℝ) * B (l+1+j) * H^(l+1) := by
  have hrot := rotatedFirstDerivative_natDegree_le p u
  have harg : ‖(h:ℂ)*I‖ ≤ H := by simpa only [norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs] using hh
  rw [normalizedSliceDerivative_coeff_hasse, ←Complex.sub_im]
  exact (abs_im_le_norm _).trans
    (hasse_eval_tail_bound _ p.natDegree j (by omega) hj H _ harg B hB)
end EHP
