import Conjectures.Goldbach.RoughSeparatedLogWindowsHermitianVonMangoldtBound.Coef

noncomputable section
open Finset
open scoped Classical
namespace LWin

theorem coef_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t η X s : ℝ)
    (n : ℕ) (hn : 1 ≤ n) :
    coefX χ t η X n * e (s * (-Real.log n)) =
     χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℂ) *
       (n : ℂ)^(-(((1/2+η : ℝ):ℂ) + (shift t s : ℂ)*Complex.I)) *
       ((1-(n : ℝ)/X : ℝ) : ℂ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsqrt : (Real.sqrt n : ℂ) =
      Complex.exp ((Real.log n * (1/2 : ℝ) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hnR, Complex.ofReal_exp]
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  unfold coefX coeff phase e shift
  rw [hsqrt, Complex.ofReal_exp, div_eq_mul_inv, ← Complex.exp_neg]
  push_cast
  have h :
      Complex.exp ((-(t : ℂ) * (Real.log n : ℂ)) * Complex.I) *
        Complex.exp (-((Real.log n : ℂ) * (1/2))) *
        Complex.exp (-(η : ℂ) * (Real.log n : ℂ)) *
        Complex.exp ((2 * (Real.pi : ℂ) * ((s : ℂ) * -(Real.log n : ℂ))) * Complex.I) =
      Complex.exp ((Real.log n : ℂ) *
        -(1/2 + (η : ℂ) + ((t : ℂ) + 2 * (Real.pi : ℂ) * (s : ℂ)) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [Complex.natCast_log] at h
  rw [← h]
  ring

end LWin
