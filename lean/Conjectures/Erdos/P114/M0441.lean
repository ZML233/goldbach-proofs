import Conjectures.Erdos.P114.M0429
import Conjectures.Erdos.P114.M0066
noncomputable section
open Polynomial
namespace EHP
def cubicPhaseTest (n α β f g θ h : ℝ) : ℝ :=
  g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
  4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3 +
  2 * h * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  h ^ 2 * f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) +
  4 * h ^ 3 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β) +
  4 * h ^ 4 * f * Real.cos (2 * θ) - 4 * h ^ 6
theorem cubicSliceTest_phase_expansion (n α β f g θ h : ℝ) :
    cubicSliceTest
      (Complex.exp (((n * θ + α : ℝ) : ℂ) * Complex.I))
      ((f : ℂ) * Complex.exp ((((n - 2) * θ + α : ℝ) : ℂ) * Complex.I))
      (g * Real.sin ((n - 3) * θ + α + β)) h = cubicPhaseTest n α β f g θ h := by
  let φ₀ := n * θ + α
  let φ₁ := (n - 2) * θ + α
  let E := Complex.exp ((φ₀ : ℂ) * Complex.I)
  let J := (f : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)
  have he : E.re = Real.cos φ₀ := Complex.exp_ofReal_mul_I_re φ₀
  have hi : E.im = Real.sin φ₀ := Complex.exp_ofReal_mul_I_im φ₀
  have hjr : J.re = f * Real.cos φ₁ := by
    simp only [J, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hji : J.im = f * Real.sin φ₁ := by
    simp only [J, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
  have hphase : φ₀ - φ₁ = 2 * θ := by dsimp [φ₀, φ₁]; ring
  have hzre : (E * star J).re = f * Real.cos (2 * θ) := by
    rw [← hphase, Real.cos_sub]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      he, hi, hjr, hji]
    ring
  have hzim : (E * star J).im = f * Real.sin (2 * θ) := by
    rw [← hphase, Real.sin_sub]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      he, hi, hjr, hji]
    ring
  change cubicSliceTest E J (g * Real.sin ((n - 3) * θ + α + β)) h = _
  simp only [cubicSliceTest, he, hi, hji, hzre, hzim, cubicPhaseTest, φ₀, φ₁]
  ring
theorem cubicPhaseTest_as_sextic (n α β f g θ : ℝ) :
    cubicPhaseTest n α β f g θ =
      sexticDeficit
        (g ^ 2 * Real.sin (n * θ + α) ^ 2 * Real.sin ((n - 3) * θ + α + β) ^ 2 +
          4 / 27 * f ^ 3 * Real.sin (n * θ + α) * Real.sin ((n - 2) * θ + α) ^ 3)
        (2 * f * g * Real.sin (2 * θ) * Real.sin (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2))
        (4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β))
        (4 * f * Real.cos (2 * θ)) := by
  funext h
  dsimp [cubicPhaseTest, sexticDeficit]
  ring
theorem cubicPhase_height_coeff_bounds (n α β f g θ : ℝ) (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f ^ 2 * (Real.sin (2 * θ) ^ 2 - 4 / 3 * Real.sin ((n - 2) * θ + α) ^ 2) ≤ f ^ 2 ∧
    |4 * g * Real.cos (n * θ + α) * Real.sin ((n - 3) * θ + α + β)| ≤ 4 * g ∧
    4 * f * Real.cos (2 * θ) ≤ 4 * f := by
  constructor
  · have hs : Real.sin (2 * θ) ^ 2 ≤ 1 := by
      nlinarith [Real.sin_sq_add_cos_sq (2 * θ), sq_nonneg (Real.cos (2 * θ))]
    calc
      _ ≤ f ^ 2 * 1 := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_nonneg (Real.sin ((n - 2) * θ + α))]) (sq_nonneg f)
      _ = _ := mul_one _
  constructor
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * g)]
    calc
      4 * g * |Real.cos (n * θ + α)| * |Real.sin ((n - 3) * θ + α + β)| ≤
          (4 * g * 1) * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
            (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
      _ = 4 * g := by ring
  · simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one (2 * θ))
      (show 0 ≤ 4 * f by positivity)
end EHP
