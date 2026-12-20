import Conjectures.Erdos.P114.M0014
import Mathlib.Analysis.Calculus.Deriv.Polynomial
noncomputable section
open Polynomial
namespace EHP
def sexticDeficit (a₀ a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₀ + a₁ * h + a₂ * h ^ 2 + a₃ * h ^ 3 + a₄ * h ^ 4 - 4 * h ^ 6
def sexticDeficitFirst (a₁ a₂ a₃ a₄ h : ℝ) : ℝ :=
  a₁ + 2 * a₂ * h + 3 * a₃ * h ^ 2 + 4 * a₄ * h ^ 3 - 24 * h ^ 5
def sexticDeficitSecond (a₂ a₃ a₄ h : ℝ) : ℝ :=
  2 * a₂ + 6 * a₃ * h + 12 * a₄ * h ^ 2 - 120 * h ^ 4
theorem sexticDeficit_hasDerivAt (a₀ a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (sexticDeficit a₀ a₁ a₂ a₃ a₄) (sexticDeficitFirst a₁ a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4 - C 4 * X ^ 6
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = sexticDeficit a₀ a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, sexticDeficit]
  rw [he] at H
  have hv : P.derivative.eval h = sexticDeficitFirst a₁ a₂ a₃ a₄ h := by
    simp [P, sexticDeficitFirst, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitFirst_hasDerivAt (a₁ a₂ a₃ a₄ h : ℝ) :
    HasDerivAt (sexticDeficitFirst a₁ a₂ a₃ a₄) (sexticDeficitSecond a₂ a₃ a₄ h) h := by
  let P : ℝ[X] := C a₁ + C (2 * a₂) * X + C (3 * a₃) * X ^ 2 + C (4 * a₄) * X ^ 3 - C 24 * X ^ 5
  have H := P.hasDerivAt h
  have he : (fun x : ℝ => P.eval x) = sexticDeficitFirst a₁ a₂ a₃ a₄ := by
    funext x
    simp [P, sexticDeficitFirst]
  rw [he] at H
  have hv : P.derivative.eval h = sexticDeficitSecond a₂ a₃ a₄ h := by
    simp [P, sexticDeficitSecond, derivative_add, derivative_sub, derivative_mul, derivative_pow]
    ring
  rwa [hv] at H
theorem sexticDeficitSecond_upper_bound (a₂ a₃ a₄ f g r v h : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hlo : v ≤ |h|) (hhi : |h| ≤ r) :
    sexticDeficitSecond a₂ a₃ a₄ h ≤
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) := by
  have hr : 0 ≤ r := (abs_nonneg h).trans hhi
  have hs : h ^ 2 ≤ r ^ 2 := by nlinarith [abs_le.mp hhi]
  have hvs : v ^ 2 ≤ h ^ 2 := by
    have H := mul_self_le_mul_self hv hlo
    simpa only [← sq, sq_abs] using H
  have hv4 : v ^ 4 ≤ h ^ 4 := by nlinarith [sq_nonneg (h ^ 2 - v ^ 2)]
  have h3h : a₃ * h ≤ 4 * g * r := by
    calc
      a₃ * h ≤ |a₃ * h| := le_abs_self _
      _ = |a₃| * |h| := abs_mul _ _
      _ ≤ (4 * g) * r := mul_le_mul h₃ hhi (abs_nonneg _) (by positivity)
  have h4h : a₄ * h ^ 2 ≤ 4 * f * r ^ 2 := by
    calc
      a₄ * h ^ 2 ≤ (4 * f) * h ^ 2 := mul_le_mul_of_nonneg_right h₄ (sq_nonneg _)
      _ ≤ (4 * f) * r ^ 2 := mul_le_mul_of_nonneg_left hs (by positivity)
  apply le_trans _ (le_max_right _ _)
  dsimp [sexticDeficitSecond]
  nlinarith [h₂, h3h, h4h, hv4]
end EHP
