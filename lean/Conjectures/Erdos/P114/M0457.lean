import Conjectures.Erdos.P114.M0442
import Mathlib.Data.Nat.Choose.Basic
noncomputable section
open Polynomial MeasureTheory
open scoped Topology ENNReal NNReal
namespace EHP
theorem cubic_derivative_factorials (n : ℕ) (hn : 3 ≤ n) :
    3 * n.descFactorial (n - 3) = n.choose 2 * (n - 2).descFactorial (n - 3) ∧
    n.descFactorial (n - 3) = n.choose 3 * (n - 3).descFactorial (n - 3) := by
  have hL := Nat.factorial_mul_descFactorial (show n - 3 ≤ n by omega)
  have hd₂ := Nat.factorial_mul_descFactorial (show n - 3 ≤ n - 2 by omega)
  have hk : n - (n - 3) = 3 := by omega
  have hk₂ : n - 2 - (n - 3) = 1 := by omega
  rw [hk] at hL
  rw [hk₂] at hd₂
  norm_num at hL hd₂
  have hchoose₂ := Nat.choose_mul_factorial_mul_factorial (show 2 ≤ n by omega)
  have hchoose₃ := Nat.choose_mul_factorial_mul_factorial hn
  rw [← hd₂] at hchoose₂
  norm_num at hchoose₂ hchoose₃
  constructor
  · nlinarith
  · rw [Nat.descFactorial_self]
    nlinarith
theorem centered_cubic_derivative_choose (p : ℂ[X]) (hp : p.Monic)
    (hn : 3 ≤ p.natDegree) (hc : IsCentered p) :
    derivative^[p.natDegree - 3] p =
      C (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
        (X ^ 3 + C (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)) * X +
          C (p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ))) := by
  have H := cubic_derivative_factorials p.natDegree hn
  have htwo : (p.natDegree.choose 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hthree : (p.natDegree.choose 3 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hn).ne'
  have hA : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
      (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)) =
      ((p.natDegree - 2).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 2) := by
    have hrel : (3 : ℂ) * p.natDegree.descFactorial (p.natDegree - 3) =
        (p.natDegree.choose 2 : ℂ) * (p.natDegree - 2).descFactorial (p.natDegree - 3) := by
      exact_mod_cast H.1
    calc
      ((p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
        (3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ))) =
        ((3 : ℂ) * p.natDegree.descFactorial (p.natDegree - 3) * p.coeff (p.natDegree - 2)) /
          (p.natDegree.choose 2 : ℂ) := by ring
      _ = _ := by rw [hrel]; field_simp
  have hB : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) *
      (p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)) =
      ((p.natDegree - 3).descFactorial (p.natDegree - 3) : ℂ) * p.coeff (p.natDegree - 3) := by
    have hrel : (p.natDegree.descFactorial (p.natDegree - 3) : ℂ) =
        (p.natDegree.choose 3 : ℂ) * (p.natDegree - 3).descFactorial (p.natDegree - 3) := by
      exact_mod_cast H.2
    rw [hrel]
    field_simp
  rw [centered_cubic_derivative_coefficients p hp hn hc]
  simp only [Cubic.toPoly, C_0, zero_mul, add_zero]
  rw [mul_add, mul_add, ← mul_assoc (C (p.natDegree.descFactorial (p.natDegree - 3) : ℂ)),
    ← C_mul, ← C_mul, hA, hB]
def cubicLineTest (p : ℂ[X]) (u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  cubicSliceTest (u⁻¹ * v ^ p.natDegree) (u⁻¹ * A * v ^ (p.natDegree - 2))
    (u⁻¹ * B * v ^ (p.natDegree - 3)).im h
theorem cubic_line_area_bound (p : ℂ[X]) (hp : p.Monic) (hn : 4 ≤ p.natDegree)
    (hc : IsCentered p) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicLineTest p u θ h then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  classical
  let L : ℝ := p.natDegree.descFactorial (p.natDegree - 3)
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  have hL : L ≠ 0 := by
    dsimp [L]
    exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hder : derivative^[p.natDegree - 3] p = C (L : ℂ) * (X ^ 3 + C A * X + C B) := by
    simpa only [L, A, B, Complex.ofReal_natCast] using
      centered_cubic_derivative_choose p hp (by omega) hc
  have HE (v : ℂ) : v ^ (p.natDegree - 3) * u⁻¹ * v ^ 3 = u⁻¹ * v ^ p.natDegree := by
    rw [show p.natDegree = (p.natDegree - 3) + 3 from by omega]
    simp only [Nat.add_sub_cancel, pow_add]
    ring
  have HJ (v : ℂ) : v ^ (p.natDegree - 3) * (u⁻¹ * A) * v = u⁻¹ * A * v ^ (p.natDegree - 2) := by
    rw [show p.natDegree - 2 = (p.natDegree - 3) + 1 from by omega, pow_succ]
    ring
  have HB (v : ℂ) : v ^ (p.natDegree - 3) * (u⁻¹ * B) = u⁻¹ * B * v ^ (p.natDegree - 3) := by ring
  have H := affineLineDeficit_ge_expanded_cubic_area p hp hn w₀ u hu L A B hL hder
  convert H using 1
  apply lintegral_congr
  intro θ
  apply lintegral_congr
  intro h
  simp only [HE, HJ, HB, cubicLineTest, A, B]
  rfl
end EHP
