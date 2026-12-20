import Conjectures.Erdos.P114.M0457
import Conjectures.Erdos.P114.M0441
import Conjectures.Erdos.P114.M0428
noncomputable section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def cubicCoordinateTest (n : ℕ) (A B u : ℂ) (θ h : ℝ) : ℝ :=
  let v := Complex.exp ((θ : ℂ) * Complex.I)
  cubicSliceTest (u⁻¹ * v ^ n) (u⁻¹ * A * v ^ (n - 2))
    (u⁻¹ * B * v ^ (n - 3)).im h
theorem cubicSliceTest_neg_c (E J : ℂ) (c h : ℝ) :
    cubicSliceTest E J (-c) h = cubicSliceTest E J c (-h) := by
  unfold cubicSliceTest
  ring
theorem cubicSliceTest_neg_EJ (E J : ℂ) (c h : ℝ) :
    cubicSliceTest (-E) (-J) c h = cubicSliceTest E J c (-h) := by
  simp only [cubicSliceTest, star_neg, neg_mul_neg, Complex.neg_re, Complex.neg_im]
  ring
theorem cubicCoordinateTest_add_pi (n : ℕ) (hn : 3 ≤ n) (A B u : ℂ) (θ h : ℝ) :
    cubicCoordinateTest n A B u (θ + Real.pi) h =
      cubicCoordinateTest n A B u θ (-h) := by
  have hexp : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) =
      -Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    simp
  have hn₃ : n = (n - 3) + 3 := by omega
  have hn₂ : n - 2 = (n - 3) + 1 := by omega
  have hpow₃ : (-1 : ℂ) ^ n = -((-1 : ℂ) ^ (n - 3)) := by
    conv_lhs => rw [hn₃, pow_add]
    norm_num
  have hpow₂ : (-1 : ℂ) ^ (n - 2) = -((-1 : ℂ) ^ (n - 3)) := by
    rw [hn₂, pow_succ]
    simp
  rcases neg_one_pow_eq_or ℂ (n - 3) with hs | hs
  · simpa only [cubicCoordinateTest, hexp, neg_pow, hpow₃, hpow₂, hs,
      neg_one_mul, one_mul, mul_neg, Complex.neg_im] using
        cubicSliceTest_neg_EJ (u⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) ^ n)
          (u⁻¹ * A * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - 2))
          (u⁻¹ * B * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - 3)).im h
  · simpa only [cubicCoordinateTest, hexp, neg_pow, hpow₃, hpow₂, hs,
      neg_neg, neg_one_mul, one_mul, mul_neg, Complex.neg_im] using
        cubicSliceTest_neg_c (u⁻¹ * Complex.exp ((θ : ℂ) * Complex.I) ^ n)
          (u⁻¹ * A * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - 2))
          (u⁻¹ * B * Complex.exp ((θ : ℂ) * Complex.I) ^ (n - 3)).im h
theorem cubicCoordinate_area_periodic (n : ℕ) (hn : 3 ≤ n) (A B u : ℂ) :
    Function.Periodic (fun θ : ℝ => ∫⁻ h : ℝ,
      if 0 < cubicCoordinateTest n A B u θ h then (1 : ℝ≥0∞) else 0) Real.pi := by
  intro θ
  simp only [cubicCoordinateTest_add_pi n hn]
  exact lintegral_neg_eq_self (μ := volume)
    (fun h : ℝ => if 0 < cubicCoordinateTest n A B u θ h then (1 : ℝ≥0∞) else 0)
theorem polar_rotated_coefficient (k : ℕ) (z u : ℂ) (hu : ‖u‖ = 1) (θ a : ℝ) :
    u⁻¹ * z * Complex.exp ((((θ + a : ℝ) : ℂ)) * Complex.I) ^ k =
      (‖z‖ : ℂ) * Complex.exp
        ((((k : ℝ) * θ + (k : ℝ) * a + z.arg - u.arg : ℝ) : ℂ) * Complex.I) := by
  have hu' : u = Complex.exp ((u.arg : ℂ) * Complex.I) := by
    simpa only [hu, Complex.ofReal_one, one_mul] using (Complex.norm_mul_exp_arg_mul_I u).symm
  conv_lhs => rw [hu', ← Complex.norm_mul_exp_arg_mul_I z]
  rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
  rw [show Complex.exp (-((u.arg : ℂ) * Complex.I)) *
      ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) =
      (‖z‖ : ℂ) * (Complex.exp (-((u.arg : ℂ) * Complex.I)) *
        Complex.exp ((z.arg : ℂ) * Complex.I)) from by ring]
  rw [mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  push_cast
  ring
theorem cubicCoordinate_phase (n : ℕ) (hn : 3 ≤ n) (A B u : ℂ)
    (hu : ‖u‖ = 1) (θ h : ℝ) :
    cubicCoordinateTest n A B u (θ + A.arg / 2) h =
      cubicPhaseTest n ((n : ℝ) * (A.arg / 2) - u.arg)
        (B.arg - 3 * (A.arg / 2)) ‖A‖ ‖B‖ θ h := by
  let a := A.arg / 2
  let α := (n : ℝ) * a - u.arg
  let β := B.arg - 3 * a
  have hnat₂ : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hnat₃ : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub hn]; norm_num
  have hE := polar_rotated_coefficient n 1 u hu θ a
  have hJ := polar_rotated_coefficient (n - 2) A u hu θ a
  have hB := polar_rotated_coefficient (n - 3) B u hu θ a
  simp only [mul_one, norm_one, Complex.ofReal_one, one_mul, Complex.arg_one, add_zero] at hE
  rw [hnat₂] at hJ
  rw [hnat₃] at hB
  have he : (n : ℝ) * θ + n * a - u.arg = n * θ + α := by dsimp [α]; ring
  have hj : ((n : ℝ) - 2) * θ + (n - 2) * a + A.arg - u.arg = (n - 2) * θ + α := by
    dsimp [a, α]; ring
  have hb : ((n : ℝ) - 3) * θ + (n - 3) * a + B.arg - u.arg = (n - 3) * θ + α + β := by
    dsimp [α, β]; ring
  rw [he] at hE
  rw [hj] at hJ
  rw [hb] at hB
  change cubicSliceTest _ _ _ h = cubicPhaseTest n α β ‖A‖ ‖B‖ θ h
  rw [hE, hJ, hB]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  exact cubicSliceTest_phase_expansion n α β ‖A‖ ‖B‖ θ h
theorem cubic_phase_area_bound (p : ℂ[X]) (hp : p.Monic) (hn : 4 ≤ p.natDegree)
    (hc : IsCentered p) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
    let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
    (∫⁻ θ in Set.Icc (0 : ℝ) Real.pi, ∫⁻ h : ℝ,
      if 0 < cubicPhaseTest p.natDegree ((p.natDegree : ℝ) * (A.arg / 2) - u.arg)
        (B.arg - 3 * (A.arg / 2)) ‖A‖ ‖B‖ θ h then (1 : ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (affineLineDeficit p w₀ u) := by
  classical
  dsimp only
  let A := 3 * p.coeff (p.natDegree - 2) / (p.natDegree.choose 2 : ℂ)
  let B := p.coeff (p.natDegree - 3) / (p.natDegree.choose 3 : ℂ)
  have H := periodic_lintegral_comp_add
    (fun θ : ℝ => ∫⁻ h : ℝ,
      if 0 < cubicCoordinateTest p.natDegree A B u θ h then (1 : ℝ≥0∞) else 0)
    Real.pi Real.pi_pos (cubicCoordinate_area_periodic _ (by omega) A B u) (A.arg / 2)
  simp only [cubicCoordinate_phase p.natDegree (by omega) A B u hu] at H
  rw [H]
  exact cubic_line_area_bound p hp hn hc w₀ u hu
end EHP
