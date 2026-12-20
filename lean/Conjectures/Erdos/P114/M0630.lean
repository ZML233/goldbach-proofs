import Conjectures.Erdos.P114.M0383
import Conjectures.Erdos.P114.M0624
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal BigOperators
namespace EHP
theorem mobiusUniversalBound_nonneg (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ mobiusUniversalBound n := by
  unfold mobiusUniversalBound
  have hg := gamma_negative_inverse_degree n hn
  have hq : Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hg.le (sq_nonneg _)
  nlinarith [Real.pi_pos, mul_nonpos_of_nonneg_of_nonpos Real.two_pi_pos.le hq]
theorem square_coefficients_summable_of_parseval (u : ℕ → ℂ) (L : ℝ≥0∞)
    (hL : L ≠ ⊤)
    (he : L = ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) :
    Summable (fun k => ‖u k‖ ^ 2) ∧
      2 * Real.pi * (∑' k : ℕ, ‖u k‖ ^ 2) = L.toReal := by
  have hsum : (∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)) ≠ ⊤ := by
    rw [← he]
    exact hL
  have hreal (k : ℕ) : (ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2)).toReal =
      2 * Real.pi * ‖u k‖ ^ 2 := ENNReal.toReal_ofReal (by positivity)
  have hs : Summable (fun k : ℕ => 2 * Real.pi * ‖u k‖ ^ 2) := by
    have H := ENNReal.summable_toReal hsum
    simpa only [hreal] using H
  have hs' : Summable (fun k : ℕ => ‖u k‖ ^ 2) := by
    have H := hs.div_const (2 * Real.pi)
    convert! H using 1
    ext k
    field_simp
  have hr := ENNReal.tsum_toReal_eq (f := fun k : ℕ => ENNReal.ofReal (2 * Real.pi * ‖u k‖ ^ 2))
    (fun _ => ENNReal.ofReal_ne_top)
  rw [← he] at hr
  simp only [hreal] at hr
  rw [tsum_mul_left] at hr
  exact ⟨hs', hr.symm⟩
theorem exterior_coefficient_square_sum_bound (p : ℂ[X]) (hp : p.Monic)
    (hn : 2 ≤ p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hH1 : deriv H 0 = 0)
    (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    Summable (fun j : ℕ => ‖iteratedDeriv j H 0 / (j.factorial : ℂ)‖ ^ 2) ∧
      (∑' j : ℕ, ‖iteratedDeriv (j + 2) H 0 / ((j + 2).factorial : ℂ)‖ ^ 2) ≤
        mobiusUniversalBound p.natDegree / (2 * Real.pi) - 1 := by
  let u : ℕ → ℂ := fun j => iteratedDeriv j H 0 / (j.factorial : ℂ)
  have hparseval := exterior_length_parseval p hp (by omega) hcv g hg0 hga hg H hHa hH
  obtain ⟨hs, he⟩ := square_coefficients_summable_of_parseval u (length p)
    (length_lt_top p (by omega)).ne hparseval
  have hu0 : u 0 = 1 := by simp [u, hH0]
  have hu1 : u 1 = 0 := by simp [u, iteratedDeriv_one, hH1]
  have hsplit := hs.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hu0, hu1, norm_one, norm_zero,
    one_pow, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, add_zero] at hsplit
  have Hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (length_le_mobiusUniversalBound p.natDegree hn p hp rfl)
  rw [ENNReal.toReal_ofReal (mobiusUniversalBound_nonneg p.natDegree hn)] at Hbound
  refine ⟨hs, ?_⟩
  change (∑' j : ℕ, ‖u (j + 2)‖ ^ 2) ≤ _
  have htotal : (∑' j : ℕ, ‖u j‖ ^ 2) ≤ mobiusUniversalBound p.natDegree / (2 * Real.pi) := by
    rw [le_div_iff₀ Real.two_pi_pos]
    nlinarith [he]
  linarith
end EHP
