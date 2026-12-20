import Conjectures.Erdos.P114.M0123
import Conjectures.Erdos.P114.M0400
noncomputable section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem deformationQuotient_natDegree (p : ℂ[X]) (hn : 0 < p.natDegree) :
    (deformationQuotient p).natDegree = p.natDegree + 1 := by
  have hpd : p.derivative ≠ 0 := derivative_ne_zero.mpr hn.ne'
  have hl : p.derivative.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpd
  rw [deformationQuotient, div_def, natDegree_C_mul (inv_ne_zero hl),
    natDegree_divByMonic _ (monic_mul_leadingCoeff_inv hpd),
    natDegree_mul_C (inv_ne_zero hl), natDegree_pow, natDegree_derivative]
  omega
theorem deformationQuotient_leadingCoeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    (deformationQuotient p).leadingCoeff = (p.natDegree : ℂ)⁻¹ := by
  have hd : p.derivative.degree ≤ (p ^ 2).degree := by
    apply (degree_lt_degree ?_).le
    rw [natDegree_derivative, natDegree_pow]
    omega
  rw [deformationQuotient, leadingCoeff_div hd, leadingCoeff_pow, hp.leadingCoeff,
    leadingCoeff_derivative, hp.leadingCoeff, one_pow, one_mul, one_div]
theorem deformation_first_coefficient_leadingCoeff (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) :
    (C (1 / 2 : ℂ) * (deformationQuotient p).derivative).leadingCoeff =
      ((p.natDegree : ℂ) + 1) / (2 * p.natDegree) := by
  rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_derivative,
    deformationQuotient_leadingCoeff p hp hn, deformationQuotient_natDegree p hn]
  push_cast
  ring
theorem deformation_first_coefficient_energy (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ENNReal.ofReal (2 * Real.pi * (((p.natDegree : ℝ) + 1) / (2 * p.natDegree)) ^ 2) ≤
      ∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖(deformationQuotient p).derivative.eval z / 2‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  have H := weighted_lemniscate_length_ge_leadingCoeff p
    (C (1 / 2 : ℂ) * (deformationQuotient p).derivative) hp hn hcv
  rw [deformation_first_coefficient_leadingCoeff p hp hn] at H
  have hnorm : ‖((p.natDegree : ℂ) + 1) / (2 * p.natDegree)‖ =
      ((p.natDegree : ℝ) + 1) / (2 * p.natDegree) := by
    rw [show (p.natDegree : ℂ) + 1 = ((p.natDegree + 1 : ℕ) : ℂ) by push_cast; rfl,
      norm_div, norm_mul, Complex.norm_natCast, Complex.norm_two, Complex.norm_natCast]
    push_cast
    rfl
  simpa only [hnorm, eval_mul, eval_C, one_div, mul_comm (2 : ℂ)⁻¹, ← div_eq_mul_inv] using H
end EHP
