import Conjectures.Erdos.P114.M0659
import Conjectures.Erdos.P114.M0137
noncomputable section
open Polynomial Complex Set Metric
open scoped Topology ENNReal
namespace EHP
theorem affineNormalizedPolynomial_centered_zero (p : ℂ[X]) (hc : IsCentered p)
    (a : ℂ) (ha : a≠0) : IsCentered (affineNormalizedPolynomial p a 0) := by
  unfold IsCentered at hc ⊢
  rw [affineNormalizedPolynomial_natDegree p a 0 ha]
  simp only [affineNormalizedPolynomial, map_zero, add_zero, coeff_C_mul,
    comp_C_mul_X_coeff, hc, zero_mul, mul_zero]
theorem affineNormalizedPolynomial_unit_length (p : ℂ[X]) (a : ℂ) (ha : ‖a‖=1) :
    length (affineNormalizedPolynomial p a 0)=length p := by
  unfold affineNormalizedPolynomial
  rw [length_mul_unit _ (by simp only [norm_inv, norm_pow, ha, one_pow, inv_one])]
  exact length_comp_affine p ha 0
theorem shortArcNormalizedPolynomial_inverse (p : ℂ[X]) (σ : ℂ) (hσ : σ≠0) :
    shortArcNormalizedPolynomial (affineNormalizedPolynomial (p-1) σ 0) σ = p := by
  apply Polynomial.funext
  intro z
  rw [shortArcNormalizedPolynomial_eval, affineNormalizedPolynomial_natDegree _ _ _ hσ,
    affineNormalizedPolynomial_eval]
  simp only [eval_sub, eval_one, add_zero]
  rw [show σ*(σ⁻¹*z)=z by rw [← mul_assoc, mul_inv_cancel₀ hσ, one_mul]]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hσ), one_mul, sub_add_cancel]
theorem criticalValues_shortArc_inverse (p : ℂ[X]) (σ : ℂ) (hσ : σ≠0) :
    criticalValues (affineNormalizedPolynomial (p-1) σ 0) =
      (fun v => (σ^p.natDegree)⁻¹*(v-1)) '' criticalValues p := by
  have hsub : p-1=p+C (-1) := by rw [map_neg,map_one,sub_eq_add_neg]
  rw [criticalValues_affineNormalizedPolynomial _ _ _ hσ, hsub,
    natDegree_add_C, criticalValues_add_C, image_image]
  simp only [← sub_eq_add_neg]
end EHP
