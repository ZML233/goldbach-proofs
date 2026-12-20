import Conjectures.Erdos.P114.M0438
noncomputable section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
def normalizedTargetDirection (n : ℕ) (a u : ℂ) : ℂ :=
  (a ^ n)⁻¹ * u * ((‖a‖ ^ n : ℝ) : ℂ)
theorem normalizedTargetDirection_norm (n : ℕ) (a u : ℂ) (ha : a ≠ 0) (hu : ‖u‖ = 1) :
    ‖normalizedTargetDirection n a u‖ = 1 := by
  simp [normalizedTargetDirection, norm_inv, norm_pow, hu, Complex.norm_real,
    pow_ne_zero _ (norm_ne_zero_iff.mpr ha)]
theorem affineNormalizedPolynomial_real_inverse (p : ℂ[X]) (a b w₀ u : ℂ) (ha : a ≠ 0) :
    affineRealInverse (affineNormalizedPolynomial p a b) ((a ^ p.natDegree)⁻¹ * w₀)
      (normalizedTargetDirection p.natDegree a u) =
      (fun z : ℂ => a * z + b) ⁻¹' affineRealInverse p w₀ u := by
  have hA : (a ^ p.natDegree)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
  have hr : ‖a‖ ^ p.natDegree ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr ha)
  have hpoint (t : ℝ) : (a ^ p.natDegree)⁻¹ * w₀ +
      normalizedTargetDirection p.natDegree a u * (t : ℂ) =
      (a ^ p.natDegree)⁻¹ * (w₀ + u * ((‖a‖ ^ p.natDegree * t : ℝ) : ℂ)) := by
    simp only [normalizedTargetDirection, Complex.ofReal_mul]
    ring
  ext z
  change (∃ t : ℝ, (a ^ p.natDegree)⁻¹ * w₀ +
      normalizedTargetDirection p.natDegree a u * (t : ℂ) =
        (affineNormalizedPolynomial p a b).eval z) ↔
    ∃ t : ℝ, w₀ + u * (t : ℂ) = p.eval (a * z + b)
  constructor
  · rintro ⟨t, ht⟩
    rw [hpoint, affineNormalizedPolynomial_eval] at ht
    exact ⟨‖a‖ ^ p.natDegree * t, mul_left_cancel₀ hA ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨t / ‖a‖ ^ p.natDegree, ?_⟩
    rw [hpoint, affineNormalizedPolynomial_eval]
    have hcancel : ‖a‖ ^ p.natDegree * (t / ‖a‖ ^ p.natDegree) = t := by field_simp
    rw [hcancel, ht]
theorem affineLineDeficit_normalized (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (a b w₀ u : ℂ) (ha : a ≠ 0) (hu : ‖u‖ = 1) :
    affineLineDeficit (affineNormalizedPolynomial p a b) ((a ^ p.natDegree)⁻¹ * w₀)
      (normalizedTargetDirection p.natDegree a u) = ‖a‖⁻¹ * affineLineDeficit p w₀ u := by
  let q := affineNormalizedPolynomial p a b
  let w₁ := (a ^ p.natDegree)⁻¹ * w₀
  let u₁ := normalizedTargetDirection p.natDegree a u
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a b ha
  have hdeg : q.natDegree = p.natDegree := affineNormalizedPolynomial_natDegree p a b ha
  have hnq : 0 < q.natDegree := by simpa only [hdeg] using hn
  have hu₁ : ‖u₁‖ = 1 := normalizedTargetDirection_norm _ a u ha hu
  have hset : affineRealInverse q w₁ u₁ =
      (fun z : ℂ => a * z + b) ⁻¹' affineRealInverse p w₀ u :=
    affineNormalizedPolynomial_real_inverse p a b w₀ u ha
  have H := affineLineDeficit_crofton q hq hnq w₁ u₁ hu₁
  rw [hdeg, hset, missing_intersections_affine _ _ a b ha,
    ← affineLineDeficit_crofton p hp hn w₀ u hu] at H
  have hnonq := affineLineDeficit_nonneg q hq hnq w₁ u₁ hu₁
  have hnonp := affineLineDeficit_nonneg p hp hn w₀ u hu
  have Hreal := congrArg ENNReal.toReal H
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ ‖a‖⁻¹),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * affineLineDeficit q w₁ u₁),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * affineLineDeficit p w₀ u)] at Hreal
  change affineLineDeficit q w₁ u₁ = ‖a‖⁻¹ * affineLineDeficit p w₀ u
  linarith
end EHP
