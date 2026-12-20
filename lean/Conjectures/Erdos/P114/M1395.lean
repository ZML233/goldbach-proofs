import Conjectures.Erdos.P114.M0470
noncomputable section
open Polynomial
namespace EHP
theorem affineNormalizedPolynomial_value_ratio (p : ℂ[X]) (a b x y z : ℂ)
    (ha : a ≠ 0) :
    (((affineNormalizedPolynomial p a b).eval z -
      (affineNormalizedPolynomial p a b).eval x) /
      ((affineNormalizedPolynomial p a b).eval y -
      (affineNormalizedPolynomial p a b).eval x)) =
    (p.eval (a * z + b) - p.eval (a * x + b)) /
      (p.eval (a * y + b) - p.eval (a * x + b)) := by
  simp only [affineNormalizedPolynomial_eval, ← mul_sub]
  exact mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero _ ha))
theorem quartic_parameter_equation_cover_full (ν : ℝ)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) (ζ : ℂ)
    (hζ : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (s * ζ = (t : ℂ) + quarticU t ∨ s * ζ = (t : ℂ) - quarticU t ∨
      s * ζ = -(t : ℂ) + Complex.I * (quarticV t : ℂ) ∨
      s * ζ = -(t : ℂ) - Complex.I * (quarticV t : ℂ)) := by
  by_cases hh : ν ≤ 1 / 2
  · obtain ⟨t, ht, _, hchart⟩ := quartic_parameter_equation_cover ν ⟨hν.1, hh⟩ ζ hζ
    exact ⟨1, Or.inl rfl, t, ht, by simpa only [one_mul] using hchart⟩
  · have hother : 1 - ν ∈ Set.Icc (0 : ℝ) (1 / 2) :=
      ⟨by linarith [hν.2], by linarith⟩
    have heq : (-ζ) ^ 4 - 6 * (-ζ) ^ 2 +
        8 * (2 * ((1 - ν : ℝ) : ℂ) - 1) * (-ζ) - 3 = 0 := by
      push_cast
      linear_combination hζ
    obtain ⟨t, ht, _, hchart⟩ := quartic_parameter_equation_cover (1 - ν) hother (-ζ) heq
    exact ⟨-1, Or.inr rfl, t, ht, by simpa only [neg_one_mul] using hchart⟩
theorem quartic_collinear_normalization (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 4)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : u ≠ 0)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ∃ a b ζ k : ℂ, a ≠ 0 ∧ ζ ≠ 0 ∧
      affineNormalizedPolynomial p a b = quarticG ζ + C k ∧
      ∃ ν ∈ Set.Icc (0 : ℝ) 1,
        ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0 := by
  obtain ⟨ζ₁, ζ₂, h₁, h₂, hvalues, hpoints, _, hseg⟩ :=
    collinear_critical_extremes p (by omega) hpair w₀ u hu hline
  let a := (ζ₂ - ζ₁) / 2
  let b := (ζ₁ + ζ₂) / 2
  let q := affineNormalizedPolynomial p a b
  obtain ⟨ha, _, _, ζ, hq⟩ := quartic_normalization_at_two_criticals p hp hn ζ₁ ζ₂ hpoints h₁ h₂
  change q = quarticG ζ + C (q.coeff 0) at hq
  change a ≠ 0 at ha
  have hm : a * (-1) + b = ζ₁ := by dsimp [a, b]; ring
  have hplus : a * 1 + b = ζ₂ := by dsimp [a, b]; ring
  have hdiff : q.eval 1 - q.eval (-1) =
      (a ^ p.natDegree)⁻¹ * (p.eval ζ₂ - p.eval ζ₁) := by
    simp only [q, affineNormalizedPolynomial_eval, hm, hplus, mul_sub]
  have hdiffne : q.eval 1 - q.eval (-1) ≠ 0 := by
    rw [hdiff]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ ha)) (sub_ne_zero.mpr hvalues.symm)
  have hGdiff : q.eval 1 - q.eval (-1) = 16 * ζ / 3 := by
    rw [hq]
    simp only [eval_add, eval_C, add_sub_add_right_eq_sub, quarticG_value_difference]
  have hζ : ζ ≠ 0 := by
    intro hz
    apply hdiffne
    simp only [hGdiff, hz, mul_zero, zero_div]
  have hcrit : IsCriticalPoint q ζ := by
    rw [hq]
    simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using
      (quarticG_critical_points ζ ζ).mpr (Or.inr (Or.inr rfl))
  have hpcrit : IsCriticalPoint p (a * ζ + b) :=
    (affineNormalizedPolynomial_critical p a b ζ ha).mp hcrit
  obtain ⟨ν, hν, hval⟩ := hseg (a * ζ + b) hpcrit
  have hratio : (q.eval ζ - q.eval (-1)) / (q.eval 1 - q.eval (-1)) = (ν : ℂ) := by
    rw [affineNormalizedPolynomial_value_ratio p a b (-1) 1 ζ ha, hm, hplus]
    apply (div_eq_iff (sub_ne_zero.mpr hvalues.symm)).mpr
    rw [hval]
    ring
  have hGratio : ((quarticG ζ).eval ζ - (quarticG ζ).eval (-1)) /
      ((quarticG ζ).eval 1 - (quarticG ζ).eval (-1)) = (ν : ℂ) := by
    rw [hq] at hratio
    simpa only [eval_add, eval_C, add_sub_add_right_eq_sub] using hratio
  rw [quarticG_value_ratio ζ hζ] at hGratio
  exact ⟨a, b, ζ, q.coeff 0, ha, hζ, hq, ν, hν,
    (quartic_ratio_equation ζ ν hζ).mp hGratio⟩
theorem quartic_collinear_chart_cover (p : ℂ[X]) (hp : p.Monic)
    (hn : p.natDegree = 4)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : u ≠ 0)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ∃ a b ζ k s : ℂ, a ≠ 0 ∧ ζ ≠ 0 ∧
      affineNormalizedPolynomial p a b = quarticG ζ + C k ∧
      (s = 1 ∨ s = -1) ∧ ∃ t ∈ Set.Icc (0 : ℝ) 1,
        (s * ζ = (t : ℂ) + quarticU t ∨ s * ζ = (t : ℂ) - quarticU t ∨
        s * ζ = -(t : ℂ) + Complex.I * (quarticV t : ℂ) ∨
        s * ζ = -(t : ℂ) - Complex.I * (quarticV t : ℂ)) := by
  obtain ⟨a, b, ζ, k, ha, hζ, hq, ν, hν, heq⟩ :=
    quartic_collinear_normalization p hp hn hpair w₀ u hu hline
  obtain ⟨s, hs, t, ht, hchart⟩ := quartic_parameter_equation_cover_full ν hν ζ heq
  exact ⟨a, b, ζ, k, s, ha, hζ, hq, hs, t, ht, hchart⟩
end EHP
