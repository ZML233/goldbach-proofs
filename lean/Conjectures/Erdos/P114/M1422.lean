import Conjectures.Erdos.P114.M1401
import Conjectures.Erdos.P114.M0454
import Conjectures.Erdos.P114.M1414
section
noncomputable section
open Polynomial
namespace EHP
theorem quarticCentered_conjugate (ζ : ℂ) :
    quarticCentered (star ζ) = conjugatePolynomial (quarticCentered ζ) := by
  apply Polynomial.funext
  intro z
  rw [conjugatePolynomial_eval]
  simp only [quarticCentered_expansion, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  simp only [star_add, star_sub, star_mul, star_div₀, star_pow, star_ofNat, star_one,
    star_neg, star_star]
  ring
theorem quarticCentered_neg (ζ : ℂ) :
    quarticCentered (-ζ) = (quarticCentered ζ).comp (C (-1) * X) + C (-16 * ζ / 3) := by
  apply Polynomial.funext
  intro z
  simp only [quarticCentered_expansion, eval_comp, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring
theorem quarticCentered_deficit_conjugate (ζ w₀ : ℂ) :
    affineLineDeficit (quarticCentered (star ζ)) (star w₀) (star ζ / (‖star ζ‖ : ℂ)) =
      affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ)) := by
  rw [quarticCentered_conjugate]
  have hdir : star ζ / (‖star ζ‖ : ℂ) = star (ζ / (‖ζ‖ : ℂ)) := by
    rw [star_div₀, norm_star]
    exact congrArg (fun x : ℂ => star ζ / x) (Complex.conj_ofReal ‖ζ‖).symm
  rw [hdir, affineLineDeficit_conjugate]
theorem quarticCentered_deficit_neg (ζ w₀ : ℂ) (hζ : ζ ≠ 0) :
    affineLineDeficit (quarticCentered (-ζ)) (w₀ - 16 * ζ / 3) (-ζ / (‖-ζ‖ : ℂ)) =
      affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ)) := by
  let p := quarticCentered ζ
  obtain ⟨hm, hd, _⟩ := quarticCentered_normalization ζ
  have he : affineNormalizedPolynomial p (-1) 0 = p.comp (C (-1) * X) := by
    norm_num [affineNormalizedPolynomial, p, hd]
  have hu : ‖ζ / (‖ζ‖ : ℂ)‖ = 1 := by
    have hn : ‖ζ‖ ≠ 0 := norm_ne_zero_iff.mpr hζ
    simp [Complex.norm_real, hn]
  have H := affineLineDeficit_normalized p hm (by change 0 < (quarticCentered ζ).natDegree; rw [hd]; norm_num)
    (-1) 0 w₀ (ζ / (‖ζ‖ : ℂ)) (by norm_num) hu
  have hdn : p.natDegree = 4 := hd
  simp only [he, hdn, normalizedTargetDirection] at H
  norm_num at H
  have hmon := affineNormalizedPolynomial_monic p hm (-1) 0 (by norm_num)
  have hdeg := affineNormalizedPolynomial_natDegree p (-1) 0 (by norm_num)
  rw [he] at hmon hdeg
  rw [quarticCentered_neg, norm_neg, neg_div,
    show w₀ - 16 * ζ / 3 = w₀ + (-16 * ζ / 3) by ring,
    affineLineDeficit_add_C]
  rw [affineLineDeficit_neg_direction _ hmon (by rw [hdeg, hdn]; norm_num) w₀ _ hu]
  simpa only [C_neg, C_1, neg_one_mul, p] using H
end EHP
end
end
section
noncomputable section
namespace EHP
def QuarticNormalizedComparison (ζ : ℂ) : Prop :=
  ∀ w₀ : ℂ, (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) *
    affineLineDeficit (quarticCentered ζ) w₀ (ζ / (‖ζ‖ : ℂ))
theorem QuarticNormalizedComparison.conjugate {ζ : ℂ}
    (h : QuarticNormalizedComparison ζ) : QuarticNormalizedComparison (star ζ) := by
  intro w₀
  have H := h (star w₀)
  have he := quarticCentered_deficit_conjugate ζ (star w₀)
  rw [star_star] at he
  rw [he, norm_star]
  exact H
theorem QuarticNormalizedComparison.neg {ζ : ℂ} (hζ : ζ ≠ 0)
    (h : QuarticNormalizedComparison ζ) : QuarticNormalizedComparison (-ζ) := by
  intro w₀
  have H := h (w₀ + 16 * ζ / 3)
  have he := quarticCentered_deficit_neg ζ (w₀ + 16 * ζ / 3) hζ
  rw [add_sub_cancel_right] at he
  rw [he, norm_neg]
  exact H
theorem quarticComparison_of_three_charts
    (hcharts : ∀ sheet : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      QuarticNormalizedComparison (quarticChartValue ⟨sheet.val, by omega⟩ t))
    (ζ : ℂ) (ν : ℝ) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (heq : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) :
    QuarticNormalizedComparison ζ := by
  have hζ := quartic_parameter_root_ne_zero ν ζ heq
  obtain ⟨s, hs, t, ht, hc⟩ := quartic_parameter_equation_cover_full ν hν ζ heq
  have H : QuarticNormalizedComparison (s * ζ) := by
    rcases hc with hc | hc | hc | hc
    · rw [hc]
      exact hcharts 0 t ht
    · rw [hc]
      exact hcharts 1 t ht
    · rw [hc]
      exact hcharts 2 t ht
    · have Hbase : QuarticNormalizedComparison (quarticChartValue 2 t) := hcharts 2 t ht
      have H := Hbase.conjugate
      rw [← quarticChartValue_conjugate] at H
      simpa only [hc, quarticChartValue] using H
  rcases hs with rfl | rfl
  · simpa only [one_mul] using H
  · have H' : QuarticNormalizedComparison (-ζ) := by simpa only [neg_one_mul] using H
    simpa only [neg_neg] using H'.neg (neg_ne_zero.mpr hζ)
end EHP
end
end
