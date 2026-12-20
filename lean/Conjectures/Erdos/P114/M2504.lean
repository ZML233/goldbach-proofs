import Conjectures.Erdos.P114.M1401
import Conjectures.Erdos.P114.M0137
import Conjectures.Erdos.P114.M1422
import Conjectures.Erdos.P114.M2397
import Conjectures.Erdos.P114.M2475
import Conjectures.Erdos.P114.M2500
section
noncomputable section
open Polynomial
namespace EHP
theorem quarticG_natDegree (ζ : ℂ) : (quarticG ζ).natDegree = 4 := by
  have H := (quarticCentered_normalization ζ).2.1
  simpa only [quarticCentered, natDegree_sub_C, natDegree_comp_translate] using H
theorem quarticG_critical_diameter (ζ : ℂ) (ν : ℝ)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (heq : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) :
    Metric.diam (criticalValues (quarticG ζ)) = 16 * ‖ζ‖ / 3 := by
  have hζ := quartic_parameter_root_ne_zero ν ζ heq
  have hd : (quarticG ζ).eval 1 - (quarticG ζ).eval (-1) ≠ 0 := by
    rw [quarticG_value_difference]
    exact div_ne_zero (mul_ne_zero (by norm_num) hζ) (by norm_num)
  have hr : ((quarticG ζ).eval ζ - (quarticG ζ).eval (-1)) /
      ((quarticG ζ).eval 1 - (quarticG ζ).eval (-1)) = (ν : ℂ) := by
    rw [quarticG_value_ratio ζ hζ]
    exact (quartic_ratio_equation ζ ν hζ).mpr heq
  have hv := (div_eq_iff hd).mp hr
  have h₀ : (quarticG ζ).eval (-1) ∈ criticalValues (quarticG ζ) :=
    ⟨-1, (quarticG_critical_points ζ (-1)).mpr (Or.inl rfl), rfl⟩
  have h₁ : (quarticG ζ).eval 1 ∈ criticalValues (quarticG ζ) :=
    ⟨1, (quarticG_critical_points ζ 1).mpr (Or.inr (Or.inl rfl)), rfl⟩
  have H := diameter_eq_of_segment_bounds (criticalValues (quarticG ζ))
    (criticalValues_finite _ (by rw [quarticG_natDegree]; norm_num)) _ _ h₀ h₁
    (by
      rintro v ⟨z, hz, rfl⟩
      rcases (quarticG_critical_points ζ z).mp hz with rfl | rfl | rfl
      · exact ⟨0, by norm_num, by simp⟩
      · exact ⟨1, by norm_num, by simp⟩
      · exact ⟨ν, hν, by linear_combination hv⟩)
  rw [H, dist_comm, dist_eq_norm, quarticG_value_difference, norm_div, norm_mul]
  norm_num
theorem quartic_normal_form_diameter (p : ℂ[X]) (a b ζ k : ℂ) (ha : a ≠ 0)
    (hn : p.natDegree = 4)
    (hq : affineNormalizedPolynomial p a b = quarticG ζ + C k)
    (ν : ℝ) (hν : ν ∈ Set.Icc (0 : ℝ) 1)
    (heq : ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0) :
    Metric.diam (criticalValues p) = ‖a‖ ^ 4 * (16 * ‖ζ‖ / 3) := by
  have H := criticalValues_diam_affineNormalizedPolynomial p a b ha
  rw [hq, criticalValues_diam_add_C, quarticG_critical_diameter ζ ν hν heq, hn] at H
  have hpow : ‖a‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr ha)
  calc
    Metric.diam (criticalValues p) = ‖a‖ ^ 4 * ((‖a‖ ^ 4)⁻¹ * Metric.diam (criticalValues p)) :=
      (mul_inv_cancel_left₀ hpow _).symm
    _ = _ := by rw [← H]
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
theorem normalized_direction_of_real_multiple (ζ u : ℂ) (hζ : ζ ≠ 0) (hu : ‖u‖ = 1)
    (t : ℝ) (he : ζ = u * (t : ℂ)) :
    ζ / (‖ζ‖ : ℂ) = u ∨ ζ / (‖ζ‖ : ℂ) = -u := by
  have ht : t ≠ 0 := by
    intro h
    apply hζ
    simp only [he, h, Complex.ofReal_zero, mul_zero]
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have hnorm : ‖ζ‖ = |t| := by
    rw [he, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, he]
  by_cases hpos : 0 ≤ t
  · left
    rw [abs_of_nonneg hpos]
    exact mul_div_cancel_right₀ _ htc
  · right
    rw [abs_of_neg (lt_of_not_ge hpos), Complex.ofReal_neg]
    field_simp
theorem criticalValues_normalized_line (p : ℂ[X]) (a b w₀ u : ℂ) (ha : a ≠ 0)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    criticalValues (affineNormalizedPolynomial p a b) ⊆
      Set.range (fun t : ℝ => (a ^ p.natDegree)⁻¹ * w₀ +
        normalizedTargetDirection p.natDegree a u * (t : ℂ)) := by
  rintro w ⟨ζ, hζ, rfl⟩
  have hpζ := (affineNormalizedPolynomial_critical p a b ζ ha).mp hζ
  have hz : ζ ∈ (fun z : ℂ => a * z + b) ⁻¹' affineRealInverse p w₀ u :=
    hline ⟨a * ζ + b, hpζ, rfl⟩
  rw [← affineNormalizedPolynomial_real_inverse p a b w₀ u ha] at hz
  exact hz
theorem quartic_normal_form_direction (q : ℂ[X]) (ζ k w₀ u : ℂ) (hζ : ζ ≠ 0)
    (hu : ‖u‖ = 1) (hq : q = quarticG ζ + C k)
    (hline : criticalValues q ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ζ / (‖ζ‖ : ℂ) = u ∨ ζ / (‖ζ‖ : ℂ) = -u := by
  have h₀ : IsCriticalPoint q (-1) := by
    rw [hq]
    simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using
      (quarticG_critical_points ζ (-1)).mpr (Or.inl rfl)
  have h₁ : IsCriticalPoint q 1 := by
    rw [hq]
    simpa only [IsCriticalPoint, derivative_add, derivative_C, add_zero] using
      (quarticG_critical_points ζ 1).mpr (Or.inr (Or.inl rfl))
  obtain ⟨t₀, he₀⟩ := hline ⟨-1, h₀, rfl⟩
  obtain ⟨t₁, he₁⟩ := hline ⟨1, h₁, rfl⟩
  have hd : q.eval 1 - q.eval (-1) = 16 * ζ / 3 := by
    rw [hq]
    simp only [eval_add, eval_C, add_sub_add_right_eq_sub, quarticG_value_difference]
  have he : ζ = u * (((3 / 16 : ℝ) * (t₁ - t₀) : ℝ) : ℂ) := by
    push_cast
    linear_combination -(3 / 16 : ℂ) * (he₁ - he₀ + hd)
  exact normalized_direction_of_real_multiple ζ u hζ hu _ he
theorem quarticCentered_from_normal_form (q : ℂ[X]) (ζ k : ℂ)
    (hq : q = quarticG ζ + C k) :
    quarticCentered ζ = q.comp (X + C (ζ / 3)) + C (-((quarticG ζ).eval (-1) + k)) := by
  rw [hq]
  simp only [add_comp, C_comp, quarticCentered]
  simp only [map_neg, map_add]
  ring
theorem quarticCentered_deficit_from_normal_form (q : ℂ[X]) (ζ k w₀ u : ℂ)
    (hq : q = quarticG ζ + C k) :
    affineLineDeficit (quarticCentered ζ) (w₀ - ((quarticG ζ).eval (-1) + k)) u =
      affineLineDeficit q w₀ u := by
  rw [quarticCentered_from_normal_form q ζ k hq, sub_eq_add_neg,
    affineLineDeficit_add_C, affineLineDeficit_comp_translate]
theorem quartic_normal_form_deficit_bound (q : ℂ[X]) (ζ k w₀ u : ℂ)
    (hq : q = quarticG ζ + C k) (hζ : ζ ≠ 0) (hu : ‖u‖ = 1)
    (hline : criticalValues q ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ)))
    (H : QuarticNormalizedComparison ζ) :
    (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * ‖ζ‖))) * affineLineDeficit q w₀ u := by
  have H' := H (w₀ - ((quarticG ζ).eval (-1) + k))
  have he := quartic_normal_form_direction q ζ k w₀ u hζ hu hq hline
  rcases he with he | he
  · rw [he, quarticCentered_deficit_from_normal_form q ζ k w₀ u hq] at H'
    exact H'
  · obtain ⟨hm, hd, _⟩ := quarticCentered_normalization ζ
    rw [he, affineLineDeficit_neg_direction _ hm (by rw [hd]; norm_num) _ u hu,
      quarticCentered_deficit_from_normal_form q ζ k w₀ u hq] at H'
    exact H'
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
theorem quartic_scale_inequality (r s L : ℝ) (hr : 0 < r) (hs : 0 < s)
    (H : (29 / 20 : ℝ) < Real.sqrt (Real.sqrt (3 / (8 * s))) * (r⁻¹ * L)) :
    (29 / 20 : ℝ) * Real.sqrt (Real.sqrt (r ^ 4 * (16 * s / 3) / 2)) < L := by
  let v := Real.sqrt (Real.sqrt (8 * s / 3))
  have hv : 0 < v := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hgamma : Real.sqrt (Real.sqrt (3 / (8 * s))) = v⁻¹ := by
    rw [show 3 / (8 * s) = (8 * s / 3)⁻¹ by field_simp]
    rw [Real.sqrt_inv, Real.sqrt_inv]
  have hroot : Real.sqrt (Real.sqrt (r ^ 4 * (16 * s / 3) / 2)) = r * v := by
    have he : r ^ 4 * (16 * s / 3) / 2 = (r ^ 2) ^ 2 * (8 * s / 3) := by ring
    rw [he, Real.sqrt_mul (sq_nonneg (r ^ 2)), Real.sqrt_sq (sq_nonneg r),
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hdiv : (29 / 20 : ℝ) < L / (r * v) := by
    rw [hgamma] at H
    convert H using 1; field_simp
  rw [hroot]
  exact (lt_div_iff₀ (mul_pos hr hv)).mp hdiv
theorem quartic_line_comparison_of_normalized
    (hall : ∀ ζ : ℂ, ∀ ν ∈ Set.Icc (0 : ℝ) 1,
      ζ ^ 4 - 6 * ζ ^ 2 + 8 * (2 * (ν : ℂ) - 1) * ζ - 3 = 0 →
        QuarticNormalizedComparison ζ)
    (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    (29 / 20 : ℝ) * Real.sqrt (Real.sqrt (Metric.diam (criticalValues p) / 2)) <
      affineLineDeficit p w₀ u := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  obtain ⟨a, b, ζ, k, ha, hζ, hq, ν, hν, heq⟩ :=
    quartic_collinear_normalization p hp hn hpair w₀ u hu0 hline
  have H := quartic_normal_form_deficit_bound (affineNormalizedPolynomial p a b) ζ k
    ((a ^ p.natDegree)⁻¹ * w₀) (normalizedTargetDirection p.natDegree a u) hq hζ
    (normalizedTargetDirection_norm _ a u ha hu)
    (criticalValues_normalized_line p a b w₀ u ha hline) (hall ζ ν hν heq)
  rw [affineLineDeficit_normalized p hp (by rw [hn]; norm_num) a b w₀ u ha hu] at H
  have hd := quartic_normal_form_diameter p a b ζ k ha hn hq ν hν heq
  rw [hd]
  exact quartic_scale_inequality ‖a‖ ‖ζ‖ (affineLineDeficit p w₀ u)
    (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hζ) H
theorem quartic_line_comparison_of_charts
    (hcharts : ∀ sheet : Fin 3, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      QuarticNormalizedComparison (quarticChartValue ⟨sheet.val, by omega⟩ t))
    (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    (29 / 20 : ℝ) * Real.sqrt (Real.sqrt (Metric.diam (criticalValues p) / 2)) <
      affineLineDeficit p w₀ u :=
  quartic_line_comparison_of_normalized (quarticComparison_of_three_charts hcharts)
    p hp hn hpair w₀ u hu hline
end EHP
end
end
section
noncomputable section
open Polynomial
namespace EHP
theorem quartic_all_chart_comparisons (sheet : Fin 3) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    QuarticNormalizedComparison (quarticChartValue ⟨sheet.val, by omega⟩ t) := by
  fin_cases sheet
  · exact QuarticCertificates.Branch0.all_parameters t ht
  · exact QuarticCertificates.Branch1.all_parameters t ht
  · exact QuarticCertificates.Branch2.all_parameters t ht
theorem quartic_line_comparison (p : ℂ[X]) (hp : p.Monic) (hn : p.natDegree = 4)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : ‖u‖ = 1)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    (29 / 20 : ℝ) * Real.sqrt (Real.sqrt (Metric.diam (criticalValues p) / 2)) <
      affineLineDeficit p w₀ u :=
  quartic_line_comparison_of_charts quartic_all_chart_comparisons p hp hn hpair w₀ u hu hline
end EHP
end
end
