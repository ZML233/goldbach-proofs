import Mathlib
open MeasureTheory
namespace SeedMellin
lemma scalar : ∀ (a r : ℝ), 0 < a → 0 < r →
          (∫ x : ℝ, Real.exp (2 * a * x - r * (Real.exp x) ^ 2)) =
            Real.exp (-a * Real.log r) * Real.Gamma a / 2 := by
  intro a r ha hr
  let G (t : ℝ) := Real.exp (a * t - r * Real.exp t)
  have eq : ∫ t, G t = Real.exp (-a * Real.log r) * Real.Gamma a := by
    rw [← integral_comp_log_Ioi_zero]
    have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero hr.ne',
      Real.log_one, show ((0 : ℝ) - Real.log r) * a = -a * Real.log r by ring] at hg
    rw [← hg]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have ht' : 0 < t := ht
    dsimp only [G]
    rw [smul_eq_mul, Real.exp_log ht', Real.rpow_def_of_pos ht',
      ← Real.exp_add, show t⁻¹ = Real.exp (-Real.log t) by rw [Real.exp_neg, Real.exp_log ht']]
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = ∫ t, G (2 * t) := by
      apply integral_congr_ae
      filter_upwards with t
      unfold G
      rw [show 2*t = t+t by ring, Real.exp_add]
      ring_nf
    _ = _ := by
      rw [Measure.integral_comp_mul_left, eq, smul_eq_mul, abs_of_pos (by positivity)]
      ring
lemma tensor : ∀ {ι : Type} [Fintype ι] (s : ℝ), 0 < s →
          (∫ y : ι → ℝ,
              (∏ w : ι, Real.exp (2 * s * (y w) - 2 * Real.pi * (Real.exp (y w)) ^ 2))) =
            (Real.exp (-s * Real.log (2 * Real.pi)) * Real.Gamma s / 2) ^ Fintype.card ι := by
  intro ι _ s hs
  rw [← scalar s _ hs (mul_pos zero_lt_two Real.pi_pos)]
  exact integral_fintype_prod_eq_pow (μ := volume) (ι := ι)
    (fun t : ℝ => Real.exp (2 * s * t - 2 * Real.pi * (Real.exp t)^2))
end SeedMellin

open MeasureTheory
namespace SeedMellin
lemma liftIntegral : ∀ {V Y D : Type} [MeasurableSpace V] [MeasurableSpace Y] [Countable D]
          (μY : MeasureTheory.Measure Y) (pt : D → Y → V), (∀ J, Measurable (pt J)) →
          ∀ (f : V → ℂ), Measurable f → ∀ (a : Y → ℂ), MeasureTheory.Integrable a μY →
          ∀ (c : D → ℂ) (C : ℂ), HasSum c C →
          (∀ J t, f (pt J t) = a t * c J) →
          MeasureTheory.Integrable f (MeasureTheory.Measure.sum (fun J => μY.map (pt J))) ∧
            (∫ p, f p ∂(MeasureTheory.Measure.sum (fun J => μY.map (pt J)))) = (∫ t, a t ∂μY) * C := by
  intro V Y D _ _ _ μ pt hpt f hf a ha c C hc h
  have hi : Integrable f (Measure.sum (fun J => μ.map (pt J))) := by
    apply integrable_sum_measure
    · intro j
      rw [integrable_map_measure hf.aestronglyMeasurable (hpt j).aemeasurable]
      simpa only [Function.comp_def, h] using (ha.mul_const (c j) : Integrable
        (fun t => a t * c j) μ)
    · have eq (j : D) : (∫ p, ‖f p‖ ∂μ.map (pt j)) = (∫ t, ‖a t‖ ∂μ) * ‖c j‖ := by
        rw [integral_map (hpt j).aemeasurable hf.norm.aestronglyMeasurable]
        simp only [h, norm_mul, integral_mul_const]
      simp_rw [eq]
      exact hc.summable.norm.mul_left _
  refine ⟨hi, ?_⟩
  rw [integral_sum_measure hi]
  have eq (j : D) : (∫ p, f p ∂μ.map (pt j)) = (∫ t, a t ∂μ) * c j := by
    rw [integral_map (hpt j).aemeasurable hf.aestronglyMeasurable]
    simp only [h, integral_mul_const]
  simp_rw [eq]
  exact (hc.mul_left _).tsum_eq
end SeedMellin

open MeasureTheory SeedMellin

theorem Conjectures.Bsd.ClosureXlSeedMellin : (by
  classical
  exact
    (∀ (a r : ℝ), 0 < a → 0 < r →
          (∫ x : ℝ, Real.exp (2 * a * x - r * (Real.exp x) ^ 2)) =
            Real.exp (-a * Real.log r) * Real.Gamma a / 2) ∧
        (∀ {ι : Type} [Fintype ι] (s : ℝ), 0 < s →
          (∫ y : ι → ℝ,
              (∏ w : ι, Real.exp (2 * s * (y w) - 2 * Real.pi * (Real.exp (y w)) ^ 2))) =
            (Real.exp (-s * Real.log (2 * Real.pi)) * Real.Gamma s / 2) ^ Fintype.card ι) ∧
        (∀ {V Y D : Type} [MeasurableSpace V] [MeasurableSpace Y] [Countable D]
          (μY : MeasureTheory.Measure Y) (pt : D → Y → V), (∀ J, Measurable (pt J)) →
          ∀ (f : V → ℂ), Measurable f → ∀ (a : Y → ℂ), MeasureTheory.Integrable a μY →
          ∀ (c : D → ℂ) (C : ℂ), HasSum c C →
          (∀ J t, f (pt J t) = a t * c J) →
          MeasureTheory.Integrable f (MeasureTheory.Measure.sum (fun J => μY.map (pt J))) ∧
            (∫ p, f p ∂(MeasureTheory.Measure.sum (fun J => μY.map (pt J)))) = (∫ t, a t ∂μY) * C) ∧
        (∀ {V D : Type} [MeasurableSpace V] [Countable D] {ι : Type} [Fintype ι]
          (s : ℝ), 0 < s → ∀ (pt : D → (ι → ℝ) → V), (∀ J, Measurable (pt J)) →
          ∀ (f : V → ℂ), Measurable f → ∀ (c : D → ℂ) (C : ℂ), HasSum c C →
          (∀ J t, f (pt J t) =
            (∏ w : ι, (Real.exp (2 * s * (t w) - 2 * Real.pi * (Real.exp (t w)) ^ 2) : ℂ)) * c J) →
          MeasureTheory.Integrable f (MeasureTheory.Measure.sum (fun J => (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)).map (pt J))) ∧
            (∫ p, f p ∂(MeasureTheory.Measure.sum (fun J => (MeasureTheory.volume : MeasureTheory.Measure (ι → ℝ)).map (pt J)))) =
              ((Real.exp (-s * Real.log (2 * Real.pi)) * Real.Gamma s / 2) ^ Fintype.card ι : ℂ) * C)) := by
  refine ⟨scalar, tensor, liftIntegral, ?_⟩
  intro V D _ _ ι _ s hs pt hpt f hf c C hc h
  let a (y : ι → ℝ) := ∏ i, Real.exp (2 * s * y i - 2 * Real.pi * (Real.exp (y i))^2)
  have ha : Integrable a := by
    by_contra ha
    have hz := integral_undef ha
    have hg := Real.Gamma_pos_of_pos hs
    unfold a at hz
    rw [tensor s hs] at hz
    exact (show (0 : ℝ) <
      (Real.exp (-s * Real.log (2 * Real.pi)) * Real.Gamma s / 2) ^ Fintype.card ι
        by positivity).ne' hz
  have out := liftIntegral volume pt hpt f hf (fun y => (a y : ℂ)) ha.ofReal c C hc
    (by intro j y; simpa only [a, Complex.ofReal_prod] using h j y)
  refine ⟨out.1, ?_⟩
  rw [out.2, integral_complex_ofReal]
  unfold a
  rw [tensor s hs]
  push_cast
  <;> rfl
