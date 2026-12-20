import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic
import Conjectures.Erdos.P114.M0599
section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem ofReal_scaled_difference_balance (s c l : ℝ) (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hl : 0 ≤ l) :
    ENNReal.ofReal (s * l) + ENNReal.ofReal (s * (c - l)) =
      ENNReal.ofReal (s * c) + ENNReal.ofReal (s * (l - c)) := by
  by_cases h : l ≤ c
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h)), add_zero, ← ENNReal.ofReal_add (mul_nonneg hs hl) (mul_nonneg hs (sub_nonneg.mpr h))]
    congr 1
    ring
  · have h' : c ≤ l := le_of_not_ge h
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr h')), add_zero, ← ENNReal.ofReal_add (mul_nonneg hs hc) (mul_nonneg hs (sub_nonneg.mpr h'))]
    congr 1
    ring
theorem integrated_scaled_difference_balance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (L : X → ℝ≥0∞)
    (hL : AEMeasurable L μ) (hfinite : ∀ᵐ x ∂μ, L x ≠ ⊤)
    (s : ℝ) (hs : 0 ≤ s) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ENNReal.ofReal s * (∫⁻ x, L x ∂μ) +
        (∫⁻ x, ENNReal.ofReal (s * (c.toReal - (L x).toReal)) ∂μ) =
      ENNReal.ofReal s * c +
        (∫⁻ x, ENNReal.ofReal (s * ((L x).toReal - c.toReal)) ∂μ) := by
  have he : ∀ᵐ x ∂μ,
      ENNReal.ofReal s * L x + ENNReal.ofReal (s * (c.toReal - (L x).toReal)) =
        ENNReal.ofReal s * c + ENNReal.ofReal (s * ((L x).toReal - c.toReal)) := by
    filter_upwards [hfinite] with x hx
    have H := ofReal_scaled_difference_balance s c.toReal (L x).toReal hs
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    simpa only [ENNReal.ofReal_mul hs, ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hc] using H
  have H := lintegral_congr_ae he
  have hm : AEMeasurable (fun x => ENNReal.ofReal s * L x) μ := aemeasurable_const.mul hL
  rw [lintegral_add_left' hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one] at H
  exact H
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set MeasureTheory Complex
open scoped Topology ENNReal
namespace EHP
def modelCoefficientMass (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
    ENNReal.ofReal (2 * Real.pi * modelSourceCoefficient n k ^ 2)
def sourceExcessMass (n : ℕ) (F : ℂ → ℂ[X]) (r : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
    ENNReal.ofReal (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k)
def scalarMassRemainder (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹)) * length (model n) - modelCoefficientMass n r
theorem mobius_coefficient_excess_nonneg (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) (k : ℕ) :
    0 ≤ sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hF' : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n :=
    fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1⟩
  exact sourceCoefficientExcess_nonneg (F 0) (hF 0 h0).1
    (by rw [(hF 0 h0).2.1]; omega) (fun ζ hζ => (hcv ζ hζ).le) n (by omega)
    (fun β => deformationQuotient (F β)) (ball (0 : ℂ) 1) h0
    (fun β hβ => (deformationQuotient_family_degree n (by omega) F _ hF' β hβ).le)
    (deformationQuotient_family_top_coeff n (by omega) F _ hF') k
theorem mobius_coefficient_energy_split (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) (k : ℕ) :
    (∫⁻ z in lemniscate (F 0), ENNReal.ofReal
      (‖(sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z‖ ^ 2)
      ∂(μH[1] : Measure ℂ)) =
    ENNReal.ofReal (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k) +
      ENNReal.ofReal (2 * Real.pi * modelSourceCoefficient n k ^ 2) := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hf := polynomial_weighted_length_lt_top (F 0)
    (sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k)
    (by rw [(hF 0 h0).2.1]; omega)
  rw [← ENNReal.ofReal_add (mobius_coefficient_excess_nonneg n hn F hF hcv k) (by positivity)]
  simp only [sourceCoefficientExcess, sub_add_cancel, ENNReal.ofReal_toReal hf.ne]
theorem normalized_average_energy_split (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal ((1 - r ^ 2) ^ (-(n : ℝ)⁻¹)) *
      (∫⁻ ξ, length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
        (circleNormalizationScale n ((r : ℂ) * ξ))) ∂unitCircleProbability) =
      sourceExcessMass n F r + modelCoefficientMass n r := by
  rw [normalized_coefficient_parseval n hn F hF hder hcv r hr hr1]
  simp_rw [mobius_coefficient_energy_split n hn F hF hcv, mul_add]
  exact tsum_add
theorem mass_balance_before_boundary (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    sourceExcessMass n F r + (∫⁻ ξ, ENNReal.ofReal (normalizedLengthDeficit n F r ξ)
      ∂unitCircleProbability) ≤ scalarMassRemainder n r +
        (∫⁻ ξ, ENNReal.ofReal (-normalizedLengthDeficit n F r ξ) ∂unitCircleProbability) := by
  let L (ξ : ℂ) := length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
    (circleNormalizationScale n ((r : ℂ) * ξ)))
  let s : ℝ := (1 - r ^ 2) ^ (-(n : ℝ)⁻¹)
  have hm : AEMeasurable L unitCircleProbability :=
    (aemeasurable_normalized_mobius_length n hn F hF hder hcv r hr.le hr1).smul_measure _
  have hlf := normalized_average_lt_top n hn F hF hder hcv r hr.le hr1
  have hfinite : ∀ᵐ ξ ∂unitCircleProbability, L ξ ≠ ⊤ :=
    ae_lt_top' hm hlf.ne |>.mono (fun _ h => h.ne)
  have hsplit := normalized_average_energy_split n hn F hF hder hcv r hr hr1
  have ht : 0 < 1 - r ^ 2 := by nlinarith
  have hs : 0 ≤ s := (Real.rpow_pos_of_pos ht _).le
  have H := integrated_scaled_difference_balance unitCircleProbability L hm hfinite s hs
    (length (model n)) (length_model_lt_top n (by omega)).ne
  change ENNReal.ofReal s * (∫⁻ ξ, L ξ ∂unitCircleProbability) = _ at hsplit
  rw [hsplit] at H
  have hbase : modelCoefficientMass n r ≠ ⊤ := by
    have hsum : sourceExcessMass n F r + modelCoefficientMass n r < ⊤ :=
      hsplit.symm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlf)
    exact (lt_of_le_of_lt (le_add_left le_rfl) hsum).ne
  have he (ξ : ℂ) : s * ((L ξ).toReal - (length (model n)).toReal) =
      -normalizedLengthDeficit n F r ξ := by
    dsimp only [normalizedLengthDeficit, s, L]
    ring
  simp_rw [he] at H
  have Hle : sourceExcessMass n F r +
      (∫⁻ ξ, ENNReal.ofReal (normalizedLengthDeficit n F r ξ) ∂unitCircleProbability) +
      modelCoefficientMass n r ≤
        (scalarMassRemainder n r +
          ∫⁻ ξ, ENNReal.ofReal (-normalizedLengthDeficit n F r ξ) ∂unitCircleProbability) +
        modelCoefficientMass n r := by
    calc
      _ = ENNReal.ofReal s * length (model n) +
          ∫⁻ ξ, ENNReal.ofReal (-normalizedLengthDeficit n F r ξ) ∂unitCircleProbability := by
        simpa only [normalizedLengthDeficit, s, L, add_right_comm] using H
      _ ≤ _ := by
        change ENNReal.ofReal s * length (model n) + _ ≤
          (ENNReal.ofReal s * length (model n) - modelCoefficientMass n r + _) + modelCoefficientMass n r
        rw [add_right_comm (ENNReal.ofReal s * length (model n) - modelCoefficientMass n r)]
        exact add_le_add (show ENNReal.ofReal s * length (model n) ≤
          (ENNReal.ofReal s * length (model n) - modelCoefficientMass n r) +
            modelCoefficientMass n r from le_tsub_add) le_rfl
  exact (ENNReal.add_le_add_iff_right hbase).mp Hle
end EHP
end
end
