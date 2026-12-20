import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Conjectures.Erdos.P114.M0606
import Conjectures.Erdos.P114.M0614
import Conjectures.Erdos.P114.M0413
section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem fatou_mass_of_vanishing_negative {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (A B N : ℕ → ℝ≥0∞) (a b : ℝ≥0∞) (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞)
    (hA : Tendsto A atTop (𝓝 a)) (hB : Tendsto B atTop (𝓝 b))
    (hN : Tendsto N atTop (𝓝 0))
    (hm : ∀ k, AEMeasurable (f k) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun k => f k x) atTop (𝓝 (g x)))
    (hbound : ∀ᶠ k in atTop, A k + ∫⁻ x, f k x ∂μ ≤ B k + N k) :
    a + ∫⁻ x, g x ∂μ ≤ b := by
  let H (k : ℕ) (x : X) := A k + f k x
  have hHm (k : ℕ) : AEMeasurable (H k) μ := aemeasurable_const.add (hm k)
  have hFatou : (∫⁻ x, a + g x ∂μ) ≤ liminf (fun k => ∫⁻ x, H k x ∂μ) atTop := by
    apply le_trans ?_ (lintegral_liminf_le' hHm)
    apply lintegral_mono_ae
    filter_upwards [hlim] with x hx
    exact ((hA.add hx).liminf_eq).symm.le
  have hconst (c : ℝ≥0∞) (h : X → ℝ≥0∞) :
      (∫⁻ x, c + h x ∂μ) = c + ∫⁻ x, h x ∂μ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [hconst] at hFatou
  have hupper : liminf (fun k => ∫⁻ x, H k x ∂μ) atTop ≤ b := by
    have hmono : (fun k => ∫⁻ x, H k x ∂μ) ≤ᶠ[atTop] (fun k => B k + N k) := by
      filter_upwards [hbound] with k hk
      simpa only [H, hconst] using hk
    have H' := liminf_le_liminf hmono
    have ht : Tendsto (fun k => B k + N k) atTop (𝓝 b) := by
      simpa only [add_zero] using hB.add hN
    exact H'.trans_eq ht.liminf_eq
  exact hFatou.trans hupper
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem boundary_mass_of_scalar_limit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (B : ℝ≥0∞)
    (hB : Tendsto (fun k => scalarMassRemainder n (boundaryRadius k)) atTop (𝓝 B)) :
    (∑' k : ℕ, ENNReal.ofReal
      (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k)) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤ B := by
  classical
  let e (k : ℕ) := ENNReal.ofReal
    (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) k)
  have hfinite (S : Finset ℕ) :
      (∑ j ∈ S, e j) + (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤ B := by
    let A (k : ℕ) := ∑ j ∈ S, ENNReal.ofReal (boundaryRadius k ^ (2 * j)) * e j
    have hA : Tendsto A atTop (𝓝 (∑ j ∈ S, e j)) := by
      have hrad : Tendsto boundaryRadius atTop (𝓝 (1 : ℝ)) :=
        tendsto_boundaryRadius.mono_right nhdsWithin_le_nhds
      apply tendsto_finsetSum
      intro j hj
      have ht := (ENNReal.continuous_ofReal.tendsto _).comp (hrad.pow (2 * j))
      have he : e j ≠ ⊤ := ENNReal.ofReal_ne_top
      simpa only [one_pow, ENNReal.ofReal_one, one_mul] using!
        ENNReal.Tendsto.mul_const ht (Or.inr he)
    apply fatou_mass_of_vanishing_negative unitCircleProbability A
      (fun k => scalarMassRemainder n (boundaryRadius k))
      (fun k => ∫⁻ ξ, ENNReal.ofReal (-normalizedLengthDeficit n F (boundaryRadius k) ξ)
        ∂unitCircleProbability) (∑ j ∈ S, e j) B
      (fun k ξ => ENNReal.ofReal (normalizedLengthDeficit n F (boundaryRadius k) ξ))
      (boundaryLineDeficit n F) hA hB (tendsto_negative_boundary_average n hn F hF hder hcv)
      (fun k => (aemeasurable_normalizedLengthDeficit n hn F hF hder hcv (boundaryRadius k)
        (boundaryRadius_mem k).1.le (boundaryRadius_mem k).2).ennreal_ofReal)
      (ae_tendsto_boundaryLineDeficit n hn F hF hder hcv)
    apply Eventually.of_forall
    intro k
    have H := mass_balance_before_boundary n hn F hF hder hcv (boundaryRadius k)
      (boundaryRadius_mem k).1 (boundaryRadius_mem k).2
    exact (add_le_add (sum_le_tsum S) le_rfl).trans H
  change (∑' k : ℕ, e k) + _ ≤ B
  rw [tsum_eq_iSup_sum, ENNReal.iSup_add]
  exact iSup_le hfinite
theorem boundary_mass_with_length_of_scalar_limit (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (B : ℝ≥0∞)
    (hB : Tendsto (fun k => scalarMassRemainder n (boundaryRadius k)) atTop (𝓝 B)) :
    length (F 0) +
      (∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤ ENNReal.ofReal (2 * Real.pi) + B := by
  have H := boundary_mass_of_scalar_limit n hn F hF hder hcv B hB
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hfinite := length_lt_top (F 0) (by rw [(hF 0 h0).2.1]; omega)
  have he : ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal
      (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) 0) = length (F 0) := by
    rw [← ENNReal.ofReal_add Real.two_pi_pos.le (mobius_coefficient_excess_nonneg n hn F hF hcv 0),
      sourceCoefficientExcess_zero]
    rw [show 2 * Real.pi + ((length (F 0)).toReal - 2 * Real.pi) =
      (length (F 0)).toReal by ring, ENNReal.ofReal_toReal hfinite.ne]
  rw [tsum_eq_zero_add' CompleteLattice.summable] at H
  have H' := add_le_add (le_refl (ENNReal.ofReal (2 * Real.pi))) H
  simpa only [← add_assoc, he] using H'
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem scalarMassRemainder_eq_real (n : ℕ) (hn : 2 ≤ n)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    scalarMassRemainder n r = ENNReal.ofReal ((-2 * Real.pi) *
      ((hypergeometricSquareSeries (((n : ℝ) + 1) / (2 * n)) (r ^ 2)).toReal -
        (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
          (Real.Gamma ((n : ℝ)⁻¹) / Real.Gamma (((n : ℝ) + 1) / (2 * n)) ^ 2))) := by
  obtain ⟨ha, ha1, hx⟩ := degree_hypergeometric_parameter n hn
  have hf := hypergeometricSquareSeries_finite (((n : ℝ) + 1) / (2 * n)) (r ^ 2)
    (by linarith) ha1 (sq_nonneg _) (by nlinarith)
  rw [scalarMassRemainder, length_model_gamma n hn, modelCoefficientMass_eq_hypergeometric]
  conv_lhs =>
    rhs
    rw [← ENNReal.ofReal_toReal hf]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2) _),
    ← ENNReal.ofReal_mul Real.two_pi_pos.le,
    ← ENNReal.ofReal_sub _ (mul_nonneg Real.two_pi_pos.le ENNReal.toReal_nonneg)]
  congr 1
  ring
theorem scalarMassRemainder_limit (n : ℕ) (hn : 2 ≤ n) :
    Tendsto (scalarMassRemainder n) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal ((-2 * Real.pi) *
        (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma (1 - ((n : ℝ) + 1) / (2 * n)) ^ 2)))) := by
  obtain ⟨ha, ha1, hx⟩ := degree_hypergeometric_parameter n hn
  have hy : 1 - 2 * (((n : ℝ) + 1) / (2 * n)) = -(n : ℝ)⁻¹ := by linarith
  have H := (hypergeometricSquareSeries_finite_part (((n : ℝ) + 1) / (2 * n)) ha ha1).comp
    square_tendsto_one_left
  simp only [Function.comp_def, hx, hy] at H
  have H' := ENNReal.tendsto_ofReal (H.const_mul (-2 * Real.pi))
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with r hr hr0
  exact (scalarMassRemainder_eq_real n hn r hr0 hr).symm
theorem mobius_boundary_mass (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    length (F 0) +
      (∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤
        ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal ((-2 * Real.pi) *
          (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma (1 - ((n : ℝ) + 1) / (2 * n)) ^ 2)) := by
  apply boundary_mass_with_length_of_scalar_limit n hn F hF hder hcv
  apply (scalarMassRemainder_limit n hn).comp
  exact tendsto_boundaryRadius.mono_right (nhdsWithin_mono 1 (fun _ h => h.2))
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem gamma_negative_inverse_degree (n : ℕ) (hn : 2 ≤ n) :
    Real.Gamma (-(n : ℝ)⁻¹) < 0 := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hx : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
  have hx1 : (n : ℝ)⁻¹ < 1 := (inv_lt_one₀ hn0).mpr (by linarith)
  have hpos := Real.Gamma_pos_of_pos (show 0 < 1 - (n : ℝ)⁻¹ by linarith)
  have hrec := Real.Gamma_add_one (neg_ne_zero.mpr hx.ne')
  rw [show -(n : ℝ)⁻¹ + 1 = 1 - (n : ℝ)⁻¹ by ring] at hrec
  rw [hrec] at hpos
  nlinarith
def mobiusUniversalBound (n : ℕ) : ℝ :=
  2 * Real.pi - 2 * Real.pi *
    (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2)
theorem mobius_boundary_mass_bound (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1) :
    length (F 0) +
      (∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) ≤
        ENNReal.ofReal (mobiusUniversalBound n) := by
  have H := mobius_boundary_mass n hn F hF hder hcv
  have hx := (degree_hypergeometric_parameter n hn).2.2
  have hb : 1 - ((n : ℝ) + 1) / (2 * n) = (1 - (n : ℝ)⁻¹) / 2 := by linarith
  rw [hb] at H
  have hnonneg : 0 ≤ (-2 * Real.pi) *
      (Real.Gamma (-(n : ℝ)⁻¹) / Real.Gamma ((1 - (n : ℝ)⁻¹) / 2) ^ 2) :=
    mul_nonneg_of_nonpos_of_nonpos (by nlinarith [Real.pi_pos])
      (div_nonpos_of_nonpos_of_nonneg (gamma_negative_inverse_degree n hn).le (sq_nonneg _))
  rw [← ENNReal.ofReal_add Real.two_pi_pos.le hnonneg] at H
  convert H using 1; unfold mobiusUniversalBound; congr 1; ring
theorem length_le_mobiusUniversalBound (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) :
    length p ≤ ENNReal.ofReal (mobiusUniversalBound n) := by
  obtain ⟨q, hq, hdq, hcq, hcv, hm⟩ := exists_length_maximizer_on_unit_circle n hn
  have hcvq : ∀ ζ, IsCriticalPoint q ζ → ‖q.eval ζ‖ = 1 :=
    fun ζ hζ => hcv _ ⟨ζ, hζ, rfl⟩
  obtain ⟨F, hF0, hF, hder⟩ := exists_global_mobius_polynomial_flow n hn q hq hdq hcq
    (fun ζ hζ => (hcvq ζ hζ).le)
  have H := mobius_boundary_mass_bound n hn F hF hder (by simpa only [hF0] using hcvq)
  have hbase : length (F 0) ≤ length (F 0) +
      (∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) +
      (∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability) := by
    exact (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hqbound := hbase.trans H
  rw [hF0] at hqbound
  exact (hm p hp hd).trans hqbound
end EHP
end
end
