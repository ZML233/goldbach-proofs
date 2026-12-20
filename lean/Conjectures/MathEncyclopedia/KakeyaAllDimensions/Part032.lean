import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part022
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part024
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part025

noncomputable section WrapFile0196
open OAI.Analysis.Fourier.Wave

open MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_ballKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      |ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x| ≤
        C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2) := by
  obtain ⟨A, B, D, hD, _, h⟩ := bochnerRiesz_ball_radial_asymptotic hn hp
  let M := ∫ ξ : Space n, OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1 ξ ∂unitBallVolume n
  let K := D + |A| + |B|
  have hM : 0 ≤ M := integral_nonneg (fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol_nonneg p 1 ξ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm : 0 ≤ ((n : ℝ) + 2 * p + 1) / 2 := by positivity
  refine ⟨(M + K + 1) * (2 : ℝ) ^ (((n : ℝ) + 2 * p + 1) / 2), by positivity, ?_⟩
  intro x
  convert decay_from_normalized_bound hm hM hK (norm_nonneg x)
    (abs_bochnerRiesz_ballKernel_le_mass hp x)
    (fun hx => normalized_asymptotic_bound hx hD (h x hx)) using 1
  ring_nf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖bochnerRieszKernel p x‖ ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2) := by
  obtain ⟨C, hC, h⟩ := bochnerRiesz_ballKernel_polynomial_decay hn hp
  let c : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * C, mul_pos hc hC, fun x => ?_⟩
  rw [bochnerRieszKernel_eq_cosine hp, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ c * (C * (1 + ‖x‖) ^ (-((n : ℝ) + 2 * p + 1) / 2)) :=
      mul_le_mul_of_nonneg_left (h x) hc.le
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRieszKernel_asymptotic {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 < p) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖((‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) : ℝ) : ℂ) * bochnerRieszKernel p x -
        ((A * Real.cos ‖x‖ + B * Real.sin ‖x‖ : ℝ) : ℂ)‖ ≤ C / ‖x‖ := by
  obtain ⟨A, B, C, hC, hAB, h⟩ := bochnerRiesz_ball_radial_asymptotic hn hp
  let c : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hABc : 0 < (c * A) ^ 2 + (c * B) ^ 2 := by
    have H := mul_pos (sq_pos_of_pos hc) hAB
    nlinarith
  refine ⟨c * A, c * B, c * C, mul_nonneg hc.le hC, hABc, fun x hx => ?_⟩
  have he : ((‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) : ℝ) : ℂ) * bochnerRieszKernel p x -
      ((c * A * Real.cos ‖x‖ + c * B * Real.sin ‖x‖ : ℝ) : ℂ) =
      ((c * (‖x‖ ^ (((n : ℝ) + 2 * p + 1) / 2) *
        ballCosineKernel (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol p 1) x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)) : ℝ) : ℂ) := by
    rw [bochnerRieszKernel_eq_cosine hp]
    change _ * ((c : ℂ) * _) - _ = _
    push_cast
    ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hc]
  calc
    _ ≤ c * (C / ‖x‖) := mul_le_mul_of_nonneg_left (h x hx) hc.le
    _ = _ := by ring

end OAI.Analysis.Fourier.Radial
end
end WrapFile0196

noncomputable section WrapFile0197
open OAI.Analysis.Fourier.Wave

open MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_complex_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) := by
  exact Complex.ofRealCLM.integrable_comp (integrable_bochnerRieszSymbol_unit hδ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_bochnerRieszKernel {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Continuous (bochnerRieszKernel (n := n) δ) := by
  exact OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse (integrable_complex_bochnerRieszSymbol_unit hδ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_bochnerRieszKernel {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : ((n : ℝ) - 1) / 2 < δ) : Integrable (bochnerRieszKernel (n := n) δ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < δ := by linarith
  obtain ⟨C, _, hC⟩ := bochnerRieszKernel_polynomial_decay hn hd
  have hi : Integrable (fun x : Space n => (1 + ‖x‖) ^ (-((n : ℝ) + 2 * δ + 1) / 2)) := by
    have H : Integrable (fun x : Space n => (1 + ‖x‖) ^ (-(((n : ℝ) + 2 * δ + 1) / 2))) := by
      apply integrable_one_add_norm
      simp only [Space, finrank_euclideanSpace, Fintype.card_fin]
      linarith
    convert H using 1
    funext x
    congr 1
    ring
  apply (hi.const_mul C).mono' (continuous_bochnerRieszKernel hd).aestronglyMeasurable
  exact Filter.Eventually.of_forall hC

end OAI.Analysis.Fourier.Radial
end
end WrapFile0197

noncomputable section WrapFile0163
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem axisSphereCosineKernel_one_pos {n : ℕ} (hn : 1 ≤ n)
    {v : Space n} (hv : ‖v‖ = 1) : 0 < axisSphereCosineKernel v 1 := by
  have hm : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ := by
    exact ENNReal.toReal_pos (OAI.OMeasureTheory.Kakeya.sphereMeasure_univ_pos hn).ne'
      (measure_ne_top _ _)
  have hb : ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n,
      (1 / 2 : ℝ) ≤ Real.cos (inner ℝ v ω) := by
    filter_upwards [ae_sphere_inner_bound v] with ω hω
    rw [hv] at hω
    have hsq : (inner ℝ v ω) ^ 2 ≤ 1 := by
      have := sq_le_sq₀ (abs_nonneg (inner ℝ v ω)) zero_le_one |>.mpr hω
      simpa only [sq_abs, one_pow] using this
    linarith [Real.one_sub_sq_div_two_le_cos (x := inner ℝ v ω)]
  have H := integral_mono_ae (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (1 / 2 : ℝ)) (integrable_sphere_cosine v) hb
  have hl : (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real univ / 2 ≤ sphereCosineKernel v := by
    simpa only [sphereCosineKernel, integral_const, smul_eq_mul, div_eq_mul_inv, one_mul] using H
  simpa only [axisSphereCosineKernel, one_smul] using (half_pos hm).trans_le hl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosine_axis_asymptotic {n : ℕ} (hn : 1 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ r, 1 ≤ r →
      |r ^ (((n : ℝ) - 1) / 2) * axisSphereCosineKernel (b i) r -
        (A * Real.cos r + B * Real.sin r)| ≤ C / r ∧
      |r ^ (((n : ℝ) - 1) / 2) * sphereCosineLineDeriv 0 (b i) r +
        (((n : ℝ) - 1) / 2) * r ^ (((n : ℝ) - 1) / 2 - 1) *
          axisSphereCosineKernel (b i) r -
        (-A * Real.sin r + B * Real.cos r)| ≤ C / r := by
  apply bessel_normalized_asymptotic
    (fun t _ => hasDerivAt_axisSphereCosineKernel (b i) t)
  · intro t ht
    convert hasDerivAt_sphereCosine_bessel b i (by linarith : 0 < t) using 1
    ring
  · exact Or.inl (axisSphereCosineKernel_one_pos hn (b.norm_eq_one i)).ne'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosine_radial_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      |‖x‖ ^ (((n : ℝ) - 1) / 2) * sphereCosineKernel x -
        (A * Real.cos ‖x‖ + B * Real.sin ‖x‖)| ≤ C / ‖x‖ := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let i : Fin n := ⟨0, by omega⟩
  obtain ⟨A, B, C, hC, hAB, h⟩ := sphereCosine_axis_asymptotic hn b i
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [sphereCosineKernel_radial (b.norm_eq_one i)]
  exact (h ‖x‖ hx).1

end OAI.Analysis.Fourier.Radial
end
end WrapFile0163

noncomputable section WrapFile0166
open OAI.Analysis.Fourier.Wave

open MeasureTheory
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosineKernel_polynomial_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      |sphereCosineKernel x| ≤ C * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨A, B, D, hD, _, h⟩ := sphereCosine_radial_asymptotic hn
  let M := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ
  let K := D + |A| + |B|
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm : 0 ≤ ((n : ℝ) - 1) / 2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨(M + K + 1) * (2 : ℝ) ^ (((n : ℝ) - 1) / 2), by positivity, ?_⟩
  intro x
  convert decay_from_normalized_bound hm hM hK (norm_nonneg x)
    (abs_sphereCosineKernel_le_mass x) (fun hx => normalized_asymptotic_bound hx hD (h x hx)) using 1
  ring_nf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_one_polynomial_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n,
      ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x‖ ≤
        C * (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, h⟩ := sphereCosineKernel_polynomial_decay hn
  refine ⟨C, hC, fun x => ?_⟩
  rw [sphericalExtension_one_eq_cosine, Complex.norm_real, Real.norm_eq_abs]
  exact h x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_one_asymptotic {n : ℕ} (hn : 1 ≤ n) :
    ∃ A B C : ℝ, 0 ≤ C ∧ 0 < A ^ 2 + B ^ 2 ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖((‖x‖ ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) *
          OAI.Analysis.Fourier.Restriction.sphericalExtension (fun _ : Space n => (1 : ℂ)) x -
        ((A * Real.cos ‖x‖ + B * Real.sin ‖x‖ : ℝ) : ℂ)‖ ≤ C / ‖x‖ := by
  obtain ⟨A, B, C, hC, hAB, h⟩ := sphereCosine_radial_asymptotic hn
  refine ⟨A, B, C, hC, hAB, fun x hx => ?_⟩
  rw [sphericalExtension_one_eq_cosine, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact h x hx

end OAI.Analysis.Fourier.Radial
end
end WrapFile0166

noncomputable section WrapFile0252
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def torusInput {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : UnitAddTorus (Fin n)) : F :=
  f ((100 : ℝ) • WithLp.toLp 2
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusInput_coe {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)) :
    torusInput f (fun i => (x i : UnitAddCircle)) = f ((100 : ℝ) • WithLp.toLp 2 x) := by
  have he : (fun i => (x i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).symm ⟨x, hx⟩ := rfl
  unfold torusInput
  rw [he, MeasurableEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_torusInput {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f) :
    Measurable (torusInput f) := by
  have hc : Continuous (fun x : Fin n → ℝ => (100 : ℝ) • WithLp.toLp 2 x) := by fun_prop
  exact hf.comp (hc.measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).measurable))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_torusInput_pairing {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : Function.support f ⊆ coordinateCube n 5) (g : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, g x * torusInput f x) = ((100 : ℂ) ^ n)⁻¹ *
      ∫ Y, g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y := by
  rw [UnitAddTorus.integral_preimage _ (fun _ : Fin n => -(1/2 : ℝ))]
  have hp : (fun x : Fin n → ℝ => g (fun i => (x i : UnitAddCircle)) *
      torusInput f (fun i => (x i : UnitAddCircle))) =ᵐ[
      volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)}]
      (fun x => g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x)) := by
    apply ae_restrict_of_forall_mem (by measurability)
    intro x hx
    dsimp only
    rw [torusInput_coe f x hx]
  rw [integral_congr_ae hp]
  have hsupport : Function.support (fun x : Fin n → ℝ =>
      g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x)) ⊆
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)} := by
    intro x hx i
    have hf : f ((100 : ℝ) • WithLp.toLp 2 x) ≠ 0 := (mul_ne_zero_iff.mp hx).2
    have hi := hs hf i
    change |100 * x i| ≤ 5 at hi
    constructor <;> nlinarith [abs_le.mp hi]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra hfx
    exact hx (hsupport hfx))]
  have hchange := (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x : Fin n → ℝ => g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x))
  rw [← hchange]
  have hpoint (x : EuclideanSpace ℝ (Fin n)) :
      g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • x) =
      (fun Y => g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y) ((100 : ℝ) • x) := by
    have he : (1 / 100 : ℝ) • ((100 : ℝ) • x) = x := by module
    dsimp only
    rw [he]
    rfl
  simp_rw [hpoint]
  have hi := Measure.integral_comp_smul_of_nonneg volume
    (fun Y : EuclideanSpace ℝ (Fin n) => g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y)
    (100 : ℝ) (hR := by norm_num)
  simpa only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_torusInput {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hs : Function.support f ⊆ coordinateCube n 5) :
    (∫⁻ x, torusInput f x) = ((100 : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ Y, f Y := by
  rw [UnitAddTorus.lintegral_preimage _ (fun _ : Fin n => -(1/2 : ℝ))]
  have hp : (fun x : Fin n → ℝ => torusInput f (fun i => (x i : UnitAddCircle))) =ᵐ[
      volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)}]
      (fun x => f ((100 : ℝ) • WithLp.toLp 2 x)) := by
    apply ae_restrict_of_forall_mem (by measurability)
    intro x hx
    exact torusInput_coe f x hx
  rw [lintegral_congr_ae hp]
  have hsupport : Function.support (fun x : Fin n → ℝ => f ((100 : ℝ) • WithLp.toLp 2 x)) ⊆
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)} := by
    intro x hx i
    have hi := hs hx i
    change |100 * x i| ≤ 5 at hi
    constructor <;> nlinarith [abs_le.mp hi]
  rw [setLIntegral_eq_of_support_subset hsupport]
  have hchange := (PiLp.volume_preserving_ofLp (Fin n)).lintegral_comp_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x : Fin n → ℝ => f ((100 : ℝ) • WithLp.toLp 2 x))
  rw [← hchange]
  have hi := lintegral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) f
    (Homeomorph.smulOfNeZero (100 : ℝ) (by norm_num)).toMeasurableEquiv
  change (∫⁻ x, f x ∂Measure.map (fun x => (100 : ℝ) • x) volume) =
    (∫⁻ x, f ((100 : ℝ) • x)) at hi
  change (∫⁻ x, f ((100 : ℝ) • x)) = _
  rw [← hi]
  rw [Measure.map_addHaar_smul volume (by norm_num), lintegral_smul_measure]
  simp [finrank_euclideanSpace, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_torusInput {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : Measurable f) (hs : Function.support f ⊆ coordinateCube n 5)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (torusInput f) p volume =
      (((100 : ℝ≥0∞) ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop
      (measurable_torusInput hm).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop hm.aestronglyMeasurable]
  have hsp : Function.support (fun x => ‖f x‖ₑ ^ p.toReal) ⊆ coordinateCube n 5 := by
    intro x hx
    apply hs
    intro hf
    apply hx
    simp [hf, ENNReal.toReal_pos hp hptop]
  have he : (fun x => ‖torusInput f x‖ₑ ^ p.toReal) =
      torusInput (fun x => ‖f x‖ₑ ^ p.toReal) := rfl
  rw [he, lintegral_torusInput _ hsp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_torusInput {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hm : Measurable f) (hf : Integrable f)
    (hs : Function.support f ⊆ coordinateCube n 5) : Integrable (torusInput f) := by
  apply memLp_one_iff_integrable.mp
  change eLpNorm (torusInput f) 1 volume < ⊤
  rw [eLpNorm_torusInput f hm hs one_ne_zero ENNReal.one_ne_top]
  apply ENNReal.mul_lt_top
  · norm_num; positivity
  · exact (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem torusProjection_sub {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n)) :
    torusProjection X - torusProjection Y = torusProjection (X - Y) := by
  ext i
  simp [torusProjection]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_local_comparison {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Measurable f) (hf : Integrable f)
    (hsf : Function.support f ⊆ coordinateCube n 5)
    {h T : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ coordinateCube n (1 / 2)) :
    periodicHalfWave φ h T (torusInput f) (torusProjection ((1 / 100 : ℝ) • X)) =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X +
        (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * periodizationError volume φ f h T X := by
  obtain ⟨C, hC, hb⟩ := periodizationError_bound (μ := volume) hφ hzero hs 0
  have hR := (hb f hf (Filter.Eventually.of_forall fun Y hY => hsf hY)
    X T h hX hT₀ hT₁ hh hh₁).1
  have hK := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).1
  rw [periodicHalfWave_eq_kernel_integral hs hh T (integrable_torusInput hm hf hsf),
    integral_torusInput_pairing f hsf]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  have hq (Y : EuclideanSpace ℝ (Fin n)) :
      torusProjection ((1 / 100 : ℝ) • X) - torusProjection ((1 / 100 : ℝ) • Y) =
        torusProjection ((1 / 100 : ℝ) • (X - Y)) := by
    rw [torusProjection_sub, smul_sub]
  simp_rw [hq, periodicKernel_eq_kernel_add_remainder hs hφ hzero hh, mul_assoc, add_mul]
  rw [integral_const_mul, integral_add hK hR,
    (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).2]
  unfold periodizationError
  ring

end OAI.Analysis.Fourier.WavePackets
end WrapFile0252

noncomputable section WrapFile0253
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory UnitAddTorus
open scoped ENNReal ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_local_torus_pullback_le {n : ℕ} (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ Y in coordinateCube n (1 / 2), g (torusProjection ((1 / 100 : ℝ) • Y))) ≤
      (100 : ℝ≥0∞) ^ n * ∫⁻ x, g x := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (coordinateCube n (1 / 2)).indicator (fun Y => g (torusProjection ((1 / 100 : ℝ) • Y)))
  have hsF : Function.support F ⊆ coordinateCube n 5 := by
    intro Y hY i
    have hmem : Y ∈ coordinateCube n (1 / 2) := Set.support_indicator_subset hY
    exact (hmem i).trans (by norm_num)
  have hpoint (x : UnitAddTorus (Fin n)) : torusInput F x ≤ g x := by
    let r := WithLp.toLp 2
      ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val
    have hq : torusProjection r = x := by
      exact (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).symm_apply_apply x
    change F ((100 : ℝ) • r) ≤ g x
    by_cases hr : (100 : ℝ) • r ∈ coordinateCube n (1 / 2)
    · simp only [F, Set.indicator_of_mem hr]
      have he : (1 / 100 : ℝ) • ((100 : ℝ) • r) = r := by module
      rw [he, hq]
    · simp only [F, Set.indicator_of_notMem hr, zero_le]
  have hi : ((100 : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ Y, F Y ≤ ∫⁻ x, g x := by
    rw [← lintegral_torusInput F hsF]
    exact lintegral_mono hpoint
  have hm := mul_le_mul_right hi ((100 : ℝ≥0∞) ^ n)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul] at hm
  simpa only [F, lintegral_indicator (measurableSet_coordinateCube n (1 / 2))] using hm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodicSpacetimeMeasure (n : ℕ) : Measure (ℝ × UnitAddTorus (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_periodicHalfWave_spacetime {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    Measurable (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) := by
  apply Measurable.tsum
  intro k
  have hc : Continuous (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicSymbol φ h q.1 k * mFourierCoeff f k * mFourier k q.2) := by
    unfold periodicSymbol
    fun_prop
  exact hc.measurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_local_torus_pullback_le {n : ℕ}
    (g : ℝ × UnitAddTorus (Fin n) → ℂ) (hg : Measurable g)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) p (localSpacetimeMeasure volume) ≤
      ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm g p (periodicSpacetimeMeasure n) := by
  have hpull : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) :=
    hg.comp (measurable_fst.prodMk ((continuous_torusProjection.measurable).comp
      (by fun_prop)))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop hpull.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop hg.aestronglyMeasurable,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  apply ENNReal.rpow_le_rpow
  · rw [localSpacetimeMeasure, periodicSpacetimeMeasure,
      lintegral_prod _ (hpull.enorm.pow_const _).aemeasurable,
      lintegral_prod _ (hg.enorm.pow_const _).aemeasurable,
      ← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro T
    exact lintegral_local_torus_pullback_le (fun x => ‖g (T, x)‖ₑ ^ p.toReal)
  · positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_local_transfer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      Function.support f ⊆ coordinateCube n 5 →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) p (localSpacetimeMeasure volume) ≤
        ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
            periodicHalfWave φ h q.1 (torusInput f) q.2) p (periodicSpacetimeMeasure n) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hbound⟩ := periodizationError_local_bound hφ hzero hs N
  let P : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹
  refine ⟨‖P‖ * C, mul_nonneg (norm_nonneg P) hC, ?_⟩
  intro p hp hptop f hm hf hsupport h hh hh₁
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hsAE : ∀ᵐ Y ∂volume, f Y ≠ 0 → Y ∈ coordinateCube n 5 :=
    Filter.Eventually.of_forall fun Y hY => hsupport hY
  have hfi : Integrable f := integrable_of_memLp_of_ae_support
    (measurableSet_coordinateCube n 5) (by rw [volume_coordinateCube]; finiteness) hp hf hsAE
  let G := fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 (torusInput f) q.2
  let E := fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume φ f h q.1 q.2
  have hG : Measurable G := measurable_periodicHalfWave_spacetime φ h (torusInput f)
  have hboth : ∀ᵐ q ∂localSpacetimeMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))),
      q.1 ∈ Set.Icc (1 : ℝ) 2 ∧ q.2 ∈ coordinateCube n (1 / 2) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_coordinateCube _ _))).mpr
      ((ae_restrict_mem measurableSet_Icc).mono fun T hT =>
        (ae_restrict_mem (measurableSet_coordinateCube _ _)).mono fun X hX => ⟨hT, hX⟩)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =ᵐ[
      localSpacetimeMeasure volume]
      (fun q => G (q.1, torusProjection ((1 / 100 : ℝ) • q.2)) - P * E q) := by
    filter_upwards [hboth] with q hq
    have he := periodicHalfWave_local_comparison hφ hs hzero hm hfi hsupport hh hh₁
      (by linarith [hq.1.1]) hq.1.2 hq.2
    dsimp [G, E, P]
    exact (eq_sub_iff_add_eq.mpr he.symm)
  rw [eLpNorm_congr_ae heq]
  apply (eLpNorm_sub_le hp).trans
  apply add_le_add (eLpNorm_local_torus_pullback_le G hG hp0 hptop)
  have hmul : eLpNorm (fun q => P * E q) p (localSpacetimeMeasure volume) =
      ENNReal.ofReal ‖P‖ * eLpNorm E p (localSpacetimeMeasure volume) := by
    rw [ofReal_norm]
    convert eLpNorm_const_smul P E p (localSpacetimeMeasure volume) using 1
  rw [hmul]
  calc
    _ ≤ ENNReal.ofReal ‖P‖ * (ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume) := by
      gcongr
      exact (hbound f p hp hf hsAE h hh hh₁).2
    _ = ENNReal.ofReal (‖P‖ * C * h ^ N) * eLpNorm f p volume := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg P)]
      congr 2
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      Function.support f ⊆ coordinateCube n 5 →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) p (localSpacetimeMeasure volume) ≤
        (B + ENNReal.ofReal (C * h ^ N)) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := frequencyHalfWave_local_transfer hφ hs hzero N
  refine ⟨C, hC, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hf hsf
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hinput : MemLp (torusInput f) p volume := by
    change eLpNorm (torusInput f) p volume < ⊤
    rw [eLpNorm_torusInput f hm hsf hp0 hptop]
    exact ENNReal.mul_lt_top (by finiteness) hf.eLpNorm_lt_top
  have hscale : ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
      eLpNorm (torusInput f) p volume = eLpNorm f p volume := by
    rw [eLpNorm_torusInput f hm hsf hp0 hptop, ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel (by positivity) (by finiteness), ENNReal.one_rpow, one_mul]
  calc
    _ ≤ ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
            periodicHalfWave φ h q.1 (torusInput f) q.2) p (periodicSpacetimeMeasure n) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := hb p hp hptop f hm hf hsf h hh hh₁
    _ ≤ ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          (B * eLpNorm (torusInput f) p volume) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
      gcongr
      exact hper (torusInput f) (measurable_torusInput hm) hinput
    _ = _ := by rw [mul_left_comm _ B, hscale, add_mul]

end OAI.Analysis.Fourier.WavePackets
end WrapFile0253

noncomputable section WrapFile0254
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x - integerVector k ∈ coordinateCube n r}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) :
    MeasurableSet (translatedCube n r k) :=
  (measurableSet_coordinateCube n r).preimage (by fun_prop)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_translatedCube (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ k : Fin n → ℤ, x ∈ translatedCube n (1 / 2) k := by
  refine ⟨fun i => ⌊x i + 1 / 2⌋, ?_⟩
  intro i
  change |x i - (⌊x i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
  have h₁ := Int.floor_le (x i + 1 / 2)
  have h₂ := Int.lt_floor_add_one (x i + 1 / 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_le_tsum_translatedCube {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ x, u x) ≤ ∑' k : Fin n → ℤ, ∫⁻ x in translatedCube n (1 / 2) k, u x := by
  simp_rw [← lintegral_indicator (measurableSet_translatedCube n (1 / 2) _)]
  rw [← lintegral_tsum fun k => (hu.indicator (measurableSet_translatedCube n (1 / 2) k)).aemeasurable]
  apply lintegral_mono
  intro x
  obtain ⟨k, hk⟩ := exists_translatedCube n x
  calc
    u x = (translatedCube n (1 / 2) k).indicator u x := (Set.indicator_of_mem hk _).symm
    _ ≤ ∑' j : Fin n → ℤ, (translatedCube n (1 / 2) j).indicator u x :=
      ENNReal.le_tsum (f := fun j => (translatedCube n (1 / 2) j).indicator u x) k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enlarged_cube_multiplicity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ≥0∞) :
    (∑' k : Fin n → ℤ, (translatedCube n 5 k).indicator (fun _ => a) x) ≤
      (11 : ℝ≥0∞) ^ n * a := by
  classical
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 5) (⌊x i⌋ + 5)
  have hS : ∀ k, x ∈ translatedCube n 5 k → k ∈ S := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := hk i
    change |x i - (k i : ℝ)| ≤ 5 at hi
    have hl := Int.floor_le (x i)
    have hu := Int.lt_floor_add_one (x i)
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show (⌊x i⌋ : ℝ) - 5 ≤ k i by linarith [abs_le.mp hi])
    · have hh : k i < ⌊x i⌋ + 6 := by
        exact_mod_cast (show (k i : ℝ) < (⌊x i⌋ : ℝ) + 6 by linarith [abs_le.mp hi])
      omega
  have hcard : S.card = 11 ^ n := by
    simp [S, Fintype.card_piFinset, Int.card_Icc, show ∀ z : ℤ, z + 5 + 1 - (z - 5) = 11 by omega]
  rw [tsum_eq_sum (s := S) (fun k hk => Set.indicator_of_notMem (fun hx => hk (hS k hx)) _)]
  calc
    _ ≤ ∑ k ∈ S, a := Finset.sum_le_sum fun k _ => Set.indicator_le_self _ _ x
    _ = (11 : ℝ≥0∞) ^ n * a := by simp [hcard]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsum_lintegral_enlargedCube_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    (∑' k : Fin n → ℤ, ∫⁻ x in translatedCube n 5 k, u x) ≤
      (11 : ℝ≥0∞) ^ n * ∫⁻ x, u x := by
  simp_rw [← lintegral_indicator (measurableSet_translatedCube n 5 _)]
  rw [← lintegral_tsum fun k => (hu.indicator (measurableSet_translatedCube n 5 k)).aemeasurable,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  exact enlarged_cube_multiplicity x (u x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cubeSpacetimeMeasure (n : ℕ) (k : Fin n → ℤ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume.restrict (translatedCube n (1 / 2) k))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_spacetime_le_tsum_cubes {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ q, u q ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      ∑' k : Fin n → ℤ, ∫⁻ q, u q ∂cubeSpacetimeMeasure n k := by
  rw [lintegral_prod _ hu.aemeasurable]
  calc
    _ ≤ ∫⁻ T in Set.Icc (1 : ℝ) 2,
        ∑' k : Fin n → ℤ, ∫⁻ X in translatedCube n (1 / 2) k, u (T, X) := by
      apply lintegral_mono
      intro T
      exact lintegral_le_tsum_translatedCube (hu.comp (measurable_const.prodMk measurable_id))
    _ = _ := by
      rw [lintegral_tsum]
      · congr 1
        funext k
        exact (lintegral_prod _ hu.aemeasurable).symm
      · intro k
        exact (hu.lintegral_prod_right').aemeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf, ← ENNReal.rpow_mul]
  simp [ENNReal.toReal_ne_zero.mpr ⟨hp0, hptop⟩]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_cube_bounds {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hu : Measurable u)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hlocal : ∀ k : Fin n → ℤ, eLpNorm u p (cubeSpacetimeMeasure n k) ≤
      A * eLpNorm f p (volume.restrict (translatedCube n 5 k))) :
    eLpNorm u p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hi : (∫⁻ q, ‖u q‖ₑ ^ p.toReal ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A ^ p.toReal * ((11 : ℝ≥0∞) ^ n * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ q, ‖u q‖ₑ ^ p.toReal ∂cubeSpacetimeMeasure n k :=
        lintegral_spacetime_le_tsum_cubes (hu.enorm.pow_const _)
      _ ≤ ∑' k : Fin n → ℤ,
          A ^ p.toReal * ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := by
        apply ENNReal.tsum_le_tsum
        intro k
        have he := ENNReal.rpow_le_rpow (hlocal k) hp.le
        rw [eLpNorm_rpow_eq_lintegral hp0 hptop hu.aestronglyMeasurable,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          eLpNorm_rpow_eq_lintegral hp0 hptop hf.aestronglyMeasurable] at he
        exact he
      _ = A ^ p.toReal * ∑' k : Fin n → ℤ,
          ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right
        (tsum_lintegral_enlargedCube_le (hf.enorm.pow_const _)) _
  have hroot := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hu.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf.aestronglyMeasurable]
  simpa only [mul_assoc] using hroot

end OAI.Analysis.Fourier.WavePackets
end WrapFile0254

noncomputable section WrapFile0255
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_frequencyHalfWave_spacetime {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hm : Measurable f) (hf : Integrable f) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) := by
  have he : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      (fun q => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h q.1 (q.2 - Y) * f Y) := by
    funext q
    exact (frequencyHalfWave_eq_integral_kernel hφ hs hh q.1 hf q.2).2
  rw [he]
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f := fun q :
    (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      semiclassicalWaveKernel volume φ h q.1.1 (q.1.2 - q.2) * f q.2)
  apply Measurable.stronglyMeasurable
  exact ((continuous_semiclassicalWaveKernel_spacetime hφ hs h).measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
    (hm.comp measurable_snd)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_translate {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hf : Integrable f)
    (c X : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T (fun Y => f (c + Y)) X =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f (c + X) := by
  have hshift : Integrable (fun Y => f (c + Y)) :=
    (measurePreserving_add_left volume c).integrable_comp_of_integrable hf
  rw [(frequencyHalfWave_eq_integral_kernel hφ hs hh T hshift X).2,
    (frequencyHalfWave_eq_integral_kernel hφ hs hh T hf (c + X)).2]
  refine congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ) rfl ?_
  have hi := (measurePreserving_add_left volume c).integral_comp
    (Homeomorph.addLeft c).measurableEmbedding
    (fun Y => semiclassicalWaveKernel volume φ h T (c + X - Y) * f Y)
  simpa only [add_sub_add_left_eq_sub] using hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_translatedCube {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (r : ℝ) (k : Fin n → ℤ) :
    (∫⁻ X in coordinateCube n r, u (integerVector k + X)) =
      ∫⁻ X in translatedCube n r k, u X := by
  have hi := (measurePreserving_add_left volume (integerVector k)).setLIntegral_comp_preimage_emb
    (Homeomorph.addLeft (integerVector k)).measurableEmbedding u (translatedCube n r k)
  have he : (fun X => integerVector k + X) ⁻¹' translatedCube n r k = coordinateCube n r := by
    ext X
    simp [translatedCube, add_sub_cancel_left]
  rw [he] at hi
  exact hi

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_spacetime_translate {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hu : Measurable u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (k : Fin n → ℤ) :
    eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u (q.1, integerVector k + q.2))
      p (localSpacetimeMeasure volume) = eLpNorm u p (cubeSpacetimeMeasure n k) := by
  have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u (q.1, integerVector k + q.2)) :=
    hu.comp (by fun_prop)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hu.aestronglyMeasurable,
    localSpacetimeMeasure, cubeSpacetimeMeasure,
    lintegral_prod _ (hm.enorm.pow_const _).aemeasurable,
    lintegral_prod _ (hu.enorm.pow_const _).aemeasurable]
  congr 1
  apply lintegral_congr
  intro T
  exact lintegral_translatedCube (fun X => ‖u (T, X)‖ₑ ^ p.toReal) _ k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def localizedData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (translatedCube n 5 k).indicator f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def centeredData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (coordinateCube n 5).indicator (fun X => f (integerVector k + X))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem centeredData_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (X : EuclideanSpace ℝ (Fin n)) :
    centeredData f k X = localizedData f k (integerVector k + X) := by
  classical
  by_cases hx : X ∈ coordinateCube n 5
  · have hy : integerVector k + X ∈ translatedCube n 5 k := by simpa [translatedCube] using hx
    simp only [centeredData, localizedData, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · have hy : integerVector k + X ∉ translatedCube n 5 k := by simpa [translatedCube] using hx
    simp only [centeredData, localizedData, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_centeredData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Measurable f) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (k : Fin n → ℤ) :
    eLpNorm (centeredData f k) p volume = eLpNorm f p (volume.restrict (translatedCube n 5 k)) := by
  rw [centeredData, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_coordinateCube _ _).nullMeasurableSet]
  have hm : Measurable (fun X => f (integerVector k + X)) := hf.comp (by fun_prop)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf.aestronglyMeasurable]
  congr 1
  exact lintegral_translatedCube (fun x => ‖f x‖ₑ ^ p.toReal) 5 k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i => ⌊X i + 1 / 2⌋

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_nearestCube {n : ℕ} : Measurable (@nearestCube n) := by
  apply Measurable.of_eval
  intro i
  unfold nearestCube
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mem_nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    X ∈ translatedCube n (1 / 2) (nearestCube X) := by
  intro i
  change |X i - (⌊X i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith [Int.floor_le (X i + 1 / 2)],
    by linarith [Int.lt_floor_add_one (X i + 1 / 2)]⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cubeAssembly {n : ℕ}
    (v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ := v (nearestCube q.2) q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_cubeAssembly {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, Measurable (v k)) : Measurable (cubeAssembly v) := by
  classical
  have he : cubeAssembly v = fun q => ∑' k : Fin n → ℤ,
      {q : ℝ × EuclideanSpace ℝ (Fin n) | nearestCube q.2 = k}.indicator (v k) q := by
    funext q
    rw [tsum_eq_single (nearestCube q.2)]
    · simp [cubeAssembly]
    · intro k hk
      exact Set.indicator_of_notMem (by exact Ne.symm hk) _
  rw [he]
  apply Measurable.tsum
  intro k
  exact (hv k).indicator (measurableSet_eq_fun (measurable_nearestCube.comp measurable_snd) measurable_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_cubeAssembly_le {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, Measurable (v k)) (s : ℝ) :
    (∫⁻ q, ‖cubeAssembly v q‖ₑ ^ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      ∑' k : Fin n → ℤ, ∫⁻ q, ‖v k q‖ₑ ^ s ∂cubeSpacetimeMeasure n k := by
  let W := fun k : Fin n → ℤ => fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
    {q | q.2 ∈ translatedCube n (1 / 2) k}.indicator (fun q => ‖v k q‖ₑ ^ s) q
  have hW (k) : Measurable (W k) :=
    ((hv k).enorm.pow_const _).indicator ((measurableSet_translatedCube _ _ _).preimage measurable_snd)
  have hp (q : ℝ × EuclideanSpace ℝ (Fin n)) : ‖cubeAssembly v q‖ₑ ^ s ≤ ∑' k, W k q := by
    calc
      _ = W (nearestCube q.2) q := by
        exact (Set.indicator_of_mem (show q ∈ {z : ℝ × EuclideanSpace ℝ (Fin n) |
          z.2 ∈ translatedCube n (1 / 2) (nearestCube q.2)} from mem_nearestCube q.2)
          (fun z => ‖v (nearestCube q.2) z‖ₑ ^ s)).symm
      _ ≤ _ := ENNReal.le_tsum (f := fun k => W k q) _
  apply (lintegral_mono hp).trans
  rw [lintegral_tsum fun k => (hW k).aemeasurable]
  apply le_of_eq
  congr 1
  funext k
  rw [lintegral_prod _ (hW k).aemeasurable]
  change _ = ∫⁻ q, ‖v k q‖ₑ ^ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod
    (volume.restrict (translatedCube n (1 / 2) k))
  rw [lintegral_prod _ ((hv k).enorm.pow_const _).aemeasurable]
  apply lintegral_congr
  intro T
  have he : (fun X => W k (T, X)) = (translatedCube n (1 / 2) k).indicator (fun X => ‖v k (T, X)‖ₑ ^ s) := by
    funext X
    rfl
  rw [he, lintegral_indicator (measurableSet_translatedCube _ _ _)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_cubeAssembly_le {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hv : ∀ k, Measurable (v k))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hlocal : ∀ k : Fin n → ℤ, eLpNorm (v k) p (cubeSpacetimeMeasure n k) ≤
      A * eLpNorm f p (volume.restrict (translatedCube n 5 k))) :
    eLpNorm (cubeAssembly v) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hi : (∫⁻ q, ‖cubeAssembly v q‖ₑ ^ p.toReal ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A ^ p.toReal * ((11 : ℝ≥0∞) ^ n * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ q, ‖v k q‖ₑ ^ p.toReal ∂cubeSpacetimeMeasure n k :=
        lintegral_cubeAssembly_le hv _
      _ ≤ ∑' k : Fin n → ℤ,
          A ^ p.toReal * ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := by
        apply ENNReal.tsum_le_tsum
        intro k
        have he := ENNReal.rpow_le_rpow (hlocal k) hp.le
        rw [eLpNorm_rpow_eq_lintegral hp0 hptop (hv k).aestronglyMeasurable,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          eLpNorm_rpow_eq_lintegral hp0 hptop hf.aestronglyMeasurable] at he
        exact he
      _ = A ^ p.toReal * ∑' k : Fin n → ℤ,
          ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (tsum_lintegral_enlargedCube_le (hf.enorm.pow_const _)) _
  have hroot := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop (measurable_cubeAssembly hv).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf.aestronglyMeasurable]
  simpa only [mul_assoc] using hroot

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_localizedData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Measurable f) (k : Fin n → ℤ) : Measurable (localizedData f k) :=
  hf.indicator (measurableSet_translatedCube _ _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_localizedData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume) (k : Fin n → ℤ) :
    Integrable (localizedData f k) := by
  have hL : MemLp (localizedData f k) p volume :=
    hf.indicator (measurableSet_translatedCube n 5 k).nullMeasurableSet
  have hvol : volume (translatedCube n 5 k) < ⊤ := by
    have he : volume (translatedCube n 5 k) = volume (coordinateCube n 5) := by
      exact (measurePreserving_sub_right volume (integerVector k)).measure_preimage
        (measurableSet_coordinateCube _ _).nullMeasurableSet
    rw [he, volume_coordinateCube]
    finiteness
  exact integrable_of_memLp_of_ae_support (measurableSet_translatedCube n 5 k) hvol hp hL
    (Filter.Eventually.of_forall fun X hX => Set.support_indicator_subset hX)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def nearWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ × EuclideanSpace ℝ (Fin n) → ℂ :=
  cubeAssembly fun k q => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nearWave_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      eLpNorm (nearWave φ h f) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        (B + ENNReal.ofReal (C * h ^ N)) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := local_bound_of_periodic_bound hφ hs hzero N
  refine ⟨C, hC, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hf
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hmeas (k : Fin n → ℤ) : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2) :=
    measurable_frequencyHalfWave_spacetime hφ.continuous hs hh
      (measurable_localizedData hm k) (integrable_localizedData hp hf k)
  apply eLpNorm_cubeAssembly_le hmeas hm hp0 hptop
  intro k
  have hmc : Measurable (centeredData f k) :=
    (hm.comp (by fun_prop)).indicator (measurableSet_coordinateCube n 5)
  have hpc : MemLp (centeredData f k) p volume := by
    change eLpNorm (centeredData f k) p volume < ⊤
    rw [eLpNorm_centeredData hm hp0 hptop]
    exact (hf.mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  have hc := hb p hp hptop h hh hh₁ B hper (centeredData f k) hmc hpc
    (Set.support_indicator_subset)
  rw [eLpNorm_centeredData hm hp0 hptop] at hc
  rw [← eLpNorm_spacetime_translate (hmeas k) hp0 hptop k]
  refine le_of_eq_of_le ?_ hc
  refine congrArg (fun F => eLpNorm F p _) ?_
  funext q
  have he : centeredData f k = fun X => localizedData f k (integerVector k + X) :=
    funext (centeredData_eq f k)
  rw [he]
  exact (frequencyHalfWave_translate hφ.continuous hs hh (integrable_localizedData hp hf k)
    (integerVector k) q.2 q.1).symm

end OAI.Analysis.Fourier.WavePackets
end WrapFile0255

noncomputable section WrapFile0840
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def spatialTailWeight {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖X‖) ^ (-(n + 1 : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatialTailWeight_nonneg {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    0 ≤ spatialTailWeight X := by unfold spatialTailWeight; positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_spatialTailWeight (n : ℕ) :
    Integrable (@spatialTailWeight n) := by
  apply integrable_one_add_norm
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem far_input_separation {n : ℕ} {k : Fin n → ℤ}
    {X Y : EuclideanSpace ℝ (Fin n)} (hX : X ∈ translatedCube n (1 / 2) k)
    (hY : Y ∉ translatedCube n 5 k) : 3 ≤ ‖X - Y‖ := by
  have hn : ¬ ∀ i, |Y i - (k i : ℝ)| ≤ 5 := hY
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hx := hX i
  change |X i - (k i : ℝ)| ≤ 1 / 2 at hx
  have hd : |Y i - (k i : ℝ)| ≤ |X i - Y i| + |X i - (k i : ℝ)| := by
    have he : Y i - (k i : ℝ) = -(X i - Y i) + (X i - (k i : ℝ)) := by ring
    rw [he]
    simpa only [abs_neg] using abs_add_le (-(X i - Y i)) (X i - (k i : ℝ))
  have hcoord : |X i - Y i| ≤ ‖X - Y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) i
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def farWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2 - nearWave φ h f q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_nearWave {n : ℕ} {φ f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hm : Measurable f) (hf : Integrable f) : Measurable (nearWave φ h f) := by
  apply measurable_cubeAssembly
  intro k
  exact measurable_frequencyHalfWave_spacetime hφ hs hh (measurable_localizedData hm k)
    (hf.indicator (measurableSet_translatedCube _ _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_farWave {n : ℕ} {φ f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hm : Measurable f) (hf : Integrable f) : Measurable (farWave φ h f) :=
  (measurable_frequencyHalfWave_spacetime hφ hs hh hm hf).sub
    (measurable_nearWave hφ hs hh hm hf)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem farWave_pointwise_majorant {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
      ∀ h T : ℝ, 0 < h → h ≤ 1 → 0 ≤ T → T ≤ 2 → ∀ X,
      ‖farWave φ h f (T, X)‖ₑ ≤ ENNReal.ofReal (C * h ^ N) *
        ∫⁻ Z, ENNReal.ofReal (spatialTailWeight Z) * ‖f (X - Z)‖ₑ := by
  obtain ⟨C, hC, hb⟩ := waveTail_uniform_majorant (μ := volume) hφ hzero hs N
  let P : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹
  refine ⟨‖P‖ * C, mul_nonneg (norm_nonneg P) hC, ?_⟩
  intro f hf h T hh hh₁ hT₀ hT₁ X
  let k := nearestCube X
  have hfk : Integrable (localizedData f k) := hf.indicator (measurableSet_translatedCube _ _ _)
  have hK := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).1
  have hKk := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hfk X).1
  have he : farWave φ h f (T, X) = P * ∫ Y,
      semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y) := by
    change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X - OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T (localizedData f k) X = _
    rw [(frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).2,
      (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hfk X).2]
    simp_rw [mul_sub]
    rw [integral_sub hK hKk]
    ring
  have hpoint (Y : EuclideanSpace ℝ (Fin n)) :
      ‖semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y)‖ₑ ≤
        ENNReal.ofReal (C * h ^ N) * (ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := by
    by_cases hY : Y ∈ translatedCube n 5 k
    · simp [localizedData, Set.indicator_of_mem hY]
    · have hsep := far_input_separation (mem_nearestCube X) hY
      have hnorm := hb T h hT₀ hT₁ hh hh₁ (X - Y)
      rw [waveTail, Set.indicator_of_mem
        (show X - Y ∈ {Z : EuclideanSpace ℝ (Fin n) | 3 ≤ ‖Z‖} from hsep)] at hnorm
      simp only [finrank_euclideanSpace, Fintype.card_fin] at hnorm
      have hn := ENNReal.ofReal_le_ofReal hnorm
      rw [ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N)), ofReal_norm] at hn
      simp only [localizedData, Set.indicator_of_notMem hY, sub_zero, enorm_mul]
      exact (mul_le_mul' hn (le_refl ‖f Y‖ₑ)).trans_eq (mul_assoc _ _ _)
  rw [he, enorm_mul]
  calc
    _ ≤ ‖P‖ₑ * ∫⁻ Y,
        ‖semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y)‖ₑ := by
      gcongr
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ‖P‖ₑ * (ENNReal.ofReal (C * h ^ N) *
        ∫⁻ Y, ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := by
      gcongr
      calc
        _ ≤ ∫⁻ Y, ENNReal.ofReal (C * h ^ N) *
            (ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := lintegral_mono hpoint
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      have hi := lintegral_sub_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun Z => ENNReal.ofReal (spatialTailWeight Z) * ‖f (X - Z)‖ₑ) X
      simp only [sub_sub_cancel] at hi
      rw [hi, ← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg P)]
      congr 2
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_enorm_convolution_bound {n : ℕ}
    {g f : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Measurable g) (hf : Measurable f)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : Measurable w)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hb : ∀ X, ‖g X‖ₑ ≤ A * ∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) :
    eLpNorm g p volume ≤ A * (∫⁻ Z, w Z) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
  have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hi : (∫⁻ X, ‖g X‖ₑ ^ p.toReal) ≤
      A ^ p.toReal * ((∫⁻ Z, w Z) ^ p.toReal * ∫⁻ X, ‖f X‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∫⁻ X, (A * ∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) ^ p.toReal :=
        lintegral_mono fun X => ENNReal.rpow_le_rpow (hb X) hpos.le
      _ = A ^ p.toReal * ∫⁻ X, (∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) ^ p.toReal := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
        apply lintegral_const_mul''
        fun_prop
      _ ≤ _ := mul_le_mul_right (lintegral_convolution_rpow_le hw hf.enorm hpr) _
  have hr := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hg.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop hf.aestronglyMeasurable]
  simpa only [mul_assoc] using hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem farWave_spacetime_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → Integrable f →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → ∀ h : ℝ, 0 < h → h ≤ 1 →
      eLpNorm (farWave φ h f) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := farWave_pointwise_majorant hφ hs hzero N
  let D : ℝ := ∫ Z : EuclideanSpace ℝ (Fin n), spatialTailWeight Z
  have hD : 0 ≤ D := integral_nonneg spatialTailWeight_nonneg
  have hweight : Measurable (fun Z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (spatialTailWeight Z)) := by
    unfold spatialTailWeight
    fun_prop
  have hmass : (∫⁻ Z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (spatialTailWeight Z)) =
      ENNReal.ofReal D := (ofReal_integral_eq_lintegral_ofReal (integrable_spatialTailWeight n)
        (Filter.Eventually.of_forall spatialTailWeight_nonneg)).symm
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro f hm hf p hp hptop h hh hh₁
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hg := measurable_farWave hφ.continuous hs hh hm hf
  apply eLpNorm_prod_le_of_slice_bound (by norm_num [Real.volume_Icc]) hg.aestronglyMeasurable hp0 hptop
  filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
  have he := eLpNorm_le_of_enorm_convolution_bound
    (hg.comp (measurable_const.prodMk measurable_id)) hm hweight hp hptop
    (ENNReal.ofReal (C * h ^ N)) (hb f hf h T hh hh₁ (by linarith [hT.1]) hT.2)
  rw [hmass, ← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N))] at he
  have heq : C * h ^ N * D = C * D * h ^ N := by ring
  simpa only [heq, Function.comp_def, id_eq] using he

end OAI.Analysis.Fourier.WavePackets
end WrapFile0840

noncomputable section WrapFile0841
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → Integrable f → MemLp f p volume →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2)
        p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        (B * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) + ENNReal.ofReal (C * h ^ N)) * eLpNorm f p volume := by
  obtain ⟨C₁, hC₁, hnear⟩ := nearWave_bound_of_periodic_bound hφ hs hzero N
  obtain ⟨C₂, hC₂, hfar⟩ := farWave_spacetime_bound hφ hs hzero N
  refine ⟨C₁ * 11 ^ n + C₂, add_nonneg (mul_nonneg hC₁ (by positivity)) hC₂, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hfi hf
  have ha : ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ (11 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((11 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        linarith [one_sub_inv_toReal_nonneg hp]
      _ = _ := ENNReal.rpow_one _
  have herr : ENNReal.ofReal (C₁ * h ^ N) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
      ENNReal.ofReal (C₂ * h ^ N) ≤ ENNReal.ofReal ((C₁ * 11 ^ n + C₂) * h ^ N) := by
    calc
      _ ≤ ENNReal.ofReal (C₁ * h ^ N) * (11 : ℝ≥0∞) ^ n + ENNReal.ofReal (C₂ * h ^ N) := by gcongr
      _ = _ := by
        rw [show (11 : ℝ≥0∞) ^ n = ENNReal.ofReal ((11 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (pow_nonneg hh.le N)),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hh.le N)) (by positivity))
            (mul_nonneg hC₂ (pow_nonneg hh.le N))]
        congr 1
        ring
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      nearWave φ h f + farWave φ h f := by
    funext q
    simp [farWave]
  rw [heq]
  apply (eLpNorm_add_le hp).trans
  apply (add_le_add (hnear p hp hptop h hh hh₁ B hper f hm hf)
    (hfar f hm hfi p hp hptop h hh hh₁)).trans
  calc
    _ = (B * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
        (ENNReal.ofReal (C₁ * h ^ N) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
          ENNReal.ofReal (C₂ * h ^ N))) * eLpNorm f p volume := by ring
    _ ≤ _ := mul_le_mul' (add_le_add le_rfl herr) le_rfl

end OAI.Analysis.Fourier.WavePackets
end WrapFile0841

noncomputable section WrapFile0842
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PeriodicLogarithmicRefinement : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ φ : EuclideanSpace ℝ (Fin n) → ℂ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → 0 ∉ tsupport φ →
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g →
      MemLp g (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume →
      eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
        (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) (periodicSpacetimeMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
        eLpNorm g (ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)) volume

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem one_le_criticalExponent {n : ℕ} (hn : 2 ≤ n) : 1 ≤ OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmicRefinement_of_periodic (hperiodic : PeriodicLogarithmicRefinement) :
    OAI.Analysis.Fourier.LocalSmoothing.LogarithmicRefinement := by
  intro n hn φ hφ hs hzero
  obtain ⟨C₀, hC₀, hb₀⟩ := hperiodic n hn φ hφ hs hzero
  obtain ⟨C₁, hC₁, hb₁⟩ := euclidean_bound_of_periodic_bound hφ hs hzero 0
  let C := C₀ * 11 ^ n + C₁ + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro h hh hh₁ f
  let p := ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n)
  have hp : 1 ≤ p := by
    exact_mod_cast ENNReal.ofReal_le_ofReal (one_le_criticalExponent hn)
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have he := hb₁ p hp hptop h hh hh₁
    (ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)))
    (hb₀ h hh hh₁) f f.continuous.measurable f.integrable (f.memLp p volume)
  simp only [pow_zero, mul_one] at he
  have ha : ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ (11 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((11 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        linarith [one_sub_inv_toReal_nonneg hp]
      _ = _ := ENNReal.rpow_one _
  have hlog : 0 ≤ Real.log (1 / h) := Real.log_nonneg ((le_div_iff₀ hh).mpr (by simpa using hh₁))
  have hpow : 1 ≤ (1 + Real.log (1 / h)) ^ (2 * n + 5) := one_le_pow₀ (by linarith)
  have hcoef : ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
      ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) + ENNReal.ofReal C₁ ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) := by
    calc
      _ ≤ ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5)) *
          (11 : ℝ≥0∞) ^ n + ENNReal.ofReal C₁ := by gcongr
      _ = ENNReal.ofReal (C₀ * (1 + Real.log (1 / h)) ^ (2 * n + 5) * 11 ^ n + C₁) := by
        rw [show (11 : ℝ≥0∞) ^ n = ENNReal.ofReal ((11 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hC₁]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [C]
        nlinarith [mul_nonneg hC₁ (sub_nonneg.mpr hpow)]
  have hnorm : eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h z.2 f z.1)
      p (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      ENNReal.ofReal (C * (1 + Real.log (1 / h)) ^ (2 * n + 5)) * eLpNorm f p volume := by
    have hm := measurable_frequencyHalfWave_spacetime hφ.continuous hs hh f.continuous.measurable f.integrable
    have hswap := eLpNorm_comp_measurePreserving (p := p) hm.aestronglyMeasurable
      (Measure.measurePreserving_swap (μ := (volume : Measure (Space n)))
        (ν := volume.restrict (Set.Icc (1 : ℝ) 2)))
    change eLpNorm ((fun q : ℝ × Space n => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) ∘ Prod.swap)
      p (volume.prod (volume.restrict (Set.Icc (1 : ℝ) 2))) ≤ _
    rw [hswap]
    exact he.trans (mul_le_mul' hcoef le_rfl)
  refine ⟨?_, hnorm⟩
  exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top)

end OAI.Analysis.Fourier.WavePackets
end WrapFile0842
