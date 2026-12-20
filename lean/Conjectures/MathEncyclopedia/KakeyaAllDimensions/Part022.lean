import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part010
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part013
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part014
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part015

noncomputable section WrapFile0409
noncomputable section

namespace OAI.OLinearAlgebra.Moore

open Matrix OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mulVec_right_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) (Quaternion ℝ))
    (v : Fin n → Quaternion ℝ) (q : Quaternion ℝ) :
    A *ᵥ (fun i ↦ v i * q) = fun i ↦ (A *ᵥ v) i * q := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mul_assoc, Finset.sum_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dotProduct_right_mul {n : ℕ} (u v : Fin n → Quaternion ℝ)
    (q : Quaternion ℝ) :
    u ⬝ᵥ (fun i ↦ v i * q) = (u ⬝ᵥ v) * q := by
  simp only [dotProduct, Finset.sum_mul, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outer_mulVec_orthogonal {n : ℕ} (ν v : Fin n → Quaternion ℝ)
    (hv : star ν ⬝ᵥ v = 0) : OAI.Analysis.Calculus.Quaternion.outer ν *ᵥ v = 0 := by
  funext i
  change (∑ j, (ν i * star (ν j)) * v j) = 0
  simp only [mul_assoc, ← Finset.mul_sum]
  change ν i * (star ν ⬝ᵥ v) = 0
  rw [hv, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_normal_zero_of_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (ν v : Fin n → Quaternion ℝ) (hv : v ≠ 0)
    (hAv : A *ᵥ v = 0) (horth : star ν ⬝ᵥ v = 0) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (mooreCofactor n A) ν).re = 0 := by
  have hzero (t : ℝ) : mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer ν) = 0 := by
    apply mooreDet_zero_of_kernel n _ _ v _ hv
    · change (A + t • OAI.Analysis.Calculus.Quaternion.outer ν)ᴴ = A + t • OAI.Analysis.Calculus.Quaternion.outer ν
      rw [Matrix.conjTranspose_add, quaternionMatrix_conjTranspose_real_smul,
        hA, OAI.Analysis.Calculus.Quaternion.outer_isHermitian]
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, hAv,
        outer_mulVec_orthogonal ν v horth, smul_zero, add_zero]
  have hd := hasDerivAt_mooreDet_affine A (OAI.Analysis.Calculus.Quaternion.outer ν) 0
  have hc : HasDerivAt (fun t : ℝ ↦ mooreDet n (A + t • OAI.Analysis.Calculus.Quaternion.outer ν)) 0 0 := by
    simpa only [hzero] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have he := hd.unique hc
  simp only [zero_smul, add_zero] at he
  rw [← mooreCofactor_pairing n A (OAI.Analysis.Calculus.Quaternion.outer ν) (OAI.Analysis.Calculus.Quaternion.outer_isHermitian ν),
    realTrace_mul_outer] at he
  exact he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCofactor_normal_zero_of_tangential_kernel {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : A.IsHermitian)
    (ν v : Fin n → Quaternion ℝ) (hv : v ≠ 0)
    (horth : star ν ⬝ᵥ v = 0) (q : Quaternion ℝ)
    (hAv : A *ᵥ v = fun i ↦ ν i * q) :
    (OAI.Analysis.PDE.Dirichlet.quaternionForm (mooreCofactor n A) ν).re = 0 := by
  by_cases hq : q = 0
  · apply mooreCofactor_normal_zero_of_kernel A hA ν v hv _ horth
    simpa only [hq, mul_zero, Pi.zero_def] using hAv
  · have hCV : (fun i ↦ (mooreCofactor n A *ᵥ ν) i * q) = mooreDet n A • v := by
      rw [← mulVec_right_mul, ← hAv, Matrix.mulVec_mulVec, mooreCofactor_mul A hA]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec]
    have hd := congrArg (fun w ↦ star ν ⬝ᵥ w) hCV
    rw [dotProduct_right_mul] at hd
    have hr : star ν ⬝ᵥ (mooreDet n A • v) = 0 := by
      change (∑ i, star (ν i) * (mooreDet n A • v i)) = 0
      simp only [mul_smul_comm, ← Finset.smul_sum]
      change mooreDet n A • (star ν ⬝ᵥ v) = 0
      rw [horth, smul_zero]
    rw [hr, ← quaternionForm_eq_dotProduct] at hd
    have hz := (mul_eq_zero.mp hd).resolve_right hq
    rw [hz]
    rfl

end OAI.OLinearAlgebra.Moore
end
end WrapFile0409

noncomputable section WrapFile0014
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def waveAmplitude {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (waveAmplitude φ h T) :=
  hs.mul_left

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (waveAmplitude φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (waveAmplitude φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def periodicSchwartzSymbol {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  ((hasCompactSupport_waveAmplitude hs h T).comp_smul
    (show h * (2 * Real.pi / 100) ≠ 0 by positivity)).toSchwartzMap
      ((contDiff_waveAmplitude hφ hzero h T).comp (by fun_prop))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicSchwartzSymbol_apply {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    periodicSchwartzSymbol hs hφ hzero hh T ξ =
      waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicSchwartzSymbol_integer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (k : Fin n → ℤ) :
    periodicSchwartzSymbol hs hφ hzero hh T (integerVector k) = periodicSymbol φ h T k := by
  rw [periodicSchwartzSymbol_apply]
  unfold waveAmplitude periodicSymbol periodicFrequency
  rw [← smul_smul]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicKernel_eq_inverseSymbol_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection x) =
      ∑' k : Fin n → ℤ, ((100 : ℂ) ^ n)⁻¹ *
        (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) (integerVector k + x) := by
  rw [tsum_mul_left, periodicKernel]
  congr 1
  rw [schwartz_poisson, FourierTransform.fourier_fourierInv_eq]
  apply tsum_congr
  intro k
  rw [periodicSchwartzSymbol_integer]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveFourier_integrand_identity {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) {h : ℝ} (hh : h ≠ 0) (T : ℝ)
    (X ξ : EuclideanSpace ℝ (Fin n)) :
    Complex.exp (((2 * Real.pi * ⟪ξ, (1 / 100 : ℝ) • X⟫ : ℝ) : ℂ) * Complex.I) *
        waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) =
      oscillation (euclideanWavePhase X T) h ((h * (2 * Real.pi / 100)) • ξ) *
        φ ((h * (2 * Real.pi / 100)) • ξ) := by
  unfold waveAmplitude oscillation euclideanWavePhase
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_smul_right, real_inner_comm ξ X]
  push_cast
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp [hh']
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseSymbol_eq_semiclassicalKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    ((100 : ℂ) ^ n)⁻¹ * (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T))
      ((1 / 100 : ℝ) • X) =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * semiclassicalWaveKernel volume φ h T X := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [smul_eq_mul, periodicSchwartzSymbol_apply]
  simp_rw [waveFourier_integrand_identity φ hh.ne' T X]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ)
    (h * (2 * Real.pi / 100)) (hR := by positivity)]
  simp only [semiclassicalWaveKernel, finrank_euclideanSpace, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hh', hpi]
  have hfactor : (1 / 50 : ℂ) ^ n * (100 : ℂ) ^ n = (2 : ℂ) ^ n := by
    rw [← mul_pow]
    norm_num
  linear_combination -(∫ ξ, oscillation (euclideanWavePhase X T) h ξ * φ ξ) *
    (Real.pi : ℂ) ^ n * (h : ℂ) ^ n * hfactor

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicKernel_eq_lattice_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection ((1 / 100 : ℝ) • X)) =
      ∑' k : Fin n → ℤ, (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k) := by
  rw [periodicKernel_eq_inverseSymbol_sum hs hφ hzero hh]
  apply tsum_congr
  intro k
  have hx : integerVector k + (1 / 100 : ℝ) • X =
      (1 / 100 : ℝ) • (X + (100 : ℝ) • integerVector k) := by module
  rw [hx, inverseSymbol_eq_semiclassicalKernel hs hφ hzero hh]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicKernel_eq_kernel_add_remainder {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection ((1 / 100 : ℝ) • X)) =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        (semiclassicalWaveKernel volume φ h T X + periodizationRemainder volume φ h T X) := by
  classical
  have hx (k : Fin n → ℤ) : integerVector k + (1 / 100 : ℝ) • X =
      (1 / 100 : ℝ) • (X + (100 : ℝ) • integerVector k) := by module
  have hsum : Summable (fun k : Fin n → ℤ => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k)) := by
    apply ((summable_norm_schwartz_lattice_add
      (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) ((1 / 100 : ℝ) • X)).of_norm.mul_left
        (((100 : ℂ) ^ n)⁻¹)).congr
    intro k
    rw [hx, inverseSymbol_eq_semiclassicalKernel hs hφ hzero hh]
  have hzeroEq : integerLatticeEquiv n 0 = 0 := by
    apply Subtype.ext
    ext i
    simp [integerLatticeEquiv, integerVector]
  have hz (k : Fin n → ℤ) : integerLatticeEquiv n k = 0 ↔ k = 0 := by
    rw [← hzeroEq]
    exact (integerLatticeEquiv n).injective.eq_iff
  have htail : (∑' k : Fin n → ℤ,
      if k = 0 then 0 else semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k)) =
      periodizationRemainder volume φ h T X := by
    have he := (integerLatticeEquiv n).tsum_eq (periodizationRemainderTerm volume φ h T X)
    unfold periodizationRemainder
    convert he using 1
    congr 1
    funext k
    simp only [periodizationRemainderTerm, hz]
    rfl
  rw [periodicKernel_eq_lattice_sum hs hφ hzero hh, hsum.tsum_eq_add_tsum_ite 0]
  have hvec : integerVector (0 : Fin n → ℤ) = 0 := by ext i; simp [integerVector]
  simp only [hvec, smul_zero, add_zero]
  rw [mul_add]
  congr 1
  rw [← htail, ← tsum_mul_left]
  apply tsum_congr
  intro k
  split_ifs <;> simp

end OAI.Analysis.Fourier.WavePackets
end WrapFile0014

noncomputable section WrapFile0015
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_wave_integral {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, oscillation (euclideanWavePhase X T) 1 ξ * φ (h • ξ)) =
      semiclassicalWaveKernel volume φ h T X := by
  have hp (ξ : EuclideanSpace ℝ (Fin n)) :
      oscillation (euclideanWavePhase X T) 1 ξ =
        oscillation (euclideanWavePhase X T) h (h • ξ) := by
    unfold oscillation euclideanWavePhase
    congr 2
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  simp_rw [hp]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ) h (hR := hh.le)]
  simp only [semiclassicalWaveKernel, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem wave_phase_factorization {n : ℕ} (X Y ξ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    Complex.exp (Complex.I * (⟪X, ξ⟫ : ℂ)) *
        (Complex.exp (-Complex.I * ((T * ‖ξ‖ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (⟪Y, ξ⟫ : ℂ))) =
      oscillation (euclideanWavePhase (X - Y) T) 1 ξ := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 1
  simp only [inner_sub_left, div_one]
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_eq_integral_kernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) ∧
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun q =>
    oscillation (euclideanWavePhase (X - q.2) T) 1 q.1 * φ (h • q.1) * f q.2
  have hcut : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hs.comp_smul hh.ne')
  have hosc : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      oscillation (euclideanWavePhase (X - q.2) T) 1 q.1) := by
    unfold oscillation euclideanWavePhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hcut.norm.mul_prod hf.norm).mono
      ((hosc.aestronglyMeasurable.mul hcut.aestronglyMeasurable.comp_fst).mul
        hf.aestronglyMeasurable.comp_snd)
    filter_upwards [] with q
    simp [norm_mul, norm_oscillation]
  have hinner (Y : EuclideanSpace ℝ (Fin n)) :
      (∫ ξ, G (ξ, Y)) = semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
    dsimp [G]
    rw [integral_mul_const, scaled_wave_integral φ hh]
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.angularInverse OAI.Analysis.Fourier.LocalSmoothing.angularFourier
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    congr 1
    trans ∫ ξ, ∫ Y, G (ξ, Y)
    · apply integral_congr_ae
      filter_upwards [] with ξ
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with Y
      dsimp [G]
      rw [← wave_phase_factorization X Y ξ T]
      ring
    · rw [integral_integral_swap hG]
      apply integral_congr_ae
      filter_upwards [] with Y
      exact hinner Y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_eq_complexConvolution {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X = (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      complexConvolution (semiclassicalWaveKernel volume φ h T) f volume X := by
  rw [(frequencyHalfWave_eq_integral_kernel hφ hs hh T hf X).2]
  refine congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ) rfl ?_
  simpa only [complexConvolution, sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) volume X).symm

end OAI.Analysis.Fourier.WavePackets
end WrapFile0015

noncomputable section WrapFile0016
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped RealInnerProductSpace ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_normalized_dilate_one {n : ℕ} (K : Space n → ℂ) (hK : Measurable K)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (fun x ↦ (h ^ n)⁻¹ • K (h⁻¹ • x)) 1 volume = eLpNorm K 1 volume := by
  change eLpNorm ((h ^ n)⁻¹ • (fun x ↦ K (h⁻¹ • x))) 1 volume = _
  rw [eLpNorm_const_smul, eLpNorm_dilate K hK 1 (inv_pos.mpr hh)]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one, inv_pow, inv_inv]
  rw [Real.enorm_eq_ofReal (inv_nonneg.mpr (pow_nonneg hh.le n)), ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hh.le n))]
  simp [hh.ne']

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_angularInverse {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g) := by
  change Continuous ((((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g ξ))
  exact (continuous_positive_fourier_integral hg).const_smul _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_scaled_eq_waveKernel {n : ℕ} (φ : Space n → ℂ)
    {h : ℝ} (hh : 0 < h) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ)) x =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        OAI.Analysis.Fourier.WavePackets.semiclassicalWaveKernel volume φ h 0 x := by
  rw [← OAI.Analysis.Fourier.WavePackets.scaled_wave_integral φ hh 0 x]
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
  refine congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ) rfl ?_
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp only [OAI.Analysis.Fourier.WavePackets.oscillation, OAI.Analysis.Fourier.WavePackets.euclideanWavePhase, zero_mul, sub_zero, div_one]
  rw [mul_comm (inner ℝ x ξ : ℂ) Complex.I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_zero_eq_convolution {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f x = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) f volume x := by
  rw [OAI.Analysis.Fourier.WavePackets.frequencyHalfWave_eq_complexConvolution hφ hc hh 0 hf]
  simp only [OAI.Analysis.Fourier.WavePackets.complexConvolution, angularInverse_scaled_eq_waveKernel φ hh,
    mul_assoc, integral_const_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_angularInverse_dilate_one {n : ℕ} {φ : Space n → ℂ}
    (hφ : Integrable φ) {h : ℝ} (hh : 0 < h) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) 1 volume =
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume := by
  have heq : OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ)) =
      fun x ↦ (h ^ n)⁻¹ • OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ (h⁻¹ • x) :=
    funext (angularInverse_dilate φ hh)
  rw [heq]
  exact eLpNorm_normalized_dilate_one _ (continuous_angularInverse hφ).measurable hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_frequencyHalfWave_zero_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f p volume := by
  have hφint : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hscaled : Integrable (fun ξ ↦ φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have heq : OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ φ (h • ξ))) f volume := by
    funext x
    exact frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [heq, ← eLpNorm_angularInverse_dilate_one hφint hh]
  exact OAI.Analysis.Fourier.WavePackets.eLpNorm_complexConvolution_le
    (continuous_angularInverse hscaled).aestronglyMeasurable hf.aestronglyMeasurable hp hp_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_angularInverse_L1 {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {n : ℕ} {K : Set Q} {S : Set (Space n)} (hK : IsCompact K) (hS : IsCompact S)
    {a : Q × Space n → ℂ} (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K,
      Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) ∧
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ a (q, ξ))) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨B, hB, hb⟩ := uniform_fourier_integral_L1 hK hS ha hs
  let κ : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hκ : 0 ≤ κ := by dsimp [κ]; positivity
  refine ⟨κ * B, mul_nonneg hκ hB, ?_⟩
  intro q hq
  obtain ⟨hi, hn⟩ := hb q hq
  refine ⟨hi.smul κ, ?_⟩
  change eLpNorm (κ • (fun x : Space n ↦ ∫ ξ,
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * a (q, ξ))) 1 volume ≤ _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hκ,
    eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, ENNReal.ofReal_mul hκ]
  gcongr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_frequencyHalfWave_zero_bound {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] {n : ℕ} {K : Set Q} {S : Set (Space n)}
    (hK : IsCompact K) (hS : IsCompact S) {a : Q × Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Set.univ ×ˢ S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ∀ h : ℝ, 0 < h → ∀ f : Space n → ℂ,
      Integrable f → ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ a (q, ξ)) h 0 f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hc⟩ := uniform_angularInverse_L1 hK hS ha hs
  refine ⟨C, hC, ?_⟩
  intro q hq h hh f hf p hp hptop
  have hcont : Continuous (fun ξ ↦ a (q, ξ)) :=
    ha.continuous.comp (continuous_const.prodMk continuous_id)
  have hcompact : HasCompactSupport (fun ξ ↦ a (q, ξ)) := by
    apply hS.of_isClosed_subset (isClosed_tsupport _)
    intro ξ hξ
    exact (hs (tsupport_comp_subset_preimage a
      (continuous_const.prodMk continuous_id) hξ)).2
  exact (eLpNorm_frequencyHalfWave_zero_le hcont hcompact hh hf hp hptop).trans
    (mul_le_mul' (hc q hq).2 le_rfl)

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0016

noncomputable section WrapFile0106
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_integral_pairing {n : ℕ} (g : Space n → ℂ)
    (hg : Integrable g) (φ : SchwartzMap (Space n) ℂ) :
    (∫ ξ, (𝓕 φ) ξ * g ξ) = ∫ x, φ x * (𝓕 g) x := by
  have hL : (innerₗ (Space n)).flip = innerₗ (Space n) := by
    ext x y
    simp []
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := innerₗ (Space n))
    (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner φ.integrable hg
  rw [hL] at h
  have hφ (ξ : Space n) : (𝓕 φ) ξ = (𝓕 (φ : Space n → ℂ)) ξ :=
    congrFun (SchwartzMap.fourier_coe φ) ξ
  simp_rw [hφ]
  change (∫ ξ, VectorFourier.fourierIntegral Real.fourierChar volume
    (innerₗ (Space n)) φ ξ * g ξ) =
    ∫ x, φ x * VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ (Space n)) g x
  simpa only [smul_eq_mul] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierL2_integral_pairing {n : ℕ} (g : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (φ : SchwartzMap (Space n) ℂ) :
    (∫ x, φ x * ((Lp.fourierTransformₗᵢ (Space n) ℂ) g) x) =
      ∫ ξ, (𝓕 φ) ξ * g ξ := by
  have h := congrArg (fun T : TemperedDistribution (Space n) ℂ ↦ T φ)
    (Lp.fourier_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  exact h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierL2_coe {n : ℕ} (g : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hg : Integrable (g : Space n → ℂ)) :
    (fun x ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ) g) x) =ᵐ[volume]
      𝓕 (g : Space n → ℂ) := by
  have hc : Continuous (𝓕 (g : Space n → ℂ)) := by
    rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hg)]
    exact (Real.Lp.fourierTransform _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp ((Lp.fourierTransformₗᵢ (Space n) ℂ) g)).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro ψ hψ hsψ
  have hsc : HasCompactSupport (Complex.ofRealCLM ∘ ψ) := hsψ.comp_left rfl
  have hdiff : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ ψ) := by fun_prop
  let φ := hsc.toSchwartzMap hdiff
  have h := (fourierL2_integral_pairing g φ).trans
    (fourier_integral_pairing (g : Space n → ℂ) hg φ)
  simpa [φ, Complex.real_smul] using h

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0106

noncomputable section WrapFile0107
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_fourier_of_integrable {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact (Real.Lp.fourierTransform _).continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_toLp_ae {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    (fun ξ ↦ ((Lp.fourierTransformₗᵢ (Space n) ℂ) (hf2.toLp f)) ξ) =ᵐ[volume] 𝓕 f := by
  have hc := hf2.coeFn_toLp
  have hi : Integrable ((hf2.toLp f) : Space n → ℂ) := hf.congr hc.symm
  exact (fourierL2_coe _ hi).trans (Filter.Eventually.of_forall
    (fun ξ ↦ Real.fourier_congr_ae hc ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierMultiplierL2_coe {n : ℕ} {m f : Space n → ℂ}
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f) (hf2 : MemLp f 2)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) (hf2.toLp f)) ξ) 2) :
    (fun x ↦ (OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m (hf2.toLp f) hmf) x) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hmf.toLp _
  have he : (g : Space n → ℂ) =ᵐ[volume] (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
    filter_upwards [hmf.coeFn_toLp, fourier_toLp_ae hf hf2] with ξ hξ hF
    exact hξ.trans (congrArg (m ξ * ·) hF)
  have hi : Integrable (fun ξ ↦ m ξ * (𝓕 f) ξ) :=
    (hm.mul (continuous_fourier_of_integrable hf)).integrable_of_hasCompactSupport hc.mul_right
  have hg : Integrable (g : Space n → ℂ) := hi.congr he.symm
  exact (OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg).trans
    (Filter.Eventually.of_forall (fun x ↦ Real.fourierInv_congr_ae he x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem frequencyHalfWave_zero_eq_fourierInv {n : ℕ} (χ : Space n → ℂ) (h : ℝ)
    (f : Space n → ℂ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ h 0 f =
      𝓕⁻ (fun ξ ↦ χ (h • ((2 * Real.pi) • ξ)) * (𝓕 f) ξ) := by
  funext x
  unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
    one_mul, OAI.Analysis.Fourier.Wave.angularFourier_scaled]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierMultiplierL2_coe_repr {n : ℕ} {m f : Space n → ℂ} (u : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hu : (u : Space n → ℂ) =ᵐ[volume] f)
    (hm : Continuous m) (hc : HasCompactSupport m) (hf : Integrable f)
    (hmf : MemLp (fun ξ ↦ m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) u) ξ) 2) :
    (fun x ↦ (OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m u hmf) x) =ᵐ[volume]
      𝓕⁻ (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
  have hF := (fourierL2_coe u (hf.congr hu.symm)).trans
    (Filter.Eventually.of_forall (fun ξ ↦ Real.fourier_congr_ae hu ξ))
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hmf.toLp _
  have he : (g : Space n → ℂ) =ᵐ[volume] (fun ξ ↦ m ξ * (𝓕 f) ξ) := by
    filter_upwards [hmf.coeFn_toLp, hF] with ξ hξ hFξ
    exact hξ.trans (congrArg (m ξ * ·) hFξ)
  have hi : Integrable (fun ξ ↦ m ξ * (𝓕 f) ξ) :=
    (hm.mul (continuous_fourier_of_integrable hf)).integrable_of_hasCompactSupport hc.mul_right
  have hg : Integrable (g : Space n → ℂ) := hi.congr he.symm
  exact (OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg).trans
    (Filter.Eventually.of_forall (fun x ↦ Real.fourierInv_congr_ae he x))

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0107

noncomputable section WrapFile0017
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) (z : ℝ × Space n) : ℂ :=
  ((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) * χ z.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_annularSobolevSymbol {n : ℕ} (χ : Space n → ℂ) (σ : ℝ) :
    tsupport (annularSobolevSymbol χ σ) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial, ?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : ℝ × Space n ↦
      (((z.1 ^ 2 + ‖z.2‖ ^ 2) ^ (σ / 2) : ℝ) : ℂ)) hz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_annularSobolevSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) (σ : ℝ) :
    ContDiff ℝ ∞ (annularSobolevSymbol χ σ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hx : z.2 ≠ 0 := by intro h; exact hzero (h ▸ hz)
    have hpos : 0 < z.1 ^ 2 + ‖z.2‖ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    have hb : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦ z.1 ^ 2 + ‖z.2‖ ^ 2) z :=
      (contDiffAt_fst.pow 2).add (ContDiffAt.norm_sq (𝕜 := ℝ) contDiffAt_snd)
    have hp := hb.rpow_const_of_ne (p := σ / 2) hpos.ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z hp).mul (hχ.contDiffAt.comp z contDiffAt_snd)
  · have hnear := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto (continuous_snd.tendsto z)
    have heq : annularSobolevSymbol χ σ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [hnear] with q hq
      change χ q.2 = 0 at hq
      simp [annularSobolevSymbol, hq]
    exact contDiffAt_const.congr_of_eventuallyEq heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularSobolevSymbol_kernel_L1_uniform {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      Integrable (fun x : Space n ↦ ∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        annularSobolevSymbol χ σ (τ, ξ)) ∧
      (∫ x : Space n, ‖∫ ξ, Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) *
        annularSobolevSymbol χ σ (τ, ξ)‖) ≤ C :=
  uniform_fourier_integral_L1 isCompact_Icc hc (contDiff_annularSobolevSymbol hχ hzero σ)
    (tsupport_annularSobolevSymbol χ σ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annularSobolevSymbol_scaling {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (ξ : Space n) :
    annularSobolevSymbol χ σ (h, h • ξ) =
      (h ^ σ : ℝ) * ((1 + ‖ξ‖ ^ 2) ^ (σ / 2) : ℝ) * χ (h • ξ) := by
  have hs : h ^ 2 + ‖h • ξ‖ ^ 2 = h ^ 2 * (1 + ‖ξ‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    ring
  have hp : (h ^ 2 : ℝ) ^ (σ / 2) = h ^ σ := by
    rw [← Real.rpow_natCast_mul hh.le]
    congr 1
    ring
  simp only [annularSobolevSymbol, hs,
    Real.mul_rpow (sq_nonneg h) (show 0 ≤ 1 + ‖ξ‖ ^ 2 by positivity), hp,
    Complex.ofReal_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem besselPotential_eq_annular_multiplier {n : ℕ} (χ : Space n → ℂ) (σ : ℝ)
    {h : ℝ} (hh : 0 < h) (f : Space n → ℂ)
    (hcut : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f x = h ^ (-σ) •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ annularSobolevSymbol χ σ (h, ξ)) h 0 f x := by
  simp only [OAI.Analysis.Fourier.LocalSmoothing.besselPotential, OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave, zero_mul, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, one_mul]
  rw [← angularInverse_smul_real]
  congr 1
  funext ξ
  by_cases hz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 0
  · simp [hz]
  rw [annularSobolevSymbol_scaling χ σ hh, hcut ξ hz, mul_one]
  simp only [Complex.real_smul]
  rw [Real.rpow_neg hh.le]
  have hn : h ^ σ ≠ 0 := (Real.rpow_pos_of_pos hh σ).ne'
  simp only [Complex.ofReal_inv]
  field_simp [hn]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annular_besselPotential_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ f : Space n → ℂ,
      Integrable f → (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) p volume ≤
        ENNReal.ofReal (C * h ^ (-σ)) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (contDiff_annularSobolevSymbol hχ hzero σ) (tsupport_annularSobolevSymbol χ σ)
  refine ⟨C, hC, ?_⟩
  intro h hh hone f hf hcut p hp hptop
  have heq : OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f = h ^ (-σ) •
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ annularSobolevSymbol χ σ (h, ξ)) h 0 f :=
    funext (besselPotential_eq_annular_multiplier χ σ hh f hcut)
  rw [heq, eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.rpow_nonneg hh.le _)]
  calc
    _ ≤ ENNReal.ofReal (h ^ (-σ)) * (ENNReal.ofReal C * eLpNorm f p volume) :=
      mul_le_mul' le_rfl (hb h ⟨hh.le, hone⟩ h hh f hf p hp hptop)
    _ = _ := by rw [ENNReal.ofReal_mul hC]; ac_rfl

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0017

noncomputable section WrapFile1168
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ae_fourierInv_fourier {d : ℕ} {f : Space d → ℂ}
    (hf : Integrable f) (hf₂ : MemLp f 2) (hF : Integrable (𝓕 f)) :
    f =ᵐ[volume] 𝓕⁻ (𝓕 f) := by
  let u : OAI.Analysis.Fourier.Wave.WaveL2 d := hf₂.toLp f
  let F : OAI.Analysis.Fourier.Wave.WaveL2 d := (Lp.fourierTransformₗᵢ (Space d) ℂ) u
  have hFAE : (F : Space d → ℂ) =ᵐ[volume] 𝓕 f :=
    OAI.Analysis.Fourier.BochnerRiesz.fourier_toLp_ae hf hf₂
  have hFi : Integrable (F : Space d → ℂ) := hF.congr hFAE.symm
  have hInv := OAI.Analysis.Fourier.Wave.inverseFourierL2_coe F hFi
  have hInv' : (u : Space d → ℂ) =ᵐ[volume] 𝓕⁻ (F : Space d → ℂ) := by
    simpa only [F, LinearIsometryEquiv.symm_apply_apply] using hInv
  exact hf₂.coeFn_toLp.symm.trans (hInv'.trans
    (Eventually.of_forall fun x ↦ Real.fourierInv_congr_ae hFAE x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_representative_of_fourier_moments {d : ℕ} {N : ℕ∞}
    {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    (hF : ∀ k : ℕ, k ≤ N → Integrable (fun ξ ↦ ‖ξ‖ ^ k * ‖𝓕 f ξ‖)) :
    ∃ g : Space d → ℂ, ContDiff ℝ N g ∧ f =ᵐ[volume] g := by
  refine ⟨𝓕⁻ (𝓕 f), ?_, ?_⟩
  · have hc : ContDiff ℝ N (𝓕 (𝓕 f)) := Real.contDiff_fourier hF
    have heq : 𝓕⁻ (𝓕 f) = fun x ↦ 𝓕 (𝓕 f) (-x) := by
      funext x
      exact Real.fourierInv_eq_fourier_neg _ _
    rw [heq]
    exact hc.comp contDiff_neg
  · have hFi : Integrable (𝓕 f) := by
      apply (integrable_norm_iff (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).aestronglyMeasurable).mp
      simpa only [pow_zero, one_mul] using hF 0 (by simp)
    exact ae_fourierInv_fourier hf hf₂ hFi

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1168

noncomputable section WrapFile0024
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def shortTimeWaveSymbol {n : ℕ} (χ : Space n → ℂ) (z : ℝ × Space n) : ℂ :=
  Complex.exp (-Complex.I * (z.1 * ‖z.2‖ : ℝ)) * χ z.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_shortTimeWaveSymbol {n : ℕ} (χ : Space n → ℂ) :
    tsupport (shortTimeWaveSymbol χ) ⊆ Set.univ ×ˢ tsupport χ := by
  intro z hz
  refine ⟨trivial, ?_⟩
  exact tsupport_comp_subset_preimage χ continuous_snd
    (tsupport_mul_subset_right (f := fun z : ℝ × Space n ↦
      Complex.exp (-Complex.I * (z.1 * ‖z.2‖ : ℝ))) hz)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_shortTimeWaveSymbol {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ContDiff ℝ ∞ (shortTimeWaveSymbol χ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.2 ∈ tsupport χ
  · have hx : z.2 ≠ 0 := by intro h; exact hzero (h ▸ hz)
    have hn : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦ ‖z.2‖) z :=
      ContDiffAt.norm (𝕜 := ℝ) contDiffAt_snd hx
    have hr := contDiffAt_fst.mul hn
    have hp : ContDiffAt ℝ ∞ (fun z : ℝ × Space n ↦
        -Complex.I * (z.1 * ‖z.2‖ : ℝ)) z :=
      contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hr)
    exact (Complex.contDiff_exp.contDiffAt.comp z hp).mul
      (hχ.contDiffAt.comp z contDiffAt_snd)
  · have hnear := (notMem_tsupport_iff_eventuallyEq.mp hz).comp_tendsto (continuous_snd.tendsto z)
    have heq : shortTimeWaveSymbol χ =ᶠ[𝓝 z] (fun _ ↦ 0) := by
      filter_upwards [hnear] with q hq
      change χ q.2 = 0 at hq
      simp [shortTimeWaveSymbol, hq]
    exact contDiffAt_const.congr_of_eventuallyEq heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWave_eq_shortTime_multiplier {n : ℕ} (χ : Space n → ℂ)
    {h : ℝ} (hh : 0 < h) (τ : ℝ) (f : Space n → ℂ)
    (hcut : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (τ * h) f =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ ↦ shortTimeWaveSymbol χ (τ, ξ)) h 0 f := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  by_cases hz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 0
  · simp [hz]
  have he : τ * ‖h • ξ‖ = τ * h * ‖ξ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    ring
  simp [shortTimeWaveSymbol, he, hcut ξ hz]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shortTime_annular_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → ∀ τ ∈ Set.Icc (-2 : ℝ) 2,
      ∀ f : Space n → ℂ, Integrable f →
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      ∀ p : ℝ≥0∞, 1 ≤ p → p ≠ ⊤ →
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (τ * h) f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := uniform_frequencyHalfWave_zero_bound isCompact_Icc hc
    (contDiff_shortTimeWaveSymbol hχ hzero) (tsupport_shortTimeWaveSymbol χ)
  refine ⟨C, hC, ?_⟩
  intro h hh τ hτ f hf hcut p hp hptop
  rw [halfWave_eq_shortTime_multiplier χ hh τ f hcut]
  exact hb τ hτ h hh f hf p hp hptop

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0024

noncomputable section WrapFile0025
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_enorm_rpow_eq_eLpNorm_pow {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_prod_le_of_section_bound {n : ℕ} {F : Space n × ℝ → ℂ}
    (hF : Continuous F) {ν : Measure ℝ} [SFinite ν] {p : ℝ} (hp : 0 < p)
    {B : ℝ≥0∞} (hb : ∀ᵐ t ∂ν, eLpNorm (fun x ↦ F (x, t)) (ENNReal.ofReal p) volume ≤ B) :
    eLpNorm F (ENNReal.ofReal p) (volume.prod ν) ≤ ν Set.univ ^ (1 / p) * B := by
  have hmeas : AEMeasurable (fun z ↦ ‖F z‖ₑ ^ p) (volume.prod ν) :=
    hF.measurable.enorm.aemeasurable.pow_const p
  have hi : (∫⁻ z, ‖F z‖ₑ ^ p ∂volume.prod ν) ≤ ν Set.univ * B ^ p := by
    rw [lintegral_prod_symm _ hmeas]
    calc
      _ ≤ ∫⁻ t, B ^ p ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hb] with t ht
        have hm : AEStronglyMeasurable (fun x : Space n ↦ F (x, t)) volume :=
          (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        rw [lintegral_enorm_rpow_eq_eLpNorm_pow hm hp]
        exact ENNReal.rpow_le_rpow ht hp.le
      _ = _ := by simp [mul_comm]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
    hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  calc
    _ ≤ (ν Set.univ * B ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem shortTime_annular_slab {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h r : ℝ, 0 < r → r ≤ h →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (C * r ^ (1 / p)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := shortTime_annular_bound hχ hc hzero
  refine ⟨C, hC, ?_⟩
  intro h r hr hrh f hcut
  have hh : 0 < h := lt_of_lt_of_le hr hrh
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpone : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hb' : ∀ᵐ t ∂volume.restrict (Set.Icc r (2 * r)),
      eLpNorm (fun x ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht' : t / h ∈ Set.Icc (-2 : ℝ) 2 := by
      constructor
      · apply (le_div_iff₀ hh).mpr
        nlinarith [ht.1]
      · apply (div_le_iff₀ hh).mpr
        nlinarith [ht.2]
    simpa only [div_mul_cancel₀ _ hh.ne'] using
      hb h hh (t / h) ht' f f.integrable hcut _ hpone ENNReal.ofReal_ne_top
  have H := eLpNorm_prod_le_of_section_bound (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f) hp0 hb'
  have hv : volume.restrict (Set.Icc r (2 * r)) Set.univ = ENNReal.ofReal r := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    congr 1
    ring
  rw [hv, ENNReal.ofReal_rpow_of_pos hr] at H
  simpa only [timeSlabMeasure, ENNReal.ofReal_mul hC, mul_assoc, mul_comm, mul_left_comm] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0025

noncomputable section WrapFile0023
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_annular_unit (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := hls n hn p ε hp (Or.inl hε)
  obtain ⟨B, hB, hb⟩ := annular_besselPotential_bound hχ hc hzero (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)
  refine ⟨A * (B + 1), mul_pos hA (by linarith), ?_⟩
  intro h hh hone f hcut
  have hpone : 1 ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  calc
    _ ≤ ENNReal.ofReal A * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) f)
        (ENNReal.ofReal p) volume := (ha f).2.2
    _ ≤ ENNReal.ofReal A * (ENNReal.ofReal (B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume) :=
      mul_le_mul' le_rfl (hb h hh hone f f.integrable hcut _ hpone ENNReal.ofReal_ne_top)
    _ = ENNReal.ofReal (A * B * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
      rw [ENNReal.ofReal_mul (mul_nonneg hA.le hB),
        ENNReal.ofReal_mul hB, ENNReal.ofReal_mul hA.le]
      ac_rfl
    _ ≤ _ := by gcongr; linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_annular_slab (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h r : ℝ, 0 < h → h ≤ r →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (C * r ^ (1 / p) * (h / r) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC, hb⟩ := localSmoothing_annular_unit hls hn hχ hc hzero hp hε
  refine ⟨C, hC, ?_⟩
  intro h r hh hhr f hcut
  have hr : 0 < r := lt_of_lt_of_le hh hhr
  let g := schwartzDilate r hr.ne' f
  have hcutg : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ ≠ 0 → χ ((h / r) • ξ) = 1 := by
    intro ξ hξ
    have hnz : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (r⁻¹ • ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (r • x)) ξ = 0
      rw [angularFourier_dilate f hr, hz, smul_zero]
    simpa only [smul_smul, div_eq_mul_inv] using hcut (r⁻¹ • ξ) hnz
  have hg := hb (h / r) (div_pos hh hr) ((div_le_one hr).mpr hhr) g hcutg
  have heq : (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 g z.1) =
      (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (r * z.2) f (r • z.1)) := by
    funext z
    exact halfWaveIntegral_dilate f hr z.2 z.1
  rw [heq, eLpNorm_spacetime_dilate _ (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f).measurable _ hr,
    eLpNorm_schwartzDilate f _ hr] at hg
  simp only [ENNReal.toReal_ofReal (show 0 ≤ p by linarith)] at hg
  let D : ℝ≥0∞ := ENNReal.ofReal ((r ^ (n + 1))⁻¹) ^ (1 / p)
  have hD : D ≠ 0 := by dsimp [D]; positivity
  have hDt : D ≠ ⊤ := by dsimp [D]; finiteness
  apply (ENNReal.mul_le_mul_iff_right hD hDt).mp
  calc
    _ ≤ ENNReal.ofReal (C * (h / r) ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        (ENNReal.ofReal ((r ^ n)⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume) := hg
    _ = _ := by
      rw [ENNReal.ofReal_mul (mul_nonneg hC.le (Real.rpow_nonneg hr.le _)),
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_mul hC.le]
      rw [← spacetime_dilation_factor hr (1 / p)]
      dsimp [D]
      ac_rfl

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0023

noncomputable section WrapFile0026
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def weightedTimeFunction {n : ℕ} (M : ℝ) (F : Space n × ℝ → ℂ) (z : Space n × ℝ) : ℂ :=
  (1 + |z.2|) ^ (-M) • F z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_weightedTimeFunction {n : ℕ} (M : ℝ) {F : Space n × ℝ → ℂ}
    (hF : Continuous F) : Continuous (weightedTimeFunction M F) := by
  unfold weightedTimeFunction
  change Continuous ((fun z : Space n × ℝ ↦ (1 + |z.2|) ^ (-M)) • F)
  apply Continuous.smul _ hF
  apply Continuous.rpow_const (by fun_prop)
  intro z
  exact Or.inl (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weightedTimeFunction_slab_bound {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Continuous F)
    {M r : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (p : ℝ≥0∞) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      ENNReal.ofReal ((1 + r) ^ (-M)) * eLpNorm F p (timeSlabMeasure n r) := by
  have hmem : ∀ᵐ z : Space n × ℝ ∂timeSlabMeasure n r, z.2 ∈ Set.Icc r (2 * r) := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
  have hcomp : eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      eLpNorm (((1 + r) ^ (-M)) • F) p (timeSlabMeasure n r) := by
    apply eLpNorm_mono_ae (continuous_weightedTimeFunction M hF).aestronglyMeasurable
    filter_upwards [hmem] with z hz
    have hbase : 1 + r ≤ 1 + |z.2| := add_le_add le_rfl (hz.1.trans (le_abs_self _))
    have hb := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < 1 + r) hbase (neg_nonpos.mpr hM)
    simp only [weightedTimeFunction, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + |z.2|) (-M)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + r) (-M))]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  simpa only [eLpNorm_const_smul,
    Real.enorm_eq_ofReal (Real.rpow_nonneg (by linarith : 0 ≤ 1 + r) (-M))] using hcomp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_small_slab_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {M r q σ : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hrone : r ≤ 1) {p : ℝ≥0∞} {B : ℝ≥0∞}
    (hb : eLpNorm F p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q * (max 1 r) ^ σ) * B) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q) * B := by
  have hw : ENNReal.ofReal ((1 + r) ^ (-M)) ≤ 1 := by
    apply ENNReal.ofReal_le_one.mpr
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (neg_nonpos.mpr hM)
  simp only [max_eq_left hrone, Real.one_rpow, mul_one] at hb
  exact (weightedTimeFunction_slab_bound F hF hM hr p).trans
    (by simpa only [one_mul] using mul_le_mul' hw hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_large_slab_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {M r q σ : ℝ} (hM : 0 ≤ M) (hrone : 1 ≤ r) {p : ℝ≥0∞} {B : ℝ≥0∞}
    (hb : eLpNorm F p (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ q * (max 1 r) ^ σ) * B) :
    eLpNorm (weightedTimeFunction M F) p (timeSlabMeasure n r) ≤
      ENNReal.ofReal (r ^ (q + σ - M)) * B := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one hrone
  have hw : ENNReal.ofReal ((1 + r) ^ (-M)) ≤ ENNReal.ofReal (r ^ (-M)) := by
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow_of_nonpos hr (by linarith) (neg_nonpos.mpr hM)
  simp only [max_eq_right hrone, ← Real.rpow_add hr] at hb
  refine (weightedTimeFunction_slab_bound F hF hM hr p).trans ((mul_le_mul' hw hb).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  congr 3
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_all_positive_slabs (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h r : ℝ, 0 < h → h ≤ 1 → 0 < r →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal ((C * r ^ (1 / p) * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        (max 1 r) ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_annular_slab hls hn hχ hc hzero hp hε
  obtain ⟨B, hB, hb⟩ := shortTime_annular_slab hχ hc hzero (show 1 ≤ p by linarith)
  refine ⟨A + B + 1, by linarith, ?_⟩
  intro h r hh hone hr f hcut
  let σ := OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε
  have hσ : 0 ≤ σ := add_nonneg (le_max_left _ _) hε.le
  by_cases hhr : h ≤ r
  · refine (ha h r hh hhr f hcut).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    change A * r ^ (1 / p) * (h / r) ^ (-σ) ≤
      (A + B + 1) * r ^ (1 / p) * h ^ (-σ) * (max 1 r) ^ σ
    rw [Real.div_rpow hh.le hr.le, Real.rpow_neg hr.le, div_inv_eq_mul]
    calc
      _ = A * r ^ (1 / p) * h ^ (-σ) * r ^ σ := by ring
      _ ≤ _ := by gcongr; linarith; exact le_max_right 1 r
  · refine (hb h r hr (le_of_not_ge hhr) f hcut).trans ?_
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have hrone : r ≤ 1 := (le_of_not_ge hhr).trans hone
    have hpow : 1 ≤ h ^ (-σ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hone (neg_nonpos.mpr hσ)
    change B * r ^ (1 / p) ≤ (A + B + 1) * r ^ (1 / p) * h ^ (-σ) * (max 1 r) ^ σ
    rw [max_eq_left hrone, Real.one_rpow, mul_one]
    calc
      _ ≤ (A + B + 1) * r ^ (1 / p) := by gcongr; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0026

noncomputable section WrapFile1171
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_moment_of_polynomial_decay {d k m : ℕ} {F : Space d → ℂ}
    (hF : AEStronglyMeasurable F) {C : ℝ} (_ : 0 ≤ C)
    (hk : d + m < k)
    (hbound : ∀ ξ, (1 + ‖ξ‖) ^ k * ‖F ξ‖ ≤ C) :
    Integrable (fun ξ ↦ ‖ξ‖ ^ m * ‖F ξ‖) := by
  have hdim : (Module.finrank ℝ (Space d) : ℝ) < (k : ℝ) - m := by
    have hcast : (d : ℝ) + m < k := by exact_mod_cast hk
    simpa only [Space, finrank_euclideanSpace, Fintype.card_fin] using (lt_sub_iff_add_lt.mpr hcast)
  have hw : Integrable (fun ξ : Space d ↦ C * (1 + ‖ξ‖) ^ (-((k : ℝ) - m))) :=
    (integrable_one_add_norm (μ := volume) hdim).const_mul C
  apply hw.mono' ((continuous_norm.pow m).aestronglyMeasurable.mul hF.norm)
  exact Eventually.of_forall fun ξ ↦ by
    have hb : 0 < 1 + ‖ξ‖ := by positivity
    have hbp : 0 < (1 + ‖ξ‖) ^ k := pow_pos hb k
    have hdiv : ‖F ξ‖ ≤ C / (1 + ‖ξ‖) ^ k := by
      apply (le_div_iff₀ hbp).mpr
      simpa only [mul_comm] using hbound ξ
    have hm : ‖ξ‖ ^ m ≤ (1 + ‖ξ‖) ^ m := by
      apply pow_le_pow_left₀ (norm_nonneg ξ)
      linarith
    have hpow : (1 + ‖ξ‖) ^ (-((k : ℝ) - m)) =
        (1 + ‖ξ‖) ^ m / (1 + ‖ξ‖) ^ k := by
      rw [neg_sub, Real.rpow_sub hb, Real.rpow_natCast, Real.rpow_natCast]
    calc
      ‖‖ξ‖ ^ m * ‖F ξ‖‖ = ‖ξ‖ ^ m * ‖F ξ‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (1 + ‖ξ‖) ^ m * (C / (1 + ‖ξ‖) ^ k) :=
        mul_le_mul hm hdiv (norm_nonneg _) (by positivity)
      _ = C * (1 + ‖ξ‖) ^ (-((k : ℝ) - m)) := by rw [hpow]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_contDiff_representative_of_polynomial_fourier_decay {d k q : ℕ}
    {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    {C : ℝ} (hC : 0 ≤ C) (hk : d + q < k)
    (hbound : ∀ ξ, (1 + ‖ξ‖) ^ k * ‖𝓕 f ξ‖ ≤ C) :
    ∃ g : Space d → ℂ, ContDiff ℝ q g ∧ f =ᵐ[volume] g := by
  apply exists_contDiff_representative_of_fourier_moments (N := q) hf hf₂
  intro m hm
  have hm' : m ≤ q := by exact_mod_cast hm
  exact integrable_moment_of_polynomial_decay
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_fourier_of_integrable hf).aestronglyMeasurable hC (by omega) hbound

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C2_representative_of_polynomial_fourier_decay {d k : ℕ}
    {f : Space d → ℂ} (hf : Integrable f) (hf₂ : MemLp f 2)
    {C : ℝ} (hC : 0 ≤ C) (hk : d + 2 < k)
    (hbound : ∀ ξ, (1 + ‖ξ‖) ^ k * ‖𝓕 f ξ‖ ≤ C) :
    ∃ g : Space d → ℂ, ContDiff ℝ 2 g ∧ f =ᵐ[volume] g :=
  exists_contDiff_representative_of_polynomial_fourier_decay hf hf₂ hC hk hbound

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1171

noncomputable section WrapFile0027
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smallTimeRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def largeTimeRadius (k : ℕ) : ℝ := (2 : ℝ) ^ k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positive_time_dyadic_cover :
    Ioi (0 : ℝ) ⊆ (⋃ k : ℕ, Icc (smallTimeRadius k) (2 * smallTimeRadius k)) ∪
      (⋃ k : ℕ, Icc (largeTimeRadius k) (2 * largeTimeRadius k)) := by
  intro t ht
  by_cases hone : t ≤ 1
  · obtain ⟨k, hk⟩ := exists_nat_pow_near_of_lt_one ht hone
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    apply Or.inl
    refine mem_iUnion.mpr ⟨k, ?_⟩
    have hid : 2 * smallTimeRadius k = (1 / 2 : ℝ) ^ k := by
      simp only [smallTimeRadius, pow_succ]
      ring
    rw [hid]
    exact ⟨hk.1.le, hk.2⟩
  · obtain ⟨k, hk⟩ := exists_nat_pow_near (le_of_not_ge hone) (show (1 : ℝ) < 2 by norm_num)
    apply Or.inr
    refine mem_iUnion.mpr ⟨k, ?_⟩
    exact ⟨hk.1, by simpa [largeTimeRadius, pow_succ, mul_comm] using hk.2.le⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_positive_le_dyadic (G : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioi (0 : ℝ), G t) ≤
      (∑' k : ℕ, ∫⁻ t in Icc (smallTimeRadius k) (2 * smallTimeRadius k), G t) +
      (∑' k : ℕ, ∫⁻ t in Icc (largeTimeRadius k) (2 * largeTimeRadius k), G t) := by
  exact (lintegral_mono_set positive_time_dyadic_cover).trans
    ((lintegral_union_le _ _ _).trans (add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_time_moment_bound (G : ℝ → ℝ≥0∞) (B a : ℝ≥0∞)
    (hsmall : ∀ k : ℕ, (∫⁻ t in Icc (smallTimeRadius k) (2 * smallTimeRadius k), G t) ≤
      B * (1 / 2 : ℝ≥0∞) ^ (k + 1))
    (hlarge : ∀ k : ℕ, (∫⁻ t in Icc (largeTimeRadius k) (2 * largeTimeRadius k), G t) ≤ B * a ^ k) :
    (∫⁻ t in Ioi (0 : ℝ), G t) ≤
      B * ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, a ^ k)) := by
  refine (lintegral_positive_le_dyadic G).trans ?_
  calc
    _ ≤ (∑' k : ℕ, B * (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, B * a ^ k) := add_le_add (ENNReal.tsum_le_tsum hsmall) (ENNReal.tsum_le_tsum hlarge)
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, mul_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem time_section_moment_eq {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {ν : Measure ℝ} [SFinite ν] {p : ℝ} (hp : 0 < p) :
    (∫⁻ t, ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p ∂volume ∂ν) =
      eLpNorm F (ENNReal.ofReal p) (volume.prod ν) ^ p := by
  rw [← lintegral_prod_symm _ (hF.measurable.enorm.aemeasurable.pow_const p)]
  exact lintegral_enorm_rpow_eq_eLpNorm_pow hF.aestronglyMeasurable hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slab_moment_of_norm_bound {n : ℕ} {F : Space n × ℝ → ℂ} (hF : Continuous F)
    {p r e : ℝ} (hp : 0 < p) (hr : 0 < r) {B : ℝ≥0∞}
    (hb : eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n r) ≤ ENNReal.ofReal (r ^ e) * B) :
    (∫⁻ t in Icc r (2 * r), ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p) ≤
      ENNReal.ofReal (r ^ (e * p)) * B ^ p := by
  rw [time_section_moment_eq hF hp]
  calc
    _ ≤ (ENNReal.ofReal (r ^ e) * B) ^ p := ENNReal.rpow_le_rpow hb hp.le
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr e), ← Real.rpow_mul hr.le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_norm_bounds_imply_positive_moment {n : ℕ} {F : Space n × ℝ → ℂ}
    (hF : Continuous F) {p : ℝ} (hp : 0 < p) (e : ℝ) (B : ℝ≥0∞)
    (hsmall : ∀ k : ℕ, eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n (smallTimeRadius k)) ≤
      ENNReal.ofReal ((smallTimeRadius k) ^ (1 / p)) * B)
    (hlarge : ∀ k : ℕ, eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n (largeTimeRadius k)) ≤
      ENNReal.ofReal ((largeTimeRadius k) ^ e) * B) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ x : Space n, ‖F (x, t)‖ₑ ^ p) ≤
      B ^ p * ((∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) +
        (∑' k : ℕ, (ENNReal.ofReal (2 ^ (e * p))) ^ k)) := by
  apply dyadic_time_moment_bound
  · intro k
    have hr : 0 < smallTimeRadius k := by unfold smallTimeRadius; positivity
    have H := slab_moment_of_norm_bound hF hp hr (hsmall k)
    rw [one_div_mul_cancel hp.ne', Real.rpow_one] at H
    have hc : ENNReal.ofReal (smallTimeRadius k) = (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
      rw [smallTimeRadius, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [hc] at H
    simpa only [mul_comm] using H
  · intro k
    have hr : 0 < largeTimeRadius k := by unfold largeTimeRadius; positivity
    have H := slab_moment_of_norm_bound hF hp hr (hlarge k)
    have heq : (largeTimeRadius k) ^ (e * p) = (2 ^ (e * p) : ℝ) ^ k := by
      rw [largeTimeRadius, ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm (k : ℝ), Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    rw [heq, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 ^ (e * p))] at H
    simpa only [mul_comm] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0027

noncomputable section WrapFile0028
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def positiveTimeMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Ioi 0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positive_weighted_bound_from_slabs {p σ M : ℝ}
    (hp : 0 < p) (hσ : 0 ≤ σ) (hM : 1 / p + σ < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ F : Space n × ℝ → ℂ, Continuous F → ∀ B : ℝ≥0∞,
      (∀ r : ℝ, 0 < r → eLpNorm F (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
        ENNReal.ofReal (r ^ (1 / p) * (max 1 r) ^ σ) * B) →
      eLpNorm (weightedTimeFunction M F) (ENNReal.ofReal p) (positiveTimeMeasure n) ≤
        ENNReal.ofReal C * B := by
  let e : ℝ := 1 / p + σ - M
  have he : e < 0 := sub_neg.mpr hM
  have hM0 : 0 ≤ M := by have := one_div_pos.mpr hp; linarith
  let a : ℝ≥0∞ := ENNReal.ofReal (2 ^ (e * p))
  have ha : a < 1 := by
    apply ENNReal.ofReal_lt_one.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (mul_neg_of_neg_of_pos he hp)
  let D : ℝ≥0∞ := (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) + (∑' k : ℕ, a ^ k)
  have hsmall : (∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ (k + 1)) < ⊤ := by
    simp only [pow_succ, ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (tsum_geometric_lt_top.mpr (by norm_num)) (by norm_num)
  have hD : D < ⊤ := ENNReal.add_lt_top.mpr ⟨hsmall, tsum_geometric_lt_top.mpr ha⟩
  let S : ℝ≥0∞ := D ^ (1 / p)
  have hS : S ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by positivity) hD.ne).ne
  have hSb : S ≤ ENNReal.ofReal (S.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hS]
    exact ENNReal.ofReal_le_ofReal (by simp)
  refine ⟨S.toReal + 1, by positivity, ?_⟩
  intro n F hF B hb
  have hWF := continuous_weightedTimeFunction M hF
  have H := dyadic_norm_bounds_imply_positive_moment hWF hp e B
    (fun k ↦ weighted_small_slab_bound hF hM0
      (by unfold smallTimeRadius; positivity)
      (by unfold smallTimeRadius; exact pow_le_one₀ (by norm_num) (by norm_num))
      (hb _ (by unfold smallTimeRadius; positivity)))
    (fun k ↦ weighted_large_slab_bound hF hM0
      (by unfold largeTimeRadius; exact one_le_pow₀ (by norm_num))
      (hb _ (by unfold largeTimeRadius; positivity)))
  rw [time_section_moment_eq hWF hp] at H
  have Hn := ENNReal.rpow_le_rpow H (show 0 ≤ 1 / p by positivity)
  simp only [ENNReal.mul_rpow_of_nonneg _ _ (show 0 ≤ 1 / p by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] at Hn
  change eLpNorm (weightedTimeFunction M F) (ENNReal.ofReal p) (positiveTimeMeasure n) ≤ B * S at Hn
  exact Hn.trans ((mul_le_mul' (le_refl B) hSb).trans_eq (mul_comm B _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_positive_weighted (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (positiveTimeMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_all_positive_slabs hls hn hχ hc hzero hp hε
  have hp0 : 0 < p := by linarith
  have hσ : 0 ≤ OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε := add_nonneg (le_max_left _ _) hε.le
  obtain ⟨D, hD, hd⟩ := positive_weighted_bound_from_slabs hp0 hσ hM
  refine ⟨D * A, mul_pos hD hA, ?_⟩
  intro h hh hone f hcut
  have hf := OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f
  have HB := hd n _ hf
    (ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume)
  have HS : ∀ r : ℝ, 0 < r →
      eLpNorm (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1)
        (ENNReal.ofReal p) (timeSlabMeasure n r) ≤
      ENNReal.ofReal (r ^ (1 / p) * (max 1 r) ^ (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε)) *
        (ENNReal.ofReal (A * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume) := by
    intro r hr
    convert ha h r hh hone hr f hcut using 1
    simp only [ENNReal.ofReal_mul hA.le,
      ENNReal.ofReal_mul (mul_nonneg hA.le (Real.rpow_nonneg hr.le _)),
      ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg hh.le _)), ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    ac_rfl
  have H := HB HS
  convert H using 1
  rw [ENNReal.ofReal_mul (mul_nonneg hD.le hA.le), ENNReal.ofReal_mul hD.le,
    ENNReal.ofReal_mul hA.le]
  ac_rfl

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0028

noncomputable section WrapFile0029
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff ComplexConjugate Topology

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_conj {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ conj (f x)) ξ = conj (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (-ξ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← Complex.exp_conj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_conj {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ conj (g ξ)) x = conj (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (-x)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [← integral_conj]
  refine congrArg₂ (HMul.hMul : ℂ → ℂ → ℂ) rfl ?_
  apply integral_congr_ae
  filter_upwards [] with ξ
  simp [← Complex.exp_conj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_neg {n : ℕ} (g : Space n → ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ ↦ g (-ξ)) x = OAI.Analysis.Fourier.LocalSmoothing.angularInverse g (-x) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  refine congrArg₂ (HSMul.hSMul : ℝ → ℂ → ℂ) rfl ?_
  have h := integral_neg_eq_self (fun ξ : Space n ↦
    Complex.exp (Complex.I * (inner ℝ x ξ : ℂ)) * g (-ξ)) volume
  simpa only [neg_neg, inner_neg_right, inner_neg_left] using h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_conj {n : ℕ} (f : Space n → ℂ) (t : ℝ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t (fun y ↦ conj (f y)) x = conj (OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral (-t) f x) := by
  let g : Space n → ℂ := fun ξ ↦ Complex.exp (-Complex.I * ((-t) * ‖ξ‖ : ℝ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ
  have heq : (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun y ↦ conj (f y)) ξ) = (fun ξ ↦ conj (g (-ξ))) := by
    funext ξ
    rw [angularFourier_conj]
    simp [g, ← Complex.exp_conj]
  rw [OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral, heq, angularInverse_conj, angularInverse_neg, neg_neg]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) : SchwartzMap (Space n) ℂ :=
  f.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem schwartzConj_apply {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    schwartzConj f x = conj (f x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (schwartzConj f) p volume = eLpNorm f p volume :=
  eLpNorm_conj (f : Space n → ℂ) p volume

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def negativeTimeMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Iio 0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem map_positive_time_neg :
    Measure.map (fun t : ℝ ↦ -t) (volume.restrict (Set.Ioi 0)) = volume.restrict (Set.Iio 0) := by
  have hpre : (fun t : ℝ ↦ -t) ⁻¹' Set.Iio 0 = Set.Ioi 0 := by ext t; simp
  rw [← hpre, ← Measure.restrict_map measurable_neg measurableSet_Iio]
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem map_positiveTimeMeasure_reflect (n : ℕ) :
    Measure.map (fun z : Space n × ℝ ↦ (z.1, -z.2)) (positiveTimeMeasure n) =
      negativeTimeMeasure n := by
  change Measure.map (Prod.map id (fun t : ℝ ↦ -t))
    (volume.prod (volume.restrict (Set.Ioi 0))) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_neg, Measure.map_id,
    map_positive_time_neg]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_time_reflect {n : ℕ} (F : Space n × ℝ → ℂ) (hF : Measurable F) (p : ℝ≥0∞) :
    eLpNorm (fun z : Space n × ℝ ↦ F (z.1, -z.2)) p (positiveTimeMeasure n) =
      eLpNorm F p (negativeTimeMeasure n) := by
  have hm : AEMeasurable (fun z : Space n × ℝ ↦ (z.1, -z.2)) (positiveTimeMeasure n) :=
    (by fun_prop : Measurable (fun z : Space n × ℝ ↦ (z.1, -z.2))).aemeasurable
  have H := (eLpNorm_map_measure (p := p) (g := F) hF.aestronglyMeasurable hm).symm
  rw [map_positiveTimeMeasure_reflect] at H
  exact H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_weighted_schwartzConj {n : ℕ} (f : SchwartzMap (Space n) ℂ) (M : ℝ) (p : ℝ≥0∞) :
    eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (schwartzConj f) z.1))
      p (positiveTimeMeasure n) =
    eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
      p (negativeTimeMeasure n) := by
  have heq : weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (schwartzConj f) z.1) =
      conj (fun z : Space n × ℝ ↦ weightedTimeFunction M
        (fun q : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral q.2 f q.1) (z.1, -z.2)) := by
    funext z
    change (1 + |z.2|) ^ (-M) • OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 (fun y ↦ conj (f y)) z.1 = _
    rw [halfWaveIntegral_conj]
    simp [weightedTimeFunction, Complex.real_smul]
  rw [heq, eLpNorm_conj, eLpNorm_time_reflect _
    (continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)).measurable]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_negative_weighted (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (negativeTimeMeasure n) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hχ' : ContDiff ℝ ∞ (fun ξ : Space n ↦ χ (-ξ)) := hχ.comp contDiff_neg
  have hc' : HasCompactSupport (fun ξ : Space n ↦ χ (-ξ)) := by
    simpa only [neg_one_smul] using hc.comp_smul (show (-1 : ℝ) ≠ 0 by norm_num)
  have hz' : (0 : Space n) ∉ tsupport (fun ξ : Space n ↦ χ (-ξ)) := by
    apply notMem_tsupport_iff_eventuallyEq.mpr
    have H := (notMem_tsupport_iff_eventuallyEq.mp hzero).comp_tendsto
      (show Filter.Tendsto (fun ξ : Space n ↦ -ξ) (𝓝 0) (𝓝 0) by
        simpa only [neg_zero] using continuous_neg.tendsto (0 : Space n))
    exact H
  obtain ⟨C, hC, hb⟩ := localSmoothing_positive_weighted hls hn hχ' hc' hz' hp hε hM
  refine ⟨C, hC, ?_⟩
  intro h hh hone f hcut
  have hcut' : ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (schwartzConj f) ξ ≠ 0 → χ (-(h • ξ)) = 1 := by
    intro ξ hξ
    have hfξ : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f (-ξ) ≠ 0 := by
      intro hz
      apply hξ
      change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ conj (f x)) ξ = 0
      rw [angularFourier_conj, hz, map_zero]
    simpa only [smul_neg] using hcut (-ξ) hfξ
  have H := hb h hh hone (schwartzConj f) hcut'
  rwa [eLpNorm_weighted_schwartzConj, eLpNorm_schwartzConj] at H

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0029

noncomputable section WrapFile0030
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal ContDiff

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_add_measure_le_real {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f (μ + ν))
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm f (ENNReal.ofReal p) (μ + ν) ≤
      eLpNorm f (ENNReal.ofReal p) μ + eLpNorm f (ENNReal.ofReal p) ν := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hm := hf.mono_measure (Measure.le_add_right (le_refl μ))
  have hn := hf.mono_measure (Measure.le_add_left (le_refl ν))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hn,
    ENNReal.toReal_ofReal hp0.le, lintegral_add_measure]
  exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) ((div_le_one hp0).mpr hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem positiveTimeMeasure_add_negativeTimeMeasure (n : ℕ) :
    positiveTimeMeasure n + negativeTimeMeasure n =
      (volume : Measure (Space n)).prod (volume : Measure ℝ) := by
  unfold positiveTimeMeasure negativeTimeMeasure
  rw [← Measure.prod_add, restrict_Iio_eq_restrict_Iic]
  simpa only [Set.compl_Ioi] using congrArg ((volume : Measure (Space n)).prod)
    (Measure.restrict_add_restrict_compl (μ := (volume : Measure ℝ)) measurableSet_Ioi)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem localSmoothing_weighted_all_time (hls : OAI.Analysis.Fourier.LocalSmoothing.EuclideanLocalSmoothing)
    {n : ℕ} (hn : 2 ≤ n) {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hzero : (0 : Space n) ∉ tsupport χ)
    {p ε M : ℝ} (hp : 2 ≤ p) (hε : 0 < ε)
    (hM : 1 / p + (OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ f : SchwartzMap (Space n) ℂ,
      (∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ ≠ 0 → χ (h • ξ) = 1) →
      MemLp (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ∧
      eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
        (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal (C * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨A, hA, ha⟩ := localSmoothing_positive_weighted hls hn hχ hc hzero hp hε hM
  obtain ⟨B, hB, hb⟩ := localSmoothing_negative_weighted hls hn hχ hc hzero hp hε hM
  refine ⟨A + B, add_pos hA hB, ?_⟩
  intro h hh hone f hcut
  have hF := continuous_weightedTimeFunction M (OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral f)
  have H : eLpNorm (weightedTimeFunction M (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1))
      (ENNReal.ofReal p) (volume.prod volume) ≤
      ENNReal.ofReal ((A + B) * h ^ (-(OAI.Analysis.Fourier.LocalSmoothing.smoothingOrder n p + ε))) *
        eLpNorm f (ENNReal.ofReal p) volume := by
    rw [← positiveTimeMeasure_add_negativeTimeMeasure n]
    refine (eLpNorm_add_measure_le_real hF.aestronglyMeasurable (by linarith : 1 ≤ p)).trans ?_
    refine (add_le_add (ha h hh hone f hcut) (hb h hh hone f hcut)).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg hA.le (Real.rpow_nonneg hh.le _))
      (mul_nonneg hB.le (Real.rpow_nonneg hh.le _)), ← add_mul]
  refine ⟨?_, H⟩
  exact H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top)

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0030

noncomputable section WrapFile0046
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_of_weighted_time_domination {E : Type*} [TopologicalSpace E] [ENorm E]
    {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {κ : ℝ → ℝ≥0∞} (hκ : Measurable κ) (hκone : ∀ t, κ t ≤ 1)
    {F : Space n × ℝ → ℂ} (hF : Measurable F) {T : Space n → E}
    (hT : AEStronglyMeasurable T volume) {A : ℝ≥0∞}
    (hdom : ∀ x, ‖T x‖ₑ ≤ A * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) :
    eLpNorm T (ENNReal.ofReal p) volume ≤
      A * (∫⁻ t : ℝ, κ t) ^ ((p - 1) / p) *
        eLpNorm F (ENNReal.ofReal p) (volume.prod volume) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpoint (x : Space n) : ‖T x‖ₑ ^ p ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
    calc
      _ ≤ (A * ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) ^ p :=
        ENNReal.rpow_le_rpow (hdom x) hp0.le
      _ = A ^ p * (∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ) ^ p :=
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ ≤ A ^ p * ((∫⁻ t : ℝ, κ t) ^ (p - 1) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p) := by
        apply mul_le_mul' le_rfl
        exact OAI.Analysis.Fourier.WavePackets.lintegral_weighted_rpow_le hκ
          (hF.comp (measurable_const.prodMk measurable_id)).enorm hp
      _ = _ := (mul_assoc _ _ _).symm
  have hi : (∫⁻ x : Space n, ‖T x‖ₑ ^ p) ≤
      (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume := by
    calc
      _ ≤ ∫⁻ x : Space n, (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := lintegral_mono hpoint
      _ = (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, κ t * ‖F (x, t)‖ₑ ^ p := by
        apply lintegral_const_mul''
        exact ((hκ.comp measurable_snd).mul (hF.enorm.pow_const p)).lintegral_prod_right.aemeasurable
      _ ≤ (A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
          ∫⁻ x : Space n, ∫⁻ t : ℝ, ‖F (x, t)‖ₑ ^ p := by
        apply mul_le_mul' le_rfl
        apply lintegral_mono
        intro x
        apply lintegral_mono
        intro t
        simpa only [one_mul] using mul_le_mul' (hκone t) (le_refl (‖F (x, t)‖ₑ ^ p))
      _ = _ := by rw [lintegral_prod _ (hF.enorm.pow_const p).aemeasurable]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hT,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  calc
    _ ≤ ((A ^ p * (∫⁻ t : ℝ, κ t) ^ (p - 1)) *
        ∫⁻ z : Space n × ℝ, ‖F z‖ₑ ^ p ∂volume.prod volume) ^ (1 / p) :=
      ENNReal.rpow_le_rpow hi (by positivity)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one,
        ← ENNReal.rpow_mul]
      congr 2
      simp only [div_eq_mul_inv, one_mul]

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0046

noncomputable section WrapFile0045
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_radiusSuperposition {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (φ : SchwartzMap ℝ ℂ) (δ : ℝ) {R : X → ℝ}
    (hR : Measurable R) {a : X → ℂ} (ha : Integrable a μ) :
    Continuous (OAI.Analysis.Fourier.SquareFunction.radiusSuperposition μ φ δ R a) := by
  let B := SchwartzMap.seminorm ℝ 0 0 φ
  have hm (s : ℝ) : AEStronglyMeasurable (fun ξ ↦ φ ((s - R ξ) / δ) * a ξ) μ :=
    (φ.continuous.measurable.comp ((measurable_const.sub hR).div_const δ)).aestronglyMeasurable.mul
      ha.aestronglyMeasurable
  have hb (s : ℝ) (ξ : X) : ‖φ ((s - R ξ) / δ) * a ξ‖ ≤ B * ‖a ξ‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ B * ‖a ξ‖)
  · exact Filter.Eventually.of_forall hm
  · exact Filter.Eventually.of_forall fun t ↦ Filter.Eventually.of_forall (hb t)
  · exact ha.norm.const_mul B
  · exact Filter.Eventually.of_forall fun ξ ↦
      ((φ.continuous.comp ((continuous_id.sub continuous_const).div_const δ)).mul
        continuous_const).tendsto s

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_halfWaveIntegral_le_fourierL1 {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    (t : ℝ) (x : Space n) :
    ‖OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x‖ ≤ ∫ ξ : Space n, ‖(𝓕 f) ξ‖ := by
  rw [OAI.Analysis.Fourier.SquareFunction.halfWaveIntegral_eq_spatialPhase]
  apply norm_integral_le_of_norm_le (𝓕 f).integrable.norm
  exact Filter.Eventually.of_forall fun ξ ↦ by
    simp [OAI.Analysis.Fourier.SquareFunction.radiusPhase, OAI.Analysis.Fourier.SquareFunction.spatialPhase, Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_fourierCutoff_dilate (φ : SchwartzMap ℝ ℂ) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun t : ℝ ↦ (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t)) := by
  simpa only [sub_zero, div_inv_eq_mul, mul_comm] using
    OAI.Analysis.Fourier.SquareFunction.integrable_radius_shift_dilate (𝓕 φ : SchwartzMap ℝ ℂ).integrable 0 (inv_ne_zero hδ.ne')

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_time_halfWave {n : ℕ} (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Continuous (fun t : ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hc : Continuous (fun z : Space n × ℝ ↦ OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral z.2 f z.1) :=
    OAI.Analysis.Fourier.LocalSmoothing.continuous_halfWaveIntegral (n := n) f
  have hg : Continuous (fun t : ℝ ↦ (x, t)) := continuous_const.prodMk continuous_id
  have H := hc.comp hg
  simpa only [Function.comp_def] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_time_weight_mul_halfWave {n : ℕ} {a : ℝ → ℂ} (ha : Integrable a)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (fun t : ℝ ↦ a t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ a t * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) volume :=
    ha.aestronglyMeasurable.mul (continuous_time_halfWave f x).aestronglyMeasurable
  apply (ha.norm.mul_const (∫ ξ : Space n, ‖(𝓕 f : SchwartzMap (Space n) ℂ) ξ‖)).mono' hm
  exact Filter.Eventually.of_forall fun t ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_halfWaveIntegral_le_fourierL1 (n := n) f t x) (norm_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_fourierCutoff_mul_halfWave {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (fun t : ℝ ↦ (𝓕 φ : SchwartzMap ℝ ℂ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) :=
  integrable_time_weight_mul_halfWave (integrable_fourierCutoff_dilate φ hδ) f x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_fourierInv_of_integrable {n : ℕ} {g : Space n → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have hc : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg
  have he : 𝓕⁻ g = (fun x : Space n ↦ 𝓕 g (-x)) :=
    funext (Real.fourierInv_eq_fourier_neg g)
  rw [he]
  have H := hc.comp (continuous_neg : Continuous (fun x : Space n ↦ -x))
  simpa only [Function.comp_def] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_thinShellCycles_symbol {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (s : ℝ) :
    Integrable (fun ξ : Space n ↦ φ ((s - ‖ξ‖) / δ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  have hc : Continuous (fun ξ : Space n ↦ φ ((s - ‖ξ‖) / δ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
    fun_prop
  apply ((𝓕 f : SchwartzMap (Space n) ℂ).integrable.norm.const_mul
    (SchwartzMap.seminorm ℝ 0 0 φ)).mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ξ ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_thinShellCycles_space {n : ℕ} (φ : SchwartzMap ℝ ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (s : ℝ) :
    Continuous (fun x : Space n ↦ OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s) :=
  continuous_fourierInv_of_integrable (integrable_thinShellCycles_symbol φ δ f s)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thinShellCycles_eq_wave_integral {n : ℕ} (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) (s : ℝ) :
    OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x s =
      ∫ t : ℝ, Complex.exp ((2 * Real.pi * t * s : ℝ) * Complex.I) *
        ((δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
  have hc : Continuous (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x) := by
    rw [OAI.Analysis.Fourier.SquareFunction.thinShellCycles_eq_radiusSuperposition]
    exact continuous_radiusSuperposition volume φ δ continuous_norm.measurable
      (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_mul x (𝓕 f).integrable)
  have hfour : 𝓕 (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x) =
      fun t : ℝ ↦ (δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x :=
    funext (OAI.Analysis.Fourier.SquareFunction.fourier_thinShellCycles φ hδ f x)
  have hi : Integrable (𝓕 (OAI.Analysis.Fourier.SquareFunction.thinShellCycles φ δ f x)) := by
    rw [hfour]
    simpa only [mul_assoc] using
      (integrable_fourierCutoff_mul_halfWave φ hδ f x).const_mul (δ : ℂ)
  rw [← (OAI.Analysis.Fourier.SquareFunction.integrable_thinShellCycles φ hδ f x).fourierInv_fourier_eq hi hc.continuousAt,
    hfour, Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t ↦ by
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast
    ring_nf

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0045

noncomputable section WrapFile0047
open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def timeDensity (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + |t|) ^ (-2 : ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_timeDensity : Measurable timeDensity := by
  unfold timeDensity
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeDensity_le_one (t : ℝ) : timeDensity t ≤ 1 := by
  change ENNReal.ofReal _ ≤ _
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg t]) (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_timeDensity_lt_top : (∫⁻ t : ℝ, timeDensity t) < ⊤ := by
  have hi : Integrable (fun t : ℝ ↦ (1 + ‖t‖) ^ (-2 : ℝ)) := by
    apply integrable_one_add_norm
    norm_num
  have hn : ∀ t : ℝ, 0 ≤ (1 + |t|) ^ (-2 : ℝ) := by intro t; positivity
  have hi' : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-2 : ℝ)) := by
    simpa only [Real.norm_eq_abs] using hi
  exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hn)).mp hi'.hasFiniteIntegral

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schwartz_time_decay (φ : SchwartzMap ℝ ℂ) (M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ,
      ‖φ t‖ ≤ A * (1 + |t|) ^ (-2 : ℝ) * (1 + |t|) ^ (-M) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (M + 2)
  let B : ℝ := 2 ^ N * (Finset.Iic (N, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) φ
  have hB : 0 ≤ B := by positivity
  refine ⟨B + 1, by positivity, ?_⟩
  intro t
  have hb : (1 + |t|) ^ N * ‖φ t‖ ≤ B := by
    simpa [B] using SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (N, 0)) (k := N) (n := 0) le_rfl le_rfl φ t
  have ht : 0 < 1 + |t| := by positivity
  have hb' : ‖φ t‖ ≤ (B + 1) * (1 + |t|) ^ (-(N : ℝ)) := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, ← div_eq_mul_inv]
    apply (le_div_iff₀ (pow_pos ht N)).mpr
    nlinarith
  calc
    _ ≤ (B + 1) * (1 + |t|) ^ (-(N : ℝ)) := hb'
    _ ≤ (B + 1) * (1 + |t|) ^ ((-2 : ℝ) + (-M)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
    _ = _ := by rw [Real.rpow_add ht]; ring

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0047
