import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part031
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part032

noncomputable section WrapFile0833
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal FourierTransform ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def amplitudeTruncation {X : Type*} (a : ℝ) (f : X → ℂ) : X → ℂ :=
  {x | ‖f x‖ < a}.indicator f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def amplitudePiece {X : Type*} (j : ℕ) (f : X → ℂ) : X → ℂ :=
  {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)}.indicator f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_amplitudeTruncation {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (a : ℝ) : Measurable (amplitudeTruncation a f) :=
  hf.indicator (measurableSet_lt hf.norm measurable_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_amplitudePiece {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (j : ℕ) : Measurable (amplitudePiece j f) :=
  hf.indicator ((measurableSet_le measurable_const hf.norm).inter
    (measurableSet_lt hf.norm measurable_const))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudeTruncation_succ {X : Type*} (f : X → ℂ) (j : ℕ) :
    amplitudeTruncation ((2 : ℝ) ^ (j + 1)) f =
      amplitudeTruncation ((2 : ℝ) ^ j) f + amplitudePiece j f := by
  funext x
  have hpow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) := by
    rw [pow_succ]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
  by_cases h₀ : ‖f x‖ < (2 : ℝ) ^ j
  · have h₁ := lt_of_lt_of_le h₀ hpow
    simp [amplitudeTruncation, amplitudePiece, h₀, h₁, not_le.mpr h₀]
  · by_cases h₁ : ‖f x‖ < (2 : ℝ) ^ (j + 1)
    · simp [amplitudeTruncation, amplitudePiece, h₀, h₁, le_of_not_gt h₀]
    · simp [amplitudeTruncation, amplitudePiece, h₀, h₁]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitude_decomposition {X : Type*} (f : X → ℂ) (N : ℕ)
    (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N) :
    f = amplitudeTruncation 1 f + ∑ j ∈ Finset.range N, amplitudePiece j f := by
  have hsum : amplitudeTruncation ((2 : ℝ) ^ N) f =
      amplitudeTruncation 1 f + ∑ j ∈ Finset.range N, amplitudePiece j f := by
    clear hN
    induction N with
    | zero => simp
    | succ N ih => rw [amplitudeTruncation_succ, ih, Finset.sum_range_succ, add_assoc]
  rw [← hsum]
  funext x
  simp [amplitudeTruncation, hN x]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitude_decomposition_logarithmic_count {X : Type*} (f : X → ℂ)
    {a L : ℝ} (ha : 0 ≤ a) (hL : 1 ≤ L) (hf : ∀ x, ‖f x‖ ≤ Real.exp (a * L)) :
    ∃ N : ℕ, (N : ℝ) ≤ (a / Real.log 2 + 2) * L ∧
      f = amplitudeTruncation 1 f + ∑ j ∈ Finset.range N, amplitudePiece j f := by
  let N : ℕ := ⌈a * L / Real.log 2⌉₊ + 1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 ≤ a * L / Real.log 2 := by positivity
  have hceil := Nat.ceil_lt_add_one hq
  have hlower := Nat.le_ceil (a * L / Real.log 2)
  have hNlower : a * L < (N : ℝ) * Real.log 2 := by
    have hlt : a * L / Real.log 2 < (N : ℝ) := by dsimp [N]; push_cast; linarith
    exact (div_lt_iff₀ hlog).mp hlt
  refine ⟨N, ?_, amplitude_decomposition f N (fun x => (hf x).trans_lt ?_)⟩
  · have hNupper : (N : ℝ) < a * L / Real.log 2 + 2 := by dsimp [N]; push_cast; linarith
    have heq : a * L / Real.log 2 + 2 * L = (a / Real.log 2 + 2) * L := by ring
    rw [← heq]
    linarith
  · calc
      Real.exp (a * L) < Real.exp ((N : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr hNlower
      _ = (2 : ℝ) ^ N := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudeTruncation_one_enorm_le {X : Type*} (f : X → ℂ) (x : X) :
    ‖amplitudeTruncation 1 f x‖ₑ ≤ 1 := by
  by_cases hx : ‖f x‖ < 1
  · rw [amplitudeTruncation, Set.indicator_of_mem (show x ∈ {x | ‖f x‖ < 1} from hx),
      ← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hx.le
  · simp [amplitudeTruncation, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudeTruncation_one_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (amplitudeTruncation 1 f) p μ ≤ 1 := by
  simpa using eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := p)
    (measurable_amplitudeTruncation hf 1).aestronglyMeasurable
    (Filter.Eventually.of_forall (amplitudeTruncation_one_enorm_le f))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudePiece_enorm_le {X : Type*} (f : X → ℂ) (j : ℕ) (x : X) :
    ‖amplitudePiece j f x‖ₑ ≤ (2 : ℝ≥0∞) ^ (j + 1) := by
  by_cases hx : (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)
  · rw [amplitudePiece, Set.indicator_of_mem (show x ∈
      {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)} from hx)]
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hx.2.le
  · simp [amplitudePiece, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudePiece_mixed_integral_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (j : ℕ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (∫⁻ x, ‖amplitudePiece j f x‖ₑ ^ (2 : ℝ) ∂μ) ≤
      ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← lintegral_const_mul _ ((measurable_amplitudePiece hf j).enorm.pow_const _)]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)
  · rw [amplitudePiece, Set.indicator_of_mem (show x ∈
      {x | (2 : ℝ) ^ j ≤ ‖f x‖ ∧ ‖f x‖ < (2 : ℝ) ^ (j + 1)} from hx)]
    have ha : (2 : ℝ≥0∞) ^ j ≤ ‖f x‖ₑ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hx.1
    calc
      _ ≤ ‖f x‖ₑ ^ (p - 2) * ‖f x‖ₑ ^ (2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow ha (by linarith)) le_rfl
      _ = ‖f x‖ₑ ^ p := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
        congr 1
        ring
  · simp [amplitudePiece, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudePiece_mixed_norm_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (j : ℕ)
    {p : ℝ} (hp : 2 ≤ p) :
    ((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (eLpNorm (amplitudePiece j f) 2 μ) ^ (2 : ℝ) ≤
      (eLpNorm f (ENNReal.ofReal p) μ) ^ p := by
  have hp₀ : 0 < p := by linarith
  have htwo : (eLpNorm (amplitudePiece j f) 2 μ) ^ (2 : ℝ) =
      ∫⁻ x, ‖amplitudePiece j f x‖ₑ ^ (2 : ℝ) ∂μ := by
    simpa using eLpNorm_rpow_eq_lintegral (p := 2) (by norm_num) (by simp)
      (measurable_amplitudePiece hf j).aestronglyMeasurable
  have hpow : (eLpNorm f (ENNReal.ofReal p) μ) ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    simpa only [ENNReal.toReal_ofReal hp₀.le] using eLpNorm_rpow_eq_lintegral
      (ENNReal.ofReal_ne_zero_iff.mpr hp₀) ENNReal.ofReal_ne_top hf.aestronglyMeasurable
  rw [htwo, hpow]
  exact amplitudePiece_mixed_integral_le hf j hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_amplitudePiece {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) (j : ℕ) :
    Integrable (amplitudePiece j f) μ := by
  apply memLp_one_iff_integrable.mp
  apply lt_of_le_of_lt (eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := 1)
    (measurable_amplitudePiece hf j).aestronglyMeasurable
    (Filter.Eventually.of_forall (amplitudePiece_enorm_le f j)))
  simp only [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, smul_eq_mul]
  exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_amplitudeTruncation_one {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℂ} (hf : Measurable f) :
    Integrable (amplitudeTruncation 1 f) μ := by
  apply memLp_one_iff_integrable.mp
  apply lt_of_le_of_lt (eLpNorm_le_of_ae_enorm_bound (μ := μ) (p := 1)
    (measurable_amplitudeTruncation hf 1).aestronglyMeasurable
    (Filter.Eventually.of_forall (amplitudeTruncation_one_enorm_le f)))
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mixed_product_bound {K X Y A : ℝ≥0∞} {p : ℝ} (hp : 2 ≤ p)
    (hY : Y ≤ K * (2 * A)) :
    Y ^ (p - 2) * (K * X) ^ (2 : ℝ) ≤
      K ^ p * (2 : ℝ≥0∞) ^ (p - 2) * (A ^ (p - 2) * X ^ (2 : ℝ)) := by
  calc
    _ ≤ (K * (2 * A)) ^ (p - 2) * (K * X) ^ (2 : ℝ) :=
      mul_le_mul' (ENNReal.rpow_le_rpow hY (by linarith)) le_rfl
    _ = (K ^ (p - 2) * K ^ (2 : ℝ)) *
        (2 ^ (p - 2) * (A ^ (p - 2) * X ^ (2 : ℝ))) := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ p - 2),
        ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      ac_rfl
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num),
        sub_add_cancel]
      ac_rfl

section Periodic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance amplitudeCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance amplitudeCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance amplitudeCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem projected_amplitudePiece_mixed_norm_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (j : ℕ) {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume) ^ (p - 2) *
      (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) 2 volume) ^ (2 : ℝ) ≤
    (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2) *
      (eLpNorm f (ENNReal.ofReal p) volume) ^ p := by
  let K := eLpNorm (𝓕⁻ φ) 1 volume
  have hi := integrable_amplitudePiece (μ := volume) hf j
  have htwo := periodic_cutoff_norm_bound hs hφ hz hh
    (measurable_amplitudePiece hf j) hi (p := 2) (by norm_num) (by simp)
  have htop := periodic_cutoff_top_norm_bound hs hφ hz hh
    (measurable_amplitudePiece hf j) hi (amplitudePiece_enorm_le f j)
  have htop' : eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume ≤
      K * (2 * (2 : ℝ≥0∞) ^ j) := by simpa [K, pow_succ, mul_comm] using htop
  calc
    _ ≤ (eLpNorm (periodicHalfWave φ h 0 (amplitudePiece j f)) ⊤ volume) ^ (p - 2) *
        (K * eLpNorm (amplitudePiece j f) 2 volume) ^ (2 : ℝ) :=
      mul_le_mul' le_rfl (ENNReal.rpow_le_rpow htwo (by norm_num))
    _ ≤ K ^ p * (2 : ℝ≥0∞) ^ (p - 2) *
        (((2 : ℝ≥0∞) ^ j) ^ (p - 2) * (eLpNorm (amplitudePiece j f) 2 volume) ^ (2 : ℝ)) :=
      mixed_product_bound hp htop'
    _ ≤ _ := mul_le_mul' le_rfl (amplitudePiece_mixed_norm_le hf j hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem projected_lowAmplitude_mixed_norm_le {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) :
    (eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) ⊤ volume) ^ (p - 2) *
      (eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) 2 volume) ^ (2 : ℝ) ≤
      (eLpNorm (𝓕⁻ φ) 1 volume) ^ p := by
  let K := eLpNorm (𝓕⁻ φ) 1 volume
  have hi := integrable_amplitudeTruncation_one (μ := volume) hf
  have ht : eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) ⊤ volume ≤ K := by
    simpa only [mul_one] using periodic_cutoff_top_norm_bound hs hφ hz hh
      (measurable_amplitudeTruncation hf 1) hi (amplitudeTruncation_one_enorm_le f)
  have htwo : eLpNorm (periodicHalfWave φ h 0 (amplitudeTruncation 1 f)) 2 volume ≤ K := by
    have hb := periodic_cutoff_norm_bound hs hφ hz hh
      (measurable_amplitudeTruncation hf 1) hi (p := 2) (by norm_num) (by simp)
    calc
      _ ≤ K * eLpNorm (amplitudeTruncation 1 f) 2 volume := hb
      _ ≤ K * 1 := mul_le_mul' le_rfl (amplitudeTruncation_one_norm_le (μ := volume) hf 2)
      _ = K := mul_one K
  calc
    _ ≤ K ^ (p - 2) * K ^ (2 : ℝ) := mul_le_mul'
      (ENNReal.rpow_le_rpow ht (by linarith)) (ENNReal.rpow_le_rpow htwo (by norm_num))
    _ = _ := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num), sub_add_cancel]

end Periodic

end OAI.Analysis.Fourier.WavePackets
end WrapFile0833

noncomputable section WrapFile0834
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal FourierTransform

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance assemblyCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance assemblyCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance assemblyCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_finset_symbol_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    {h : ℝ} (hh : 0 < h) (T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    periodicHalfWave (∑ i ∈ s, φ i) h T f = ∑ i ∈ s, periodicHalfWave (φ i) h T f := by
  funext x
  have ht := Summable.tsum_finsetSum (fun i hi => summable_periodicHalfWave (hs i hi) hh T f x)
  simpa only [periodicHalfWave, periodicSymbol, Finset.sum_apply, Finset.mul_sum,
    Finset.sum_mul] using ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mFourierCoeff_finset_input_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → UnitAddTorus (Fin n) → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) (k : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (∑ i ∈ s, f i) k =
      ∑ i ∈ s, UnitAddTorus.mFourierCoeff (f i) k := by
  simp only [UnitAddTorus.mFourierCoeff, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  exact integral_finsetSum s (fun i hi => integrable_mFourier_mul (hf i hi) (-k))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_finset_input_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (f : ι → UnitAddTorus (Fin n) → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) :
    periodicHalfWave φ h T (∑ i ∈ s, f i) = ∑ i ∈ s, periodicHalfWave φ h T (f i) := by
  funext x
  have ht := Summable.tsum_finsetSum (fun i (_ : i ∈ s) => summable_periodicHalfWave hs hh T (f i) x)
  simpa only [periodicHalfWave, mFourierCoeff_finset_input_sum s f hf,
    Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] using ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_add_input {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f g : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    periodicHalfWave φ h T (f + g) = periodicHalfWave φ h T f + periodicHalfWave φ h T g := by
  have hc (k : Fin n → ℤ) : UnitAddTorus.mFourierCoeff (f + g) k =
      UnitAddTorus.mFourierCoeff f k + UnitAddTorus.mFourierCoeff g k := by
    simp only [UnitAddTorus.mFourierCoeff, Pi.add_apply, smul_eq_mul, mul_add]
    exact integral_add (integrable_mFourier_mul hf (-k)) (integrable_mFourier_mul hg (-k))
  funext x
  simp only [periodicHalfWave, hc, mul_add, add_mul, Pi.add_apply]
  exact (summable_periodicHalfWave hs hh T f x).tsum_add (summable_periodicHalfWave hs hh T g x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicHalfWave_amplitude_decomposition {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Measurable f) (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N) :
    periodicHalfWave φ h T f = periodicHalfWave φ h T (amplitudeTruncation 1 f) +
      ∑ j ∈ Finset.range N, periodicHalfWave φ h T (amplitudePiece j f) := by
  have hsum : Integrable (∑ j ∈ Finset.range N, amplitudePiece j f) := by
    convert integrable_finsetSum (Finset.range N)
      (fun j _ => integrable_amplitudePiece (μ := volume) hf j) using 1
    ext x
    simp only [Finset.sum_apply]
  calc
    _ = periodicHalfWave φ h T (amplitudeTruncation 1 f +
        ∑ j ∈ Finset.range N, amplitudePiece j f) :=
      congrArg (periodicHalfWave φ h T) (amplitude_decomposition f N hN)
    _ = _ := by
      rw [periodicHalfWave_add_input hs hh T (integrable_amplitudeTruncation_one hf) hsum,
        periodicHalfWave_finset_input_sum _ hs hh T _ (fun j _ => integrable_amplitudePiece hf j)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_amplitude_norm_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hlo : eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) p μ ≤ D)
    (hhi : ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) p μ ≤ D) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) p μ ≤
      (N + 1 : ℝ≥0∞) * D := by
  have he : (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) =
      (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) +
      ∑ j ∈ Finset.range N, (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) := by
    funext q
    rw [periodicHalfWave_amplitude_decomposition hs hh q.1 hf N hN]
    simp only [Pi.add_apply, Finset.sum_apply]
  rw [he]
  calc
    _ ≤ eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
          periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) p μ +
        eLpNorm (∑ j ∈ Finset.range N, (fun q : ℝ × UnitAddTorus (Fin n) =>
          periodicHalfWave φ h q.1 (amplitudePiece j f) q.2)) p μ := eLpNorm_add_le hp
    _ ≤ D + ∑ _j ∈ Finset.range N, D := add_le_add hlo
      ((eLpNorm_sum_le hp).trans (Finset.sum_le_sum (fun j hj => hhi j (Finset.mem_range.mp hj))))
    _ = _ := by simp [nsmul_eq_mul, add_mul, add_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_sector_amplitude_norm_bound {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ) (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p D : ℝ≥0∞} (hp : 1 ≤ p)
    (hlo : ∀ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudeTruncation 1 f) q.2) p μ ≤ D)
    (hhi : ∀ i ∈ s, ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudePiece j f) q.2) p μ ≤ D) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) p μ ≤
      (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) * D := by
  have he : (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) =
      ∑ i ∈ s, (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave (φ i) h q.1 f q.2) := by
    funext q
    rw [periodicHalfWave_finset_symbol_sum s φ hs hh]
    simp only [Finset.sum_apply]
  rw [he]
  calc
    _ ≤ ∑ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave (φ i) h q.1 f q.2) p μ := eLpNorm_sum_le hp
    _ ≤ ∑ _i ∈ s, (N + 1 : ℝ≥0∞) * D := Finset.sum_le_sum fun i hi =>
      periodic_amplitude_norm_bound (hs i hi) hh hf N hN hp (hlo i hi) (hhi i hi)
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem combined_logarithmic_loss {n : ℕ} (hn : 1 ≤ n) (L : ℝ≥0∞) :
    L ^ (((n : ℝ) - 1) / 2) * L ^ (1 : ℝ) * L ^ (3 * ((n : ℝ) + 3) / 2) =
      L ^ (2 * (n : ℝ) + 5) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num),
    ← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by linarith)]
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_logarithmic_bound_of_piece_bounds {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} (s : Finset ι) (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : ∀ i ∈ s, HasCompactSupport (φ i)) {h : ℝ} (hh : 0 < h)
    {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {μ : Measure (ℝ × UnitAddTorus (Fin n))} {p L C₀ C₁ C₂ F : ℝ≥0∞} (hp : 1 ≤ p)
    (hsectors : (s.card : ℝ≥0∞) ≤ C₁ * L ^ (((n : ℝ) - 1) / 2))
    (hlevels : (N + 1 : ℝ≥0∞) ≤ C₂ * L)
    (hlo : ∀ i ∈ s, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudeTruncation 1 f) q.2) p μ ≤
        C₀ * L ^ (3 * ((n : ℝ) + 3) / 2) * F)
    (hhi : ∀ i ∈ s, ∀ j < N, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (φ i) h q.1 (amplitudePiece j f) q.2) p μ ≤
        C₀ * L ^ (3 * ((n : ℝ) + 3) / 2) * F) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) p μ ≤
      (C₁ * C₂ * C₀) * L ^ (2 * (n : ℝ) + 5) * F := by
  calc
    _ ≤ (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) *
        (C₀ * L ^ (3 * ((n : ℝ) + 3) / 2) * F) :=
      periodic_sector_amplitude_norm_bound s φ hs hh hf N hN hp hlo hhi
    _ ≤ (C₁ * L ^ (((n : ℝ) - 1) / 2)) * (C₂ * L) *
        (C₀ * L ^ (3 * ((n : ℝ) + 3) / 2) * F) :=
      mul_le_mul' (mul_le_mul' hsectors hlevels) le_rfl
    _ = (C₁ * C₂ * C₀) *
        (L ^ (((n : ℝ) - 1) / 2) * L ^ (1 : ℝ) * L ^ (3 * ((n : ℝ) + 3) / 2)) * F := by
      rw [ENNReal.rpow_one]
      ac_rfl
    _ = _ := by rw [combined_logarithmic_loss hn]

end OAI.Analysis.Fourier.WavePackets
end WrapFile0834

noncomputable section WrapFile0835
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal FourierTransform ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable local instance restrictedCircleMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance restrictedCircleHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance restrictedCircleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ennreal_le_root_mul_of_rpow_le {A R B : ℝ≥0∞} {p : ℝ} (hp : 0 < p)
    (h : A ^ p ≤ R * B ^ p) : A ≤ R ^ (1 / p) * B := by
  have hh := ENNReal.rpow_le_rpow h (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restricted_sector_amplitude_bounds {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ} (hp : 2 ≤ p) {R : ℝ≥0∞}
    {μ : Measure (ℝ × UnitAddTorus (Fin n))}
    (hr : ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
        (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (periodicHalfWave φ h 0 g) ⊤ volume) ^ (p - 2) *
        (eLpNorm (periodicHalfWave φ h 0 g) 2 volume) ^ (2 : ℝ))) :
    let D := (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
      max 1 (eLpNorm f (.ofReal p) volume)
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) (.ofReal p) μ ≤ D ∧
    ∀ j, eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) (.ofReal p) μ ≤ D := by
  dsimp only
  have hp0 : 0 < p := by linarith
  have h2 : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (p - 2) := by
    simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num) (show 0 ≤ p - 2 by linarith)
  constructor
  · have hl := (hr _ (measurable_amplitudeTruncation hf 1)
      (integrable_amplitudeTruncation_one hf)).trans
      (mul_le_mul' le_rfl (projected_lowAmplitude_mixed_norm_le hs hφ hz hh hf hp))
    have hl' : (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudeTruncation 1 f) q.2) (.ofReal p) μ) ^ p ≤
        (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) * 1 ^ p := by
      simpa only [ENNReal.one_rpow, mul_one] using hl.trans
        (show R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p ≤
            R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2) from
          le_mul_of_one_le_right' h2)
    exact (ennreal_le_root_mul_of_rpow_le hp0 hl').trans
      (mul_le_mul' le_rfl (le_max_left _ _))
  · intro j
    have hj := (hr _ (measurable_amplitudePiece hf j) (integrable_amplitudePiece hf j)).trans
      (mul_le_mul' le_rfl (projected_amplitudePiece_mixed_norm_le hs hφ hz hh hf j hp))
    have hj' : (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
        periodicHalfWave φ h q.1 (amplitudePiece j f) q.2) (.ofReal p) μ) ^ p ≤
        (R * (eLpNorm (𝓕⁻ φ) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) *
          (eLpNorm f (.ofReal p) volume) ^ p := by
      simpa only [mul_assoc] using hj
    exact (ennreal_le_root_mul_of_rpow_le hp0 hj').trans
      (mul_le_mul' le_rfl (le_max_right _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_bound_of_restricted_sectors {n : ℕ} {ι : Type*} (s : Finset ι)
    (φ : ι → EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : ∀ i ∈ s, HasCompactSupport (φ i))
    (hφ : ∀ i ∈ s, ContDiff ℝ ∞ (φ i))
    (hz : ∀ i ∈ s, (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (φ i))
    {h : ℝ} (hh : 0 < h) {f : UnitAddTorus (Fin n) → ℂ} (hf : Measurable f)
    (N : ℕ) (hN : ∀ x, ‖f x‖ < (2 : ℝ) ^ N)
    {p : ℝ} (hp : 2 ≤ p) {R K : ℝ≥0∞}
    {μ : Measure (ℝ × UnitAddTorus (Fin n))}
    (hK : ∀ i ∈ s, eLpNorm (𝓕⁻ (φ i)) 1 volume ≤ K)
    (hr : ∀ i ∈ s, ∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → Integrable g →
      (eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave (φ i) h q.1 g q.2)
        (.ofReal p) μ) ^ p ≤
      R * ((eLpNorm (periodicHalfWave (φ i) h 0 g) ⊤ volume) ^ (p - 2) *
        (eLpNorm (periodicHalfWave (φ i) h 0 g) 2 volume) ^ (2 : ℝ))) :
    eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicHalfWave (∑ i ∈ s, φ i) h q.1 f q.2) (.ofReal p) μ ≤
      (s.card : ℝ≥0∞) * (N + 1 : ℝ≥0∞) *
        ((R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume)) := by
  have hp0 : 0 < p := by linarith
  have hpc : (1 : ℝ≥0∞) ≤ .ofReal p := by
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hm (i : ι) (hi : i ∈ s) :
      (R * (eLpNorm (𝓕⁻ (φ i)) 1 volume) ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume) ≤
      (R * K ^ p * (2 : ℝ≥0∞) ^ (p - 2)) ^ (1 / p) *
          max 1 (eLpNorm f (.ofReal p) volume) := by
    exact mul_le_mul' (ENNReal.rpow_le_rpow
      (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hK i hi) hp0.le)) le_rfl)
      (one_div_nonneg.mpr hp0.le)) le_rfl
  apply periodic_sector_amplitude_norm_bound s φ hs hh hf N hN hpc
  · intro i hi
    exact (restricted_sector_amplitude_bounds (hs i hi) (hφ i hi) (hz i hi) hh hf hp
      (hr i hi)).1.trans (hm i hi)
  · intro i hi j _
    exact ((restricted_sector_amplitude_bounds (hs i hi) (hφ i hi) (hz i hi) hh hf hp
      (hr i hi)).2 j).trans (hm i hi)

end OAI.Analysis.Fourier.WavePackets
end WrapFile0835
