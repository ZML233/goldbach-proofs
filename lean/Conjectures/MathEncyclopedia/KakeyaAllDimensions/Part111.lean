import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part076

noncomputable section WrapFile2078
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_bound_mul_measure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {g : X → ℂ} (hg : AEStronglyMeasurable g μ)
    {E : Set X} (hE : MeasurableSet E) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, ‖g x‖ ≤ A) (hsupport : ∀ x, x ∉ E → g x = 0)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm g (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A * μ E ^ (1 / p) := by
  have hmono : eLpNorm g (ENNReal.ofReal p) μ ≤
      eLpNorm (E.indicator (fun _ ↦ (A : ℂ))) (ENNReal.ofReal p) μ := by
    apply eLpNorm_mono hg
    intro x
    by_cases hx : x ∈ E
    · simpa [hx, Complex.norm_real, abs_of_nonneg hA] using hbound x
    · simp [hx, hsupport x hx]
  calc
    _ ≤ _ := hmono
    _ = ENNReal.ofReal A * μ E ^ (1 / p) := by
      rw [eLpNorm_indicator_const hE.nullMeasurableSet (by positivity) ENNReal.ofReal_ne_top]
      simp [ENNReal.toReal_ofReal hp.le, ← ofReal_norm, Complex.norm_real, abs_of_nonneg hA]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_bounded_input {n : ℕ} {s b : ℝ}
    (hs : 1 < s) (hsb : s ≤ b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hg : AEStronglyMeasurable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {E : Set (Space n)} (hE : MeasurableSet E) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x, ‖g x‖ ≤ A) (hsupport : ∀ x, x ∉ E → g x = 0) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      C ^ (s / b) * ENNReal.ofReal A *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n E) ^ ((b - s + 1) / b) := by
  have hs0 : 0 < s := by linarith
  have hb : 0 < b := hs0.trans_le hsb
  have hgs : MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    (memLp_top_of_bound hg A (Filter.Eventually.of_forall hbound)).mono_exponent le_top
  have hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply memLp_one_iff_integrable.mp
    exact (memLp_top_of_bound hg A (Filter.Eventually.of_forall hbound)).mono_exponent le_top
  have h1 := eLpNorm_le_bound_mul_measure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg hE hA hbound hsupport (p := 1) (by norm_num)
  simp only [ENNReal.ofReal_one, one_div_one, ENNReal.rpow_one] at h1
  have hsn := eLpNorm_le_bound_mul_measure (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg hE hA hbound hsupport hs0
  have hEg : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension g) volume :=
    (continuous_sphericalExtension hgi).aestronglyMeasurable
  have hpoint : ∀ᵐ x ∂volume, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ₑ ≤
      ENNReal.ofReal A * OAI.Analysis.Fourier.Restriction.sphereMeasure n E := by
    filter_upwards [] with x
    exact (enorm_sphericalExtension_le g x).trans (by
      rwa [← eLpNorm_one_eq_lintegral_enorm hg])
  have H := eLpNorm_le_of_enorm_bound volume hEg hs0 hsb hpoint
  calc
    _ ≤ _ := H
    _ ≤ (ENNReal.ofReal A * OAI.Analysis.Fourier.Restriction.sphereMeasure n E) ^ ((b - s) / b) *
        (C * (ENNReal.ofReal A * OAI.Analysis.Fourier.Restriction.sphereMeasure n E ^ (1 / s))) ^ (s / b) := by
      apply mul_le_mul le_rfl _ zero_le zero_le
      apply ENNReal.rpow_le_rpow _ (div_nonneg hs0.le hb.le)
      exact (hdiag g hgs).trans (mul_le_mul le_rfl hsn zero_le zero_le)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg (sub_nonneg.mpr hsb) hb.le),
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs0.le hb.le),
        ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg hs0.le hb.le),
        ← ENNReal.rpow_mul]
      have hsplit : (b - s) / b + s / b = 1 := by field_simp ; ring
      have hmass : (b - s) / b + (1 / s) * (s / b) = (b - s + 1) / b := by
        field_simp
      calc
        _ = C ^ (s / b) *
            (ENNReal.ofReal A ^ ((b - s) / b) * ENNReal.ofReal A ^ (s / b)) *
            (OAI.Analysis.Fourier.Restriction.sphereMeasure n E ^ ((b - s) / b) * OAI.Analysis.Fourier.Restriction.sphereMeasure n E ^ ((1 / s) * (s / b))) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
        _ = _ := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg (sub_nonneg.mpr hsb) hb.le)
              (div_nonneg hs0.le hb.le), hsplit, ENNReal.rpow_one,
            ← ENNReal.rpow_add_of_nonneg _ _ (div_nonneg (sub_nonneg.mpr hsb) hb.le)
              (mul_nonneg (one_div_nonneg.mpr hs0.le) (div_nonneg hs0.le hb.le)), hmass]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2078

noncomputable section WrapFile2079
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def smallBallBump {n : ℕ} : Space n → ℂ :=
  (ball 0 (1 / 4)).indicator (fun _ ↦ 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) : Space n → ℂ :=
  fun x ↦ ∑ z ∈ E, a z * smallBallBump (x - z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def finitePhaseSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) : Space n → ℂ :=
  fun ξ ↦ ∑ z ∈ E, a z * Complex.exp (-Complex.I * ((inner ℝ z ξ : ℝ) : ℂ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smallBallBump_translate {n : ℕ} (z x : Space n) :
    smallBallBump (x - z) = (ball z (1 / 4)).indicator (fun _ ↦ (1 : ℂ)) x := by
  have he : x - z ∈ ball (0 : Space n) (1 / 4) ↔ x ∈ ball z (1 / 4) := by
    simp only [mem_ball, dist_eq_norm, sub_zero]
  unfold smallBallBump
  by_cases hx : x ∈ ball z (1 / 4)
  · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h ↦ hx (he.mp h)), indicator_of_notMem hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_smallBallBump_translate {n : ℕ} (z : Space n) :
    Measurable (fun x ↦ smallBallBump (x - z)) := by
  simp_rw [smallBallBump_translate]
  exact measurable_const.indicator measurableSet_ball

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_smallBallBump_translate {n : ℕ} (z : Space n) :
    Integrable (fun x ↦ smallBallBump (x - z)) := by
  simp_rw [smallBallBump_translate]
  have H : IntegrableOn (fun _ : Space n ↦ (1 : ℂ)) (ball z (1 / 4)) volume :=
    integrableOn_const (measure_ball_lt_top.ne)
  exact (integrable_indicator_iff measurableSet_ball).mpr H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Measurable (separatedBumpSum E a) := by
  apply Finset.measurable_sum
  intro z hz
  exact (measurable_smallBallBump_translate z).const_mul (a z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_separatedBumpSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Integrable (separatedBumpSum E a) := by
  apply integrable_finsetSum
  intro z hz
  exact (integrable_smallBallBump_translate z).const_mul (a z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem separatedBumpSum_eq_zero {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ)
    (x : Space n) (hx : ∀ z ∈ E, x ∉ ball z (1 / 4)) :
    separatedBumpSum E a x = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  rw [smallBallBump_translate, indicator_of_notMem (hx z hz), mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem separatedBumpSum_norm_le_one {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ)
    (hsep : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w)
    (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) (x : Space n) :
    ‖separatedBumpSum E a x‖ ≤ 1 := by
  by_cases hx : ∃ z ∈ E, x ∈ ball z (1 / 4)
  · obtain ⟨z, hz, hxz⟩ := hx
    have he : separatedBumpSum E a x = a z := by
      unfold separatedBumpSum
      rw [Finset.sum_eq_single z]
      · rw [smallBallBump_translate, indicator_of_mem hxz, mul_one]
      · intro w hw hwz
        have hxw : x ∉ ball w (1 / 4) := by
          intro hxw
          have H := dist_triangle w x z
          have hwx : dist w x < 1 / 4 := by simpa only [mem_ball, dist_comm] using hxw
          have hxz' : dist x z < 1 / 4 := hxz
          have HS := hsep w hw z hz hwz
          linarith
        rw [smallBallBump_translate, indicator_of_notMem hxw, mul_zero]
      · exact fun h ↦ (h hz).elim
    rw [he]
    exact ha z hz
  · have hz : ∀ z ∈ E, x ∉ ball z (1 / 4) := by simpa only [not_exists, not_and] using hx
    rw [separatedBumpSum_eq_zero E a x hz, norm_zero]
    norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_separatedBumpSum {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a) ξ =
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier (smallBallBump : Space n → ℂ) ξ * finitePhaseSum E a ξ := by
  change OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ z ∈ E, a z * smallBallBump (x - z)) ξ = _
  rw [angularFourier_sum E _
    (fun z _ ↦ (integrable_smallBallBump_translate z).const_mul (a z))]
  simp_rw [angularFourier_const_mul, angularFourier_translate]
  rw [finitePhaseSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_finitePhaseSum {n : ℕ} (E : Finset (Space n)) (a : Space n → ℂ) :
    Continuous (finitePhaseSum E a) := by
  unfold finitePhaseSum
  fun_prop

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2079

noncomputable section WrapFile2101
open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integerVector_dist_ge_one {n : ℕ} {k l : Fin n → ℤ} (hkl : k ≠ l) :
    1 ≤ dist (OAI.Analysis.Fourier.WavePackets.integerVector k) (OAI.Analysis.Fourier.WavePackets.integerVector l) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra h
    push Not at h
    exact hkl (funext h)
  have hdiff : (1 : ℝ) ≤ |(k i : ℝ) - (l i : ℝ)| := by
    rcases lt_or_gt_of_ne hi with h | h
    · have H : (k i : ℝ) + 1 ≤ l i := by exact_mod_cast (show k i + 1 ≤ l i by omega)
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have H : (l i : ℝ) + 1 ≤ k i := by exact_mod_cast (show l i + 1 ≤ k i by omega)
      rw [abs_of_nonneg (by linarith)]
      linarith
  have H := PiLp.norm_apply_le (OAI.Analysis.Fourier.WavePackets.integerVector k - OAI.Analysis.Fourier.WavePackets.integerVector l) i
  change |(k i : ℝ) - (l i : ℝ)| ≤ ‖OAI.Analysis.Fourier.WavePackets.integerVector k - OAI.Analysis.Fourier.WavePackets.integerVector l‖ at H
  exact hdiff.trans (by simpa only [dist_eq_norm] using H)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integerVector_image_separated {n : ℕ} (E : Finset (Fin n → ℤ)) :
    ∀ z ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector, ∀ w ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector,
      z ≠ w → 1 ≤ dist z w := by
  classical
  intro z hz w hw hzw
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hw
  exact integerVector_dist_ge_one (fun h ↦ hzw (congrArg OAI.Analysis.Fourier.WavePackets.integerVector h))

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2101

noncomputable section WrapFile2102
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticePhaseSum {n : ℕ} (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) : Space n → ℂ :=
  fun ξ ↦ ∑ k ∈ E, a k * Complex.exp (-Complex.I * ((inner ℝ (OAI.Analysis.Fourier.WavePackets.integerVector k) ξ : ℝ) : ℂ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_integerVector {n : ℕ} (E : Finset (Fin n → ℤ))
    (a : (Fin n → ℤ) → ℂ) :
    finitePhaseSum (E.image OAI.Analysis.Fourier.WavePackets.integerVector)
      (Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0)) = latticePhaseSum E a := by
  classical
  funext ξ
  unfold finitePhaseSum latticePhaseSum
  rw [Finset.sum_image]
  · simp only [OAI.Analysis.Fourier.WavePackets.integerVector_injective.extend_apply]
  · intro i hi j hj hij
    exact OAI.Analysis.Fourier.WavePackets.integerVector_injective hij

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticePhaseSum_bound_of_separated {n : ℕ} {p : ℝ≥0∞} {q : ℝ} {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Space n),
      (∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w) → ∀ a : Space n → ℂ,
        eLpNorm (finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((∑ z ∈ E, ‖a z‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    eLpNorm (latticePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  classical
  have H := hbound (E.image OAI.Analysis.Fourier.WavePackets.integerVector) (integerVector_image_separated E)
    (Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0))
  rw [finitePhaseSum_integerVector] at H
  have he : (∑ z ∈ E.image OAI.Analysis.Fourier.WavePackets.integerVector,
      ‖Function.extend OAI.Analysis.Fourier.WavePackets.integerVector a (fun _ ↦ 0) z‖ ^ q) =
      ∑ k ∈ E, ‖a k‖ ^ q := by
    rw [Finset.sum_image]
    · simp only [OAI.Analysis.Fourier.WavePackets.integerVector_injective.extend_apply]
    · intro i hi j hj hij
      exact OAI.Analysis.Fourier.WavePackets.integerVector_injective hij
  rwa [he] at H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2102

noncomputable section WrapFile2105
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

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
theorem measurableSet_unitCell (n : ℕ) : MeasurableSet (OAI.Analysis.Fourier.WavePackets.unitCell n) := by
  exact ZSpan.fundamentalDomain_measurableSet _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_unitCell (n : ℕ) : volume (OAI.Analysis.Fourier.WavePackets.unitCell n) = 1 := by
  have H := OAI.Analysis.Fourier.WavePackets.lintegral_torus_eq_unitCell (n := n) (fun _ ↦ (1 : ℝ≥0∞))
  simpa only [lintegral_one, Measure.restrict_apply_univ, measure_univ] using H.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
instance unitCell_isProbabilityMeasure (n : ℕ) :
    IsProbabilityMeasure ((volume : Measure (Space n)).restrict (OAI.Analysis.Fourier.WavePackets.unitCell n)) := by
  constructor
  rw [Measure.restrict_apply_univ, volume_unitCell]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2105

noncomputable section WrapFile2080
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_finite_ball_union_le {n : ℕ} (E : Finset (Space n)) (r : ℝ) :
    volume (⋃ z ∈ E, ball z r) ≤ (E.card : ℝ≥0∞) * volume (ball (0 : Space n) r) := by
  have he (z : Space n) : volume (ball z r) = volume (ball (0 : Space n) r) := by
    have h := measure_preimage_add (volume : Measure (Space n)) z (ball z r)
    have hs : (fun x ↦ z + x) ⁻¹' ball z r = ball 0 r := by
      ext x
      simp only [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero]
    rw [hs] at h
    exact h.symm
  calc
    _ ≤ ∑ z ∈ E, volume (ball z r) := measure_biUnion_finset_le E _
    _ = _ := by simp only [he, Finset.sum_const, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_separatedBumpSum_le {n : ℕ} {p : ℝ} (hp : 0 < p)
    (E : Finset (Space n)) (a : Space n → ℂ)
    (hsep : ∀ z ∈ E, ∀ w ∈ E, z ≠ w → 1 ≤ dist z w)
    (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) :
    eLpNorm (separatedBumpSum E a) (ENNReal.ofReal p) volume ≤
      ((E.card : ℝ≥0∞) * volume (ball (0 : Space n) (1 / 4))) ^ (1 / p) := by
  have H := eLpNorm_le_bound_mul_measure volume
    (measurable_separatedBumpSum E a).aestronglyMeasurable
    (E.measurableSet_biUnion (fun _ _ ↦ measurableSet_ball)) (by norm_num : (0 : ℝ) ≤ 1)
    (separatedBumpSum_norm_le_one E a hsep ha)
    (E := ⋃ z ∈ E, ball z (1 / 4))
    (by
      intro x hx
      apply separatedBumpSum_eq_zero
      simpa only [mem_iUnion, not_exists, not_and] using hx) hp
  simp only [ENNReal.ofReal_one, one_mul] at H
  exact H.trans (ENNReal.rpow_le_rpow (volume_finite_ball_union_le E _) (by positivity))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_finitePhaseSum_le_bumps {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (p : ℝ≥0∞) :
    ENNReal.ofReal (volume.real (ball (0 : Space n) (1 / 4)) / 2) *
        eLpNorm (finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  let c := volume.real (ball (0 : Space n) (1 / 4)) / 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have H : eLpNorm ((c : ℂ) • finitePhaseSum E a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (separatedBumpSum E a)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    apply eLpNorm_mono_ae ((continuous_finitePhaseSum E a).const_smul (c : ℂ)).aestronglyMeasurable
    filter_upwards [OAI.OMeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ξ hξ
    have Hlow := small_ball_fourier_lower (n := n) (r := 1 / 4) le_rfl (le_of_eq hξ)
    rw [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
      angularFourier_separatedBumpSum, norm_mul]
    exact mul_le_mul_of_nonneg_right Hlow (norm_nonneg _)
  simpa only [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hc] using H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2080

noncomputable section WrapFile2108
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem summable_unitCell_integrals {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Summable (fun k : Fin n → ℤ ↦ ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) := by
  have H : (∑' k : Fin n → ℤ, ‖∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ) ≤ ∫⁻ x, ‖f x‖ₑ := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
          ‖f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)‖ₑ := by
        exact ENNReal.tsum_le_tsum (fun k ↦ enorm_integral_le_lintegral_enorm _)
      _ = _ := (OAI.Analysis.Fourier.WavePackets.lintegral_eq_tsum_unitCell (fun x ↦ ‖f x‖ₑ)).symm
  exact (tsum_enorm_ne_top_iff_summable_norm.mp
    (ne_of_lt (H.trans_lt hf.hasFiniteIntegral))).of_norm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasSum_unitCell_integrals {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    HasSum (fun k : Fin n → ℤ ↦ ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n,
      f (OAI.Analysis.Fourier.WavePackets.integerVector k + y)) (∫ x, f x) := by
  rw [OAI.Analysis.Fourier.WavePackets.integral_eq_tsum_unitCell hf]
  exact (summable_unitCell_integrals hf).hasSum

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2108

noncomputable section WrapFile2109
open OAI.Analysis.Fourier.Wave

open Filter
open scoped BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def latticeBox (n N : ℕ) : Finset (Fin n → ℤ) :=
  Finset.Icc (fun _ ↦ -(N : ℤ)) (fun _ ↦ (N : ℤ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem latticeBox_monotone (n : ℕ) : Monotone (latticeBox n) := by
  intro M N hMN k hk
  have hMN' : (M : ℤ) ≤ N := by exact_mod_cast hMN
  simp only [latticeBox, Finset.mem_Icc] at hk ⊢
  exact ⟨fun i ↦ (neg_le_neg hMN').trans (hk.1 i), fun i ↦ (hk.2 i).trans hMN'⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_mem_latticeBox {n : ℕ} (k : Fin n → ℤ) : ∃ N, k ∈ latticeBox n N := by
  classical
  let N := Finset.univ.sup (fun i : Fin n ↦ (k i).natAbs)
  have hi (i : Fin n) : |k i| ≤ (N : ℤ) := by
    have H : (k i).natAbs ≤ N := Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast H
  refine ⟨N, ?_⟩
  simp only [latticeBox, Finset.mem_Icc]
  exact ⟨fun i ↦ (abs_le.mp (hi i)).1, fun i ↦ (abs_le.mp (hi i)).2⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_latticeBox (n : ℕ) : Tendsto (latticeBox n) atTop atTop :=
  (latticeBox_monotone n).tendsto_atTop_finset exists_mem_latticeBox

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_unitCell_integral_boxes {n : ℕ} {f : Space n → ℂ} (hf : MeasureTheory.Integrable f) :
    Tendsto (fun N ↦ ∑ k ∈ latticeBox n N,
      ∫ y in OAI.Analysis.Fourier.WavePackets.unitCell n, f (OAI.Analysis.Fourier.WavePackets.integerVector k + y))
      atTop (𝓝 (∫ x, f x)) :=
  (hasSum_unitCell_integrals hf).comp (tendsto_latticeBox n)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2109

noncomputable section WrapFile2104
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lattice_bound_lower_output {n : ℕ} {p q : ℝ}
    (hq : 0 < q) (hqp : q ≤ p) {C : ℝ≥0∞}
    (hbound : ∀ E : Finset (Fin n → ℤ), ∀ a : (Fin n → ℤ) → ℂ,
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)))
    (E : Finset (Fin n → ℤ)) (a : (Fin n → ℤ) → ℂ) :
    eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p)) *
        ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q)) := by
  have hp : 0 < p := hq.trans_le hqp
  have hm : AEStronglyMeasurable (latticePhaseSum E a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    rw [← finitePhaseSum_integerVector]
    exact (continuous_finitePhaseSum _ _).aestronglyMeasurable
  have H := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqp) hm
  have H' : eLpNorm (latticePhaseSum E a) (ENNReal.ofReal q) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      eLpNorm (latticePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p) := by
    simpa only [ENNReal.toReal_ofReal hq.le, ENNReal.toReal_ofReal hp.le] using H
  calc
    _ ≤ _ := H'
    _ ≤ (C * ENNReal.ofReal ((∑ k ∈ E, ‖a k‖ ^ q) ^ (1 / q))) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ) ^ (1 / q - 1 / p) := by gcongr; exact hbound E a
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2104

noncomputable section WrapFile2070
open MeasureTheory Set Filter
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weighted_small_phase_lower {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w θ : X → ℝ} (hw : Integrable w μ) (hw0 : ∀ x, 0 ≤ w x) (hθ : Measurable θ)
    (hsmall : ∀ x, w x ≠ 0 → |θ x| ≤ 1 / 4) :
    (∫ x, w x ∂μ) / 2 ≤ ‖∫ x, Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ) ∂μ‖ := by
  have hm : AEStronglyMeasurable (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)) μ := by
    exact (((Complex.measurable_ofReal.comp hθ).const_mul Complex.I).cexp.aestronglyMeasurable).mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hw.aestronglyMeasurable)
  have hi : Integrable (fun x ↦ Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)) μ := by
    apply hw.mono' hm
    filter_upwards [] with x
    simp [Complex.norm_exp, abs_of_nonneg (hw0 x)]
  have hl (x : X) : (1 / 2 : ℝ) * w x ≤
      (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re := by
    by_cases hx : w x = 0
    · simp [hx]
    · have hb := abs_le.mp (hsmall x hx)
      have hc := Real.one_sub_sq_div_two_le_cos (x := θ x)
      have hcos : (1 / 2 : ℝ) ≤ Real.cos (θ x) := by nlinarith
      have he : (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re =
          Real.cos (θ x) * w x := by simp [Complex.mul_re, Complex.exp_re]
      rw [he]
      exact mul_le_mul_of_nonneg_right hcos (hw0 x)
  calc
    _ = ∫ x, (1 / 2 : ℝ) * w x ∂μ := by rw [integral_const_mul]; ring
    _ ≤ ∫ x, (Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ)).re ∂μ :=
      integral_mono (hw.const_mul _) hi.re hl
    _ = (∫ x, Complex.exp (Complex.I * (θ x : ℂ)) * (w x : ℂ) ∂μ).re := integral_re hi
    _ ≤ _ := Complex.re_le_norm _

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2070

noncomputable section WrapFile2069
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_schwartz_angularInverse_pair {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ u : SchwartzMap (Space n) ℂ, (u : Space n → ℂ) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ ∧
      ∀ ξ, OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = χ ξ := by
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let g : SchwartzMap (Space n) ℂ := OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate (2 * Real.pi) hp (hc.toSchwartzMap hχ)
  refine ⟨𝓕⁻ g, ?_, ?_⟩
  · funext x
    rw [OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled, SchwartzMap.fourierInv_coe]
    rfl
  · intro ξ
    have he : (2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ) = ξ := by
      rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
    conv_lhs => rw [← he]
    rw [OAI.Analysis.Fourier.Wave.angularFourier_scaled]
    change (𝓕 (𝓕⁻ g) : SchwartzMap (Space n) ℂ) ((2 * Real.pi)⁻¹ • ξ) = _
    rw [FourierTransform.fourier_fourierInv_eq]
    change χ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • ξ)) = χ ξ
    rw [he]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2069

noncomputable section WrapFile2071
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparse_cutoff_exists (n : ℕ) :
    ∃ u : SchwartzMap (Space n) ℂ, ∃ c : ℝ, 0 < c ∧
      (∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖) ∧
      (∀ ξ, star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) = OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ) ∧
      (∀ ξ, ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ‖ ≤ 1) ∧
      (∀ ξ, 1 / 8 ≤ ‖ξ‖ → OAI.Analysis.Fourier.LocalSmoothing.angularFourier u ξ = 0) := by
  let b : ContDiffBump (0 : Space n) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  let χ : Space n → ℂ := fun ξ ↦ (b ξ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hχs : Function.support χ = Function.support b := by
    ext ξ
    simp only [Function.mem_support, χ, ne_eq, Complex.ofReal_eq_zero]
  have hχc : HasCompactSupport χ := by
    change IsCompact (closure (Function.support χ))
    rw [hχs]
    exact b.hasCompactSupport
  have hbi : Integrable b := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hbp : 0 < ∫ ξ, b ξ := by
    apply (integral_pos_iff_support_of_nonneg b.nonneg' hbi).mpr
    rw [b.support_eq]
    exact measure_ball_pos volume _ (by norm_num [b])
  obtain ⟨u, hu, hFu⟩ := exists_schwartz_angularInverse_pair hχ hχc
  let N : ℝ := ((2 * Real.pi) ^ n)⁻¹
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨u, N * (∫ ξ, b ξ) / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hphase : ∀ ξ, b ξ ≠ 0 → |inner ℝ x ξ| ≤ 1 / 4 := by
      intro ξ hξ
      have hb : ‖ξ‖ < 1 / 8 := by
        have : ξ ∈ Function.support b := hξ
        rw [b.support_eq] at this
        simpa only [b, mem_ball, dist_zero_right] using this
      calc
        _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ ≤ 1 / 4 := by linarith
    have H := weighted_small_phase_lower hbi b.nonneg'
      (show Measurable (fun ξ : Space n ↦ inner ℝ x ξ) by fun_prop) hphase
    have hxU := congrFun hu x
    rw [hxU, OAI.Analysis.Fourier.LocalSmoothing.angularInverse, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
    change N * (∫ ξ, b ξ) / 2 ≤ N * ‖∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * (b ξ : ℂ)‖
    nlinarith
  · intro ξ
    rw [hFu]
    simp only [χ, Complex.star_def, Complex.conj_ofReal]
  · intro ξ
    rw [hFu]
    simpa only [χ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b.nonneg] using b.le_one (x := ξ)
  · intro ξ hξ
    rw [hFu]
    have hb : b ξ = 0 := b.zero_of_le_dist (by simpa only [b, dist_zero_right] using hξ)
    simp only [χ, hb, Complex.ofReal_zero]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2071

noncomputable section WrapFile2072
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ) (R : ℝ)
    (z : Space n) (f : Space n → ℂ) : Space n → ℂ :=
  (ball 0 R).indicator (fun x ↦ f (x + z) / u (R⁻¹ • x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Space n) {f : Space n → ℂ} (hf : Measurable f) :
    Measurable (sparsePiece u R z f) := by
  apply Measurable.indicator _ measurableSet_ball
  exact (hf.comp (measurable_id.add_const z)).div (u.continuous.measurable.comp (by fun_prop))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparsePiece_support {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    (R : ℝ) (z : Space n) (f : Space n → ℂ) (x : Space n) (hx : R < ‖x‖) :
    sparsePiece u R z f x = 0 := by
  exact indicator_of_notMem (by simpa only [mem_ball, dist_zero_right, not_lt] using hx.le) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sparsePiece_le {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) (f : Space n → ℂ) (x : Space n) :
    ‖sparsePiece u R z f x‖ ≤ c⁻¹ * ‖(ball 0 R).indicator (fun x ↦ f (x + z)) x‖ := by
  by_cases hx : x ∈ ball (0 : Space n) R
  · have hx' : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx
    have hunit : ‖R⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      exact (inv_mul_le_iff₀ hR).mpr (by linarith)
    have hux := hu _ hunit
    have hpos : 0 < ‖u (R⁻¹ • x)‖ := hc.trans_le hux
    rw [sparsePiece, indicator_of_mem hx, indicator_of_mem hx, norm_div, div_eq_mul_inv, mul_comm c⁻¹]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc hux) (norm_nonneg _)
  · rw [sparsePiece, indicator_of_notMem hx, indicator_of_notMem hx, norm_zero, mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparsePiece_recover {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) (f : Space n → ℂ) (x : Space n) :
    sparsePiece u R z f (x - z) * u (R⁻¹ • (x - z)) = (ball z R).indicator f x := by
  by_cases hx : x ∈ ball z R
  · have hx' : x - z ∈ ball (0 : Space n) R := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
    have hunit : ‖R⁻¹ • (x - z)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
      apply (inv_mul_le_iff₀ hR).mpr
      have hxnorm : ‖x - z‖ < R := by simpa only [mem_ball, dist_zero_right] using hx'
      simpa only [mul_one] using hxnorm.le
    have hne : u (R⁻¹ • (x - z)) ≠ 0 := norm_pos_iff.mp (hc.trans_le (hu _ hunit))
    rw [sparsePiece, indicator_of_mem hx', indicator_of_mem hx, sub_add_cancel,
      div_mul_cancel₀ _ hne]
  · have hx' : x - z ∉ ball (0 : Space n) R := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hx
    rw [sparsePiece, indicator_of_notMem hx', indicator_of_notMem hx, zero_mul]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2072

noncomputable section WrapFile2073
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_sparsePiece {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) {f : Space n → ℂ} (hfm : Measurable f) (hf : Integrable f) :
    Integrable (sparsePiece u R z f) := by
  have ht : Integrable (fun x ↦ f (x + z)) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hf
  have hi : Integrable ((ball (0 : Space n) R).indicator (fun x ↦ f (x + z))) :=
    ht.indicator measurableSet_ball
  apply (hi.norm.const_mul c⁻¹).mono' (measurable_sparsePiece u R z hfm).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_sparsePiece_le u hc hR hu z f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sparsePiece_indicator_translate {n : ℕ} (R : ℝ) (z : Space n)
    (f : Space n → ℂ) (x : Space n) :
    (ball (0 : Space n) R).indicator (fun y ↦ f (y + z)) x =
      (ball z R).indicator f (x + z) := by
  have he : x ∈ ball (0 : Space n) R ↔ x + z ∈ ball z R := by
    simp only [mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_right]
  by_cases hx : x ∈ ball (0 : Space n) R
  · rw [indicator_of_mem hx, indicator_of_mem (he.mp hx)]
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (he.mpr h))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_sparsePiece_le {n : ℕ} (u : SchwartzMap (Space n) ℂ)
    {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (hu : ∀ x, ‖x‖ ≤ 1 → c ≤ ‖u x‖)
    (z : Space n) {f : Space n → ℂ} (hf : Measurable f) (p : ℝ≥0∞) :
    eLpNorm (sparsePiece u R z f) p volume ≤
      ENNReal.ofReal c⁻¹ * eLpNorm ((ball z R).indicator f) p volume := by
  let g := (ball (0 : Space n) R).indicator (fun x ↦ f (x + z))
  have hg : Measurable g := (hf.comp (measurable_id.add_const z)).indicator measurableSet_ball
  have H : eLpNorm (sparsePiece u R z f) p volume ≤ eLpNorm ((c⁻¹ : ℂ) • g) p volume := by
    apply eLpNorm_mono_ae (measurable_sparsePiece u R z hf).aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Pi.smul_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hc, g] using norm_sparsePiece_le u hc hR hu z f x
  have he : eLpNorm g p volume = eLpNorm ((ball z R).indicator f) p volume := by
    have htranslate : g = ((ball z R).indicator f) ∘ (fun x ↦ x + z) := by
      funext x
      exact sparsePiece_indicator_translate R z f x
    rw [htranslate]
    exact eLpNorm_comp_measurePreserving (hf.indicator measurableSet_ball).aestronglyMeasurable
      (measurePreserving_add_right volume z)
  rw [eLpNorm_const_smul, ← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hc, he] at H
  exact H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2073

noncomputable section WrapFile2115
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_threshold_mul_rpow {x t a : ℝ}
    (ht : 0 < t) (htx : t ≤ x) (ha : 1 ≤ a) :
    x ≤ t ^ (1 - a) * x ^ a := by
  have hx : 0 < x := ht.trans_le htx
  have hm := Real.rpow_le_rpow_of_nonpos ht htx (by linarith : 1 - a ≤ 0)
  calc
    x = x ^ (1 - a) * x ^ a := by
      rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hx.le _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem rpow_le_threshold_mul_rpow {x t a s : ℝ}
    (hx : 0 ≤ x) (hxt : x ≤ t) (ha : 0 < a) (has : a ≤ s) :
    x ^ s ≤ t ^ (s - a) * x ^ a := by
  by_cases hx0 : x = 0
  · subst x
    rw [Real.zero_rpow (by linarith : s ≠ 0), Real.zero_rpow ha.ne', mul_zero]
  · have hx : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    calc
      x ^ s = x ^ (s - a) * x ^ a := by
        rw [← Real.rpow_add hx, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hx.le hxt (sub_nonneg.mpr has)) (Real.rpow_nonneg hx.le _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_amplitudeHigh_le_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {t a : ℝ} (ht : 0 < t) (ha : 1 ≤ a) :
    (∫⁻ x, ‖amplitudeHigh f t x‖ₑ ∂μ) ≤
      ENNReal.ofReal (t ^ (1 - a)) * ∫⁻ x, ‖f x‖ₑ ^ a ∂μ := by
  rw [← lintegral_const_mul _ (hf.enorm.pow_const a)]
  apply lintegral_mono
  intro x
  by_cases hx : t < ‖f x‖
  · have H := ENNReal.ofReal_le_ofReal (norm_le_threshold_mul_rpow ht hx.le ha)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ a), ofReal_norm] at H
    simpa [amplitudeHigh, hx] using H
  · simp [amplitudeHigh, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_amplitudeLow_le_moment
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {t a s : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (has : a ≤ s) :
    (∫⁻ x, ‖amplitudeLow f t x‖ₑ ^ s ∂μ) ≤
      ENNReal.ofReal (t ^ (s - a)) * ∫⁻ x, ‖f x‖ₑ ^ a ∂μ := by
  rw [← lintegral_const_mul _ (hf.enorm.pow_const a)]
  apply lintegral_mono
  intro x
  by_cases hx : ‖f x‖ ≤ t
  · have H := ENNReal.ofReal_le_ofReal (rpow_le_threshold_mul_rpow (norm_nonneg (f x)) hx ha has)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht _),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ s),
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le, ofReal_norm] at H
    simpa [amplitudeLow, hx] using H
  · simp [amplitudeLow, hx, show 0 < s by linarith]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2115

noncomputable section WrapFile2116
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_add {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ f ω + g ω) x = OAI.Analysis.Fourier.Restriction.sphericalExtension f x + OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, mul_add]
  exact integral_add (spherical_integrand_integrable hf x) (spherical_integrand_integrable hg x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_weak_mixed_parameter {n : ℕ} {a s : ℝ}
    (ha : 1 < a) (has : a ≤ s) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    volume {x | 2 * τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} ≤
      (C ^ s * ENNReal.ofReal (τ ^ (s - a))) / ENNReal.ofReal (τ ^ (1 - a)) ^ s := by
  have hs : 0 < s := by linarith
  have hL : 0 < τ ^ (1 - a) := Real.rpow_pos_of_pos hτ _
  have hhi := integrable_amplitudeHigh hgm hgi τ
  have hlo := integrable_amplitudeLow hgm hgi τ
  have hlowMeas : AEStronglyMeasurable (amplitudeLow g τ) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := hlo.aestronglyMeasurable
  have hlowLp : MemLp (amplitudeLow g τ) (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    MemLp.of_enorm_bound hlowMeas ENNReal.ofReal_ne_top
      (Filter.Eventually.of_forall (enorm_amplitudeLow_le g hτ.le))
  have hhighBound (x : Space n) : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ ≤ τ ^ (1 - a) := by
    have H : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ₑ ≤ ENNReal.ofReal (τ ^ (1 - a)) := by
      calc
        _ ≤ ∫⁻ ω, ‖amplitudeHigh g τ ω‖ₑ ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := enorm_sphericalExtension_le _ _
        _ ≤ ENNReal.ofReal (τ ^ (1 - a)) * ∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
          lintegral_amplitudeHigh_le_moment (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hgm hτ ha.le
        _ ≤ ENNReal.ofReal (τ ^ (1 - a)) * 1 := by gcongr
        _ = _ := mul_one _
    exact (ENNReal.ofReal_le_ofReal_iff hL.le).mp (by simpa only [ofReal_norm] using H)
  have hlowMoment : (∫⁻ ω, ‖amplitudeLow g τ ω‖ₑ ^ s ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (τ ^ (s - a)) := by
    calc
      _ ≤ ENNReal.ofReal (τ ^ (s - a)) * ∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
        lintegral_amplitudeLow_le_moment (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hgm hτ.le (by linarith) has
      _ ≤ ENNReal.ofReal (τ ^ (s - a)) * 1 := by gcongr
      _ = _ := mul_one _
  have hELow : AEStronglyMeasurable (OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ)) volume :=
    (continuous_sphericalExtension hlo).aestronglyMeasurable
  have hELowMoment : (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ₑ ^ s) ≤
      C ^ s * ENNReal.ofReal (τ ^ (s - a)) := by
    rw [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hs hELow]
    calc
      _ ≤ (C * eLpNorm (amplitudeLow g τ) (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) ^ s :=
        ENNReal.rpow_le_rpow (hdiag _ hlowLp) hs.le
      _ = C ^ s * ∫⁻ ω, ‖amplitudeLow g τ ω‖ₑ ^ s ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hs hlowMeas]
      _ ≤ _ := mul_le_mul le_rfl hlowMoment zero_le zero_le
  calc
    _ ≤ volume {x | τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖} := by
      apply measure_mono
      intro x hx
      have he := sphericalExtension_add hhi hlo x
      rw [amplitudeHigh_add_low] at he
      have hn : ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤
          ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeHigh g τ) x‖ + ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ := by
        rw [he]
        exact norm_add_le _ _
      have hh := hhighBound x
      show τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖
      change 2 * τ ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ at hx
      linarith
    _ ≤ (∫⁻ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (amplitudeLow g τ) x‖ₑ ^ s) /
        ENNReal.ofReal (τ ^ (1 - a)) ^ s :=
      measure_norm_gt_le_moment volume (continuous_sphericalExtension hlo).measurable hs hL
    _ ≤ _ := by gcongr

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2116

noncomputable section WrapFile2120
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_enorm_le_measure_add_one
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℂ} (hf : Measurable f) {a : ℝ} (ha : 1 ≤ a)
    (hfn : (∫⁻ x, ‖f x‖ₑ ^ a ∂μ) ≤ 1) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ μ univ + 1 := by
  have hhigh : (∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ ∂μ) ≤ 1 := by
    have H := lintegral_amplitudeHigh_le_moment μ hf (by norm_num : (0 : ℝ) < 1) ha
    simpa only [Real.one_rpow, ENNReal.ofReal_one, one_mul] using H.trans (by
      simpa only [Real.one_rpow, ENNReal.ofReal_one, one_mul] using hfn)
  have hlow : (∫⁻ x, ‖amplitudeLow f 1 x‖ₑ ∂μ) ≤ μ univ := by
    calc
      _ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x ↦ by
        simpa only [ENNReal.ofReal_one] using enorm_amplitudeLow_le f (by norm_num : (0 : ℝ) ≤ 1) x
      _ = _ := by simp
  calc
    _ ≤ ∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ + ‖amplitudeLow f 1 x‖ₑ ∂μ :=
      lintegral_mono fun x ↦ by
        conv_lhs => rw [← amplitudeHigh_add_low f 1]
        exact enorm_add_le _ _
    _ = (∫⁻ x, ‖amplitudeHigh f 1 x‖ₑ ∂μ) +
        ∫⁻ x, ‖amplitudeLow f 1 x‖ₑ ∂μ :=
      lintegral_add_left (hf.indicator (measurableSet_lt measurable_const hf.norm)).enorm _
    _ ≤ 1 + μ univ := add_le_add hhigh hlow
    _ = _ := add_comm _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_sphericalExtension_le_of_normalized_moment
    {n : ℕ} {g : Space n → ℂ} (hg : Measurable g) {a : ℝ} (ha : 1 ≤ a)
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1 := by
  have H := (enorm_sphericalExtension_le g x).trans
    (lintegral_enorm_le_measure_add_one (OAI.Analysis.Fourier.Restriction.sphereMeasure n) hg ha hgn)
  have ht : OAI.Analysis.Fourier.Restriction.sphereMeasure n univ + 1 ≠ (⊤ : ℝ≥0∞) := by finiteness
  have Hr := ENNReal.toReal_mono ht H
  simpa [ENNReal.toReal_add (measure_ne_top _ _) (by simp : (1 : ℝ≥0∞) ≠ ⊤)] using Hr

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2120

noncomputable section WrapFile2081
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_bound_of_finite_cover {n : ℕ} {ι : Type*}
    (I : Finset ι) (U : ι → Set (Space n)) (hUm : ∀ i, MeasurableSet (U i))
    (B : ι → ℝ≥0∞) {p q : ℝ≥0∞} (hq : 1 ≤ q)
    (hlocal : ∀ i ∈ I, ∀ g : Space n → ℂ, Measurable g → Integrable g →
      (∀ x, x ∉ U i → g x = 0) →
        eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier g) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ B i * eLpNorm g p volume)
    {f : Space n → ℂ} (hf : Measurable f) (hfi : Integrable f)
    (hfs : ∀ x, (∀ i ∈ I, x ∉ U i) → f x = 0) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (∑ i ∈ I, B i) * eLpNorm f p volume := by
  classical
  induction I using Finset.induction_on generalizing f with
  | empty =>
    have he : f = (fun _ ↦ 0) := funext fun x ↦ hfs x (by simp)
    have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun _ : Space n ↦ (0 : ℂ)) = (fun _ ↦ 0) := by
      funext ξ
      simp [OAI.Analysis.Fourier.LocalSmoothing.angularFourier]
    rw [he, hF]
    simp
  | @insert i I hi ih =>
    let g := (U i).indicator f
    let h := (U i)ᶜ.indicator f
    have hgm : Measurable g := hf.indicator (hUm i)
    have hhm : Measurable h := hf.indicator (hUm i).compl
    have hgi : Integrable g := hfi.indicator (hUm i)
    have hhi : Integrable h := hfi.indicator (hUm i).compl
    have hgsub : eLpNorm g p volume ≤ eLpNorm f p volume := by
      apply eLpNorm_mono hgm.aestronglyMeasurable
      intro x
      by_cases hx : x ∈ U i <;> simp [g, hx]
    have hhsub : eLpNorm h p volume ≤ eLpNorm f p volume := by
      apply eLpNorm_mono hhm.aestronglyMeasurable
      intro x
      by_cases hx : x ∈ U i <;> simp [h, hx]
    have hgs : ∀ x, x ∉ U i → g x = 0 := by
      intro x hx
      simp [g, hx]
    have hhs : ∀ x, (∀ j ∈ I, x ∉ U j) → h x = 0 := by
      intro x hx
      by_cases hxi : x ∈ U i
      · simp [h, hxi]
      · have hz : f x = 0 := hfs x (by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hxi
          · exact hx j hj)
        simp [h, hz]
    have Hg := hlocal i (Finset.mem_insert_self _ _) g hgm hgi hgs
    have Hh := ih (fun j hj ↦ hlocal j (Finset.mem_insert_of_mem hj)) hhm hhi hhs
    have hsum : f = (fun x ↦ g x + h x) := by
      funext x
      by_cases hx : x ∈ U i <;> simp [g, h, hx]
    have hF : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f = (fun ξ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ + OAI.Analysis.Fourier.LocalSmoothing.angularFourier h ξ) := by
      funext ξ
      rw [hsum]
      exact angularFourier_add hgi hhi ξ
    rw [hF, Finset.sum_insert hi]
    calc
      _ ≤ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier g) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) + eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier h) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := eLpNorm_add_le hq
      _ ≤ B i * eLpNorm g p volume + (∑ j ∈ I, B j) * eLpNorm h p volume := add_le_add Hg Hh
      _ ≤ B i * eLpNorm f p volume + (∑ j ∈ I, B j) * eLpNorm f p volume := by gcongr
      _ = _ := (add_mul _ _ _).symm

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2081

noncomputable section WrapFile2095
open scoped BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_card_norm_gt_le {X : Type*} (E : Finset X) (a : X → ℂ)
    {q l : ℝ} (hq : 0 < q) (hl : 0 < l)
    (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1) :
    ((E.filter (fun z ↦ l < ‖a z‖)).card : ℝ) ≤ l ^ (-q) := by
  classical
  let S := E.filter (fun z ↦ l < ‖a z‖)
  have H : (S.card : ℝ) * l ^ q ≤ 1 := by
    calc
      _ = ∑ z ∈ S, l ^ q := by simp
      _ ≤ ∑ z ∈ S, ‖a z‖ ^ q := by
        apply Finset.sum_le_sum
        intro z hz
        exact Real.rpow_le_rpow hl.le (Finset.mem_filter.mp hz).2.le hq.le
      _ ≤ ∑ z ∈ E, ‖a z‖ ^ q := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro z hz hzs
        positivity
      _ ≤ 1 := hsum
  have HH := (le_div_iff₀ (Real.rpow_pos_of_pos hl q)).mpr H
  simpa only [one_div, Real.rpow_neg hl.le] using HH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_norm_le_one_of_sum_rpow_le_one {X : Type*} (E : Finset X) (a : X → ℂ)
    {q : ℝ} (hq : 0 < q) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1)
    {z : X} (hz : z ∈ E) : ‖a z‖ ≤ 1 := by
  have H : ‖a z‖ ^ q ≤ 1 :=
    (Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hz).trans hsum
  exact (Real.rpow_le_rpow_iff (norm_nonneg _) (by norm_num) hq).mp
    (by simpa only [Real.one_rpow] using H)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2095

noncomputable section WrapFile2096
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_const_mul {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (c : ℂ) :
    finitePhaseSum E (fun z ↦ c * a z) = c • finitePhaseSum E a := by
  funext ξ
  simp only [finitePhaseSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_band_filter {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (l u : ℝ) :
    finitePhaseSum E (amplitudeBand a l u) =
      finitePhaseSum (E.filter (fun z ↦ l < ‖a z‖)) (amplitudeBand a l u) := by
  classical
  funext ξ
  unfold finitePhaseSum
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro z hz hzs
  have hz' : ‖a z‖ ≤ l := by
    exact le_of_not_gt (fun h ↦ hzs (Finset.mem_filter.mpr ⟨hz, h⟩))
  rw [amplitudeBand_eq_zero_of_le a l u hz', zero_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_band_bound {n : ℕ} (E : Finset (Space n))
    {p : ℝ≥0∞} {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s) {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) → eLpNorm (finitePhaseSum S a) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        C * ENNReal.ofReal ((S.card : ℝ) ^ s))
    (a : Space n → ℂ) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1)
    {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    eLpNorm (finitePhaseSum E (amplitudeBand a l u)) p (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      C * ENNReal.ofReal (u * l ^ (-q * s)) := by
  classical
  let S := E.filter (fun z ↦ l < ‖a z‖)
  let b : Space n → ℂ := fun z ↦ (u : ℂ)⁻¹ * amplitudeBand a l u z
  have hb : ∀ z ∈ S, ‖b z‖ ≤ 1 := by
    intro z hz
    change ‖(u : ℂ)⁻¹ * amplitudeBand a l u z‖ ≤ 1
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    calc
      _ ≤ u⁻¹ * u := mul_le_mul_of_nonneg_left (norm_amplitudeBand_le_upper a l hu.le z) (by positivity)
      _ = 1 := inv_mul_cancel₀ hu.ne'
  have H := hres S (Finset.filter_subset _ _) b hb
  have hc := finite_card_norm_gt_le E a hq hl hsum
  have hpow : (S.card : ℝ) ^ s ≤ l ^ (-q * s) := by
    calc
      _ ≤ (l ^ (-q)) ^ s := Real.rpow_le_rpow (by positivity) hc hs
      _ = _ := (Real.rpow_mul hl.le _ _).symm
  have he : amplitudeBand a l u = (fun z ↦ (u : ℂ) * b z) := by
    funext z
    dsimp [b]
    rw [← mul_assoc, mul_inv_cancel₀ (show (u : ℂ) ≠ 0 by exact_mod_cast hu.ne'), one_mul]
  rw [finitePhaseSum_band_filter, he, finitePhaseSum_const_mul, eLpNorm_const_smul]
  have hnorm : ‖(u : ℂ)‖ₑ = ENNReal.ofReal u := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
  rw [hnorm]
  calc
    _ ≤ ENNReal.ofReal u * (C * ENNReal.ofReal ((S.card : ℝ) ^ s)) := by gcongr
    _ ≤ ENNReal.ofReal u * (C * ENNReal.ofReal (l ^ (-q * s))) := by gcongr
    _ = _ := by rw [ENNReal.ofReal_mul hu.le]; ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2096

noncomputable section WrapFile2097
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_high_monotone : Monotone (fun k : ℕ ↦ (2 : ℝ) ^ k) := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num) hij

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_low_antitone : Antitone (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [pow_succ]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudeBand_dyadic_decomposition {X : Type*} (f : X → ℂ) (N : ℕ) (x : X) :
    amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x =
      (∑ k ∈ Finset.range N, amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) x) +
      ∑ k ∈ Finset.range N, amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) x := by
  rw [sum_amplitudeBand_high f _ dyadic_high_monotone,
    sum_amplitudeBand_low f _ dyadic_low_antitone,
    amplitudeBand_eq_high_sub_high f (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 2) N)]
  simp only [pow_zero]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_amplitudeBand_dyadic {n : ℕ} {f : Space n → ℂ}
    (hf : Measurable f) (hfi : Integrable f) (N : ℕ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) ξ =
      (∑ k ∈ Finset.range N, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1))) ξ) +
      ∑ k ∈ Finset.range N, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ := by
  have he : amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) =
      fun x ↦ (∑ k ∈ Finset.range N, amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) x) +
        ∑ k ∈ Finset.range N, amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k) x :=
    funext (amplitudeBand_dyadic_decomposition f N)
  rw [he, angularFourier_add]
  · rw [angularFourier_sum, angularFourier_sum]
    · intro k hk
      exact integrable_amplitudeBand hf hfi _ _
    · intro k hk
      exact integrable_amplitudeBand hf hfi _ _
  · exact integrable_finsetSum _ (fun k hk ↦ integrable_amplitudeBand hf hfi _ _)
  · exact integrable_finsetSum _ (fun k hk ↦ integrable_amplitudeBand hf hfi _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_amplitudeBand_dyadic_le {n : ℕ} {f : Space n → ℂ}
    (hf : Measurable f) (hfi : Integrable f) {q : ℝ≥0∞} (hq : 1 ≤ q) (N : ℕ) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N))) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (∑ k ∈ Finset.range N, eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)))) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) +
      ∑ k ∈ Finset.range N, eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (amplitudeBand f ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k))) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have he := funext (angularFourier_amplitudeBand_dyadic hf hfi N)
  rw [he]
  apply (eLpNorm_add_le hq).trans
  have hs (T : ℕ → Space n → ℂ) :
      eLpNorm (fun x ↦ ∑ k ∈ Finset.range N, T k x) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ∑ k ∈ Finset.range N, eLpNorm (T k) q (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    have heT : (∑ k ∈ Finset.range N, T k) = (fun x ↦ ∑ k ∈ Finset.range N, T k x) := by
      funext x
      simp only [Finset.sum_apply]
    rw [← heT]
    exact eLpNorm_sum_le hq
  exact add_le_add (hs _) (hs _)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2097

noncomputable section WrapFile2098
open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pow_mul_rpow_band {b : ℝ} (hb : 0 < b) (k : ℕ) (t : ℝ) :
    b ^ k * (b ^ k) ^ t = (b ^ (1 + t)) ^ k := by
  calc
    _ = (b ^ k) ^ (1 + t) := by rw [Real.rpow_add (pow_pos hb k), Real.rpow_one]
    _ = _ := by
      rw [← Real.rpow_natCast_mul hb.le,
        show (k : ℝ) * (1 + t) = (1 + t) * k by ring,
        Real.rpow_mul_natCast hb.le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem high_band_weight {b : ℝ} (hb : 0 < b) (k : ℕ) (t : ℝ) :
    b ^ (k + 1) * (b ^ k) ^ t = b * (b ^ (1 + t)) ^ k := by
  rw [pow_succ]
  calc
    _ = b * (b ^ k * (b ^ k) ^ t) := by ring
    _ = _ := by rw [pow_mul_rpow_band hb]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem low_band_weight {b : ℝ} (hb : 0 < b) (k : ℕ) (t : ℝ) :
    b ^ k * (b ^ (k + 1)) ^ t = b ^ t * (b ^ (1 + t)) ^ k := by
  rw [pow_succ, Real.mul_rpow (pow_nonneg hb.le k) hb.le]
  calc
    _ = b ^ t * (b ^ k * (b ^ k) ^ t) := by ring
    _ = _ := by rw [pow_mul_rpow_band hb]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_mul_ofReal_geometric_le (A : ℝ≥0∞) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, A * ENNReal.ofReal (r ^ k)) ≤
      A * ENNReal.ofReal ((1 - r)⁻¹) := by
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ pow_nonneg hr0 k)]
  apply mul_le_mul le_rfl _ zero_le zero_le
  apply ENNReal.ofReal_le_ofReal
  simpa only [zero_add] using OAI.Analysis.Fourier.BochnerRiesz.sum_geometric_shift_le hr0 hr1 0 N

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2098

noncomputable section WrapFile2099
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_congr_on {n : ℕ} (E : Finset (Space n))
    {a b : Space n → ℂ} (hab : ∀ z ∈ E, a z = b z) :
    finitePhaseSum E a = finitePhaseSum E b := by
  funext ξ
  exact Finset.sum_congr rfl (fun z hz ↦ by rw [hab z hz])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_sum {n : ℕ} {ι : Type*} (E : Finset (Space n))
    (I : Finset ι) (a : ι → Space n → ℂ) :
    finitePhaseSum E (fun z ↦ ∑ i ∈ I, a i z) =
      fun ξ ↦ ∑ i ∈ I, finitePhaseSum E (a i) ξ := by
  funext ξ
  simp only [finitePhaseSum, Finset.sum_mul]
  exact Finset.sum_comm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_low_decomposition {n : ℕ} (E : Finset (Space n))
    (a : Space n → ℂ) (ha : ∀ z ∈ E, ‖a z‖ ≤ 1) (N : ℕ) :
    finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) =
      fun ξ ↦ ∑ k ∈ Finset.range N,
        finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ := by
  rw [← finitePhaseSum_sum]
  apply finitePhaseSum_congr_on
  intro z hz
  rw [amplitudeBand_dyadic_decomposition]
  have H : (∑ k ∈ Finset.range N, amplitudeBand a ((2 : ℝ) ^ k) ((2 : ℝ) ^ (k + 1)) z) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact amplitudeBand_eq_zero_of_le a _ _ ((ha z hz).trans (one_le_pow₀ (by norm_num)))
  rw [H, zero_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_normalized_bound {n : ℕ} (E : Finset (Space n))
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 ≤ s) (hqs : q * s < 1)
    {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum S a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((S.card : ℝ) ^ s))
    (a : Space n → ℂ) (hsum : (∑ z ∈ E, ‖a z‖ ^ q) ≤ 1) :
    eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) *
        ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (1 + -q * s))⁻¹) := by
  have hp0 : 0 < p := by linarith
  have hpE : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have ha : ∀ z ∈ E, ‖a z‖ ≤ 1 :=
    fun z hz ↦ finite_norm_le_one_of_sum_rpow_le_one E a hq hsum hz
  let ρ : ℝ := (1 / 2 : ℝ) ^ (1 + -q * s)
  have hρ : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have Hk (k : ℕ) :
      eLpNorm (finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)))
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) * ENNReal.ofReal (ρ ^ k) := by
    have H := finitePhaseSum_band_bound E hq hs hres a hsum
      (l := (1 / 2 : ℝ) ^ (k + 1)) (u := (1 / 2 : ℝ) ^ k) (by positivity) (by positivity)
    have he : (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ (k + 1)) ^ (-q * s) =
        (1 / 2 : ℝ) ^ (-q * s) * ρ ^ k := by
      rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
      rw [show (1 / 2 : ℝ) ^ k * (((1 / 2 : ℝ) ^ k) ^ (-q * s) *
          (1 / 2 : ℝ) ^ (-q * s)) =
        (1 / 2 : ℝ) ^ (-q * s) * ((1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ (-q * s)) by ring]
      rw [pow_mul_rpow_band (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [he, ENNReal.ofReal_mul (by positivity)] at H
    simpa only [mul_assoc] using H
  have hlim : ∀ ξ, Tendsto (fun N : ℕ ↦
      finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) ξ)
      atTop (𝓝 (finitePhaseSum E a ξ)) := by
    intro ξ
    exact tendsto_finsetSum E (fun z hz ↦ (tendsto_amplitudeBand a z).mul tendsto_const_nhds)
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
    (fun N ↦ (continuous_finitePhaseSum E _).aestronglyMeasurable)
    (continuous_finitePhaseSum E a).aestronglyMeasurable hlim hp0
  intro N
  rw [finitePhaseSum_low_decomposition E a ha N]
  have hsumNorm : eLpNorm (fun ξ ↦ ∑ k ∈ Finset.range N,
      finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ)
      (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ∑ k ∈ Finset.range N, eLpNorm
        (finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)))
        (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    have he : (fun ξ ↦ ∑ k ∈ Finset.range N,
        finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) ξ) =
        ∑ k ∈ Finset.range N,
          finitePhaseSum E (amplitudeBand a ((1 / 2 : ℝ) ^ (k + 1)) ((1 / 2 : ℝ) ^ k)) := by
      funext ξ
      simp only [Finset.sum_apply]
    rw [he]
    exact eLpNorm_sum_le hpE
  exact hsumNorm.trans ((Finset.sum_le_sum (fun k _ ↦ Hk k)).trans
    (sum_mul_ofReal_geometric_le _ (by dsimp [ρ]; positivity) hρ N))

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2099

noncomputable section WrapFile2100
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def phaseInterpolationConstant (q s : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  (C * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-q * s))) *
    ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ (1 + -q * s))⁻¹)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem phaseInterpolationConstant_ne_top {q s : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤) :
    phaseInterpolationConstant q s C ≠ ⊤ := by
  unfold phaseInterpolationConstant
  finiteness

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finitePhaseSum_strong_bound {n : ℕ} (E : Finset (Space n))
    {p q s : ℝ} (hp : 1 ≤ p) (hq : 0 < q) (hs : 0 ≤ s) (hqs : q * s < 1)
    {C : ℝ≥0∞}
    (hres : ∀ S : Finset (Space n), S ⊆ E → ∀ a : Space n → ℂ,
      (∀ z ∈ S, ‖a z‖ ≤ 1) →
        eLpNorm (finitePhaseSum S a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          C * ENNReal.ofReal ((S.card : ℝ) ^ s)) (a : Space n → ℂ) :
    eLpNorm (finitePhaseSum E a) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      phaseInterpolationConstant q s C * ENNReal.ofReal ((∑ z ∈ E, ‖a z‖ ^ q) ^ (1 / q)) := by
  let S : ℝ := ∑ z ∈ E, ‖a z‖ ^ q
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hS : S = 0
  · have ha : ∀ z ∈ E, a z = 0 := by
      intro z hz
      have H : ‖a z‖ ^ q ≤ 0 := by
        calc
          _ ≤ S := Finset.single_le_sum (fun w _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hz
          _ = 0 := hS
      have Hzero : ‖a z‖ ^ q = 0 := le_antisymm H (Real.rpow_nonneg (norm_nonneg _) _)
      have hn : ‖a z‖ = 0 := (Real.rpow_eq_zero (norm_nonneg _) hq.ne').mp Hzero
      exact norm_eq_zero.mp hn
    have hP : finitePhaseSum E a = 0 := by
      funext ξ
      apply Finset.sum_eq_zero
      intro z hz
      rw [ha z hz, zero_mul]
    rw [hP, eLpNorm_zero]
    exact zero_le
  have hSp : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
  let N := S ^ (1 / q)
  have hNp : 0 < N := Real.rpow_pos_of_pos hSp _
  have hNq : N ^ q = S := by
    dsimp [N]
    rw [← Real.rpow_mul hSp.le, one_div_mul_cancel hq.ne', Real.rpow_one]
  let b : Space n → ℂ := fun z ↦ ((N⁻¹ : ℝ) : ℂ) * a z
  have hsum : (∑ z ∈ E, ‖b z‖ ^ q) ≤ 1 := by
    have he (z : Space n) : ‖b z‖ ^ q = (N ^ q)⁻¹ * ‖a z‖ ^ q := by
      dsimp [b]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNp),
        Real.mul_rpow (inv_nonneg.mpr hNp.le) (norm_nonneg _), Real.inv_rpow hNp.le]
    simp_rw [he]
    rw [← Finset.mul_sum, hNq]
    change S⁻¹ * S ≤ 1
    rw [inv_mul_cancel₀ hS]
  have H := finitePhaseSum_normalized_bound E hp hq hs hqs hres b hsum
  have he : a = (fun z ↦ (N : ℂ) * b z) := by
    funext z
    dsimp [b]
    rw [Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (show (N : ℂ) ≠ 0 by exact_mod_cast hNp.ne'), one_mul]
  have hPeq : finitePhaseSum E a = (N : ℂ) • finitePhaseSum E b := by
    conv_lhs => rw [he]
    exact finitePhaseSum_const_mul E b (N : ℂ)
  rw [hPeq, eLpNorm_const_smul]
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp]
  rw [hn]
  calc
    _ ≤ ENNReal.ofReal N * phaseInterpolationConstant q s C := by
      gcongr
      exact H
    _ = _ := mul_comm _ _

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2100

noncomputable section WrapFile2117
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mixedThreshold (a t : ℝ) : ℝ := t ^ (-1 / (a - 1))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mixedThreshold_pos {a t : ℝ} (ht : 0 < t) : 0 < mixedThreshold a t :=
  Real.rpow_pos_of_pos ht _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mixedThreshold_power {a t : ℝ} (ha : 1 < a) (ht : 0 < t) :
    mixedThreshold a t ^ (1 - a) = t := by
  rw [mixedThreshold, ← Real.rpow_mul ht.le]
  have hne : a - 1 ≠ 0 := by linarith
  have he : (-1 / (a - 1)) * (1 - a) = 1 := by
    field_simp
    ring
  rw [he, Real.rpow_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mixedThreshold_ratio {a s t : ℝ} (ha : 1 < a) (hs : 0 ≤ s) (ht : 0 < t) :
    ENNReal.ofReal (mixedThreshold a t ^ (s - a)) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s =
      ENNReal.ofReal (t ^ (-(a * (s - 1) / (a - 1)))) := by
  rw [mixedThreshold_power ha ht, ENNReal.ofReal_rpow_of_nonneg ht.le hs,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos ht s),
    mixedThreshold, ← Real.rpow_mul ht.le, ← Real.rpow_sub ht]
  congr 2
  have hne : a - 1 ≠ 0 := by linarith
  field_simp
  ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2117

noncomputable section WrapFile2118
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_weak_mixed {n : ℕ} {a s : ℝ}
    (ha : 1 < a) (has : a ≤ s) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    volume {x | 2 * t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} ≤
      C ^ s * ENNReal.ofReal (t ^ (-(a * (s - 1) / (a - 1)))) := by
  calc
    _ = volume {x | 2 * mixedThreshold a t ^ (1 - a) < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} := by
      rw [mixedThreshold_power ha ht]
    _ ≤ (C ^ s * ENNReal.ofReal (mixedThreshold a t ^ (s - a))) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s :=
      sphericalExtension_weak_mixed_parameter ha has hdiag hgm hgi hgn
        (mixedThreshold_pos ht)
    _ = C ^ s * (ENNReal.ofReal (mixedThreshold a t ^ (s - a)) /
        ENNReal.ofReal (mixedThreshold a t ^ (1 - a)) ^ s) := by
      simp only [div_eq_mul_inv, mul_assoc]
    _ = _ := by rw [mixedThreshold_ratio ha (by linarith : 0 ≤ s) ht]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2118

noncomputable section WrapFile2119
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_power_le_of_weak_and_bounded
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℝ} (hu : Measurable u) (hun : ∀ x, 0 ≤ u x)
    {L b q : ℝ} (hL : 0 ≤ L) (hub : ∀ x, u x ≤ L)
    (hb : 0 < b) (hqb : q < b) {A : ℝ≥0∞}
    (hweak : ∀ t > 0, μ {x | t < u x} ≤ A * ENNReal.ofReal (t ^ (-q))) :
    (∫⁻ x, ENNReal.ofReal (u x) ^ b ∂μ) ≤
      A * ENNReal.ofReal (b * (L ^ (b - q) / (b - q))) := by
  calc
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | t < u x} *
        ENNReal.ofReal b * ENNReal.ofReal t ^ (b - 1) :=
      OAI.Analysis.Fourier.SquareFunction.lintegral_power_layercake μ hu hun hb
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), (Iio L).indicator
        (fun t ↦ (A * ENNReal.ofReal b) * ENNReal.ofReal t ^ (b - q - 1)) t := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      by_cases htL : t < L
      · rw [Set.indicator_of_mem (show t ∈ Iio L from htL)]
        calc
          _ ≤ (A * ENNReal.ofReal (t ^ (-q))) * ENNReal.ofReal b * ENNReal.ofReal t ^ (b - 1) := by
            gcongr
            exact hweak t ht
          _ = _ := by
            rw [← ENNReal.ofReal_rpow_of_pos ht]
            have he : ENNReal.ofReal t ^ (-q) * ENNReal.ofReal t ^ (b - 1) =
                ENNReal.ofReal t ^ (b - q - 1) := by
              rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.mpr ht) ENNReal.ofReal_ne_top]
              congr 1
              ring
            calc
              _ = (A * ENNReal.ofReal b) *
                  (ENNReal.ofReal t ^ (-q) * ENNReal.ofReal t ^ (b - 1)) := by ring
              _ = _ := by rw [he]
      · have hempty : {x | t < u x} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun hx ↦ htL (hx.trans_le (hub x))
        rw [Set.indicator_of_notMem (show t ∉ Iio L from htL), hempty,
          measure_empty, zero_mul, zero_mul]
    _ = (A * ENNReal.ofReal b) *
        ENNReal.ofReal (L ^ (b - q) / (b - q)) := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
      have he : Iio L ∩ Ioi (0 : ℝ) = Ioo 0 L := by
        ext t
        simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo]
        tauto
      have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal t ^ (b - q - 1)) := by fun_prop
      rw [he, lintegral_const_mul _ hm,
        OAI.Analysis.Fourier.SquareFunction.lintegral_power_Ioo hL (by linarith : -1 < b - q - 1)]
      simp only [sub_add_cancel]
    _ = _ := by
      rw [mul_assoc, ← ENNReal.ofReal_mul hb.le]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2119

noncomputable section WrapFile2121
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_half_moment_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {u : X → ℂ} (hu : Measurable u) {p : ℝ} (hp : 0 < p) {C : ℝ≥0∞}
    (h : (∫⁻ x, ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ) ≤ C) :
    eLpNorm u (ENNReal.ofReal p) μ ≤ 2 * C ^ (1 / p) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (‖u x‖ / 2) ^ p) :=
    (hu.norm.div_const 2).ennreal_ofReal.pow_const p
  have H : eLpNorm u (ENNReal.ofReal p) μ ^ p ≤ (2 : ℝ≥0∞) ^ p * C := by
    rw [OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hp hu.aestronglyMeasurable]
    calc
      _ = ∫⁻ x, (2 : ℝ≥0∞) ^ p * ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ := by
        apply lintegral_congr
        intro x
        have hx : ENNReal.ofReal ‖u x‖ = ENNReal.ofReal (2 : ℝ) *
            ENNReal.ofReal (‖u x‖ / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        rw [ofReal_norm, ENNReal.ofReal_ofNat] at hx
        rw [hx, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      _ = (2 : ℝ≥0∞) ^ p * ∫⁻ x, ENNReal.ofReal (‖u x‖ / 2) ^ p ∂μ :=
        lintegral_const_mul _ hm
      _ ≤ _ := by gcongr
  have H' := ENNReal.rpow_le_rpow H (le_of_lt (one_div_pos.mpr hp))
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hp)),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one] using H'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mixedExtensionConstant (n : ℕ) (a s b : ℝ) (C : ℝ≥0∞) : ℝ≥0∞ :=
  2 * (C ^ s * ENNReal.ofReal
    (b * (((OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1) ^ (b - a * (s - 1) / (a - 1)) /
      (b - a * (s - 1) / (a - 1))))) ^ (1 / b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mixedExtensionConstant_ne_top {n : ℕ} {a s b : ℝ} {C : ℝ≥0∞}
    (hs : 0 ≤ s) (hb : 0 < b) (hC : C ≠ ⊤) :
    mixedExtensionConstant n a s b C ≠ ⊤ := by
  unfold mixedExtensionConstant
  apply ENNReal.mul_ne_top (by norm_num)
  apply ne_of_lt
  apply ENNReal.rpow_lt_top_of_nonneg (le_of_lt (one_div_pos.mpr hb))
  exact ENNReal.mul_ne_top (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hs hC))
    ENNReal.ofReal_ne_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_mixed_normalized {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g) (hgi : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    (hgn : (∫⁻ ω, ‖g ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C := by
  have hEm := (continuous_sphericalExtension hgi).measurable
  have H := lintegral_power_le_of_weak_and_bounded volume
    (hEm.norm.div_const 2) (fun x ↦ div_nonneg (norm_nonneg _) (by norm_num))
    (show 0 ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ).toReal + 1 by positivity)
    (fun x ↦ by
      have hx := norm_sphericalExtension_le_of_normalized_moment hgm ha.le hgn x
      have hn := norm_nonneg (OAI.Analysis.Fourier.Restriction.sphericalExtension g x)
      linarith) hb hab (A := C ^ s) (fun t ht ↦ by
      have he : {x | t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ / 2} =
          {x | 2 * t < ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        constructor <;> intro hx <;> linarith
      rw [he]
      exact sphericalExtension_weak_mixed ha has hdiag hgm hgi hgn ht)
  exact eLpNorm_le_of_half_moment_bound volume hEm hb H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2121

noncomputable section WrapFile2122
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_congr_ae {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] g) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension f x = OAI.Analysis.Fourier.Restriction.sphericalExtension g x := by
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  simp only [hω]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_mixed_of_measurable {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hgm : Measurable g)
    (hga : MemLp g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C * eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hap : 0 < a := by linarith
  have hpa : (1 : ℝ≥0∞) ≤ ENNReal.ofReal a := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.le
  by_cases hzero : eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 0
  · have hz := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hap).ne').mp hzero
    have he : OAI.Analysis.Fourier.Restriction.sphericalExtension g = (fun _ ↦ 0) := by
      funext x
      rw [sphericalExtension_congr_ae hz x]
      simp [OAI.Analysis.Fourier.Restriction.sphericalExtension]
    simp [he, hzero]
  let N := eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)
  have hNt : N ≠ ⊤ := hga.eLpNorm_ne_top
  have hNz : N ≠ 0 := hzero
  have hNp : 0 < N.toReal := ENNReal.toReal_pos hNz hNt
  let c : ℂ := (N.toReal : ℂ)⁻¹
  have hNnorm : ‖(N.toReal : ℂ)‖ₑ = N := by
    rw [← ofReal_norm]
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNp] using
      ENNReal.ofReal_toReal hNt
  have hcnorm : ‖c‖ₑ = N⁻¹ := by
    change ‖(N.toReal : ℂ)⁻¹‖ₑ = N⁻¹
    rw [enorm_inv, hNnorm]
    exact_mod_cast hNp.ne'
  let g' : Space n → ℂ := c • g
  have hgm' : Measurable g' := hgm.const_smul c
  have hgi' : Integrable g' (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := (MemLp.integrable hpa hga).const_mul c
  have hgnorm : eLpNorm g' (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) = 1 := by
    rw [show g' = c • g from rfl, eLpNorm_const_smul, hcnorm]
    exact ENNReal.inv_mul_cancel hNz hNt
  have hgmoment : (∫⁻ ω, ‖g' ω‖ₑ ^ a ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤ 1 := by
    rw [← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_rpow_eq_lintegral hap hgm'.aestronglyMeasurable, hgnorm,
      ENNReal.one_rpow]
  have H := sphericalExtension_mixed_normalized ha has hb hab hdiag hgm' hgi' hgmoment
  have hrestore : g = (N.toReal : ℂ) • g' := by
    funext ω
    change g ω = (N.toReal : ℂ) * ((N.toReal : ℂ)⁻¹ * g ω)
    rw [← mul_assoc, mul_inv_cancel₀ (show (N.toReal : ℂ) ≠ 0 by exact_mod_cast hNp.ne'), one_mul]
  have hErestore : OAI.Analysis.Fourier.Restriction.sphericalExtension g = (N.toReal : ℂ) • OAI.Analysis.Fourier.Restriction.sphericalExtension g' := by
    funext x
    calc
      _ = OAI.Analysis.Fourier.Restriction.sphericalExtension ((N.toReal : ℂ) • g') x := congrArg (fun f ↦ OAI.Analysis.Fourier.Restriction.sphericalExtension f x) hrestore
      _ = _ := sphericalExtension_const_mul (N.toReal : ℂ) g' x
  rw [hErestore, eLpNorm_const_smul, hNnorm]
  calc
    _ ≤ N * mixedExtensionConstant n a s b C := by gcongr
    _ = _ := mul_comm _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_mixed {n : ℕ} {a s b : ℝ}
    (ha : 1 < a) (has : a ≤ s) (hb : 0 < b)
    (hab : a * (s - 1) / (a - 1) < b) {C : ℝ≥0∞}
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n))
    {g : Space n → ℂ} (hga : MemLp g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
      mixedExtensionConstant n a s b C * eLpNorm g (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  let g' := hga.aestronglyMeasurable.mk g
  have heq : g =ᵐ[OAI.Analysis.Fourier.Restriction.sphereMeasure n] g' := hga.aestronglyMeasurable.ae_eq_mk
  have hgm' : Measurable g' := hga.aestronglyMeasurable.measurable_mk
  have hga' : MemLp g' (ENNReal.ofReal a) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
    rw [MemLp, ← eLpNorm_congr_ae heq]
    exact hga
  have H := sphericalExtension_mixed_of_measurable ha has hb hab hdiag hgm' hga'
  have hE : OAI.Analysis.Fourier.Restriction.sphericalExtension g = OAI.Analysis.Fourier.Restriction.sphericalExtension g' := funext (sphericalExtension_congr_ae heq)
  rwa [← hE, ← eLpNorm_congr_ae heq] at H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2122

noncomputable section WrapFile2123
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem one_lt_toReal_of_one_lt {a : ℝ≥0∞} (ha : 1 < a) (hat : a ≠ ⊤) :
    1 < a.toReal := by
  have H := (ENNReal.toReal_lt_toReal (by simp : (1 : ℝ≥0∞) ≠ ⊤) hat).mpr ha
  simpa only [ENNReal.toReal_one] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem conjugateExponent_pos {a : ℝ≥0∞} (ha : 1 < a) :
    0 < OAI.Analysis.Fourier.Restriction.conjugateExponent a := by
  by_cases hat : a = ⊤
  · simp [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat]
  · have har := one_lt_toReal_of_one_lt ha hat
    simp only [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat, ↓reduceIte]
    exact div_pos (by linarith) (by linarith)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteMeasure_embedding_power_nonneg {a : ℝ≥0∞} {s : ℝ}
    (hs : 0 < s) (hsa : ENNReal.ofReal s ≤ a) :
    0 ≤ 1 / s - 1 / a.toReal := by
  by_cases hat : a = ⊤
  · simp only [hat, ENNReal.toReal_top, div_zero, sub_zero]
    positivity
  · have H := ENNReal.toReal_mono hat hsa
    rw [ENNReal.toReal_ofReal hs.le] at H
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hs H)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_mixed_diagonal {n : ℕ} {a : ℝ≥0∞} {s b : ℝ}
    (ha : 1 < a) (hs : 1 < s) (hsb : s < b)
    (hab : OAI.Analysis.Fourier.Restriction.conjugateExponent a * (s - 1) < b) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hdiag : ∀ g : Space n → ℂ, MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
        C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ g : Space n → ℂ, MemLp g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
      eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal b) volume ≤
        B * eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  have hsp : 0 < s := by linarith
  have hbp : 0 < b := by linarith
  by_cases has : a ≤ ENNReal.ofReal s
  · have hat : a ≠ ⊤ := ne_of_lt (has.trans_lt ENNReal.ofReal_lt_top)
    have har := one_lt_toReal_of_one_lt ha hat
    have hars : a.toReal ≤ s := by
      simpa only [ENNReal.toReal_ofReal hsp.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top has
    have hrange : a.toReal * (s - 1) / (a.toReal - 1) < b := by
      simpa only [OAI.Analysis.Fourier.Restriction.conjugateExponent, hat, ↓reduceIte, div_mul_eq_mul_div] using hab
    refine ⟨mixedExtensionConstant n a.toReal s b C,
      mixedExtensionConstant_ne_top hsp.le hbp hC, ?_⟩
    intro g hg
    have H := sphericalExtension_mixed har hars hbp hrange hdiag
      (g := g) (by simpa only [ENNReal.ofReal_toReal hat] using hg)
    simpa only [ENNReal.ofReal_toReal hat] using H
  · have hsa : ENNReal.ofReal s ≤ a := le_of_lt (lt_of_not_ge has)
    let M := (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ) ^ (1 / s - 1 / a.toReal)
    have hMt : M ≠ ⊤ := ne_of_lt (ENNReal.rpow_lt_top_of_nonneg
      (finiteMeasure_embedding_power_nonneg hsp hsa) (measure_ne_top _ _))
    refine ⟨mixedExtensionConstant n s s b C * M,
      ENNReal.mul_ne_top (mixedExtensionConstant_ne_top hsp.le hbp hC) hMt, ?_⟩
    intro g hg
    have hrange : s * (s - 1) / (s - 1) < b := by
      rwa [mul_div_cancel_right₀ _ (by linarith : s - 1 ≠ 0)]
    have H := sphericalExtension_mixed hs le_rfl hbp hrange hdiag (hg.mono_exponent hsa)
    have Hembed : eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * M := by
      simpa only [ENNReal.toReal_ofReal hsp.le] using
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hsa hg.aestronglyMeasurable
    calc
      _ ≤ mixedExtensionConstant n s s b C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := H
      _ ≤ mixedExtensionConstant n s s b C * (eLpNorm g a (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * M) := by gcongr
      _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2123

noncomputable section WrapFile2124
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_strict_diagonal_exponent {c q b : ℝ}
    (hq : 0 < q) (hcb : c < b) (hline : (c - 1) * q < b) :
    ∃ s : ℝ, c < s ∧ s < b ∧ q * (s - 1) < b := by
  have hc : c < min b (1 + b / q) := by
    apply lt_min hcb
    have H := (lt_div_iff₀ hq).mpr hline
    linarith
  obtain ⟨s, hcs, hs⟩ := exists_between hc
  refine ⟨s, hcs, hs.trans_le (min_le_left _ _), ?_⟩
  have H : s - 1 < b / q := by
    have H' := hs.trans_le (min_le_right _ _)
    linarith
  simpa only [mul_comm] using (lt_div_iff₀ hq).mp H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem criticalExponent_sub_one {n : ℕ} (hn : 2 ≤ n) :
    OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n - 1 = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalRestriction_of_diagonal
    (hdiag : ∀ n : ℕ, 2 ≤ n → ∀ s : ℝ, OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < s →
      ∃ C : ℝ, 0 < C ∧ ∀ g : Space n → ℂ,
        MemLp g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) →
        eLpNorm (OAI.Analysis.Fourier.Restriction.sphericalExtension g) (ENNReal.ofReal s) volume ≤
          ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal s) (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture := by
  intro n hn a ha b hb hab
  obtain ⟨s, hs, hsb, has⟩ := exists_strict_diagonal_exponent
    (conjugateExponent_pos ha) hb (by rwa [criticalExponent_sub_one hn])
  have hs1 : 1 < s := by
    have H := (OAI.OMeasureTheory.Kakeya.criticalExponent_gt_two hn).trans hs
    linarith
  obtain ⟨C, hC, hCs⟩ := hdiag n hn s hs
  obtain ⟨B, hBt, hB⟩ := sphericalExtension_mixed_diagonal ha hs1 hsb has
    ENNReal.ofReal_ne_top hCs
  refine ⟨B.toReal + 1, by positivity, ?_⟩
  intro g hg
  have H := hB g hg
  have hbound : B ≤ ENNReal.ofReal (B.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hBt]
    exact ENNReal.ofReal_le_ofReal (by simp)
  constructor
  · exact H.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hBt) hg)
  · exact H.trans (by gcongr)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2124

noncomputable section WrapFile2113
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_integrable_pairing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℂ} (hf : AEStronglyMeasurable f volume)
    {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) {A : ℝ≥0∞}
    (hbound : ∀ g : Space n → ℂ, Integrable g →
      MemLp g (ENNReal.ofReal (p / (p - 1))) volume →
      ‖∫ x, g x * f x‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ A := by
  classical
  let u (j : ℕ) : Space n → ℂ := (Metric.ball 0 (j : ℝ)).indicator f
  have hu (j : ℕ) : AEStronglyMeasurable (u j) volume :=
    hf.indicator measurableSet_ball
  have hum (j : ℕ) : MemLp (u j) (ENNReal.ofReal p) volume := by
    have htop := memLp_top_of_bound (hu j) M (Eventually.of_forall (fun x ↦ by
      by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ)
      · simpa [u, hx] using hM x
      · have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans (hM 0)
        simpa [u, hx] using hM0))
    exact htop.mono_exponent_of_measure_support_ne_top
      (s := Metric.ball 0 (j : ℝ)) (fun x hx ↦ by simp [u, hx])
      (measure_ball_lt_top.ne) le_top
  have hub (j : ℕ) : eLpNorm (u j) (ENNReal.ofReal p) volume ≤ A := by
    apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_integral_mul_bound volume hp (hum j)
    intro g hg
    let v : Space n → ℂ := (Metric.ball 0 (j : ℝ)).indicator g
    have hv : MemLp v (ENNReal.ofReal (p / (p - 1))) volume :=
      hg.indicator (measurableSet_ball : MeasurableSet (Metric.ball (0 : Space n) (j : ℝ))).nullMeasurableSet
    have hv1 : Integrable v := by
      apply memLp_one_iff_integrable.mp
      apply hv.mono_exponent_of_measure_support_ne_top
        (s := Metric.ball 0 (j : ℝ)) (fun x hx ↦ by simp [v, hx])
        (measure_ball_lt_top.ne)
      have hq : 1 ≤ p / (p - 1) := by
        apply (le_div_iff₀ (by linarith : 0 < p - 1)).mpr
        linarith
      exact_mod_cast ENNReal.ofReal_le_ofReal hq
    have he : (fun x ↦ g x * u j x) = fun x ↦ v x * f x := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) <;> simp [u, v, hx]
    rw [he]
    exact (hbound v hv1 hv).trans
      (mul_le_mul le_rfl (eLpNorm_indicator_le g (measurableSet_ball : MeasurableSet (Metric.ball (0 : Space n) (j : ℝ))).nullMeasurableSet) zero_le zero_le)
  apply OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_le_of_tendsto_pointwise volume hu hf ?_ (by linarith) hub
  intro x
  obtain ⟨J, hJ⟩ := exists_nat_gt ‖x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop J] with j hj
  have hx : x ∈ Metric.ball (0 : Space n) (j : ℝ) := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hJ.trans_le (Nat.cast_le.mpr hj)
  simp [u, hx]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile2113
