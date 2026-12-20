import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part056
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part058
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part062
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part063
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part064

noncomputable section WrapFile0126
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def amplitudeBand {X : Type*} (f : X → ℂ) (l u : ℝ) : X → ℂ :=
  {x | l < ‖f x‖ ∧ ‖f x‖ ≤ u}.indicator f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudeBand_eq_high_sub_high {X : Type*} (f : X → ℂ)
    {l u : ℝ} (hlu : l ≤ u) (x : X) :
    amplitudeBand f l u x = amplitudeHigh f l x - amplitudeHigh f u x := by
  by_cases hl : l < ‖f x‖
  · by_cases hu : ‖f x‖ ≤ u
    · simp [amplitudeBand, amplitudeHigh, hl, hu, not_lt.mpr hu]
    · simp [amplitudeBand, amplitudeHigh, hl, hu, lt_of_not_ge hu]
  · have hu : ¬ u < ‖f x‖ := fun hu ↦ hl (hlu.trans_lt hu)
    simp [amplitudeBand, amplitudeHigh, hl, hu]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_amplitudeBand {X : Type*} [MeasurableSpace X]
    {f : X → ℂ} (hf : Measurable f) (l u : ℝ) :
    Measurable (amplitudeBand f l u) :=
  hf.indicator ((measurableSet_lt measurable_const hf.norm).inter
    (measurableSet_le hf.norm measurable_const))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_amplitudeBand {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : Measurable f) (hfi : Integrable f μ) (l u : ℝ) :
    Integrable (amplitudeBand f l u) μ :=
  hfi.indicator ((measurableSet_lt measurable_const hf.norm).inter
    (measurableSet_le hf.norm measurable_const))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_amplitudeBand_le {X : Type*} (f : X → ℂ) (l u : ℝ) (x : X) :
    ‖amplitudeBand f l u x‖ ≤ ‖f x‖ := by
  by_cases hx : l < ‖f x‖ ∧ ‖f x‖ ≤ u <;> simp [amplitudeBand, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_amplitudeBand_le_upper {X : Type*} (f : X → ℂ) (l : ℝ)
    {u : ℝ} (hu : 0 ≤ u) (x : X) : ‖amplitudeBand f l u x‖ ≤ u := by
  by_cases hx : l < ‖f x‖ ∧ ‖f x‖ ≤ u
  · simp [amplitudeBand, hx]
  · simp [amplitudeBand, hx, hu]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem amplitudeBand_eq_zero_of_le {X : Type*} (f : X → ℂ) (l u : ℝ)
    {x : X} (hx : ‖f x‖ ≤ l) : amplitudeBand f l u x = 0 := by
  simp [amplitudeBand, not_lt.mpr hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_amplitudeBand_high {X : Type*} (f : X → ℂ) (a : ℕ → ℝ)
    (ha : Monotone a) (N : ℕ) (x : X) :
    (∑ k ∈ Finset.range N, amplitudeBand f (a k) (a (k + 1)) x) =
      amplitudeHigh f (a 0) x - amplitudeHigh f (a N) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, amplitudeBand_eq_high_sub_high f (ha (Nat.le_succ N))]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_amplitudeBand_low {X : Type*} (f : X → ℂ) (a : ℕ → ℝ)
    (ha : Antitone a) (N : ℕ) (x : X) :
    (∑ k ∈ Finset.range N, amplitudeBand f (a (k + 1)) (a k) x) =
      amplitudeHigh f (a N) x - amplitudeHigh f (a 0) x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, amplitudeBand_eq_high_sub_high f (ha (Nat.le_succ N))]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_amplitudeBand {X : Type*} (f : X → ℂ) (x : X) :
    Tendsto (fun N : ℕ ↦ amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x)
      atTop (𝓝 (f x)) := by
  by_cases hz : f x = 0
  · have he : (fun N : ℕ ↦ amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x) =
        (fun _ ↦ 0) := by
      funext N
      simp [amplitudeBand, hz]
    rw [he, hz]
    exact tendsto_const_nhds
  · have hn : 0 < ‖f x‖ := norm_pos_iff.mpr hz
    have hlo : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) ^ N < ‖f x‖ :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hn)
    have hhi : ∀ᶠ N : ℕ in atTop, ‖f x‖ ≤ (2 : ℝ) ^ N :=
      (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))) ‖f x‖
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hlo, hhi] with N hN hN'
    exact (Set.indicator_of_mem (show x ∈ {y | (1 / 2 : ℝ) ^ N < ‖f y‖ ∧
      ‖f y‖ ≤ (2 : ℝ) ^ N} from ⟨hN, hN'⟩) f).symm

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0126

noncomputable section WrapFile0127
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal BigOperators Topology RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_const_mul {n : ℕ} (c : ℂ) (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ c * f x) ξ = c * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_congr_ae {n : ℕ} {f g : Space n → ℂ}
    (h : f =ᵐ[volume] g) (ξ : Space n) : OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ := by
  apply integral_congr_ae
  filter_upwards [h] with x hx
  simp only [hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_integrand_integrable {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) (ξ : Space n) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x) := by
  have hm : AEStronglyMeasurable
      (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) volume :=
    (show Continuous (fun x : Space n ↦
      Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) by fun_prop).aestronglyMeasurable
  apply hf.norm.mono' (hm.mul hf.aestronglyMeasurable)
  filter_upwards [] with x
  simp [Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_add {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f x + g x) ξ = OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ + OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  simp_rw [mul_add]
  exact integral_add (angularFourier_integrand_integrable hf ξ)
    (angularFourier_integrand_integrable hg ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Space n → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, OAI.Analysis.Fourier.LocalSmoothing.angularFourier (f i) ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum s (fun i hi ↦ angularFourier_integrand_integrable (hf i hi) ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_eq_scaled {n : ℕ} (f : Space n → ℂ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  simpa only [smul_smul, mul_inv_cancel₀ hπ, one_smul] using
    OAI.Analysis.Fourier.Wave.angularFourier_scaled f ((2 * Real.pi)⁻¹ • ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_angularFourier {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f) : Continuous (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) := by
  have hF : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf
  convert hF.comp (show Continuous (fun ξ : Space n ↦ (2 * Real.pi)⁻¹ • ξ) by fun_prop) using 1
  funext ξ
  exact angularFourier_eq_scaled f ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_angularFourier_amplitudeBand {n : ℕ} {f : Space n → ℂ}
    (hf : Measurable f) (hfi : Integrable f) (ξ : Space n) :
    Tendsto (fun N : ℕ ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      (amplitudeBand f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N)) ξ)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
  · intro N
    exact (angularFourier_integrand_integrable
      (integrable_amplitudeBand hf hfi _ _) ξ).aestronglyMeasurable
  · exact hfi.norm
  · intro N
    filter_upwards [] with x
    simpa [norm_mul, Complex.norm_exp] using
      norm_amplitudeBand_le f ((1 / 2 : ℝ) ^ N) ((2 : ℝ) ^ N) x
  · filter_upwards [] with x
    exact tendsto_const_nhds.mul (tendsto_amplitudeBand f x)

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0127

noncomputable section WrapFile0171
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_translate {n : ℕ} (f : Space n → ℂ) (z ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ f (x - z)) ξ =
      Complex.exp (-Complex.I * ((inner ℝ z ξ : ℝ) : ℂ)) * OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ξ := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_add_right_eq_self (fun x : Space n ↦
    Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f (x - z)) z]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [add_sub_cancel_right, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_indicator_ball {n : ℕ} (r : ℝ) (ξ : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ))) ξ =
      ∫ x in ball (0 : Space n) r, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  have he : (fun x : Space n ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) *
      (ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ)) x) =
      (ball (0 : Space n) r).indicator (fun x ↦ Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))) := by
    funext x
    by_cases hx : x ∈ ball (0 : Space n) r <;> simp [hx]
  rw [he, integral_indicator measurableSet_ball]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem small_ball_fourier_lower {n : ℕ} {r : ℝ} (hr : r ≤ 1 / 4)
    {ξ : Space n} (hξ : ‖ξ‖ ≤ 1) :
    volume.real (ball (0 : Space n) r) / 2 ≤
      ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier ((ball (0 : Space n) r).indicator (fun _ ↦ (1 : ℂ))) ξ‖ := by
  let μ := (volume : Measure (Space n)).restrict (ball 0 r)
  have : IsFiniteMeasure μ := ⟨by
    simpa only [μ, Measure.restrict_apply_univ] using
      (measure_ball_lt_top : volume (ball (0 : Space n) r) < ⊤)⟩
  have hm : Measurable (fun x : Space n ↦ -(inner ℝ x ξ)) := by fun_prop
  have hs : ∀ᵐ x ∂μ, |-(inner ℝ x ξ)| ≤ 1 / 4 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' : ‖x‖ < r := by simpa only [mem_ball, dist_zero_right] using hx
    rw [abs_neg]
    calc
      _ ≤ ‖x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hξ (norm_nonneg _)
      _ ≤ 1 / 4 := by linarith
  have H := small_phase_integral_lower_bound μ (fun x : Space n ↦ -(inner ℝ x ξ)) hm hs
  rw [angularFourier_indicator_ball]
  simpa only [Measure.real, μ, Measure.restrict_apply_univ, Complex.ofReal_neg, mul_neg, neg_mul] using H

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0171

noncomputable section WrapFile0172
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem farField_distance_error {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) (hy : ‖y‖ ≤ t / 2) :
    |‖t • ω - y‖ - t + inner ℝ ω y| ≤ ‖y‖ ^ 2 / t := by
  have hi : |inner ℝ ω y| ≤ ‖y‖ := by
    simpa only [hω, one_mul] using abs_real_inner_le_norm ω y
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have ha : t / 2 ≤ ‖t • ω - y‖ := by
    have H := norm_sub_norm_le (t • ω) y
    rw [htω] at H
    linarith
  have hb : t / 2 ≤ t - inner ℝ ω y := by
    have := (abs_le.mp hi).2
    linarith
  have hs : ‖t • ω - y‖ ^ 2 =
      t ^ 2 - 2 * t * inner ℝ ω y + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, htω, real_inner_smul_left]
    ring
  have hisq : (inner ℝ ω y) ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hi
  have hd : 0 ≤ ‖t • ω - y‖ - t + inner ℝ ω y := by
    nlinarith [norm_nonneg (t • ω - y)]
  rw [abs_of_nonneg hd, le_div_iff₀ ht]
  have H := mul_nonneg hd (show 0 ≤ ‖t • ω - y‖ + (t - inner ℝ ω y) - t by linarith)
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem farField_norm_comparable {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) (hy : ‖y‖ ≤ t / 2) :
    t / 2 ≤ ‖t • ω - y‖ ∧ ‖t • ω - y‖ ≤ 3 * t / 2 := by
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have H := norm_sub_norm_le (t • ω) y
  have J := norm_sub_le (t • ω) y
  rw [htω] at H J
  constructor <;> linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem farField_norm_ratio {n : ℕ} {ω y : Space n} (hω : ‖ω‖ = 1)
    {t : ℝ} (ht : 0 < t) :
    |‖t • ω - y‖ / t - 1| ≤ ‖y‖ / t := by
  have htω : ‖t • ω‖ = t := by simp [norm_smul, hω, abs_of_pos ht]
  have H := norm_sub_norm_le (t • ω) y
  have J := norm_sub_le (t • ω) y
  rw [htω] at H J
  have he : ‖t • ω - y‖ / t - 1 = (‖t • ω - y‖ - t) / t := by
    field_simp
  rw [he, abs_div, abs_of_pos ht, div_le_div_iff_of_pos_right ht, abs_le]
  constructor <;> linarith

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0172

noncomputable section WrapFile0173
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_rpow_local_lipschitz (β : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc (1 / 2 : ℝ) (3 / 2),
      |s ^ β - 1| ≤ L * |s - 1| ∧ |s ^ β| ≤ 1 + L := by
  have hd : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ β) (Icc (1 / 2 : ℝ) (3 / 2)) := by
    apply contDiffOn_id.rpow_const_of_ne
    intro s hs
    change s ≠ 0
    linarith [hs.1]
  obtain ⟨L, hL⟩ := hd.exists_lipschitzOnWith (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro s hs
  have H : |s ^ β - 1| ≤ (L : ℝ) * |s - 1| := by
    simpa only [Real.dist_eq, Real.one_rpow] using hL.dist_le_mul s hs 1 (by norm_num)
  refine ⟨H, ?_⟩
  have J : |s - 1| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hs.1, hs.2])
  have K := abs_add_le (s ^ β - 1) (1 : ℝ)
  have H' := H.trans (mul_le_mul_of_nonneg_left J L.coe_nonneg)
  simp only [sub_add_cancel, abs_one] at K
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radialOscillation (A B t : ℝ) : ℝ := A * Real.cos t + B * Real.sin t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_radialOscillation_le (A B t : ℝ) :
    |radialOscillation A B t| ≤ |A| + |B| := by
  unfold radialOscillation
  calc
    _ ≤ |A * Real.cos t| + |B * Real.sin t| := abs_add_le _ _
    _ = |A| * |Real.cos t| + |B| * |Real.sin t| := by simp only [abs_mul]
    _ ≤ |A| * 1 + |B| * 1 := add_le_add
      (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialOscillation_lipschitz (A B s t : ℝ) :
    |radialOscillation A B s - radialOscillation A B t| ≤
      (|A| + |B|) * |s - t| := by
  have he : radialOscillation A B s - radialOscillation A B t =
      A * (Real.cos s - Real.cos t) + B * (Real.sin s - Real.sin t) := by
    unfold radialOscillation
    ring
  rw [he]
  calc
    _ ≤ |A * (Real.cos s - Real.cos t)| + |B * (Real.sin s - Real.sin t)| := abs_add_le _ _
    _ = |A| * |Real.cos s - Real.cos t| + |B| * |Real.sin s - Real.sin t| := by
      simp only [abs_mul]
    _ ≤ |A| * |s - t| + |B| * |s - t| := add_le_add
      (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le _ _) (abs_nonneg _))
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0173

noncomputable section WrapFile0174
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem farField_kernel_expansion {n : ℕ} (K : Space n → ℂ) (β A B C : ℝ)
    (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ω y : Space n) (t : ℝ), ‖ω‖ = 1 → 2 ≤ t →
      ‖y‖ ≤ t / 2 →
      ‖(t ^ β : ℝ) * K (t • ω - y) -
        (radialOscillation A B (t - inner ℝ ω y) : ℝ)‖ ≤
          D * (1 + ‖y‖ ^ 2) / t := by
  obtain ⟨L, hL, hLip⟩ := exists_rpow_local_lipschitz (-β)
  let H := |A| + |B|
  have hH : 0 ≤ H := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨2 * (L + 1) * C + (L + 1) * H, by positivity, ?_⟩
  intro ω y t hω ht hy
  have ht0 : 0 < t := by linarith
  let r := ‖t • ω - y‖
  let b := t - inner ℝ ω y
  have hr := farField_norm_comparable hω ht0 hy
  have hr0 : 0 < r := by dsimp [r]; linarith [hr.1]
  have hr1 : 1 ≤ r := by dsimp [r]; linarith [hr.1]
  have hrs : r / t ∈ Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor
    · apply (le_div_iff₀ ht0).mpr
      dsimp [r]; linarith [hr.1]
    · apply (div_le_iff₀ ht0).mpr
      dsimp [r]; linarith [hr.2]
  let q := (r / t) ^ (-β)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (div_nonneg hr0.le ht0.le) _
  have hq1 : |q - 1| ≤ L * (‖y‖ / t) :=
    (hLip _ hrs).1.trans (mul_le_mul_of_nonneg_left (farField_norm_ratio hω ht0) hL)
  have hq : |q| ≤ L + 1 := by simpa only [add_comm] using (hLip _ hrs).2
  have hqr : q * r ^ β = t ^ β := by
    dsimp [q]
    rw [Real.rpow_neg (div_nonneg hr0.le ht0.le), Real.div_rpow hr0.le ht0.le, inv_div]
    exact div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hr0 _))
  have he : ((t ^ β : ℝ) : ℂ) * K (t • ω - y) - (radialOscillation A B b : ℝ) =
      (q : ℂ) * ((r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ)) +
      ((q - 1 : ℝ) : ℂ) * (radialOscillation A B r : ℝ) +
      ((radialOscillation A B r - radialOscillation A B b : ℝ) : ℂ) := by
    rw [← hqr]
    push_cast
    ring
  have hphase : |radialOscillation A B r - radialOscillation A B b| ≤ H * (‖y‖ ^ 2 / t) := by
    apply (radialOscillation_lipschitz A B r b).trans
    apply mul_le_mul_of_nonneg_left _ hH
    rw [show r - b = ‖t • ω - y‖ - t + inner ℝ ω y by dsimp [r, b]; ring]
    exact farField_distance_error hω ht0 hy
  have hrem : C / r ≤ 2 * C / t := by
    apply (div_le_div_iff₀ hr0 ht0).mpr
    have H' := mul_le_mul_of_nonneg_left hr.1 (show 0 ≤ 2 * C by positivity)
    dsimp [r]
    nlinarith
  calc
    _ ≤ |q| * ‖(r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ)‖ +
        |q - 1| * |radialOscillation A B r| +
        |radialOscillation A B r - radialOscillation A B b| := by
      rw [he]
      calc
        _ ≤ ‖(q : ℂ) * ((r ^ β : ℝ) * K (t • ω - y) - (radialOscillation A B r : ℝ))‖ +
            ‖((q - 1 : ℝ) : ℂ) * (radialOscillation A B r : ℝ)‖ +
            ‖((radialOscillation A B r - radialOscillation A B b : ℝ) : ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (L + 1) * (2 * C / t) + (L * (‖y‖ / t)) * H + H * (‖y‖ ^ 2 / t) := by
      gcongr
      · exact (hK _ hr1).trans hrem
      · exact abs_radialOscillation_le A B r
    _ = (2 * (L + 1) * C + L * H * ‖y‖ + H * ‖y‖ ^ 2) / t := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ ht0.le
      have hy' : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1 / 2)]
      have h1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 by nlinarith [sq_nonneg ‖y‖])
        (show 0 ≤ 2 * (L + 1) * C by positivity)
      have h2 := mul_le_mul_of_nonneg_left hy' (mul_nonneg hL hH)
      have h3 := mul_le_mul_of_nonneg_left (show ‖y‖ ^ 2 ≤ 1 + ‖y‖ ^ 2 by linarith) hH
      nlinarith

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0174

noncomputable section WrapFile0175
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialOscillation_outgoing (A B θ : ℝ) :
    (radialOscillation A B θ : ℂ) - Complex.I *
      (radialOscillation A B (θ + Real.pi / 2) : ℝ) =
    ((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp only [radialOscillation, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring_nf
  simp [Complex.I_sq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outgoing_coefficient_ne_zero {A B : ℝ} (h : 0 < A ^ 2 + B ^ 2) :
    (A : ℂ) - Complex.I * (B : ℂ) ≠ 0 := by
  intro H
  have hr := congrArg Complex.re H
  have hi := congrArg Complex.im H
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, mul_zero, zero_mul, Complex.I_im, sub_self, sub_zero, Complex.zero_re] at hr
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.ofReal_re, Complex.I_im, one_mul, mul_zero, zero_add, zero_sub, Complex.zero_im, neg_eq_zero] at hi
  nlinarith

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0175

noncomputable section WrapFile0176
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radialConvolutionModel {n : ℕ} (A B : ℝ) (f : Space n → ℂ)
    (ω : Space n) (t : ℝ) : ℂ :=
  ∫ y, (radialOscillation A B (t - inner ℝ ω y) : ℝ) * f y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_radialConvolutionModel {n : ℕ} (A B t : ℝ) (ω : Space n)
    {f : Space n → ℂ} (hf : Integrable f) :
    Integrable (fun y ↦ (radialOscillation A B (t - inner ℝ ω y) : ℝ) * f y) := by
  apply hf.bdd_mul (c := |A| + |B|)
  · have hm : Continuous (fun y : Space n ↦
        ((radialOscillation A B (t - inner ℝ ω y) : ℝ) : ℂ)) := by
      dsimp [radialOscillation]
      fun_prop
    exact hm.aestronglyMeasurable
  · filter_upwards [] with y
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_radialOscillation_le A B (t - inner ℝ ω y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialConvolutionModel_outgoing {n : ℕ} (A B t : ℝ) (ω : Space n)
    {f : Space n → ℂ} (hf : Integrable f) :
    radialConvolutionModel A B f ω t - Complex.I *
      radialConvolutionModel A B f ω (t + Real.pi / 2) =
    ((A : ℂ) - Complex.I * (B : ℂ)) * Complex.exp (Complex.I * (t : ℂ)) *
      OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω := by
  unfold radialConvolutionModel OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  rw [← integral_const_mul, ← integral_sub (integrable_radialConvolutionModel A B t ω hf)
    ((integrable_radialConvolutionModel A B (t + Real.pi / 2) ω hf).const_mul Complex.I),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with y
  have he := radialOscillation_outgoing A B (t - inner ℝ ω y)
  rw [show t - inner ℝ ω y + Real.pi / 2 = t + Real.pi / 2 - inner ℝ ω y by ring] at he
  have hp : Complex.exp (Complex.I * ((t - inner ℝ ω y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) *
        Complex.exp (-Complex.I * ((inner ℝ y ω : ℝ) : ℂ)) := by
    rw [real_inner_comm y ω, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    rw [div_eq_mul_inv, ← Complex.exp_neg]
    congr 2
    ring
  rw [hp] at he
  calc
    _ = (((radialOscillation A B (t - inner ℝ ω y) : ℝ) : ℂ) - Complex.I *
      (radialOscillation A B (t + Real.pi / 2 - inner ℝ ω y) : ℝ)) * f y := by ring
    _ = _ := by rw [he]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def sphericalKernelConvolution {n : ℕ} (K f : Space n → ℂ) (x : Space n) : ℂ :=
  ∫ y, K (x - y) * f y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_sphericalKernelConvolution {n : ℕ} {K f : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M)
    (hf : Integrable f) (x : Space n) : Integrable (fun y ↦ K (x - y) * f y) := by
  exact hf.bdd_mul ((hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ hK (x - y))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem convolution_radialModel_error {n : ℕ} {K f : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hK : ∀ x, ‖K x‖ ≤ M) (hf : Integrable f)
    (A B t P R E : ℝ) (ω : Space n) (_ : 0 ≤ E)
    (hfs : ∀ y, R < ‖y‖ → f y = 0)
    (herror : ∀ y, ‖y‖ ≤ R →
      ‖(P : ℂ) * K (t • ω - y) - (radialOscillation A B (t - inner ℝ ω y) : ℝ)‖ ≤ E) :
    ‖(P : ℂ) * sphericalKernelConvolution K f (t • ω) -
      radialConvolutionModel A B f ω t‖ ≤ E * ∫ y, ‖f y‖ := by
  let g := fun y : Space n ↦ ((P : ℂ) * K (t • ω - y) -
    (radialOscillation A B (t - inner ℝ ω y) : ℝ)) * f y
  have hg : Integrable g := by
    have H := ((integrable_sphericalKernelConvolution hKm hK hf (t • ω)).const_mul (P : ℂ)).sub
      (integrable_radialConvolutionModel A B t ω hf)
    convert H using 1
    funext y
    dsimp [g]
    ring
  have heq : (P : ℂ) * sphericalKernelConvolution K f (t • ω) -
      radialConvolutionModel A B f ω t = ∫ y, g y := by
    unfold sphericalKernelConvolution radialConvolutionModel
    rw [← integral_const_mul, ← integral_sub
      ((integrable_sphericalKernelConvolution hKm hK hf (t • ω)).const_mul (P : ℂ))
      (integrable_radialConvolutionModel A B t ω hf)]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [g]
    ring
  rw [heq, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono hg.norm (hf.norm.const_mul E)
  intro y
  by_cases hy : ‖y‖ ≤ R
  · dsimp [g]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (herror y hy) (norm_nonneg _)
  · simp only [g, hfs y (lt_of_not_ge hy), mul_zero, norm_zero, le_refl]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0176

noncomputable section WrapFile0177
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem twoRadius_fourier_bound {n : ℕ} {K : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    (β A B C : ℝ) (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℝ), 0 ≤ R → ∀ (f : Space n → ℂ), Integrable f →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ (ω : Space n) (t : ℝ),
      ‖ω‖ = 1 → 2 ≤ t → 2 * R ≤ t →
      ‖(A : ℂ) - Complex.I * (B : ℂ)‖ * ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω‖ ≤
        t ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
        (t + Real.pi / 2) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
        D * (1 + R ^ 2) / t * ∫ y, ‖f y‖ := by
  obtain ⟨D, hD, hExp⟩ := farField_kernel_expansion K β A B C hC hK
  refine ⟨2 * D, by positivity, ?_⟩
  intro R hR f hf hfs ω t hω ht hRt
  have ht0 : 0 < t := by linarith
  have herr (s : ℝ) (hs : t ≤ s) :
      ‖(s ^ β : ℝ) * sphericalKernelConvolution K f (s • ω) - radialConvolutionModel A B f ω s‖ ≤
        (D * (1 + R ^ 2) / t) * ∫ y, ‖f y‖ := by
    apply convolution_radialModel_error hKm hKb hf A B s (s ^ β) R
      (D * (1 + R ^ 2) / t) ω (by positivity) hfs
    intro y hy
    have hs0 : 0 < s := ht0.trans_le hs
    have hy' : ‖y‖ ≤ s / 2 := by linarith
    apply (hExp ω y s hω (ht.trans hs) hy').trans
    have hsq : ‖y‖ ^ 2 ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg _) hR).mpr hy
    calc
      _ ≤ D * (1 + R ^ 2) / s := by gcongr
      _ ≤ D * (1 + R ^ 2) / t := div_le_div_of_nonneg_left (by positivity) ht0 hs
  have hmodel (s : ℝ) (hs : t ≤ s) :
      ‖radialConvolutionModel A B f ω s‖ ≤
        s ^ β * ‖sphericalKernelConvolution K f (s • ω)‖ +
        (D * (1 + R ^ 2) / t) * ∫ y, ‖f y‖ := by
    have H := norm_sub_norm_le (radialConvolutionModel A B f ω s)
      (((s ^ β : ℝ) : ℂ) * sphericalKernelConvolution K f (s • ω))
    rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos (ht0.trans_le hs) _)] at H
    linarith [herr s hs]
  have hs : t ≤ t + Real.pi / 2 := by linarith [Real.pi_pos]
  have H := norm_sub_le (radialConvolutionModel A B f ω t)
    (Complex.I * radialConvolutionModel A B f ω (t + Real.pi / 2))
  rw [radialConvolutionModel_outgoing A B t ω hf, norm_mul, norm_mul,
    norm_mul, Complex.norm_I, one_mul] at H
  have hexp : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by simp [Complex.norm_exp]
  rw [hexp, mul_one] at H
  have H1 := hmodel t le_rfl
  have H2 := hmodel (t + Real.pi / 2) hs
  calc
    _ ≤ (t ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
          D * (1 + R ^ 2) / t * ∫ y, ‖f y‖) +
        ((t + Real.pi / 2) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
          D * (1 + R ^ 2) / t * ∫ y, ‖f y‖) := H.trans (add_le_add H1 H2)
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0177

noncomputable section WrapFile0121
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def complexDualityPartner (p : ℝ) (z : ℂ) : ℂ := ‖z‖ ^ (p - 2) • star z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_complexDualityPartner (p : ℝ) : Measurable (complexDualityPartner p) := by
  unfold complexDualityPartner
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_complexDualityPartner {p : ℝ} (hp : 1 < p) (z : ℂ) :
    ‖complexDualityPartner p z‖ = ‖z‖ ^ (p - 1) := by
  by_cases hz : z = 0
  · simp [complexDualityPartner, hz, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  calc
    _ = ‖z‖ ^ (p - 2) * ‖z‖ := by
      simp only [complexDualityPartner, norm_smul, norm_star, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
    _ = ‖z‖ ^ (p - 2) * ‖z‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = ‖z‖ ^ (p - 1) := by rw [← Real.rpow_add hn]; congr 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexDualityPartner_mul {p : ℝ} (hp : 1 < p) (z : ℂ) :
    complexDualityPartner p z * z = Complex.ofReal (‖z‖ ^ p) := by
  by_cases hz : z = 0
  · simp [complexDualityPartner, hz, Real.zero_rpow (by linarith : p ≠ 0)]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [complexDualityPartner, Complex.real_smul, mul_assoc]
  change Complex.ofReal (‖z‖ ^ (p - 2)) * (star z * z) = _
  rw [show star z * z = Complex.ofReal (‖z‖ ^ 2) by simpa using Complex.conj_mul' z,
    ← Complex.ofReal_mul]
  congr 1
  rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_add hn]
  congr 1
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem aestronglyMeasurable_complexDualityPartner {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) (p : ℝ) :
    AEStronglyMeasurable (fun x ↦ complexDualityPartner p (f x)) μ :=
  ((measurable_complexDualityPartner p).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_complexDualityPartner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℂ} (hf : AEStronglyMeasurable f μ) {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun x ↦ complexDualityPartner p (f x)) (ENNReal.ofReal (p / (p - 1))) μ =
      eLpNorm f (ENNReal.ofReal p) μ ^ (p - 1) := by
  have he : ENNReal.ofReal (p / (p - 1)) * ENNReal.ofReal (p - 1) = ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (by linarith)]
  rw [← he, ← eLpNorm_norm_rpow f hf (show 0 < p - 1 by linarith)]
  rw [← eLpNorm_norm (fun x ↦ complexDualityPartner p (f x))
    (aestronglyMeasurable_complexDualityPartner hf p)]
  congr 1
  funext x
  exact norm_complexDualityPartner hp (f x)

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0121

noncomputable section WrapFile0122
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_integral_mul_le_eLpNorm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f g : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ‖∫ x, f x * g x ∂μ‖ₑ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  have := hpq.ennrealOfReal
  calc
    _ ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = eLpNorm (fun x ↦ f x * g x) 1 μ := (eLpNorm_one_eq_lintegral_enorm (hf.mul hg)).symm
    _ ≤ _ := by
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.mul_def] using
        (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal p) (q := ENNReal.ofReal q) (r := 1) hf hg)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_integral_complexDualityPartner {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {f : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) :
    ‖∫ x, complexDualityPartner p (f x) * f x ∂μ‖ₑ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  have hi : Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hf.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  simp_rw [complexDualityPartner_mul hp]
  rw [integral_complex_ofReal, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg (fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)),
    ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun x ↦ by positivity))]
  rw [eLpNorm_rpow_eq_lintegral hp0 hf.aestronglyMeasurable]
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_integral_mul_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {p : ℝ} (hp : 1 < p) {f : X → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) μ) {A : ℝ≥0∞}
    (hbound : ∀ g : X → ℂ, MemLp g (ENNReal.ofReal (p / (p - 1))) μ →
      ‖∫ x, g x * f x ∂μ‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ A := by
  by_cases hAt : A = ⊤
  · simp [hAt]
  let N := eLpNorm f (ENNReal.ofReal p) μ
  have hNt : N ≠ ⊤ := hf.ne
  by_cases hN0 : N = 0
  · change N ≤ A
    simp [hN0]
  have hNpos : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  have hpartner : MemLp (fun x ↦ complexDualityPartner p (f x))
      (ENNReal.ofReal (p / (p - 1))) μ := by
    change eLpNorm _ _ _ < ⊤
    rw [eLpNorm_complexDualityPartner μ hf.aestronglyMeasurable hp]
    exact (ENNReal.rpow_ne_top_of_nonneg (by linarith) hf.ne).lt_top
  have H := hbound (fun x ↦ complexDualityPartner p (f x)) hpartner
  rw [enorm_integral_complexDualityPartner μ hp hf,
    eLpNorm_complexDualityPartner μ hf.aestronglyMeasurable hp] at H
  change N ^ p ≤ A * N ^ (p - 1) at H
  have Hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top hAt (ENNReal.rpow_ne_top_of_nonneg (by linarith) hNt)) H
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at Hr
  have he : N.toReal ^ p = N.toReal * N.toReal ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [he] at Hr
  have Hfinal : N.toReal ≤ A.toReal := by
    by_contra h
    have Hpos := mul_pos (sub_pos.mpr (lt_of_not_ge h)) (Real.rpow_pos_of_pos hNpos (p - 1))
    nlinarith
  exact (ENNReal.toReal_le_toReal hNt hAt).mp Hfinal

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0122

noncomputable section WrapFile0202
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_of_schwartz_pairing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {f : Space n → ℂ} (hf : MemLp f (ENNReal.ofReal p) volume) {A : ℝ≥0∞}
    (hbound : ∀ g : SchwartzMap (Space n) ℂ,
      ‖∫ x, g x * f x‖ₑ ≤ A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume) :
    eLpNorm f (ENNReal.ofReal p) volume ≤ A := by
  by_cases hAt : A = ⊤
  · simp [hAt]
  have hpq : p.HolderConjugate (p / (p - 1)) := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have := hpq.symm.ennrealOfReal
  have hq1 : 1 ≤ ENNReal.ofReal (p / (p - 1)) := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
      (Real.holderConjugate_iff.mp hpq.symm).1.le
  apply eLpNorm_le_of_integral_mul_bound volume hp hf
  intro g hg
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨η, hη, hηbound⟩ := OAI.Analysis.Fourier.SquareFunction.exists_pos_mul_ofReal_le
    (C := A + eLpNorm f (ENNReal.ofReal p) volume) (ENNReal.add_ne_top.mpr ⟨hAt, hf.ne⟩) hε
  obtain ⟨u, hu⟩ := OAI.Analysis.Fourier.SquareFunction.exists_schwartz_eLpNorm_sub_le hq1 ENNReal.ofReal_ne_top hg hη
  have hnormu : eLpNorm u (ENNReal.ofReal (p / (p - 1))) volume ≤
      eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume + ENNReal.ofReal η := by
    have he : (u : Space n → ℂ) = g - (g - (u : Space n → ℂ)) := by ext x; simp
    rw [he]
    exact (eLpNorm_sub_le hq1).trans (add_le_add le_rfl hu)
  have hui : Integrable (fun x ↦ u x * f x) :=
    memLp_one_iff_integrable.mp ((u.memLp (ENNReal.ofReal (p / (p - 1))) volume).fun_mul hf)
  have hri : Integrable (fun x ↦ (g - (u : Space n → ℂ)) x * f x) :=
    memLp_one_iff_integrable.mp ((hg.sub (u.memLp (ENNReal.ofReal (p / (p - 1))) volume)).fun_mul hf)
  have he : (∫ x, g x * f x) =
      (∫ x, u x * f x) + ∫ x, (g - (u : Space n → ℂ)) x * f x := by
    rw [← integral_add hui hri]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Pi.sub_apply]
    ring
  calc
    _ = ‖(∫ x, u x * f x) + ∫ x, (g - (u : Space n → ℂ)) x * f x‖ₑ := congrArg (fun z : ℂ ↦ ‖z‖ₑ) he
    _ ≤ ‖∫ x, u x * f x‖ₑ + ‖∫ x, (g - (u : Space n → ℂ)) x * f x‖ₑ := enorm_add_le _ _
    _ ≤ A * eLpNorm u (ENNReal.ofReal (p / (p - 1))) volume +
        eLpNorm (g - (u : Space n → ℂ)) (ENNReal.ofReal (p / (p - 1))) volume *
          eLpNorm f (ENNReal.ofReal p) volume := add_le_add (hbound u) (enorm_integral_mul_le_eLpNorm volume
        (hg.aestronglyMeasurable.sub u.continuous.aestronglyMeasurable) hf.aestronglyMeasurable hpq.symm)
    _ ≤ A * (eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume + ENNReal.ofReal η) +
        ENNReal.ofReal η * eLpNorm f (ENNReal.ofReal p) volume := add_le_add (mul_le_mul' le_rfl hnormu) (mul_le_mul' hu le_rfl)
    _ = A * eLpNorm g (ENNReal.ofReal (p / (p - 1))) volume +
        (A + eLpNorm f (ENNReal.ofReal p) volume) * ENNReal.ofReal η := by ring
    _ ≤ _ := add_le_add le_rfl hηbound

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0202

noncomputable section WrapFile0123
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularFourier_star {n : ℕ} (f : Space n → ℂ) (ω : Space n) :
    star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω) =
      ∫ x, Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * f x := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
  change (starRingEnd ℂ) (∫ x, Complex.exp (-Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * star (f x)) = _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [← Complex.exp_conj]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_sphericalExtension_pairing {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) :
    ∫ x, f x * OAI.Analysis.Fourier.Restriction.sphericalExtension g x =
      ∫ ω, g ω * star (OAI.Analysis.Fourier.LocalSmoothing.angularFourier (fun x ↦ star (f x)) ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  have hi : Integrable (fun z : Space n × Space n ↦
      f z.1 * (Complex.exp (Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ)) * g z.2))
      (volume.prod (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun z : Space n × Space n ↦
          Complex.exp (Complex.I * ((inner ℝ z.1 z.2 : ℝ) : ℂ))) := by fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with z
      simp only [norm_mul, norm_spherical_character, one_mul, le_refl]
  calc
    _ = ∫ x, ∫ ω, f x *
        (Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      simp only [OAI.Analysis.Fourier.Restriction.sphericalExtension, integral_const_mul]
    _ = ∫ ω, (∫ x, f x *
        (Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) * g ω)) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [angularFourier_star, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0123

noncomputable section WrapFile0167
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_angularFourier_le_integral_norm {n : ℕ} (f : Space n → ℂ) (ω : Space n) :
    ‖OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω‖ ≤ ∫ y, ‖f y‖ := by
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [norm_mul, Complex.norm_exp]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_angularFourier_sphere {n : ℕ} {f : Space n → ℂ} (hf : Integrable f) :
    Integrable (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (∫ y, ‖f y‖)).mono'
    (continuous_angularFourier hf).aestronglyMeasurable
  exact Eventually.of_forall (norm_angularFourier_le_integral_norm f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spherical_character_sub {n : ℕ} (x y ω : Space n) :
    Complex.exp (Complex.I * ((inner ℝ x ω : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((inner ℝ y ω : ℝ) : ℂ)) =
    Complex.exp (Complex.I * ((inner ℝ (x - y) ω : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, inner_sub_left]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_fourier_mul {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (x : Space n) :
    OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * g ω) x =
      ∫ y, f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y) := by
  let F : Space n × Space n → ℂ := fun z ↦ f z.1 *
    (Complex.exp (Complex.I * ((inner ℝ (x - z.1) z.2 : ℝ) : ℂ)) * g z.2)
  have hi : Integrable F (volume.prod (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) := by
    apply (hf.norm.mul_prod hg.norm).mono'
    · have hc : Continuous (fun z : Space n × Space n ↦
          Complex.exp (Complex.I * ((inner ℝ (x - z.1) z.2 : ℝ) : ℂ))) := by fun_prop
      exact hf.aestronglyMeasurable.comp_fst.mul
        (hc.aestronglyMeasurable.mul hg.aestronglyMeasurable.comp_snd)
    · filter_upwards [] with z
      simp only [F, norm_mul, norm_spherical_character, one_mul, le_refl]
  calc
    _ = ∫ ω, ∫ y, F (y, ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply integral_congr_ae
      filter_upwards [] with ω
      unfold OAI.Analysis.Fourier.LocalSmoothing.angularFourier
      rw [← integral_mul_const, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp [F]
      rw [← spherical_character_sub]
      ring
    _ = ∫ y, ∫ ω, F (y, ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [F, OAI.Analysis.Fourier.Restriction.sphericalExtension, integral_const_mul]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0167

noncomputable section WrapFile0168
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_decay_sub_le {n : ℕ} (x y : Space n) {a : ℝ} (ha : 0 ≤ a) :
    (1 + ‖x - y‖) ^ (-a) ≤ (1 + ‖x‖) ^ (-a) * (1 + ‖y‖) ^ a := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hy : 0 < 1 + ‖y‖ := by positivity
  have hxy : 0 < 1 + ‖x - y‖ := by positivity
  have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hbase : 1 + ‖x‖ ≤ (1 + ‖x - y‖) * (1 + ‖y‖) := by
    nlinarith [mul_nonneg (norm_nonneg (x - y)) (norm_nonneg y)]
  have H := Real.rpow_le_rpow hx.le hbase ha
  rw [Real.mul_rpow hxy.le hy.le] at H
  rw [Real.rpow_neg hx.le, Real.rpow_neg hxy.le]
  have hxa : 0 < (1 + ‖x‖) ^ a := Real.rpow_pos_of_pos hx a
  have hxya : 0 < (1 + ‖x - y‖) ^ a := Real.rpow_pos_of_pos hxy a
  rw [inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ hxya hxa]
  simpa only [one_mul, mul_comm] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_fourier_mul_decay {n : ℕ} {f g : Space n → ℂ} {a C : ℝ}
    (hf : Integrable f) (hg : Integrable g (OAI.Analysis.Fourier.Restriction.sphereMeasure n)) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hfw : Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ a))
    (hdecay : ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension g x‖ ≤ C * (1 + ‖x‖) ^ (-a)) (x : Space n) :
    ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * g ω) x‖ ≤
      (C * ∫ y, ‖f y‖ * (1 + ‖y‖) ^ a) * (1 + ‖x‖) ^ (-a) := by
  rw [sphericalExtension_fourier_mul hf hg]
  have hi : Integrable (fun y ↦ f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y)) := by
    have H := hf.bdd_mul
      (((continuous_sphericalExtension hg).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ norm_sphericalExtension_le g (x - y))
    simpa only [Function.comp_apply, Pi.sub_apply, id_eq, mul_comm] using H
  calc
    _ ≤ ∫ y, ‖f y * OAI.Analysis.Fourier.Restriction.sphericalExtension g (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C * (1 + ‖x‖) ^ (-a)) * (‖f y‖ * (1 + ‖y‖) ^ a) := by
      apply integral_mono hi.norm (hfw.const_mul _)
      intro y
      dsimp only
      rw [norm_mul]
      calc
        _ ≤ ‖f y‖ * (C * (1 + ‖x - y‖) ^ (-a)) :=
          mul_le_mul_of_nonneg_left (hdecay (x - y)) (norm_nonneg _)
        _ ≤ ‖f y‖ * (C * ((1 + ‖x‖) ^ (-a) * (1 + ‖y‖) ^ a)) := by
          gcongr
          exact polynomial_decay_sub_le x y ha
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_fourier_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space n → ℂ, Integrable f →
      Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) x‖ ≤
        (C * ∫ y, ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) *
          (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, hdecay⟩ := OAI.Analysis.Fourier.Radial.sphericalExtension_one_polynomial_decay hn
  refine ⟨C, hC, ?_⟩
  intro f hf hfw x
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have H := sphericalExtension_fourier_mul_decay hf (integrable_const (1 : ℂ))
    (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith) hC.le hfw (by simpa only [neg_div] using hdecay) x
  simpa only [mul_one, neg_div] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphericalExtension_fourier_product_decay {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : Space n → ℂ, Integrable f → Integrable g →
      Integrable (fun y ↦ ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      Integrable (fun y ↦ ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) →
      ∀ x, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ OAI.Analysis.Fourier.LocalSmoothing.angularFourier f ω * OAI.Analysis.Fourier.LocalSmoothing.angularFourier g ω) x‖ ≤
        (C * (∫ y, ‖f y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2)) *
          (∫ y, ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2))) *
            (1 + ‖x‖) ^ (-((n : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, HC⟩ := sphericalExtension_fourier_decay hn
  refine ⟨C, hC, ?_⟩
  intro f g hf hg hfw hgw x
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ C * ∫ y, ‖g y‖ * (1 + ‖y‖) ^ (((n : ℝ) - 1) / 2) := by
    positivity
  have H := sphericalExtension_fourier_mul_decay hf (integrable_angularFourier_sphere hg)
    (show 0 ≤ ((n : ℝ) - 1) / 2 by linarith) hpos hfw
    (by simpa only [neg_div] using HC g hg hgw) x
  convert H using 1 ; ring_nf

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0168

noncomputable section WrapFile0169
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_schwartz_polynomial_weight {n : ℕ} (f : SchwartzMap (Space n) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun x ↦ ‖f x‖ * (1 + ‖x‖) ^ a) := by
  obtain ⟨k, hk⟩ := exists_nat_gt a
  have H : Integrable (fun x : Space n ↦ 2 ^ k * (‖f x‖ + ‖x‖ ^ k * ‖f x‖)) :=
    (f.integrable.norm.add (f.integrable_pow_mul volume k)).const_mul _
  apply H.mono'
  · fun_prop
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : (1 + ‖x‖) ^ a ≤ (1 + ‖x‖) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg x]) hk.le
  have hsum : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) := by
    rcases le_total ‖x‖ 1 with hx | hx
    · have h1 : (1 + ‖x‖) ^ k ≤ 2 ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      have h2 : 0 ≤ ‖x‖ ^ k := by positivity
      nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
    · have h1 : (1 + ‖x‖) ^ k ≤ (2 * ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
      rw [mul_pow] at h1
      nlinarith [show 0 ≤ (2 : ℝ) ^ k by positivity]
  calc
    _ ≤ ‖f x‖ * (2 ^ k * (1 + ‖x‖ ^ k)) := mul_le_mul_of_nonneg_left (hpow.trans hsum) (norm_nonneg _)
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0169

noncomputable section WrapFile0170
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem polynomial_weight_dilate_le {n : ℕ} (x : Space n) {R a : ℝ}
    (hR : 1 ≤ R) (ha : 0 ≤ a) :
    (1 + ‖R • x‖) ^ a ≤ R ^ a * (1 + ‖x‖) ^ a := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ R)]
  have H := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + R * ‖x‖)
    (show 1 + R * ‖x‖ ≤ R * (1 + ‖x‖) by nlinarith) ha
  rwa [Real.mul_rpow (by linarith : 0 ≤ R) (by positivity)] at H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_polynomial_weight_dilate {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    Integrable (fun x : Space n ↦ ‖f x‖ * (1 + ‖R • x‖) ^ a) := by
  apply ((integrable_schwartz_polynomial_weight f ha).const_mul (R ^ a)).mono'
  · fun_prop
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ‖f x‖ * (R ^ a * (1 + ‖x‖) ^ a) :=
      mul_le_mul_of_nonneg_left (polynomial_weight_dilate_le x hR ha) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_polynomial_weight_dilate_le {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    (∫ x : Space n, ‖f x‖ * (1 + ‖R • x‖) ^ a) ≤
      R ^ a * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a := by
  rw [← integral_const_mul]
  apply integral_mono (integrable_polynomial_weight_dilate f hR ha)
    ((integrable_schwartz_polynomial_weight f ha).const_mul _)
  intro x
  calc
    _ ≤ ‖f x‖ * (R ^ a * (1 + ‖x‖) ^ a) :=
      mul_le_mul_of_nonneg_left (polynomial_weight_dilate_le x hR ha) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_dilated_schwartz_weight {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (∫ x : Space n, ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) =
      R ^ n * ∫ x : Space n, ‖f x‖ * (1 + ‖R • x‖) ^ a := by
  have H := Measure.integral_comp_smul_of_nonneg (volume : Measure (Space n))
    (fun x : Space n ↦ ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) R (hR := hR.le)
  simp only [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, Space,
    finrank_euclideanSpace_fin, smul_eq_mul] at H
  rw [H]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dilated_schwartz_weight_bound {n : ℕ} (f : SchwartzMap (Space n) ℂ)
    {R a : ℝ} (hR : 1 ≤ R) (ha : 0 ≤ a) :
    Integrable (fun x : Space n ↦ ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) ∧
    (∫ x : Space n, ‖f (R⁻¹ • x)‖ * (1 + ‖x‖) ^ a) ≤
      (R ^ n * R ^ a) * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a := by
  have hR0 : 0 < R := by linarith
  constructor
  · exact integrable_schwartz_polynomial_weight (OAI.Analysis.Fourier.BochnerRiesz.schwartzDilate R⁻¹ (inv_ne_zero hR0.ne') f) ha
  · rw [integral_dilated_schwartz_weight f hR0]
    calc
      _ ≤ R ^ n * (R ^ a * ∫ x : Space n, ‖f x‖ * (1 + ‖x‖) ^ a) :=
        mul_le_mul_of_nonneg_left (integral_polynomial_weight_dilate_le f hR ha) (by positivity)
      _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0170

noncomputable section WrapFile1742
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_common_contDiffOn_neighborhood {ι : Type*} [Fintype ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {x : E} {q : ℕ∞ω} (f : ι → E → F)
    (h : ∀ i, ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ q (f i) (S ∩ O)) :
    ∃ O : Set E, IsOpen O ∧ x ∈ O ∧ ∀ i, ContDiffOn ℝ q (f i) (S ∩ O) := by
  classical
  choose O hO hx hf using h
  refine ⟨⋂ i, O i, isOpen_iInter_of_finite hO, by simpa using hx, ?_⟩
  intro i
  exact (hf i).mono (fun y hy ↦ ⟨hy.1,mem_iInter.mp hy.2 i⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangent_basis_sum {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) (v : ℓ.ker) :
    (∑ i, b.repr v i • (b i : E)) = v := by
  have h := congrArg ℓ.ker.subtype (b.sum_repr v)
  simpa only [map_sum,map_smul,Submodule.subtype_apply] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_tangents_of_basis {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    (f : E → ℝ) (hb : ∀ i, ContDiffOn ℝ q (constantDirectional f (b i)) S) :
    ∀ v, ℓ v = 0 → ContDiffOn ℝ q (constantDirectional f v) S := by
  classical
  intro v hv
  let w : ℓ.ker := ⟨v,hv⟩
  have he : constantDirectional f v = fun x ↦ ∑ i, b.repr w i * constantDirectional f (b i) x := by
    funext x
    change fderiv ℝ f x (w : E) = _
    rw [← tangent_basis_sum ℓ b w, map_sum]
    simp only [map_smul,smul_eq_mul,constantDirectional]
  rw [he]
  exact ContDiffOn.sum (fun i _ ↦ contDiffOn_const.mul (hb i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_bilinear_tangents_of_basis {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    (B : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hb : ∀ i j, ContDiffOn ℝ q (fun x ↦ B x (b i) (b j)) S) :
    ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 → ContDiffOn ℝ q (fun x ↦ B x v w) S := by
  classical
  intro v hv w hw
  let v' : ℓ.ker := ⟨v,hv⟩
  let w' : ℓ.ker := ⟨w,hw⟩
  have he : (fun x ↦ B x v w) = fun x ↦
      ∑ i, ∑ j, b.repr v' i * (b.repr w' j * B x (b i) (b j)) := by
    funext x
    change B x (v' : E) (w' : E) = _
    conv_lhs => rw [← tangent_basis_sum ℓ b v', ← tangent_basis_sum ℓ b w']
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [he]
  exact ContDiffOn.sum (fun i _ ↦ ContDiffOn.sum (fun j _ ↦
    contDiffOn_const.mul (contDiffOn_const.mul (hb i j))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_hessian_mixed_of_diagonals
    {S : Set E} {q : ℕ∞ω} {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (v w : E)
    (hv : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x v v) S)
    (hw : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x w w) S)
    (hs : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (v+w) (v+w)) S) :
    ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x v w) S := by
  have hc : ContDiffOn ℝ q (fun x ↦ (1/2 : ℝ) *
      ((fderiv ℝ (fderiv ℝ f) x (v+w) (v+w) - fderiv ℝ (fderiv ℝ f) x v v) -
        fderiv ℝ (fderiv ℝ f) x w w)) S := contDiffOn_const.mul ((hs.sub hv).sub hw)
  apply hc.congr
  intro x hx
  have hsym := ((hf x hx).isSymmSndFDerivAt (by norm_num)).eq v w
  simp only [map_add,add_apply]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_second_tangents_of_diagonal_basis {ι : Type*} [Fintype ι]
    (ℓ : E →L[ℝ] ℝ) (b : Basis ι ℝ ℓ.ker) {S : Set E} {q : ℕ∞ω}
    {f : E → ℝ} (hf : ∀ x ∈ S, ContDiffAt ℝ 2 f x)
    (hd : ∀ i, ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b i)) S)
    (hs : ∀ i j, ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x
      ((b i : E) + b j) ((b i : E) + b j)) S) :
    ∀ v, ℓ v = 0 → ∀ w, ℓ w = 0 →
      ContDiffOn ℝ q (constantDirectional (constantDirectional f v) w) S := by
  have hb (i j : ι) : ContDiffOn ℝ q (fun x ↦ fderiv ℝ (fderiv ℝ f) x (b i) (b j)) S :=
    contDiffOn_hessian_mixed_of_diagonals hf (b i) (b j) (hd i) (hd j) (hs i j)
  intro v hv w hw
  apply (contDiffOn_bilinear_tangents_of_basis ℓ b (fderiv ℝ (fderiv ℝ f)) hb w hw v hv).congr
  intro x hx
  exact fderiv_constantDirectional_apply (hf x hx) v w

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1742

noncomputable section WrapFile1642
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private abbrev fourthPathHolderNorm (X Y : Type*) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (α : ℝ) : Norm (OAI.Analysis.Normed.Function.Holder.HolderMap X Y α) :=
  inferInstance

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthThirdGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthThirdSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthFourthGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthFourthSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFourthHolderNorm {r : (CoordinateSpace n 4) → ℝ} {α : ℝ} :
    Norm (OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α) :=
  fourthPathHolderNorm _ _ α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem BanachPathLimit.exists_closed_fourth_derivative
    (hn : 1 ≤ n) {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β t : ℝ}
    {s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁}
    (L : BanachPathLimit e lat r B₀ F₀ F₁ hΩD β s t)
    (hr : ContDiff ℝ 3 r) (hB₀ : ContDiff ℝ 4 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {α C M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ j x, r x ≤ 0 → ‖B₀ x+(s j).u x‖ ≤ M₀)
    (h₁ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fun y => B₀ y+(s j).u y) x‖ ≤ M₁)
    (h₂ : ∀ j x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)) x‖ ≤ M₂)
    (h₃ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y))) x‖ ≤ M₃)
    (h₄ : ∀ j x, r x ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun y => B₀ y+(s j).u y)))) x‖ ≤ M₄)
    (hholder : ∀ j x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z => B₀ z+(s j).u z)))) y‖ ≤ C*dist x y^α) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value)) {x | r x < 0} ∧
    ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α,
      ‖Q‖ ≤ max M₄ C ∧ ∀ x (hx : r x < 0),
        OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, hx.le⟩ =
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value))))) x := by
  let : NeZero n := ⟨by omega⟩
  have hu (j : ℕ) : ContDiff ℝ 4 (fun x => B₀ x+(s (L.subsequence j)).u x) :=
    hB₀.add ((s (L.subsequence j)).smooth.of_le (by norm_num))
  have hv (x : (CoordinateSpace n 4)) (hx : r x < 0) :
      Tendsto (fun j => B₀ x+(s (L.subsequence j)).u x) atTop
        (𝓝 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) x)) := by
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value L.value) (x := x) hx.le]
    exact L.converges ⟨x, hx.le⟩
  exact exists_closed_fourth_derivative_of_uniform_bound hr hreg _ hu _ hv hα
    hM₁ hM₂ hM₃ hM₄ (fun j => h₀ (L.subsequence j)) (fun j => h₁ (L.subsequence j))
    (fun j => h₂ (L.subsequence j)) (fun j => h₃ (L.subsequence j))
    (fun j => h₄ (L.subsequence j)) (fun j => hholder (L.subsequence j))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1642

noncomputable section WrapFile1638
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthRegFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthRegFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthRegSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthRegSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthRegThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthRegThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthRegFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthRegFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

omit [Nontrivial E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem C2Holder.contDiffOn_four_closed_of_traces
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := F) hΩD α)
    (hv : ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x < 0})
    (T : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F))
    (Q : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] F))
    (hT : ∀ x (hx : r x < 0), T ⟨x, hx.le⟩ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) x)
    (hQ : ∀ x (hx : r x < 0), Q ⟨x, hx.le⟩ =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))))) x) :
    ContDiffOn ℝ 4 (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)) {x | r x ≤ 0} := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  apply contDiffOn_four_regular_sublevel_of_continuous_traces hr hreg
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U))
    (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension T) (OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension Q)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_value_extension U hx)
    (fun x hx => OAI.Analysis.Normed.Function.Holder.C2Holder.hasFDerivAt_first_extension U hx)
  · intro x hx
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply T (x := x) hx.le, hT x hx]
    have he : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) =ᶠ[𝓝 x]
        fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U))) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U) (x := y) hy.le]
      exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ U hy).2.symm
    have hd := (((hv x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
      (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
    exact (hd.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq he
  · intro x hx
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply Q (x := x) hx.le, hQ x hx]
    have he : OAI.Analysis.Normed.Function.Holder.boundedZeroExtension T =ᶠ[𝓝 x]
        fderiv ℝ (fderiv ℝ (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value U)))) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply T (x := y) hy.le]
      exact hT y hy
    have hd := ((((hv x hx).contDiffAt (hΩ.mem_nhds hx)).fderiv_right
      (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num)
    exact (hd.differentiableAt (by norm_num)).hasFDerivAt.congr_of_eventuallyEq he

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1638

noncomputable section WrapFile0181
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_Icc_add_right {F : ℝ → ℝ≥0∞} (hF : Measurable F) (a b d : ℝ) :
    (∫⁻ t in Icc a b, F (t + d)) = ∫⁻ t in Icc (a + d) (b + d), F t := by
  have H := (measurePreserving_add_right (volume : Measure ℝ) d).setLIntegral_comp_preimage
    (s := Icc (a + d) (b + d)) measurableSet_Icc hF
  have he : (fun t : ℝ ↦ t + d) ⁻¹' Icc (a + d) (b + d) = Icc a b := by
    ext t
    simp only [mem_preimage, mem_Icc, add_le_add_iff_right]
  simpa only [he] using H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_shifted_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {F : Space n → ℝ≥0∞} (hF : Measurable F) {a : ℝ} (ha : 0 < a) (b : ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    (∫⁻ ω, ∫⁻ t in Icc a b, F ((t + d) • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      (ENNReal.ofReal (a ^ (n - 1)))⁻¹ * ∫⁻ x, F x := by
  calc
    _ = ∫⁻ ω, ∫⁻ t in Icc (a + d) (b + d), F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_congr
      intro ω
      exact lintegral_Icc_add_right (F := fun t : ℝ ↦ F (t • ω)) (by fun_prop) a b d
    _ ≤ ∫⁻ ω, ∫⁻ t in Icc a (b + d), F (t • ω) ∂volume ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono
      intro ω
      apply lintegral_mono_set
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    _ ≤ _ := lintegral_radial_annulus_le hn hF ha (b + d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_shifted_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    {a : ℝ} (ha : 0 < a) (b : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    eLpNorm (fun z : Space n × ℝ ↦ f ((z.2 + d) • z.1)) (ENNReal.ofReal p)
      ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))) ≤
    ((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hm : Measurable (fun z : Space n × ℝ ↦ f ((z.2 + d) • z.1)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, lintegral_prod _ (by fun_prop)]
  have H := lintegral_shifted_radial_annulus_le hn (hf.enorm.pow_const p) ha b hd
  have H' := ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hp.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)] using H'

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0181

noncomputable section WrapFile0183
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annular_norm_pair_bound {n : ℕ} (hn : 1 ≤ n)
    {G U : Space n → ℂ} (hG : Measurable G) (hU : Measurable U)
    {p c W E a b d : ℝ} (hp : 1 ≤ p) (hc : 0 ≤ c) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (ha : 0 < a) (hd : 0 ≤ d)
    (hbound : ∀ ω : Space n, ‖ω‖ = 1 → ∀ t ∈ Icc a b,
      c * ‖G ω‖ ≤ W * (‖U (t • ω)‖ + ‖U ((t + d) • ω)‖) + E) :
    ENNReal.ofReal c * (eLpNorm G (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
      ENNReal.ofReal (b - a) ^ (1 / p)) ≤
    ENNReal.ofReal W * (2 * (((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) *
      eLpNorm U (ENNReal.ofReal p) volume)) +
    ENNReal.ofReal E * (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal (b - a)) ^ (1 / p) := by
  let μ := (OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))
  let F : Space n × ℝ → ℂ := fun z ↦ (c : ℂ) * G z.1
  let V : Space n × ℝ → ℂ := fun z ↦ U (z.2 • z.1)
  let Z : Space n × ℝ → ℂ := fun z ↦ U ((z.2 + d) • z.1)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have hV : Measurable V := by dsimp [V]; fun_prop
  have hZ : Measurable Z := by dsimp [Z]; fun_prop
  have ho : ∀ᵐ z : Space n × ℝ ∂μ, ‖z.1‖ = 1 := by
    apply (Measure.ae_prod_iff_ae_ae
      ((isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet :
        MeasurableSet {z : Space n × ℝ | ‖z.1‖ = 1})).mpr
    filter_upwards [OAI.OMeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
    exact Filter.Eventually.of_forall fun _ ↦ hω
  have ht : ∀ᵐ z : Space n × ℝ ∂μ, z.2 ∈ Icc a b := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
    exact Filter.Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Icc
  have hpoint : ∀ᵐ z ∂μ, ‖F z‖ ≤ W * (‖V z‖ + ‖Z z‖) + E := by
    filter_upwards [ho, ht] with z hz ht
    simpa only [F, V, Z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
      using hbound z.1 hz z.2 ht
  have H := eLpNorm_le_norm_pair μ hF.aestronglyMeasurable hV.aestronglyMeasurable
    hZ.aestronglyMeasurable hp hW hE hpoint
  have hnorm : eLpNorm F (ENNReal.ofReal p) μ =
      ENNReal.ofReal c * (eLpNorm G (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) *
        ENNReal.ofReal (b - a) ^ (1 / p)) := by
    change eLpNorm ((c : ℂ) • (fun z : Space n × ℝ ↦ G z.1)) _ _ = _
    have hc' : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    rw [eLpNorm_const_smul, hc']
    rw [eLpNorm_fun_fst (OAI.Analysis.Fourier.Restriction.sphereMeasure n) (volume.restrict (Icc a b)) hG (by linarith)]
    simp only [Measure.restrict_apply_univ, Real.volume_Icc]
  rw [hnorm] at H
  have hVb := eLpNorm_radial_annulus_le hn hU (by linarith : 0 < p) ha b
  have hZb := eLpNorm_shifted_radial_annulus_le hn hU (by linarith : 0 < p) ha b hd
  have hmass : μ univ = OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal (b - a) := by
    dsimp [μ]
    rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Real.volume_Icc]
  rw [hmass] at H
  apply H.trans
  gcongr
  simpa only [two_mul] using add_le_add hVb hZb

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0183

noncomputable section WrapFile0184
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_sphericalKernelConvolution {n : ℕ} {K f : Space n → ℂ}
    (hK : Measurable K) (hf : Measurable f) : Measurable (sphericalKernelConvolution K f) := by
  have H : Measurable (fun z : Space n × Space n ↦ K (z.1 - z.2) * f z.2) := by fun_prop
  exact H.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem twoRadius_fourier_norm_bound {n : ℕ} (hn : 1 ≤ n) {K : Space n → ℂ}
    (hKm : Measurable K) {M : ℝ} (hKb : ∀ x, ‖K x‖ ≤ M)
    (β A B C : ℝ) (hβ : 0 ≤ β) (hC : 0 ≤ C)
    (hK : ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖(‖x‖ ^ β : ℝ) * K x - (radialOscillation A B ‖x‖ : ℝ)‖ ≤ C / ‖x‖) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (R : ℝ), 0 ≤ R → ∀ (f : Space n → ℂ), Measurable f → Integrable f →
      (∀ y, R < ‖y‖ → f y = 0) → ∀ (p T : ℝ), 1 ≤ p → 2 ≤ T → 2 * R ≤ T → Real.pi / 2 ≤ T →
      ENNReal.ofReal ‖(A : ℂ) - Complex.I * (B : ℂ)‖ *
        (eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularFourier f) (ENNReal.ofReal p) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) * ENNReal.ofReal T ^ (1 / p)) ≤
      ENNReal.ofReal ((3 * T) ^ β) * (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) *
        eLpNorm (sphericalKernelConvolution K f) (ENNReal.ofReal p) volume)) +
      ENNReal.ofReal (D * (1 + R ^ 2) / T * ∫ y, ‖f y‖) *
        (OAI.Analysis.Fourier.Restriction.sphereMeasure n univ * ENNReal.ofReal T) ^ (1 / p) := by
  obtain ⟨D, hD, hpoint⟩ := twoRadius_fourier_bound hKm hKb β A B C hC hK
  refine ⟨D, hD, ?_⟩
  intro R hR f hfm hfi hfs p T hp hT hRT hpi
  have hT0 : 0 < T := by linarith
  have H := annular_norm_pair_bound (c := ‖(A : ℂ) - Complex.I * (B : ℂ)‖)
    (W := (3 * T) ^ β) (E := D * (1 + R ^ 2) / T * ∫ y, ‖f y‖)
    hn (continuous_angularFourier hfi).measurable
    (measurable_sphericalKernelConvolution hKm hfm) hp (norm_nonneg _)
    (Real.rpow_nonneg (by positivity) β)
    (show 0 ≤ D * (1 + R ^ 2) / T * ∫ y, ‖f y‖ by positivity) hT0
    (show 0 ≤ Real.pi / 2 by positivity) (b := 2 * T) ?_
  · simpa only [show 2 * T - T = T by ring] using H
  intro ω hω t ht
  have ht0 : 0 < t := hT0.trans_le ht.1
  have H := hpoint R hR f hfi hfs ω t hω (hT.trans ht.1) (hRT.trans ht.1)
  apply H.trans
  have htl : t ≤ 3 * T := by linarith [ht.2]
  have htu : t + Real.pi / 2 ≤ 3 * T := by linarith [ht.2]
  have htp : 0 ≤ t + Real.pi / 2 := by positivity
  have h1 := Real.rpow_le_rpow ht0.le htl hβ
  have h2 := Real.rpow_le_rpow htp htu hβ
  have h3 : D * (1 + R ^ 2) / t ≤ D * (1 + R ^ 2) / T :=
    div_le_div_of_nonneg_left (by positivity) hT0 ht.1
  calc
    _ ≤ (3 * T) ^ β * ‖sphericalKernelConvolution K f (t • ω)‖ +
        (3 * T) ^ β * ‖sphericalKernelConvolution K f ((t + Real.pi / 2) • ω)‖ +
        D * (1 + R ^ 2) / T * ∫ y, ‖f y‖ := by gcongr
    _ = _ := by ring

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0184

noncomputable section WrapFile0185
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radial_jacobian_factor (n : ℕ) {T : ℝ} (hT : 0 < T) (p : ℝ) :
    ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) =
      ENNReal.ofReal T ^ (-((n - 1 : ℕ) : ℝ) / p) := by
  rw [ENNReal.ofReal_pow hT.le, ← ENNReal.rpow_natCast, ← ENNReal.rpow_neg, ← ENNReal.rpow_mul]
  congr 1
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annular_time_rate {n : ℕ} (hn : 1 ≤ n) {T : ℝ} (hT : 0 < T) (p β : ℝ) :
    (ENNReal.ofReal T ^ (1 / p))⁻¹ *
      (ENNReal.ofReal ((3 * T) ^ β) *
        (2 * ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p))) =
      ENNReal.ofReal (2 * 3 ^ β * T ^ (β - (n : ℝ) / p)) := by
  rw [← ENNReal.rpow_neg, radial_jacobian_factor n hT]
  simp only [ENNReal.ofReal_rpow_of_pos hT]
  have he : T ^ (-(1 / p)) * ((3 * T) ^ β * (2 * T ^ (-((n - 1 : ℕ) : ℝ) / p))) =
      2 * 3 ^ β * T ^ (β - (n : ℝ) / p) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hT.le]
    calc
      _ = 2 * 3 ^ β * (T ^ (-(1 / p)) * T ^ β * T ^ (-((n - 1 : ℕ) : ℝ) / p)) := by ring
      _ = 2 * 3 ^ β * T ^ (-(1 / p) + β + -((n - 1 : ℕ) : ℝ) / p) := by
        rw [← Real.rpow_add hT, ← Real.rpow_add hT]
      _ = _ := by
        congr 2
        rw [Nat.cast_sub hn]
        push_cast
        ring
  rw [← he]
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ T ^ (-(1 / p))),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (3 * T) ^ β),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annular_time_mass_cancel {T p : ℝ} (hT : 0 < T) (hp : 0 < p) (m : ℝ≥0∞) :
    (ENNReal.ofReal T ^ (1 / p))⁻¹ * (m * ENNReal.ofReal T) ^ (1 / p) = m ^ (1 / p) := by
  have hc : ENNReal.ofReal T ^ (1 / p) ≠ 0 :=
    ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top)
  have hct : ENNReal.ofReal T ^ (1 / p) ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p), mul_left_comm,
    ENNReal.inv_mul_cancel hc hct, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem annular_inequality_normalize {n : ℕ} (hn : 1 ≤ n) {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) (β : ℝ) (c F U E m : ℝ≥0∞)
    (h : c * (F * ENNReal.ofReal T ^ (1 / p)) ≤
      ENNReal.ofReal ((3 * T) ^ β) *
        (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) * U)) +
      E * (m * ENNReal.ofReal T) ^ (1 / p)) :
    c * F ≤ ENNReal.ofReal (2 * 3 ^ β * T ^ (β - (n : ℝ) / p)) * U + E * m ^ (1 / p) := by
  let v := ENNReal.ofReal T ^ (1 / p)
  have hv : v ≠ 0 := ne_of_gt (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hT) ENNReal.ofReal_ne_top)
  have hvt : v ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  calc
    c * F = v⁻¹ * (c * (F * v)) := by
      calc
        _ = c * F * (v⁻¹ * v) := by rw [ENNReal.inv_mul_cancel hv hvt, mul_one]
        _ = _ := by ring
    _ ≤ v⁻¹ * (ENNReal.ofReal ((3 * T) ^ β) *
        (2 * (((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p) * U)) +
        E * (m * ENNReal.ofReal T) ^ (1 / p)) := mul_le_mul' le_rfl h
    _ = (v⁻¹ * (ENNReal.ofReal ((3 * T) ^ β) *
          (2 * ((ENNReal.ofReal (T ^ (n - 1)))⁻¹) ^ (1 / p)))) * U +
        E * (v⁻¹ * (m * ENNReal.ofReal T) ^ (1 / p)) := by ring
    _ = _ := by rw [annular_time_rate hn hT, annular_time_mass_cancel hT hp]

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0185

noncomputable section WrapFile0232
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def restrictionObservationRadius (n : ℕ) (R : ℝ) : ℝ := (2 + Real.pi) * R ^ (n + 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restrictionObservationRadius_bounds (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    2 ≤ restrictionObservationRadius n R ∧ 2 * R ≤ restrictionObservationRadius n R ∧
      Real.pi / 2 ≤ restrictionObservationRadius n R := by
  have h1 : 1 ≤ R ^ (n + 2) := one_le_pow₀ hR
  have h2 : R ≤ R ^ (n + 2) := by
    calc
      R = R ^ 1 := (pow_one R).symm
      _ ≤ _ := pow_le_pow_right₀ hR (by omega)
  have hpi := Real.pi_pos
  unfold restrictionObservationRadius
  constructor
  · nlinarith
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restrictionObservationRadius_error (n : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (1 + R ^ 2) / restrictionObservationRadius n R * R ^ n ≤ 1 := by
  have hT : 0 < restrictionObservationRadius n R := by
    have := (restrictionObservationRadius_bounds n hR).1
    linarith
  rw [div_mul_eq_mul_div, div_le_one hT]
  have h1 : R ^ n ≤ R ^ (n + 2) := pow_le_pow_right₀ hR (by omega)
  have h2 : R ^ 2 * R ^ n = R ^ (n + 2) := by rw [← pow_add]; congr 1; omega
  unfold restrictionObservationRadius
  have hpi := mul_nonneg Real.pi_pos.le (pow_nonneg (by linarith : 0 ≤ R) (n + 2))
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restrictionObservationRadius_power (n : ℕ) {R : ℝ} (hR : 0 < R) (δ : ℝ) :
    restrictionObservationRadius n R ^ δ =
      (2 + Real.pi) ^ δ * R ^ (((n : ℝ) + 2) * δ) := by
  unfold restrictionObservationRadius
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul hR.le]
  norm_num

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0232

noncomputable section WrapFile1660
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

section General
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_derivative_invertible {F : X → Y} (hF : ContDiff ℝ 2 F) :
    IsOpen {x | (fderiv ℝ F x).IsInvertible} := by
  exact ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hF.fderiv_right (m := 0) (by norm_num)).continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_derivative_invertible {F : X → Y} (hF : ContDiff ℝ 2 F)
    {x : X} (hx : (fderiv ℝ F x).IsInvertible) :
    ∀ᶠ y in 𝓝 x, (fderiv ℝ F y).IsInvertible :=
  (isOpen_derivative_invertible hF).eventually_mem hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_branch_eventually_invertible {F : X → Y} (hF : ContDiff ℝ 2 F)
    {x : X} (hx : (fderiv ℝ F x).IsInvertible) {G : Y → X}
    (hG : ContinuousAt G (F x)) (hGx : G (F x) = x)
    (hr : ∀ᶠ y in 𝓝 (F x), F (G y) = y) :
    ∀ᶠ y in 𝓝 (F x), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible := by
  have ht : Tendsto G (𝓝 (F x)) (𝓝 x) := by
    simpa only [ContinuousAt,hGx] using hG
  exact hr.and (ht.eventually (eventually_derivative_invertible hF hx))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem smooth_localInverse_with_invertible_derivative
    {F : X → Y} (hF : ContDiff ℝ ∞ F) (x : X) (L : X ≃L[ℝ] Y)
    (hL : fderiv ℝ F x = L.toContinuousLinearMap) :
    ∃ G : Y → X, ContDiffAt ℝ ∞ G (F x) ∧ G (F x) = x ∧
      (∀ᶠ y in 𝓝 (F x), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible) ∧
      (∀ᶠ z in 𝓝 x, G (F z) = z) := by
  have hd : HasFDerivAt F L.toContinuousLinearMap x := by
    rw [← hL]
    exact (hF.differentiable (by simp) x).hasFDerivAt
  have hs := hF.contDiffAt.hasStrictFDerivAt' hd (by simp)
  let G := hF.contDiffAt.localInverse hd (by simp)
  have hG : ContDiffAt ℝ ∞ G (F x) := hF.contDiffAt.to_localInverse hd (by simp)
  have hGx : G (F x) = x := hF.contDiffAt.localInverse_apply_image hd (by simp)
  have hi : (fderiv ℝ F x).IsInvertible := by
    rw [hL]
    exact ⟨L,rfl⟩
  exact ⟨G,hG,hGx,inverse_branch_eventually_invertible (hF.of_le (by simp))
    hi hG.continuousAt hGx hs.eventually_right_inverse,hs.eventually_left_inverse⟩

end General

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance invertibleFirstGroup : NormedAddCommGroup (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance invertibleFirstSpace : NormedSpace ℝ (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance invertibleSecondGroup : NormedAddCommGroup
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance invertibleSecondSpace : NormedSpace ℝ
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicMooreDirichlet_invertible_neighborhood
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hinv : (fderiv ℝ
      (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u).IsInvertible) :
    ∃ O : Set (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b),
      IsOpen O ∧ u ∈ O ∧ ∀ w ∈ O, (fderiv ℝ
        (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) w).IsInvertible := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
  have hF : ContDiff ℝ 2 F :=
    (contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv).of_le (by simp)
  exact ⟨{w | (fderiv ℝ F w).IsInvertible},isOpen_derivative_invertible hF,hinv,
    fun _ hw ↦ hw⟩

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicMooreDirichlet_localInverse_invertible
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b ≃L[ℝ]
      OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b)
    (hL : fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u =
      L.toContinuousLinearMap) :
    let F := periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv
    ∃ G : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := K) (α := α) e b →
      OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      ContDiffAt ℝ ∞ G (F u) ∧ G (F u) = u ∧
      (∀ᶠ y in 𝓝 (F u), F (G y) = y ∧ (fderiv ℝ F (G y)).IsInvertible) ∧
      (∀ᶠ z in 𝓝 u, G (F z) = z) := by
  let : Fact (IsOpen Ω) := ⟨hΩ⟩
  dsimp only
  exact smooth_localInverse_with_invertible_derivative
    (contDiff_periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots v hv) u L hL

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1660

noncomputable section WrapFile1772
noncomputable section
open Set Module
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {m s : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set (CoordinateSpace m s)} {hΩK : Ω ⊆ K} {α : ℝ}
  {e : CoordinateSpace m s ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance shiftFirstGroup : NormedAddCommGroup (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance shiftFirstSpace : NormedSpace ℝ (CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance shiftSecondGroup : NormedAddCommGroup
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance shiftSecondSpace : NormedSpace ℝ
    (CoordinateSpace m s →L[ℝ] CoordinateSpace m s →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance shiftC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance shiftC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodicMooreDirichletOperator_shift
    (hΩ : IsOpen Ω) (hKΩ : K ⊆ closure Ω)
    (hΩper : LatticePeriodic e b (fun x ↦ x ∈ Ω))
    (hKper : LatticePeriodic e b (fun x ↦ x ∈ K))
    (hα : 0 ≤ α) (slots : Fin s → Q) (B g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hB : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hg : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (he : g = B + u.val) :
    fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots g hg) 0 =
      fderiv ℝ (periodicMooreDirichletOperator hΩ hKΩ hΩper hKper hα slots B hB) u := by
  ext w : 1
  apply Subtype.ext
  have hleft := fderiv_periodicMooreDirichletOperator_coe hΩ hKΩ hΩper hKper hα slots g hg (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) w
  have hright := fderiv_periodicMooreDirichletOperator_coe hΩ hKΩ hΩper hKper hα slots B hB u w
  have heq : g + (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)).val = B + u.val := by simpa only [ZeroMemClass.coe_zero,add_zero] using he
  exact hleft.trans ((congrArg
    (fun z : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) ↦ fderiv ℝ (mooreDirichletOperator hα slots) z w.val) heq).trans hright.symm)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1772
