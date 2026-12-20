import Mathlib.Topology.MetricSpace.CoveringNumbers
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part013
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part016
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part017

noncomputable section WrapFile0154
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem criticalExponent_gt_two {n : ℕ} (hn : 2 ≤ n) : 2 < OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  rw [lt_div_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem diagonal_restriction_range {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < q) :
    ((n : ℝ) + 1) / ((n : ℝ) - 1) * OAI.Analysis.Fourier.Restriction.conjugateExponent (ENNReal.ofReal q) < q := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq2 : 2 < q := (criticalExponent_gt_two hn).trans hq
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  have hmul : 2 * (n : ℝ) < q * ((n : ℝ) - 1) := (div_lt_iff₀ hn1).mp hq
  have hA : ((n : ℝ) + 1) / ((n : ℝ) - 1) < q - 1 :=
    (div_lt_iff₀ hn1).mpr (by nlinarith)
  simp only [OAI.Analysis.Fourier.Restriction.conjugateExponent, ENNReal.ofReal_ne_top, ↓reduceIte,
    ENNReal.toReal_ofReal hq0.le]
  rw [← mul_div_assoc, div_lt_iff₀ hqm1]
  simpa only [mul_comm] using mul_lt_mul_of_pos_right hA hq0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetTubeOverlap {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n) (c : Fin m → ℂ)
    (y : Space n) : ℝ :=
  ∑ i, (OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) (x i)).indicator
    (fun _ ↦ (‖c i‖ * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) / 2) ^ 2) y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetTubeOverlap_nonneg {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n)
    (c : Fin m → ℂ) (y : Space n) : 0 ≤ packetTubeOverlap δ v x c y := by
  apply Finset.sum_nonneg
  intro i _
  apply Set.indicator_nonneg
  intro _ _
  positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_packetTubeOverlap {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n)
    (c : Fin m → ℂ) : Measurable (packetTubeOverlap δ v x c) := by
  apply Finset.measurable_sum
  intro i _
  exact measurable_const.indicator (measurableSet_tube _ _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetTubeOverlap_le {n m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (v x : Fin m → Space n) (c : Fin m → ℂ) (hv : ∀ i, ‖v i‖ = 1) (y : Space n) :
    packetTubeOverlap δ v x c y ≤
      ∑ i, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c i * capPacket δ (v i) (x i) ω)
        ((δ ^ 2)⁻¹ • y)‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hy : y ∈ OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) (x i)
  · rw [Set.indicator_of_mem hy]
    have hpacket := cap_packet_lower_bound hδ (hv i) hy
    have hw : ‖c i‖ * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) / 2 ≤
        ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c i * capPacket δ (v i) (x i) ω)
          ((δ ^ 2)⁻¹ • y)‖ := by
      rw [OAI.Analysis.Fourier.Restriction.sphericalExtension_const_mul, norm_mul]
      convert mul_le_mul_of_nonneg_left hpacket (norm_nonneg (c i)) using 1
      ring
    exact pow_le_pow_left₀ (by positivity) hw 2
  · rw [Set.indicator_of_notMem hy]
    positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_weighted_tube_overlap
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {r q : ℝ} (hr : 1 < r) (hq : 2 ≤ q) (hcrit : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < q)
    (hdiag : ((n : ℝ) + 1) / ((n : ℝ) - 1) *
      OAI.Analysis.Fourier.Restriction.conjugateExponent (ENNReal.ofReal r) < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ (v x : Fin m → Space n) (c : Fin m → ℂ), (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      Integrable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume ∧
      (∫ y, packetTubeOverlap δ v x c y ^ (q / 2)) ≤
        (δ ^ 2) ^ n * (C ^ q *
          (∑ i, ‖c i‖ ^ r * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ^ (q / r)) := by
  obtain ⟨C, hC, hbound⟩ := restriction_implies_packet_square_estimate hR n hn hr hq hcrit hdiag
  refine ⟨C, hC, ?_⟩
  intro m δ hδ v x c hv hsep
  obtain ⟨henergy, hestimate⟩ := hbound m δ hδ v x c hsep
  let energy : Space n → ℝ := fun y ↦
    (∑ i, ‖OAI.Analysis.Fourier.Restriction.sphericalExtension (fun ω ↦ c i * capPacket δ (v i) (x i) ω) y‖ ^ 2) ^ (q / 2)
  have hi : Integrable (fun y ↦ energy ((δ ^ 2)⁻¹ • y)) volume :=
    henergy.comp_smul (inv_ne_zero (pow_ne_zero 2 hδ.ne'))
  have hdom (y : Space n) : packetTubeOverlap δ v x c y ^ (q / 2) ≤
      energy ((δ ^ 2)⁻¹ • y) :=
    Real.rpow_le_rpow (packetTubeOverlap_nonneg δ v x c y)
      (packetTubeOverlap_le hδ v x c hv y) (by linarith)
  have hm : AEStronglyMeasurable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ q / 2)).comp_aestronglyMeasurable
      (measurable_packetTubeOverlap δ v x c).aestronglyMeasurable
  have ho : Integrable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume := by
    apply hi.mono' hm
    exact Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (Real.rpow_nonneg (packetTubeOverlap_nonneg δ v x c y) _)]
      exact hdom y
  refine ⟨ho, (integral_mono ho hi hdom).trans ?_⟩
  rw [Measure.integral_comp_inv_smul_of_nonneg volume energy (sq_nonneg δ)]
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [hdim, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hestimate (by positivity)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_diagonal_packet_bound
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {q : ℝ} (hq : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ (v x : Fin m → Space n) (c : Fin m → ℂ), (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      Integrable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume ∧
      (∫ y, packetTubeOverlap δ v x c y ^ (q / 2)) ≤
        (δ ^ 2) ^ n * (C ^ q * ∑ i, ‖c i‖ ^ q *
          (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) := by
  have hq2 := (criticalExponent_gt_two hn).trans hq
  have hq0 : q ≠ 0 := by linarith
  obtain ⟨C, hC, hbound⟩ := restriction_implies_weighted_tube_overlap hR n hn
    (by linarith : 1 < q) hq2.le hq (diagonal_restriction_range hn hq)
  refine ⟨C, hC, ?_⟩
  simpa only [div_self hq0, Real.rpow_one] using hbound

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0154

noncomputable section WrapFile0155
open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finsetSum_iSup_independent {m : ℕ} {β : Type*} [Nonempty β]
    (F : Fin m → β → ℝ≥0∞) :
    (∑ i, ⨆ b, F i b) = ⨆ b : Fin m → β, ∑ i, F i (b i) := by
  classical
  have heval (i : Fin m) : (⨆ b : Fin m → β, F i (b i)) = ⨆ b, F i b := by
    apply le_antisymm
    · exact iSup_le fun b ↦ le_iSup (F i) (b i)
    · exact iSup_le fun b ↦ le_iSup (fun b' : Fin m → β ↦ F i (b' i)) (fun _ ↦ b)
  simp_rw [← heval]
  apply ENNReal.finsetSum_iSup
  intro u v
  refine ⟨fun i ↦ if F i (u i) ≤ F i (v i) then v i else u i, ?_⟩
  intro i
  dsimp only
  split_ifs with h
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, le_of_not_ge h⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_lp_duality_nonneg {m : ℕ} {p q B : ℝ} (hpq : p.HolderConjugate q)
    (y : Fin m → ℝ) (hy : ∀ i, 0 ≤ y i) (hB : 0 ≤ B)
    (hdual : ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i) →
      (∑ i, a i * y i) ≤ B * (∑ i, a i ^ q) ^ (1 / q)) :
    (∑ i, y i ^ p) ^ (1 / p) ≤ B := by
  let S : ℝ := ∑ i, y i ^ p
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hy i) p
  by_cases hzero : S = 0
  · change S ^ (1 / p) ≤ B
    rw [hzero, Real.zero_rpow hpq.one_div_ne_zero]
    exact hB
  have hSpos : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
  have hopt (i : Fin m) : y i ^ (p - 1) * y i = y i ^ p := by
    by_cases hi : y i = 0
    · simp [hi, Real.zero_rpow hpq.sub_one_ne_zero, Real.zero_rpow hpq.ne_zero]
    · calc
        y i ^ (p - 1) * y i = y i ^ (p - 1) * y i ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = y i ^ ((p - 1) + 1) := (Real.rpow_add (lt_of_le_of_ne (hy i) (Ne.symm hi)) _ _).symm
        _ = y i ^ p := by congr 1; ring
  have hnorm (i : Fin m) : (y i ^ (p - 1)) ^ q = y i ^ p := by
    rw [← Real.rpow_mul (hy i), hpq.sub_one_mul_conj]
  have h := hdual (fun i ↦ y i ^ (p - 1)) (fun i ↦ Real.rpow_nonneg (hy i) _)
  simp only [hopt, hnorm] at h
  change S ≤ B * S ^ (1 / q) at h
  have hd : S / S ^ (1 / q) ≤ B := (div_le_iff₀ (Real.rpow_pos_of_pos hSpos _)).mpr h
  have he : 1 - 1 / q = 1 / p := by simpa only [one_div] using hpq.symm.one_sub_inv
  have hquot : S / S ^ (1 / q) = S ^ (1 / p) := by
    conv_lhs => lhs; rw [← Real.rpow_one S]
    rw [← Real.rpow_sub hSpos, he]
  rw [hquot] at hd
  exact hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_set_integrals_of_overlap
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {m : ℕ}
    {p q B : ℝ} (hpq : p.HolderConjugate q) (hB : 0 ≤ B)
    (T : Fin m → Set α) (hT : ∀ i, MeasurableSet (T i))
    (hTfin : ∀ i, μ (T i) < ∞)
    (hoverlap : ∀ a : Fin m → ℝ, (∀ i, 0 ≤ a i) →
      MemLp (fun x ↦ ∑ i, (T i).indicator (fun _ ↦ a i) x) (ENNReal.ofReal q) μ ∧
      (∫ x, (∑ i, (T i).indicator (fun _ ↦ a i) x) ^ q ∂μ) ^ (1 / q) ≤
        B * (∑ i, a i ^ q) ^ (1 / q))
    {f : α → ℂ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    (∑ i, (∫ x in T i, ‖f x‖ ∂μ) ^ p) ^ (1 / p) ≤
      B * (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) := by
  have hi (i : Fin m) : IntegrableOn (fun x ↦ ‖f x‖) (T i) μ := by
    have : IsFiniteMeasure (μ.restrict (T i)) := ⟨by simpa using hTfin i⟩
    exact (hf.norm.mono_measure Measure.restrict_le_self).integrable
      (ENNReal.one_le_ofReal.mpr hpq.lt.le)
  apply finite_lp_duality_nonneg hpq
    (fun i ↦ ∫ x in T i, ‖f x‖ ∂μ)
    (fun i ↦ integral_nonneg fun x ↦ norm_nonneg (f x))
    (mul_nonneg hB (Real.rpow_nonneg (integral_nonneg fun x ↦
      Real.rpow_nonneg (norm_nonneg (f x)) _) _))
  intro a ha
  let φ : α → ℝ := fun x ↦ ∑ i, (T i).indicator (fun _ ↦ a i) x
  obtain ⟨hφ, hφbound⟩ := hoverlap a ha
  have hφnonneg (x : α) : 0 ≤ φ x := by
    exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ ha i) x
  have hind (i : Fin m) : Integrable ((T i).indicator (fun x ↦ a i * ‖f x‖)) μ :=
    (integrable_indicator_iff (hT i)).mpr ((hi i).const_mul (a i))
  have heq : (fun x ↦ ‖f x‖ * φ x) =
      fun x ↦ ∑ i, (T i).indicator (fun x ↦ a i * ‖f x‖) x := by
    funext x
    simp only [φ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hx : x ∈ T i <;> simp [hx, mul_comm]
  have hpair : (∫ x, ‖f x‖ * φ x ∂μ) = ∑ i, a i * ∫ x in T i, ‖f x‖ ∂μ := by
    rw [heq, integral_finsetSum Finset.univ (fun i _ ↦ hind i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hT i), integral_const_mul]
  rw [← hpair]
  calc
    (∫ x, ‖f x‖ * φ x ∂μ) ≤
        (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) * (∫ x, φ x ^ q ∂μ) ^ (1 / q) :=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (Filter.Eventually.of_forall fun x ↦ norm_nonneg (f x))
        (Filter.Eventually.of_forall hφnonneg) hf.norm hφ
    _ ≤ (∫ x, ‖f x‖ ^ p ∂μ) ^ (1 / p) * (B * (∑ i, a i ^ q) ^ (1 / q)) :=
      mul_le_mul_of_nonneg_left hφbound (Real.rpow_nonneg
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) _) _)
    _ = _ := by ring

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0155

noncomputable section WrapFile0156
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tubeOverlap {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n) (a : Fin m → ℝ)
    (y : Space n) : ℝ := ∑ i, (OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) (x i)).indicator (fun _ ↦ a i) y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tubeOverlap_nonneg {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n)
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) (y : Space n) : 0 ≤ tubeOverlap δ v x a y :=
  Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ ha i) y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_tubeOverlap {n m : ℕ} (δ : ℝ) (v x : Fin m → Space n)
    (a : Fin m → ℝ) (s : ℝ≥0∞) : MemLp (tubeOverlap δ v x a) s volume := by
  apply memLp_finsetSum
  intro i _
  exact memLp_indicator_const s (measurableSet_tube _ _ _).nullMeasurableSet (a i)
    (Or.inr (volume_tube_lt_top _ _ _).ne)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_sqrt_norm {a L : ℝ} (_ha : 0 ≤ a) (hL : 0 < L) :
    ‖((2 / L * Real.sqrt a : ℝ) : ℂ)‖ = 2 / L * Real.sqrt a := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_sqrt_rpow {a L q : ℝ} (ha : 0 ≤ a) (hL : 0 < L) :
    ‖((2 / L * Real.sqrt a : ℝ) : ℂ)‖ ^ q = (2 / L) ^ q * a ^ (q / 2) := by
  rw [scaled_sqrt_norm ha hL, Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)]
  congr 1
  calc
    Real.sqrt a ^ q = Real.sqrt a ^ ((2 : ℝ) * (q / 2)) := by congr 1; ring
    _ = (Real.sqrt a ^ (2 : ℕ)) ^ (q / 2) := by
      simpa using Real.rpow_natCast_mul (Real.sqrt_nonneg a) 2 (q / 2)
    _ = a ^ (q / 2) := by rw [Real.sq_sqrt ha]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tubeOverlap_le_scaled_packetTubeOverlap {n m : ℕ} (δ : ℝ)
    (v x : Fin m → Space n) (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i)
    {L : ℝ} (hL : 0 < L) (hlower : ∀ i, L ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)))
    (y : Space n) :
    tubeOverlap δ v x a y ≤ packetTubeOverlap δ v x
      (fun i ↦ ((2 / L * Real.sqrt (a i) : ℝ) : ℂ)) y := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hy : y ∈ OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) (x i)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, scaled_sqrt_norm (ha i) hL]
    have hroot : Real.sqrt (a i) ≤
        2 / L * Real.sqrt (a i) * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) / 2 := by
      calc
        Real.sqrt (a i) = (2 / L * Real.sqrt (a i)) * L / 2 := by field_simp [hL.ne']
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hlower i) (by positivity)) (by norm_num)
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rwa [Real.sq_sqrt (ha i)] at hs
  · simp only [Set.indicator_of_notMem hy, le_refl]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tubeOverlap_bound_of_packet_bound {n m : ℕ} (δ : ℝ)
    (v x : Fin m → Space n) {q C L U : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (hL : 0 < L)
    (hU : 0 ≤ U)
    (hlower : ∀ i, L ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)))
    (hupper : ∀ i, (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) ≤ U)
    (hpacket : ∀ c : Fin m → ℂ,
      Integrable (fun y ↦ packetTubeOverlap δ v x c y ^ (q / 2)) volume ∧
      (∫ y, packetTubeOverlap δ v x c y ^ (q / 2)) ≤
        (δ ^ 2) ^ n * (C ^ q * ∑ i, ‖c i‖ ^ q *
          (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))))
    (a : Fin m → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∫ y, tubeOverlap δ v x a y ^ (q / 2)) ^ (1 / (q / 2)) ≤
      ((δ ^ 2) ^ n * C ^ q * U * (2 / L) ^ q) ^ (1 / (q / 2)) *
        (∑ i, a i ^ (q / 2)) ^ (1 / (q / 2)) := by
  let c : Fin m → ℂ := fun i ↦ ((2 / L * Real.sqrt (a i) : ℝ) : ℂ)
  have hs : 0 < q / 2 := by linarith
  have hψ := memLp_tubeOverlap δ v x a (ENNReal.ofReal (q / 2))
  have hint : Integrable (fun y ↦ tubeOverlap δ v x a y ^ (q / 2)) volume := by
    have hi := hψ.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hs.le,
      Real.norm_of_nonneg (tubeOverlap_nonneg δ v x a ha _)] using hi
  obtain ⟨hpacketInt, hpacketBound⟩ := hpacket c
  have hinput : (∑ i, ‖c i‖ ^ q * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) ≤
      ((2 / L) ^ q * U) * ∑ i, a i ^ (q / 2) := by
    simp only [c, scaled_sqrt_rpow (ha _) hL]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hai := ha i
    calc
      (2 / L) ^ q * a i ^ (q / 2) * (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) ≤
          (2 / L) ^ q * a i ^ (q / 2) * U :=
        mul_le_mul_of_nonneg_left (hupper i) (by positivity)
      _ = _ := by ring
  have hpow : (∫ y, tubeOverlap δ v x a y ^ (q / 2)) ≤
      ((δ ^ 2) ^ n * C ^ q * U * (2 / L) ^ q) * ∑ i, a i ^ (q / 2) := by
    calc
      (∫ y, tubeOverlap δ v x a y ^ (q / 2)) ≤
          ∫ y, packetTubeOverlap δ v x c y ^ (q / 2) :=
        integral_mono hint hpacketInt (fun y ↦ Real.rpow_le_rpow
          (tubeOverlap_nonneg δ v x a ha y)
          (tubeOverlap_le_scaled_packetTubeOverlap δ v x a ha hL hlower y) hs.le)
      _ ≤ (δ ^ 2) ^ n * (C ^ q * ∑ i, ‖c i‖ ^ q *
          (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) := hpacketBound
      _ ≤ (δ ^ 2) ^ n * (C ^ q * (((2 / L) ^ q * U) * ∑ i, a i ^ (q / 2))) := by
        gcongr
      _ = _ := by ring
  have hresult := Real.rpow_le_rpow
    (integral_nonneg fun y ↦ Real.rpow_nonneg (tubeOverlap_nonneg δ v x a ha y) _) hpow
    (le_of_lt (one_div_pos.mpr hs))
  rwa [Real.mul_rpow (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _)] at hresult

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem double_dual_gt_critical {n : ℕ} (hn : 2 ≤ n) {p q : ℝ}
    (hpq : p.HolderConjugate q) (hpn : p < n) : OAI.Analysis.Fourier.LocalSmoothing.criticalExponent n < 2 * q := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold OAI.Analysis.Fourier.LocalSmoothing.criticalExponent
  rw [div_lt_iff₀ (by linarith : 0 < (n : ℝ) - 1)]
  have h := mul_lt_mul_of_pos_right hpn hpq.symm.sub_one_pos
  have heq := hpq.mul_eq_add
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_finite_tube_integrals_with_cap_bounds
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hpn : p < n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ →
      ∀ (v x : Fin m → Space n), (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      ∀ L U : ℝ, 0 < L → 0 ≤ U →
      (∀ i, L ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i))) →
      (∀ i, (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ (v i)) ≤ U) →
      ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      (∑ i, (∫ y in OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) (x i), ‖f y‖) ^ p) ^ (1 / p) ≤
        ((δ ^ 2) ^ n * C ^ (2 * q) * U * (2 / L) ^ (2 * q)) ^ (1 / q) *
          (∫ y, ‖f y‖ ^ p) ^ (1 / p) := by
  obtain ⟨C, hC, hbound⟩ := restriction_implies_diagonal_packet_bound hR n hn
    (double_dual_gt_critical hn hpq hpn)
  refine ⟨C, hC, ?_⟩
  intro m δ hδ v x hv hsep L U hL hU hlower hupper f hf
  apply finite_set_integrals_of_overlap (μ := (volume : Measure (Space n))) hpq (by positivity)
    (fun i ↦ OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) (x i))
    (fun i ↦ measurableSet_tube _ _ _) (fun i ↦ volume_tube_lt_top _ _ _) ?_ hf
  intro a ha
  refine ⟨memLp_tubeOverlap δ v x a (ENNReal.ofReal q), ?_⟩
  have hhalf : 2 * q / 2 = q := by ring
  have h := tubeOverlap_bound_of_packet_bound δ v x (mul_pos (by norm_num) hpq.symm.pos)
    hC.le hL hU hlower hupper (fun c ↦ hbound m δ hδ v x c hv hsep) a ha
  simpa only [hhalf, tubeOverlap] using h

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0156

noncomputable section WrapFile0157
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cap_coefficient_scale {δ C L U q a b : ℝ}
    (hδ : 0 < δ) (hC : 0 ≤ C) (hL : 0 < L) (hU : 0 ≤ U) (hq : 0 < q) :
    (δ ^ a * C ^ (2 * q) * (U * δ ^ b) * (2 / (L * δ ^ b)) ^ (2 * q)) ^ (1 / q) =
      (C ^ (2 * q) * U * (2 / L) ^ (2 * q)) ^ (1 / q) *
        δ ^ ((a + b) / q - 2 * b) := by
  have hdiv : 2 / (L * δ ^ b) = (2 / L) / δ ^ b := by ring
  have hinner : δ ^ a * C ^ (2 * q) * (U * δ ^ b) * (2 / (L * δ ^ b)) ^ (2 * q) =
      (C ^ (2 * q) * U * (2 / L) ^ (2 * q)) * δ ^ (a + b - b * (2 * q)) := by
    rw [hdiv, Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le]
    rw [Real.rpow_sub hδ, Real.rpow_add hδ]
    ring
  rw [hinner, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le]
  congr 2
  field_simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_finite_tube_integrals
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hpn : p < n) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ (v x : Fin m → Space n), (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      (∑ i, (∫ y in OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) (x i), ‖f y‖) ^ p) ^ (1 / p) ≤
        A * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 2 * (n - 1 : ℕ)) *
          (∫ y, ‖f y‖ ^ p) ^ (1 / p) := by
  obtain ⟨C, hC, hbound⟩ := restriction_implies_finite_tube_integrals_with_cap_bounds hR n hn hpq hpn
  obtain ⟨L, U, hL, hU, hcap⟩ := OAI.Analysis.Fourier.Restriction.packetCap_real_comparable (n := n) (by omega)
  refine ⟨(C ^ (2 * q) * U * (2 / L) ^ (2 * q)) ^ (1 / q), by positivity, ?_⟩
  intro m δ hδ hδone v x hv hsep f hf
  have h := hbound m δ hδ v x hv hsep (L * δ ^ (n - 1)) (U * δ ^ (n - 1))
    (by positivity) (by positivity)
    (fun i ↦ (hcap δ (v i) hδ hδone (hv i)).1)
    (fun i ↦ (hcap δ (v i) hδ hδone (hv i)).2) f hf
  have hdim : (δ ^ 2) ^ n = δ ^ (2 * (n : ℝ)) := by
    rw [← pow_mul]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Real.rpow_natCast δ (2 * n)).symm
  have hd : δ ^ (n - 1) = δ ^ ((n - 1 : ℕ) : ℝ) := (Real.rpow_natCast δ (n - 1)).symm
  rw [hdim, hd, cap_coefficient_scale hδ hC.le hL hU.le hpq.symm.pos] at h
  exact h

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0157

noncomputable section WrapFile0144
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowerSemicontinuous_lintegral_family
    {P α : Type*} [TopologicalSpace P] [FirstCountableTopology P]
    [MeasurableSpace α] {μ : Measure α} (F : P → α → ℝ≥0∞)
    (hm : ∀ p, AEMeasurable (F p) μ) (hl : ∀ a, LowerSemicontinuous (fun p ↦ F p a)) :
    LowerSemicontinuous (fun p ↦ ∫⁻ a, F p a ∂μ) := by
  apply lowerSemicontinuous_iff_le_liminf.mpr
  intro p
  calc
    (∫⁻ a, F p a ∂μ) ≤ ∫⁻ a, liminf (fun p ↦ F p a) (𝓝 p) ∂μ :=
      lintegral_mono fun a ↦ (hl a).le_liminf p
    _ ≤ liminf (fun p ↦ ∫⁻ a, F p a ∂μ) (𝓝 p) := lintegral_liminf_le' hm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_tube_parameter_set {n : ℕ} (δ : ℝ) (y : Space n) :
    IsOpen {z : Space n × Space n | y ∈ OAI.OMeasureTheory.Kakeya.tube δ z.1 z.2} := by
  have heq : {z : Space n × Space n | y ∈ OAI.OMeasureTheory.Kakeya.tube δ z.1 z.2} =
      ⋃ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        {z : Space n × Space n | dist y (z.2 + t • z.1) < δ} := by
    ext z
    simp only [Set.mem_ofPred_eq, OAI.OMeasureTheory.Kakeya.tube, Set.mem_iUnion, Metric.mem_ball]
  rw [heq]
  apply isOpen_iUnion
  intro t
  apply isOpen_iUnion
  intro _
  exact isOpen_lt (by fun_prop) continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ) (v x : Space n) : ℝ≥0∞ :=
  ∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ v x, ‖f y‖ₑ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowerSemicontinuous_tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    LowerSemicontinuous (fun z : Space n × Space n ↦ tubeMass δ f z.1 z.2) := by
  let F : (Space n × Space n) → Space n → ℝ≥0∞ :=
    fun z y ↦ (OAI.OMeasureTheory.Kakeya.tube δ z.1 z.2).indicator (fun y ↦ ‖f y‖ₑ) y
  have hm (z : Space n × Space n) : AEMeasurable (F z) (volume : Measure (Space n)) :=
    hf.enorm.indicator (measurableSet_tube _ _ _)
  have hl (y : Space n) : LowerSemicontinuous (fun z ↦ F z y) := by
    change LowerSemicontinuous
      ({z : Space n × Space n | y ∈ OAI.OMeasureTheory.Kakeya.tube δ z.1 z.2}.indicator (fun _ ↦ ‖f y‖ₑ))
    exact (isOpen_tube_parameter_set δ y).lowerSemicontinuous_indicator bot_le
  have h := lowerSemicontinuous_lintegral_family F hm hl
  convert h using 1
  funext z
  exact (lintegral_indicator (measurableSet_tube _ _ _) _).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowerSemicontinuous_iSup_slices {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (F : P × X → ℝ≥0∞) (hF : LowerSemicontinuous F) :
    LowerSemicontinuous (fun p ↦ ⨆ x : X, F (p, x)) := by
  have hs (x : X) : LowerSemicontinuous (fun p : P ↦ F (p, x)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  exact lowerSemicontinuous_iSup hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowerSemicontinuous_sup_tubeMass {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    LowerSemicontinuous (fun v ↦ ⨆ x : Space n, tubeMass δ f v x) := by
  exact lowerSemicontinuous_iSup_slices (fun z : Space n × Space n ↦ tubeMass δ f z.1 z.2)
    (lowerSemicontinuous_tubeMass δ f hf)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowerSemicontinuous_volume_tube {n : ℕ} (δ : ℝ) :
    LowerSemicontinuous (fun v : Space n ↦ volume (OAI.OMeasureTheory.Kakeya.tube δ v 0)) := by
  have h := (lowerSemicontinuous_tubeMass δ (fun _ : Space n ↦ (1 : ℂ))
    aestronglyMeasurable_const).comp
      (show Continuous (fun v : Space n ↦ (v, (0 : Space n))) by fun_prop)
  simpa [Function.comp_def, tubeMass] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_kakeyaMaximal {n : ℕ} (δ : ℝ) (f : Space n → ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) :
    Measurable (OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f) := by
  have heq : OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f = fun v ↦
      (⨆ x : Space n, tubeMass δ f v x) / volume (OAI.OMeasureTheory.Kakeya.tube δ v 0) := by
    funext v
    change (⨆ x : Space n, tubeMass δ f v x / volume (OAI.OMeasureTheory.Kakeya.tube δ v x)) = _
    simp_rw [volume_tube_center_eq]
    exact (ENNReal.iSup_div _ _).symm
  rw [heq]
  exact (lowerSemicontinuous_sup_tubeMass δ f hf).measurable.div
    (lowerSemicontinuous_volume_tube δ).measurable

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0144

noncomputable section WrapFile0145
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem line_ball_times_subset_interval {n : ℕ} {δ : ℝ} {ω x y : Space n}
    (hω : ‖ω‖ = 1) :
    {t : ℝ | y ∈ Metric.ball (x + t • ω) δ} ⊆
      Set.Ioo (inner ℝ (y - x) ω - δ) (inner ℝ (y - x) ω + δ) := by
  intro t ht
  change y ∈ Metric.ball (x + t • ω) δ at ht
  have he : inner ℝ (y - (x + t • ω)) ω = inner ℝ (y - x) ω - t := by
    rw [show y - (x + t • ω) = (y - x) - t • ω by abel,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hω]
    ring
  have h := abs_real_inner_le_norm (y - (x + t • ω)) ω
  rw [he, hω, mul_one] at h
  have ha : |inner ℝ (y - x) ω - t| < δ := h.trans_lt (by
    simpa only [Metric.mem_ball, dist_eq_norm] using ht)
  obtain ⟨hleft, hright⟩ := abs_lt.mp ha
  exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem line_ball_occupancy {n : ℕ} {δ : ℝ} (_hδ : 0 < δ)
    {ω x : Space n} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (Space n)} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    volume E * volume (Metric.ball (0 : Space n) δ) ≤
      ENNReal.ofReal (2 * δ) * volume (A ∩ OAI.OMeasureTheory.Kakeya.tube δ ω x) := by
  let S : Set (ℝ × Space n) :=
    {z | z.1 ∈ E ∧ z.2 ∈ Metric.ball (x + z.1 • ω) δ}
  have hS : MeasurableSet S := by
    change MeasurableSet ((Prod.fst ⁻¹' E) ∩ {z : ℝ × Space n | dist z.2 (x + z.1 • ω) < δ})
    apply (hE.preimage measurable_fst).inter
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  let F : ℝ → Space n → ℝ≥0∞ := fun t y ↦ S.indicator (fun _ ↦ 1) (t, y)
  have hF : Measurable (Function.uncurry F) := measurable_const.indicator hS
  have hfirst (t : ℝ) : (∫⁻ y, F t y) =
      E.indicator (fun _ ↦ volume (Metric.ball (0 : Space n) δ)) t := by
    by_cases ht : t ∈ E
    · have heq : F t = (Metric.ball (x + t • ω) δ).indicator (fun _ ↦ 1) := by
        funext y
        simp [F, S, Set.indicator, ht]
      rw [heq, lintegral_indicator measurableSet_ball]
      simp [ht, Measure.addHaar_ball_center]
    · have heq : F t = 0 := by funext y; simp [F, S, Set.indicator, ht]
      simp [heq, ht]
  have hsecond (y : Space n) : (∫⁻ t, F t y) ≤
      (A ∩ OAI.OMeasureTheory.Kakeya.tube δ ω x).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y := by
    by_cases hy : y ∈ A ∩ OAI.OMeasureTheory.Kakeya.tube δ ω x
    · rw [Set.indicator_of_mem hy]
      calc
        (∫⁻ t, F t y) ≤ ∫⁻ t, (Set.Ioo (inner ℝ (y - x) ω - δ)
            (inner ℝ (y - x) ω + δ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
          apply lintegral_mono
          intro t
          by_cases ht : (t, y) ∈ S
          · have hi := line_ball_times_subset_interval hω ht.2
            simp [F, ht, hi]
          · simp [F, ht]
        _ = ENNReal.ofReal (2 * δ) := by
          rw [lintegral_indicator measurableSet_Ioo]
          simp only [lintegral_const, one_mul, Measure.restrict_apply_univ,
            Real.volume_Ioo]
          congr 1
          ring
    · have heq : (fun t ↦ F t y) = 0 := by
        funext t
        have ht : (t, y) ∉ S := by
          intro ht
          exact hy ⟨hthick t ht.1 ht.2, mem_tube_iff.mpr ⟨t, hEI ht.1, ht.2⟩⟩
        simp [F, ht]
      rw [heq, Set.indicator_of_notMem hy]
      change (∫⁻ t : ℝ, (0 : ℝ≥0∞)) ≤ 0
      simp
  calc
    volume E * volume (Metric.ball (0 : Space n) δ) = ∫⁻ t, ∫⁻ y, F t y := by
      simp_rw [hfirst]
      rw [lintegral_indicator hE]
      simp [mul_comm]
    _ = ∫⁻ y, ∫⁻ t, F t y := lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ y, (A ∩ OAI.OMeasureTheory.Kakeya.tube δ ω x).indicator (fun _ ↦ ENNReal.ofReal (2 * δ)) y :=
      lintegral_mono hsecond
    _ = _ := by rw [lintegral_indicator (hA.inter (measurableSet_tube _ _ _))]; simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lineOccupancyConstant (n : ℕ) : ℝ := 1 / 2 ^ (n + 2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lineOccupancyConstant_pos (n : ℕ) : 0 < lineOccupancyConstant n := by
  unfold lineOccupancyConstant
  positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_occupancy_average_le {e b t a d c : ℝ≥0∞}
    (ht : t ≠ 0) (ht' : t ≠ ∞) (hd : d ≠ 0) (hd' : d ≠ ∞)
    (hocc : e * b ≤ d * a) (hscale : d * c * t ≤ b) : c * e ≤ a / t := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl ht) (Or.inl ht')).mpr
  apply (ENNReal.mul_le_mul_iff_right hd hd').mp
  calc
    d * (c * e * t) = e * (d * c * t) := by ring
    _ ≤ e * b := mul_le_mul' le_rfl hscale
    _ ≤ d * a := hocc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lineOccupancyConstant_volume_bound {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1) {ω : Space n} (hω : ‖ω‖ = 1)
    (x : Space n) :
    ENNReal.ofReal (2 * δ) * ENNReal.ofReal (lineOccupancyConstant n) * volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) ≤
      volume (Metric.ball (0 : Space n) δ) := by
  have hvol : volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) ≤ ENNReal.ofReal
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) := by
    calc
      _ = ENNReal.ofReal (volume.real (OAI.OMeasureTheory.Kakeya.tube δ ω x)) :=
        (ENNReal.ofReal_toReal (volume_tube_lt_top _ _ _).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (volume_tube_real_upper hn hδ hδone hω x)
  have hpow : δ ^ n = δ ^ (n - 1) * δ := by
    simpa only [Nat.sub_add_cancel hn] using pow_succ δ (n - 1)
  have heq : (2 * δ) * lineOccupancyConstant n *
      ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) =
      δ ^ n * volume.real (Metric.ball (0 : Space n) 1) := by
    unfold lineOccupancyConstant
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ, hpow]
    field_simp
  calc
    _ ≤ ENNReal.ofReal (2 * δ) * ENNReal.ofReal (lineOccupancyConstant n) * ENNReal.ofReal
        ((2 ^ (n + 1) * volume.real (Metric.ball (0 : Space n) 1)) * δ ^ (n - 1)) := by gcongr
    _ = ENNReal.ofReal (δ ^ n * volume.real (Metric.ball (0 : Space n) 1)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * δ),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (lineOccupancyConstant_pos n).le), heq]
    _ = volume (Metric.ball (0 : Space n) δ) := by
      rw [Measure.addHaar_ball_of_pos volume _ hδ]
      simp only [Space, finrank_euclideanSpace_fin]
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact ENNReal.ofReal_toReal measure_ball_lt_top.ne

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeya_indicator_ge_line_measure {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδone : δ ≤ 1)
    {ω x : Space n} (hω : ‖ω‖ = 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hEI : E ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2))
    {A : Set (Space n)} (hA : MeasurableSet A)
    (hthick : ∀ t ∈ E, Metric.ball (x + t • ω) δ ⊆ A) :
    ENNReal.ofReal (lineOccupancyConstant n) * volume E ≤
      OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω := by
  have h := scaled_occupancy_average_le
    (volume_tube_pos hδ ω x).ne' (volume_tube_lt_top δ ω x).ne
    (by positivity : ENNReal.ofReal (2 * δ) ≠ 0) ENNReal.ofReal_ne_top
    (line_ball_occupancy hδ hω hE hEI hA hthick)
    (lineOccupancyConstant_volume_bound hn hδ hδone hω x)
  have hmass : (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
      volume (A ∩ OAI.OMeasureTheory.Kakeya.tube δ ω x) := by
    have heq : (fun y ↦ ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [heq, lintegral_indicator hA]
    simp [Measure.restrict_apply hA]
  calc
    _ ≤ volume (A ∩ OAI.OMeasureTheory.Kakeya.tube δ ω x) / volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) := h
    _ = (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) := by rw [hmass]
    _ ≤ _ := le_iSup (fun x : Space n ↦
      (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ ω x, ‖A.indicator (fun _ ↦ (1 : ℂ)) y‖ₑ) / volume (OAI.OMeasureTheory.Kakeya.tube δ ω x)) x

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0145

noncomputable section WrapFile0146
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dyadicRadius (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicRadius_pos (k : ℕ) : 0 < dyadicRadius k := by unfold dyadicRadius; positivity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadicRadius_le_one (k : ℕ) : dyadicRadius k ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dyadicIndices (r : ℕ → ℝ) (k : ℕ) : Set ℕ :=
  {j | dyadicRadius (k + 1) < r j ∧ r j ≤ dyadicRadius k}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dyadicCoverSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) : Set (Space n) :=
  ⋃ j ∈ dyadicIndices r k, Metric.ball (x j) (r j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dyadicExpandedSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) : Set (Space n) :=
  ⋃ j ∈ dyadicIndices r k, Metric.ball (x j) (3 * dyadicRadius k)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_dyadicCoverSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) :
    IsOpen (dyadicCoverSet x r k) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_dyadicExpandedSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) :
    IsOpen (dyadicExpandedSet x r k) := isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ball_subset_dyadicExpandedSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ)
    (k : ℕ) {y : Space n} (hy : y ∈ dyadicCoverSet x r k) :
    Metric.ball y (dyadicRadius k) ⊆ dyadicExpandedSet x r k := by
  obtain ⟨j, hj, hy⟩ := Set.mem_iUnion₂.mp hy
  intro z hz
  apply Set.mem_iUnion₂.mpr
  refine ⟨j, hj, ?_⟩
  have hzy : dist z y < dyadicRadius k := hz
  have hyj : dist y (x j) < r j := hy
  have htriangle := dist_triangle z y (x j)
  have hrad := hj.2
  have hpos := dyadicRadius_pos k
  change dist z (x j) < 3 * dyadicRadius k
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ball_union_subset_dyadicCoverSet {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) : (⋃ j, Metric.ball (x j) (r j)) ⊆ ⋃ k, dyadicCoverSet x r k := by
  intro y hy
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
  have hjpos : 0 < r j := lt_of_le_of_lt dist_nonneg (show dist y (x j) < r j from hj)
  obtain ⟨k, hklo, hkhi⟩ := exists_nat_pow_near_of_lt_one hjpos (hr j)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨j, ⟨hklo, hkhi⟩, hj⟩⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def dyadicLineTimes {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ) (ω a : Space n) (k : ℕ) : Set ℝ :=
  Set.Icc (-(1 / 2)) (1 / 2) ∩ (fun t : ℝ ↦ a + t • ω) ⁻¹' dyadicCoverSet x r k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurableSet_dyadicLineTimes {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ)
    (ω a : Space n) (k : ℕ) : MeasurableSet (dyadicLineTimes x r ω a k) := by
  exact measurableSet_Icc.inter ((isOpen_dyadicCoverSet x r k).preimage
    (continuous_const.add (continuous_id.smul continuous_const))).measurableSet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unit_line_injective {n : ℕ} {ω a : Space n} (hω : ‖ω‖ = 1) :
    Function.Injective (fun t : ℝ ↦ a + t • ω) := by
  intro t u h
  have heq : t • ω = u • ω := add_left_cancel h
  have hz : ‖(t - u) • ω‖ = 0 := by rw [sub_smul, heq, sub_self, norm_zero]
  rw [norm_smul, hω, mul_one, Real.norm_eq_abs, abs_eq_zero] at hz
  exact sub_eq_zero.mp hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem one_le_sum_dyadicLineTimes {n : ℕ} (x : ℕ → Space n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) {Z : Set (Space n)} (hZ : Z.Countable) {ω a : Space n}
    (hω : ‖ω‖ = 1) (hcover : OAI.OMeasureTheory.Kakeya.unitSegment ω a ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) :
    (1 : ℝ≥0∞) ≤ ∑' k, volume (dyadicLineTimes x r ω a k) := by
  let P : Set ℝ := (fun t : ℝ ↦ a + t • ω) ⁻¹' Z
  have hP : volume P = 0 := (hZ.preimage (unit_line_injective hω)).measure_zero volume
  have hinc : Set.Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ P ∪ ⋃ k, dyadicLineTimes x r ω a k := by
    intro t ht
    have hseg : a + t • ω ∈ OAI.OMeasureTheory.Kakeya.unitSegment ω a := ⟨t, ht, rfl⟩
    rcases hcover hseg with hz | hb
    · exact Or.inl hz
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ball_union_subset_dyadicCoverSet x r hr hb)
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, ht, hk⟩)
  calc
    (1 : ℝ≥0∞) = volume (Set.Icc (-(1 / 2) : ℝ) (1 / 2)) := by rw [Real.volume_Icc]; norm_num
    _ ≤ volume (P ∪ ⋃ k, dyadicLineTimes x r ω a k) := measure_mono hinc
    _ ≤ volume P + volume (⋃ k, dyadicLineTimes x r ω a k) := measure_union_le _ _
    _ ≤ volume P + ∑' k, volume (dyadicLineTimes x r ω a k) := add_le_add le_rfl (measure_iUnion_le _)
    _ = ∑' k, volume (dyadicLineTimes x r ω a k) := by rw [hP, zero_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_occupancy_sum_lower {n : ℕ} (hn : 1 ≤ n) (x : ℕ → Space n) (r : ℕ → ℝ)
    (hr : ∀ j, r j ≤ 1) {Z : Set (Space n)} (hZ : Z.Countable) {F : Set (Space n)}
    (hF : OAI.OMeasureTheory.Kakeya.IsKakeyaSet F) (hcover : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j))
    {ω : Space n} (hω : ‖ω‖ = 1) :
    ENNReal.ofReal (lineOccupancyConstant n) ≤ ∑' k,
      OAI.OMeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k) ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω := by
  obtain ⟨a, ha⟩ := hF ω hω
  have hsum := one_le_sum_dyadicLineTimes x r hr hZ hω (ha.trans hcover)
  calc
    ENNReal.ofReal (lineOccupancyConstant n) = ENNReal.ofReal (lineOccupancyConstant n) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (lineOccupancyConstant n) * ∑' k, volume (dyadicLineTimes x r ω a k) := mul_le_mul' le_rfl hsum
    _ = ∑' k, ENNReal.ofReal (lineOccupancyConstant n) * volume (dyadicLineTimes x r ω a k) := (ENNReal.tsum_mul_left).symm
    _ ≤ ∑' k, OAI.OMeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k) ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω := by
      apply ENNReal.tsum_le_tsum
      intro k
      apply kakeya_indicator_ge_line_measure hn (dyadicRadius_pos k) (dyadicRadius_le_one k) hω
        (measurableSet_dyadicLineTimes x r ω a k) (fun _ h ↦ h.1)
        (isOpen_dyadicExpandedSet x r k).measurableSet
      intro t ht
      exact ball_subset_dyadicExpandedSet x r k ht.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_occupancy_integral_lower {n : ℕ} (hn : 1 ≤ n) (x : ℕ → Space n)
    (r : ℕ → ℝ) (hr : ∀ j, r j ≤ 1) {Z : Set (Space n)} (hZ : Z.Countable)
    {F : Set (Space n)} (hF : OAI.OMeasureTheory.Kakeya.IsKakeyaSet F)
    (hcover : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) :
    ENNReal.ofReal (lineOccupancyConstant n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤
      ∑' k, ∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
        ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
  have hm (k : ℕ) : Measurable (OAI.OMeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
      ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ)))) :=
    measurable_kakeyaMaximal _ _ ((measurable_const.indicator
      (isOpen_dyadicExpandedSet x r k).measurableSet).aestronglyMeasurable)
  calc
    _ = ∫⁻ _ : Space n, ENNReal.ofReal (lineOccupancyConstant n) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n :=
      (lintegral_const _).symm
    _ ≤ ∫⁻ ω, ∑' k, OAI.OMeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
        ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono_ae
      filter_upwards [ae_sphereMeasure_norm n] with ω hω
      exact dyadic_occupancy_sum_lower hn x r hr hZ hF hcover hω
    _ = _ := lintegral_tsum (fun k ↦ (hm k).aemeasurable)

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0146

noncomputable section WrapFile0158
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ennreal_rpow_iSup {ι : Type*} (f : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, f i) ^ p = ⨆ i, f i ^ p :=
  (ENNReal.orderIsoRpow p hp).map_iSup f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_power_sup_le {m : ℕ} {X : Type*} [Nonempty X]
    (F : Fin m → X → ℝ≥0∞) {p : ℝ} (hp : 0 < p) {B : ℝ≥0∞}
    (h : ∀ x : Fin m → X, ∑ i, F i (x i) ^ p ≤ B) :
    ∑ i, (⨆ x, F i x) ^ p ≤ B := by
  simp_rw [ennreal_rpow_iSup _ hp]
  rw [finsetSum_iSup_independent]
  exact iSup_le h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_finite_moment_le {m : ℕ} (I : Fin m → ℝ)
    (J : Fin m → ℝ≥0∞) {p k B : ℝ} (hp : 0 < p) (hk : 0 < k)
    (hB : 0 ≤ B) (hI : ∀ i, 0 ≤ I i)
    (hJ : ∀ i, J i ≤ ENNReal.ofReal (I i / k))
    (hbound : (∑ i, I i ^ p) ^ (1 / p) ≤ B) :
    ∑ i, J i ^ p ≤ ENNReal.ofReal ((B / k) ^ p) := by
  have hsum : 0 ≤ ∑ i, I i ^ p := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hI i) _
  have hs : ∑ i, I i ^ p ≤ B ^ p := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hsum _) hbound hp.le
    simpa only [← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one] using h
  calc
    ∑ i, J i ^ p ≤ ∑ i, ENNReal.ofReal ((I i / k) ^ p) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hI i) hk.le) hp.le]
      exact ENNReal.rpow_le_rpow (hJ i) hp.le
    _ = ENNReal.ofReal ((∑ i, I i ^ p) / k ^ p) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        Real.rpow_nonneg (div_nonneg (hI i) hk.le) _)]
      congr 1
      simp_rw [Real.div_rpow (hI _) hk.le]
      rw [Finset.sum_div]
    _ ≤ ENNReal.ofReal (B ^ p / k ^ p) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hs (Real.rpow_nonneg hk.le _))
    _ = ENNReal.ofReal ((B / k) ^ p) := by rw [Real.div_rpow hB hk.le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_kakeya_moment_of_integral_bound {n m : ℕ} {δ p k B : ℝ}
    (hp : 1 ≤ p) (hk : 0 < k) (hB : 0 ≤ B) (v : Fin m → Space n)
    (f : Space n → ℂ) (hf : MemLp f (ENNReal.ofReal p) volume)
    (hvol : ∀ i x, ENNReal.ofReal k ≤ volume (OAI.OMeasureTheory.Kakeya.tube δ (v i) x))
    (hbound : ∀ x : Fin m → Space n,
      (∑ i, (∫ y in OAI.OMeasureTheory.Kakeya.tube δ (v i) (x i), ‖f y‖) ^ p) ^ (1 / p) ≤ B) :
    ∑ i, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f (v i) ^ p ≤ ENNReal.ofReal ((B / k) ^ p) := by
  apply finite_power_sup_le (fun i x ↦ tubeMass δ f (v i) x / volume (OAI.OMeasureTheory.Kakeya.tube δ (v i) x))
    (by linarith : 0 < p)
  intro x
  apply normalized_finite_moment_le
    (fun i ↦ ∫ y in OAI.OMeasureTheory.Kakeya.tube δ (v i) (x i), ‖f y‖)
    (fun i ↦ tubeMass δ f (v i) (x i) / volume (OAI.OMeasureTheory.Kakeya.tube δ (v i) (x i)))
    (by linarith) hk hB (fun i ↦ integral_nonneg fun y ↦ norm_nonneg (f y))
    _ (hbound x)
  intro i
  have hfin : IsFiniteMeasure (volume.restrict (OAI.OMeasureTheory.Kakeya.tube δ (v i) (x i))) :=
    ⟨by simpa using volume_tube_lt_top δ (v i) (x i)⟩
  have hi : IntegrableOn f (OAI.OMeasureTheory.Kakeya.tube δ (v i) (x i)) volume :=
    (hf.mono_measure Measure.restrict_le_self).integrable (ENNReal.one_le_ofReal.mpr hp)
  have heq : tubeMass δ f (v i) (x i) =
      ENNReal.ofReal (∫ y in OAI.OMeasureTheory.Kakeya.tube δ (v i) (x i), ‖f y‖) :=
    (ofReal_integral_norm_eq_lintegral_enorm hi).symm
  rw [heq, ENNReal.ofReal_div_of_pos hk]
  exact ENNReal.div_le_div_left (hvol i (x i)) _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_discrete_kakeya
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hpn : p < n) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ v : Fin m → Space n, (∀ i, ‖v i‖ = 1) →
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) →
      ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      ∑ i, OAI.OMeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i) ^ p ≤
        ENNReal.ofReal ((D * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q -
          3 * (n - 1 : ℕ)) * (∫ y, ‖f y‖ ^ p) ^ (1 / p)) ^ p) := by
  obtain ⟨A, hA, hraw⟩ := restriction_implies_finite_tube_integrals hR n hn hpq hpn
  obtain ⟨c, hc, hvolume⟩ := exists_volume_tube_real_lower (n := n) (by omega)
  refine ⟨A / c, div_pos hA hc, ?_⟩
  intro m δ hδ hδone v hv hsep f hf
  have hvol (i : Fin m) (x : Space n) :
      ENNReal.ofReal (c * δ ^ (n - 1)) ≤ volume (OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) x) := by
    calc
      _ ≤ ENNReal.ofReal (volume.real (OAI.OMeasureTheory.Kakeya.tube δ (v i) x)) :=
        ENNReal.ofReal_le_ofReal (hvolume δ (v i) x hδ hδone (hv i))
      _ = volume (OAI.OMeasureTheory.Kakeya.tube δ (v i) x) :=
        ENNReal.ofReal_toReal (volume_tube_lt_top δ (v i) x).ne
      _ ≤ volume (OAI.OMeasureTheory.Kakeya.tube (2 * δ) (v i) x) :=
        measure_mono (tube_mono (by linarith) (v i) x)
  have h := finite_kakeya_moment_of_integral_bound hpq.lt.le
    (by positivity : 0 < c * δ ^ (n - 1))
    (by positivity : 0 ≤ A * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q -
      2 * (n - 1 : ℕ)) * (∫ y, ‖f y‖ ^ p) ^ (1 / p))
    v f hf hvol (fun x ↦ hraw m δ hδ hδone v x hv hsep f hf)
  have heq : (A * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 2 * (n - 1 : ℕ)) *
      (∫ y, ‖f y‖ ^ p) ^ (1 / p)) / (c * δ ^ (n - 1)) =
      (A / c) * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) *
        (∫ y, ‖f y‖ ^ p) ^ (1 / p) := by
    have he : (2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ) =
        ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 2 * (n - 1 : ℕ)) - (n - 1 : ℕ) := by ring
    rw [he]
    conv_rhs => rw [Real.rpow_sub hδ, Real.rpow_natCast]
    ring
  simpa only [heq] using h

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0158

noncomputable section WrapFile0151
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal NNReal Pointwise

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_finite_separated_net {E : Type*} [MetricSpace E]
    {A : Set E} (hA : IsCompact A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (v : Fin m → E), (∀ i, v i ∈ A) ∧
      (∀ i j, i ≠ j → δ < dist (v i) (v j)) ∧
      ∀ y ∈ A, ∃ i, dist y (v i) ≤ δ := by
  let ε : ℝ≥0 := ⟨δ, hδ.le⟩
  have hε : ε ≠ 0 := fun h ↦ hδ.ne' (congrArg (fun a : ℝ≥0 ↦ (a : ℝ)) h)
  obtain ⟨N, _, hNfin, hNcover⟩ :=
    Metric.exists_finite_isCover_of_isCompact (ε := ε / 2) (by positivity) hA
  have hpack : Metric.packingNumber ε A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hNfin)
    simp only [Metric.packingNumber, iSup_le_iff]
    intro D hD_sub hD_sep
    let f : D → N := fun x ↦ ⟨(hNcover (hD_sub x.2)).choose, (hNcover (hD_sub x.2)).choose_spec.1⟩
    have hf' (x : D) : edist x.1 (f x) ≤ ↑(ε / 2) := (hNcover (hD_sub x.2)).choose_spec.2
    simp only [← Set.toENat_cardinalMk]
    gcongr
    refine Cardinal.mk_le_of_injective (f := f) fun x y hxy ↦ Subtype.ext ?_
    apply Set.Pairwise.eq hD_sep x.2 y.2
    simp only [not_lt]
    calc edist (x : E) y ≤ edist (x : E) (f x) + edist (f x : E) y := edist_triangle ..
      _ ≤ ↑(ε / 2) + ↑(ε / 2) := (add_le_add (hf' x) (by simpa [edist_comm, hxy] using hf' y))
      _ = ε := by rw [← ENNReal.coe_add, add_halves]
  let C := Metric.maximalSeparatedSet ε A
  have hCfin : C.Finite := Set.encard_ne_top_iff.mp (by
    change (Metric.maximalSeparatedSet ε A).encard ≠ ⊤
    rw [Metric.encard_maximalSeparatedSet hpack]
    exact hpack)
  let : Fintype C := hCfin.fintype
  let e := (Fintype.equivFin C).symm
  refine ⟨Fintype.card C, fun i ↦ (e i).val, ?_, ?_, ?_⟩
  · intro i
    exact Metric.maximalSeparatedSet_subset (e i).property
  · intro i j hij
    have hne : (e i).val ≠ (e j).val := fun h ↦ hij (e.injective (Subtype.ext h))
    have h := Metric.isSeparated_maximalSeparatedSet (e i).property (e j).property hne
    rw [← ENNReal.ofReal_coe_nnreal, edist_dist] at h
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ.le).mp h
  · intro y hy
    obtain ⟨z, hz, hdist⟩ := Metric.isCover_maximalSeparatedSet hpack hy
    refine ⟨e.symm ⟨z, hz⟩, ?_⟩
    change edist y z ≤ (ε : ℝ≥0∞) at hdist
    rw [← ENNReal.ofReal_coe_nnreal, edist_dist] at hdist
    simpa using (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hdist

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unit_sphere_finite_separated_net {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (v : Fin m → Space n), (∀ i, ‖v i‖ = 1) ∧
      (∀ i j, i ≠ j → δ ≤ dist (v i) (v j)) ∧
      ∀ y : Space n, ‖y‖ = 1 → ∃ i, dist y (v i) ≤ δ := by
  obtain ⟨m, v, hv, hsep, hcover⟩ :=
    compact_finite_separated_net (isCompact_sphere (0 : Space n) 1) hδ
  refine ⟨m, v, ?_, fun i j hij ↦ (hsep i j hij).le, ?_⟩
  · intro i
    simpa using hv i
  · intro y hy
    exact hcover y (by simpa using hy)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tube_four_mul_subset_smul {n : ℕ} {δ : ℝ} (v : Space n) :
    OAI.OMeasureTheory.Kakeya.tube (4 * δ) v 0 ⊆ (4 : ℝ) • OAI.OMeasureTheory.Kakeya.tube δ v 0 := by
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_tube_iff.mp hy
  refine Set.mem_smul_set.mpr ⟨(1 / 4 : ℝ) • y, ?_, by simp [smul_smul]⟩
  apply mem_tube_iff.mpr
  refine ⟨t / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  have heq : (1 / 4 : ℝ) • y - ((0 : Space n) + (t / 4) • v) =
      (1 / 4 : ℝ) • (y - ((0 : Space n) + t • v)) := by
    simp [smul_sub, smul_smul, div_eq_mul_inv, mul_comm]
  rw [dist_eq_norm, heq, norm_smul]
  rw [dist_eq_norm] at hyt
  norm_num at *
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_four_mul_le {n : ℕ} (δ : ℝ) (v x : Space n) :
    volume (OAI.OMeasureTheory.Kakeya.tube (4 * δ) v x) ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * volume (OAI.OMeasureTheory.Kakeya.tube δ v x) := by
  rw [volume_tube_center_eq, volume_tube_center_eq δ]
  calc
    _ ≤ volume ((4 : ℝ) • OAI.OMeasureTheory.Kakeya.tube δ v 0) := measure_mono (tube_four_mul_subset_smul v)
    _ = _ := by simp [Measure.addHaar_smul, Space]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_tube_near_direction {n : ℕ} {δ : ℝ} {ω v : Space n}
    (hωv : dist ω v ≤ δ) (x : Space n) :
    volume (OAI.OMeasureTheory.Kakeya.tube (2 * δ) v x) ≤
      ENNReal.ofReal ((4 : ℝ) ^ n) * volume (OAI.OMeasureTheory.Kakeya.tube δ ω x) := by
  have hi : OAI.OMeasureTheory.Kakeya.tube (δ / 2) v x ⊆ OAI.OMeasureTheory.Kakeya.tube δ ω x := by
    have h := tube_direction_inclusion (δ := δ / 2) (ω := v) (v := ω) (x := x)
      (by simpa only [dist_comm] using hωv)
    simpa only [add_halves] using h
  calc
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * volume (OAI.OMeasureTheory.Kakeya.tube (δ / 2) v x) := by
      have heq : 4 * (δ / 2) = 2 * δ := by ring
      simpa only [heq] using volume_tube_four_mul_le (δ / 2) v x
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ennreal_div_le_mul_div {a b A B c : ℝ≥0∞}
    (hA : A ≠ 0) (hA' : A ≠ ∞) (hB : B ≠ 0) (hB' : B ≠ ∞)
    (hab : a ≤ b) (hvol : B ≤ c * A) : a / A ≤ c * (b / B) := by
  apply (ENNReal.div_le_iff hA hA').mpr
  calc
    a ≤ b := hab
    _ = (b / B) * B := (ENNReal.div_mul_cancel hB hB').symm
    _ ≤ (b / B) * (c * A) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeyaMaximal_near_direction {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (f : Space n → ℂ) {ω v : Space n} (hωv : dist ω v ≤ δ) :
    OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f ω ≤ ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.OMeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f v := by
  apply iSup_le
  intro x
  calc
    _ ≤ ENNReal.ofReal ((4 : ℝ) ^ n) *
        ((∫⁻ y in OAI.OMeasureTheory.Kakeya.tube (2 * δ) v x, ‖f y‖ₑ) / volume (OAI.OMeasureTheory.Kakeya.tube (2 * δ) v x)) := by
      apply ennreal_div_le_mul_div
        (volume_tube_pos hδ ω x).ne' (volume_tube_lt_top δ ω x).ne
        (volume_tube_pos (by linarith) v x).ne' (volume_tube_lt_top (2 * δ) v x).ne
      · exact lintegral_mono_set (tube_direction_inclusion_double hδ.le hωv)
      · exact volume_tube_near_direction hωv x
    _ ≤ _ := mul_le_mul' le_rfl (le_iSup
      (fun x : Space n ↦ (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube (2 * δ) v x, ‖f y‖ₑ) /
        volume (OAI.OMeasureTheory.Kakeya.tube (2 * δ) v x)) x)

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0151

noncomputable section WrapFile0147
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ballCoverCost (s : ℝ) (r : ℕ → ℝ) : ℝ≥0∞ := ∑' j, ENNReal.ofReal (r j) ^ s

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_ball_volume_scale {n : ℕ} {s δ r : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hr : δ / 2 < r) :
    (3 * δ) ^ n ≤ (3 ^ n * 2 ^ s * δ ^ ((n : ℝ) - s)) * r ^ s := by
  have hrpos : 0 < r := lt_trans (by positivity) hr
  have hsplit : δ ^ n = δ ^ ((n : ℝ) - s) * δ ^ s := by
    rw [← Real.rpow_add hδ, sub_add_cancel, Real.rpow_natCast]
  have hpow : δ ^ s ≤ (2 * r) ^ s :=
    Real.rpow_le_rpow hδ.le (by linarith) hs.le
  calc
    (3 * δ) ^ n = 3 ^ n * (δ ^ ((n : ℝ) - s) * δ ^ s) := by rw [mul_pow, hsplit]
    _ ≤ 3 ^ n * (δ ^ ((n : ℝ) - s) * (2 * r) ^ s) := by gcongr
    _ = (3 ^ n * 2 ^ s * δ ^ ((n : ℝ) - s)) * r ^ s := by
      rw [Real.mul_rpow (by norm_num) hrpos.le]
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem volume_dyadicExpandedSet_le {n : ℕ} {s : ℝ} (hs : 0 < s)
    (x : ℕ → Space n) (r : ℕ → ℝ) (k : ℕ) :
    volume (dyadicExpandedSet x r k) ≤
      (ENNReal.ofReal (3 ^ n * 2 ^ s * dyadicRadius k ^ ((n : ℝ) - s)) *
        volume (Metric.ball (0 : Space n) 1)) * ballCoverCost s r := by
  have hd := dyadicRadius_pos k
  let B : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * 2 ^ s * dyadicRadius k ^ ((n : ℝ) - s)) *
        volume (Metric.ball (0 : Space n) 1)
  have hterm (j : ℕ) : volume (⋃ _ : j ∈ dyadicIndices r k,
      Metric.ball (x j) (3 * dyadicRadius k)) ≤ B * ENNReal.ofReal (r j) ^ s := by
    by_cases hj : j ∈ dyadicIndices r k
    · have hjlo : dyadicRadius k / 2 < r j := by
        simpa only [dyadicRadius, pow_succ, mul_one_div] using hj.1
      have hjpos : 0 < r j := lt_trans (by exact div_pos (dyadicRadius_pos k) (by norm_num)) hjlo
      have hb : volume (Metric.ball (x j) (3 * dyadicRadius k)) ≤ B * ENNReal.ofReal (r j) ^ s := by
        rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < 3 * dyadicRadius k)]
        simp only [Space, finrank_euclideanSpace_fin]
        rw [ENNReal.ofReal_rpow_of_nonneg hjpos.le hs.le]
        calc
          _ ≤ ENNReal.ofReal ((3 ^ n * 2 ^ s * dyadicRadius k ^ ((n : ℝ) - s)) * r j ^ s) *
              volume (Metric.ball (0 : Space n) 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (dyadic_ball_volume_scale hs (dyadicRadius_pos k) hjlo)) le_rfl
          _ = _ := by
            rw [ENNReal.ofReal_mul (by positivity)]
            dsimp only [B]
            ring
      simpa [hj] using hb
    · simp [hj]
  calc
    volume (dyadicExpandedSet x r k) ≤ ∑' j, volume (⋃ _ : j ∈ dyadicIndices r k,
        Metric.ball (x j) (3 * dyadicRadius k)) := measure_iUnion_le _
    _ ≤ ∑' j, B * ENNReal.ofReal (r j) ^ s := ENNReal.tsum_le_tsum hterm
    _ = B * ballCoverCost s r := ENNReal.tsum_mul_left

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0147

noncomputable section WrapFile0160
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_average_enorm_rpow_le
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) (hμ : μ Set.univ ≠ 0) (hμ' : μ Set.univ ≠ ∞)
    {r : ℝ} (hr : 1 ≤ r) :
    ((∫⁻ x, ‖f x‖ₑ ∂μ) / μ Set.univ) ^ r ≤
      (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) / μ Set.univ := by
  let ν : Measure α := (μ Set.univ)⁻¹ • μ
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ hμ']⟩
  have hm : AEStronglyMeasurable f ν := hf.smul_measure _
  have hrpos : 0 < r := by linarith
  have h := eLpNorm_le_eLpNorm_of_exponent_le (f := f) (μ := ν)
    (ENNReal.one_le_ofReal.mpr hr)
  rw [eLpNorm_one_eq_lintegral_enorm hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hrpos.le] at h
  have hp := ENNReal.rpow_le_rpow h hrpos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hrpos.ne', ENNReal.rpow_one] at hp
  simpa only [ν, lintegral_smul_measure, smul_eq_mul, div_eq_mul_inv, mul_comm] using hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def kakeyaPowerInput {n : ℕ} (r : ℝ) (f : Space n → ℂ) (x : Space n) : ℂ :=
  (‖f x‖ ^ r : ℝ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_kakeyaPowerInput {n : ℕ} (r : ℝ) (f : Space n → ℂ) (x : Space n) :
    ‖kakeyaPowerInput r f x‖ = ‖f x‖ ^ r := by
  simp [kakeyaPowerInput, Real.rpow_nonneg (norm_nonneg _)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem enorm_kakeyaPowerInput {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (f : Space n → ℂ) (x : Space n) :
    ‖kakeyaPowerInput r f x‖ₑ = ‖f x‖ₑ ^ r := by
  rw [← ofReal_norm, norm_kakeyaPowerInput, ← ofReal_norm,
    ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_kakeyaPowerInput {n : ℕ} {p r : ℝ} (hp : 0 < p) (hr : 0 < r)
    {f : Space n → ℂ} (hf : MemLp f (ENNReal.ofReal (p * r)) volume) :
    MemLp (kakeyaPowerInput r f) (ENNReal.ofReal p) volume := by
  have h : MemLp (fun x : Space n ↦ ((‖f x‖ ^ (ENNReal.ofReal r).toReal : ℝ) : ℂ))
      (ENNReal.ofReal (p * r) / ENNReal.ofReal r) (volume : Measure (Space n)) :=
    (hf.norm_rpow_div (ENNReal.ofReal r)).ofReal (K := ℂ)
  change MemLp (fun x : Space n ↦ ((‖f x‖ ^ r : ℝ) : ℂ)) (ENNReal.ofReal p)
    (volume : Measure (Space n))
  simpa only [ENNReal.toReal_ofReal hr.le,
    ENNReal.ofReal_mul hp.le, ENNReal.mul_div_cancel_right (by positivity : ENNReal.ofReal r ≠ 0)
      ENNReal.ofReal_ne_top] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeyaMaximal_rpow_le_powerInput {n : ℕ} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 1 ≤ r) {f : Space n → ℂ}
    (hf : AEStronglyMeasurable f (volume : Measure (Space n))) (ω : Space n) :
    OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ r ≤ OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ (kakeyaPowerInput r f) ω := by
  have hrpos : 0 < r := by linarith
  rw [OAI.OMeasureTheory.Kakeya.kakeyaMaximal, ennreal_rpow_iSup _ hrpos]
  apply iSup_le
  intro x
  have h := lintegral_average_enorm_rpow_le
    (hf.mono_measure Measure.restrict_le_self)
    (μ := volume.restrict (OAI.OMeasureTheory.Kakeya.tube δ ω x))
    (by simpa using (volume_tube_pos hδ ω x).ne')
    (by simpa using (volume_tube_lt_top δ ω x).ne) hr
  have heq : (fun y ↦ ‖f y‖ₑ ^ r) = fun y ↦ ‖kakeyaPowerInput r f y‖ₑ := by
    funext y
    exact (enorm_kakeyaPowerInput hrpos.le f y).symm
  rw [heq, Measure.restrict_apply_univ] at h
  exact h.trans (le_iSup (fun z : Space n ↦
    (∫⁻ y in OAI.OMeasureTheory.Kakeya.tube δ ω z, ‖kakeyaPowerInput r f y‖ₑ) / volume (OAI.OMeasureTheory.Kakeya.tube δ ω z)) x)

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0160

noncomputable section WrapFile0159
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetCap_real_upper_all_scales {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : ℝ, 0 < U ∧ ∀ (δ : ℝ) (v : Space n), 0 < δ → ‖v‖ = 1 →
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap δ v) ≤ U * δ ^ (n - 1) := by
  obtain ⟨L, C, hL, hC, hcap⟩ := OAI.Analysis.Fourier.Restriction.packetCap_real_comparable hn
  refine ⟨C + (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ, by positivity, ?_⟩
  intro δ v hδ hv
  by_cases hδone : δ ≤ 1
  · exact (hcap δ v hδ hδone hv).2.trans (by
      gcongr
      exact le_add_of_nonneg_right (measureReal_nonneg))
  · have hpow : 1 ≤ δ ^ (n - 1) := one_le_pow₀ (by linarith)
    calc
      _ ≤ (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ ≤ C + (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ := le_add_of_nonneg_left hC.le
      _ ≤ (C + (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real Set.univ) * δ ^ (n - 1) :=
        le_mul_of_one_le_right (by positivity) hpow

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lintegral_kakeya_le_net {n m : ℕ} {δ p : ℝ} (hδ : 0 < δ) (hp : 0 ≤ p)
    (f : Space n → ℂ) (v : Fin m → Space n)
    (hcover : ∀ ω : Space n, ‖ω‖ = 1 → ∃ i, dist ω (v i) ≤ δ) :
    (∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ∑ i, OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap (32 * δ) (v i)) *
        (ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.OMeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i)) ^ p := by
  let a : Fin m → ℝ≥0∞ := fun i ↦
    (ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.OMeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i)) ^ p
  let F : Fin m → Space n → ℝ≥0∞ := fun i ↦
    (packetCap (32 * δ) (v i)).indicator (fun _ ↦ a i)
  have hpt : ∀ᵐ ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ p ≤ ∑ i, F i ω := by
    filter_upwards [ae_sphereMeasure_norm n] with ω hω
    obtain ⟨i, hi⟩ := hcover ω hω
    have hmem : ω ∈ packetCap (32 * δ) (v i) := by
      refine ⟨hω, ?_⟩
      simpa only [mul_div_cancel_left₀ δ (by norm_num : (32 : ℝ) ≠ 0), ← dist_eq_norm] using hi
    calc
      _ ≤ a i := ENNReal.rpow_le_rpow (kakeyaMaximal_near_direction hδ f hi) hp
      _ = F i ω := by simp only [F, Set.indicator_of_mem hmem]
      _ ≤ ∑ j, F j ω := Finset.single_le_sum (f := fun j ↦ F j ω)
        (fun j _ ↦ bot_le) (Finset.mem_univ i)
  calc
    _ ≤ ∫⁻ ω, ∑ i, F i ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := lintegral_mono_ae hpt
    _ = ∑ i, OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap (32 * δ) (v i)) * a i := by
      rw [lintegral_finsetSum _ (fun i _ ↦ measurable_const.indicator (measurableSet_packetCap _ _))]
      apply Finset.sum_congr rfl
      intro i _
      simp [lintegral_indicator (measurableSet_packetCap _ _), mul_comm]
    _ = _ := rfl

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0159

noncomputable section WrapFile0148
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximal_indicator_L1_bound (hK : OAI.OMeasureTheory.Kakeya.KakeyaMaximalConjecture) {n : ℕ} (hn : 2 ≤ n)
    {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (Space n),
      MeasurableSet A → volume A ≠ ∞ →
      (∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ^ (1 - 1 / (n : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := hK n hn η hη
  refine ⟨C, hC, ?_⟩
  intro δ hδ hδone A hA hAfin
  have hf : MemLp (A.indicator (fun _ ↦ (1 : ℂ))) n (volume : Measure (Space n)) :=
    memLp_indicator_const _ hA.nullMeasurableSet _ (Or.inr hAfin)
  obtain ⟨hKm, hKn⟩ := hbound δ hδ hδone _ hf
  have hcmp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (show (1 : ℝ≥0∞) ≤ n by exact_mod_cast (show 1 ≤ n by omega)) hKm.aestronglyMeasurable
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hninf : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  have hfNorm : eLpNorm (A.indicator (fun _ ↦ (1 : ℂ))) n (volume : Measure (Space n)) =
      volume A ^ (1 / (n : ℝ)) := by
    rw [eLpNorm_indicator_const hA.nullMeasurableSet hn0 hninf]
    simp
  rw [hfNorm] at hKn
  have hnorm : eLpNorm (OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ)))) 1 (OAI.Analysis.Fourier.Restriction.sphereMeasure n) =
      ∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ (A.indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
    rw [eLpNorm_one_eq_lintegral_enorm hKm.aestronglyMeasurable]
    simp only [enorm_eq_self]
  rw [hnorm] at hcmp
  simp only [ENNReal.toReal_one, ENNReal.toReal_natCast, div_one] at hcmp
  exact hcmp.trans (mul_le_mul' hKn le_rfl)

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0148

noncomputable section WrapFile0161
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeya_subcritical_scale {n : ℕ} (hn : 1 ≤ n) {p q D U δ I : ℝ}
    (hpq : p.HolderConjugate q) (hD : 0 < D) (_hU : 0 < U) (hδ : 0 < δ) (hI : 0 ≤ I) :
    (U * (32 * δ) ^ (n - 1)) * ((4 : ℝ) ^ n) ^ p *
        ((D * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) *
          I ^ (1 / p)) ^ p) =
      (U * 32 ^ (n - 1) * ((4 : ℝ) ^ n) ^ p * D ^ p) * δ ^ (2 * p - 2 * n) * I := by
  have hpqdiv : p / q = p - 1 := by
    apply (div_eq_iff hpq.symm.pos.ne').mpr
    nlinarith [hpq.mul_eq_add]
  have hnat : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn]; norm_num
  have he : (n - 1 : ℕ) +
      ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) * p = 2 * p - 2 * n := by
    calc
      _ = (n - 1 : ℕ) + (2 * (n : ℝ) + (n - 1 : ℕ)) * (p / q) -
          3 * (n - 1 : ℕ) * p := by ring
      _ = _ := by rw [hpqdiv, hnat]; ring
  have hpower : ((D * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) *
          I ^ (1 / p)) ^ p) = D ^ p *
      δ ^ (((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) * p) * I := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hD.le (by positivity), ← Real.rpow_mul hδ.le,
      ← Real.rpow_mul hI, one_div_mul_cancel hpq.pos.ne', Real.rpow_one]
  have hδpowers : δ ^ (n - 1) *
      δ ^ (((2 * (n : ℝ) + (n - 1 : ℕ)) / q - 3 * (n - 1 : ℕ)) * p) =
      δ ^ (2 * p - 2 * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hδ, he]
  calc
    _ = (U * 32 ^ (n - 1) * ((4 : ℝ) ^ n) ^ p * D ^ p) *
        (δ ^ (n - 1) * δ ^ (((2 * (n : ℝ) + (n - 1 : ℕ)) / q -
          3 * (n - 1 : ℕ)) * p)) * I := by rw [hpower, mul_pow]; ring
    _ = _ := by rw [hδpowers]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_subcritical_kakeya_moment
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hpn : p < n) :
    ∃ J : ℝ, 0 < J ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
      (∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (J * δ ^ (2 * p - 2 * n) * ∫ y, ‖f y‖ ^ p) := by
  obtain ⟨D, hD, hdiscrete⟩ := restriction_implies_discrete_kakeya hR n hn hpq hpn
  obtain ⟨U, hU, hcap⟩ := packetCap_real_upper_all_scales (n := n) (by omega)
  refine ⟨U * 32 ^ (n - 1) * ((4 : ℝ) ^ n) ^ p * D ^ p, by positivity, ?_⟩
  intro δ hδ hδone f hf
  obtain ⟨m, v, hv, hsep, hcover⟩ := unit_sphere_finite_separated_net (n := n) hδ
  have hcapbound (i : Fin m) : OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap (32 * δ) (v i)) ≤
      ENNReal.ofReal (U * (32 * δ) ^ (n - 1)) := by
    calc
      _ = ENNReal.ofReal ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap (32 * δ) (v i))) :=
        (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hcap (32 * δ) (v i) (by positivity) (hv i))
  have hsum := hdiscrete m δ hδ hδone v hv hsep f hf
  have hI : 0 ≤ ∫ y, ‖f y‖ ^ p := integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ ≤ ∑ i, OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap (32 * δ) (v i)) *
        (ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.OMeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i)) ^ p :=
      lintegral_kakeya_le_net hδ hpq.pos.le f v hcover
    _ ≤ ∑ i, ENNReal.ofReal (U * (32 * δ) ^ (n - 1)) *
        (ENNReal.ofReal ((4 : ℝ) ^ n) * OAI.OMeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i)) ^ p := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul' (hcapbound i) le_rfl
    _ = (ENNReal.ofReal (U * (32 * δ) ^ (n - 1)) * ENNReal.ofReal ((4 : ℝ) ^ n) ^ p) *
        ∑ i, OAI.OMeasureTheory.Kakeya.kakeyaMaximal (2 * δ) f (v i) ^ p := by
      simp only [ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le, Finset.mul_sum, mul_assoc]
    _ ≤ (ENNReal.ofReal (U * (32 * δ) ^ (n - 1)) * ENNReal.ofReal ((4 : ℝ) ^ n) ^ p) *
        ENNReal.ofReal ((D * δ ^ ((2 * (n : ℝ) + (n - 1 : ℕ)) / q -
          3 * (n - 1 : ℕ)) * (∫ y, ‖f y‖ ^ p) ^ (1 / p)) ^ p) :=
      mul_le_mul' le_rfl hsum
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hpq.pos.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      exact kakeya_subcritical_scale (by omega) hpq hD hU hδ hI

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_critical_kakeya_moment
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) (n : ℕ) (hn : 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℝ, 0 < J ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ f : Space n → ℂ, MemLp f n volume →
      (∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ (n : ℝ) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (J * δ ^ (-ε * n) * ∫ y, ‖f y‖ ^ (n : ℝ)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let p : ℝ := max (((n : ℝ) + 1) / 2) ((n : ℝ) - ε * n / 2)
  have hp1 : 1 < p := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hp : 0 < p := by linarith
  have hpn : p < n := max_lt (by linarith) (by nlinarith)
  have hpexp : -ε * n ≤ 2 * p - 2 * n := by
    have h := le_max_right (((n : ℝ) + 1) / 2) ((n : ℝ) - ε * n / 2)
    change (n : ℝ) - ε * n / 2 ≤ p at h
    linarith
  obtain ⟨J, hJ, hbound⟩ := restriction_implies_subcritical_kakeya_moment hR n hn
    (Real.HolderConjugate.conjExponent hp1) hpn
  refine ⟨J, hJ, ?_⟩
  intro δ hδ hδone f hf
  have hr : 1 ≤ (n : ℝ) / p := (le_div_iff₀ hp).mpr (by linarith)
  have hrpos : 0 < (n : ℝ) / p := by positivity
  have hpr : p * ((n : ℝ) / p) = n := by field_simp
  have hrp : ((n : ℝ) / p) * p = n := div_mul_cancel₀ _ hp.ne'
  have hfin : MemLp f (ENNReal.ofReal (p * ((n : ℝ) / p))) volume := by
    simpa only [hpr, ENNReal.ofReal_natCast] using hf
  have hg := memLp_kakeyaPowerInput hp hrpos hfin
  have hmoment := hbound δ hδ hδone (kakeyaPowerInput ((n : ℝ) / p) f) hg
  have heq : (fun y ↦ ‖kakeyaPowerInput ((n : ℝ) / p) f y‖ ^ p) =
      fun y ↦ ‖f y‖ ^ (n : ℝ) := by
    funext y
    rw [norm_kakeyaPowerInput, ← Real.rpow_mul (norm_nonneg _), hrp]
  rw [heq] at hmoment
  calc
    _ ≤ ∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ (kakeyaPowerInput ((n : ℝ) / p) f) ω ^ p ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply lintegral_mono
      intro ω
      calc
        _ = (OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ ((n : ℝ) / p)) ^ p := by
          rw [← ENNReal.rpow_mul, hrp]
        _ ≤ _ := ENNReal.rpow_le_rpow
          (kakeyaMaximal_rpow_le_powerInput hδ hr hf.aestronglyMeasurable ω) hp.le
    _ ≤ ENNReal.ofReal (J * δ ^ (2 * p - 2 * n) * ∫ y, ‖f y‖ ^ (n : ℝ)) := hmoment
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _)
      apply mul_le_mul_of_nonneg_left _ hJ.le
      exact Real.rpow_le_rpow_of_exponent_ge hδ hδone hpexp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeya_moment_implies_norm_bound {n : ℕ} (hn : 1 ≤ n)
    {δ ε J : ℝ} (hδ : 0 < δ) (hJ : 0 < J)
    {f : Space n → ℂ} (hf : MemLp f n volume)
    (hmoment : (∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f ω ^ (n : ℝ) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (J * δ ^ (-ε * n) * ∫ y, ‖f y‖ ^ (n : ℝ))) :
    MemLp (OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ∧
      eLpNorm (OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
        ENNReal.ofReal (J ^ (1 / (n : ℝ)) * δ ^ (-ε)) * eLpNorm f n volume := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hnR.ne'
  have hI : 0 ≤ ∫ y, ‖f y‖ ^ (n : ℝ) :=
    integral_nonneg fun y ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hm : AEStronglyMeasurable (OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f) (OAI.Analysis.Fourier.Restriction.sphereMeasure n) :=
    (measurable_kakeyaMaximal δ f hf.aestronglyMeasurable).aestronglyMeasurable
  have hfnorm : ENNReal.ofReal ((∫ y, ‖f y‖ ^ (n : ℝ)) ^ (1 / (n : ℝ))) =
      eLpNorm f n volume := by
    rw [← ofReal_lpNorm hf, lpNorm_eq_integral_norm_rpow_toReal hn0 (by simp)
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_natCast, one_div]
  have hroot : (J * δ ^ (-ε * n) * ∫ y, ‖f y‖ ^ (n : ℝ)) ^ (1 / (n : ℝ)) =
      (J ^ (1 / (n : ℝ)) * δ ^ (-ε)) *
        (∫ y, ‖f y‖ ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
    have he : (-ε * n) * (1 / (n : ℝ)) = -ε := by field_simp
    rw [Real.mul_rpow (by positivity) hI, Real.mul_rpow hJ.le (by positivity),
      ← Real.rpow_mul hδ.le, he]
  have hnorm : eLpNorm (OAI.OMeasureTheory.Kakeya.kakeyaMaximal δ f) n (OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
      ENNReal.ofReal (J ^ (1 / (n : ℝ)) * δ ^ (-ε)) * eLpNorm f n volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hn0 (by simp) hm]
    simp only [ENNReal.toReal_natCast, enorm_eq_self]
    have h := ENNReal.rpow_le_rpow hmoment (by positivity : 0 ≤ 1 / (n : ℝ))
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hroot,
      ENNReal.ofReal_mul (by positivity), hfnorm] at h
    exact h
  refine ⟨?_, hnorm⟩
  exact hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_kakeyaMaximal
    (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) : OAI.OMeasureTheory.Kakeya.KakeyaMaximalConjecture := by
  intro n hn ε hε
  obtain ⟨J, hJ, hmoment⟩ := restriction_implies_critical_kakeya_moment hR n hn hε
  refine ⟨J ^ (1 / (n : ℝ)), by positivity, ?_⟩
  intro δ hδ hδone f hf
  exact kakeya_moment_implies_norm_bound (by omega) hδ hJ hf (hmoment δ hδ hδone f hf)

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0161

noncomputable section WrapFile0149
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem dyadic_rpow_sum_lt_top {η : ℝ} (hη : 0 < η) :
    (∑' k, ENNReal.ofReal (dyadicRadius k ^ η)) < ∞ := by
  have heq (k : ℕ) : ENNReal.ofReal (dyadicRadius k ^ η) =
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ η)) ^ k := by
    rw [dyadicRadius, ← Real.rpow_natCast_mul (by norm_num), mul_comm,
      Real.rpow_mul_natCast (by norm_num), ENNReal.ofReal_pow (by positivity)]
  simp_rw [heq]
  apply tsum_geometric_lt_top.mpr
  apply ENNReal.ofReal_lt_one.mpr
  exact Real.rpow_lt_one (by norm_num) (by norm_num) hη

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cover_loss_scale_identity {n : ℕ} (hn : 0 < n) {s δ : ℝ} (hδ : 0 < δ) :
    ENNReal.ofReal (δ ^ (-( (n : ℝ) - s) / (2 * n))) *
        (ENNReal.ofReal (δ ^ ((n : ℝ) - s))) ^ (1 / (n : ℝ)) =
      ENNReal.ofReal (δ ^ (((n : ℝ) - s) / (2 * n))) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hδ.le, ← Real.rpow_add hδ]
  congr 2
  field_simp
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximal_implies_cover_sum_bound (hK : OAI.OMeasureTheory.Kakeya.KakeyaMaximalConjecture) {n : ℕ}
    (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < n) :
    ∃ D : ℝ≥0∞, D < ∞ ∧ ∀ (x : ℕ → Space n) (r : ℕ → ℝ), ballCoverCost s r < ∞ →
      (∑' k, ∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
        ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          D * ballCoverCost s r ^ (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 ≤ 1 / (n : ℝ) := by positivity
  have hH : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact sub_nonneg.mpr ((div_le_one hnpos).mpr this)
  let η : ℝ := ((n : ℝ) - s) / (2 * n)
  have hη : 0 < η := div_pos (sub_pos.mpr hsn) (by positivity)
  obtain ⟨C, hC, hbound⟩ := maximal_indicator_L1_bound hK hn hη
  let B : ℝ≥0∞ := ENNReal.ofReal (3 ^ n * 2 ^ s) * volume (Metric.ball (0 : Space n) 1)
  let H : ℝ≥0∞ := OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ^ (1 - 1 / (n : ℝ))
  let D₀ : ℝ≥0∞ := ENNReal.ofReal C * B ^ (1 / (n : ℝ)) * H
  let G : ℝ≥0∞ := ∑' k, ENNReal.ofReal (dyadicRadius k ^ η)
  have hB : B < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  have hHfin : H < ∞ := ENNReal.rpow_lt_top_of_nonneg hH (measure_ne_top _ _)
  have hD₀ : D₀ < ∞ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg hq hB.ne)) hHfin
  have hG : G < ∞ := dyadic_rpow_sum_lt_top hη
  refine ⟨D₀ * G, ENNReal.mul_lt_top hD₀ hG, ?_⟩
  intro x r hcost
  have hvol (k : ℕ) : volume (dyadicExpandedSet x r k) ≤
      (B * ballCoverCost s r) * ENNReal.ofReal (dyadicRadius k ^ ((n : ℝ) - s)) := by
    have h := volume_dyadicExpandedSet_le hs x r k
    rw [ENNReal.ofReal_mul (by positivity)] at h
    convert h using 1 ; dsimp only [B] ; ring
  have hterm (k : ℕ) :
      (∫⁻ ω, OAI.OMeasureTheory.Kakeya.kakeyaMaximal (dyadicRadius k)
        ((dyadicExpandedSet x r k).indicator (fun _ ↦ (1 : ℂ))) ω ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n) ≤
          D₀ * ENNReal.ofReal (dyadicRadius k ^ η) * ballCoverCost s r ^ (1 / (n : ℝ)) := by
    have hδ := dyadicRadius_pos k
    have hAfin : volume (dyadicExpandedSet x r k) ≠ ∞ :=
      (lt_of_le_of_lt (hvol k) (ENNReal.mul_lt_top (ENNReal.mul_lt_top hB hcost) ENNReal.ofReal_lt_top)).ne
    have hbase := hbound (dyadicRadius k) hδ (dyadicRadius_le_one k)
      (dyadicExpandedSet x r k) (isOpen_dyadicExpandedSet x r k).measurableSet hAfin
    have hpow := ENNReal.rpow_le_rpow (hvol k) hq
    calc
      _ ≤ ENNReal.ofReal (C * dyadicRadius k ^ (-η)) *
          (((B * ballCoverCost s r) * ENNReal.ofReal (dyadicRadius k ^ ((n : ℝ) - s))) ^
            (1 / (n : ℝ))) * H :=
        hbase.trans (mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl)
      _ = (ENNReal.ofReal C * B ^ (1 / (n : ℝ)) * H) *
          (ENNReal.ofReal (dyadicRadius k ^ (-η)) *
            (ENNReal.ofReal (dyadicRadius k ^ ((n : ℝ) - s))) ^ (1 / (n : ℝ))) *
          ballCoverCost s r ^ (1 / (n : ℝ)) := by
        rw [ENNReal.ofReal_mul hC.le, ENNReal.mul_rpow_of_nonneg _ _ hq,
          ENNReal.mul_rpow_of_nonneg _ _ hq]
        ring
      _ = _ := by
        have hid := cover_loss_scale_identity (show 0 < n by omega) (s := s) hδ
        have heta : -η = -((n : ℝ) - s) / (2 * n) := by dsimp [η]; ring
        rw [heta, hid]
  calc
    _ ≤ ∑' k, D₀ * ENNReal.ofReal (dyadicRadius k ^ η) * ballCoverCost s r ^ (1 / (n : ℝ)) :=
      ENNReal.tsum_le_tsum hterm
    _ = (D₀ * G) * ballCoverCost s r ^ (1 / (n : ℝ)) := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0149

noncomputable section WrapFile0162
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section
namespace OAI.OMeasureTheory.Kakeya

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereMeasure_univ_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ := by
  let v : Space n := EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  have hcap := OAI.Analysis.Fourier.Restriction.packetCap_real_lower hn (δ := 1) zero_lt_one le_rfl hv
  simp only [one_pow, mul_one] at hcap
  have hreal : 0 < (OAI.Analysis.Fourier.Restriction.sphereMeasure n).real (packetCap 1 v) :=
    (OAI.Analysis.Fourier.Restriction.packetCap_lower_coefficient_pos hn).trans_le hcap
  have hpos : 0 < OAI.Analysis.Fourier.Restriction.sphereMeasure n (packetCap 1 v) := (ENNReal.toReal_pos_iff.mp hreal).1
  exact hpos.trans_le (measure_mono (Set.subset_univ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem maximal_implies_hausdorffMeasure_ne_zero (hK : OAI.OMeasureTheory.Kakeya.KakeyaMaximalConjecture)
    {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (hsn : s < n)
    {F : Set (Space n)} (hF : OAI.OMeasureTheory.Kakeya.IsKakeyaSet F) :
    Measure.hausdorffMeasure s F ≠ 0 := by
  intro hnull
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1 / (n : ℝ) := by positivity
  obtain ⟨D, hD, hbound⟩ := maximal_implies_cover_sum_bound hK hn hs hsn
  let A : ℝ≥0∞ := (2 : ℝ≥0∞) ^ s
  have hA : A < ∞ := ENNReal.rpow_lt_top_of_nonneg hs.le (by norm_num)
  have hsmall (m : ℕ) :
      ENNReal.ofReal (lineOccupancyConstant n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤
        D * (A * (1 / 2 : ℝ≥0∞) ^ m) ^ (1 / (n : ℝ)) := by
    have hε : 0 < (1 / 2 : ℝ≥0∞) ^ m := pos_iff_ne_zero.mpr (pow_ne_zero m (by norm_num))
    obtain ⟨x, r, Z, hZ, hcover, hr, hcost⟩ := hausdorff_null_ball_cover hs hnull hε
    have hcostfin : ballCoverCost s r < ∞ :=
      lt_of_le_of_lt hcost (ENNReal.mul_lt_top hA (by finiteness))
    have hlo := dyadic_occupancy_integral_lower (show 1 ≤ n by omega) x r
      (fun j ↦ (hr j).2) hZ hF hcover
    exact hlo.trans ((hbound x r hcostfin).trans
      (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hcost hq.le)))
  have hgeo : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have harg : Tendsto (fun m : ℕ ↦ A * (1 / 2 : ℝ≥0∞) ^ m) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hgeo (Or.inr hA.ne)
  have hlim : Tendsto (fun m : ℕ ↦ D * (A * (1 / 2 : ℝ≥0∞) ^ m) ^ (1 / (n : ℝ)))
      atTop (𝓝 0) :=
    (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hD.ne hq).comp harg
  have hzero : ENNReal.ofReal (lineOccupancyConstant n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hsmall)
  have hpositive : 0 < ENNReal.ofReal (lineOccupancyConstant n) * OAI.Analysis.Fourier.Restriction.sphereMeasure n Set.univ :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (lineOccupancyConstant_pos n)).ne'
      (sphereMeasure_univ_pos (show 1 ≤ n by omega)).ne'
  exact hpositive.not_ge hzero

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem kakeyaMaximal_implies_kakeya (hK : OAI.OMeasureTheory.Kakeya.KakeyaMaximalConjecture) : OAI.OMeasureTheory.Kakeya.KakeyaConjecture := by
  intro n hn F hF
  apply le_antisymm
  · calc
      dimH F ≤ dimH (Set.univ : Set (Space n)) := dimH_mono (Set.subset_univ F)
      _ = n := by rw [Real.dimH_univ_eq_finrank]; simp only [Space, finrank_euclideanSpace_fin]
  · apply ENNReal.le_of_forall_nnreal_lt
    intro d hd
    by_cases hd0 : d = 0
    · simp [hd0]
    · have hdpos : 0 < (d : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hd0)
      have hdn : (d : ℝ) < n := by exact_mod_cast hd
      exact le_dimH_of_hausdorffMeasure_ne_zero
        (maximal_implies_hausdorffMeasure_ne_zero hK hn hdpos hdn hF)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem restriction_implies_kakeya (hR : OAI.Analysis.Fourier.Restriction.SphericalRestrictionConjecture) : OAI.OMeasureTheory.Kakeya.KakeyaConjecture :=
  kakeyaMaximal_implies_kakeya (restriction_implies_kakeyaMaximal hR)

end OAI.OMeasureTheory.Kakeya
end
end WrapFile0162

noncomputable section WrapFile0268
namespace OAI.Analysis.Fourier.WavePackets

open MeasureTheory
open scoped ENNReal FourierTransform RealInnerProductSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem det_adjoint_real {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)) : LinearMap.det A.adjoint = LinearMap.det A := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, LinearMap.det_toMatrix]
  simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    𝓕⁻ (φ ∘ A) x = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      𝓕⁻ φ (A.symm.toLinearEquiv.toLinearMap.adjoint x) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  let g := fun ξ : EuclideanSpace ℝ (Fin n) =>
    Real.fourierChar ⟪A.symm ξ, x⟫ • φ ξ
  have hchange := A.toHomeomorph.measurableEmbedding.integral_map (μ := volume) g
  change (∫ ξ, g ξ ∂Measure.map A volume) = ∫ ξ, g (A ξ) at hchange
  have hd : LinearMap.det A.toLinearEquiv.toLinearMap ≠ 0 :=
    A.toLinearEquiv.isUnit_det'.ne_zero
  have hmap : Measure.map A volume =
      ENNReal.ofReal |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)] at hchange
  calc
    _ = ∫ ξ, g (A ξ) := by simp [g]
    _ = |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| • ∫ ξ, g ξ := hchange.symm
    _ = _ := by
      refine congrArg₂ (HSMul.hSMul : ℝ → ℂ → ℂ) rfl ?_
      apply integral_congr_ae
      filter_upwards [] with ξ
      dsimp [g]
      rw [LinearMap.adjoint_inner_right]
      rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_normalized_linear_kernel {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {K : EuclideanSpace ℝ (Fin n) → ℂ} (hK : Measurable K) :
    eLpNorm (fun x => |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹| •
      K (A.symm.toLinearEquiv.toLinearMap.adjoint x)) 1 volume = eLpNorm K 1 volume := by
  let B := A.symm.toLinearEquiv.toLinearMap.adjoint
  let d := LinearMap.det A.toLinearEquiv.toLinearMap
  have hd : d ≠ 0 := A.toLinearEquiv.isUnit_det'.ne_zero
  have hB : LinearMap.det B = d⁻¹ := by
    rw [det_adjoint_real]
    exact A.toLinearEquiv.det_coe_symm
  have hBm : Measurable B := B.continuous_of_finiteDimensional.measurable
  have hmap : Measure.map B volume = ENNReal.ofReal |d| • volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hB]; exact inv_ne_zero hd), hB, inv_inv]
  have hKB : Measurable (fun x => K (B x)) := hK.comp hBm
  change eLpNorm (|d⁻¹| • (fun x => K (B x))) 1 volume = _
  rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (abs_nonneg _),
    eLpNorm_one_eq_lintegral_enorm hKB.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hK.aestronglyMeasurable]
  rw [← lintegral_map hK.enorm hBm, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (abs_nonneg _)]
  simp [hd]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourierInv_comp_linearEquiv {n : ℕ}
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (hφ : Measurable (𝓕⁻ φ)) :
    eLpNorm (𝓕⁻ (φ ∘ A)) 1 volume = eLpNorm (𝓕⁻ φ) 1 volume := by
  have he := funext (fourierInv_comp_linearEquiv A φ)
  rw [he]
  exact eLpNorm_normalized_linear_kernel A hφ

end OAI.Analysis.Fourier.WavePackets
end WrapFile0268

noncomputable section WrapFile0136
open OAI.Analysis.Fourier.Wave

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_sphereCosine_second {n : ℕ} (x v : Space n) :
    Integrable (fun ω => -(inner ℝ v ω) ^ 2 * Real.cos (inner ℝ x ω))
      (OAI.Analysis.Fourier.Restriction.sphereMeasure n) := by
  apply (integrable_const (μ := OAI.Analysis.Fourier.Restriction.sphereMeasure n) (‖v‖ ^ 2)).mono'
    (by fun_prop)
  filter_upwards [ae_sphere_inner_bound v] with ω hω
  simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_pow]
  calc
    _ ≤ ‖v‖ ^ 2 * 1 := mul_le_mul (by gcongr) (Real.abs_cos_le_one _)
      (abs_nonneg _) (sq_nonneg _)
    _ = _ := mul_one _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_sphereCosineLineSecond {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (x : Space n) :
    ∑ j, sphereCosineLineSecond x (b j) 0 = -sphereCosineKernel x := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero]
  rw [← MeasureTheory.integral_finsetSum _ (fun j _ => integrable_sphereCosine_second x (b j))]
  calc
    _ = ∫ ω, -Real.cos (inner ℝ x ω) ∂OAI.Analysis.Fourier.Restriction.sphereMeasure n := by
      apply integral_congr_ae
      filter_upwards [OAI.OMeasureTheory.Kakeya.ae_sphereMeasure_norm n] with ω hω
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, b.sum_sq_inner_right, hω]
      ring
    _ = -sphereCosineKernel x := integral_neg _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosineLineSecond_axis {n : ℕ} (v : Space n) (r : ℝ) :
    sphereCosineLineSecond (r • v) v 0 = sphereCosineLineSecond 0 v r := by
  simp only [sphereCosineLineSecond, zero_smul, add_zero, zero_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sphereCosine_bessel_equation {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    sphereCosineLineSecond 0 (b i) r =
      -((n : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r := by
  have H := sum_sphereCosineLineSecond b (r • b i)
  have heq (j : Fin n) : sphereCosineLineSecond (r • b i) (b j) 0 =
      sphereCosineLineDeriv 0 (b i) r / r +
        if j = i then sphereCosineLineSecond 0 (b i) r -
          sphereCosineLineDeriv 0 (b i) r / r else 0 := by
    by_cases hji : j = i
    · subst j
      rw [sphereCosineLineSecond_axis, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hji, add_zero]
      exact sphereCosine_transverse_second (b.norm_eq_one i) (b.norm_eq_one j)
        (b.inner_eq_zero (Ne.symm hji)) hr
  simp_rw [heq] at H
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at H
  change _ = -axisSphereCosineKernel (b i) r at H
  linear_combination H

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_sphereCosine_bessel {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) (i : Fin n)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (sphereCosineLineDeriv 0 (b i))
      (-((n : ℝ) - 1) / r * sphereCosineLineDeriv 0 (b i) r -
        axisSphereCosineKernel (b i) r) r := by
  rw [← sphereCosine_bessel_equation b i hr]
  exact hasDerivAt_sphereCosineLineDeriv 0 (b i) r

end OAI.Analysis.Fourier.Radial
end
end WrapFile0136
