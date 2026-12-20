import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part035

noncomputable section WrapFile0435
noncomputable section
namespace OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_collar_ratio_bound {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 1) :
    (∑ i, ‖ratio z i‖ ^ 2) ≤ (1 / 50 : ℝ) := by
  rw [fiberDefining_formula] at hr
  have hp : 0 ≤ 100 * ‖phi z‖ ^ 2 / a ^ 2 := by positivity
  norm_num at hr
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_collar_phase_bound {d : ℕ} (a : ℝ) (z : Index d → ℂ) (ha : 0 < a)
    (hr : fiberDefining (1 / 10) a z ≤ 1) : ‖phi z‖ ≤ a / 5 := by
  rw [fiberDefining_formula] at hr
  have hW : 0 ≤ (∑ i, ‖ratio z i‖ ^ 2) / (1 / 10 : ℝ) ^ 2 := by positivity
  have hp : 100 * ‖phi z‖ ^ 2 / a ^ 2 ≤ 2 := by linarith
  have hp' := (div_le_iff₀ (sq_pos_of_pos ha)).mp hp
  nlinarith [norm_nonneg (phi z)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_collar_denominator_bounds {d : ℕ} (a : ℝ) (z : Index d → ℂ)
    (hr : fiberDefining (1 / 10) a z ≤ 1) :
    (99 / 100 : ℝ) ≤ ‖fiberDenominator (ratio z)‖ ∧
      ‖fiberDenominator (ratio z)‖ ≤ (101 / 100 : ℝ) := by
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans (fiber_collar_ratio_bound a z hr)
  have hq : ‖fiberQuadratic (ratio z) / 2‖ ≤ (1 / 100 : ℝ) := by
    rw [norm_div]
    norm_num
    linarith
  have hu := norm_add_le (1 : ℂ) (fiberQuadratic (ratio z) / 2)
  have hl := norm_sub_norm_le (1 : ℂ) (-(fiberQuadratic (ratio z) / 2))
  simp only [norm_one, norm_neg, sub_neg_eq_add] at hu hl
  change (99 / 100 : ℝ) ≤ ‖1 + fiberQuadratic (ratio z) / 2‖ ∧
    ‖1 + fiberQuadratic (ratio z) / 2‖ ≤ (101 / 100 : ℝ)
  constructor <;> linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiber_collar_height_bounds {d : ℕ} (a : ℝ) (z : Index d → ℂ) (ha : 0 < a)
    (ht : a ≤ ‖imaginaryTime z‖) (hr : fiberDefining (1 / 10) a z ≤ 1) :
    a ≤ ‖z none‖ ∧ ‖z none‖ ≤ 3 * ‖imaginaryTime z‖ := by
  have hP := fiber_collar_phase_bound a z ha hr
  obtain ⟨hDl, hDu⟩ := fiber_collar_denominator_bounds a z hr
  have he : z none - z (some none) = fiberDenominator (ratio z) * z none - phi z := by
    linear_combination -(fiberDenominator_mul_height z)
  have hT : ‖z none - z (some none)‖ ≤ ‖fiberDenominator (ratio z)‖ * ‖z none‖ + ‖phi z‖ := by
    rw [he]
    simpa only [norm_mul] using norm_sub_le (fiberDenominator (ratio z) * z none) (phi z)
  have hY : ‖fiberDenominator (ratio z)‖ * ‖z none‖ ≤ ‖z none - z (some none)‖ + ‖phi z‖ := by
    rw [← norm_mul, fiberDenominator_mul_height]
    exact norm_add_le _ _
  rw [imaginaryTime_norm] at hT hY
  have hsl : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hsu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have hTlower := mul_le_mul_of_nonneg_left hsl (norm_nonneg (imaginaryTime z))
  have hTupper := mul_le_mul_of_nonneg_left hsu (norm_nonneg (imaginaryTime z))
  have hDlower := mul_le_mul_of_nonneg_right hDl (norm_nonneg (z none))
  have hDupper := mul_le_mul_of_nonneg_right hDu (norm_nonneg (z none))
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalEmbedding_first {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Real.sqrt 2 • physicalEmbedding τ q none - τ = q none := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp [physicalEmbedding, physicalLift, physicalTimeOffset, smul_add, hs]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_fiber_collar_norm_bound {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : 0 < a) (ht : a ≤ ‖τ‖)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 1) : ‖q‖ ≤ 7 * ‖τ‖ := by
  let z := physicalEmbedding τ q
  have htime : imaginaryTime z = τ := imaginaryTime_physicalEmbedding τ q
  obtain ⟨hyl, hyu⟩ := fiber_collar_height_bounds a z ha (by simpa only [htime] using ht) hr
  rw [htime] at hyu
  have hY : z none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hyl).ne'
  have hW := fiber_collar_ratio_bound a z hr
  have hsu : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    rw [← physicalEmbedding_first τ q]
    calc
      _ ≤ ‖Real.sqrt 2 • z none‖ + ‖τ‖ := norm_sub_le _ _
      _ ≤ 2 * ‖z none‖ + ‖τ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        gcongr
      _ ≤ _ := by linarith
  | some i =>
    have hi : ‖ratio z i‖ ^ 2 ≤ ∑ j, ‖ratio z j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖ratio z j‖) (Finset.mem_univ i)
    have hi' : ‖ratio z i‖ ≤ 1 := by nlinarith [norm_nonneg (ratio z i)]
    have he : q (some i) = ratio z i * z none := by
      calc
        q (some i) = z (some (some i)) := by
          simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]
        _ = ratio z i * z none := by simp [ratio, hY]
    rw [he, norm_mul]
    have hb := mul_le_mul_of_nonneg_right hi' (norm_nonneg (z none))
    nlinarith [norm_nonneg τ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isClosed_physical_fiber_sublevel {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (b : ℝ) (hb : b ≤ 1) :
    IsClosed {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
  let S : Set (Option (Fin d) → ℂ) := {q | a ≤ ‖physicalEmbedding τ q none‖}
  have hS : IsClosed S := isClosed_le continuous_const
    (((continuous_apply none).comp (contDiff_physicalEmbedding τ).continuous).norm)
  have hc : ContinuousOn (physicalFiberDefining (1 / 10) a τ) S := by
    intro q hq
    exact (contDiffAt_physicalFiberDefining (1 / 10) a τ q
      (norm_ne_zero_iff.mp (ha.trans_le hq).ne')).continuousAt.continuousWithinAt
  have he : {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} =
      {q ∈ S | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
    ext q
    constructor
    · intro hq
      refine ⟨?_, hq⟩
      exact (fiber_collar_height_bounds a (physicalEmbedding τ q) ha
        (by simpa only [imaginaryTime_physicalEmbedding] using ht) (hq.trans hb)).1
    · exact fun hq => hq.2
  rw [he]
  exact hS.isClosed_le hc continuousOn_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_physical_fiber_sublevel {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (b : ℝ) (hb : b ≤ 1) :
    IsCompact {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ b} := by
  apply (isCompact_closedBall (0 : Option (Fin d) → ℂ) (7 * ‖τ‖)).of_isClosed_subset
    (isClosed_physical_fiber_sublevel a τ ha ht b hb)
  intro q hq
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    physical_fiber_collar_norm_bound a τ q ha ht (hq.trans hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_fiber_collar_separation {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (q : Option (Fin d) → ℂ)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 1) :
    a ≤ ‖physicalEmbedding τ q none‖ ∧
      (99 / 100 : ℝ) ≤ ‖fiberDenominator (ratio (physicalEmbedding τ q))‖ :=
  ⟨(fiber_collar_height_bounds a (physicalEmbedding τ q) ha
      (by simpa only [imaginaryTime_physicalEmbedding] using ht) hr).1,
    (fiber_collar_denominator_bounds a (physicalEmbedding τ q) hr).1⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalRegularDomain {d : ℕ} (τ : ℂ) : Set (Option (Fin d) → ℂ) :=
  {q | physicalEmbedding τ q none ≠ 0 ∧ fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_physicalRegularDomain {d : ℕ} (τ : ℂ) :
    IsOpen (physicalRegularDomain (d := d) τ) := by
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  have hY : ContinuousAt (fun p => physicalEmbedding τ p none) q :=
    ((continuous_apply none).comp (contDiff_physicalEmbedding τ).continuous).continuousAt
  have hQ : ContinuousAt (fun z : Index d → ℂ => fiberDenominator (ratio z))
      (physicalEmbedding τ q) := by
    have hp : ContDiffAt ℝ ⊤ (fun z : Index d → ℂ => fiberQuadratic (ratio z))
        (physicalEmbedding τ q) := by
      apply ContDiffAt.sum
      intro i _
      exact (contDiffAt_ratio _ hq.1 i).mul (contDiffAt_ratio _ hq.1 i)
    exact (contDiffAt_const.add (hp.div_const 2)).continuousAt
  have hD := hQ.comp (contDiff_physicalEmbedding τ).continuous.continuousAt
  exact Filter.inter_mem (hY.eventually_ne hq.1) (hD.eventually_ne hq.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_fiber_collar_subset_regular {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    {q : Option (Fin d) → ℂ | physicalFiberDefining (1 / 10) a τ q ≤ 1} ⊆
      physicalRegularDomain τ := by
  intro q hq
  obtain ⟨hy, hd⟩ := physical_fiber_collar_separation a τ ha ht q hq
  exact ⟨norm_ne_zero_iff.mp (ha.trans_le hy).ne',
    norm_ne_zero_iff.mp (show 0 < ‖fiberDenominator (ratio (physicalEmbedding τ q))‖ by linarith).ne'⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalFiberDefining {d : ℕ} (w a : ℝ) (τ : ℂ) :
    ContDiffOn ℝ ⊤ (physicalFiberDefining (d := d) w a τ) (physicalRegularDomain τ) :=
  fun q hq => (contDiffAt_physicalFiberDefining w a τ q hq.1).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalRadialField {d : ℕ} (τ : ℂ) :
    ContDiffOn ℝ ⊤ (physicalRadialField (d := d) τ) (physicalRegularDomain τ) :=
  fun q hq => (contDiffAt_physicalRadialField τ q hq.1 hq.2).contDiffWithinAt

end OAI.Analysis.Calculus.Current
end
end WrapFile0435

noncomputable section WrapFile0462
open Set Filter
open scoped Topology

namespace OAI.Analysis.PDE.Green

open OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_global_extensions {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    ∃ (R : (Option (Fin d) → ℂ) → ℝ)
      (V : (Option (Fin d) → ℂ) → (Option (Fin d) → ℂ)),
      ContDiff ℝ 3 R ∧ ContDiff ℝ 3 V ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∧
        V =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalRadialField τ) ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  let K : Set (Option (Fin d) → ℂ) :=
    {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1}
  have hK : IsCompact K := OAI.Analysis.Calculus.Current.isCompact_physical_fiber_sublevel a τ ha ht 1 le_rfl
  have hU := OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain (d := d) τ
  have hKU : K ⊆ OAI.Analysis.Calculus.Current.physicalRegularDomain τ := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
  obtain ⟨R, hR, hReq, hRneg, hRnonpos⟩ :=
    exists_global_sublevel_extension (k := (3 : ℕ∞)) hU
      ((OAI.Analysis.Calculus.Current.contDiffOn_physicalFiberDefining (d := d) (1 / 10) a τ).of_le (by norm_num))
      (show (0 : ℝ) ≤ 1 by norm_num) hK hKU
  obtain ⟨χ, hχ, hχrange, hχone, hχzero⟩ :=
    exists_smooth_cutoff_near_compact (k := (3 : ℕ∞)) hK hU hKU
  let V := fun q => χ q • OAI.Analysis.Calculus.Current.physicalRadialField (d := d) τ q
  have hV : ContDiff ℝ 3 V := contDiff_cutoff_smul hU hχ hχzero
    ((OAI.Analysis.Calculus.Current.contDiffOn_physicalRadialField (d := d) τ).of_le (by norm_num))
  refine ⟨R, V, hR, hV, ?_, hRneg, hRnonpos⟩
  intro q hq
  refine ⟨hReq q hq, ?_⟩
  have hqK : q ∈ K := hq.trans (by norm_num)
  filter_upwards [hχone q hqK] with p hp
  simp only [V, hp, one_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_bounded_extensions (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 →
    ∃ (R : (Option (Fin d) → ℂ) → ℝ)
      (V : (Option (Fin d) → ℂ) → (Option (Fin d) → ℂ)),
      ContDiff ℝ 3 R ∧ ContDiff ℝ 3 V ∧
      (∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ ∧
        V =ᶠ[𝓝 q] OAI.Analysis.Calculus.Current.physicalRadialField τ) ∧
      (∀ q, R q < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ q, R q ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) ∧
      (∀ q, R q ≤ 0 →
        1 ≤ fderiv ℝ R q (V q) + (R q) ^ 2 ∧
        ‖fderiv ℝ V q‖ ≤ C ∧ ‖R q‖ ≤ 1 ∧ ‖q‖ ≤ 28) := by
  obtain ⟨C, hC, hbound⟩ := OAI.Analysis.Calculus.Current.physicalRadialField_uniform_bounds d
  refine ⟨C, hC, ?_⟩
  intro a τ ha ht ht'
  obtain ⟨R, V, hR, hV, heq, hneg, hnonpos⟩ :=
    exists_physical_global_extensions (d := d) a τ ha ht
  refine ⟨R, V, hR, hV, heq, hneg, hnonpos, ?_⟩
  intro q hq
  have hq' := (hnonpos q).mp hq
  obtain ⟨heR, heV⟩ := heq q hq'
  have hRq := heR.eq_of_nhds
  have hVq := heV.eq_of_nhds
  have hdR : fderiv ℝ R q = fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) q := heR.fderiv_eq
  have hdV : fderiv ℝ V q = fderiv ℝ (OAI.Analysis.Calculus.Current.physicalRadialField τ) q := heV.fderiv_eq
  have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
    (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq'.trans (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdR, hRq, hVq]
    exact OAI.Analysis.Calculus.Current.physical_radial_transverse_coefficient a τ q hreg.1 hq'
  · rw [hdV]
    exact (hbound a τ q ha ht ht' hq').2
  · rw [hRq, Real.norm_eq_abs]
    exact abs_le.mpr ⟨OAI.Analysis.Calculus.Current.physicalFiberDefining_ge_neg_one (1 / 10) a τ q,
      hq'.trans (by norm_num)⟩
  · have hb := OAI.Analysis.Calculus.Current.physical_fiber_collar_norm_bound a τ q ha ht
      (hq'.trans (show (0 : ℝ) ≤ 1 by norm_num))
    linarith

end OAI.Analysis.PDE.Green
end WrapFile0462

noncomputable section WrapFile0441
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalComplexLift (d : ℕ) : (Option (Fin d) → ℂ) →L[ℂ] (Index d → ℂ) :=
  ContinuousLinearMap.pi fun b => match b with
    | none => ((Real.sqrt 2 : ℂ)⁻¹) • ContinuousLinearMap.proj none
    | some none => ((Real.sqrt 2 : ℂ)⁻¹) • ContinuousLinearMap.proj none
    | some (some i) => ContinuousLinearMap.proj (some i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalComplexLift_apply {d : ℕ} (v : Option (Fin d) → ℂ) :
    physicalComplexLift d v = physicalLift d v := by
  funext b
  cases b with
  | none => simp [physicalComplexLift, physicalLift, Complex.real_smul]
  | some b => cases b <;> simp [physicalComplexLift, physicalLift, Complex.real_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_physicalEmbedding_complex {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    HasFDerivAt (physicalEmbedding τ) (physicalComplexLift d) q := by
  simpa only [physicalComplexLift_apply, physicalEmbedding] using!
    (physicalComplexLift d).hasFDerivAt.add_const (physicalTimeOffset τ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_physicalEmbedding_complex {d : ℕ} (τ : ℂ) :
    ContDiff ℂ 2 (physicalEmbedding (d := d) τ) := by
  simpa only [physicalComplexLift_apply, physicalEmbedding] using!
    (physicalComplexLift d).contDiff.add (contDiff_const (c := physicalTimeOffset τ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalFiberJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) ℂ := fun i b => match b with
  | none => (Real.sqrt 2)⁻¹ • (fiberJacobian w a z i none + fiberJacobian w a z i (some none))
  | some j => fiberJacobian w a z i (some (some j))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_physicalFiberMap_single {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (i b : Option (Fin d)) :
    fderiv ℂ (fun p => fiberMap w a (physicalEmbedding τ p) i) q (Pi.single b 1) =
      physicalFiberJacobian w a (physicalEmbedding τ q) i b := by
  have hf := (contDiffAt_fiberMap_complex w a (physicalEmbedding τ q) hY i).differentiableAt (by norm_num)
  have he := hasFDerivAt_physicalEmbedding_complex τ q
  have hh := hf.hasFDerivAt.comp q he
  change fderiv ℂ ((fun z => fiberMap w a z i) ∘ physicalEmbedding τ) q (Pi.single b 1) = _
  rw [hh.fderiv, ContinuousLinearMap.comp_apply, fderiv_fiberMap w a _ _ hY i]
  cases b with
  | none =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, physicalComplexLift,
      physicalFiberJacobian, Complex.real_smul]
    ring
  | some b =>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_option, physicalComplexLift,
      physicalFiberJacobian, Pi.single_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalQuaternionJacobian {d : ℕ} (w a : ℝ) (z : Index d → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q := fun i b => complexK (physicalFiberJacobian w a z i b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalFiberHessian {d : ℕ} (w a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q := OAI.Analysis.Calculus.Quaternion.imaginaryHessian (physicalFiberDefining w a τ) q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberHessian_factorization {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    physicalFiberHessian w a τ q = (4 : ℝ) •
      ((physicalQuaternionJacobian w a (physicalEmbedding τ q))ᴴ *
        physicalQuaternionJacobian w a (physicalEmbedding τ q)) := by
  change OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun p => (∑ i, ‖fiberMap w a (physicalEmbedding τ p) i‖ ^ 2) - 1) q = _
  rw [OAI.Analysis.Calculus.Quaternion.imaginaryHessian_sub_const]
  have hh := OAI.Analysis.Calculus.Quaternion.imaginaryHessian_holomorphic_squares
    (fun i p => fiberMap w a (physicalEmbedding τ p) i)
    (fun i => (contDiffAt_fiberMap_complex w a (physicalEmbedding τ q) hY i).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt)
  simpa only [fderiv_physicalFiberMap_single w a τ q hY, physicalQuaternionJacobian,
    Matrix.of_apply] using! hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalQuaternionScale {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q
  | none => (Real.sqrt 2)⁻¹ • v none
  | some i => v (some i)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalQuaternionLift {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) : Index d → OAI.Analysis.Calculus.Quaternion.Q :=
  fiberSpatialLift (physicalQuaternionScale v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexK_smul_real (c : ℝ) (z : ℂ) : complexK (c • z) = c • complexK z := by
  simpa only [complexKCLM_apply] using complexKCLM.map_smul c z

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalQuaternionJacobian_mulVec {d : ℕ} (w a : ℝ) (z : Index d → ℂ)
    (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) :
    physicalQuaternionJacobian w a z *ᵥ v = quaternionFiberJacobian w a z *ᵥ physicalQuaternionLift v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, physicalQuaternionJacobian,
    physicalFiberJacobian, physicalQuaternionLift, fiberSpatialLift, physicalQuaternionScale,
    quaternionFiberJacobian, complexK_smul_real, map_add, add_mul, smul_mul_assoc, mul_smul_comm]
  module

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberHessian_quadratic {d : ℕ} (w a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) :
    (star v ⬝ᵥ (physicalFiberHessian w a τ q *ᵥ v)).re =
      (star (physicalQuaternionLift v) ⬝ᵥ
        (fiberHessian w a (physicalEmbedding τ q) *ᵥ physicalQuaternionLift v)).re := by
  rw [physicalFiberHessian_factorization w a τ q hY,
    fiberHessian_factorization w a (physicalEmbedding τ q) hY]
  simp only [Matrix.smul_mulVec, dotProduct_smul, Quaternion.re_smul, smul_eq_mul,
    OAI.Analysis.Calculus.Quaternion.quaternionGram_quadratic, physicalQuaternionJacobian_mulVec]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalQuaternionScale_norm_lower {d : ℕ} (v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q) :
    ‖v‖ ≤ 2 * ‖physicalQuaternionScale v‖ := by
  have hs0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro b
  cases b with
  | none =>
    have he : v none = Real.sqrt 2 • physicalQuaternionScale v none := by
      simp [physicalQuaternionScale, smul_smul, hs0]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hs (norm_le_pi_norm _ none) (norm_nonneg _) (by norm_num)
  | some i =>
    have hi : ‖v (some i)‖ ≤ ‖physicalQuaternionScale v‖ :=
      norm_le_pi_norm (physicalQuaternionScale v) (some i)
    nlinarith [norm_nonneg (physicalQuaternionScale v)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberHessian_uniform_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 → physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q,
        c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (physicalFiberHessian (1 / 10) a τ q *ᵥ v)).re := by
  obtain ⟨c, hc, hb⟩ := fiberHessian_uniform_spatial_lower d
  refine ⟨c / 4, by positivity, ?_⟩
  intro a τ q ha ht ht' hr v
  have hay := fiber_height_ge_scale a ha (physicalEmbedding τ q) hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
  have hY : physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hay).ne'
  have hh := hb a (physicalEmbedding τ q) ha hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
    (by simpa only [imaginaryTime_physicalEmbedding] using ht') (physicalQuaternionScale v)
  rw [physicalFiberHessian_quadratic _ _ _ _ hY]
  change c / 4 * ‖v‖ ^ 2 ≤ fiberSpatialForm a (physicalEmbedding τ q) (physicalQuaternionScale v)
  have hn := physicalQuaternionScale_norm_lower v
  have hs : ‖v‖ ^ 2 ≤ 4 * ‖physicalQuaternionScale v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (physicalQuaternionScale v)]
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberHessian_small_time_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ∀ v : Option (Fin d) → OAI.Analysis.Calculus.Quaternion.Q,
        (c / a ^ 2) * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (physicalFiberHessian (1 / 10) a τ q *ᵥ v)).re := by
  obtain ⟨c, hc, hb⟩ := fiberHessian_small_time_spatial_lower d
  refine ⟨c / 4, by positivity, ?_⟩
  intro a τ q ha ht ht' hr v
  have hay := fiber_height_ge_scale a ha (physicalEmbedding τ q) hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
  have hY : physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hay).ne'
  have hh := hb a (physicalEmbedding τ q) ha hr
    (by simpa only [imaginaryTime_physicalEmbedding] using ht)
    (by simpa only [imaginaryTime_physicalEmbedding] using ht') (physicalQuaternionScale v)
  rw [physicalFiberHessian_quadratic _ _ _ _ hY]
  change c / 4 / a ^ 2 * ‖v‖ ^ 2 ≤ fiberSpatialForm a (physicalEmbedding τ q) (physicalQuaternionScale v)
  have hn := physicalQuaternionScale_norm_lower v
  have hs : ‖v‖ ^ 2 ≤ 4 * ‖physicalQuaternionScale v‖ ^ 2 := by
    nlinarith [norm_nonneg v, norm_nonneg (physicalQuaternionScale v)]
  have hp : 0 < c / a ^ 2 := by positivity
  have hm := mul_le_mul_of_nonneg_left hs hp.le
  have he : c / 4 / a ^ 2 = (c / a ^ 2) / 4 := by ring
  rw [he]
  nlinarith

end OAI.Analysis.Calculus.Current
end
end WrapFile0441

noncomputable section WrapFile0442
noncomputable section
namespace OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalFiberCoordinates {d : ℕ} (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ
  | none => phi (physicalEmbedding τ q) / a
  | some i => ratio (physicalEmbedding τ q) i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inverseHeight {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) : ℂ :=
  (Real.sqrt 2 • τ + a • u none) / fiberDenominator (fun i => u (some i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ
  | none => Real.sqrt 2 • inverseHeight a τ u - τ
  | some i => u (some i) * inverseHeight a τ u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalEmbedding_inverse {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    physicalEmbedding τ (physicalFiberInverse a τ u) =
      fiberInverse (Real.sqrt 2 • τ) (fun i => u (some i)) (a • u none) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs0 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  funext b
  cases b with
  | none =>
    simp [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
      inverseHeight, fiberInverse, Complex.real_smul, mul_sub, hs0]
  | some b =>
    cases b with
    | none =>
      simp only [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
        inverseHeight, fiberInverse, Pi.add_apply, ContinuousLinearMap.pi_apply,
        smul_apply, ContinuousLinearMap.proj_apply, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_neg]
      field_simp
      linear_combination τ * hs
    | some i => simp [physicalEmbedding, physicalLift, physicalTimeOffset, physicalFiberInverse,
        inverseHeight, fiberInverse]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCoordinates_right_inverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalFiberCoordinates a τ (physicalFiberInverse a τ u) = u := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  funext b
  cases b with
  | none =>
    simp only [physicalFiberCoordinates, physicalEmbedding_inverse]
    rw [phi_fiberInverse (Real.sqrt 2 • τ) (a • u none) (fun i => u (some i)) hN hD]
    simp only [Complex.real_smul]
    exact mul_div_cancel_left₀ _ ha'
  | some i =>
    simp only [physicalFiberCoordinates, physicalEmbedding_inverse,
      ratio_fiberInverse _ _ _ hN hD]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalCoordinates_left_inverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hY : physicalEmbedding τ q none ≠ 0)
    (hD : fiberDenominator (ratio (physicalEmbedding τ q)) ≠ 0) :
    physicalFiberInverse a τ (physicalFiberCoordinates a τ q) = q := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  let z := physicalEmbedding τ q
  have hYz : z none ≠ 0 := hY
  have ht : Real.sqrt 2 • τ = z none - z (some none) := by
    have h := imaginaryTime_physicalEmbedding τ q
    have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    change (z none - z (some none)) / (Real.sqrt 2 : ℂ) = τ at h
    rw [div_eq_iff hs] at h
    simpa only [Complex.real_smul, mul_comm] using h.symm
  have hH : inverseHeight a τ (physicalFiberCoordinates a τ q) = z none := by
    simp only [inverseHeight, physicalFiberCoordinates, Complex.real_smul, mul_div_cancel₀ _ ha']
    change (Real.sqrt 2 * τ + phi z) / fiberDenominator (ratio z) = z none
    rw [show (Real.sqrt 2 : ℂ) * τ = z none - z (some none) from ht,
      ← fiberDenominator_mul_height z]
    exact mul_div_cancel_left₀ _ hD
  funext b
  cases b with
  | none =>
    simp only [physicalFiberInverse, hH]
    exact physicalEmbedding_first τ q
  | some i =>
    simp only [physicalFiberInverse, physicalFiberCoordinates, hH]
    change ratio z i * z none = q (some i)
    rw [show ratio z i * z none = z (some (some i)) by simp [ratio, hYz]]
    simp [z, physicalEmbedding, physicalLift, physicalTimeOffset]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFiberInverse {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (physicalFiberInverse a τ) u := by
  have hH : ContDiffAt ℂ ⊤ (inverseHeight a τ) u := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun v => Real.sqrt 2 • inverseHeight a τ v - τ) u
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_const
  | some i =>
    change ContDiffAt ℂ ⊤ (fun v => v (some i) * inverseHeight a τ v) u
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun v : Option (Fin d) → ℂ => v (some i)) u).mul hH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberInverse_scale {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) :
    physicalFiberInverse a (a • τ) u = a • physicalFiberInverse 1 τ u := by
  funext b
  cases b with
  | none =>
    simp only [physicalFiberInverse, inverseHeight, Pi.smul_apply, Complex.real_smul, one_smul]
    ring
  | some i =>
    simp only [physicalFiberInverse, inverseHeight, Pi.smul_apply, Complex.real_smul, one_smul]
    ring

end OAI.Analysis.Calculus.Current
end
end WrapFile0442

noncomputable section WrapFile0444
noncomputable section
namespace OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fiberParameterBall (d : ℕ) : Set (Option (Fin d) → ℂ) :=
  {u | (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ)}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberParameterBall_coordinate {d : ℕ} {u : Option (Fin d) → ℂ}
    (hu : u ∈ fiberParameterBall d) (i : Option (Fin d)) : ‖u i‖ ≤ (1 / 10 : ℝ) := by
  have hi : ‖u i‖ ^ 2 ≤ ∑ j, ‖u j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖u j‖) (Finset.mem_univ i)
  change (∑ j, ‖u j‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
  nlinarith [norm_nonneg (u i)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberParameterBall_denominator {d : ℕ} {u : Option (Fin d) → ℂ}
    (hu : u ∈ fiberParameterBall d) : fiberDenominator (fun i => u (some i)) ≠ 0 := by
  apply fiberDenominator_ne_zero
  change (∑ j, ‖u j‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
  rw [Fintype.sum_option] at hu
  nlinarith [sq_nonneg ‖u none‖]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberParameterBall_numerator {d : ℕ} (a : ℝ) (τ : ℂ) (ha : 0 < a)
    (ht : a ≤ ‖τ‖) {u : Option (Fin d) → ℂ} (hu : u ∈ fiberParameterBall d) :
    Real.sqrt 2 • τ + a • u none ≠ 0 := by
  have hs : 1 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  intro hz
  have he : Real.sqrt 2 • τ = -(a • u none) := eq_neg_of_add_eq_zero_left hz
  have hn := congrArg norm he
  rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos ha] at hn
  have hc := fiberParameterBall_coordinate hu none
  nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg τ)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_fiberParameterBall (d : ℕ) : IsCompact (fiberParameterBall d) := by
  have hp : Continuous (fun u : Option (Fin d) → ℂ => ∑ i, ‖u i‖ ^ 2) := by fun_prop
  have hc : IsClosed (fiberParameterBall d) := isClosed_le hp continuous_const
  apply (isCompact_closedBall (0 : Option (Fin d) → ℂ) 1).of_isClosed_subset hc
  intro u hu
  simp only [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  exact fun i => (fiberParameterBall_coordinate hu i).trans (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fiberParameterBall_nonempty (d : ℕ) : (fiberParameterBall d).Nonempty :=
  ⟨0, by simp [fiberParameterBall]⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_inverse_defining {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalFiberDefining (1 / 10) a τ (physicalFiberInverse a τ u) =
      100 * (∑ i, ‖u i‖ ^ 2) - 1 := by
  have he := physicalCoordinates_right_inverse a τ u ha hN hD
  have h0 := congrFun he none
  have hW (i : Fin d) := congrFun he (some i)
  change phi (physicalEmbedding τ (physicalFiberInverse a τ u)) / (a : ℂ) = u none at h0
  change ∀ i : Fin d, ratio (physicalEmbedding τ (physicalFiberInverse a τ u)) i = u (some i) at hW
  unfold physicalFiberDefining fiberDefining
  simp only [Fintype.sum_option, fiberMap, hW]
  have hc : 10 * phi (physicalEmbedding τ (physicalFiberInverse a τ u)) / (a : ℂ) = 10 * u none := by
    rw [mul_div_assoc, h0]
  rw [hc]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow]
  norm_num
  rw [← Finset.sum_div]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFiberInverse_joint {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberInverse a p.1 p.2) (τ, u) := by
  have hH : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => inverseHeight a p.1 p.2) (τ, u) := by
    unfold inverseHeight fiberDenominator fiberQuadratic
    simp only [Complex.real_smul]
    fun_prop (disch := exact hD)
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => Real.sqrt 2 • inverseHeight a p.1 p.2 - p.1) (τ, u)
    exact (hH.const_smul (Real.sqrt 2)).sub contDiffAt_fst
  | some i =>
    change ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i) * inverseHeight a p.1 p.2) (τ, u)
    exact (by fun_prop : ContDiffAt ℂ ⊤ (fun p : ℂ × (Option (Fin d) → ℂ) => p.2 (some i)) (τ, u)).mul hH

end OAI.Analysis.Calculus.Current
end
end WrapFile0444

noncomputable section WrapFile0443
noncomputable section
namespace OAI.Analysis.Calculus.Current

open scoped Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFiberCoordinates {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℂ 2 (physicalFiberCoordinates a τ) q := by
  apply contDiffAt_pi.mpr
  intro b
  cases b with
  | none =>
    have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) none) =
        (fun p => phi (physicalEmbedding τ p)) := by funext p; simp [fiberMap]
    have hh := (contDiffAt_fiberMap_complex 1 10 (physicalEmbedding τ q) hY none).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt
    dsimp only [Function.comp_def] at hh
    rw [he] at hh
    exact hh.div_const a
  | some i =>
    have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) (some i)) =
        (fun p => ratio (physicalEmbedding τ p) i) := by funext p; simp [fiberMap]
    have hh := (contDiffAt_fiberMap_complex 1 10 (physicalEmbedding τ q) hY (some i)).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt
    dsimp only [Function.comp_def] at hh
    rw [he] at hh
    exact hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ) : ℝ :=
  (fderiv ℝ (physicalFiberInverse a τ) u).det

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalInverseJacobian_ne_zero {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalInverseJacobian a τ u ≠ 0 := by
  have hY : physicalEmbedding τ (physicalFiberInverse a τ u) none ≠ 0 := by
    rw [physicalEmbedding_inverse]
    exact fiberInverse_Y_ne_zero _ _ _ hN hD
  have hf := ((contDiffAt_physicalFiberCoordinates a τ _ hY).restrict_scalars ℝ).differentiableAt (by norm_num)
  have hg := ((contDiffAt_physicalFiberInverse a τ u hD).restrict_scalars ℝ).differentiableAt (by norm_num)
  have hNcont : ContinuousAt (fun v : Option (Fin d) → ℂ => Real.sqrt 2 • τ + a • v none) u :=
    continuousAt_const.add ((continuous_apply none).continuousAt.const_smul a)
  have hDcont : ContinuousAt (fun v : Option (Fin d) → ℂ => fiberDenominator (fun i => v (some i))) u := by
    unfold fiberDenominator fiberQuadratic
    fun_prop
  have heq : (physicalFiberCoordinates a τ ∘ physicalFiberInverse a τ) =ᶠ[𝓝 u] id := by
    filter_upwards [hNcont.eventually_ne hN, hDcont.eventually_ne hD] with v hvN hvD
    exact physicalCoordinates_right_inverse a τ v ha hvN hvD
  have hchain := hf.hasFDerivAt.comp u hg.hasFDerivAt
  have hd := heq.fderiv_eq (𝕜 := ℝ)
  rw [hchain.fderiv, fderiv_id] at hd
  have hdet := congrArg (fun L : (Option (Fin d) → ℂ) →L[ℝ] (Option (Fin d) → ℂ) => L.det) hd
  change (LinearMap.comp
      (fderiv ℝ (physicalFiberCoordinates a τ) (physicalFiberInverse a τ u)).toLinearMap
      (fderiv ℝ (physicalFiberInverse a τ) u).toLinearMap).det = (LinearMap.id).det at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  intro hz
  change (fderiv ℝ (physicalFiberInverse a τ) u).toLinearMap.det = 0 at hz
  rw [hz, mul_zero] at hdet
  exact zero_ne_one hdet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberInverse_fderiv_scale {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    fderiv ℝ (physicalFiberInverse a (a • τ)) u = a • fderiv ℝ (physicalFiberInverse 1 τ) u := by
  have hg := ((contDiffAt_physicalFiberInverse 1 τ u hD).restrict_scalars ℝ).differentiableAt (by norm_num)
  have hh : HasFDerivAt (physicalFiberInverse a (a • τ))
      (a • fderiv ℝ (physicalFiberInverse 1 τ) u) u := by
    have he : physicalFiberInverse (d := d) a (a • τ) = a • physicalFiberInverse 1 τ :=
      funext (physicalFiberInverse_scale a τ)
    rw [he]
    exact hg.hasFDerivAt.const_smul a
  exact hh.fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalInverseJacobian_scale {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    physicalInverseJacobian a (a • τ) u = a ^ (2 * (d + 1)) * physicalInverseJacobian 1 τ u := by
  unfold physicalInverseJacobian
  rw [physicalFiberInverse_fderiv_scale a τ u hD]
  change LinearMap.det (a • (fderiv ℝ (physicalFiberInverse 1 τ) u).toLinearMap) = _
  rw [LinearMap.det_smul]
  congr 2
  simp [Module.finrank_pi_fintype, Nat.mul_comm]

end OAI.Analysis.Calculus.Current
end
end WrapFile0443

noncomputable section WrapFile0445
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def openFiberParameterBall (d : ℕ) : Set (Option (Fin d) → ℂ) :=
  {u | (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ)}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_openFiberParameterBall (d : ℕ) : IsOpen (openFiberParameterBall d) :=
  isOpen_lt (by fun_prop) continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem openFiberParameterBall_subset (d : ℕ) :
    openFiberParameterBall d ⊆ OAI.Analysis.Calculus.Current.fiberParameterBall d := by
  intro u hu
  change (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ)
  exact (show (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ) from hu).le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_defining_coordinates {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) :
    OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q =
      100 * (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) - 1 := by
  unfold OAI.Analysis.Calculus.Current.physicalFiberDefining OAI.Analysis.Calculus.Current.fiberDefining
  simp only [Fintype.sum_option, OAI.Analysis.Calculus.Current.fiberMap, OAI.Analysis.Calculus.Current.physicalFiberCoordinates]
  simp only [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_pow]
  norm_num
  rw [← Finset.sum_div]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberInverse_injOn_parameter_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    InjOn (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) (OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
  intro u hu v hv huv
  have hu' := OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ u ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)
  have hv' := OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ v ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hv) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hv)
  rw [← hu', ← hv', huv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberInverse_image_open_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' openFiberParameterBall d =
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := openFiberParameterBall_subset d hu
    rw [Set.mem_ofPred_eq, OAI.Analysis.Calculus.Current.physical_inverse_defining a τ u ha.ne'
      (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu') (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu')]
    change (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ) at hu
    linarith
  · intro hq
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0 at hq
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq.le.trans (by norm_num))
    refine ⟨OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q, ?_,
      OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hreg.1 hreg.2⟩
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) < (1 / 100 : ℝ)
    have hh := physical_defining_coordinates a τ q
    linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberInverse_image_closed_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' OAI.Analysis.Calculus.Current.fiberParameterBall d =
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0} := by
  ext q
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Set.mem_ofPred_eq, OAI.Analysis.Calculus.Current.physical_inverse_defining a τ u ha.ne'
      (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)]
    change (∑ i, ‖u i‖ ^ 2) ≤ (1 / 100 : ℝ) at hu
    linarith
  · intro hq
    have hreg := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht
      (show OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 1 from hq.trans (by norm_num))
    refine ⟨OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q, ?_,
      OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hreg.1 hreg.2⟩
    change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) ≤ (1 / 100 : ℝ)
    have hh := physical_defining_coordinates a τ q
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 at hq
    linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_fiber_integral_change {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (f : (Option (Fin d) → ℂ) → ℝ) :
    (∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0}, f q) =
      ∫ u in openFiberParameterBall d,
        |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u| * f (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u) := by
  rw [← physicalFiberInverse_image_open_ball a τ ha ht]
  have hd : ∀ u ∈ openFiberParameterBall d,
      HasFDerivWithinAt (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ)
        (fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) u) (openFiberParameterBall d) u := by
    intro u hu
    have hh := (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator (openFiberParameterBall_subset d hu))).restrict_scalars ℝ
    exact (hh.differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  simpa only [OAI.Analysis.Calculus.Current.physicalInverseJacobian, smul_eq_mul] using
    (integral_image_eq_integral_abs_det_fderiv_smul volume
      (isOpen_openFiberParameterBall d).measurableSet hd
      ((physicalFiberInverse_injOn_parameter_ball a τ ha ht).mono (openFiberParameterBall_subset d)) f)

end OAI.Analysis.PDE.Green
end
end WrapFile0445

noncomputable section WrapFile0448
noncomputable section
namespace OAI.Analysis.PDE.Green

open OAI.Analysis.Calculus.Current
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_continuousLinearMap_det (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ∞ω) :
    ContDiff ℝ k (fun L : E →L[ℝ] E => L.det) := by
  classical
  let b := Module.finBasis ℝ E
  let T : (E →L[ℝ] E) →L[ℝ]
      Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
  have he (L : E →L[ℝ] E) : L.det = (T L).det := by
    exact (LinearMap.det_toMatrix b L.toLinearMap).symm
  simp_rw [he, Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def, zsmul_eq_mul]
  apply contDiff_const.mul
  apply contDiff_prod
  intro i _
  exact (contDiff_apply_apply ℝ (σ i) i).comp T.contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.physicalInverseJacobian a p.1 p.2) (τ, u) := by
  let E := Option (Fin d) → ℂ
  let P := ℂ × E
  have hj := (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a τ u hD).restrict_scalars ℝ
  have hf : ContDiffAt ℝ ⊤
      (Function.uncurry (fun (p : P) (v : E) => OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 v)) ((τ, u), u) := by
    have hg : ContDiffAt ℝ ⊤ (fun v : P × E => (v.1.1, v.2)) ((τ, u), u) := by
      dsimp only [P, E]
      fun_prop
    simpa only [Function.comp_def, Function.uncurry] using! hj.comp ((τ, u), u) hg
  have hp : ContDiffAt ℝ ∞
      (fun p : P => fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1) p.2) (τ, u) :=
    hf.fderiv contDiffAt_snd (by simp)
  exact (contDiff_continuousLinearMap_det E ∞).contDiffAt.comp (τ, u) hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_abs_physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (ha : a ≠ 0)
    (hN : Real.sqrt 2 • τ + a • u none ≠ 0)
    (hD : OAI.Analysis.Calculus.Current.fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      |OAI.Analysis.Calculus.Current.physicalInverseJacobian a p.1 p.2|) (τ, u) := by
  exact (contDiffAt_physicalInverseJacobian a τ u hD).abs
    (OAI.Analysis.Calculus.Current.physicalInverseJacobian_ne_zero a τ u ha hN hD)

end OAI.Analysis.PDE.Green
end
end WrapFile0448

noncomputable section WrapFile0449
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set MeasureTheory OAI.Analysis.Calculus.Current
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalParameterDomain (d : ℕ) (a : ℝ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | Real.sqrt 2 • p.1 + a • p.2 none ≠ 0 ∧
    OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i)) ≠ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_physicalParameterDomain (d : ℕ) (a : ℝ) :
    IsOpen (physicalParameterDomain d a) := by
  have hN : Continuous (fun p : ℂ × (Option (Fin d) → ℂ) =>
      Real.sqrt 2 • p.1 + a • p.2 none) := by fun_prop
  have hD : Continuous (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i))) := by
    unfold OAI.Analysis.Calculus.Current.fiberDenominator OAI.Analysis.Calculus.Current.fiberQuadratic
    fun_prop
  unfold physicalParameterDomain
  simp only [Set.ofPred_and]
  exact (isOpen_ne.preimage hN).inter (isOpen_ne.preimage hD)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physical_fiber_integral {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {d : ℕ} (a : ℝ) (ha : 0 < a) (τ : E → ℂ) (hτ : ContDiff ℝ ∞ τ)
    (f : E × (Option (Fin d) → ℂ) → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiffOn ℝ ∞
      (fun x => ∫ q in {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a (τ x) q < 0}, f (x, q))
      {x | a < ‖τ x‖} := by
  let T : E × (Option (Fin d) → ℂ) → ℂ × (Option (Fin d) → ℂ) :=
    fun p => (τ p.1, p.2)
  have hT : ContDiff ℝ ∞ T := (hτ.comp contDiff_fst).prodMk contDiff_snd
  let Ω := T ⁻¹' physicalParameterDomain d a
  have hΩ : IsOpen Ω := (isOpen_physicalParameterDomain d a).preimage hT.continuous
  have hU : IsOpen {x | a < ‖τ x‖} := isOpen_lt continuous_const hτ.continuous.norm
  let g : E × (Option (Fin d) → ℂ) → ℝ := fun p =>
    |OAI.Analysis.Calculus.Current.physicalInverseJacobian a (τ p.1) p.2| * f (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a (τ p.1) p.2)
  have hg : ContDiffOn ℝ ∞ g Ω := by
    intro p hp
    have hp' : Real.sqrt 2 • τ p.1 + a • p.2 none ≠ 0 ∧
        OAI.Analysis.Calculus.Current.fiberDenominator (fun i => p.2 (some i)) ≠ 0 := hp
    have hJ := (contDiffAt_abs_physicalInverseJacobian a (τ p.1) p.2 ha.ne'
      hp'.1 hp'.2).comp p hT.contDiffAt
    have hI : ContDiffAt ℝ ∞
        (fun z : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberInverse a z.1 z.2)
        (τ p.1, p.2) :=
      ((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a (τ p.1) p.2 hp'.2).restrict_scalars ℝ).of_le (by simp)
    have hI' := hI.comp p hT.contDiffAt
    have hF := hf.contDiffAt.comp p (contDiffAt_fst.prodMk hI')
    exact (hJ.mul hF).contDiffWithinAt
  have hdom : ∀ x ∈ {x | a < ‖τ x‖}, ∀ u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d, (x, u) ∈ Ω := by
    intro x hx u hu
    exact ⟨OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a (τ x) ha (le_of_lt hx) hu,
      OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu⟩
  have hfixed := contDiffOn_compact_setIntegral volume (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)
    (isOpen_openFiberParameterBall d).measurableSet (openFiberParameterBall_subset d)
    (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d).measure_lt_top hU hΩ g hg hdom
  apply hfixed.congr
  intro x hx
  exact physical_fiber_integral_change a (τ x) ha (le_of_lt hx) (fun q => f (x, q))

end OAI.Analysis.PDE.Green
end
end WrapFile0449

noncomputable section WrapFile0474
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Filter OAI.Analysis.Calculus.Current
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_physicalEmbedding_joint (d : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2) := by
  apply ContDiff.add ((OAI.Analysis.Calculus.Current.physicalLift d).contDiff.comp contDiff_snd)
  apply contDiff_pi.mpr
  intro b
  cases b with
  | none =>
    change ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => (Real.sqrt 2)⁻¹ • p.1)
    exact contDiff_fst.const_smul _
  | some b =>
    cases b with
    | none =>
      change ContDiff ℝ k (fun p : ℂ × (Option (Fin d) → ℂ) => -(Real.sqrt 2)⁻¹ • p.1)
      exact contDiff_fst.const_smul _
    | some i => exact contDiff_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalJointSublevel {d : ℕ} (a : ℝ) (T : Set ℂ) :
    Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | p.1 ∈ T ∧ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2 ≤ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_physicalJointSublevel {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    IsCompact (physicalJointSublevel (d := d) a T) := by
  let f : (ℂ × (Option (Fin d) → ℂ)) → (ℂ × (Option (Fin d) → ℂ)) :=
    fun p => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 p.2)
  have hf : ContinuousOn f (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro p hp
    exact (continuousAt_fst.prodMk
      (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a p.1 p.2
        (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).continuousAt).continuousWithinAt
  have heq : f '' (T ×ˢ OAI.Analysis.Calculus.Current.fiberParameterBall d) = physicalJointSublevel a T := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨hq.1, ?_⟩
      have hm : OAI.Analysis.Calculus.Current.physicalFiberInverse a q.1 q.2 ∈
          OAI.Analysis.Calculus.Current.physicalFiberInverse a q.1 '' OAI.Analysis.Calculus.Current.fiberParameterBall d := ⟨q.2, hq.2, rfl⟩
      rw [physicalFiberInverse_image_closed_ball a q.1 ha (ht q.1 hq.1)] at hm
      exact hm
    · rintro ⟨hp, hq⟩
      have hm : p.2 ∈ OAI.Analysis.Calculus.Current.physicalFiberInverse a p.1 '' OAI.Analysis.Calculus.Current.fiberParameterBall d := by
        rw [physicalFiberInverse_image_closed_ball a p.1 ha (ht p.1 hp)]
        exact hq
      obtain ⟨u, hu, he⟩ := hm
      exact ⟨(p.1, u), ⟨hp, hu⟩, Prod.ext rfl he⟩
  rw [← heq]
  exact (hT.prod (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d)).image_of_continuousOn hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalJointRegularDomain (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {p | OAI.Analysis.Calculus.Current.physicalEmbedding p.1 p.2 none ≠ 0}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_physicalJointRegularDomain (d : ℕ) :
    IsOpen (physicalJointRegularDomain d) :=
  isOpen_ne.preimage ((continuous_apply none).comp (contDiff_physicalEmbedding_joint d 0).continuous)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalJointDefining (d : ℕ) (a : ℝ) :
    ContDiffOn ℝ 3
      (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)
      (physicalJointRegularDomain d) := by
  intro p hp
  exact (((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hp).of_le (by norm_num)).comp p
    (contDiff_physicalEmbedding_joint d 3).contDiffAt).contDiffWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalJointDefining_regular_boundary {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q = 0) :
    fderiv ℝ (fun p : ℂ × (Option (Fin d) → ℂ) =>
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2) (τ, q) ≠ 0 := by
  have hd := (((OAI.Analysis.Calculus.Current.contDiffAt_fiberDefining (1 / 10) a _ hY).of_le (by norm_num) :
      ContDiffAt ℝ 1 (OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a) (OAI.Analysis.Calculus.Current.physicalEmbedding τ q)).comp (τ, q)
        (contDiff_physicalEmbedding_joint d 1).contDiffAt).differentiableAt (by norm_num)
  have hi : HasFDerivAt (fun p : Option (Fin d) → ℂ => (τ, p))
      ((0 : (Option (Fin d) → ℂ) →L[ℝ] ℂ).prod
        (ContinuousLinearMap.id ℝ (Option (Fin d) → ℂ))) q :=
    (hasFDerivAt_const τ q).prodMk (hasFDerivAt_id q)
  have hcomp := hd.hasFDerivAt.comp q hi
  intro hz
  apply OAI.Analysis.Calculus.Current.physicalFiberDefining_regular_boundary a τ q hY hr
  have heq : fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ) q =
      (fderiv ℝ (fun p : ℂ × (Option (Fin d) → ℂ) =>
        OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2) (τ, q)).comp
        ((0 : (Option (Fin d) → ℂ) →L[ℝ] ℂ).prod
          (ContinuousLinearMap.id ℝ (Option (Fin d) → ℂ))) := hcomp.fderiv
  simpa only [hz, ContinuousLinearMap.zero_comp] using heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_joint_extension {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    ∃ R : (ℂ × (Option (Fin d) → ℂ)) → ℝ, ContDiff ℝ 3 R ∧
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) := by
  have hKU : physicalJointSublevel (d := d) a T ⊆ physicalJointRegularDomain d := by
    intro p hp
    exact (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a p.1 ha (ht p.1 hp.1)
      (hp.2.trans (by norm_num))).1
  obtain ⟨R, hR, hg, hn, hnn, _⟩ := exists_active_sublevel_extension
    (S := {p : ℂ × (Option (Fin d) → ℂ) | p.1 ∈ T})
    (isCompact_physicalJointSublevel a ha hT ht)
    (isOpen_physicalJointRegularDomain d) hKU (contDiffOn_physicalJointDefining d a)
    (fun p hp hq => ⟨hp, hq⟩)
  exact ⟨R, hR, fun τ hτ q hq => hg (τ, q) hτ hq,
    fun τ hτ q => hn (τ, q) hτ, fun τ hτ q => hnn (τ, q) hτ⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_physical_joint_regular_extension {d : ℕ} (a : ℝ) (ha : 0 < a)
    {T : Set ℂ} (hT : IsCompact T) (ht : ∀ τ ∈ T, a ≤ ‖τ‖) :
    ∃ R : (ℂ × (Option (Fin d) → ℂ)) → ℝ, ContDiff ℝ 3 R ∧
      (∀ τ ∈ T, ∀ q, OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
        R =ᶠ[𝓝 (τ, q)] (fun p => OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a p.1 p.2)) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) < 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) ≤ 0 ↔ OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) ∧
      (∀ τ ∈ T, ∀ q, R (τ, q) = 0 → fderiv ℝ R (τ, q) ≠ 0) := by
  obtain ⟨R, hR, hg, hn, hnn⟩ := exists_physical_joint_extension (d := d) a ha hT ht
  refine ⟨R, hR, hg, hn, hnn, ?_⟩
  intro τ hτ q hq
  have hraw := (hnn τ hτ q).mp hq.le
  have heq := hg τ hτ q hraw
  rw [heq.fderiv_eq]
  exact physicalJointDefining_regular_boundary a τ q
    (OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha (ht τ hτ)
      (hraw.trans (by norm_num))).1 (heq.eq_of_nhds.symm.trans hq)

end OAI.Analysis.PDE.Green
end
end WrapFile0474

noncomputable section WrapFile0513
noncomputable section
namespace OAI.Analysis.Calculus.Current

open OAI.Analysis.Calculus.Quaternion
open scoped Matrix

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalPhaseRow {d : ℕ} (z : Index d → ℂ) : Option (Fin d) → ℂ
  | none => (Real.sqrt 2)⁻¹ • (1 - fiberQuadratic (ratio z) / 2)
  | some i => ratio z i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPhaseRow_eq_jacobian {d : ℕ} (z : Index d → ℂ) :
    physicalPhaseRow z = physicalFiberJacobian 1 10 z none := by
  funext b
  cases b with
  | none =>
    simp [physicalPhaseRow, physicalFiberJacobian, fiberJacobian, phaseRow, fiberQuadratic]
    ring
  | some i => simp [physicalPhaseRow, physicalFiberJacobian, fiberJacobian, phaseRow]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_physicalPhi_single {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0) (b : Option (Fin d)) :
    fderiv ℂ (fun p => phi (physicalEmbedding τ p)) q (Pi.single b 1) =
      physicalPhaseRow (physicalEmbedding τ q) b := by
  have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) none) =
      (fun p => phi (physicalEmbedding τ p)) := by funext p; simp [fiberMap]
  rw [physicalPhaseRow_eq_jacobian, ← he]
  exact fderiv_physicalFiberMap_single 1 10 τ q hY none b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalBackgroundHessian {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Option (Fin d)) (Option (Fin d)) OAI.Analysis.Calculus.Quaternion.Q :=
  OAI.Analysis.Calculus.Quaternion.imaginaryHessian (fun p => ‖phi (physicalEmbedding τ p)‖ ^ 2) q

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackgroundHessian_diag {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0) (b : Option (Fin d)) :
    (physicalBackgroundHessian τ q b b).re = 4 * ‖physicalPhaseRow (physicalEmbedding τ q) b‖ ^ 2 := by
  have he : (fun p : Option (Fin d) → ℂ => fiberMap 1 10 (physicalEmbedding τ p) none) =
      (fun p => phi (physicalEmbedding τ p)) := by funext p; simp [fiberMap]
  have hf : ContDiffAt ℂ 2 (fun p => phi (physicalEmbedding τ p)) q := by
    rw [← he]
    exact (contDiffAt_fiberMap_complex 1 10 (physicalEmbedding τ q) hY none).comp q
      (contDiff_physicalEmbedding_complex τ).contDiffAt
  rw [physicalBackgroundHessian, OAI.Analysis.Calculus.Quaternion.imaginaryHessian_norm_sq hf,
    fderiv_physicalPhi_single τ q hY b]
  simp [complexK, Complex.mul_re, pow_two]
  simpa only [Complex.normSq_apply, pow_two] using
    Complex.normSq_eq_norm_sq (physicalPhaseRow (physicalEmbedding τ q) b)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackgroundHessian_trace_formula {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : physicalEmbedding τ q none ≠ 0) :
    (∑ b, (physicalBackgroundHessian τ q b b).re) =
      2 * ‖1 - fiberQuadratic (ratio (physicalEmbedding τ q)) / 2‖ ^ 2 +
        4 * ∑ i, ‖ratio (physicalEmbedding τ q) i‖ ^ 2 := by
  simp only [physicalBackgroundHessian_diag τ q hY, Fintype.sum_option, physicalPhaseRow,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), ← Finset.mul_sum]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalBackgroundHessian_trace_bounds {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : physicalEmbedding τ q none ≠ 0)
    (hr : physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    1 ≤ (∑ b, (physicalBackgroundHessian τ q b b).re) ∧
      (∑ b, (physicalBackgroundHessian τ q b b).re) ≤ 3 := by
  let z := physicalEmbedding τ q
  have hW := fiber_ratio_bound (1 / 10) a z (by norm_num) hr
  have hW0 : 0 ≤ ∑ i, ‖ratio z i‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hQ := (norm_fiberQuadratic_le (ratio z)).trans hW
  have hq : ‖fiberQuadratic (ratio z) / 2‖ ≤ (1 / 200 : ℝ) := by
    rw [norm_div]
    norm_num
    linarith
  have hu := norm_sub_le (1 : ℂ) (fiberQuadratic (ratio z) / 2)
  have hl := norm_sub_norm_le (1 : ℂ) (fiberQuadratic (ratio z) / 2)
  simp only [norm_one] at hu hl
  have hNl : (199 / 200 : ℝ) ≤ ‖1 - fiberQuadratic (ratio z) / 2‖ := by linarith
  have hNu : ‖1 - fiberQuadratic (ratio z) / 2‖ ≤ (201 / 200 : ℝ) := by linarith
  rw [physicalBackgroundHessian_trace_formula τ q hY]
  change 1 ≤ 2 * ‖1 - fiberQuadratic (ratio z) / 2‖ ^ 2 + 4 * ∑ i, ‖ratio z i‖ ^ 2 ∧
    2 * ‖1 - fiberQuadratic (ratio z) / 2‖ ^ 2 + 4 * ∑ i, ‖ratio z i‖ ^ 2 ≤ 3
  constructor <;> nlinarith [norm_nonneg (1 - fiberQuadratic (ratio z) / 2)]

end OAI.Analysis.Calculus.Current
end
end WrapFile0513

noncomputable section WrapFile0515
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternion_norm_sum_le {ι : Type*} [Fintype ι] (v : ι → Quaternion ℝ) :
    (star v ⬝ᵥ v).re ≤ (Fintype.card ι : ℝ) * ‖v‖ ^ 2 := by
  have he : (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
    simp only [dotProduct, OAI.OLinearAlgebra.Moore.quaternion_re_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [Quaternion.star_mul_self, Quaternion.re_coe, Quaternion.normSq_eq_norm_mul_self]
    ring
  rw [he]
  calc
    _ ≤ ∑ _i : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = _ := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem complexify_shift_of_sup_norm_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι (Quaternion ℝ)) (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ v : ι → Quaternion ℝ, c * ‖v‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re) :
    (OAI.OLinearAlgebra.Moore.complexify (A - (c / Fintype.card ι) • 1)).PosSemidef := by
  have hH : (A - (c / Fintype.card ι) • 1).IsHermitian := by
    change (A - (c / Fintype.card ι) • 1)ᴴ = _
    simp [Matrix.conjTranspose_sub, hA.eq, OAI.OLinearAlgebra.Moore.quaternionMatrix_conjTranspose_real_smul]
  apply (OAI.Analysis.Calculus.Quaternion.indexed_complexify_posSemidef_iff _ hH).mpr
  intro v
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hq := mul_le_mul_of_nonneg_left (quaternion_norm_sum_le v)
    (show 0 ≤ c / Fintype.card ι by positivity)
  have he : c / (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * ‖v‖ ^ 2) = c * ‖v‖ ^ 2 := by
    field_simp
  rw [he] at hq
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    Quaternion.re_sub, Quaternion.re_smul]
  change 0 ≤ (star v ⬝ᵥ (A *ᵥ v)).re - c / Fintype.card ι * (star v ⬝ᵥ v).re
  linarith [hb v]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_defining_matrix_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q - (c / a ^ 2) • 1)).PosSemidef := by
  obtain ⟨c, hc, hb⟩ := OAI.Analysis.Calculus.Current.physicalFiberHessian_small_time_lower d
  refine ⟨c / (d + 1), by positivity, ?_⟩
  intro a τ q ha ht ht' hr
  have hy := (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))).1
  have hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  have hH : (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q).IsHermitian := by
    rw [OAI.Analysis.Calculus.Current.physicalFiberHessian_factorization _ _ _ _ hY]
    change ((4 : ℝ) • _)ᴴ = _
    simp [Matrix.conjTranspose_mul]
  have h := complexify_shift_of_sup_norm_lower _ hH
    (show 0 ≤ c / a ^ 2 by positivity) (hb a τ q ha ht ht' hr)
  convert h using 1 ; simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] ;
    congr 3 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_background_outer {d : ℕ} (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0) :
    OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q = OAI.Analysis.Calculus.Quaternion.outer (fun b =>
      (2 : ℝ) • OAI.Analysis.Calculus.Current.complexK (star (OAI.Analysis.Calculus.Current.physicalPhaseRow (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) b))) := by
  have he : (fun p : (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.fiberMap 1 10 (OAI.Analysis.Calculus.Current.physicalEmbedding τ p) none) =
      (fun p => OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ p)) := by funext p; simp [OAI.Analysis.Calculus.Current.fiberMap]
  have hf : ContDiffAt ℂ 2 (fun p => OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ p)) q := by
    rw [← he]
    exact (OAI.Analysis.Calculus.Current.contDiffAt_fiberMap_complex 1 10 (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) hY none).comp q
      (OAI.Analysis.Calculus.Current.contDiff_physicalEmbedding_complex τ).contDiffAt
  apply Matrix.ext
  intro i j
  simp only [OAI.Analysis.Calculus.Current.physicalBackgroundHessian, OAI.Analysis.Calculus.Quaternion.imaginaryHessian_norm_sq hf,
    OAI.Analysis.Calculus.Current.fderiv_physicalPhi_single τ q hY, OAI.Analysis.Calculus.Quaternion.outer, ← OAI.Analysis.Calculus.Current.complexK_star,
    map_mul, smul_mul_assoc]
  ext <;> simp <;> ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0515

noncomputable section WrapFile0516
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Matrix OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialDefiningMatrix (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Quaternion ℝ) :=
  (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q).submatrix (finSuccEquiv d) (finSuccEquiv d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialBackgroundMatrix (d : ℕ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (Quaternion ℝ) :=
  (OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q).submatrix (finSuccEquiv d) (finSuccEquiv d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_defining_shift (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) (c : ℝ)
    (hc : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Calculus.Current.physicalFiberHessian (1 / 10) a τ q - c • 1)).PosSemidef) :
    (OAI.OLinearAlgebra.Moore.complexify (spatialDefiningMatrix d a τ q - c • 1)).PosSemidef := by
  have hh := hc.submatrix (fun i : Fin (d + 1) × Fin 2 => (finSuccEquiv d i.1, i.2))
  convert hh using 1
  ext i j
  simp only [spatialDefiningMatrix, OAI.OLinearAlgebra.Moore.complexify, Matrix.submatrix_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_background_outer (d : ℕ) (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0) :
    ∃ v : Fin (d + 1) → Quaternion ℝ, spatialBackgroundMatrix d τ q = OAI.Analysis.Calculus.Quaternion.outer v := by
  refine ⟨fun i => (2 : ℝ) • OAI.Analysis.Calculus.Current.complexK (star (OAI.Analysis.Calculus.Current.physicalPhaseRow (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) (finSuccEquiv d i))), ?_⟩
  rw [spatialBackgroundMatrix, physical_background_outer τ q hY]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem spatial_background_trace_lower (d : ℕ) (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ)
    (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0)
    (hr : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    1 ≤ ∑ i, (spatialBackgroundMatrix d τ q i i).re := by
  have he := (finSuccEquiv d).sum_comp (fun i => (OAI.Analysis.Calculus.Current.physicalBackgroundHessian τ q i i).re)
  simpa only [spatialBackgroundMatrix, Matrix.submatrix_apply, he] using
    (OAI.Analysis.Calculus.Current.physicalBackgroundHessian_trace_bounds a τ q hY hr).1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_input_barrier_determinant (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (q : Option (Fin (n + 1)) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0 →
      ∀ (b lam : ℝ), 0 < b → 0 ≤ lam →
      lam * (b * (c / a ^ 2)) ^ (n + 1) ≤
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (lam • spatialBackgroundMatrix (n + 1) τ q +
          b • spatialDefiningMatrix (n + 1) a τ q) := by
  obtain ⟨c, hc, hbound⟩ := physical_defining_matrix_lower (n + 1)
  refine ⟨c, hc, ?_⟩
  intro a τ q ha ht ht' hr b lam hb hlam
  have hy := (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) ha
    (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))).1
  have hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hy).ne'
  simpa only [mul_one] using rank_one_barrier_determinant_lower n
    (spatialBackgroundMatrix (n + 1) τ q) (spatialDefiningMatrix (n + 1) a τ q)
    (spatial_background_outer _ τ q hY) (by positivity : 0 < c / a ^ 2) hb hlam
    (spatial_defining_shift _ a τ q _ (hbound a τ q ha ht ht' hr))
    (spatial_background_trace_lower _ a τ q hY hr)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0516

noncomputable section WrapFile0571
noncomputable section
namespace OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousAt_physicalInverseJacobian {d : ℕ} (a : ℝ) (τ : ℂ)
    (u : Option (Fin d) → ℂ) (hD : fiberDenominator (fun i => u (some i)) ≠ 0) :
    ContinuousAt (fun p : ℂ × (Option (Fin d) → ℂ) => physicalInverseJacobian a p.1 p.2) (τ, u) := by
  let E := Option (Fin d) → ℂ
  let P := ℂ × E
  have hj := (contDiffAt_physicalFiberInverse_joint a τ u hD).restrict_scalars ℝ
  have hf : ContDiffAt ℝ ⊤
      (Function.uncurry (fun (p : P) (v : E) => physicalFiberInverse a p.1 v)) ((τ, u), u) := by
    have hg : ContDiffAt ℝ ⊤ (fun v : P × E => (v.1.1, v.2)) ((τ, u), u) := by
      dsimp only [P, E]
      fun_prop
    simpa only [Function.comp_def, Function.uncurry] using! hj.comp ((τ, u), u) hg
  have hp : ContDiffAt ℝ 0
      (fun p : P => fderiv ℝ (physicalFiberInverse a p.1) p.2) (τ, u) :=
    hf.fderiv contDiffAt_snd (by norm_num)
  exact ContinuousLinearMap.continuous_det.continuousAt.comp hp.continuousAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalizedInverseParameters (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  {τ : ℂ | 1 ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4} ×ˢ fiberParameterBall d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_normalizedInverseParameters (d : ℕ) :
    IsCompact (normalizedInverseParameters d) := by
  have hc : IsCompact {τ : ℂ | 1 ≤ ‖τ‖ ∧ ‖τ‖ ≤ 4} := by
    apply (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    intro τ hτ
    simpa only [Metric.mem_closedBall, dist_zero_right] using (show ‖τ‖ ≤ 4 from hτ.2)
  exact hc.prod (isCompact_fiberParameterBall d)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedInverseParameters_nonempty (d : ℕ) :
    (normalizedInverseParameters d).Nonempty := by
  refine ⟨(1, 0), ?_, ?_⟩
  · norm_num
  · simp [fiberParameterBall]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalInverseJacobian_normalized_bounds (d : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (τ : ℂ) (u : Option (Fin d) → ℂ),
      1 ≤ ‖τ‖ → ‖τ‖ ≤ 4 → u ∈ fiberParameterBall d →
      c ≤ |physicalInverseJacobian 1 τ u| ∧ |physicalInverseJacobian 1 τ u| ≤ C := by
  have hc : ContinuousOn
      (fun p : ℂ × (Option (Fin d) → ℂ) => |physicalInverseJacobian 1 p.1 p.2|)
      (normalizedInverseParameters d) := by
    intro p hp
    exact (continuousAt_physicalInverseJacobian 1 p.1 p.2
      (fiberParameterBall_denominator hp.2)).abs.continuousWithinAt
  have hpos (p : ℂ × (Option (Fin d) → ℂ)) (hp : p ∈ normalizedInverseParameters d) :
      0 < |physicalInverseJacobian 1 p.1 p.2| := by
    apply abs_pos.mpr
    exact physicalInverseJacobian_ne_zero 1 p.1 p.2 (by norm_num)
      (fiberParameterBall_numerator 1 p.1 (by norm_num) hp.1.1 hp.2)
      (fiberParameterBall_denominator hp.2)
  obtain ⟨p, hp, hmin⟩ := (isCompact_normalizedInverseParameters d).exists_isMinOn
    (normalizedInverseParameters_nonempty d) hc
  change ∀ q ∈ normalizedInverseParameters d,
    |physicalInverseJacobian 1 p.1 p.2| ≤ |physicalInverseJacobian 1 q.1 q.2| at hmin
  obtain ⟨B, hB⟩ := (isCompact_normalizedInverseParameters d).exists_bound_of_continuousOn hc
  refine ⟨|physicalInverseJacobian 1 p.1 p.2|, |B| + 1, hpos p hp, by positivity, ?_⟩
  intro τ u ht ht' hu
  have htu : (τ, u) ∈ normalizedInverseParameters d := ⟨⟨ht, ht'⟩, hu⟩
  constructor
  · exact hmin (τ, u) htu
  · have hb := hB (τ, u) htu
    simp only [Real.norm_eq_abs, abs_abs] at hb
    exact hb.trans (by linarith [le_abs_self B])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalInverseJacobian_small_time_bounds (d : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (a : ℝ) (τ : ℂ) (u : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → u ∈ fiberParameterBall d →
      c * a ^ (2 * (d + 1)) ≤ |physicalInverseJacobian a τ u| ∧
      |physicalInverseJacobian a τ u| ≤ C * a ^ (2 * (d + 1)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := physicalInverseJacobian_normalized_bounds d
  refine ⟨c, C, hc, hC, ?_⟩
  intro a τ u ha ht ht' hu
  have hn : ‖a⁻¹ • τ‖ = ‖τ‖ / a := by
    simp [Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv, mul_comm]
  have ht1 : 1 ≤ ‖a⁻¹ • τ‖ := by rw [hn]; exact (le_div_iff₀ ha).mpr (by simpa using ht)
  have ht4 : ‖a⁻¹ • τ‖ ≤ 4 := by rw [hn]; exact (div_le_iff₀ ha).mpr (by nlinarith)
  obtain ⟨hl, hu'⟩ := hb (a⁻¹ • τ) u ht1 ht4 hu
  have hs := physicalInverseJacobian_scale a (a⁻¹ • τ) u (fiberParameterBall_denominator hu)
  rw [smul_inv_smul₀ ha.ne'] at hs
  rw [hs, abs_mul, abs_of_pos (pow_pos ha _)]
  constructor
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hl (pow_nonneg ha.le _)
  · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hu' (pow_nonneg ha.le _)

end OAI.Analysis.Calculus.Current
end
end WrapFile0571

noncomputable section WrapFile0572
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem openFiberParameterBall_finite (d : ℕ) :
    volume (OAI.Analysis.PDE.Green.openFiberParameterBall d) ≠ ⊤ :=
  ne_top_of_le_ne_top (OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d).measure_ne_top
    (measure_mono (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_imaginary_fiber_finite {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    volume {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} ≠ ⊤ := by
  have hc : ContinuousOn (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) (OAI.Analysis.Calculus.Current.fiberParameterBall d) := by
    intro u hu
    exact (OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).continuousAt.continuousWithinAt
  rw [← OAI.Analysis.PDE.Green.physicalFiberInverse_image_open_ball a τ ha ht]
  exact ne_top_of_le_ne_top ((OAI.Analysis.Calculus.Current.isCompact_fiberParameterBall d).image_of_continuousOn hc).measure_ne_top
    (measure_mono (image_mono (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_imaginary_fiber_volume_upper (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a →
      volume.real {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} ≤
        C * a ^ (2 * (d + 1)) := by
  obtain ⟨c, C, hc, hC, hb⟩ := OAI.Analysis.Calculus.Current.physicalInverseJacobian_small_time_bounds d
  refine ⟨C * (volume.real (OAI.Analysis.PDE.Green.openFiberParameterBall d) + 1), by positivity, ?_⟩
  intro a τ ha ht ht'
  let : IsFiniteMeasure (volume.restrict (OAI.Analysis.PDE.Green.openFiberParameterBall d)) :=
    isFiniteMeasure_restrict.mpr (openFiberParameterBall_finite d)
  have he := OAI.Analysis.PDE.Green.physical_fiber_integral_change (d := d) a τ ha ht (fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at he
  rw [he]
  have hle : (∫ u in OAI.Analysis.PDE.Green.openFiberParameterBall d, |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u|) ≤
      ∫ _u in OAI.Analysis.PDE.Green.openFiberParameterBall d, C * a ^ (2 * (d + 1)) := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      (integrable_const _)
    filter_upwards [ae_restrict_mem (OAI.Analysis.PDE.Green.isOpen_openFiberParameterBall d).measurableSet] with u hu
    exact (hb a τ u ha ht ht' (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d hu)).2
  simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at hle
  exact hle.trans (by nlinarith [pow_nonneg ha.le (2 * (d + 1))])

end OAI.Analysis.PDE.Concentration
end
end WrapFile0572

noncomputable section WrapFile0784
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_patch_volume_change {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {P : Set (Option (Fin d) → ℂ)}
    (hP : MeasurableSet P) (hsub : P ⊆ OAI.Analysis.Calculus.Current.fiberParameterBall d) :
    volume.real (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' P) =
      ∫ u in P, |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u| := by
  have hd : ∀ u ∈ P, HasFDerivWithinAt (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ)
      (fderiv ℝ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ) u) P u := by
    intro u hu
    exact (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ u
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator (hsub hu))).restrict_scalars ℝ).differentiableAt
        (by norm_num)).hasFDerivAt.hasFDerivWithinAt
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume hP hd
    ((OAI.Analysis.PDE.Green.physicalFiberInverse_injOn_parameter_ball a τ ha ht).mono hsub) (fun _ => (1 : ℝ))
  simpa only [OAI.Analysis.Calculus.Current.physicalInverseJacobian, smul_eq_mul, mul_one, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul] using he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_patch_volume_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ), 0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a →
      ∀ (P : Set (Option (Fin d) → ℂ)), IsCompact P → P ⊆ OAI.Analysis.Calculus.Current.fiberParameterBall d →
      c * a ^ (2 * (d + 1)) * volume.real P ≤ volume.real (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' P) := by
  obtain ⟨c, C, hc, hC, hb⟩ := OAI.Analysis.Calculus.Current.physicalInverseJacobian_small_time_bounds d
  refine ⟨c, hc, ?_⟩
  intro a τ ha ht ht' P hP hsub
  rw [physical_patch_volume_change a τ ha ht hP.measurableSet hsub]
  have hcont : ContinuousOn (fun u => |OAI.Analysis.Calculus.Current.physicalInverseJacobian a τ u|) P := by
    intro u hu
    exact ((OAI.Analysis.Calculus.Current.continuousAt_physicalInverseJacobian a τ u (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator (hsub hu))).comp
      (continuous_const.prodMk continuous_id).continuousAt).abs.continuousWithinAt
  have hi := hcont.integrableOn_compact (μ := volume) hP
  have hle := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => mul_nonneg hc.le (pow_nonneg ha.le _)) hi
    (by
      filter_upwards [ae_restrict_mem hP.measurableSet] with u hu
      exact (hb a τ u ha ht ht' (hsub hu)).1)
  simpa only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_comm] using hle

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def outputParameterPatch (d : ℕ) (γ : ℝ) : Set (Option (Fin d) → ℂ) :=
  Set.pi univ (fun i => Metric.closedBall 0 (i.elim (1 / 400) (fun _ => γ / (d + 1))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outputParameterPatch_mem {d : ℕ} {γ : ℝ} {u : Option (Fin d) → ℂ} :
    u ∈ outputParameterPatch d γ ↔
      ‖u none‖ ≤ 1 / 400 ∧ ∀ i, ‖u (some i)‖ ≤ γ / (d + 1) := by
  simp only [outputParameterPatch, Set.mem_pi, Set.mem_univ, forall_const,
    Option.forall, Metric.mem_closedBall, dist_zero_right, Option.elim]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_outputParameterPatch (d : ℕ) (γ : ℝ) :
    IsCompact (outputParameterPatch d γ) := isCompact_univ_pi fun _ => isCompact_closedBall _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outputParameterPatch_transverse_bound {d : ℕ} {γ : ℝ} (_ : 0 ≤ γ)
    {u : Option (Fin d) → ℂ} (hu : u ∈ outputParameterPatch d γ) :
    (∑ i : Fin d, ‖u (some i)‖ ^ 2) ≤ γ ^ 2 := by
  have hb := (outputParameterPatch_mem.mp hu).2
  have hs : (∑ i : Fin d, ‖u (some i)‖ ^ 2) ≤ (d : ℝ) * (γ / (d + 1)) ^ 2 := by
    have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using he
  apply hs.trans
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((d : ℝ) + 1) ^ 2)).mpr
  have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (sq_nonneg γ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outputParameterPatch_subset {d : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) :
    outputParameterPatch d γ ⊆ OAI.Analysis.PDE.Green.openFiberParameterBall d := by
  intro u hu
  have hn := (outputParameterPatch_mem.mp hu).1
  have ht := outputParameterPatch_transverse_bound hγ hu
  change (∑ i, ‖u i‖ ^ 2) < (1 / 100 : ℝ)
  rw [Fintype.sum_option]
  nlinarith [norm_nonneg (u none)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outputParameterPatch_volume (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume.real (outputParameterPatch d γ) =
      ((1 / 400 : ℝ) ^ 2 * Real.pi) * ((γ / (d + 1)) ^ 2 * Real.pi) ^ d := by
  unfold Measure.real outputParameterPatch
  rw [volume_pi_pi, Fintype.prod_option]
  simp only [Complex.volume_closedBall, Option.elim, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 400),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ γ / ((d : ℝ) + 1))]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outputParameterPatch_volume_scale (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume.real (outputParameterPatch d γ) =
      ((1 / 400 : ℝ) ^ 2 * Real.pi * (Real.pi / (d + 1) ^ 2) ^ d) * γ ^ (2 * d) := by
  rw [outputParameterPatch_volume d hγ]
  have he : ((γ / (d + 1)) ^ 2 * Real.pi) ^ d =
      γ ^ (2 * d) * (Real.pi / (d + 1) ^ 2) ^ d := by
    rw [show (γ / (d + 1)) ^ 2 * Real.pi = γ ^ 2 * (Real.pi / (d + 1) ^ 2) by rw [div_pow]; ring,
      mul_pow, ← pow_mul]
  rw [he]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalOutputPatch {d : ℕ} (a : ℝ) (τ : ℂ) (γ : ℝ) : Set (Option (Fin d) → ℂ) :=
  OAI.Analysis.Calculus.Current.physicalFiberInverse a τ '' outputParameterPatch d γ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalOutputPatch_subset {d : ℕ} (a : ℝ) (τ : ℂ) (γ : ℝ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) :
    physicalOutputPatch (d := d) a τ γ ⊆ {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q < 0} := by
  rw [← OAI.Analysis.PDE.Green.physicalFiberInverse_image_open_ball a τ ha ht]
  exact Set.image_mono (outputParameterPatch_subset hγ hγ1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalOutputPatch_volume_lower (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (a : ℝ) (τ : ℂ) (γ : ℝ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → 0 ≤ γ → γ ≤ 1 / 100 →
      c * a ^ (2 * (d + 1)) * γ ^ (2 * d) ≤ volume.real (physicalOutputPatch (d := d) a τ γ) := by
  obtain ⟨c, hc, hb⟩ := physical_patch_volume_lower d
  let v : ℝ := (1 / 400 : ℝ) ^ 2 * Real.pi * (Real.pi / (d + 1) ^ 2) ^ d
  have hv : 0 < v := by dsimp only [v]; positivity
  refine ⟨c * v, mul_pos hc hv, ?_⟩
  intro a τ γ ha ht ht' hγ hγ1
  have hh := hb a τ ha ht ht' (outputParameterPatch d γ) (isCompact_outputParameterPatch d γ)
    ((outputParameterPatch_subset hγ hγ1).trans (OAI.Analysis.PDE.Green.openFiberParameterBall_subset d))
  rw [outputParameterPatch_volume_scale d hγ] at hh
  change c * a ^ (2 * (d + 1)) * (v * γ ^ (2 * d)) ≤ _ at hh
  calc
    _ = c * a ^ (2 * (d + 1)) * (v * γ ^ (2 * d)) := by ring
    _ ≤ _ := hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem output_patch_scale (d : ℕ) (h : ℝ) {L : ℝ} (hL : 0 < L) :
    (h * L) ^ (2 * (d + 1)) * ((Real.sqrt L)⁻¹) ^ (2 * d) =
      h ^ (2 * (d + 1)) * L ^ (d + 2) := by
  rw [mul_pow, inv_pow, pow_mul (Real.sqrt L) 2 d, Real.sq_sqrt hL.le]
  rw [show 2 * (d + 1) = d + (d + 2) by omega, pow_add]
  field_simp
  rw [pow_add]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalOutputPatch_volume_semiclassical (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h L : ℝ) (τ : ℂ), 0 < h → 10000 ≤ L →
      h * L ≤ ‖τ‖ → ‖τ‖ ≤ 4 * (h * L) →
      c * h ^ (2 * (d + 1)) * L ^ (d + 2) ≤
        volume.real (physicalOutputPatch (d := d) (h * L) τ (Real.sqrt L)⁻¹) := by
  obtain ⟨c, hc, hb⟩ := physicalOutputPatch_volume_lower d
  refine ⟨c, hc, ?_⟩
  intro h L τ hh hL ht ht'
  have hL0 : 0 < L := by linarith
  have hs : 100 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL0.le]
    norm_num
    linarith
  have hγ : (Real.sqrt L)⁻¹ ≤ (1 / 100 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hs
  have ho := hb (h * L) τ (Real.sqrt L)⁻¹ (mul_pos hh hL0) ht ht'
    (inv_nonneg.mpr (Real.sqrt_nonneg _)) hγ
  rw [mul_assoc c, output_patch_scale d h hL0, ← mul_assoc] at ho
  exact ho

end OAI.Analysis.PDE.Concentration
end
end WrapFile0784

noncomputable section WrapFile0786
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transverse_sum_sq_bound {d : ℕ} {v : Fin d → ℂ} {r : ℝ}
    (hb : ∀ i, ‖v i‖ ≤ r / (d + 1)) : (∑ i, ‖v i‖ ^ 2) ≤ r ^ 2 := by
  have hs : (∑ i, ‖v i‖ ^ 2) ≤ (d : ℝ) * (r / (d + 1)) ^ 2 := by
    have he := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (hb i) 2)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using he
  apply hs.trans
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((d : ℝ) + 1) ^ 2)).mpr
  have hd : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (sq_nonneg r)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem outputParameterPatch_stable {d : ℕ} {γ : ℝ}
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) {u v : Option (Fin d) → ℂ}
    (hu : u ∈ outputParameterPatch d γ)
    (hclose : ‖v - u‖ ≤ γ / (4 * ((d : ℝ) + 1))) :
    ‖v none‖ ≤ 1 / 100 ∧ (∑ i : Fin d, ‖v (some i)‖ ^ 2) ≤ 4 * γ ^ 2 ∧
      v ∈ OAI.Analysis.PDE.Green.openFiberParameterBall d := by
  have hnorm (i : Option (Fin d)) : ‖v i‖ ≤ ‖u i‖ + ‖v - u‖ := by
    calc
      _ = ‖(v i - u i) + u i‖ := by rw [sub_add_cancel]
      _ ≤ ‖v i - u i‖ + ‖u i‖ := norm_add_le _ _
      _ ≤ ‖v - u‖ + ‖u i‖ := by
        have he : ‖v i - u i‖ ≤ ‖v - u‖ := norm_le_pi_norm (v - u) i
        linarith
      _ = _ := add_comm _ _
  have hden : 0 < (d : ℝ) + 1 := by positivity
  have hsmall : γ / (4 * ((d : ℝ) + 1)) ≤ 1 / 400 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hden)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hsmaller : γ / (4 * ((d : ℝ) + 1)) ≤ γ / ((d : ℝ) + 1) := by
    apply div_le_div_of_nonneg_left hγ hden
    nlinarith
  have hn : ‖v none‖ ≤ 1 / 100 := by
    have := (outputParameterPatch_mem.mp hu).1
    linarith [hnorm none, hclose.trans hsmall]
  have hv : ∀ i : Fin d, ‖v (some i)‖ ≤ (2 * γ) / ((d : ℝ) + 1) := by
    intro i
    have hi := (outputParameterPatch_mem.mp hu).2 i
    have hm := hnorm (some i)
    have hh := hclose.trans hsmaller
    rw [mul_div_assoc]
    linarith
  have hs : (∑ i : Fin d, ‖v (some i)‖ ^ 2) ≤ 4 * γ ^ 2 := by
    have he := transverse_sum_sq_bound hv
    nlinarith
  refine ⟨hn, hs, ?_⟩
  change (∑ i, ‖v i‖ ^ 2) < (1 / 100 : ℝ)
  rw [Fintype.sum_option]
  nlinarith [norm_nonneg (v none)]

end OAI.Analysis.PDE.Concentration
end
end WrapFile0786

noncomputable section WrapFile0787
noncomputable section
namespace OAI.Analysis.PDE.Concentration

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem output_log_threshold (d : ℕ) {δ C D : ℝ}
    (hδ : 0 < δ) (hC : 0 < C) (hD : 0 < D) :
    ∃ L₀ : ℝ, 10000 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      0 < L ∧ (Real.sqrt L)⁻¹ ≤ 1 / 100 ∧ D ≤ L * δ ∧
        C * D / L ≤ (Real.sqrt L)⁻¹ / (4 * ((d : ℝ) + 1)) := by
  let Q := 4 * ((d : ℝ) + 1) * C * D
  let L₀ := max 10000 (max (D / δ) (Q ^ 2))
  refine ⟨L₀, le_max_left _ _, ?_⟩
  intro L hL
  have hLbig : 10000 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hLd : D / δ ≤ L := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hL
  have hLQ : Q ^ 2 ≤ L := (le_trans (le_max_right _ _) (le_max_right _ _)).trans hL
  have hs : 100 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by norm_num) hL0.le]
    norm_num
    exact hLbig
  have hgamma : (Real.sqrt L)⁻¹ ≤ (1 / 100 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) hs
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hQsqrt : Q ≤ Real.sqrt L := (Real.le_sqrt hQ hL0.le).mpr hLQ
  refine ⟨hL0, hgamma, (div_le_iff₀ hδ).mp hLd, ?_⟩
  have hn : 0 < 4 * ((d : ℝ) + 1) := by positivity
  have hsq := mul_le_mul_of_nonneg_right hQsqrt (Real.sqrt_nonneg L)
  rw [Real.mul_self_sqrt hL0.le] at hsq
  rw [show (Real.sqrt L)⁻¹ / (4 * ((d : ℝ) + 1)) =
      1 / (Real.sqrt L * (4 * ((d : ℝ) + 1))) by field_simp]
  apply (div_le_div_iff₀ hL0 (mul_pos (Real.sqrt_pos.mpr hL0) hn)).mpr
  dsimp only [Q] at hsq
  nlinarith

end OAI.Analysis.PDE.Concentration
end
end WrapFile0787
