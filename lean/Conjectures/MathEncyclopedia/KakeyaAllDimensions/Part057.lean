import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part042
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part048
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part049

noncomputable section WrapFile1264
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def halfspaceTest (n : ℕ) (k : Fin d) (φ : (Fin d→ℝ)→ℝ) (x : Fin d→ℝ) : ℝ :=
  halfspaceGapCutoff n (x k)*φ x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_halfspaceTest (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hφ : ContDiff ℝ 1 φ) : ContDiff ℝ 1 (halfspaceTest n k φ) :=
  (((contDiff_halfspaceGapCutoff n).of_le (by simp)).comp (contDiff_apply ℝ (fun _ => ℝ) k)).mul hφ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspaceTest_support (n : ℕ) (k : Fin d) (φ : (Fin d→ℝ)→ℝ) :
    tsupport (halfspaceTest n k φ)⊆{x|0<x k} := by
  have hs : tsupport (halfspaceTest n k φ)⊆{x | 1≤((n:ℝ)+1)*x k} := by
    have hcl : IsClosed {x : Fin d → ℝ | 1 ≤ ((n : ℝ) + 1) * x k} :=
      isClosed_le (continuous_const : Continuous fun _ : Fin d → ℝ => (1 : ℝ)) (continuous_const.mul (continuous_apply k))
    apply closure_minimal _ hcl
    intro x hx
    by_contra hnot
    apply hx
    change halfspaceGapCutoff n (x k)*φ x=0
    rw [halfspaceGapCutoff_zero (le_of_not_ge hnot),zero_mul]
  intro x hx
  have h := hs hx
  have hn : 0<(n:ℝ)+1 := by positivity
  change 1≤((n:ℝ)+1)*x k at h
  change 0<x k
  nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_halfspaceTest (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hs : HasCompactSupport φ) : HasCompactSupport (halfspaceTest n k φ) := hs.mul_left

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspaceTest_derivative (n : ℕ) (k : Fin d) {φ : (Fin d→ℝ)→ℝ}
    (hφ : ContDiff ℝ 1 φ) (x v : Fin d→ℝ) :
    fderiv ℝ (halfspaceTest n k φ) x v =
      halfspaceGapCutoff n (x k)*fderiv ℝ φ x v + halfspaceGapSlope n (x k)*v k*φ x := by
  have hc := (hasDerivAt_halfspaceGapCutoff n (x k)).comp_hasFDerivAt x
    (ContinuousLinearMap.proj k : (Fin d→ℝ)→L[ℝ] ℝ).hasFDerivAt
  have h := (hc.mul (hφ.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have he := congrArg (fun L : (Fin d→ℝ)→L[ℝ] ℝ ↦ L v) h
  change fderiv ℝ (halfspaceTest n k φ) x v = _ at he
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,Function.comp_apply] at he
  rw [he]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem abs_test_le_normal {φ : (Fin d→ℝ)→ℝ} (hφ : ContDiff ℝ 1 φ)
    (k : Fin d) (hzero : ∀x,x k=0→φ x=0) {L : ℝ} (hL : ∀x,‖fderiv ℝ φ x‖≤L)
    (x : Fin d→ℝ) : |φ x|≤L*|x k| := by
  let y := Function.update x k 0
  have hy : φ y=0 := hzero y (by simp [y])
  have he : x-y=x k • Pi.single k (1:ℝ) := by
    ext j
    by_cases hj : j=k
    · subst j
      simp [y]
    · simp [y,hj]
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z (_ : z∈(univ : Set (Fin d→ℝ))) ↦ hφ.differentiable one_ne_zero z)
    (fun z _ ↦ hL z) (convex_univ : Convex ℝ (univ : Set (Fin d→ℝ)))
    (mem_univ y) (mem_univ x)
  rw [hy,sub_zero,he,norm_smul] at h
  simpa only [Pi.norm_single,norm_one,mul_one,Real.norm_eq_abs] using h

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1264

noncomputable section WrapFile1265
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

variable {d : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_weak_test
    (k : Fin d) (v : Fin d→ℝ) {u g : (Fin d→ℝ)→ℝ}
    (hu : Integrable u) (hg : Integrable g)
    (hd : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x|0<x k} v u g)
    (φ : (Fin d→ℝ)→ℝ) (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ)
    (hboundary : v k=0 ∨ ∀x,x k=0→φ x=0) :
    (∫ x in {x|0<x k},g x*φ x) = -(∫ x in {x|0<x k},u x*fderiv ℝ φ x v) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨D,hD⟩ := (hs.fderiv (𝕜:=ℝ)).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  have hD0 : 0≤D := (norm_nonneg _).trans (hD 0)
  obtain ⟨C,hC0,hC⟩ := exists_transition_derivative_bound
  have hnormal : ∃L:ℝ,0≤L ∧ ∀x,|v k*φ x|≤L*|x k| := by
    rcases hboundary with hv|hz
    · exact ⟨0,le_rfl,fun x ↦ by simp [hv]⟩
    · refine ⟨|v k| *D,mul_nonneg (abs_nonneg _) hD0,fun x ↦ ?_⟩
      rw [abs_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_test_le_normal hφ k hz hD x) (abs_nonneg _)
  obtain ⟨L,hL0,hL⟩ := hnormal
  have htest (n : ℕ) : (∫ x,g x*halfspaceTest n k φ x) =
      -(∫ x,u x*fderiv ℝ (halfspaceTest n k φ) x v) := by
    simpa only [RCLike.inner_apply,conj_trivial,mul_comm] using
      hd (halfspaceTest n k φ) (contDiff_halfspaceTest n k hφ)
        (hasCompactSupport_halfspaceTest n k hs) (halfspaceTest_support n k φ)
  have hnormtest (n : ℕ) (x : Fin d→ℝ) : |halfspaceTest n k φ x|≤B := by
    rw [halfspaceTest,abs_mul,abs_of_nonneg (halfspaceGapCutoff_nonneg n (x k))]
    exact (mul_le_of_le_one_left (abs_nonneg _) (halfspaceGapCutoff_le_one n (x k))).trans (hB x)
  have hnormder (n : ℕ) (x : Fin d→ℝ) :
      |fderiv ℝ (halfspaceTest n k φ) x v|≤D*‖v‖+2*C*L := by
    rw [halfspaceTest_derivative n k hφ]
    apply (abs_add_le _ _).trans
    apply add_le_add
    · rw [abs_mul,abs_of_nonneg (halfspaceGapCutoff_nonneg n (x k))]
      apply (mul_le_of_le_one_left (abs_nonneg _) (halfspaceGapCutoff_le_one n (x k))).trans
      exact ((fderiv ℝ φ x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hD x) (norm_nonneg _))
    · rw [mul_assoc]
      exact halfspaceGapSlope_mul_bound hC0 hL0 hC n (x k) (v k*φ x) (hL x)
  let H : Set (Fin d→ℝ) := {x|0<x k}
  have hHm : MeasurableSet H := measurableSet_lt measurable_const (measurable_pi_apply k)
  have hvlim (x : Fin d→ℝ) : Tendsto (fun n ↦ halfspaceTest n k φ x) atTop (𝓝 (H.indicator φ x)) := by
    have h := (halfspaceGapCutoff_tendsto (x k)).mul_const (φ x)
    simpa only [halfspaceTest,H,indicator,Set.mem_ofPred_eq,ite_mul,one_mul,zero_mul] using h
  have hdlim (x : Fin d→ℝ) : Tendsto (fun n ↦ fderiv ℝ (halfspaceTest n k φ) x v) atTop
      (𝓝 (H.indicator (fun y ↦ fderiv ℝ φ y v) x)) := by
    have heq : (fun n ↦ fderiv ℝ (halfspaceTest n k φ) x v) =ᶠ[atTop]
        (fun n ↦ halfspaceGapCutoff n (x k)*fderiv ℝ φ x v) := by
      filter_upwards [halfspaceGapSlope_eventually_zero (x k)] with n hn
      simp [halfspaceTest_derivative n k hφ,hn]
    apply Tendsto.congr' heq.symm
    have h := (halfspaceGapCutoff_tendsto (x k)).mul_const (fderiv ℝ φ x v)
    simpa only [H,indicator,Set.mem_ofPred_eq,ite_mul,one_mul,zero_mul] using h
  have hleft : Tendsto (fun n ↦ ∫ x,g x*halfspaceTest n k φ x) atTop
      (𝓝 (∫ x in H,g x*φ x)) := by
    rw [← integral_indicator hHm]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖g x‖*B)
    · intro n
      exact hg.aestronglyMeasurable.mul (contDiff_halfspaceTest n k hφ).continuous.aestronglyMeasurable
    · exact hg.norm.mul_const B
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hnormtest n x) (norm_nonneg _)
    · filter_upwards with x
      have h := (hvlim x).const_mul (g x)
      by_cases hx : x∈H <;> simpa [indicator,hx] using h
  have hright : Tendsto (fun n ↦ ∫ x,u x*fderiv ℝ (halfspaceTest n k φ) x v) atTop
      (𝓝 (∫ x in H,u x*fderiv ℝ φ x v)) := by
    rw [← integral_indicator hHm]
    apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖u x‖*(D*‖v‖+2*C*L))
    · intro n
      exact hu.aestronglyMeasurable.mul
        (((contDiff_halfspaceTest n k hφ).continuous_fderiv one_ne_zero).clm_apply
          continuous_const).aestronglyMeasurable
    · exact hu.norm.mul_const _
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hnormder n x) (norm_nonneg _)
    · filter_upwards with x
      have h := (hdlim x).const_mul (u x)
      by_cases hx : x∈H <;> simpa [indicator,hx] using h
  exact tendsto_nhds_unique hleft (hright.neg.congr fun n ↦ (htest n).symm)

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1265

noncomputable section WrapFile1266
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectionExtension (k : Fin d) (a c : Fin N → ℝ)
    (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  {y | 0 < y k}.indicator u x +
    ∑ j, {y | y k < 0}.indicator (fun y ↦ c j * u (normalScale k (a j) y)) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionExtension_eq (k : Fin d) (a c : Fin N → ℝ)
    (u : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : 0 < x k) :
    reflectionExtension k a c u x = u x := by
  simp [reflectionExtension, hx, not_lt.mpr hx.le]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_reflectionExtension (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u : (Fin d → ℝ) → ℝ} {p : ENNReal}
    (hu : MemLp u p volume) : MemLp (reflectionExtension k a c u) p volume := by
  have hpos : MeasurableSet {x : Fin d → ℝ | 0 < x k} :=
    measurableSet_lt measurable_const (measurable_pi_apply k)
  have hneg : MeasurableSet {x : Fin d → ℝ | x k < 0} :=
    measurableSet_lt (measurable_pi_apply k) measurable_const
  exact (hu.indicator hpos.nullMeasurableSet).add (memLp_finsetSum _ (fun j _ ↦
    ((memLp_normalScale k (ha j) hu).const_mul (c j)).indicator hneg.nullMeasurableSet))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_reflectionExtension (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) : Integrable (reflectionExtension k a c u) := by
  exact memLp_one_iff_integrable.mp (memLp_reflectionExtension k a c ha
    (memLp_one_iff_integrable.mpr hu))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_mul_compact_test {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    Integrable (fun x ↦ u x * φ x) := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuous hφ
  apply (hu.norm.mul_const B).mono' (hu.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
  exact ae_of_all _ (fun x ↦ by
    change ‖u x * φ x‖ ≤ ‖u x‖ * B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_normalScale (k : Fin d) {a : ℝ} (ha : a ≠ 0)
    {φ : (Fin d → ℝ) → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (fun x ↦ φ (normalScale k a x)) := by
  apply HasCompactSupport.intro (K := normalScale k a⁻¹ '' tsupport φ)
    (hs.isCompact.image (normalScale k a⁻¹).continuous)
  intro x hx
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  apply hx
  refine ⟨normalScale k a x, hm, ?_⟩
  simp [normalScale_comp, ha]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_reflectionExtension_mul (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j < 0) {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    (∫x, reflectionExtension k a c u x * φ x) =
      (∫x in {x | 0 < x k}, u x * φ x) +
      ∑j, c j * |(a j)⁻¹| *
        (∫x in {x | 0 < x k}, u x * φ (normalScale k (a j)⁻¹ x)) := by
  have hpos : MeasurableSet {x : Fin d → ℝ | 0 < x k} :=
    measurableSet_lt measurable_const (measurable_pi_apply k)
  have hneg : MeasurableSet {x : Fin d → ℝ | x k < 0} :=
    measurableSet_lt (measurable_pi_apply k) measurable_const
  have hi0 := (integrable_mul_compact_test hu hφ hs).indicator hpos
  have hi (j : Fin N) := ((integrable_mul_compact_test
    (integrable_normalScale k (ha j).ne hu) hφ hs).const_mul (c j)).indicator hneg
  have heq (x : Fin d → ℝ) : reflectionExtension k a c u x * φ x =
      {x | 0 < x k}.indicator (fun x ↦ u x * φ x) x +
      ∑j, {x | x k < 0}.indicator (fun x ↦ c j * (u (normalScale k (a j) x) * φ x)) x := by
    simp only [reflectionExtension, add_mul, Finset.sum_mul]
    congr 1
    · by_cases hx : 0 < x k <;> simp [hx]
    · apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x k < 0 <;> simp [hx, mul_assoc]
  simp_rw [heq]
  rw [integral_add hi0 (MeasureTheory.integrable_finsetSum _ (fun j _ ↦ hi j)),
    MeasureTheory.integral_finsetSum _ (fun j _ ↦ hi j), integral_indicator hpos]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_indicator hneg, integral_const_mul,
    setIntegral_normalScale_negative k (ha j)]
  ring

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1266

noncomputable section WrapFile1267
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (φ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  φ x + ∑j, c j * φ (normalScale k (a j)⁻¹ x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    {φ : (Fin d → ℝ) → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (reflectionTest k a c φ) :=
  hφ.add (ContDiff.sum (fun j _ ↦ contDiff_const.mul (hφ.comp (normalScale k (a j)⁻¹).contDiff)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {φ : (Fin d → ℝ) → ℝ} (hs : HasCompactSupport φ) :
    HasCompactSupport (reflectionTest k a c φ) := by
  have ht (s : Finset (Fin N)) : HasCompactSupport
      (fun x ↦ ∑j ∈ s, c j * φ (normalScale k (a j)⁻¹ x)) := by
    induction s using Finset.induction_on with
    | empty =>
      apply HasCompactSupport.intro (K := ∅) isCompact_empty
      intro x hx
      simp
    | @insert j s hj ih =>
      have hjc : HasCompactSupport (fun x ↦ c j * φ (normalScale k (a j)⁻¹ x)) :=
        (hasCompactSupport_normalScale k (inv_ne_zero (ha j)) hs).mul_left
      convert hjc.add ih using 1
      funext x
      simp only [Finset.sum_insert hj, Pi.add_apply]
  exact hs.add (ht Finset.univ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionTest_derivative (k i : Fin d) (a c : Fin N → ℝ)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (x : Fin d → ℝ) :
    fderiv ℝ (reflectionTest k a c φ) x (Pi.single i 1) =
      reflectionTest k a (fun j ↦ c j * (if i = k then (a j)⁻¹ else 1))
        (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) x := by
  have hd := hφ.differentiable one_ne_zero
  have hs (j : Fin N) : HasFDerivAt
      (fun y ↦ c j * φ (normalScale k (a j)⁻¹ y))
      (c j • ((fderiv ℝ φ (normalScale k (a j)⁻¹ x)).comp
        (normalScale k (a j)⁻¹))) x :=
    ((hd _).hasFDerivAt.comp x (normalScale k (a j)⁻¹).hasFDerivAt).const_mul (c j)
  have he := ((hd x).hasFDerivAt.add (HasFDerivAt.sum (u := Finset.univ) (fun j _ ↦ hs j))).fderiv
  have hf : (φ + ∑j, fun y ↦ c j * φ (normalScale k (a j)⁻¹ y)) =
      reflectionTest k a c φ := by
    funext y
    simp [reflectionTest]
  rw [hf] at he
  rw [he]
  simp only [reflectionTest, add_apply, sum_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    normalScale_single, map_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_mul_reflectionTest (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u φ : (Fin d → ℝ) → ℝ}
    (hu : Integrable u) (hφ : Continuous φ) (hs : HasCompactSupport φ) :
    (∫x in {x | 0 < x k}, u x * reflectionTest k a c φ x) =
      (∫x in {x | 0 < x k}, u x * φ x) +
      ∑j, c j * (∫x in {x | 0 < x k}, u x * φ (normalScale k (a j)⁻¹ x)) := by
  have hi0 : IntegrableOn (fun x ↦ u x * φ x) {x | 0 < x k} :=
    (integrable_mul_compact_test hu hφ hs).integrableOn
  have hi (j : Fin N) : IntegrableOn
      (fun x ↦ c j * (u x * φ (normalScale k (a j)⁻¹ x))) {x | 0 < x k} :=
    ((integrable_mul_compact_test hu
    (hφ.comp (normalScale k (a j)⁻¹).continuous)
    (hasCompactSupport_normalScale k (inv_ne_zero (ha j)) hs)).const_mul (c j)).integrableOn
  have he (x : Fin d → ℝ) : u x * reflectionTest k a c φ x =
      u x * φ x + ∑j, c j * (u x * φ (normalScale k (a j)⁻¹ x)) := by
    simp only [reflectionTest,mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_add hi0 (integrable_finsetSum _ (fun j _ ↦ hi j)),
    integral_finsetSum _ (fun j _ ↦ hi j)]
  simp_rw [integral_const_mul]

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1267

noncomputable section WrapFile1268
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

variable {d N : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflection_weight_cancel (k i : Fin d) {a : ℝ} (ha : a ≠ 0) (c : ℝ) :
    (c * (if i = k then a else 1) * |a⁻¹|) *
      (if i = k then a⁻¹ else 1) = c * |a⁻¹| := by
  by_cases hi : i = k
  · simp only [hi,ite_true]
    field_simp
  · simp [hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionTest_boundary (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j < 0) (hc : ∑j, c j = 1)
    (φ : (Fin d → ℝ) → ℝ) {x : Fin d → ℝ} (hx : x k = 0) :
    reflectionTest k a (fun j ↦ c j * a j * |(a j)⁻¹|) φ x = 0 := by
  have he (j : Fin N) : c j * a j * |(a j)⁻¹| = -c j := by
    rw [abs_of_neg (inv_neg''.mpr (ha j))]
    field_simp [(ha j).ne]
  simp only [reflectionTest,normalScale_on_boundary k _ hx,he,neg_mul,
    Finset.sum_neg_distrib,← Finset.sum_mul,hc,one_mul,add_neg_cancel]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasWeakDirectionalDerivative_reflection
    (k i : Fin d) (a c : Fin N → ℝ) (ha : ∀j, a j < 0)
    (hc : i = k → ∑j, c j = 1)
    {u g : (Fin d → ℝ) → ℝ} (hu : Integrable u) (hg : Integrable g)
    (hd : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k} (Pi.single i 1) u g) :
    OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1)
      (reflectionExtension k a c u)
      (reflectionExtension k a (fun j ↦ c j * (if i = k then a j else 1)) g) := by
  intro φ hφ hs
  let c' : Fin N → ℝ := fun j ↦ c j * (if i = k then a j else 1)
  let b : Fin N → ℝ := fun j ↦ c' j * |(a j)⁻¹|
  let ψ := reflectionTest k a b φ
  have hψ : ContDiff ℝ 1 ψ := contDiff_reflectionTest k a b hφ
  have hψs : HasCompactSupport ψ :=
    hasCompactSupport_reflectionTest k a b (fun j ↦ (ha j).ne) hs
  have hbdy : (Pi.single i (1 : ℝ) : Fin d → ℝ) k = 0 ∨ ∀x, x k = 0 → ψ x = 0 := by
    by_cases hik : i = k
    · right
      intro x hx
      simpa only [ψ,b,c',hik,ite_true] using reflectionTest_boundary k a c ha (hc hik) φ hx
    · left
      simp [Ne.symm hik]
  have he := halfspace_weak_test k (Pi.single i 1) hu hg hd ψ hψ hψs hbdy
  have hder (x : Fin d → ℝ) : fderiv ℝ ψ x (Pi.single i 1) =
      reflectionTest k a (fun j ↦ c j * |(a j)⁻¹|)
        (fun y ↦ fderiv ℝ φ y (Pi.single i 1)) x := by
    rw [reflectionTest_derivative k i a b hφ]
    congr 2
    funext j
    exact reflection_weight_cancel k i (ha j).ne (c j)
  have hφd : Continuous (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφds : HasCompactSupport (fun x ↦ fderiv ℝ φ x (Pi.single i 1)) :=
    hs.fderiv_apply ℝ _
  simp_rw [hder] at he
  rw [integral_mul_reflectionTest k a b (fun j ↦ (ha j).ne) hg hφ.continuous hs,
    integral_mul_reflectionTest k a _ (fun j ↦ (ha j).ne) hu hφd hφds] at he
  simp only [RCLike.inner_apply,conj_trivial,mul_comm]
  simp_rw [mul_comm (φ _) (reflectionExtension k a _ g _)]
  rw [integral_reflectionExtension_mul k a _ ha hg hφ.continuous hs,
    integral_reflectionExtension_mul k a c ha hu hφd hφds]
  exact he

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1268

noncomputable section WrapFile1269
open Set Filter MeasureTheory
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

variable {d N : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectedSupport (k : Fin d) (a : Fin N → ℝ) (K : Set (Fin d → ℝ)) :
    Set (Fin d → ℝ) := K ∪ ⋃j, normalScale k (a j)⁻¹ '' K

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_reflectedSupport (k : Fin d) (a : Fin N → ℝ)
    {K : Set (Fin d → ℝ)} (hK : IsCompact K) : IsCompact (reflectedSupport k a K) :=
  hK.union (isCompact_iUnion (fun j ↦ hK.image (normalScale k (a j)⁻¹).continuous))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionExtension_zero_off (k : Fin d) (a c : Fin N → ℝ)
    (ha : ∀j, a j ≠ 0) {u : (Fin d → ℝ) → ℝ} {K : Set (Fin d → ℝ)}
    (hu : ∀ᵐx, x ∉ K → u x = 0) :
    ∀ᵐx, x ∉ reflectedSupport k a K → reflectionExtension k a c u x = 0 := by
  have htrans (j : Fin N) : ∀ᵐx, normalScale k (a j) x ∉ K →
      u (normalScale k (a j) x) = 0 := (normalScale_quasiMeasurePreserving k (ha j)).ae hu
  have hall : ∀ᵐx, ∀j, normalScale k (a j) x ∉ K →
      u (normalScale k (a j) x) = 0 := by
    exact ae_all_iff.mpr htrans
  filter_upwards [hu, hall] with x hx ht
  intro hnot
  have hxK : x ∉ K := fun h ↦ hnot (Or.inl h)
  have hj (j : Fin N) : normalScale k (a j) x ∉ K := by
    intro h
    apply hnot
    right
    apply mem_iUnion.mpr
    refine ⟨j,normalScale k (a j) x,h,?_⟩
    simp [normalScale_comp,ha j]
  simp only [reflectionExtension]
  have hz := hx hxK
  have ht0 (j : Fin N) := ht j (hj j)
  simp [indicator_apply,hz,ht0]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_of_memLp_two_compact_support_pi {u : (Fin d → ℝ) → ℝ}
    (hu : MemLp u 2) {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    (hs : ∀ᵐx, x ∉ K → u x = 0) : Integrable u := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hi : IntegrableOn u K := (hu.restrict K).integrable (by norm_num)
  have he : u =ᵐ[volume] K.indicator u := by
    filter_upwards [hs] with x hx
    by_cases h : x ∈ K
    · simp [h]
    · simp [h,hx h]
  exact (hi.integrable_indicator hK.measurableSet).congr he.symm

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1269

noncomputable section WrapFile1270
open Set Filter MeasureTheory
noncomputable section
namespace OAI.Analysis.Normed.Function.Sobolev

open OAI.Analysis.PDE.Weak

variable {d : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectionFamilyWeight (N : ℕ) (k : Fin d) (α : List (Fin d)) (j : Fin N) : ℝ :=
  reflectionCoefficient N j * reflectionNode j ^ α.count k

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionFamilyWeight_cons (N : ℕ) (k i : Fin d) (α : List (Fin d)) (j : Fin N) :
    reflectionFamilyWeight N k (i :: α) j =
      reflectionFamilyWeight N k α j * (if i = k then reflectionNode j else 1) := by
  by_cases hi : i = k
  · subst i
    simp [reflectionFamilyWeight,pow_succ,mul_assoc]
  · simp [reflectionFamilyWeight,hi]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectionFamilyWeight_sum {N : ℕ} (k : Fin d) (α : List (Fin d))
    (hα : α.length < N) : ∑j, reflectionFamilyWeight N k α j = 1 := by
  apply reflectionCoefficient_moment
  exact lt_of_le_of_lt List.count_le_length hα

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reflectedDerivativeFamily (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d)) : (Fin d → ℝ) → ℝ :=
  reflectionExtension k reflectionNode (reflectionFamilyWeight N k α) (U α)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectedDerivativeFamily_eq (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    {x : Fin d → ℝ} (hx : 0 < x k) : reflectedDerivativeFamily N k U α x = U α x :=
  reflectionExtension_eq k _ _ _ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectedDerivativeFamily_memLp (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    (hU : MemLp (U α) 2) : MemLp (reflectedDerivativeFamily N k U α) 2 :=
  memLp_reflectionExtension k _ _ (fun j ↦ (reflectionNode_negative j).ne) hU

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectedDerivativeFamily_zero_off (N : ℕ) (k : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    {K : Set (Fin d → ℝ)} (hU : ∀ᵐx, x ∉ K → U α x = 0) :
    ∀ᵐx, x ∉ reflectedSupport k (@reflectionNode N) K →
      reflectedDerivativeFamily N k U α x = 0 :=
  reflectionExtension_zero_off k _ _ (fun j ↦ (reflectionNode_negative j).ne) hU

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reflectedDerivativeFamily_weakDerivative (N : ℕ) (k i : Fin d)
    (U : List (Fin d) → (Fin d → ℝ) → ℝ) (α : List (Fin d))
    (hα : α.length < N) (hUi : Integrable (U α)) (hVi : Integrable (U (i :: α)))
    (hD : OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivativeOn volume {x | 0 < x k}
      (Pi.single i 1) (U α) (U (i :: α))) :
    OAI.Analysis.PDE.Weak.HasWeakDirectionalDerivative volume (Pi.single i 1)
      (reflectedDerivativeFamily N k U α) (reflectedDerivativeFamily N k U (i :: α)) := by
  have h := hasWeakDirectionalDerivative_reflection k i reflectionNode
    (reflectionFamilyWeight N k α) reflectionNode_negative
    (fun _ ↦ reflectionFamilyWeight_sum k α hα) hUi hVi hD
  have hw : (fun j ↦ reflectionFamilyWeight N k α j *
      (if i = k then reflectionNode j else 1)) = reflectionFamilyWeight N k (i :: α) := by
    funext j
    exact (reflectionFamilyWeight_cons N k i α j).symm
  rw [hw] at h
  exact h

end OAI.Analysis.Normed.Function.Sobolev
end
end WrapFile1270

noncomputable section WrapFile1339
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_pointwise_schauder {m : ℕ} (hm : 3 ≤ m) {α ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ : EuclideanSpace ℝ (Fin m)) (hA₀ : OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀ = 1)
    (hPD : ∀ x ∈ ball x₀ ρ, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef)
    (heq : ∀ x ∈ ball x₀ ρ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    ∃ s > 0, ∃ C > 0, ∀ x ∈ ball x₀ s, ∀ y ∈ ball x₀ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  let K := 2 * ((m : ℝ) * m) * ‖poissonHolderOperator hm hα hα1 2‖
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨ε, hε, hεK⟩ := exists_pos_mul_lt (show (0 : ℝ) < 1 by norm_num) K
  obtain ⟨r, hr, hrρ, B, hBval, hBnorm, hBsupport⟩ :=
    exists_small_localized_difference hα hα1 hε (show 0 < ρ / 4 by positivity) A x₀
  have hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 2‖ < 1 := by
    calc
      _ = K * ‖B‖ := by dsimp only [K]; ring
      _ ≤ K * ε := mul_le_mul_of_nonneg_left hBnorm.le hK
      _ < 1 := hεK
  let φ := fun y : EuclideanSpace ℝ (Fin m) => x₀ + r • y
  have hnear (y : EuclideanSpace ℝ (Fin m)) (hy : ‖y‖ ≤ 2) : φ y ∈ ball x₀ ρ := by
    change ‖x₀ + r • y - x₀‖ < ρ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    calc
      _ ≤ r * 2 := mul_le_mul_of_nonneg_left hy hr.le
      _ < ρ := by linarith
  have hBPD (y : EuclideanSpace ℝ (Fin m)) : (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y).PosDef := by
    rw [hBval]
    simp only [dilatedDifference, hA₀]
    apply posDef_identity_cutoff _ (radialCutoff_nonneg 1 y) (radialCutoff_le_one 1 y)
    intro hy
    apply hPD _ (hnear y ?_)
    by_contra hh
    exact hy (radialCutoff_zero zero_lt_one (by linarith [lt_of_not_ge hh]))
  let χ : EuclideanSpace ℝ (Fin m) → ℝ := radialCutoff (1 / 4)
  have hχ : ContDiff ℝ 3 χ := (contDiff_radialCutoff _).of_le (by simp)
  have hχc : HasCompactSupport χ := hasCompactSupport_radialCutoff (by norm_num)
  have hχnorm (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ Function.support χ) : ‖y‖ ≤ 1 / 2 := by
    change χ y ≠ 0 at hy
    by_contra hh
    exact hy (radialCutoff_zero (show (0 : ℝ) < 1 / 4 by norm_num) (by linarith [lt_of_not_ge hh]))
  have hχR : tsupport χ ⊆ closedBall 0 2 := by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    simp only [mem_closedBall, dist_zero_right]
    linarith [hχnorm y hy]
  let v := fun y => u (φ y)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add (contDiff_id.const_smul r))
  let G : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α := r ^ 2 • holderAffinePullback hα.le F x₀ r
  have hveq (y) (hy : y ∈ Function.support χ) :
      nondivergenceOperator (fun z => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B z) v y = OAI.Analysis.Normed.Function.Holder.HolderMap.value G y := by
    have hBid : 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y = OAI.Analysis.Normed.Function.Holder.HolderMap.value A (φ y) := by
      rw [hBval, radialCutoff_one zero_lt_one (by linarith [hχnorm y hy]), one_smul]
      simp only [dilatedDifference, hA₀, sub_sub_cancel]
      rfl
    calc
      _ = nondivergenceOperator (fun z => OAI.Analysis.Normed.Function.Holder.HolderMap.value A (φ z)) v y := by
        exact congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => ∑ i, ∑ j,
          M i j * fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) hBid
      _ = r ^ 2 * nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (φ y) := nondivergence_dilate _ u hu x₀ y r
      _ = r ^ 2 * OAI.Analysis.Normed.Function.Holder.HolderMap.value F (φ y) := by rw [heq _ (hnear y (by linarith [hχnorm y hy]))]
      _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value G y := rfl
  obtain ⟨C, hC, hh⟩ := local_small_coefficient_holder hm hα hα1 B hBsupport hsmall hBPD
    G χ v hχ hχc hχR hv hveq (ball 0 (1 / 4)) isOpen_ball (by
      intro y hy
      exact radialCutoff_one (by norm_num)
        (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)))
  obtain ⟨D, hD, hhD⟩ := hessian_holder_of_dilate u hu x₀ hr (show (0 : ℝ) < 1 / 4 by norm_num) hC hh
  exact ⟨r * (1 / 4), by positivity, D, hD, hhD⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1339

noncomputable section WrapFile1340
noncomputable section
open Set Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sum_four_exchange {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : ι → ι → κ → κ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bilinear_matrix_congruence {m : ℕ}
    (H : EuclideanHessian m) (A P : Matrix (Fin m) (Fin m) ℝ) :
    (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ k, ∑ l, (P * A * P.transpose) k l *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  have he : (∑ i, ∑ j, A i j * H
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single i 1))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) P (EuclideanSpace.single j 1))) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j * (P k i * P l j *
        H (EuclideanSpace.single k 1) (EuclideanSpace.single l 1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [euclidean_bilinear_expansion H]
    simp only [toEuclideanCLM_single, Finset.mul_sum]
  rw [he, sum_four_exchange]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def matrixCongruenceCLM {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => P * A * P.transpose
    map_add' := by intro A B; simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intro c A; simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem matrixCongruenceCLM_apply {m : ℕ} (P A : Matrix (Fin m) (Fin m) ℝ) :
    matrixCongruenceCLM P A = P * A * P.transpose := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nondivergence_comp_affine_matrix {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P : Matrix (Fin m) (Fin m) ℝ) (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator A (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      ∑ k, ∑ l, (P * A x * P.transpose) k l *
        fderiv ℝ (fderiv ℝ u) (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x)
          (EuclideanSpace.single k 1) (EuclideanSpace.single l 1) := by
  unfold nondivergenceOperator
  simp_rw [second_fderiv_comp_affine u hu]
  exact bilinear_matrix_congruence _ _ _

end OAI.Analysis.PDE.Schauder
end
end WrapFile1340

noncomputable section WrapFile1341
noncomputable section
open Set Metric Matrix
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderLinearAffinePullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}
    (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  let φ : C(E, E) := ⟨fun x => x₀ + L x, continuous_const.add L.continuous⟩
  let b : E →ᵇ F := (OAI.Analysis.Normed.Function.Holder.HolderMap.value f).compContinuous φ
  refine OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b (C := ‖f‖ * ‖L‖ ^ α) ?_
  intro x y
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L y)‖ ≤ _
  have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
  have h := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
  rw [dist_eq_norm, he] at h
  rw [dist_eq_norm]
  calc
    _ ≤ ‖f‖ * ‖L (x - y)‖ ^ α := h
    _ ≤ ‖f‖ * (‖L‖ * ‖x - y‖) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm _) hα) (norm_nonneg _)
    _ = _ := by rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem holderLinearAffinePullback_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderLinearAffinePullback hα f x₀ L) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrix_congruence_cancel {m : ℕ} (P Q A : Matrix (Fin m) (Fin m) ℝ)
    (hPQ : P * Q = 1) : P * (Q * A * Q.transpose) * P.transpose = A := by
  calc
    _ = (P * Q) * A * (P * Q).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = A := by rw [hPQ, Matrix.transpose_one, one_mul, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nondivergence_conjugated_affine {m : ℕ}
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (P Q : Matrix (Fin m) (Fin m) ℝ) (hPQ : P * Q = 1)
    (x₀ x : EuclideanSpace ℝ (Fin m)) :
    nondivergenceOperator
      (fun y => Q * A (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y) * Q.transpose)
      (fun y => u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P y)) x =
      nondivergenceOperator A u (x₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) P x) := by
  rw [nondivergence_comp_affine_matrix _ u hu P]
  simp only [matrix_congruence_cancel P Q _ hPQ, nondivergenceOperator]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_normalization_matrices {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (P Q : Matrix (Fin m) (Fin m) ℝ),
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 := by
  obtain ⟨L, hL, _⟩ := exists_elliptic_normalization A hA
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.toContinuousLinearMap
  let Q := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.symm.toContinuousLinearMap
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hQ : Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hPQ : P * Q = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) Q = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hQP : Q * P = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) Q * Matrix.toEuclideanCLM (𝕜 := ℝ) P = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hAeq : A = P * P.transpose := by
    rw [← hL, ← hP, linearEllipticMatrix_toEuclideanCLM]
  refine ⟨L, P, Q, hP, hQ, hPQ, hQP, ?_⟩
  rw [hAeq]
  calc
    _ = (Q * P) * (Q * P).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hQP, Matrix.transpose_one, mul_one]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1341

noncomputable section WrapFile1342
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_holder_of_affine {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) {s α C : ℝ}
    (hs : 0 < s) (hα : 0 ≤ α) (hC : 0 < C)
    (hh : ∀ x ∈ ball 0 s, ∀ y ∈ ball 0 s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ r > 0, ∃ D > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ D * ‖x - y‖ ^ α := by
  let N := ‖L.symm.toContinuousLinearMap‖
  have hN : 0 ≤ N := norm_nonneg _
  let r := s / (N + 1)
  have hr : 0 < r := div_pos hs (by positivity)
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ r) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < r := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ N * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * r := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by dsimp only [r]; field_simp
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  let D := C * N ^ 2 * N ^ α + 1
  have hDpos : 0 < D := by dsimp only [D]; positivity
  refine ⟨r, hr, D, hDpos, ?_⟩
  intro x hx y hy
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact L.symm.toContinuousLinearMap.le_opNorm _
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ * N ^ 2 := hnorm
    _ ≤ (C * ‖inv x - inv y‖ ^ α) * N ^ 2 :=
      mul_le_mul_of_nonneg_right (hh _ (hinv x hx) _ (hinv y hy)) (sq_nonneg _)
    _ ≤ (C * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = (C * N ^ 2 * N ^ α) * ‖x - y‖ ^ α := by
      rw [Real.mul_rpow hN (norm_nonneg _)]
      ring
    _ ≤ D * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith)
      (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1342

noncomputable section WrapFile1343
noncomputable section
open Set Metric Matrix
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem posDef_congruence_of_inverse {m : ℕ}
    (P Q A : Matrix (Fin m) (Fin m) ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hA : A.PosDef) : (Q * A * Q.transpose).PosDef := by
  have hQ : IsUnit Q := ⟨⟨Q, P, hQP, hPQ⟩, rfl⟩
  have hs : star Q = Q.transpose := by ext i j; rfl
  simpa only [hs] using (hQ.posDef_star_right_conjugate_iff (x := A)).mpr hA

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem elliptic_pointwise_schauder {m : ℕ} (hm : 3 ≤ m) {α ρ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (hPD : ∀ x ∈ ball x₀ ρ, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef)
    (heq : ∀ x ∈ ball x₀ ρ, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) :
    ∃ s > 0, ∃ C > 0, ∀ x ∈ ball x₀ s, ∀ y ∈ ball x₀ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  have hA₀ : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x₀).PosDef := hPD x₀ (by simpa using hρ)
  obtain ⟨L, P, Q, hP, hQ, hPQ, hQP, hQA⟩ := exists_normalization_matrices _ hA₀
  let φ := fun y : EuclideanSpace ℝ (Fin m) => x₀ + L y
  let ρ' := ρ / (‖L.toContinuousLinearMap‖ + 1)
  have hρ' : 0 < ρ' := div_pos hρ (by positivity)
  have hnear (y : EuclideanSpace ℝ (Fin m)) (hy : y ∈ ball 0 ρ') : φ y ∈ ball x₀ ρ := by
    have hy' : ‖y‖ < ρ' := by simpa only [mem_ball, dist_zero_right] using hy
    change ‖x₀ + L y - x₀‖ < ρ
    rw [add_sub_cancel_left]
    calc
      _ ≤ ‖L.toContinuousLinearMap‖ * ‖y‖ := L.toContinuousLinearMap.le_opNorm y
      _ ≤ (‖L.toContinuousLinearMap‖ + 1) * ‖y‖ := by nlinarith [norm_nonneg y]
      _ < (‖L.toContinuousLinearMap‖ + 1) * ρ' :=
        mul_lt_mul_of_pos_left hy' (by positivity)
      _ = ρ := by dsimp only [ρ']; field_simp
  let A' := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (matrixCongruenceCLM Q)
    (holderLinearAffinePullback hα.le A x₀ L.toContinuousLinearMap)
  let F' := holderLinearAffinePullback hα.le F x₀ L.toContinuousLinearMap
  let v := fun y => u (φ y)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add L.contDiff)
  have hAval (y) : OAI.Analysis.Normed.Function.Holder.HolderMap.value A' y = Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (φ y) * Q.transpose := rfl
  have hFval (y) : OAI.Analysis.Normed.Function.Holder.HolderMap.value F' y = OAI.Analysis.Normed.Function.Holder.HolderMap.value F (φ y) := rfl
  have hAzero : OAI.Analysis.Normed.Function.Holder.HolderMap.value A' 0 = 1 := by
    rw [hAval]
    change Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀ + L 0) * Q.transpose = 1
    simpa only [map_zero, add_zero] using hQA
  have hAPD (y) (hy : y ∈ ball 0 ρ') : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A' y).PosDef := by
    rw [hAval]
    exact posDef_congruence_of_inverse P Q _ hPQ hQP (hPD _ (hnear y hy))
  have hveq (y) (hy : y ∈ ball 0 ρ') :
      nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') v y = OAI.Analysis.Normed.Function.Holder.HolderMap.value F' y := by
    have h := nondivergence_conjugated_affine (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u hu P Q hPQ x₀ y
    have htransport : nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A') v y =
        nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (φ y) := by
      change nondivergenceOperator (fun z => Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀ + L z) * Q.transpose)
        (fun z => u (x₀ + L z)) y = nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u (x₀ + L y)
      simpa only [hP] using! h
    rw [htransport, hFval, heq _ (hnear y hy)]
  obtain ⟨s, hs, C, hC, hh⟩ := normalized_pointwise_schauder hm hα hα1 hρ'
    A' F' v hv 0 hAzero hAPD hveq
  exact hessian_holder_of_affine u hu L x₀ hs hα.le hC hh

end OAI.Analysis.PDE.Schauder
end
end WrapFile1343

noncomputable section WrapFile1344
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem elliptic_interior_schauder {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) (hΩ : IsOpen Ω)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiffOn ℝ 2 u Ω)
    (hPD : ∀ x ∈ Ω, (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef)
    (heq : ∀ x ∈ Ω, nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x)
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ ∈ Ω) :
    ∃ s > 0, ∃ C > 0, ∀ x ∈ ball x₀ s, ∀ y ∈ ball x₀ s,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨g, hg, hgu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point
    ((hu x₀ hx₀).contDiffAt (hΩ.mem_nhds hx₀))
  have hD : fderiv ℝ (fderiv ℝ g) =ᶠ[𝓝 x₀] fderiv ℝ (fderiv ℝ u) :=
    (hgu.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)
  have hΩev : ∀ᶠ x in 𝓝 x₀, x ∈ Ω := hΩ.mem_nhds hx₀
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hΩev.and hD)
  have hPDg (x) (hx : x ∈ ball x₀ r) : (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x).PosDef := hPD x (hball hx).1
  have heqg (x) (hx : x ∈ ball x₀ r) :
      nondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) g x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x := by
    unfold nondivergenceOperator
    rw [(hball hx).2]
    exact heq x (hball hx).1
  obtain ⟨s, hs, C, hC, hh⟩ := elliptic_pointwise_schauder hm hα hα1 hr A F g hg x₀ hPDg heqg
  refine ⟨min r s, lt_min hr hs, C, hC, ?_⟩
  intro x hx y hy
  have hxr : x ∈ ball x₀ r := ball_subset_ball (min_le_left r s) hx
  have hyr : y ∈ ball x₀ r := ball_subset_ball (min_le_left r s) hy
  have hxs : x ∈ ball x₀ s := ball_subset_ball (min_le_right r s) hx
  have hys : y ∈ ball x₀ s := ball_subset_ball (min_le_right r s) hy
  have h := hh x hxs y hys
  rwa [(hball hxr).2, (hball hyr).2] at h

end OAI.Analysis.PDE.Schauder
end
end WrapFile1344

noncomputable section WrapFile1435
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_holderAffinePullback_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (r : ℝ) :
    ‖OAI.Analysis.PDE.Schauder.holderAffinePullback hα f x₀ r‖ ≤ (1 + |r| ^ α) * ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (x₀ + r • x)).trans (by
      nlinarith only [norm_nonneg f, mul_nonneg (Real.rpow_nonneg (abs_nonneg r) α) (norm_nonneg f)])
  · intro x y
    have he : x₀ + r • x - (x₀ + r • y) = r • (x - y) := by rw [smul_sub]; abel
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + r • x) (x₀ + r • y)
    rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg r) (norm_nonneg _)] at hh
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + r • y)‖ ≤ _
    rw [dist_eq_norm]
    apply hh.trans
    nlinarith only [mul_nonneg (norm_nonneg f) (Real.rpow_nonneg (norm_nonneg (x - y)) α)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_dilation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : Differentiable ℝ u) (x₀ x : E) (r : ℝ) :
    fderiv ℝ (fun y => u (x₀ + r • y)) x = r • fderiv ℝ u (x₀ + r • x) := by
  have hd : HasFDerivAt (fun y : E => x₀ + r • y) (r • ContinuousLinearMap.id ℝ E) x := by
    simpa only [zero_add, Pi.smul_apply, id_eq] using ((hasFDerivAt_id x).const_smul r).const_add x₀
  have hh := ((hu _).hasFDerivAt.comp x hd).fderiv
  simp only [Function.comp_def] at hh
  rw [hh]
  apply ContinuousLinearMap.ext
  intro y
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_holderLinearAffinePullback_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 ≤ α) (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (x₀ : E) (L : E →L[ℝ] E) :
    ‖OAI.Analysis.PDE.Schauder.holderLinearAffinePullback hα f x₀ L‖ ≤ (1 + ‖L‖ ^ α) * ‖f‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity)
  · intro x
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (x₀ + L x)).trans (by
      nlinarith only [norm_nonneg f, mul_nonneg (Real.rpow_nonneg (norm_nonneg L) α) (norm_nonneg f)])
  · intro x y
    have he : x₀ + L x - (x₀ + L y) = L (x - y) := by rw [map_sub]; abel
    have hh := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (x₀ + L x) (x₀ + L y)
    rw [dist_eq_norm, he] at hh
    have hb := Real.rpow_le_rpow (norm_nonneg _) (L.le_opNorm (x - y)) hα
    rw [Real.mul_rpow (norm_nonneg L) (norm_nonneg (x - y))] at hb
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L x) - OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x₀ + L y)‖ ≤ _
    rw [dist_eq_norm]
    apply hh.trans
    apply (mul_le_mul_of_nonneg_left hb (norm_nonneg f)).trans
    nlinarith only [mul_nonneg (norm_nonneg f) (Real.rpow_nonneg (norm_nonneg (x - y)) α)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_linearAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : Differentiable ℝ u) (x₀ x : E) (L : E →L[ℝ] E) :
    fderiv ℝ (fun y => u (x₀ + L y)) x = (fderiv ℝ u (x₀ + L x)).comp L := by
  have hd : HasFDerivAt (fun y : E => x₀ + L y) L x := by
    simpa only [zero_add] using (L.hasFDerivAt (x := x)).const_add x₀
  simpa only [Function.comp_def] using ((hu _).hasFDerivAt.comp x hd).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_of_linearAffine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : E → ℝ) (x₀ : E) (L : E ≃L[ℝ] E)
    (hc : ContDiffAt ℝ 2 (fun y => w (x₀ + L y)) 0) : ContDiffAt ℝ 2 w x₀ := by
  let ψ := fun x : E => L.symm (x - x₀)
  have hψ : ContDiff ℝ 2 ψ := L.symm.contDiff.comp (contDiff_id.sub contDiff_const)
  have hψzero : ψ x₀ = 0 := by simp only [ψ, sub_self, map_zero]
  have hc' : ContDiffAt ℝ 2 (fun y => w (x₀ + L y)) (ψ x₀) := by
    rw [hψzero]
    exact hc
  have hh := hc'.comp x₀ hψ.contDiffAt
  have he : (fun x => w (x₀ + L (ψ x))) = w := by
    funext x
    simp only [ψ, L.apply_symm_apply, add_sub_cancel]
  simpa only [Function.comp_def, he] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_of_dilated_cutoff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : E → ℝ) (x₀ : E) {r : ℝ} (hr : 0 < r)
    (hc : ContDiff ℝ 2 (fun y => OAI.Analysis.PDE.Schauder.radialCutoff (1 / 4) y * w (x₀ + r • y))) :
    ContDiffAt ℝ 2 w x₀ := by
  let ψ := fun x : E => r⁻¹ • (x - x₀)
  have hψ : ContDiff ℝ 2 ψ := (contDiff_id.sub contDiff_const).const_smul _
  have hψzero : ψ x₀ = 0 := by simp only [ψ, sub_self, smul_zero]
  have he : (fun y => OAI.Analysis.PDE.Schauder.radialCutoff (1 / 4) (ψ y) * w (x₀ + r • ψ y)) =ᶠ[𝓝 x₀] w := by
    have hn : ∀ᶠ y in 𝓝 x₀, ψ y ∈ ball 0 (1 / 4) :=
      (hψ.continuous.tendsto x₀).eventually (by rw [hψzero]; exact ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hn] with y hy
    have hnorm : ‖ψ y‖ ≤ 1 / 4 := by
      exact le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)
    rw [OAI.Analysis.PDE.Schauder.radialCutoff_one (by norm_num) hnorm, one_mul]
    have hid : x₀ + r • ψ y = y := by
      simp only [ψ, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      abel
    rw [hid]
  exact ((hc.comp hψ).contDiffAt).congr_of_eventuallyEq he.symm

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1435

noncomputable section WrapFile1345
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C1_holder_germ
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [HasContDiffBump E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x₀ : E) (hf : ContDiffAt ℝ 1 f x₀) {α : ℝ}
    (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ H : OAI.Analysis.Normed.Function.Holder.HolderMap E F α, OAI.Analysis.Normed.Function.Holder.HolderMap.value H =ᶠ[𝓝 x₀] f := by
  obtain ⟨g₀, hg₀, heq⟩ := OAI.Analysis.PDE.Elliptic.exists_contDiff_extension_near_compact
    (K := {x₀}) (k := 1) isCompact_singleton (fun x hx => by
      have hx' : x = x₀ := mem_singleton_iff.mp hx
      subst x
      convert! hf using 1)
  let χ : ContDiffBump x₀ := ⟨1, 2, by norm_num, by norm_num⟩
  let g : E → F := fun x => χ x • g₀ x
  have hg : ContDiff ℝ 1 g := χ.contDiff.smul hg₀
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  refine ⟨OAI.Analysis.PDE.Schauder.compactC1Holder g hg hgc hα hα1, ?_⟩
  filter_upwards [χ.eventuallyEq_one, heq x₀ (mem_singleton x₀)] with x hx hx'
  change χ x • g₀ x = f x
  simpa only [Pi.one_apply, hx, one_smul] using hx'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_C1_coefficient_schauder {m : ℕ} (hm : 3 ≤ m) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (A : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (hA : ContDiffAt ℝ 1 A x₀) (hu : ContDiffAt ℝ 2 u x₀) (hf : ContDiffAt ℝ 1 f x₀)
    (hPD : ∀ᶠ x in 𝓝 x₀, (A x).PosDef)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x = f x) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨B, hB⟩ := exists_C1_holder_germ A x₀ hA hα.le hα1.le
  obtain ⟨F, hF⟩ := exists_C1_holder_germ f x₀ hf hα.le hα1.le
  have hevent : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = A x ∧ OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = f x ∧
      (A x).PosDef ∧ OAI.Analysis.PDE.Schauder.nondivergenceOperator A u x = f x ∧ ContDiffAt ℝ 2 u x := by
    filter_upwards [hB, hF, hPD, hPDE, hu.eventually (by simp)] with x hb hf hp hq hu
    exact ⟨hb, hf, hp, hq, hu⟩
  obtain ⟨R, hR, he⟩ := Metric.eventually_nhds_iff.mp hevent
  apply OAI.Analysis.PDE.Schauder.elliptic_interior_schauder hm hα hα1 B F (ball x₀ R) isOpen_ball u
    (fun x hx => (he hx).2.2.2.2.contDiffWithinAt) _ _ x₀ (mem_ball_self hR)
  · intro x hx
    rw [(he hx).1]
    exact (he hx).2.2.1
  · intro x hx
    change (∑ i, ∑ j, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x i j *
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) = _
    rw [(he hx).1, (he hx).2.1]
    exact (he hx).2.2.2.1

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1345

noncomputable section WrapFile1587
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_gradient_bound {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u) {D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hH : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D)
    (hbound : ∀ x, |u x| ≤ M) :
    ∀ x, ‖fderiv ℝ u x‖ ≤ (m : ℝ) * (D + 2*M) := by
  intro x
  let v := fun z => u (x+z)
  have hv : ContDiff ℝ 2 v := hu.comp (contDiff_const.add contDiff_id)
  have hsecond (z) : fderiv ℝ (fderiv ℝ v) z = fderiv ℝ (fderiv ℝ u) (x+z) := by
    ext a b
    exact second_fderiv_comp_affine u hu (ContinuousLinearMap.id ℝ _) x z a b
  have hfirst : fderiv ℝ v 0 = fderiv ℝ u x := by
    have ht := OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u (hu.differentiable (by norm_num)) x 0
      (ContinuousLinearMap.id ℝ _)
    simpa only [ContinuousLinearMap.id_apply, add_zero, ContinuousLinearMap.comp_id] using ht
  have hb := halfspace_gradient_bound k hv hD hM
    (fun z _ => by rw [hsecond]; exact hH (x+z)) (fun z _ => hbound (x+z)) 0 (by simp)
  rwa [hfirst] at hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_lower_jet_interpolation {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖^α) →
      (∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ ε*H+B*M) ∧
      (∀ x, ‖fderiv ℝ u x‖ ≤ ε*H+B*M) ∧
      (∀ x y, |u x-u y| ≤ (ε*H+B*M)*‖x-y‖^α) ∧
      (∀ x y, ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ (ε*H+B*M)*‖x-y‖^α) := by
  let c : ℝ := 1+2*m
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨B₀, hB₀, hinterp⟩ := hessian_interpolation (m := m) hα (div_pos hε hc)
  let B : ℝ := c*B₀+4*m+3
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨B, hB, ?_⟩
  intro u hu huc H M hH hM hbound hh
  let D := (ε/c)*H+B₀*M
  let G : ℝ := m*(D+2*M)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hHess : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ D := hinterp u hu huc H M hH hM hbound hh
  have hGrad : ∀ x, ‖fderiv ℝ u x‖ ≤ G := fullspace_gradient_bound k u hu hD hM hHess hbound
  have hcore : c*D = ε*H+c*B₀*M := by dsimp only [D]; field_simp
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmc : (m : ℝ) ≤ c := by dsimp only [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hDle : D ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hc1 hD
    dsimp only [B]
    nlinarith
  have hGle : G ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hmc hD
    dsimp only [G, B]
    nlinarith
  have hFU : G+2*M ≤ ε*H+B*M := by
    have hm := mul_le_mul_of_nonneg_right hmc hD
    dsimp only [G, B]
    nlinarith
  have hDG : D+2*G ≤ ε*H+B*M := by
    have he : D+2*G = c*D+4*m*M := by dsimp only [G, c]; ring
    rw [he, hcore]
    dsimp only [B]
    nlinarith
  have hLipU (x y) : ‖u x-u y‖ ≤ G*‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m)))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hu.differentiable (by norm_num) z) (fun z _ => hGrad z) (mem_univ y) (mem_univ x)
  have hDu : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hLipD (x y) : ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ D*‖x-y‖ :=
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ (Fin m)))).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hDu.differentiable one_ne_zero z) (fun z _ => hHess z) (mem_univ y) (mem_univ x)
  have hHolderU := holder_of_bounded_lipschitz u hα.le hα1 hM hG
    (fun z => by simpa only [Real.norm_eq_abs] using hbound z) hLipU
  have hHolderD := holder_of_bounded_lipschitz (fderiv ℝ u) hα.le hα1 hG hD hGrad hLipD
  refine ⟨fun x => (hHess x).trans hDle, fun x => (hGrad x).trans hGle, ?_, ?_⟩
  · intro x y
    simpa only [Real.norm_eq_abs] using (hHolderU x y).trans
      (mul_le_mul_of_nonneg_right hFU (Real.rpow_nonneg (norm_nonneg _) _))
  · intro x y
    exact (hHolderD x y).trans (mul_le_mul_of_nonneg_right hDG (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1587

noncomputable section WrapFile1439
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryMatrixGroup (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryMatrixSpace (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryMatrixOperatorGroup (m : ℕ) : NormedAddCommGroup
    (Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem elementwise_norm_mul_le {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) :
    ‖A * B‖ ≤ (m : ℝ) * ‖A‖ * ‖B‖ := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k : Fin m, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin m, ‖A‖ * ‖B‖ := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A)
        (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem elementwise_norm_transpose_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    ‖A.transpose‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg A)).mpr
  intro i j
  exact Matrix.norm_entry_le_entrywise_sup_norm A

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_matrixCongruenceCLM_le {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) :
    ‖matrixCongruenceCLM P‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro A
  change ‖P * A * P.transpose‖ ≤ (m : ℝ) ^ 2 * ‖P‖ ^ 2 * ‖A‖
  calc
    _ ≤ (m : ℝ) * ‖P * A‖ * ‖P.transpose‖ := elementwise_norm_mul_le _ _
    _ ≤ (m : ℝ) * ((m : ℝ) * ‖P‖ * ‖A‖) * ‖P‖ := by
      gcongr
      · exact elementwise_norm_mul_le P A
      · exact elementwise_norm_transpose_le P
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_matrix_of_euclideanCLM_le {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖(Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L‖ ≤ ‖L‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  apply (Matrix.norm_le_iff (norm_nonneg L)).mpr
  intro i j
  have he : P i j = L (EuclideanSpace.single j 1) i := by
    rw [← hP]
    exact (toEuclideanCLM_single P i j).symm
  change ‖P i j‖ ≤ ‖L‖
  rw [he]
  have hi := abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) (L (EuclideanSpace.single j 1))
  have hj := L.le_opNorm (EuclideanSpace.single j 1)
  simp only [EuclideanSpace.inner_single_left, one_mul, PiLp.norm_single, norm_one,
    map_one, one_mul, mul_one] at hi hj
  have hcoord : ‖L (EuclideanSpace.single j 1) i‖ ≤ ‖L (EuclideanSpace.single j 1)‖ := by
    simpa only [Real.norm_eq_abs] using hi
  exact hcoord.trans hj

end OAI.Analysis.PDE.Schauder
end
end WrapFile1439

noncomputable section WrapFile1348
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexed_C1_coefficient_schauder {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ}
    (e : I ≃ Fin m) (hm : 3 ≤ m) {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u f : EuclideanSpace ℝ I → ℝ)
    (x₀ : EuclideanSpace ℝ I) (hA : ContDiffAt ℝ 1 A x₀) (hu : ContDiff ℝ 2 u)
    (hf : ContDiffAt ℝ 1 f x₀)
    (hPD : ∀ᶠ x in 𝓝 x₀, (A x).PosDef)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A u x = f x) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * ‖x - y‖ ^ α := by
  let L := OAI.Analysis.PDE.Dirichlet.coordinateReindex e.symm
  let P := OAI.Analysis.PDE.Dirichlet.coordinateReindex e
  let y₀ := P x₀
  have hLx : L y₀ = x₀ := OAI.Analysis.PDE.Dirichlet.coordinateReindex_symm_apply e x₀
  let B := fun y => OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm (A (L y))
  let v := u ∘ L
  let g := f ∘ L
  have hB : ContDiffAt ℝ 1 B y₀ := by
    apply (OAI.Analysis.PDE.Dirichlet.matrixReindexCLM e.symm).contDiff.contDiffAt.comp
    exact (hLx ▸ hA).comp y₀ L.contDiff.contDiffAt
  have hv : ContDiff ℝ 2 v := hu.comp L.contDiff
  have hg : ContDiffAt ℝ 1 g y₀ := (hLx ▸ hf).comp y₀ L.contDiff.contDiffAt
  have ht : Tendsto L (𝓝 y₀) (𝓝 x₀) := by simpa only [hLx] using L.continuous.tendsto y₀
  have hBP : ∀ᶠ y in 𝓝 y₀, (B y).PosDef := by
    filter_upwards [ht.eventually hPD] with y hy
    exact OAI.Analysis.PDE.Dirichlet.matrixReindex_posDef e.symm hy
  have hBeq : ∀ᶠ y in 𝓝 y₀, OAI.Analysis.PDE.Schauder.nondivergenceOperator B v y = g y := by
    filter_upwards [ht.eventually hPDE] with y hy
    exact (OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator_reindex e.symm A u hu y).trans hy
  obtain ⟨r, hr, C, hC, hh⟩ := local_C1_coefficient_schauder hm hα hα1 B v g y₀ hB hv.contDiffAt hg hBP hBeq
  have hvP : v ∘ P = u := by
    funext x
    exact congrArg u (OAI.Analysis.PDE.Dirichlet.coordinateReindex_symm_apply e x)
  refine ⟨r, hr, C, hC, ?_⟩
  intro x hx y hy
  have hx' : P x ∈ ball y₀ r := by simpa only [mem_ball, y₀, P.dist_map] using hx
  have hy' : P y ∈ ball y₀ r := by simpa only [mem_ball, y₀, P.dist_map] using hy
  have hb := OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback P
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (P x) - fderiv ℝ (fderiv ℝ v) (P y)) (by
      intro a b
      simp only [sub_apply]
      apply congrArg₂ (· - ·)
      · have ht := OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between v hv P.toContinuousLinearEquiv.toContinuousLinearMap x a b
        change fderiv ℝ (fderiv ℝ (v ∘ P)) x a b = _ at ht
        rwa [hvP] at ht
      · have ht := OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between v hv P.toContinuousLinearEquiv.toContinuousLinearMap y a b
        change fderiv ℝ (fderiv ℝ (v ∘ P)) y a b = _ at ht
        rwa [hvP] at ht)
  apply hb.trans
  simpa only [← dist_eq_norm, P.dist_map] using hh (P x) hx' (P y) hy'

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1348

noncomputable section WrapFile1440
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalization_matrices_of_equiv {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin m) (Fin m) ℝ) (hL : linearEllipticMatrix L.toContinuousLinearMap = A) :
    ∃ P Q : Matrix (Fin m) (Fin m) ℝ,
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖P‖ ≤ ‖L.toContinuousLinearMap‖ ∧ ‖Q‖ ≤ ‖L.symm.toContinuousLinearMap‖ := by
  let P := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.toContinuousLinearMap
  let Q := (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.symm.toContinuousLinearMap
  have hP : Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hQ : Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply _
  have hPQ : P * Q = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) P * Matrix.toEuclideanCLM (𝕜 := ℝ) Q = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.apply_symm_apply x
  have hQP : Q * P = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).injective
    rw [map_mul, map_one]
    change Matrix.toEuclideanCLM (𝕜 := ℝ) Q * Matrix.toEuclideanCLM (𝕜 := ℝ) P = 1
    rw [hP, hQ]
    apply ContinuousLinearMap.ext
    intro x
    exact L.symm_apply_apply x
  have hAeq : A = P * P.transpose := by
    rw [← hL, ← hP, linearEllipticMatrix_toEuclideanCLM]
  refine ⟨P, Q, hP, hQ, hPQ, hQP, ?_, norm_matrix_of_euclideanCLM_le _, norm_matrix_of_euclideanCLM_le _⟩
  rw [hAeq]
  calc
    _ = (Q * P) * (Q * P).transpose := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hQP, Matrix.transpose_one, mul_one]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_boundary_normalization_matrices {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) (k : Fin m)
    {ell Λ : ℝ} (hell : 0 < ell) (hΛ : 0 ≤ Λ)
    (hlower : ∀ x : EuclideanSpace ℝ (Fin m), ell * ‖x‖ ^ 2 ≤
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x))
    (hupper : ∀ x : EuclideanSpace ℝ (Fin m),
      inner ℝ x (Matrix.toEuclideanCLM (𝕜 := ℝ) A x) ≤ Λ * ‖x‖ ^ 2) :
    ∃ (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
      (P Q : Matrix (Fin m) (Fin m) ℝ) (c : ℝ),
      0 < c ∧ (∀ x, L x k = c * x k) ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) P = L.toContinuousLinearMap ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) Q = L.symm.toContinuousLinearMap ∧
      P * Q = 1 ∧ Q * P = 1 ∧ Q * A * Q.transpose = 1 ∧
      ‖L.toContinuousLinearMap‖ ≤ Real.sqrt Λ ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (Real.sqrt ell)⁻¹ ∧
      ‖Q‖ ≤ (Real.sqrt ell)⁻¹ := by
  obtain ⟨L, c, hc, hL, hnormal, hnorm, hinv⟩ :=
    exists_boundary_elliptic_normalization_bounded A hA k hell hΛ hlower hupper
  obtain ⟨P, Q, hP, hQ, hPQ, hQP, hQA, _, hQnorm⟩ := normalization_matrices_of_equiv L A hL
  exact ⟨L, P, Q, c, hc, hnormal, hP, hQ, hPQ, hQP, hQA, hnorm, hinv, hQnorm.trans hinv⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1440

noncomputable section WrapFile1446
noncomputable section
open Set Metric
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_hessian_holder_of_affine {m : ℕ} (k : Fin m)
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0)
    {s α H N c : ℝ} (hs : 0 < s) (hα : 0 ≤ α) (hH : 0 ≤ H)
    (hN : 0 ≤ N) (hLn : ‖L.symm.toContinuousLinearMap‖ ≤ N)
    (hc : 0 < c) (hnormal : ∀ x, L x k = c * x k)
    (hh : ∀ x ∈ ball 0 s, 0 ≤ x k → ∀ y ∈ ball 0 s, 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + L z))) y‖ ≤ H * ‖x - y‖ ^ α) :
    ∀ x ∈ ball x₀ (s / (N + 1)), 0 ≤ x k →
      ∀ y ∈ ball x₀ (s / (N + 1)), 0 ≤ y k →
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (N ^ 2 * N ^ α) * H * ‖x - y‖ ^ α := by
  let v := fun z => u (x₀ + L z)
  let inv := fun z => L.symm (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + L (inv z) = z := by
    dsimp only [inv]
    rw [L.apply_symm_apply]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (s / (N + 1))) : inv z ∈ ball 0 s := by
    change ‖inv z - 0‖ < s
    rw [sub_zero]
    have hz' : ‖z - x₀‖ < s / (N + 1) := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖z - x₀‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ N * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hLn (norm_nonneg _)
      _ ≤ (N + 1) * ‖z - x₀‖ := by nlinarith [norm_nonneg (z - x₀)]
      _ < (N + 1) * (s / (N + 1)) := mul_lt_mul_of_pos_left hz' (by positivity)
      _ = s := by field_simp
  have hinvHalf (z) (hz : 0 ≤ z k) : 0 ≤ (inv z) k := by
    have heq := hnormal (inv z)
    change (L (L.symm (z - x₀))) k = c * (inv z) k at heq
    rw [L.apply_symm_apply] at heq
    have hck : 0 ≤ c * (inv z) k := by simpa [← heq, hx₀] using hz
    exact nonneg_of_mul_nonneg_right hck hc
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
        fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu L.toContinuousLinearMap x₀ (inv z) (L.symm a) (L.symm b)
    change fderiv ℝ (fderiv ℝ v) (inv z) (L.symm a) (L.symm b) =
      fderiv ℝ (fderiv ℝ u) (x₀ + L (inv z)) (L (L.symm a)) (L (L.symm b)) at h
    simpa only [hpoint, L.apply_symm_apply] using h
  intro x hx hxk y hy hyk
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L.symm.toContinuousLinearMap (by
      intro a b
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe, hD])
  have hdist : ‖inv x - inv y‖ ≤ N * ‖x - y‖ := by
    have he : inv x - inv y = L.symm (x - y) := by
      dsimp only [inv]
      rw [← map_sub]
      congr 1
      abel
    rw [he]
    exact (L.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ *
        ‖L.symm.toContinuousLinearMap‖ ^ 2 := hnorm
    _ ≤ (H * ‖inv x - inv y‖ ^ α) * N ^ 2 := by
      apply mul_le_mul (hh _ (hinv x hx) (hinvHalf x hxk) _ (hinv y hy) (hinvHalf y hyk))
      · exact pow_le_pow_left₀ (norm_nonneg _) hLn 2
      · positivity
      · positivity
    _ ≤ (H * (N * ‖x - y‖) ^ α) * N ^ 2 := by
      gcongr
    _ = _ := by rw [Real.mul_rpow hN (norm_nonneg _)]; ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1446

noncomputable section WrapFile1588
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_lower_jet_holder {m : ℕ} (k : Fin m) {α ε : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hε : 0 < ε) :
    ∃ B > 0, ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x y, ‖fderiv ℝ (fderiv ℝ u) x-fderiv ℝ (fderiv ℝ u) y‖ ≤ H*‖x-y‖^α) →
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖U‖ ≤ ε*H+B*M ∧ ‖V‖ ≤ ε*H+B*M := by
  obtain ⟨B, hB, hb⟩ := fullspace_lower_jet_interpolation k hα hα1 hε
  refine ⟨B+1, by positivity, ?_⟩
  intro u hu huc H M hH hM hbound hh
  obtain ⟨_, hg, hhu, hhv⟩ := hb u hu huc H M hH hM hbound hh
  let U := compactC1Holder u (hu.of_le (by norm_num)) huc hα.le hα1
  let V := compactC1Holder (fderiv ℝ u) (hu.fderiv_right (by norm_num)) (huc.fderiv ℝ) hα.le hα1
  refine ⟨U, V, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (by positivity)
    · intro x
      change ‖u x‖ ≤ _
      rw [Real.norm_eq_abs]
      exact (hbound x).trans (by nlinarith)
    · intro x y
      change ‖u x-u y‖ ≤ _
      rw [Real.norm_eq_abs, dist_eq_norm]
      exact (hhu x y).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα.le (by positivity)
    · intro x
      change ‖fderiv ℝ u x‖ ≤ _
      exact (hg x).trans (by nlinarith)
    · intro x y
      change ‖fderiv ℝ u x-fderiv ℝ u y‖ ≤ _
      rw [dist_eq_norm]
      exact (hhv x y).trans (mul_le_mul_of_nonneg_right (by nlinarith) (Real.rpow_nonneg (norm_nonneg _) _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1588

noncomputable section WrapFile1447
noncomputable section
open Set Metric Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tsupport_radialCutoff_subset {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r : ℝ} (hr : 0 < r) : tsupport (radialCutoff (E := E) r) ⊆ closedBall 0 (2 * r) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  simp only [mem_closedBall, dist_zero_right]
  by_contra hn
  exact hx (radialCutoff_zero hr (le_of_lt (lt_of_not_ge hn)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def scaledLinearEquiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r : ℝ} (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse
    (r • L.toContinuousLinearMap) (r⁻¹ • L.symm.toContinuousLinearMap)
    (fun y => by simp [map_smul, smul_smul, hr])
    (fun y => by simp [map_smul, smul_smul, hr])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem scaledLinearEquiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r : ℝ} (hr : r ≠ 0) (x) : scaledLinearEquiv L hr x = L (r • x) := by
  change r • L x = L (r • x)
  rw [map_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_scaledLinearEquiv_inv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.symm.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').symm.toContinuousLinearMap‖ ≤ r⁻¹ * N := by
  change ‖r⁻¹ • L.symm.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
  exact mul_le_mul_of_nonneg_left hN (inv_nonneg.mpr hr.le)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_scaledLinearEquiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃L[ℝ] E) {r N : ℝ} (hr : 0 < r) (hN : ‖L.toContinuousLinearMap‖ ≤ N) :
    ‖(scaledLinearEquiv L hr.ne').toContinuousLinearMap‖ ≤ r * N := by
  change ‖r • L.toContinuousLinearMap‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left hN hr.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_boundary_affine_mem_ball {m : ℕ}
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) {r N ρ : ℝ}
    (hr : 0 < r) (hN : 0 ≤ N) (hLn : ‖L.toContinuousLinearMap‖ ≤ N)
    (hrρ : r < ρ / (N + 1)) (x : EuclideanSpace ℝ (Fin m)) (hx : ‖x‖ ≤ 1) :
    x₀ + L (r • x) ∈ ball x₀ ρ := by
  change ‖x₀ + L (r • x) - x₀‖ < ρ
  rw [add_sub_cancel_left]
  have hbound : r * (N + 1) < ρ := (lt_div_iff₀ (by positivity)).mp hrρ
  calc
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖r • x‖ := L.toContinuousLinearMap.le_opNorm _
    _ ≤ N * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      calc
        _ ≤ N * (r * 1) := by gcongr
        _ = _ := by ring
    _ < ρ := by nlinarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem scaled_boundary_affine_coordinate {m : ℕ} (k : Fin m)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin m)) (hx₀ : x₀ k = 0) {r c : ℝ}
    (hnormal : ∀ x, L x k = c * x k) (x : EuclideanSpace ℝ (Fin m)) :
    (x₀ + L (r • x)) k = (r * c) * x k := by
  simp only [PiLp.add_apply, hnormal, hx₀, zero_add, PiLp.smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_radialCutoff_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : E → ℝ) {r : ℝ} (hr : 0 < r) (x : E) (hx : ‖x‖ < r) :
    fderiv ℝ (fderiv ℝ (fun y => radialCutoff r y * u y)) x = fderiv ℝ (fderiv ℝ u) x := by
  have he : (fun y => radialCutoff r y * u y) =ᶠ[𝓝 x] u := by
    have hb : ∀ᶠ y in 𝓝 x, y ∈ ball 0 r := isOpen_ball.mem_nhds (by simpa using hx)
    filter_upwards [hb] with y hy
    rw [radialCutoff_one hr (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hy)), one_mul]
  exact ((he.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).eq_of_nhds

end OAI.Analysis.PDE.Schauder
end
end WrapFile1447

noncomputable section WrapFile1436
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def gradientPullbackCLM (L : E →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip L

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem gradientPullbackCLM_apply (L : E →L[ℝ] E) (v : E →L[ℝ] ℝ) :
    gradientPullbackCLM L v = v.comp L := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_gradientPullbackCLM_le (L : E →L[ℝ] E) : ‖gradientPullbackCLM L‖ ≤ ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖v.comp L‖ ≤ ‖L‖ * ‖v‖
  exact v.opNorm_comp_le L |>.trans_eq (mul_comm _ _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def affineGradientHolder {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (gradientPullbackCLM L) (holderLinearAffinePullback hα V x₀ L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem affineGradientHolder_value {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) (x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineGradientHolder hα V x₀ L) x =
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value V (x₀ + L x)).comp L := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_affineGradientHolder_le {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (x₀ : E) (L : E →L[ℝ] E) :
    ‖affineGradientHolder hα V x₀ L‖ ≤ ‖L‖ * (1 + ‖L‖^α) * ‖V‖ := by
  have hb := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le (gradientPullbackCLM L) (holderLinearAffinePullback hα V x₀ L)
  change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.map (gradientPullbackCLM L) (holderLinearAffinePullback hα V x₀ L)‖ ≤ _
  exact hb.trans ((mul_le_mul (norm_gradientPullbackCLM_le L)
    (OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα V x₀ L) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineGradientHolder_eq_fderiv {α : ℝ} (hα : 0 ≤ α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] ℝ) α) (u : E → ℝ) (hu : Differentiable ℝ u)
    (x₀ : E) (L : E →L[ℝ] E) (x) (hV : OAI.Analysis.Normed.Function.Holder.HolderMap.value V (x₀ + L x) = fderiv ℝ u (x₀ + L x)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineGradientHolder hα V x₀ L) x = fderiv ℝ (fun y => u (x₀ + L y)) x := by
  rw [affineGradientHolder_value, hV, OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u hu]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1436

noncomputable section WrapFile1589
open Set
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {m : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorCutoffInterpFirstGroup : NormedAddCommGroup ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorCutoffInterpFirstSpace : NormedSpace ℝ ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorCutoffInterpMatrixGroup : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorCutoffInterpMatrixSpace : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullspace_cutoff_forcing_interpolation (k : Fin m)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (χ : (EuclideanSpace ℝ (Fin m)) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    {N ε : ℝ} (hN : 0 ≤ N) (hε : 0 < ε) :
    ∃ D > 0, ∀ (u : (EuclideanSpace ℝ (Fin m)) → ℝ), ContDiff ℝ 2 u → HasCompactSupport u →
      ∀ H M, 0 ≤ H → 0 ≤ M → (∀ x, |u x| ≤ M) →
      (∀ x, ∀ y,
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x-y‖ ^ α) →
      ∀ (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α), ‖A‖ ≤ N →
      ∀ F : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∃ (U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) ∧
        ‖cutoffJetForcing hα.le hα1 A χ hχ hχc F U V‖ ≤
          ε * H + D * (‖F‖ + M) := by
  obtain ⟨C, hC, hforce⟩ := cutoffJetForcing_uniform_bound hα.le hα1 χ hχ hχc
  let δ := ε / (2 * C * (N + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨B, hB, hext⟩ := fullspace_lower_jet_holder k hα hα1 hδ
  let D := C + 2 * C * N * B + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have hscale : 2 * C * (N + 1) * δ = ε := by
    dsimp [δ]
    field_simp
  have hsmall : 2 * C * N * δ ≤ ε := by
    have ht := mul_le_mul_of_nonneg_left (show N ≤ N + 1 by linarith)
      (show 0 ≤ 2 * C * δ by positivity)
    nlinarith only [ht, hscale]
  refine ⟨D, hD, ?_⟩
  intro u hu huc H M hH hM hbound hh A hA F
  obtain ⟨U, V, hU, hV, hUn, hVn⟩ := hext u hu huc H M hH hM hbound hh
  refine ⟨U, V, hU, hV, ?_⟩
  have hsum : ‖U‖ + ‖V‖ ≤ 2 * (δ * H + B * M) := by linarith
  have hnonneg : 0 ≤ 2 * (δ * H + B * M) := by positivity
  have hproduct : ‖A‖ * (‖U‖ + ‖V‖) ≤ N * (2 * (δ * H + B * M)) :=
    mul_le_mul hA hsum (by positivity) hN
  have hbase := (hforce A F U V).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_refl ‖F‖) hproduct) hC.le)
  have hsmallH := mul_le_mul_of_nonneg_right hsmall hH
  have hCF : C * ‖F‖ ≤ D * ‖F‖ := by
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg F)
    dsimp [D]
    have ht : 0 ≤ 2 * C * N * B := by positivity
    linarith
  have hBM : (2 * C * N * B) * M ≤ D * M := by
    apply mul_le_mul_of_nonneg_right _ hM
    dsimp [D]
    linarith
  nlinarith only [hbase, hsmallH, hCF, hBM]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1589

noncomputable section WrapFile1441
noncomputable section
open Matrix
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalizedHolderCoefficient {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (matrixCongruenceCLM Q) (holderLinearAffinePullback hα A x₀ L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem normalizedHolderCoefficient_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (normalizedHolderCoefficient hα A x₀ L Q) x =
      Q * OAI.Analysis.Normed.Function.Holder.HolderMap.value A (x₀+L x) * Q.transpose := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_normalizedHolderCoefficient_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (x₀ : EuclideanSpace ℝ (Fin m))
    (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    ‖normalizedHolderCoefficient hα A x₀ L Q‖ ≤
      ((m : ℝ)^2*‖Q‖^2*(1+‖L‖^α))*‖A‖ := by
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le (matrixCongruenceCLM Q) _).trans
  have hm := norm_matrixCongruenceCLM_le Q
  have ha := OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα A x₀ L
  exact (mul_le_mul hm ha (norm_nonneg _) (by positivity)).trans_eq (by ring)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1441

noncomputable section WrapFile1437
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def affineDriftHolder (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) : OAI.Analysis.Normed.Function.Holder.HolderMap E E α :=
  c • OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem affineDriftHolder_value (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineDriftHolder hα b x₀ T c) x =
      c • T.symm (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_affineDriftHolder_le (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) :
    ‖affineDriftHolder hα b x₀ T c‖ ≤
      |c| * ‖T.symm.toContinuousLinearMap‖ *
        (1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖ := by
  change ‖c • OAI.Analysis.Normed.Function.Holder.HolderMap.map T.symm.toContinuousLinearMap
    (holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ‖holderLinearAffinePullback hα b x₀ T.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_map_le _ _) (abs_nonneg _)
    _ ≤ |c| * (‖T.symm.toContinuousLinearMap‖ *
        ((1 + ‖T.toContinuousLinearMap‖ ^ α) * ‖b‖)) := by
      gcongr
      exact OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα b x₀ T.toContinuousLinearMap
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affineDriftHolder_derivative (hα : 0 ≤ α) (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α)
    (u : E → ℝ) (hu : Differentiable ℝ u)
    (x₀ : E) (T : E ≃L[ℝ] E) (c : ℝ) (x : E) :
    fderiv ℝ (fun y => u (x₀ + T y)) x
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (affineDriftHolder hα b x₀ T c) x) =
      c * fderiv ℝ u (x₀ + T x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)) := by
  rw [affineDriftHolder_value]
  have hd : fderiv ℝ (fun y => u (x₀ + T y)) x =
      (fderiv ℝ u (x₀ + T x)).comp T.toContinuousLinearMap :=
    OAI.Analysis.PDE.Nonlinear.fderiv_linearAffine u hu x₀ x T.toContinuousLinearMap
  rw [hd]
  change fderiv ℝ u (x₀ + T x) (T (c • T.symm (OAI.Analysis.Normed.Function.Holder.HolderMap.value b (x₀ + T x)))) = _
  simp only [map_smul, T.apply_symm_apply, smul_eq_mul]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1437
