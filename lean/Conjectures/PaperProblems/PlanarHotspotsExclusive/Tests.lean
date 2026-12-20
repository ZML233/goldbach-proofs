import Conjectures.PaperProblems.PlanarHotspotsExclusive.Domain

/- SPDX-License-Identifier: Apache-2.0
Integration by parts and the fundamental lemma on open subsets of the complex plane.
Adapted and generalized from OpenAI, OAI-369, Sobolev.lean, at
d8a83e95f2784780115951f4e26343f0de305676. See LICENSE and NOTICE.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set ℂ}

structure Test (U : Set ℂ) (f : ℂ → E) : Prop where
  sm : ContDiff ℝ ∞ f
  cs : HasCompactSupport f
  sub : tsupport f ⊆ U

namespace Test
variable {f : ℂ → E}

lemma deriv (hf : Test U f) (v : ℂ) : Test U (fun x => fderiv ℝ f x v) :=
  ⟨(hf.sm.fderiv_right (by simp)).clm_apply contDiff_const,hf.cs.fderiv_apply ℝ v,
    (tsupport_fderiv_apply_subset ℝ v).trans hf.sub⟩

lemma subdomain (hf : Test U f) {V : Set ℂ} (hs : U ⊆ V) : Test V f :=
  ⟨hf.sm,hf.cs,hf.sub.trans hs⟩

lemma int (hf : Test U f) : Integrable f volume :=
  hf.sm.continuous.integrable_of_hasCompactSupport hf.cs

lemma lp (hf : Test U f) {q : ENNReal} : MemLp f q (volume.restrict U) :=
  hf.sm.continuous.memLp_of_hasCompactSupport hf.cs |>.restrict _

lemma zero_out (hf : Test U f) {x : ℂ} (hx : x ∉ U) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hf.sub h)

lemma restrict_integral (hf : Test U f) : (∫ x in U, f x) = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx => hf.zero_out hx

lemma add (hf : Test U f) {g : ℂ → E} (hg : Test U g) :
    Test U (fun x => f x + g x) :=
  by
    refine ⟨hf.sm.add hg.sm,hf.cs.add hg.cs,?_⟩
    intro x hx
    by_contra h
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hf.sub x) h),
      notMem_tsupport_iff_eventuallyEq.mp (mt (@hg.sub x) h)] with y hf' hg'
    simp [hf',hg']

lemma sub' (hf : Test U f) {g : ℂ → E} (hg : Test U g) :
    Test U (fun x => f x - g x) :=
  by
    refine ⟨hf.sm.sub hg.sm,hf.cs.sub hg.cs,?_⟩
    intro x hx
    by_contra h
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hf.sub x) h),
      notMem_tsupport_iff_eventuallyEq.mp (mt (@hg.sub x) h)] with y hf' hg'
    simp [hf',hg']

variable {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {φ g : ℂ → 𝕜}

lemma mul (hφ : Test U φ) (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) :
    Test U (fun x => g x * φ x) := by
  have hs : tsupport (fun x => g x * φ x) ⊆ U := tsupport_mul_subset_right.trans hφ.sub
  refine ⟨?_,hφ.cs.mul_left,hs⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact ((hg.contDiffAt (ho.mem_nhds hx)).mul hφ.sm.contDiffAt)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hs h)))

lemma mul_const_left (hφ : Test U φ) (a : 𝕜) : Test U (fun x => a * φ x) :=
  ⟨contDiff_const.mul hφ.sm,hφ.cs.mul_left,tsupport_mul_subset_right.trans hφ.sub⟩

lemma int_mul (hφ : Test U φ) (ho : IsOpen U) (hg : ContinuousOn g U) :
    Integrable (fun x => g x * φ x) volume := by
  have hc : Continuous (fun x => g x * φ x) :=
    (hg.mul hφ.sm.continuous.continuousOn).continuous_of_tsupport_subset ho
      (tsupport_mul_subset_right.trans hφ.sub)
  exact hc.integrable_of_hasCompactSupport hφ.cs.mul_left

lemma restrict_mul (hφ : Test U φ) (g : ℂ → 𝕜) :
    (∫ x in U, g x * φ x) = ∫ x, g x * φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [hφ.zero_out hx,mul_zero]

lemma ibp (hφ : Test U φ) (ho : IsOpen U) (hg : ContDiffOn ℝ ∞ g U) (v : ℂ) :
    (∫ x in U, g x * fderiv ℝ φ x v) = -(∫ x in U, fderiv ℝ g x v * φ x) := by
  have hdg : ContinuousOn (fun x => fderiv ℝ g x v) U :=
    (hg.continuousOn_fderiv_of_isOpen ho (by simp)).clm_apply continuousOn_const
  rw [(hφ.deriv v).restrict_mul,hφ.restrict_mul]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hφ.int_mul ho hdg) ((hφ.deriv v).int_mul ho hg.continuousOn) (hφ.int_mul ho hg.continuousOn)
    (fun _ hx => (hg.contDiffAt (ho.mem_nhds (hφ.sub hx))).differentiableAt (by simp))
    (fun x _ => hφ.sm.differentiable (by simp) x)

lemma integral_deriv_zero (hφ : Test U φ) (ho : IsOpen U) (v : ℂ) :
    (∫ x in U, fderiv ℝ φ x v) = 0 := by
  simpa using hφ.ibp ho (g := fun _ => (1:𝕜)) contDiffOn_const v

end Test

lemma fundamental {f : ℂ → ℝ} (ho : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ φ : ℂ → ℝ, Test U φ → (∫ x in U, f x * φ x) = 0) :
    ∀ x ∈ U, f x = 0 := by
  have he : f =ᵐ[volume.restrict U] 0 := by
    rw [EventuallyEq,ae_restrict_iff' ho.measurableSet]
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.locallyIntegrableOn ho.measurableSet)
    intro φ hd hc hs
    have ht : Test U φ := ⟨hd,hc,hs⟩
    have h0 := h φ ht
    rw [ht.restrict_mul] at h0
    simpa only [smul_eq_mul,mul_comm] using h0
  exact fun _ hx => Measure.eqOn_open_of_ae_eq he ho hf continuousOn_const hx

end PlanarHotspotsExclusiveProof
end
