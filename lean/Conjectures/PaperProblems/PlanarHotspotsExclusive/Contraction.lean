import Conjectures.PaperProblems.PlanarHotspotsExclusive.Disk
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Geometry
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Measure

/- SPDX-License-Identifier: Apache-2.0
Approximation on convex domains by contracting towards an interior point.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

lemma eventually_shrink : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo 0 1 :=
  Ioo_mem_nhdsLT zero_lt_one

namespace Domain

variable (D : Domain) {t : ℝ} {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}

lemma shrink_inj (ht : 0 < t) : Function.Injective (D.shrink t) := by
  intro x y h
  unfold shrink at h
  exact sub_left_inj.mp (smul_right_injective ℂ ht.ne' (add_left_cancel h))

lemma cont_shrink (ht : t ∈ Ioo (0:ℝ) 1) (hf : ContinuousOn f D.U) :
    ContinuousOn (f ∘ D.shrink t) (closure D.U) :=
  hf.comp (D.shrink_cont t).continuousOn fun _ hx => D.shrink_mem_closure ⟨ht.1.le,ht.2⟩ hx

lemma shrink_sq (ht : t ∈ Ioo (0:ℝ) 1) (hf : MemLp f 2 D.m) :
    sq D.m (f ∘ D.shrink t) ≤ sq D.m f / t ^ 2 := by
  have hs : D.shrink t '' D.U ⊆ D.U :=
    image_subset_iff.mpr fun _ hx => D.shrink_mem (Ioo_subset_Icc_self ht) hx
  have hj := integral_image (g := fun _ => (t:ℂ)) D.ms
    (fun x _ => D.shrink_deriv t x) (D.shrink_inj ht.1).injOn (fun x => ‖f x‖ ^ 2)
  rw [integral_smul,Complex.norm_real,Real.norm_of_nonneg ht.1.le,smul_eq_mul] at hj
  rw [le_div_iff₀ (sq_pos_of_pos ht.1),mul_comm]
  exact hj.symm.le.trans (setIntegral_mono_set (int_sq hf)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs))

variable [InnerProductSpace ℝ E]

lemma contract_l2 {F : ℝ → ℂ → E} (hf : ContinuousOn f D.U) (hm : MemLp f 2 D.m)
    (hc : ∀ t ∈ Ioo (0:ℝ) 1, ContinuousOn (F t) D.U)
    (hd : ∀ t ∈ Ioo (0:ℝ) 1, ∀ x ∈ D.U, ‖F t x‖ ≤ ‖f (D.shrink t x)‖)
    (h : ∀ x ∈ D.U, Tendsto (fun t => F t x) (𝓝[<] (1:ℝ)) (𝓝 (f x))) :
    Tendsto (fun t => l2 D.m (F t)) (𝓝[<] (1:ℝ)) (𝓝 (l2 D.m f)) := by
  have hF : ∀ᶠ t in 𝓝[<] (1:ℝ), MemLp (F t) 2 D.m := by
    filter_upwards [eventually_shrink] with t ht
    exact (D.lp (D.cont_shrink ht hf)).mono ((hc t ht).aestronglyMeasurable D.ms)
      (D.ae.mono fun _ hx => hd t ht _ hx)
  have ht : Tendsto (fun t : ℝ => sq D.m f / t ^ 2) (𝓝[<] (1:ℝ)) (𝓝 (sq D.m f)) := by
    have hh : ContinuousAt (fun t : ℝ => sq D.m f / t ^ 2) 1 := by fun_prop (disch:=norm_num)
    simpa using (hh.continuousWithinAt (s := Iio 1)).tendsto
  refine l2_tendsto hm hF (D.ae.mono h) ht ?_
  filter_upwards [eventually_shrink,hF] with t ht' hFt
  exact (sq_mono hFt (D.lp (D.cont_shrink ht' hf))
    (D.ae.mono fun _ hx => hd t ht' _ hx)).trans (D.shrink_sq ht' hm)

lemma shrink_l2 (hf : ContinuousOn f D.U) (hm : MemLp f 2 D.m) :
    Tendsto (fun t => l2 D.m (f ∘ D.shrink t)) (𝓝[<] (1:ℝ)) (𝓝 (l2 D.m f)) := by
  apply D.contract_l2 hf hm (fun _ ht => (D.cont_shrink ht hf).mono subset_closure)
    (fun _ _ _ _ => le_rfl)
  exact fun x hx => (hf.continuousAt (D.nhds hx)).tendsto.comp (D.shrink_tendsto x)

end Domain

namespace Chart
variable {D : Domain} (c : Chart D)

lemma shrink_weight {f : ℂ → ℂ} (hf : ContinuousOn f D.U)
    (hm : MemLp (fun x => (c.d x:ℂ) * f x) 2 D.m) :
    Tendsto (fun t => l2 D.m (fun x => (c.d x:ℂ) * f (D.shrink t x)))
      (𝓝[<] (1:ℝ)) (𝓝 (l2 D.m (fun x => (c.d x:ℂ) * f x))) := by
  have hc := (Complex.continuous_ofReal.comp_continuousOn c.d_smooth.continuousOn)
  refine D.contract_l2 (hc.mul hf) hm (fun _ ht =>
    hc.mul ((D.cont_shrink ht hf).mono subset_closure)) ?_ ?_
  · intro t ht x hx
    have h' := Ioo_subset_Icc_self ht
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg (c.d_pos hx).le,Real.norm_of_nonneg (c.d_pos (D.shrink_mem h' hx)).le]
    exact mul_le_mul_of_nonneg_right (c.d_shrink h' hx) (norm_nonneg _)
  · intro x hx
    exact tendsto_const_nhds.mul ((hf.continuousAt (D.nhds hx)).tendsto.comp (D.shrink_tendsto x))

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Smooth extension of contracted tests and convergence of their gradients.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace PlanarHotspotsExclusiveProof

lemma smooth_extend {K V : Set ℂ} (hK : IsClosed K) (hV : IsOpen V) (hs : K ⊆ V)
    {f : ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f V) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g f K := by
  obtain ⟨U,ho,hs',hc⟩ := normal_exists_closure_subset hK hV hs
  obtain ⟨φ,hφ,_,hφs,hφe⟩ := exists_contDiff_support_eq_eq_one_iff (n:=⊤) ho hK hs'
  refine ⟨fun x => f x * φ x,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : x ∈ V
    · exact (hf.contDiffAt (hV.mem_nhds hx)).mul hφ.contDiffAt
    · have h0 : x ∉ tsupport φ := by
        rw [tsupport,hφs]
        exact fun hh => hx (hc hh)
      exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => h0 (tsupport_mul_subset_right h)))
  · intro x hx
    dsimp only
    rw [(hφe x).mp hx,mul_one]

namespace Domain

variable (D : Domain) {t : ℝ} {f : ℂ → ℝ}

lemma shrink_real (t : ℝ) (x : ℂ) :
    HasFDerivAt (D.shrink t) (t • ContinuousLinearMap.id ℝ ℂ) x := by
  exact ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const D.p).const_smul t).const_add D.p)

lemma grad_shrink (hf : ContDiffOn ℝ ∞ f D.U) (ht : t ∈ Ioo (0:ℝ) 1)
    {x : ℂ} (hx : x ∈ D.U) :
    gradient (f ∘ D.shrink t) x = t • gradient f (D.shrink t x) := by
  have hm := D.shrink_mem (Ioo_subset_Icc_self ht) hx
  have hd := (hf.contDiffAt (D.nhds hm)).differentiableAt (by simp)
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left,inner_gradient_left,inner_gradient_left,
    fderiv_comp x hd (D.shrink_real t x).differentiableAt,(D.shrink_real t x).fderiv]
  simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,
    smul_eq_mul]

lemma shrink_test (hf : ContDiffOn ℝ ∞ f D.U) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x ∈ D.U, g x = f (D.shrink t x)) ∧
      ∀ x ∈ D.U, gradient g x = t • gradient f (D.shrink t x) := by
  let V := D.shrink t ⁻¹' D.U
  have ho : IsOpen V := D.op.preimage (D.shrink_cont _)
  have hc : closure D.U ⊆ V := fun _ hx => D.shrink_mem_closure ⟨ht.1.le,ht.2⟩ hx
  have hs : ContDiff ℝ ∞ (D.shrink t) := by unfold shrink; fun_prop
  have h : ContDiffOn ℝ ∞ (f ∘ D.shrink t) V := hf.comp hs.contDiffOn (mapsTo_preimage _ _)
  obtain ⟨g,hg,he⟩ := smooth_extend isClosed_closure ho hc h
  refine ⟨g,hg,fun _ hx => he (subset_closure hx),?_⟩
  intro x hx
  have heq : g =ᶠ[𝓝 x] f ∘ D.shrink t := mem_of_superset (D.nhds hx)
    (fun _ hy => he (subset_closure hy))
  exact heq.gradient_eq.trans (D.grad_shrink hf ht hx)

lemma approx_grad (hf : ContDiffOn ℝ ∞ f D.U) (hm : MemLp (gradient f) 2 D.m) :
    Tendsto (fun t => t • l2 D.m (gradient f ∘ D.shrink t))
      (𝓝[<] (1:ℝ)) (𝓝 (l2 D.m (gradient f))) := by
  have hi : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 (1:ℝ)) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using hi.smul (D.shrink_l2 (smoothOn_grad D.op hf).continuousOn hm)

lemma shrink_test_l2 (hf : ContDiffOn ℝ ∞ f D.U) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧
      l2 D.m g = l2 D.m (f ∘ D.shrink t) ∧
      l2 D.m (gradient g) = t • l2 D.m (gradient f ∘ D.shrink t) := by
  obtain ⟨g,hg,h1,h2⟩ := D.shrink_test hf ht
  have hl : MemLp (gradient f ∘ D.shrink t) 2 D.m :=
    D.lp (D.cont_shrink ht (smoothOn_grad D.op hf).continuousOn)
  refine ⟨g,hg,(l2_eq_iff (D.lp hg.continuous.continuousOn)
    (D.lp (D.cont_shrink ht hf.continuousOn))).mpr (D.ae.mono h1),?_⟩
  rw [← l2_smul hl]
  exact (l2_eq_iff (D.lp (continuous_grad hg).continuousOn)
    (f := gradient g) (g := fun x => t • gradient f (D.shrink t x))
      (hl.const_smul t)).mpr (D.ae.mono h2)

end Domain
end PlanarHotspotsExclusiveProof
end
