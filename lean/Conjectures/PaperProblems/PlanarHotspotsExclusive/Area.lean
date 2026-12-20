import Conjectures.PaperProblems.PlanarHotspotsExclusive.Disk
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Variational

/- SPDX-License-Identifier: Apache-2.0
A disk mean-value estimate by averaging rotations.
-/

noncomputable section
open Set Metric Filter MeasureTheory Complex
open scoped Real Topology
namespace PlanarHotspotsExclusiveProof

lemma rot_bij {a : ℂ} (ha : ‖a‖ = 1) : BijOn (fun z => a*z) disk disk := by
  have hne := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero : ‖a‖ ≠ 0)
  refine ⟨fun z hz => ?_,fun _ _ _ _ h => mul_left_cancel₀ hne h,?_⟩
  · rw [mem_ball_zero_iff,norm_mul,ha,one_mul]
    exact mem_ball_zero_iff.mp hz
  · intro z hz
    refine ⟨z/a,?_,mul_div_cancel₀ _ hne⟩
    rw [mem_ball_zero_iff,norm_div,ha,div_one]
    exact mem_ball_zero_iff.mp hz

lemma rot_deriv (a z : ℂ) (_ : z ∈ disk) : HasDerivAt (fun u => a*u) a z := by
  simpa using (hasDerivAt_id' z).const_mul a

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma rot_int {a : ℂ} (ha : ‖a‖ = 1) (f : ℂ → E) :
    (∫ z in disk, f (a*z)) = ∫ z in disk, f z := by
  have h := integral_image (g := fun _ => a) measurableSet_ball (rot_deriv a)
    (rot_bij ha).injOn f
  simpa only [(rot_bij ha).image_eq,ha,one_pow,one_smul] using h.symm

lemma rot_integrable {a : ℂ} (ha : ‖a‖ = 1) {f : ℂ → E} (hi : IntegrableOn f disk) :
    IntegrableOn (fun z => f (a*z)) disk := by
  have h := integrable_image_iff (g := fun _ => a) measurableSet_ball (rot_deriv a)
    (rot_bij ha).injOn f
  simp only [(rot_bij ha).image_eq,ha,one_pow,one_smul] at h
  exact h.mp hi

lemma rotation_mean {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    {z : ℂ} (hz : z ∈ disk) :
    (∫ θ in Ioc (0:ℝ) (2*π), f (circleMap 0 1 θ * z)) = (2*π) • f 0 := by
  have hm : MapsTo (fun u => u*z) (closure (ball (0:ℂ) |(1:ℝ)|)) disk := by
    intro u hu
    have hu1 := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hu)
    rw [abs_one] at hu1
    rw [mem_ball_zero_iff,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu1).trans_lt (mem_ball_zero_iff.mp hz)
  have hd : DifferentiableOn ℂ (fun u => f (u*z)) (closure (ball (0:ℂ) |(1:ℝ)|)) :=
    hf.comp (differentiableOn_id.mul_const _) hm
  have h := hd.diffContOnCl.circleAverage
  rw [Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity),zero_mul] at h
  rw [← h,smul_inv_smul₀ (by positivity : (2:ℝ)*π ≠ 0)]

lemma disk_mean {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) (hi : IntegrableOn f disk) :
    (∫ z in disk, f z) = π • f 0 := by
  let J := Ioc (0:ℝ) (2*π)
  let g : ℝ → ℂ → ℂ := fun θ z => f (circleMap 0 1 θ * z)
  have hrot (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by rw [norm_circleMap_zero,abs_one]
  have hc : ContinuousOn (Function.uncurry g) (J ×ˢ disk) := by
    have h : Continuous (fun p : ℝ × ℂ => circleMap 0 1 p.1 * p.2) := by fun_prop
    exact hf.continuousOn.comp h.continuousOn fun p hp => (rot_bij (hrot p.1)).mapsTo hp.2
  have hi' : Integrable (Function.uncurry g)
      ((volume.restrict J).prod (volume.restrict disk)) := by
    apply (integrable_prod_iff ?_).mpr
    · refine ⟨Eventually.of_forall fun θ => rot_integrable (hrot θ) hi,?_⟩
      have he : (fun θ => ∫ z in disk, ‖Function.uncurry g (θ,z)‖) =
          fun _ : ℝ => ∫ z in disk, ‖f z‖ := by
        funext θ
        exact rot_int (hrot θ) (fun z => ‖f z‖)
      rw [he]
      exact integrable_const _
    · rw [Measure.prod_restrict]
      exact hc.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_ball)
  have h := integral_integral_swap (f := g) hi'
  have he : (fun θ => ∫ z in disk, g θ z) = fun _ : ℝ => ∫ z in disk, f z :=
    funext fun θ => rot_int (hrot θ) f
  have he' : (∫ z in disk, ∫ θ in J, g θ z) = ∫ _z in disk, (2*π) • f 0 :=
    setIntegral_congr_fun measurableSet_ball fun _ hz => rotation_mean hf hz
  have hv : volume.real J = 2*π := by
    rw [Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (by positivity)]
  rw [he,he',setIntegral_const,setIntegral_const,hv,area_disk,smul_comm π] at h
  exact (smul_right_injective ℂ (by positivity : (2:ℝ)*π ≠ 0)) h

lemma disk_sq_mean {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    (hi : IntegrableOn (fun z => ‖f z‖ ^ 2) disk) :
    π * ‖f 0‖ ^ 2 ≤ ∫ z in disk, ‖f z‖ ^ 2 := by
  let μ := (volume : Measure ℂ).restrict disk
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr isBounded_ball.measure_lt_top.ne
  have h2 : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq_norm (hf.continuousOn.aestronglyMeasurable measurableSet_ball)).mpr hi
  have h1 : Integrable f μ := h2.integrable (by norm_num)
  have hL : Integrable (fun z => inner ℝ (f 0) (f z)) μ := h1.inner_const (f 0) |>.congr
    (Eventually.of_forall fun z => real_inner_comm _ _)
  have h : (∫ z in disk, 2 * inner ℝ (f 0) (f z) - ‖f 0‖ ^ 2) ≤ ∫ z in disk, ‖f z‖ ^ 2 := by
    apply integral_mono ((hL.const_mul _).sub (integrable_const _)) hi
    intro z
    have hh := sq_nonneg ‖f 0 - f z‖
    rw [norm_sub_sq_real] at hh
    change 2 * inner ℝ (f 0) (f z) - ‖f 0‖ ^ 2 ≤ ‖f z‖ ^ 2
    linarith
  rw [integral_sub (hL.const_mul _) (integrable_const _),integral_const_mul,integral_inner h1,
    disk_mean hf h1,real_inner_smul_right,real_inner_self_eq_norm_sq,setIntegral_const,area_disk,
    smul_eq_mul] at h
  linarith

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Area bounds on the conformal radius. See also Deng, Jiang and Yang,
arXiv:2612.20931, Lemma 2.6.
-/

noncomputable section
open Set Filter MeasureTheory Metric Complex
open scoped Real ComplexConjugate
namespace PlanarHotspotsExclusiveProof

lemma disk_area_bound {D : Domain} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    (hm : MapsTo f disk D.U) (hi : InjOn f disk) :
    π * ‖deriv f 0‖ ^ 2 ≤ volume.real D.U := by
  have hd : ∀ z ∈ disk, HasDerivAt f (deriv f z) z :=
    fun z hz => (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hsub := hm.image_subset
  have hb := D.bd.subset hsub
  let : IsFiniteMeasure (volume.restrict (f '' disk)) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi' := (integrable_image_iff measurableSet_ball hd hi (fun _ => (1:ℝ))).mp
    (integrable_const _)
  simp only [smul_eq_mul,mul_one] at hi'
  apply (disk_sq_mean (hf.deriv isOpen_ball) hi').trans
  rw [← area_image measurableSet_ball hd hi]
  exact ENNReal.toReal_mono D.bd.measure_lt_top.ne (measure_mono hsub)

namespace Chart
open PlanarHotspotsExclusiveProofOAI.StrictHotSpots.Riemann

variable {D : Domain} (c : Chart D)

lemma conformal_area {x : ℂ} (hx : x ∈ D.U) :
    π * c.d x ^ 2 ≤ volume.real D.U * ‖deriv c.w x‖ ^ 2 := by
  let a := -c.w x
  have ha : ‖a‖ < 1 := by simpa [a] using c.norm_lt hx
  have hm : MapsTo (mobius a) disk disk :=
    fun _ hz => mem_ball_zero_iff.mpr (norm_mobius_lt ha (mem_ball_zero_iff.mp hz))
  have hd : DifferentiableOn ℂ (mobius a) disk :=
    fun _ hz => (hasDerivAt_mobius ha (mem_ball_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
  have hv : InjOn c.v disk := Set.LeftInvOn.injOn c.wv
  have h := disk_area_bound (c.v_diff.comp hd hm) (c.v_mem.comp hm)
    (hv.comp (mobius_injOn ha) hm)
  have h0 : mobius a 0 = c.w x := by simp [a]
  have h1 : HasDerivAt c.v (deriv c.v (c.w x)) (mobius a 0) := by
    rw [h0]
    exact c.at_v (c.w_mem hx)
  rw [(h1.comp 0 (hasDerivAt_mobius_zero ha)).deriv,norm_mul,norm_mobius_zero_deriv ha,
    show ‖a‖ = ‖c.w x‖ from norm_neg _] at h
  have hprod : ‖deriv c.v (c.w x)‖ * ‖deriv c.w x‖ = 1 := by
    rw [← norm_mul,c.vw_deriv hx,norm_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg ‖deriv c.w x‖))
  change π * c.d x ^ 2 ≤ π * (‖deriv c.v (c.w x)‖ * c.d x) ^ 2 * ‖deriv c.w x‖ ^ 2
  rw [mul_assoc,← mul_pow,mul_right_comm _ (c.d x),hprod,one_mul]

lemma conformal_bound {μ : ℝ} (hμ : 0 < μ) (harea : μ * volume.real D.U < 4 * π) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ ∀ x ∈ D.U, μ * c.d x ^ 2 ≤ 4 * σ * ‖deriv c.w x‖ ^ 2 := by
  have hπ := Real.pi_pos
  have ha := D.area_pos
  refine ⟨μ * volume.real D.U / (4 * π),by positivity,(div_lt_one (by positivity)).mpr harea,?_⟩
  intro x hx
  have h := c.conformal_area hx
  field_simp
  linarith

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Strict area estimate by affine tests and second moments.
-/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped ContDiff Real
namespace PlanarHotspotsExclusiveProof.Domain

variable (D : Domain)

lemma strict_lin {k : ℂ} (hk : ‖k‖ = 1) :
    D.mu * (∫ x in D.U, D.center (lin k) x ^ 2) < volume.real D.U := by
  have hu := D.center_sm (lin_sm k)
  have hm := D.center_mean (lin_sm k).continuous
  have h := D.rayleigh hu hm
  have hg (x : ℂ) : gradient (D.center (lin k)) x = k :=
    (D.center_grad _ x).trans (grad_lin _ _)
  have he : (∫ x in D.U, ‖gradient (D.center (lin k)) x‖^2) = volume.real D.U := by
    simp only [hg,hk,one_pow,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one]
  rw [← he]
  refine h.lt_of_ne fun hh => ?_
  have hn : k ≠ 0 := by intro heq; simp [heq] at hk
  apply D.center_lin_ne hn
  have h0 := fundamental D.op hu.continuous.continuousOn (by
    intro f hf
    have hv := D.variation hu hf.sm hm hh
    have hg' (x : ℂ) : inner ℝ k (gradient f x) = fderiv ℝ f x k := by
      rw [real_inner_comm,inner_gradient_left]
    simp only [hg,hg',hf.integral_deriv_zero D.op] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left D.mu_pos.ne')
  filter_upwards [D.ae] with x hx using h0 x hx

def centroid := D.avg (lin 1) + D.avg (lin I) * I

lemma centered_sq (x : ℂ) : ‖x - D.centroid‖ ^ 2 =
    D.center (lin 1) x ^ 2 + D.center (lin I) x ^ 2 := by
  simp only [← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,centroid,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,center]
  simp only [lin,Complex.inner,map_one,mul_one,conj_I,mul_neg,neg_re,mul_re,I_re,I_im]
  ring

lemma mu_area : D.mu * volume.real D.U < 4 * π := by
  have h₁ := D.strict_lin (k:=1) norm_one
  have h₂ := D.strict_lin norm_I
  have h := add_lt_add h₁ h₂
  have hi (k : ℂ) := (D.lp (D.center_sm (lin_sm k)).continuous.continuousOn (q:=2)).integrable_sq
  rw [← mul_add,← integral_add (hi 1) (hi I)] at h
  simp only [← D.centered_sq] at h
  have hh := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (D.moment D.centroid) D.mu_pos.le) h
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 2 * π)] at hh
  apply lt_of_mul_lt_mul_right _ D.area_pos.le
  nlinarith only [hh]

end PlanarHotspotsExclusiveProof.Domain
end
