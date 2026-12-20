import Conjectures.PaperProblems.PlanarHotspotsExclusive.Domain

/- SPDX-License-Identifier: Apache-2.0
The determinant calculation adapts OAI-369, Conformal.lean, to complex coordinates.
OpenAI, openai/math d8a83e95f2784780115951f4e26343f0de305676. See LICENSE and NOTICE.
-/

noncomputable section
open MeasureTheory Set Metric Complex
open scoped Real
namespace PlanarHotspotsExclusiveProof

def cmul (a : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ

lemma cmul_det (a : ℂ) : (cmul a).det = ‖a‖ ^ 2 := by
  change LinearMap.det ((ContinuousLinearMap.toSpanSingleton ℂ a).toLinearMap.restrictScalars ℝ) = _
  simp [LinearMap.det_restrictScalars,Algebra.norm_complex_eq,Complex.normSq_eq_norm_sq]

lemma cmul_jac {U : Set ℂ} {f g : ℂ → ℂ} (hd : ∀ z ∈ U, HasDerivAt f (g z) z) :
    ∀ z ∈ U, HasFDerivWithinAt f (cmul (g z)) U z :=
  fun z hz => ((hd z hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {U : Set ℂ} {f g : ℂ → ℂ}

lemma integral_image (hm : MeasurableSet U) (hd : ∀ z ∈ U, HasDerivAt f (g z) z)
    (hi : InjOn f U) (h : ℂ → E) :
    (∫ z in f '' U, h z) = ∫ z in U, ‖g z‖ ^ 2 • h (f z) := by
  simpa only [cmul_det,abs_sq] using
    integral_image_eq_integral_abs_det_fderiv_smul volume hm (cmul_jac hd) hi h

lemma integrable_image_iff (hm : MeasurableSet U) (hd : ∀ z ∈ U, HasDerivAt f (g z) z)
    (hi : InjOn f U) (h : ℂ → E) :
    IntegrableOn h (f '' U) ↔ IntegrableOn (fun z => ‖g z‖ ^ 2 • h (f z)) U := by
  simpa only [cmul_det,abs_sq] using
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm (cmul_jac hd) hi h

lemma area_image (hm : MeasurableSet U) (hd : ∀ z ∈ U, HasDerivAt f (g z) z)
    (hi : InjOn f U) : volume.real (f '' U) = ∫ z in U, ‖g z‖ ^ 2 := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using integral_image hm hd hi (fun _ => (1:ℝ))

lemma area_ball (a : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball a r) = π * r ^ 2 := by
  rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,ENNReal.coe_toReal,mul_comm]
  rfl

lemma area_disk : volume.real (ball (0:ℂ) 1) = π := by
  rw [area_ball 0 zero_le_one,one_pow,mul_one]

lemma integral_affine {a b : ℂ} (ha : a ≠ 0) (hm : MeasurableSet U) (f : ℂ → E) :
    (∫ z in (fun u => a * u + b) '' U, f z) =
      ‖a‖ ^ 2 • (∫ z in U, f (a * z + b)) := by
  have hd (z) (_ : z ∈ U) : HasDerivAt (fun u => a * u + b) a z := by
    simpa using (((hasDerivAt_id' z).const_mul a).add_const b)
  have hi : InjOn (fun u => a * u + b) U :=
    fun _ _ _ _ e => mul_left_cancel₀ ha (add_right_cancel e)
  rw [integral_image (g := fun _ => a) hm hd hi,integral_smul]

end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Averaging along chords in an open convex set.
-/

noncomputable section
open MeasureTheory Metric Set Complex Filter
open scoped ContDiff
namespace PlanarHotspotsExclusiveProof

lemma smooth_grad {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (gradient f) := by
  exact (InnerProductSpace.toDual ℝ ℂ).symm.contDiff.comp (hf.fderiv_right (by simp))

lemma continuous_grad {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) :=
  (smooth_grad hf).continuous

lemma smoothOn_grad {f : ℂ → ℝ} {U : Set ℂ} (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (gradient f) U :=
  (InnerProductSpace.toDual ℝ ℂ).symm.contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen ho (by simp))

def chord (x y : ℂ) (t : ℝ) : ℂ := x + t • (y-x)

lemma chord_apply (x y : ℂ) (t : ℝ) : chord x y t = (t:ℂ) * y + ((1-t:ℝ):ℂ) * x := by
  unfold chord
  rw [Complex.real_smul]
  push_cast
  ring

lemma chord_flip (x y : ℂ) (t : ℝ) : chord x y t = chord y x (1-t) := by
  unfold chord
  module

lemma chord_deriv (x y : ℂ) (t : ℝ) : HasDerivAt (chord x y) (y-x) t := by
  simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y-x)).const_add x

lemma chord_ftc {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℂ) :
    (∫ t in Icc (0:ℝ) 1, fderiv ℝ f (chord x y t) (y-x)) = f y - f x := by
  have hc : Continuous (fun t => fderiv ℝ f (chord x y t) (y-x)) :=
    ((hf.continuous_fderiv (by simp)).comp (show Continuous (chord x y) by
      unfold chord; fun_prop)).clm_apply continuous_const
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ chord x y)
      (fun t _ => (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (chord_deriv x y t)) (hc.intervalIntegrable _ _)]
  simp [chord]

lemma chord_sq {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (x y : ℂ) {K : ℝ}
    (hK : dist y x ≤ K) :
    (f y - f x) ^ 2 ≤ K ^ 2 * (∫ t in Icc (0:ℝ) 1, ‖gradient f (chord x y t)‖ ^ 2) := by
  let J := Icc (0:ℝ) 1
  let b := fun t => fderiv ℝ f (chord x y t) (y-x)
  let a := f y - f x
  have hc : Continuous (chord x y) := by unfold chord; fun_prop
  have hb : Continuous b :=
    ((hf.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const
  have hg : Continuous (fun t => ‖gradient f (chord x y t)‖ ^ 2) :=
    ((continuous_grad hf).comp hc).norm.pow 2
  have h : (∫ t in J, (2*a)*b t - a^2) ≤
      ∫ t in J, K ^ 2 * ‖gradient f (chord x y t)‖ ^ 2 := by
    apply integral_mono (((hb.continuousOn.integrableOn_Icc).const_mul (2*a)).sub
      (integrable_const (a^2))) (hg.continuousOn.integrableOn_Icc.const_mul _)
    intro t
    have hle : |b t| ≤ K * ‖gradient f (chord x y t)‖ := by
      dsimp only [b]
      rw [← inner_gradient_left,mul_comm K]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) (norm_nonneg _))
    have hs := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rw [sq_abs,mul_pow] at hs
    change (2*a)*b t - a^2 ≤ _
    nlinarith only [hs,sq_nonneg (a-b t)]
  have hJ : volume.real J = 1 := by simp [J,Measure.real]
  have hb' : (∫ t in J, b t) = a := chord_ftc hf x y
  rw [integral_sub (hb.continuousOn.integrableOn_Icc.const_mul _) (integrable_const _),
    integral_const_mul,hb',setIntegral_const,hJ,one_smul,integral_const_mul] at h
  change a^2 ≤ K^2 * (∫ t in J, ‖gradient f (chord x y t)‖ ^ 2)
  linarith

namespace Domain
variable (D : Domain)

lemma prod_int {g : ℂ × ℂ → ℝ} (hg : Continuous g) : Integrable g (D.m.prod D.m) := by
  rw [Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (D.compact.prod D.compact)).mono_set
    (prod_mono subset_closure subset_closure)

lemma triple_int {g : (ℂ × ℂ) × ℝ → ℝ} (hg : Continuous g) :
    Integrable g ((D.m.prod D.m).prod (volume.restrict (Icc (0:ℝ) 1))) := by
  rw [Measure.prod_restrict,Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact
    ((D.compact.prod D.compact).prod isCompact_Icc)).mono_set
    (prod_mono (prod_mono subset_closure subset_closure) (Subset.refl _))

lemma chord_int {x : ℂ} (hx : x ∈ D.U) {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1)
    {g : ℂ → ℝ} (hg : Integrable g D.m) (hn : ∀ z, 0 ≤ g z) :
    (∫ y in D.U, g (chord x y t)) ≤ 4 * ∫ y in D.U, g y := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hsub : (fun y : ℂ => (t:ℂ)*y + ((1-t:ℝ):ℂ)*x) '' D.U ⊆ D.U := by
    rintro _ ⟨y,hy,rfl⟩
    dsimp only
    rw [← chord_apply]
    exact D.cv.add_smul_sub_mem hx hy ⟨ht0.le,ht.2⟩
  have h := integral_mono_measure (Measure.restrict_mono hsub le_rfl) (Eventually.of_forall hn) hg
  rw [integral_affine (by exact_mod_cast ht0.ne') D.ms,norm_real,Real.norm_of_nonneg ht0.le,
    smul_eq_mul] at h
  simp_rw [← chord_apply] at h
  have hpos : 0 ≤ ∫ y in D.U, g (chord x y t) := integral_nonneg fun _ => hn _
  have hsq : 1 ≤ 4*t^2 := by nlinarith [ht.1]
  change _ ≤ 4 * ∫ y, g y ∂D.m
  linarith only [h,mul_le_mul_of_nonneg_right hsq hpos]

lemma chords_int {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {g : ℂ → ℝ} (hg : Continuous g) (hn : ∀ z, 0 ≤ g z) :
    (∫ p : ℂ × ℂ, g (chord p.1 p.2 t) ∂D.m.prod D.m) ≤
      volume.real D.U * (4 * ∫ y in D.U, g y) := by
  let := D.fin
  let C := 4 * ∫ y in D.U, g y
  have he : volume.real D.U * C = ∫ _x in D.U, C := by rw [setIntegral_const,smul_eq_mul]
  have hi : Integrable (fun p : ℂ × ℂ => g (chord p.1 p.2 t)) (D.m.prod D.m) :=
    D.prod_int (hg.comp (by unfold chord; fun_prop))
  rw [he]
  rcases le_total (1/2:ℝ) t with h|h
  · rw [integral_prod _ hi]
    apply integral_mono_ae hi.integral_prod_left (integrable_const _)
    filter_upwards [D.ae] with x hx
    exact D.chord_int hx ⟨h,ht.2⟩ (D.int hg.continuousOn) hn
  · rw [integral_prod_symm _ hi]
    apply integral_mono_ae hi.integral_prod_right (integrable_const _)
    filter_upwards [D.ae] with y hy
    simp only [chord_flip _ _ t]
    exact D.chord_int hy ⟨by linarith,by linarith [ht.1]⟩ (D.int hg.continuousOn) hn

end Domain
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Second moments compared to the disk of equal area.
-/

noncomputable section
open MeasureTheory Set Metric Complex
open scoped Real
namespace PlanarHotspotsExclusiveProof

lemma radial_cap_integral {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), t * max (r ^ 2 - t ^ 2) 0) = r ^ 4 / 4 := by
  have he : Set.EqOn (fun t : ℝ => t * max (r ^ 2 - t ^ 2) 0)
      ((Iio r).indicator (fun t => r^2 * t - t^3)) (Ioi 0) := by
    intro t ht
    dsimp only
    have ht' : 0 < t := ht
    by_cases h : t < r
    · rw [indicator_of_mem (mem_Iio.mpr h),max_eq_left (show 0 ≤ r ^ 2 - t ^ 2 by nlinarith)]
      ring
    · rw [indicator_of_notMem (mt mem_Iio.mp h),max_eq_right (show r ^ 2 - t ^ 2 ≤ 0 by nlinarith),mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi he, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul,
    integral_id,integral_pow]
  norm_num
  ring

lemma cap_integral (a : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ z : ℂ, max (r ^ 2 - ‖z-a‖ ^ 2) 0) = π * r ^ 4 / 2 := by
  rw [integral_sub_right_eq_self (fun z : ℂ => max (r ^ 2 - ‖z‖ ^ 2) 0) a,
    integral_fun_norm_addHaar (volume : Measure ℂ) (fun t => max (r^2 - t^2) 0),
    area_disk,Complex.finrank_real_complex]
  simp only [Nat.reduceSub,pow_one,smul_eq_mul,radial_cap_integral hr,nsmul_eq_mul,Nat.cast_ofNat]
  ring

lemma cap_integrable (a : ℂ) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : ℂ => max (r ^ 2 - ‖z-a‖ ^ 2) 0) volume := by
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply (isCompact_closedBall a r).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  rw [mem_closedBall,dist_eq_norm]
  by_contra! h
  exact hz (max_eq_right (by nlinarith))

theorem Domain.moment (D : Domain) (a : ℂ) :
    volume.real D.U ^ 2 / (2 * π) ≤ ∫ z in D.U, ‖z - a‖ ^ 2 := by
  let r := Real.sqrt (volume.real D.U / π)
  have hr : 0 < r := Real.sqrt_pos.mpr (div_pos D.area_pos Real.pi_pos)
  have he : r ^ 2 = volume.real D.U / π :=
    Real.sq_sqrt (div_pos D.area_pos Real.pi_pos).le
  have hi := cap_integrable a hr
  have hq : IntegrableOn (fun z : ℂ => ‖z - a‖ ^ 2) D.U := D.int (by fun_prop)
  let := D.fin
  have h : (∫ z in D.U, r ^ 2 - ‖z-a‖ ^ 2) ≤ π * r ^ 4 / 2 := by
    rw [← cap_integral a hr]
    apply le_trans _ (setIntegral_le_integral (s := D.U) hi (Filter.Eventually.of_forall fun _ =>
      le_max_right _ _))
    exact integral_mono ((integrable_const _).sub hq) hi.integrableOn (fun _ => le_max_left _ _)
  rw [integral_sub (integrable_const _) hq,setIntegral_const,smul_eq_mul,show r ^ 4 = (r ^ 2)^2 by ring,he] at h
  have hπ := Real.pi_pos
  field_simp at h ⊢
  linarith

end PlanarHotspotsExclusiveProof
end
