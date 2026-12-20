import Conjectures.Erdos.P114.M4405
import Conjectures.Erdos.P114.M4470
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Conjectures.Erdos.P114.M4483
import Conjectures.Erdos.P114.M4477
section
noncomputable section
open Complex MeasureTheory Set Filter
namespace EHP
theorem ae_rotating_root_height (ξ : ℂ) (h : ℝ) (hh : 0<h) :
    ∀ᵐ θ : ℝ, normalProjection θ ξ≠h := by
  by_cases hξ : ξ=0
  · subst ξ
    exact Eventually.of_forall (fun _ => by simpa [normalProjection] using hh.ne)
  have hnorm := (norm_pos_iff.mpr hξ).ne'
  have he (θ : ℝ) : normalProjection θ ξ=‖ξ‖*Real.sin (ξ.arg-θ) := by
    rw [normalProjection,clockwise_rotation_polar,circleMap_zero_im]
  by_cases hex : ∃ a : ℝ, normalProjection a ξ=h
  · obtain ⟨a,ha⟩ := hex
    have hct : {θ : ℝ | normalProjection θ ξ=h}.Countable := by
      let f := fun k : ℤ => ξ.arg-(2*(k:ℝ)*Real.pi+(ξ.arg-a))
      let g := fun k : ℤ => ξ.arg-((2*(k:ℝ)+1)*Real.pi-(ξ.arg-a))
      apply ((Set.countable_range f).union (Set.countable_range g)).mono
      intro θ hθ
      have heq : Real.sin (ξ.arg-a)=Real.sin (ξ.arg-θ) :=
        mul_left_cancel₀ hnorm (by simpa only [←he] using ha.trans hθ.symm)
      obtain ⟨k,hk|hk⟩ := Real.sin_eq_sin_iff.mp heq
      · exact Or.inl ⟨k,by dsimp [f]; linarith only [hk]⟩
      · exact Or.inr ⟨k,by dsimp [g]; linarith only [hk]⟩
    rw [ae_iff]
    simpa only [not_not] using hct.measure_zero volume
  · exact Eventually.of_forall (fun θ heq => hex ⟨θ,heq⟩)
theorem intervalIntegrable_endpoint_arg (f : ℝ → ℂ) (hf : Measurable f) (a b : ℝ) :
    IntervalIntegrable (fun t => (f t).arg) volume a b :=
  (intervalIntegrable_const (c:=Real.pi)).mono_fun' (Complex.measurable_arg.comp hf).aestronglyMeasurable
    (Eventually.of_forall (fun t => by simpa only [Real.norm_eq_abs] using Complex.abs_arg_le_pi (f t)))
def rotatingRootDrop (ξ : ℂ) (s h θ : ℝ) : ℝ :=
  horizontalRootArgument (Complex.exp (-(θ:ℂ)*I)*ξ) h (-s)-
  horizontalRootArgument (Complex.exp (-(θ:ℂ)*I)*ξ) h s
theorem measurable_rotatingRootDrop (ξ : ℂ) (s : ℝ) :
    Measurable (fun v : ℝ×ℝ => rotatingRootDrop ξ s v.2 v.1) := by
  unfold rotatingRootDrop horizontalRootArgument
  exact (Complex.measurable_arg.comp (by fun_prop)).sub (Complex.measurable_arg.comp (by fun_prop))
theorem intervalIntegrable_rotatingRootDrop (ξ : ℂ) (s h a b : ℝ) :
    IntervalIntegrable (rotatingRootDrop ξ s h) volume a b := by
  unfold rotatingRootDrop horizontalRootArgument
  exact (intervalIntegrable_endpoint_arg _ (by fun_prop) a b).sub
    (intervalIntegrable_endpoint_arg _ (by fun_prop) a b)
theorem intervalIntegrable_above_root (ξ : ℂ) (h a b : ℝ) :
    IntervalIntegrable (fun θ => if h<normalProjection θ ξ then (1:ℝ) else 0) volume a b := by
  have hm : MeasurableSet {θ : ℝ | h<normalProjection θ ξ} :=
    measurableSet_lt measurable_const (by unfold normalProjection; fun_prop)
  apply (intervalIntegrable_const (c:=(1:ℝ))).mono_fun'
    ((Measurable.ite hm measurable_const measurable_const).aestronglyMeasurable)
  exact Eventually.of_forall (fun θ => by by_cases hθ : h<normalProjection θ ξ <;> simp [hθ])
end EHP
end
end
section
noncomputable section
open Complex Set
namespace EHP
theorem horizontal_drop_abs_lt_pi (zL zR ζ : ℂ)
    (hh : zL.im=zR.im) (hex : ζ.im≠zR.im) :
    |(zL-ζ).arg-(zR-ζ).arg|<Real.pi := by
  rcases lt_or_gt_of_ne hex with h|h
  · have hp : 0<(zR-ζ).im := by simpa using sub_pos.mpr h
    have hm : 0<(zL-ζ).im := by simpa [sub_im,hh] using hp
    have hp' := Complex.arg_nonneg_iff.mpr hp.le
    have hm' := Complex.arg_nonneg_iff.mpr hm.le
    have hp'' := Complex.arg_lt_pi_iff.mpr (Or.inr hp.ne')
    have hm'' := Complex.arg_lt_pi_iff.mpr (Or.inr hm.ne')
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  · have hp : (zR-ζ).im<0 := by simpa using sub_neg.mpr h
    have hm : (zL-ζ).im<0 := by simpa [sub_im,hh] using hp
    have hp' := Complex.arg_neg_iff.mpr hp
    have hm' := Complex.arg_neg_iff.mpr hm
    have hp'' := Complex.neg_pi_lt_arg (zR-ζ)
    have hm'' := Complex.neg_pi_lt_arg (zL-ζ)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
private theorem angle_eq_on_Ioc {a b : ℝ} (ha : a∈Ioc (-Real.pi) Real.pi)
    (hb : b∈Ioc (-Real.pi) Real.pi) (hab : (a:Real.Angle)=(b:Real.Angle)) : a=b := by
  simpa only [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ha,
    Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hb] using congrArg Real.Angle.toReal hab
private theorem angle_eq_on_positive_turn {a b : ℝ} (ha : 0<a ∧ a≤2*Real.pi)
    (hb : 0<b ∧ b≤2*Real.pi) (hab : (a:Real.Angle)=(b:Real.Angle)) : a=b := by
  have hs : a-Real.pi=b-Real.pi := angle_eq_on_Ioc ⟨by linarith [ha.1],by linarith [ha.2]⟩
    ⟨by linarith [hb.1],by linarith [hb.2]⟩ (by simp only [Real.Angle.coe_sub,hab])
  linarith
theorem horizontal_drop_inner_factor (zL zR ζ : ℂ)
    (hmre : zL.re<0) (hpre : 0<zR.re) (him : 0<zR.im) (hh : zL.im=zR.im)
    (hr : ‖zL‖=‖zR‖) (hb : ‖ζ‖≤‖zR‖) (hex : ζ.im≠zR.im) :
    (zL-ζ).arg-(zR-ζ).arg =
      (zL.arg-zR.arg)+(1-ζ/zL).arg-(1-ζ/zR).arg-
        (if zR.im<ζ.im then 2*Real.pi else 0) := by
  have hp₀ : zR≠0 := ne_of_apply_ne Complex.re (by simpa using hpre.ne')
  have hm₀ : zL≠0 := ne_of_apply_ne Complex.re (by simpa using hmre.ne)
  have factor (z : ℂ) (hz : z≠0) (him' : z.im=zR.im) :
      z*(1-ζ/z)=z-ζ ∧ 1-ζ/z≠0 := by
    have he : z*(1-ζ/z)=z-ζ := by field_simp
    refine ⟨he,fun h => hex ?_⟩
    rw [h,mul_zero] at he
    exact (congrArg Complex.im (sub_eq_zero.mp he.symm).symm).trans him'
  have fm := factor zL hm₀ hh
  have fp := factor zR hp₀ rfl
  have bound (z : ℂ) (hz : z≠0) (he : ‖z‖=‖zR‖) :=
    abs_lt.mp (abs_arg_one_sub_of_norm_le_one (ζ/z) (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz)).mpr (he.symm ▸ hb)))
  have bm := bound zL hm₀ hr
  have bp := bound zR hp₀ rfl
  have ap := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hpre))
  have right : (zR-ζ).arg=zR.arg+(1-ζ/zR).arg := by
    rw [←fp.1]
    exact Complex.arg_mul hp₀ fp.2 ⟨by linarith [ap.1,bp.1],by linarith [ap.2,bp.2]⟩
  have am : Real.pi/2<zL.arg := by
    apply lt_of_not_ge
    intro harg
    rcases Complex.arg_le_pi_div_two_iff.mp harg with hx|hy
    · exact hmre.not_ge hx
    · rw [hh] at hy; exact him.not_gt hy
  have mpos : 0<zL.arg+(1-ζ/zL).arg := by linarith [bm.1]
  have mmax : zL.arg+(1-ζ/zL).arg≤2*Real.pi := by
    linarith [Complex.arg_le_pi zL,bm.2,Real.pi_pos]
  have ha := Complex.arg_mul_coe_angle hm₀ fm.2
  rw [fm.1,←Real.Angle.coe_add] at ha
  rw [right]
  split_ifs with h
  · have hbim : (zL-ζ).im<0 := by simpa [sub_im,hh] using sub_neg.mpr h
    have he : (zL-ζ).arg+2*Real.pi=zL.arg+(1-ζ/zL).arg := by
      apply angle_eq_on_positive_turn ⟨by linarith [Complex.neg_pi_lt_arg (zL-ζ),Real.pi_pos],
        by linarith [Complex.arg_neg_iff.mpr hbim]⟩ ⟨mpos,mmax⟩
      simpa only [Real.Angle.coe_add,Real.Angle.coe_two_pi,add_zero] using
        (show ((zL-ζ).arg:Real.Angle)=(zL.arg:Real.Angle)+((1-ζ/zL).arg:Real.Angle) by
          simpa only [Real.Angle.coe_add] using ha)
    linarith
  · have hpos : 0<(zL-ζ).im := by
      simpa [sub_im,hh] using sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt h) hex)
    have hzpos : 0<(zL-ζ).arg := lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hpos.le)
      (fun e => hpos.ne' (Complex.arg_eq_zero_iff.mp e.symm).2)
    have he := angle_eq_on_positive_turn ⟨hzpos,by linarith [Complex.arg_le_pi (zL-ζ),Real.pi_pos]⟩
      ⟨mpos,mmax⟩ ha
    linarith
theorem horizontal_drop_outer_factor (zL zR ζ : ℂ) (hζ : ζ≠0)
    (hr : ‖zL‖=‖zR‖) (hb : ‖zR‖≤‖ζ‖) (hh : zL.im=zR.im) (hex : ζ.im≠zR.im) :
    (zL-ζ).arg-(zR-ζ).arg=(1-zL/ζ).arg-(1-zR/ζ).arg := by
  have hf (z : ℂ) (hz : z.im=zR.im) :
      ((z-ζ).arg:Real.Angle)=((-ζ).arg:Real.Angle)+((1-z/ζ).arg:Real.Angle) := by
    have he : (-ζ)*(1-z/ζ)=z-ζ := by field_simp; ring
    have hf₀ : 1-z/ζ≠0 := by
      intro hf
      rw [hf,mul_zero] at he
      exact hex ((congrArg Complex.im (sub_eq_zero.mp he.symm).symm).trans hz)
    simpa only [he] using Complex.arg_mul_coe_angle (neg_ne_zero.mpr hζ) hf₀
  have bounds (z : ℂ) (hz : ‖z‖≤‖ζ‖) :=
    abs_lt.mp (abs_arg_one_sub_of_norm_le_one (z/ζ) (by
      rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hζ)).mpr hz))
  have hbm := bounds zL (hr.trans_le hb)
  have hbp := bounds zR hb
  have hdiff := abs_lt.mp (horizontal_drop_abs_lt_pi zL zR ζ hh hex)
  apply angle_eq_on_Ioc ⟨hdiff.1,hdiff.2.le⟩ ⟨by linarith [hbm.1,hbp.2],by linarith [hbm.2,hbp.1]⟩
  simp only [Real.Angle.coe_sub,hf zL hh,hf zR rfl,add_sub_add_left_eq_sub]
end EHP
end
end
section
noncomputable section
open Complex Set MeasureTheory Filter
namespace EHP
private theorem inner_angular_correction (ξ z : ℂ) (h : ‖ξ‖≤‖z‖) (hz : z≠0) :
    (∫ θ in (0:ℝ)..2*Real.pi, (1-Complex.exp (-(θ:ℂ)*I)*ξ/z).arg)=0 := by
  simp_rw [mul_div_assoc]
  exact integral_arg_one_sub_clockwise _ (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hz)).mpr h)
private theorem outer_angular_correction (ξ z : ℂ) (h : ‖z‖≤‖ξ‖) (hξ : ξ≠0) :
    (∫ θ in (0:ℝ)..2*Real.pi, (1-z/(Complex.exp (-(θ:ℂ)*I)*ξ)).arg)=0 := by
  have he (θ : ℝ) : z/(Complex.exp (-(θ:ℂ)*I)*ξ)=Complex.exp ((θ:ℂ)*I)*(z/ξ) := by
    rw [neg_mul,Complex.exp_neg]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  simp_rw [he]
  exact integral_arg_one_sub_counterclockwise _ (by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr hξ)).mpr h)
theorem rotatingRootDrop_inner_integral (ξ : ℂ) (s h : ℝ) (hs : 0<s) (hh : 0<h)
    (hb : ‖ξ‖≤‖(s:ℂ)+(h:ℂ)*I‖) :
    (∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ)=
      2*Real.pi*(2*Real.arctan (s/h))-
        2*Real.pi*∫ θ in (0:ℝ)..2*Real.pi, if h<normalProjection θ ξ then (1:ℝ) else 0 := by
  let zL : ℂ := ((-s:ℝ):ℂ)+(h:ℂ)*I
  let zR : ℂ := (s:ℂ)+(h:ℂ)*I
  let rot := fun θ : ℝ => Complex.exp (-(θ:ℂ)*I)*ξ
  have him : zL.im=zR.im := by simp [zL,zR]
  have hzL : zL≠0 := ne_of_apply_ne Complex.im (by simpa [zL] using hh.ne')
  have hzR : zR≠0 := ne_of_apply_ne Complex.im (by simpa [zR] using hh.ne')
  have hnorm : ‖zL‖=‖zR‖ := horizontal_endpoint_norm s h
  have hbase : zL.arg-zR.arg=2*Real.arctan (s/h) := by
    simpa [horizontalRootArgument,zL,zR] using horizontalRootArgument_model_decrease h s hh
  let eL := fun θ : ℝ => (1-rot θ/zL).arg
  let eR := fun θ : ℝ => (1-rot θ/zR).arg
  let step := fun θ : ℝ => if h<normalProjection θ ξ then (1:ℝ) else 0
  have hiL : IntervalIntegrable eL volume 0 (2*Real.pi) :=
    intervalIntegrable_endpoint_arg _ (by dsimp only [rot]; fun_prop) _ _
  have hiR : IntervalIntegrable eR volume 0 (2*Real.pi) :=
    intervalIntegrable_endpoint_arg _ (by dsimp only [rot]; fun_prop) _ _
  have hiS : IntervalIntegrable step volume 0 (2*Real.pi) := intervalIntegrable_above_root _ _ _ _
  have he : (∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ)=
      ∫ θ in (0:ℝ)..2*Real.pi, 2*Real.arctan (s/h)+eL θ-eR θ-2*Real.pi*step θ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_rotating_root_height ξ h hh] with θ hex _
    have ht := horizontal_drop_inner_factor zL zR (rot θ)
      (by simpa [zL] using neg_lt_zero.mpr hs) (by simpa [zR] using hs) (by simpa [zR] using hh)
      him hnorm (by simpa [rot,neg_mul,Complex.exp_neg] using hb)
      (by simpa [rot,zR,normalProjection] using hex)
    rw [hbase] at ht
    change (zL-rot θ).arg-(zR-rot θ).arg=_
    rw [ht]
    by_cases hhθ : h<normalProjection θ ξ <;> simp [step,eL,eR,zR,rot,normalProjection] at hhθ ⊢
  rw [he,intervalIntegral.integral_sub ((intervalIntegrable_const.add hiL).sub hiR) (hiS.const_mul _),
    intervalIntegral.integral_sub (intervalIntegrable_const.add hiL) hiR,
    intervalIntegral.integral_add intervalIntegrable_const hiL,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const]
  have hL : (∫ θ in (0:ℝ)..2*Real.pi, eL θ)=0 := inner_angular_correction ξ zL (hnorm.symm ▸ hb) hzL
  have hR : (∫ θ in (0:ℝ)..2*Real.pi, eR θ)=0 := inner_angular_correction ξ zR hb hzR
  simp only [hL,hR,add_zero,sub_zero,smul_eq_mul,step]
  rw [intervalIntegral.integral_const_mul (2*Real.pi)]
  ring
theorem rotatingRootDrop_outer_integral (ξ : ℂ) (s h : ℝ) (hs : 0<s) (hh : 0<h)
    (hb : ‖(s:ℂ)+(h:ℂ)*I‖≤‖ξ‖) :
    (∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ)=0 := by
  let zL : ℂ := ((-s:ℝ):ℂ)+(h:ℂ)*I
  let zR : ℂ := (s:ℂ)+(h:ℂ)*I
  let rot := fun θ : ℝ => Complex.exp (-(θ:ℂ)*I)*ξ
  have hξ : ξ≠0 := norm_pos_iff.mp (hs.trans_le ((horizontal_endpoint_norm_ge s h hs.le).trans hb))
  have hnorm : ‖zL‖=‖zR‖ := horizontal_endpoint_norm s h
  let eL := fun θ : ℝ => (1-zL/rot θ).arg
  let eR := fun θ : ℝ => (1-zR/rot θ).arg
  have he : (∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ)=
      ∫ θ in (0:ℝ)..2*Real.pi, eL θ-eR θ := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_rotating_root_height ξ h hh] with θ hex _
    exact horizontal_drop_outer_factor zL zR (rot θ) (mul_ne_zero (Complex.exp_ne_zero _) hξ)
      hnorm (by simpa [rot,neg_mul,Complex.exp_neg] using hb) (by simp [zL,zR])
      (by simpa [rot,zR,normalProjection] using hex)
  have hiL : IntervalIntegrable eL volume 0 (2*Real.pi) := intervalIntegrable_endpoint_arg _
    (by dsimp only [rot]; fun_prop) _ _
  have hiR : IntervalIntegrable eR volume 0 (2*Real.pi) := intervalIntegrable_endpoint_arg _
    (by dsimp only [rot]; fun_prop) _ _
  have hL : (∫ θ in (0:ℝ)..2*Real.pi, eL θ)=0 := outer_angular_correction ξ zL (hnorm.trans_le hb) hξ
  have hR : (∫ θ in (0:ℝ)..2*Real.pi, eR θ)=0 := outer_angular_correction ξ zR hb hξ
  rw [he,intervalIntegral.integral_sub hiL hiR,hL,hR,sub_self]
theorem rotatingRootDrop_integral_lower (ξ : ℂ) (s h : ℝ) (hs : 0<s) (hh : 0<h) :
    2*Real.pi*(2*Real.arctan (s/h))-2*Real.pi*
      (∫ θ in (0:ℝ)..2*Real.pi, if h<normalProjection θ ξ then (1:ℝ) else 0) ≤
        ∫ θ in (0:ℝ)..2*Real.pi, rotatingRootDrop ξ s h θ := by
  let R := ‖(s:ℂ)+(h:ℂ)*I‖
  by_cases hb : ‖ξ‖≤R
  · exact (rotatingRootDrop_inner_integral ξ s h hs hh hb).symm.le
  have hR : 0<R := hs.trans_le (horizontal_endpoint_norm_ge s h hs.le)
  have hb' : R<‖ξ‖ := lt_of_not_ge hb
  let q := R/‖ξ‖
  let η : ℂ := (q:ℂ)*ξ
  have hq : 0<q := div_pos hR (hR.trans hb')
  have hq1 : q≤1 := (div_le_one (hR.trans hb')).mpr hb'.le
  have he : ‖η‖=R := by simp [η,q,Complex.norm_real,hR.le,div_mul_cancel₀ _ (hR.trans hb').ne']
  have houter := rotatingRootDrop_outer_integral η s h hs hh he.ge
  have hinner := rotatingRootDrop_inner_integral η s h hs hh he.le
  rw [houter] at hinner
  rw [rotatingRootDrop_outer_integral ξ s h hs hh hb'.le]
  have hsub : (∫ θ in (0:ℝ)..2*Real.pi, if h<normalProjection θ η then (1:ℝ) else 0) ≤
      ∫ θ in (0:ℝ)..2*Real.pi, if h<normalProjection θ ξ then (1:ℝ) else 0 := by
    apply intervalIntegral.integral_mono (by positivity) (intervalIntegrable_above_root _ _ _ _)
      (intervalIntegrable_above_root _ _ _ _)
    intro θ
    have hproj : normalProjection θ η=q*normalProjection θ ξ := by
      dsimp only [normalProjection,η]
      rw [show Complex.exp (-(θ:ℂ)*I)*((q:ℂ)*ξ)=(q:ℂ)*(Complex.exp (-(θ:ℂ)*I)*ξ) by ring]
      simp
    by_cases hθ : h<normalProjection θ η
    · have hpos : 0<normalProjection θ ξ := (mul_pos_iff_of_pos_left hq).mp (hproj ▸ hh.trans hθ)
      have hθ' : h<normalProjection θ ξ :=
        hθ.trans_le (hproj.trans_le (mul_le_of_le_one_left hpos.le hq1))
      simp [hθ,hθ']
    · simp [hθ]; split_ifs <;> norm_num
  linarith only [hinner,mul_le_mul_of_nonneg_left hsub (show 0≤2*Real.pi by positivity)]
end EHP
end
end
section
noncomputable section
open Complex MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace EHP
private theorem ofReal_integral_full_turn (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 (2*Real.pi)) (hpos : ∀ᵐ θ : ℝ, 0≤f θ) :
    ENNReal.ofReal (∫ θ in (0:ℝ)..2*Real.pi, f θ)=
      ∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ENNReal.ofReal (f θ) := by
  rw [intervalIntegral.integral_of_le (by positivity),←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ofReal_integral_eq_lintegral_ofReal hf.1 (ae_restrict_of_ae hpos)
theorem rotatingRootDrop_lt_pi (ξ : ℂ) (s h θ : ℝ) (he : normalProjection θ ξ≠h) :
    rotatingRootDrop ξ s h θ<Real.pi := by
  apply (abs_lt.mp (horizontal_drop_abs_lt_pi (((-s:ℝ):ℂ)+(h:ℂ)*I)
    ((s:ℂ)+(h:ℂ)*I) (Complex.exp (-(θ:ℂ)*I)*ξ) (by simp)
    (by simpa [normalProjection] using he))).2
theorem lintegral_angular_root_phase_loss (ξ : ℂ) (s h : ℝ) (hs : 0<s) (hh : 0<h) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ENNReal.ofReal (1-rotatingRootDrop ξ s h θ/Real.pi)) ≤
      ENNReal.ofReal (4*h/s)+2*∫⁻ θ in Icc (0:ℝ) (2*Real.pi),
        if h<normalProjection θ ξ then (1:ℝ≥0∞) else 0 := by
  let f := fun θ : ℝ => 1-rotatingRootDrop ξ s h θ/Real.pi
  let b := fun θ : ℝ => if h<normalProjection θ ξ then (1:ℝ) else 0
  have hi := intervalIntegrable_rotatingRootDrop ξ s h 0 (2*Real.pi)
  have hi' : IntervalIntegrable f volume 0 (2*Real.pi) :=
    intervalIntegrable_const.sub (by simpa only [div_eq_mul_inv] using hi.mul_const Real.pi⁻¹)
  have hfpos : ∀ᵐ θ : ℝ, 0≤f θ := by
    filter_upwards [ae_rotating_root_height ξ h hh] with θ hθ
    exact sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (rotatingRootDrop_lt_pi ξ s h θ hθ).le)
  have hbpos (θ : ℝ) : 0≤b θ := by dsimp only [b]; split_ifs <;> norm_num
  have hdiff := rotatingRootDrop_integral_lower ξ s h hs hh
  have hangle := Real.arctan_inv_of_pos (div_pos hh hs)
  rw [inv_div] at hangle
  have hn : (∫ θ in (0:ℝ)..2*Real.pi, f θ) ≤ 4*h/s+2*∫ θ in (0:ℝ)..2*Real.pi,b θ := by
    dsimp only [f]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (by simpa only [div_eq_mul_inv] using hi.mul_const Real.pi⁻¹),
      intervalIntegral.integral_div,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    have hdiv := div_le_div_of_nonneg_right hdiff Real.pi_pos.le
    change (2*Real.pi*(2*Real.arctan (s/h))-2*Real.pi*
      (∫ θ in (0:ℝ)..2*Real.pi, b θ))/Real.pi ≤ _ at hdiv
    rw [show (2*Real.pi*(2*Real.arctan (s/h))-2*Real.pi*
      (∫ θ in (0:ℝ)..2*Real.pi, b θ))/Real.pi =
      4*Real.arctan (s/h)-2*(∫ θ in (0:ℝ)..2*Real.pi, b θ) by
        field_simp; ring] at hdiv
    have h₁ := Real.arctan_le_self (div_nonneg hh.le hs.le)
    rw [mul_div_assoc]
    linarith only [hdiv,hangle,h₁]
  have hbo := ofReal_integral_full_turn b (intervalIntegrable_above_root _ _ _ _)
    (Eventually.of_forall hbpos)
  have hstep (θ : ℝ) : ENNReal.ofReal (b θ)=
      (if h<normalProjection θ ξ then (1:ℝ≥0∞) else 0) := by dsimp only [b]; split_ifs <;> simp
  simp_rw [hstep] at hbo
  have hout := ENNReal.ofReal_le_ofReal hn
  rw [ofReal_integral_full_turn f hi' hfpos,
    ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg_of_forall (by positivity) hbpos)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),hbo] at hout
  simpa only [f,ENNReal.ofReal_ofNat] using hout
theorem lintegral_root_phase_loss (ξ : ℂ) (s H : ℝ) (hs : 0<s) (hH : 0<H) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      ENNReal.ofReal (1-rotatingRootDrop ξ s h θ/Real.pi)) ≤
        ENNReal.ofReal (2*H^2/s)+4*(‖ξ‖₊:ℝ≥0∞) := by
  let A := Icc (0:ℝ) (2*Real.pi)
  let B := Ioo (0:ℝ) H
  let loss := fun θ h : ℝ => ENNReal.ofReal (1-rotatingRootDrop ξ s h θ/Real.pi)
  let above := fun θ h : ℝ => if h<normalProjection θ ξ then (1:ℝ≥0∞) else 0
  have hm : Measurable (Function.uncurry loss) := ENNReal.measurable_ofReal.comp
    (measurable_const.sub ((measurable_rotatingRootDrop ξ s).div_const Real.pi))
  have hma : Measurable (Function.uncurry above) := by
    apply Measurable.ite
    · unfold normalProjection; exact measurableSet_lt (by fun_prop) (by fun_prop)
    · exact measurable_const
    · exact measurable_const
  have hswap : (∫⁻ θ in A, ∫⁻ h in B, loss θ h)=∫⁻ h in B, ∫⁻ θ in A, loss θ h :=
    lintegral_lintegral_swap hm.aemeasurable
  have hswap' : (∫⁻ h in B, ∫⁻ θ in A, above θ h)=∫⁻ θ in A, ∫⁻ h in B, above θ h :=
    (lintegral_lintegral_swap hma.aemeasurable).symm
  have hr : (∫⁻ h in B, ENNReal.ofReal (4*h/s))=ENNReal.ofReal (2*H^2/s) := by
    dsimp only [B]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hi : IntervalIntegrable (fun h : ℝ => 4*h/s) volume 0 H :=
      (by fun_prop : Continuous (fun h : ℝ => 4*h/s)).intervalIntegrable _ _
    have hnn : ∀ᵐ h : ℝ ∂volume.restrict (Ioc 0 H), 0≤4*h/s :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun h hh => div_nonneg (mul_nonneg (by norm_num) hh.1.le) hs.le)
    rw [←ofReal_integral_eq_lintegral_ofReal hi.1 hnn,←intervalIntegral.integral_of_le hH.le,
      intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_id]
    congr 1
    ring
  change (∫⁻ θ in A, ∫⁻ h in B, loss θ h)≤_
  rw [hswap]
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono
    (fun h hh => lintegral_angular_root_phase_loss ξ s h hs hh.1))).trans ?_
  change (∫⁻ h in B, ENNReal.ofReal (4*h/s)+2*∫⁻ θ in A, above θ h)≤_
  rw [lintegral_add_left (by fun_prop),lintegral_const_mul' _ _ (by norm_num),hr,hswap']
  refine add_le_add le_rfl ?_
  calc
    2*∫⁻ θ in A, ∫⁻ h in B, above θ h ≤ 2*(2*(‖ξ‖₊:ℝ≥0∞)) :=
      mul_le_mul_right (lintegral_root_above_height_le ξ H) 2
    _ = _ := by ring
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Set Filter
open scoped ENNReal NNReal
namespace EHP
def averagedSliceCost {m : ℕ} (F : ℂ[X]) (ξ : Fin m → ℂ) (s θ h : ℝ) : ℝ≥0∞ :=
  (∑ i, ENNReal.ofReal (1-rotatingRootDrop (ξ i) s h θ/Real.pi))+
    ((F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 θ h)
set_option maxHeartbeats 1000000 in
private theorem measurable_missing_slice_count (F : ℂ[X]) :
    Measurable (fun z : ℝ×ℝ => (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 z.1 z.2) := by
  simpa only [Function.comp_def] using! (measurable_const (a:=(F.natDegree:ℝ≥0∞))).sub
    ((measurable_polynomialAngularCount F).comp (show Measurable (fun v : ℝ×ℝ => (0,v)) by fun_prop))
private theorem measurable_single_root_loss (ξ : ℂ) (s : ℝ) :
    Measurable (fun z : ℝ×ℝ => ENNReal.ofReal (1-rotatingRootDrop ξ s z.2 z.1/Real.pi)) :=
  ENNReal.measurable_ofReal.comp (measurable_const.sub ((measurable_rotatingRootDrop ξ s).div_const _))
theorem measurable_averagedSliceCost {m : ℕ} (F : ℂ[X]) (ξ : Fin m → ℂ) (s : ℝ) :
    Measurable (Function.uncurry (averagedSliceCost F ξ s)) :=
  (Finset.measurable_sum Finset.univ (fun i _ => measurable_single_root_loss (ξ i) s)).add
    (measurable_missing_slice_count F)
theorem averagedSliceCost_integral_le {m : ℕ} (F : ℂ[X]) (hF : F.Monic) (hn : 0<F.natDegree)
    (ξ : Fin m → ℂ) (s H : ℝ) (hs : 0<s) (hH : 0<H) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H, averagedSliceCost F ξ s θ h) ≤
      ENNReal.ofReal ((m:ℝ)*(2*H^2/s)+4*(∑ i, ‖ξ i‖)+2*lineDeficit F) := by
  let μ := volume.restrict (Icc (0:ℝ) (2*Real.pi))
  let ν := volume.restrict (Ioo (0:ℝ) H)
  let loss := fun (i : Fin m) (z : ℝ×ℝ) => ENNReal.ofReal (1-rotatingRootDrop (ξ i) s z.2 z.1/Real.pi)
  let miss := fun z : ℝ×ℝ => (F.natDegree:ℝ≥0∞)-polynomialAngularCount F 0 z.1 z.2
  have hi (i : Fin m) : (∫⁻ z, loss i z ∂μ.prod ν)≤
      ENNReal.ofReal (2*H^2/s)+4*(‖ξ i‖₊:ℝ≥0∞) := by
    rw [lintegral_prod _ (measurable_single_root_loss _ _).aemeasurable]
    exact lintegral_root_phase_loss (ξ i) s H hs hH
  have hmiss : (∫⁻ z, miss z ∂μ.prod ν)≤ENNReal.ofReal (2*lineDeficit F) := by
    rw [lintegral_prod _ (measurable_missing_slice_count _).aemeasurable]
    exact bounded_positive_height_missing_intersections F hF hn H
  rw [lintegral_lintegral (measurable_averagedSliceCost F ξ s).aemeasurable]
  change (∫⁻ z, (∑ i, loss i z)+miss z ∂μ.prod ν)≤_
  rw [lintegral_add_left (Finset.measurable_sum Finset.univ (fun i _ => measurable_single_root_loss (ξ i) s)),
    lintegral_finsetSum _ (fun i _ => measurable_single_root_loss (ξ i) s)]
  refine (add_le_add (Finset.sum_le_sum (fun i _ => hi i)) hmiss).trans_eq ?_
  have hcoef : 0≤2*H^2/s := by positivity
  have hδ := lineDeficit_nonneg F hF hn
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ←Finset.mul_sum,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity : (0:ℝ)≤m),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  simp only [ENNReal.ofReal_natCast,ofReal_norm,eNorm_eq_nnNorm,ENNReal.ofReal_ofNat]
theorem averagedSliceCost_toReal {m : ℕ} (F : ℂ[X]) (hF : F.Monic) (ξ : Fin m → ℂ)
    (s θ h : ℝ) (hdir : (Complex.exp ((θ:ℂ)*I)^F.natDegree).im≠0)
    (hex : ∀ i, normalProjection θ (ξ i)≠h) :
    (averagedSliceCost F ξ s θ h).toReal =
      (m:ℝ)-segmentPhaseDrop ξ (Complex.exp ((θ:ℂ)*I)) h s+
        F.natDegree-(realSlice F (Complex.exp ((θ:ℂ)*I)) h).roots.toFinset.card := by
  have hnon := realSlice_ne_zero F hF (Complex.exp_ne_zero _) h hdir
  have hpos (i : Fin m) : 0≤1-rotatingRootDrop (ξ i) s h θ/Real.pi :=
    sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (rotatingRootDrop_lt_pi (ξ i) s h θ (hex i)).le)
  rw [averagedSliceCost,polynomialAngularCount_zero_eq,
    polynomial_intersection_count_eq_root_card F θ h hnon,←ENNReal.natCast_sub,
    ←ENNReal.ofReal_sum_of_nonneg (fun i _ => hpos i),
    ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hpos i)),
    ENNReal.toReal_natCast,Nat.cast_sub (R:=ℝ) (sliceIntersection_count_le F (Complex.exp ((θ:ℂ)*I)) h)]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,←Finset.sum_div,segmentPhaseDrop,rotatingRootDrop,
    neg_mul,Complex.exp_neg]
  ring
end EHP
end
end
section
noncomputable section
open Complex MeasureTheory Set Polynomial
namespace EHP
theorem finite_averaged_interpolation_counts (F : ℂ[X]) (hF : F.Monic)
    (hn : 0<F.natDegree) (k M : ℕ) (hk : k≤F.natDegree)
    (ξ : Fin (monicIteratedDerivative F k).natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=(monicIteratedDerivative F k).roots)
    (s H γ C : ℝ) (hs : 0<s) (hH : 0<H) (hγ : 0≤γ) (hγ₁ : γ<1) (hC : 0<C)
    (hbudget : ((F.natDegree-k:ℕ):ℝ)*(2*H^2/s)+4*(∑ i,‖ξ i‖)+2*lineDeficit F≤2*Real.pi*C)
    (hcount : (M:ℝ)-1<((F.natDegree-k:ℕ):ℝ)-k-1-C/((1-γ)*H)) :
    ∃ θ : ℝ, ∃ E : Set ℝ, E⊆Ioo 0 H ∧ ENNReal.ofReal (γ*H)≤volume E ∧
      ∀ h∈E, ∀ j<k, M+j≤realRootCountIn
        (derivative^[j] (realSlice F (Complex.exp ((θ:ℂ)*I)) h)) (Icc (-s) s) := by
  classical
  let cost := averagedSliceCost F ξ s
  have hm := measurable_averagedSliceCost F ξ s
  have hb := averagedSliceCost_integral_le F hF hn ξ s H hs hH
  have hdeg : ((monicIteratedDerivative F k).natDegree:ℝ)=((F.natDegree-k:ℕ):ℝ) :=
    congrArg Nat.cast (monicIteratedDerivative_natDegree F hF k hk)
  rw [hdeg] at hb
  have hbd := hb.trans (ENNReal.ofReal_le_ofReal hbudget)
  obtain ⟨θ,_,hdir,hθ⟩ := exists_direction_integral_le cost hm (2*Real.pi) H C
    (by positivity) hC.le _ (ae_slice_regular_direction F.natDegree hn) hbd
  have hden := mul_pos (sub_pos.mpr hγ₁) hH
  have hcm : Measurable (cost θ) := by
    simpa only [Function.uncurry,Function.comp_def] using! hm.comp
      (show Measurable (fun h : ℝ => (θ,h)) by fun_prop)
  obtain ⟨E,_,hE,hvol,hgood⟩ := exists_many_heights_le (cost θ) hcm H (C/((1-γ)*H)) γ hH
    (div_pos hC hden) hγ hγ₁.le (by simpa only [div_mul_cancel₀ _ hden.ne'] using hθ)
  let B := range (fun i => normalProjection θ (ξ i))
  have hB : volume B=0 := (Set.finite_range _).measure_zero volume
  refine ⟨θ,E\B,sdiff_subset.trans hE,by rwa [measure_sdiff_null hB],?_⟩
  intro h he j hj
  have hex (i) : normalProjection θ (ξ i)≠h := fun hi => he.2 ⟨i,hi⟩
  have hc := ENNReal.toReal_le_of_le_ofReal (div_nonneg hC.le hden.le) (hgood h he.1)
  change (averagedSliceCost F ξ s θ h).toReal≤_ at hc
  rw [averagedSliceCost_toReal F hF ξ s θ h hdir hex,hdeg] at hc
  let u := Complex.exp ((θ:ℂ)*I)
  have hroots := finite_slice_counts_from_phase F hF k hk ξ hξ u (Complex.norm_exp_ofReal_mul_I θ)
    h s hs hdir (fun i => by simpa [u,normalProjection,neg_mul,Complex.exp_neg] using hex i) j hj.le
  have ht : ((M+j:ℕ):ℝ)<(realRootCountIn (derivative^[j] (realSlice F u h)) (Icc (-s) s):ℝ)+1 := by
    push_cast
    dsimp only [u] at hroots ⊢
    linarith only [hcount,hc,hroots]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast ht)
end EHP
end
end
