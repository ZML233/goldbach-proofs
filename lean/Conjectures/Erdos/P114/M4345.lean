import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
section
noncomputable section
open Complex Real Set
namespace EHP
theorem arg_div_upper_half_plane (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im) :
    (z/w).arg = z.arg-w.arg := by
  have hz0 : z ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hz.ne')
  have hw0 : w ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hw.ne')
  have ha := Complex.arg_div_coe_angle hz0 hw0
  rw [← Real.Angle.coe_sub] at ha
  apply (Complex.arg_coe_angle_eq_iff_eq_toReal.mp ha).trans
  apply Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
  have hzlo := Complex.arg_nonneg_iff.mpr hz.le
  have hwlo := Complex.arg_nonneg_iff.mpr hw.le
  have hzhi := Complex.arg_le_pi z
  have hwhi := Complex.arg_lt_pi_iff.mpr (Or.inr hw.ne')
  constructor <;> linarith
theorem sin_arg_le_distance_one (z : ℂ) :
    |Real.sin z.arg| ≤ ‖z-1‖ := by
  by_cases hz : z=0
  · simp [hz]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : z.im^2 ≤ ‖z-1‖^2*‖z‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.one_re,
      Complex.sub_im,Complex.one_im,sub_zero]
    nlinarith only [sq_nonneg (z.re^2+z.im^2-z.re)]
  have hb : |z.im| ≤ ‖z-1‖*‖z‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) hn.le)).mp
    simpa only [sq_abs,mul_pow] using hsq
  rw [Complex.sin_arg,abs_div,abs_of_pos hn]
  exact (div_le_iff₀ hn).mpr hb
theorem abs_arg_le_distance_one (z : ℂ) (hz : ‖z-1‖<1) :
    |z.arg| ≤ (Real.pi/2)*‖z-1‖ := by
  have hre : 0 < z.re := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm (z-1))).1
    simp only [sub_re,one_re] at hh
    linarith
  have harg : |z.arg| ≤ Real.pi/2 := by
    apply abs_le.mpr
    exact ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre)).le,
      Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre.le)⟩
  have hj := Real.mul_abs_le_abs_sin harg
  have hs := sin_arg_le_distance_one z
  have hh : 2*|z.arg| ≤ Real.pi*‖z-1‖ := by
    have hh := hj.trans hs
    rw [div_mul_eq_mul_div] at hh
    simpa only [mul_comm] using (div_le_iff₀ Real.pi_pos).mp hh
  linarith
theorem upper_half_plane_argument_perturbation (z w : ℂ)
    (hz : 0<z.im) (hw : 0<w.im) (hclose : ‖z-w‖<‖w‖) :
    |z.arg-w.arg| ≤ (Real.pi/2)*(‖z-w‖/‖w‖) := by
  have hw0 : w ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hw.ne')
  have hnorm : ‖z/w-1‖=‖z-w‖/‖w‖ := by
    rw [div_sub_one hw0,norm_div]
  rw [← arg_div_upper_half_plane z w hz hw]
  have hh := abs_arg_le_distance_one (z/w) (by
    rw [hnorm]
    exact (div_lt_one (norm_pos_iff.mpr hw0)).mpr hclose)
  rwa [hnorm] at hh
end EHP
end
end
section
noncomputable section
open Complex Real Set
namespace EHP
theorem arg_eq_arctan_of_re_pos (z : ℂ) (hz : 0<z.re) :
    z.arg=Real.arctan (z.im/z.re) := by
  have hz0:z≠0:=ne_of_apply_ne Complex.re (by simpa using hz.ne')
  apply (Real.arctan_eq_of_tan_eq ?_ ?_).symm
  · rw [Real.tan_eq_sin_div_cos,Complex.sin_arg,Complex.cos_arg hz0]
    field_simp
  · exact ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)⟩
theorem horizontal_argument_upper (x y : ℝ) (hy:0<y) :
    ((x:ℂ)+(y:ℂ)*I).arg=Real.pi/2-Real.arctan (x/y) := by
  let z:ℂ:=(y:ℂ)-(x:ℂ)*I
  have hre:0<z.re:=by simpa [z] using hy
  have hz0:z≠0:=ne_of_apply_ne Complex.re (by simpa using hre.ne')
  have ha:z.arg= -Real.arctan (x/y):=by
    rw [arg_eq_arctan_of_re_pos z hre]
    simp [z,neg_div,Real.arctan_neg]
  have he:z*I=(x:ℂ)+(y:ℂ)*I:=by dsimp[z];ring_nf; simp [I_sq]
  have hb:=Real.arctan_mem_Ioo (x/y)
  have hm:z.arg+I.arg∈Ioc (-Real.pi) Real.pi:=by
    rw [ha,Complex.arg_I]
    constructor <;> linarith [Real.pi_pos,hb.1,hb.2]
  rw [← he,Complex.arg_mul hz0 I_ne_zero hm,ha,Complex.arg_I]
  ring
def horizontalRootArgument (ζ:ℂ) (h x:ℝ) : ℝ :=
  ((x:ℂ)+(h:ℂ)*I-ζ).arg
theorem horizontalRootArgument_upper (ζ:ℂ) (h x:ℝ) (hζ:ζ.im<h) :
    horizontalRootArgument ζ h x=
      Real.pi/2-Real.arctan ((x-ζ.re)/(h-ζ.im)) := by
  have he:(x:ℂ)+(h:ℂ)*I-ζ=((x-ζ.re:ℝ):ℂ)+((h-ζ.im:ℝ):ℂ)*I:=by
    apply Complex.ext <;> simp
  unfold horizontalRootArgument
  rw [he,horizontal_argument_upper _ _ (sub_pos.mpr hζ)]
theorem horizontalRootArgument_continuous (ζ:ℂ) (h:ℝ) (hζ:ζ.im≠h) :
    Continuous (horizontalRootArgument ζ h) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hh : (x:ℂ)+(h:ℂ)*I-ζ ∈ Complex.slitPlane := by
    apply Or.inr
    simp only [sub_im,add_im,ofReal_im,mul_im,ofReal_re,I_im,mul_one,
      I_re,mul_zero,add_zero,zero_add]
    exact sub_ne_zero.mpr hζ.symm
  change ContinuousAt (fun t:ℝ => Complex.arg ((t:ℂ)+(h:ℂ)*I-ζ)) x
  exact (Complex.continuousAt_arg hh).comp (f:=fun t:ℝ => (t:ℂ)+(h:ℂ)*I-ζ)
    (show ContinuousAt (fun t:ℝ => (t:ℂ)+(h:ℂ)*I-ζ) x by fun_prop)
theorem horizontalRootArgument_decrease_nonneg (ζ:ℂ) (h s:ℝ)
    (hζ:ζ.im<h) (hs:0≤s) :
    0≤horizontalRootArgument ζ h (-s)-horizontalRootArgument ζ h s := by
  rw [horizontalRootArgument_upper ζ h (-s) hζ,horizontalRootArgument_upper ζ h s hζ]
  have hh:=Real.arctan_strictMono.monotone (div_le_div_of_nonneg_right
    (show -s-ζ.re≤s-ζ.re by linarith) (sub_pos.mpr hζ).le)
  linarith
theorem horizontalRootArgument_model_decrease (h s:ℝ) (hh:0<h) :
    horizontalRootArgument 0 h (-s)-horizontalRootArgument 0 h s=
      2*Real.arctan (s/h) := by
  rw [horizontalRootArgument_upper 0 h (-s) (by simpa using hh),
    horizontalRootArgument_upper 0 h s (by simpa using hh)]
  simp only [zero_re,zero_im,sub_zero,neg_div,Real.arctan_neg]
  ring
end EHP
end
end
section
noncomputable section
open Complex Real Set
namespace EHP
theorem horizontal_endpoint_norm (s h:ℝ) :
    ‖((-s:ℝ):ℂ)+(h:ℂ)*I‖=‖(s:ℂ)+(h:ℂ)*I‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,add_re,ofReal_re,
    mul_re,I_re,mul_zero,ofReal_im,I_im,sub_zero,add_zero, add_im,mul_im,mul_one,zero_add]
  ring
theorem horizontal_endpoint_norm_ge (s h:ℝ) (hs:0≤s) :
    s≤‖(s:ℂ)+(h:ℂ)*I‖ := by
  simpa [abs_of_nonneg hs] using Complex.abs_re_le_norm ((s:ℂ)+(h:ℂ)*I)
theorem horizontalRootArgument_loss_below (ζ:ℂ) (s h:ℝ)
    (hs:0<s) (hh:0<h) (hζ:ζ.im<h) :
    2*Real.arctan (s/h)-Real.pi*‖ζ‖/s ≤
      horizontalRootArgument ζ h (-s)-horizontalRootArgument ζ h s := by
  have hbase := horizontalRootArgument_model_decrease h s hh
  have hnorm := horizontal_endpoint_norm_ge s h hs.le
  by_cases hsmall:‖ζ‖<‖(s:ℂ)+(h:ℂ)*I‖
  · have hpert (x:ℝ) (hx:‖(x:ℂ)+(h:ℂ)*I‖=‖(s:ℂ)+(h:ℂ)*I‖) :
        |horizontalRootArgument ζ h x-horizontalRootArgument 0 h x| ≤
          (Real.pi/2)*(‖ζ‖/s) := by
      have hhx:0<((x:ℂ)+(h:ℂ)*I).im:=by simpa using hh
      have hhz:0<((x:ℂ)+(h:ℂ)*I-ζ).im:=by simpa using sub_pos.mpr hζ
      have hdist:‖((x:ℂ)+(h:ℂ)*I-ζ)-((x:ℂ)+(h:ℂ)*I)‖=‖ζ‖:=by
        have he:((x:ℂ)+(h:ℂ)*I-ζ)-((x:ℂ)+(h:ℂ)*I)= -ζ:=by ring
        rw [he,norm_neg]
      have hP:=upper_half_plane_argument_perturbation
        ((x:ℂ)+(h:ℂ)*I-ζ) ((x:ℂ)+(h:ℂ)*I) hhz hhx (by rwa [hdist,hx])
      rw [hdist,hx] at hP
      simpa only [horizontalRootArgument,sub_zero] using hP.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (norm_nonneg ζ) hs hnorm) (by positivity))
    have hleft:=hpert (-s) (horizontal_endpoint_norm s h)
    have hright:=hpert s rfl
    have hl: - (Real.pi/2)*(‖ζ‖/s) ≤
        horizontalRootArgument ζ h (-s)-horizontalRootArgument 0 h (-s) := by
      linarith [(abs_le.mp hleft).1]
    have hr:horizontalRootArgument ζ h s-horizontalRootArgument 0 h s ≤
        (Real.pi/2)*(‖ζ‖/s):=(abs_le.mp hright).2
    have he:Real.pi*‖ζ‖/s=2*((Real.pi/2)*(‖ζ‖/s)):=by ring
    rw [he]
    linarith only [hbase,hl,hr]
  · have hζs:s≤‖ζ‖:=hnorm.trans (le_of_not_gt hsmall)
    have hratio:(1:ℝ)≤‖ζ‖/s:=(one_le_div hs).mpr hζs
    have hcost:Real.pi≤Real.pi*‖ζ‖/s:=by
      have hp:=mul_le_mul_of_nonneg_left hratio Real.pi_pos.le
      simpa only [mul_one,mul_div_assoc] using hp
    have ha:2*Real.arctan (s/h)≤Real.pi:=by linarith [(Real.arctan_mem_Ioo (s/h)).2]
    have hD:=horizontalRootArgument_decrease_nonneg ζ h s hζ hs.le
    linarith only [hcost,ha,hD]
theorem horizontalRootArgument_loss_above (ζ:ℂ) (s h:ℝ)
    (hs:0<s) (hζ:h<ζ.im) :
    2*Real.arctan (s/h)-Real.pi*‖ζ‖/s-2*Real.pi ≤
      horizontalRootArgument ζ h (-s)-horizontalRootArgument ζ h s := by
  have hlo: -Real.pi < horizontalRootArgument ζ h (-s):=Complex.neg_pi_lt_arg _
  have hhi:horizontalRootArgument ζ h s<0:=by
    apply Complex.arg_neg_iff.mpr
    simpa using sub_neg.mpr hζ
  have ha:2*Real.arctan (s/h)≤Real.pi:=by linarith [(Real.arctan_mem_Ioo (s/h)).2]
  have hc:0≤Real.pi*‖ζ‖/s:=by positivity
  linarith only [hlo,hhi,ha,hc]
theorem horizontalRootArgument_loss (ζ:ℂ) (s h:ℝ)
    (hs:0<s) (hh:0<h) (hζ:ζ.im≠h) :
    2*Real.arctan (s/h)-Real.pi*‖ζ‖/s-
      (if h<ζ.im then 2*Real.pi else 0) ≤
      horizontalRootArgument ζ h (-s)-horizontalRootArgument ζ h s := by
  split_ifs with habove
  · exact horizontalRootArgument_loss_above ζ s h hs habove
  · rw [sub_zero]
    exact horizontalRootArgument_loss_below ζ s h hs hh
      (lt_of_le_of_ne (le_of_not_gt habove) hζ)
end EHP
end
end
