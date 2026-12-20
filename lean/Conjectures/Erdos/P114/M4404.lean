import Conjectures.Erdos.P114.M4400
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Erdos.P114.M4401
section
noncomputable section
open Polynomial Complex Metric Set
namespace EHP
theorem exp_five_eighths_lt_two : Real.exp (5/8:ℝ)<2 := by
  have he:Real.exp (5/32:ℝ)<32/27:=by
    convert Real.exp_bound_div_one_sub_of_interval' (show (0:ℝ)<5/32 by norm_num)
      (show (5/32:ℝ)<1 by norm_num) using 1; norm_num
  have hpow:(Real.exp (5/32:ℝ))^4≤(32/27:ℝ)^4:=by gcongr
  have hid:Real.exp (5/8:ℝ)=(Real.exp (5/32:ℝ))^4:=by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hid]
  exact hpow.trans_lt (by norm_num)
theorem polynomial_derivative_near_small_disk (p:ℂ[X]) (k:ℕ) (hk:0<k)
    (hdeg:p.natDegree≤k) (s η M:ℝ) (hs:0<s) (hη:0≤η)
    (hηs:η≤s/(16*(k:ℝ))) (hM:0≤M)
    (hbound:∀ z:ℂ,‖z‖≤s/2→‖p.eval z‖≤M)
    (z:ℂ) (hz:‖z‖≤s/2+η) :
    ‖p.derivative.eval z‖≤8*(k:ℝ)*M/s := by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  let δ:ℝ:=s/(4*(k:ℝ))
  have hδ:0<δ:=by dsimp [δ]; positivity
  let t:ℝ:=2*(η+δ)/s
  have ht:0≤t:=by dsimp [t]; positivity
  have hkt:(k:ℝ)*t≤5/8:=by
    have hη':η*(16*(k:ℝ))≤s:=(le_div_iff₀ (by positivity)).mp hηs
    dsimp [t,δ]
    field_simp
    nlinarith only [hη']
  have hratio:(s/2+η+δ)/(s/2)=1+t:=by dsimp [t]; field_simp; ring
  have hpower:((s/2+η+δ)/(s/2))^k≤2:=by
    rw [hratio]
    have hbase:1+t≤Real.exp t:=by simpa only [add_comm] using Real.add_one_le_exp t
    calc
      _≤(Real.exp t)^k:=by gcongr
      _=Real.exp ((k:ℝ)*t):=(Real.exp_nat_mul t k).symm
      _≤Real.exp (5/8:ℝ):=Real.exp_le_exp.mpr hkt
      _≤2:=exp_five_eighths_lt_two.le
  have hbig:∀ w:ℂ,‖w‖≤s/2+η+δ→‖p.eval w‖≤2*M:=by
    intro w hw
    have hh:=polynomial_disk_growth p k hdeg (s/2) (by positivity) M hM hbound
      (s/2+η+δ) (by linarith only [hη,hδ]) w hw
    exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left hpower hM])
  have hc:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    (p.differentiable.diffContOnCl (s := ball z δ)) (C := 2*M) (fun w hw => by
      apply hbig
      have hd:‖w-z‖=δ:=by simpa only [mem_sphere,dist_eq_norm] using hw
      have hh:=norm_le_norm_sub_add w z
      linarith only [hh,hd,hz])
  rw [(p.hasDerivAt z).deriv] at hc
  convert hc using 1; dsimp [δ]; field_simp; ring
theorem polynomial_lipschitz_on_disk (p:ℂ[X]) (a:ℂ) (R C:ℝ)
    (hbound:∀ w:ℂ,‖w-a‖≤R→‖p.derivative.eval w‖≤C)
    (z w:ℂ) (hz:‖z-a‖≤R) (hw:‖w-a‖≤R) :
    ‖p.eval z-p.eval w‖≤C*‖z-w‖ := by
  have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v (_:v∈closedBall a R) => (p.hasDerivAt v).hasDerivWithinAt)
    (fun v hv => hbound v (by simpa only [mem_closedBall,dist_eq_norm] using hv))
    (convex_closedBall a R)
    (show w∈closedBall a R by simpa only [mem_closedBall,dist_eq_norm] using hw)
    (show z∈closedBall a R by simpa only [mem_closedBall,dist_eq_norm] using hz)
  exact hh
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set
namespace EHP
def polynomialCentralDifference (p:ℂ[X]) (η:ℝ) (z:ℂ) : ℂ :=
  (p.eval (z+(η:ℂ)*I)-p.eval (z-(η:ℂ)*I))/(2*(η:ℂ)*I)
theorem polynomial_taylor_error_bound (p:ℂ[X]) (R η C:ℝ) (hC:0≤C) (hη:0≤η)
    (hbound:∀ w:ℂ,‖w‖≤R→‖p.derivative.derivative.eval w‖≤C)
    (z w:ℂ) (hz:‖z‖+η≤R) (hw:‖w-z‖≤η) :
    ‖p.eval w-p.eval z-p.derivative.eval z*(w-z)‖≤C*η*‖w-z‖ := by
  let G:ℂ[X]:=p-Polynomial.C (p.derivative.eval z)*X
  have hzR:‖z‖≤R:=by linarith only [hz,hη]
  have hG:∀ v:ℂ,‖v-z‖≤η→‖G.derivative.eval v‖≤C*η:=by
    intro v hv
    have hvR:‖v‖≤R:=by have hh:=norm_le_norm_sub_add v z; linarith only [hh,hv,hz]
    have he:G.derivative.eval v=p.derivative.eval v-p.derivative.eval z:=by
      simp [G,derivative_sub]
    rw [he]
    have hh:=polynomial_lipschitz_on_disk p.derivative 0 R C
      (fun t ht => hbound t (by simpa only [sub_zero] using ht)) v z
      (by simpa only [sub_zero] using hvR) (by simpa only [sub_zero] using hzR)
    exact hh.trans (mul_le_mul_of_nonneg_left hv hC)
  have hh:=polynomial_lipschitz_on_disk G z η (C*η) hG w z hw (by simpa using hη)
  convert hh using 1
  congr 1
  simp only [G,eval_sub,eval_mul,eval_C,eval_X]
  ring
theorem polynomialCentralDifference_error (p:ℂ[X]) (R η C:ℝ) (hC:0≤C) (hη:0<η)
    (hbound:∀ w:ℂ,‖w‖≤R→‖p.derivative.derivative.eval w‖≤C)
    (z:ℂ) (hz:‖z‖+η≤R) :
    ‖polynomialCentralDifference p η z-p.derivative.eval z‖≤C*η := by
  have hηC:(η:ℂ)≠0:=by exact_mod_cast hη.ne'
  have hstep:‖(η:ℂ)*I‖=η:=by simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hη]
  have hplus:=polynomial_taylor_error_bound p R η C hC hη.le hbound z (z+(η:ℂ)*I) hz
    (by simpa only [add_sub_cancel_left,hstep] using (le_refl η))
  have hminus:=polynomial_taylor_error_bound p R η C hC hη.le hbound z (z-(η:ℂ)*I) hz
    (by simpa only [sub_sub_cancel_left,norm_neg,hstep] using (le_refl η))
  simp only [add_sub_cancel_left,hstep] at hplus
  simp only [sub_sub_cancel_left,norm_neg,hstep] at hminus
  have he:polynomialCentralDifference p η z-p.derivative.eval z=
      ((p.eval (z+(η:ℂ)*I)-p.eval z-p.derivative.eval z*((η:ℂ)*I))-
       (p.eval (z-(η:ℂ)*I)-p.eval z+p.derivative.eval z*((η:ℂ)*I)))/(2*(η:ℂ)*I):=by
    unfold polynomialCentralDifference
    field_simp
    ring
  rw [he,norm_div]
  have hden:‖(2:ℂ)*(η:ℂ)*I‖=2*η:=by
    simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hη]
    norm_num
  rw [hden]
  apply (div_le_iff₀ (by positivity:0<2*η)).mpr
  apply (norm_sub_le _ _).trans
  have hm:‖p.eval (z-(η:ℂ)*I)-p.eval z+p.derivative.eval z*((η:ℂ)*I)‖≤C*η*η:=by
    simpa only [mul_neg,sub_neg_eq_add] using hminus
  nlinarith only [hplus,hm]
theorem polynomial_derivative_bound_of_difference (p:ℂ[X]) (k:ℕ) (hk:0<k)
    (hdeg:p.derivative.natDegree≤k) (s η D:ℝ) (hs:0<s) (hη:0<η)
    (hηs:η≤s/(16*(k:ℝ)))
    (hbound:∀ z:ℂ,‖z‖≤s/2→‖polynomialCentralDifference p η z‖≤D)
    (z:ℂ) (hz:‖z‖≤s/2) : ‖p.derivative.eval z‖≤2*D := by
  obtain ⟨w,hw,hwmax⟩:=(isCompact_closedBall (0:ℂ) (s/2)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) p.derivative.continuous.norm.continuousOn
  have hws:‖w‖≤s/2:=by simpa only [mem_closedBall,dist_zero_right] using hw
  have hM:∀ v:ℂ,‖v‖≤s/2→‖p.derivative.eval v‖≤‖p.derivative.eval w‖:=by
    intro v hv
    exact hwmax (by simpa only [mem_closedBall,dist_zero_right] using hv)
  have hsecond:∀ v:ℂ,‖v‖≤s/2+η→‖p.derivative.derivative.eval v‖≤
      8*(k:ℝ)*‖p.derivative.eval w‖/s:=by
    intro v hv
    exact polynomial_derivative_near_small_disk p.derivative k hk hdeg s η _ hs hη.le hηs
      (norm_nonneg _) hM v hv
  have herr:=polynomialCentralDifference_error p (s/2+η) η
    (8*(k:ℝ)*‖p.derivative.eval w‖/s) (by positivity) hη hsecond w (by linarith only [hws])
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hη':η*(16*(k:ℝ))≤s:=(le_div_iff₀ (by positivity)).mp hηs
  have herror:(8*(k:ℝ)*‖p.derivative.eval w‖/s)*η≤‖p.derivative.eval w‖/2:=by
    apply (mul_le_mul_iff_right₀ hs).mp
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hη' (norm_nonneg (p.derivative.eval w))]
  have htri:=norm_le_norm_sub_add (p.derivative.eval w) (polynomialCentralDifference p η w)
  rw [norm_sub_rev] at htri
  have hD:=hbound w hws
  have hMw:‖p.derivative.eval w‖≤2*D:=by linarith only [htri,herr,herror,hD]
  exact (hM z hz).trans hMw
end EHP
end
end
section
noncomputable section
open Polynomial Complex Metric Set
namespace EHP
def sourceShiftPolynomial (p:ℂ[X]) (u:ℂ) (h:ℝ) : ℂ[X] :=
  p.comp (C u*X+C (u*(h:ℂ)*I))
theorem sourceShiftPolynomial_eval (p:ℂ[X]) (u:ℂ) (h:ℝ) (z:ℂ) :
    (sourceShiftPolynomial p u h).eval z=p.eval (u*(z+(h:ℂ)*I)) := by
  simp only [sourceShiftPolynomial,eval_comp,eval_add,eval_mul,eval_C,eval_X]
  congr 1
  ring
theorem sourceShiftPolynomial_natDegree (p:ℂ[X]) (u:ℂ) (h:ℝ) :
    (sourceShiftPolynomial p u h).natDegree≤p.natDegree := by
  apply natDegree_comp_le.trans
  simpa only [mul_one] using Nat.mul_le_mul_left p.natDegree
    (show (C u*X+C (u*(h:ℂ)*I)).natDegree≤1 from natDegree_linear_le)
theorem sourceShiftPolynomial_derivative_eval (p:ℂ[X]) (u:ℂ) (h:ℝ) (z:ℂ) :
    (sourceShiftPolynomial p u h).derivative.eval z=
      p.derivative.eval (u*(z+(h:ℂ)*I))*u := by
  simp only [sourceShiftPolynomial,derivative_comp,derivative_add,derivative_C_mul_X,
    derivative_C,add_zero,eval_mul,eval_comp,eval_add,eval_C,eval_X]
  have he : u * z + u * (h:ℂ) * I = u * (z + (h:ℂ) * I) := by ring
  rw [he, mul_comm]
theorem sourceShiftPolynomial_difference (p:ℂ[X]) (u:ℂ) (h η:ℝ) (z:ℂ) :
    polynomialCentralDifference (sourceShiftPolynomial p u h) η z=
      ((complexSlice p u (h+η)).eval z-(complexSlice p u h).eval (z-(η:ℂ)*I))/(η:ℂ) := by
  have he:=complexSlice_two_heights p u h (h+η) z
  simp only [add_sub_cancel_left] at he
  rw [he,polynomialCentralDifference,sourceShiftPolynomial_eval,sourceShiftPolynomial_eval]
  have hplus:z+(η:ℂ)*I+(h:ℂ)*I=z+((h+η:ℝ):ℂ)*I:=by push_cast; ring
  have hminus:z-(η:ℂ)*I+(h:ℂ)*I=z+(2*(h:ℂ)-((h+η:ℝ):ℂ))*I:=by push_cast; ring
  rw [hplus,hminus]
  ring
theorem two_height_local_derivative_bound (p:ℂ[X]) (u:ℂ) (k:ℕ) (hk:0<k)
    (hdeg:p.natDegree≤k) (h s η M:ℝ) (hs:0<s) (hη:0<η)
    (hηs:η≤s/(16*(k:ℝ))) (_hM:0≤M)
    (hfirst:∀ z:ℂ,‖z‖≤s→‖(complexSlice p u h).eval z‖≤M)
    (hsecond:∀ z:ℂ,‖z‖≤s→‖(complexSlice p u (h+η)).eval z‖≤M)
    (z:ℂ) (hz:‖z‖≤s/2) :
    ‖(sourceShiftPolynomial p u h).derivative.eval z‖≤4*M/η := by
  have hkR:(1:ℝ)≤k:=by exact_mod_cast hk
  have hηhalf:η≤s/2:=hηs.trans (div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith only [hkR]))
  have hdiff:∀ w:ℂ,‖w‖≤s/2→
      ‖polynomialCentralDifference (sourceShiftPolynomial p u h) η w‖≤2*M/η:=by
    intro w hw
    rw [sourceShiftPolynomial_difference,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hη]
    apply div_le_div_of_nonneg_right _ hη.le
    apply (norm_sub_le _ _).trans
    have h1:=hsecond w (by linarith only [hw,hs])
    have hstep:‖(η:ℂ)*I‖=η:=by simp only [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hη]
    have h2:=hfirst (w-(η:ℂ)*I) (by
      have hh:=norm_sub_le w ((η:ℂ)*I)
      rw [hstep] at hh
      linarith only [hh,hw,hηhalf])
    linarith only [h1,h2]
  have hd:(sourceShiftPolynomial p u h).derivative.natDegree≤k:=
    ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans
      ((sourceShiftPolynomial_natDegree p u h).trans hdeg)
  have hh:=polynomial_derivative_bound_of_difference (sourceShiftPolynomial p u h) k hk hd
    s η (2*M/η) hs hη hηs hdiff z hz
  convert hh using 1; ring
theorem two_height_global_derivative_bound (p:ℂ[X]) (u:ℂ) (hu:‖u‖=1)
    (k:ℕ) (hk:0<k) (hdeg:p.natDegree≤k)
    (h s η M H r:ℝ) (hs:0<s) (hη:0<η) (hηs:η≤s/(16*(k:ℝ)))
    (hM:0≤M) (hH:|h|≤H) (hr:s/2≤r+H)
    (hfirst:∀ z:ℂ,‖z‖≤s→‖(complexSlice p u h).eval z‖≤M)
    (hsecond:∀ z:ℂ,‖z‖≤s→‖(complexSlice p u (h+η)).eval z‖≤M)
    (z:ℂ) (hz:‖z‖≤r) :
    ‖p.derivative.eval z‖≤(4*M/η)*(2*(r+H)/s)^k := by
  have hu0:u≠0:=norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let w:ℂ:=u⁻¹*z-(h:ℂ)*I
  have hw:‖w‖≤r+H:=by
    have hh:=norm_sub_le (u⁻¹*z) ((h:ℂ)*I)
    simp only [norm_mul,norm_inv,hu,inv_one,one_mul,norm_I,mul_one,
      norm_real,Real.norm_eq_abs] at hh
    exact hh.trans (add_le_add hz hH)
  have hd:(sourceShiftPolynomial p u h).derivative.natDegree≤k:=
    ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans
      ((sourceShiftPolynomial_natDegree p u h).trans hdeg)
  have hlocal:=fun v hv => two_height_local_derivative_bound p u k hk hdeg h s η M
    hs hη hηs hM hfirst hsecond v hv
  have hh:=polynomial_disk_growth (sourceShiftPolynomial p u h).derivative k hd
    (s/2) (by positivity) (4*M/η) (by positivity) hlocal (r+H) hr w hw
  rw [sourceShiftPolynomial_derivative_eval,norm_mul,hu,mul_one] at hh
  have he:u*(w+(h:ℂ)*I)=z:=by dsimp [w]; field_simp; ring
  rw [he] at hh
  convert hh using 1; congr 2; field_simp
end EHP
end
end
