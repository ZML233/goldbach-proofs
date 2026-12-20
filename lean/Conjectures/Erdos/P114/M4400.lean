import Conjectures.Erdos.P114.M0153
import Mathlib.Analysis.Complex.AbsMax
noncomputable section
open Polynomial Complex Metric Set
namespace EHP
theorem polynomial_bound_inside_sphere (p:ℂ[X]) (r:ℝ) (hr:0<r) (M:ℝ)
    (hM:∀ z:ℂ,‖z‖=r→‖p.eval z‖≤M) (z:ℂ) (hz:‖z‖≤r) :
    ‖p.eval z‖≤M := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r := r))
    p.differentiable.diffContOnCl
  · intro w hw
    rw [frontier_ball (0:ℂ) hr.ne'] at hw
    exact hM w (by simpa only [mem_sphere,dist_zero_right] using hw)
  · rw [closure_ball (0:ℂ) hr.ne']
    simpa only [mem_closedBall,dist_zero_right] using hz
theorem polynomial_growth_outside_disk (p:ℂ[X]) (r:ℝ) (hr:0<r) (M:ℝ)
    (hM:∀ z:ℂ,‖z‖=r→‖p.eval z‖≤M) (z:ℂ) (hz:r≤‖z‖) :
    ‖p.eval z‖≤M*(‖z‖/r)^p.natDegree := by
  have hzpos:0<‖z‖:=hr.trans_le hz
  have hz0:z≠0:=norm_pos_iff.mp hzpos
  have hrev:∀ w:ℂ,‖w‖=r⁻¹→‖p.reverse.eval w‖≤M/r^p.natDegree := by
    intro w hw
    have hw0:w≠0:=norm_pos_iff.mp (by rw [hw]; positivity)
    have hi:‖w⁻¹‖=r:=by rw [norm_inv,hw,inv_inv]
    have hb:=hM w⁻¹ hi
    rw [← reverse_eval_inverse p w hw0,norm_mul,norm_pow,hi] at hb
    exact (le_div_iff₀ (pow_pos hr _)).mpr hb
  have hin:‖z⁻¹‖≤r⁻¹:=by rw [norm_inv]; exact inv_anti₀ hr hz
  have hb:=polynomial_bound_inside_sphere p.reverse r⁻¹ (inv_pos.mpr hr)
    (M/r^p.natDegree) hrev z⁻¹ hin
  have he:p.eval z=p.reverse.eval z⁻¹*z^p.natDegree:=by
    simpa only [inv_inv] using (reverse_eval_inverse p z⁻¹ (inv_ne_zero hz0)).symm
  rw [he,norm_mul,norm_pow]
  calc
    _≤(M/r^p.natDegree)*‖z‖^p.natDegree:=mul_le_mul_of_nonneg_right hb (by positivity)
    _=M*(‖z‖/r)^p.natDegree:=by rw [div_pow]; ring
theorem polynomial_disk_growth (p:ℂ[X]) (k:ℕ) (hk:p.natDegree≤k)
    (s:ℝ) (hs:0<s) (M:ℝ) (hM:0≤M)
    (hbound:∀ z:ℂ,‖z‖≤s→‖p.eval z‖≤M)
    (r:ℝ) (hr:s≤r) (z:ℂ) (hz:‖z‖≤r) :
    ‖p.eval z‖≤M*(r/s)^k := by
  have hratio:1≤r/s:=(one_le_div hs).mpr hr
  by_cases hzs:‖z‖≤s
  · exact (hbound z hzs).trans (le_mul_of_one_le_right hM (one_le_pow₀ hratio))
  · have hb:=polynomial_growth_outside_disk p s hs M (fun w hw => hbound w hw.le) z (le_of_not_ge hzs)
    apply hb.trans
    apply mul_le_mul_of_nonneg_left _ hM
    calc
      _≤(r/s)^p.natDegree:=by gcongr
      _≤(r/s)^k:=pow_le_pow_right₀ hratio hk
end EHP
