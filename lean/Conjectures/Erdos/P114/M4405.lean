import Conjectures.Erdos.P114.M0232
import Conjectures.Erdos.P114.M4345
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
noncomputable section
open Complex MeasureTheory Set
open scoped ComplexConjugate
namespace EHP
theorem abs_arg_one_sub_of_norm_le_one (q : ℂ) (hq : ‖q‖≤1) :
    |(1-q).arg|<Real.pi/2 := by
  apply Complex.abs_arg_lt_pi_div_two_iff.mpr
  have hre := (Complex.re_le_norm q).trans hq
  rcases lt_or_eq_of_le hre with hlt|heq
  · exact Or.inl (by simpa using sub_pos.mpr hlt)
  · right
    have hsq := (sq_le_sq₀ (norm_nonneg q) zero_le_one).mpr hq
    rw [Complex.sq_norm,Complex.normSq_apply,heq] at hsq
    have him : q.im=0 := by nlinarith [sq_nonneg q.im]
    apply sub_eq_zero.mpr
    exact Complex.ext (by simpa using heq.symm) (by simpa using him.symm)
theorem clockwise_rotation_polar (q : ℂ) (θ : ℝ) :
    Complex.exp (-(θ:ℂ)*I)*q=circleMap 0 ‖q‖ (q.arg-θ) := by
  conv_lhs => rw [←Complex.norm_mul_exp_arg_mul_I q]
  rw [circleMap_zero,Complex.ofReal_sub,sub_mul,Complex.exp_sub,neg_mul,Complex.exp_neg]
  ring
private theorem centered_arg_integral (b : ℝ) (hb : 0≤b) (hmax : b≤1) (α : ℝ) :
    (∫ θ in (0:ℝ)..2*Real.pi, (1-circleMap 0 b (α-θ)).arg)=0 := by
  let g := fun t : ℝ => (1-circleMap 0 b t).arg
  have hper : Function.Periodic g (2*Real.pi) :=
    (periodic_circleMap 0 b).comp (fun z : ℂ => (1-z).arg)
  have hodd (t : ℝ) : g (-t)= -g t := by
    have hnorm : ‖circleMap 0 b t‖≤1 := by simpa [circleMap_zero,abs_of_nonneg hb] using hmax
    have harg := (abs_lt.mp (abs_arg_one_sub_of_norm_le_one _ hnorm)).2
    have he : conj (1-circleMap 0 b t)=1-circleMap 0 b (-t) := by
      simp [conj_circleMap_zero]
    change (1-circleMap 0 b (-t)).arg= -(1-circleMap 0 b t).arg
    rw [←he,Complex.arg_conj,ite_eq_right (by linarith only [harg,Real.pi_pos])]
  have hshift (a : ℝ) : (∫ θ in (0:ℝ)..2*Real.pi, g (a-θ))=∫ θ in (0:ℝ)..2*Real.pi, g θ := by
    rw [intervalIntegral.integral_comp_sub_left g a]
    simpa only [sub_zero,sub_add_cancel,zero_add] using hper.intervalIntegral_add_eq (a-2*Real.pi) 0
  have hzero := hshift 0
  simp only [zero_sub,hodd,intervalIntegral.integral_neg] at hzero
  change (∫ θ in (0:ℝ)..2*Real.pi, g (α-θ))=0
  rw [hshift]
  linarith
theorem integral_arg_one_sub_clockwise (q : ℂ) (hq : ‖q‖≤1) :
    (∫ θ in (0:ℝ)..2*Real.pi, (1-Complex.exp (-(θ:ℂ)*I)*q).arg)=0 := by
  simp_rw [clockwise_rotation_polar]
  exact centered_arg_integral ‖q‖ (norm_nonneg _) hq q.arg
theorem integral_arg_one_sub_counterclockwise (q : ℂ) (hq : ‖q‖≤1) :
    (∫ θ in (0:ℝ)..2*Real.pi, (1-Complex.exp ((θ:ℂ)*I)*q).arg)=0 := by
  let g := fun t : ℝ => (1-Complex.exp (-(t:ℂ)*I)*q).arg
  have hper : Function.Periodic g (2*Real.pi) := by
    intro t
    dsimp only [g]
    simp_rw [clockwise_rotation_polar]
    have he : q.arg-(t+2*Real.pi)+2*Real.pi=q.arg-t := by ring
    rw [←he,periodic_circleMap 0 ‖q‖]
  have heq (t : ℝ) : (1-Complex.exp ((t:ℂ)*I)*q).arg=g (-t) := by simp [g]
  simp_rw [heq]
  rw [intervalIntegral.integral_comp_neg]
  have hh := hper.intervalIntegral_add_eq (-(2*Real.pi)) 0
  simp only [neg_add_cancel,zero_add] at hh
  simpa only [neg_zero] using hh.trans (integral_arg_one_sub_clockwise q hq)
end EHP
