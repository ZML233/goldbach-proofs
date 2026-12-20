import Conjectures.Erdos.P114.M0430
import Conjectures.Erdos.P114.M0492
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem polynomial_inverse_real_line_volume_zero (p : ℂ[X]) (hn : 0 < p.natDegree) :
    volume {z : ℂ | (p.eval z).im = 0} = 0 := by
  classical
  let S : Set ℂ := {z | (p.eval z).im = 0}
  have hS : MeasurableSet S := (Complex.continuous_im.comp p.continuous).measurable
    (measurableSet_singleton 0)
  obtain ⟨θ,hθ⟩ := (ae_realSlice_ne_zero_general p hn).exists
  have hinner (h : ℝ) :
      (∫⁻ x : ℝ, S.indicator (fun _ => (1 : ℝ≥0∞))
        (Complex.exp ((θ : ℂ)*Complex.I)*((x : ℂ)+(h : ℂ)*Complex.I))) = 0 := by
    let T : Set ℝ := {x | (realSlice p (Complex.exp ((θ : ℂ)*Complex.I)) h).eval x = 0}
    have hT : T.Finite := Polynomial.finite_setOfPred_isRoot (hθ h)
    have he (x : ℝ) : S.indicator (fun _ => (1 : ℝ≥0∞))
        (Complex.exp ((θ : ℂ)*Complex.I)*((x : ℂ)+(h : ℂ)*Complex.I)) =
        T.indicator (fun _ => (1 : ℝ≥0∞)) x := by
      simp only [Set.indicator,S,T,Set.mem_ofPred_eq,realSlice_eval]
    simp_rw [he]
    rw [lintegral_indicator hT.measurableSet,lintegral_one,Measure.restrict_apply_univ]
    exact hT.measure_zero volume
  have he := lintegral_source_lines_eq_plane (S.indicator (fun _ => (1 : ℝ≥0∞)))
    (measurable_const.indicator hS) θ
  simp_rw [hinner] at he
  simpa only [lintegral_zero,lintegral_indicator hS,lintegral_one,
    Measure.restrict_apply_univ] using he.symm
theorem polynomial_inverse_imaginary_line_volume_zero (p : ℂ[X]) (hn : 0 < p.natDegree) :
    volume {z : ℂ | (p.eval z).re = 0} = 0 := by
  have hdeg : (C Complex.I*p).natDegree=p.natDegree :=
    natDegree_C_mul Complex.I_ne_zero
  have h := polynomial_inverse_real_line_volume_zero (C Complex.I*p) (hdeg ▸ hn)
  simpa only [eval_mul,eval_C,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add] using h
end EHP
