import Conjectures.Erdos.P114.M0213
import Conjectures.Erdos.P114.M0205
import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal NNReal
namespace EHP
theorem inverseSpeed_pos (p : ℂ[X]) (hn : 0 < p.natDegree) (w : ℂ) :
    0 < inverseSpeed p w := by
  obtain ⟨z, hz⟩ := IsAlgClosed.eval_surjective hn.ne' w
  let ζ : p.eval ⁻¹' {w} := ⟨z, hz⟩
  have H : 0 < (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ := by
    exact ENNReal.inv_pos.mpr ENNReal.coe_ne_top
  change 0 < ∑' q : p.eval ⁻¹' {w}, (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹
  exact H.trans_le (le_tsum (fun q : p.eval ⁻¹' {w} =>
    (‖p.derivative.eval q.1‖₊ : ℝ≥0∞)⁻¹) ζ)
theorem length_pos (p : ℂ[X]) (hn : 0 < p.natDegree) : 0 < length p := by
  rw [length_eq_inverseSpeed_circle p hn,
    lintegral_pos_iff_support (inverseSpeed_measurable p hn)]
  have H : Function.support (inverseSpeed p) = univ := by
    ext w
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (inverseSpeed_pos p hn w).ne'
  rw [H, Measure.restrict_apply_univ, hausdorffMeasure_unitCircle]
  exact ENNReal.ofReal_pos.mpr (by positivity)
theorem rational_derivative_energy_pos (p A D : ℂ[X])
    (hn : 0 < p.natDegree) (hD : D ≠ 0) (hW : wronskian A D ≠ 0) :
    0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun w => A.eval w / D.eval w) z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  let S : Set ℂ := {z | (wronskian A D).eval z = 0} ∪ {z | D.eval z = 0}
  have hS : S.Finite :=
    (show Set.Finite {z | (wronskian A D).eval z = 0} from
      finite_setOfPred_isRoot hW).union
    (show Set.Finite {z | D.eval z = 0} from finite_setOfPred_isRoot hD)
  let : NullSingletonClass (μH[1] : Measure ℂ) :=
    Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
  have hnull : μH[1] S = 0 := hS.measure_zero _
  let f : ℂ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖deriv (fun w => A.eval w / D.eval w) z‖ ^ 2)
  have hf : Measurable f :=
    ENNReal.measurable_ofReal.comp ((measurable_deriv _).norm.pow_const 2)
  have hpos (z : ℂ) (hz : z ∉ S) : 0 < f z := by
    have hzD : D.eval z ≠ 0 := fun h => hz (Or.inr h)
    have hzW : (wronskian A D).eval z ≠ 0 := fun h => hz (Or.inl h)
    have hd := ((A.hasDerivAt z).div (D.hasDerivAt z) hzD).deriv
    change deriv (fun w => A.eval w / D.eval w) z =
      (A.derivative.eval z * D.eval z - A.eval z * D.derivative.eval z) / D.eval z ^ 2 at hd
    have hnum : A.derivative.eval z * D.eval z - A.eval z * D.derivative.eval z ≠ 0 := by
      intro H
      apply hzW
      simp only [wronskian, eval_sub, eval_mul]
      rw [sub_eq_zero] at H ⊢
      exact H.symm
    have hdz : deriv (fun w => A.eval w / D.eval w) z ≠ 0 := by
      rw [hd]
      exact div_ne_zero hnum (pow_ne_zero _ hzD)
    exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hdz))
  have hmeasure : 0 < μH[1] (lemniscate p \ S) := by
    rw [measure_sdiff_null hnull]
    exact length_pos p hn
  apply (setLIntegral_pos_iff hf).mpr
  exact hmeasure.trans_le (measure_mono (fun z hz => ⟨(hpos z hz.2).ne', hz.1⟩))
theorem wronskian_ne_zero_of_coprime_denominator_root (A D : ℂ[X])
    (hc : IsCoprime A D) (hD : D ≠ 0) (ζ : ℂ) (hζ : D.eval ζ = 0) :
    wronskian A D ≠ 0 := by
  intro h
  have hd : D.derivative = 0 := (hc.wronskian_eq_zero_iff.mp h).2
  have hconst := eq_C_of_derivative_eq_zero hd
  rw [hconst, eval_C] at hζ
  apply hD
  rw [hconst, hζ, C_0]
end EHP
