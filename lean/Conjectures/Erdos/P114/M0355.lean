import Conjectures.Erdos.P114.M0192
import Conjectures.Erdos.P114.M0344
import Conjectures.Erdos.P114.M0138
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Pointwise
namespace EHP
theorem scaleRoots_lemniscate_level (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
    lemniscate (p.scaleRoots ((r : ℂ)⁻¹)) =
      (fun z : ℂ => (r : ℂ)⁻¹ * z) '' {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heval (w : ℂ) :
      ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ =
        (r ^ p.natDegree)⁻¹ * ‖p.eval w‖ := by
    rw [scaleRoots_eval_mul, norm_mul, norm_pow, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, inv_pow]
  ext z
  constructor
  · intro hz
    refine ⟨(r : ℂ) * z, ?_, ?_⟩
    · have H := heval ((r : ℂ) * z)
      rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul, hz] at H
      exact ((inv_mul_eq_one₀ (pow_ne_zero p.natDegree hr.ne')).mp H.symm).symm
    · simp only [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
  · rintro ⟨w, hw, rfl⟩
    change ‖(p.scaleRoots ((r : ℂ)⁻¹)).eval ((r : ℂ)⁻¹ * w)‖ = 1
    rw [heval, hw, inv_mul_cancel₀ (pow_ne_zero p.natDegree hr.ne')]
theorem length_scaleRoots_level (p : ℂ[X]) (r : ℝ) (hr : 0 < r) :
    length (p.scaleRoots ((r : ℂ)⁻¹)) =
      ENNReal.ofReal r⁻¹ * μH[1] {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree} := by
  rw [length, scaleRoots_lemniscate_level p r hr]
  change μH[1] ((r : ℂ)⁻¹ • {z : ℂ | ‖p.eval z‖ = r ^ p.natDegree}) = _
  rw [Measure.hausdorffMeasure_smul₀ zero_le_one
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))]
  simp only [NNReal.rpow_one]
  congr 1
  apply NNReal.eq
  simp only [coe_nnNorm, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.coe_toNNReal _ (inv_nonneg.mpr hr.le)]
theorem continuous_length_scaleRoots (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree) :
    Continuous (fun t : ℂ => length (p.scaleRoots t)) := by
  apply continuous_iff_seqContinuous.mpr
  intro a t ht
  apply tendsto_length_of_coeff_tendsto (fun k => p.scaleRoots (a k)) (p.scaleRoots t)
    ((monic_scaleRoots_iff t).mpr hp)
    (by simpa only [natDegree_scaleRoots] using hn)
    (fun k => (monic_scaleRoots_iff (a k)).mpr hp)
    (fun k => by simp only [natDegree_scaleRoots])
  intro j
  simp only [coeff_scaleRoots]
  exact tendsto_const_nhds.mul (ht.pow _)
end EHP
