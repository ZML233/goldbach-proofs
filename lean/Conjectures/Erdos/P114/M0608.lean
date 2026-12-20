import Conjectures.Erdos.P114.M0508
import Conjectures.Erdos.P114.M0600
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal
namespace EHP
theorem sampledSine_upper_error_nonneg (k : ℕ) (hk : 0 < k) :
    0 ≤ 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))-2/Real.pi := by
  have hd := sampledSine_denominator_pos k hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsin := Real.sin_le (by positivity : 0 ≤ Real.pi/(2*(k : ℝ)))
  have he : (k : ℝ)*(Real.pi/(2*(k : ℝ)))=Real.pi/2 := by field_simp
  have hD : (k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))) ≤ Real.pi/2 := by
    calc
      _ ≤ (k : ℝ)*(Real.pi/(2*(k : ℝ))) := mul_le_mul_of_nonneg_left hsin hkR.le
      _ = _ := he
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ Real.pi_pos hd).mpr
  linarith
theorem sampled_interior_integrable (p : ℂ[X]) (hp : p≠0) (k : ℕ) (hk : 0 < k)
    (ψ R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)-
        2/Real.pi)) (closedBall 0 R) := by
  have hm : Measurable (fun z : ℂ => sampledSine k
      (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)) :=
    (continuous_sampledSine k).measurable.comp (by fun_prop)
  let C := 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))+2/Real.pi
  apply ((integrable_logDerivative_norm_disk p hp 0 R hR).mul_const C).mono'
    ((show Measurable (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖) by fun_prop).mul
      (hm.sub measurable_const)).aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  simp only [Pi.mul_apply,Pi.sub_apply]
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (norm_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ |sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)|+
        |2/Real.pi| := abs_sub _ _
    _ ≤ C := by
      rw [abs_of_nonneg (sampledSine_nonneg _ _),abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2/Real.pi)]
      dsimp only [C]
      linarith [(sampledSine_bounds k hk (ψ-(p.eval z).arg+
        (k : ℝ)*(p.derivative.eval z/p.eval z).arg)).2]
theorem sampled_interior_error_bound (p : ℂ[X]) (hp : p≠0) (k : ℕ) (hk : 0 < k)
    (ψ R : ℝ) (hR : 0 < R) :
    (1/2 : ℝ)*(∫ z in closedBall (0 : ℂ) (2*R), ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)-
        2/Real.pi)) ≤
      2*Real.pi*(p.natDegree : ℝ)*R*
        (1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))-2/Real.pi) := by
  let α := 1/((k : ℝ)*Real.sin (Real.pi/(2*(k : ℝ))))-2/Real.pi
  have hα : 0 ≤ α := sampledSine_upper_error_nonneg k hk
  have h2R : 0 < 2*R := by positivity
  have hi := sampled_interior_integrable p hp k hk ψ (2*R) h2R
  have hV := integrable_logDerivative_norm_disk p hp 0 (2*R) h2R
  have hm : (∫ z in closedBall (0 : ℂ) (2*R), ‖p.derivative.eval z/p.eval z‖*
      (sampledSine k (ψ-(p.eval z).arg+(k : ℝ)*(p.derivative.eval z/p.eval z).arg)-2/Real.pi)) ≤
      (∫ z in closedBall (0 : ℂ) (2*R), ‖p.derivative.eval z/p.eval z‖*α) := by
    apply integral_mono_ae hi (hV.mul_const α)
    exact Eventually.of_forall (fun z => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (sampledSine_bounds k hk _).2 _) (norm_nonneg _))
  rw [integral_mul_const] at hm
  have hb := mul_le_mul_of_nonneg_right (integral_logDerivative_norm_disk_le p hp 0 (2*R) h2R) hα
  have ht := mul_le_mul_of_nonneg_left (hm.trans hb) (by norm_num : (0 : ℝ) ≤ 1/2)
  convert ht using 1; dsimp only [α]; ring
end EHP
