import Conjectures.Erdos.P114.M0608
import Conjectures.Erdos.P114.M0524
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace EHP
theorem sampled_density_integrable (p : ℂ[X]) (hp : p≠0) (k : ℕ) (hk : 0<k)
    (ψ R : ℝ) (hR : 0<R) :
    IntegrableOn (fun z : ℂ => ‖p.derivative.eval z/p.eval z‖*
      sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg))
      (closedBall 0 R) := by
  have h := (sampled_interior_integrable p hp k hk ψ R hR).add
    ((integrable_logDerivative_norm_disk p hp 0 R hR).mul_const (2/Real.pi))
  convert h using 1
  funext z
  simp only [Pi.add_apply]
  ring
theorem logDerivative_unit_root_tail (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (z : ℂ) (hz : 2≤‖z‖) :
    ‖p.derivative.eval z/p.eval z‖≤2*(p.natDegree:ℝ)/‖z‖ := by
  have ht : ‖z⁻¹‖≤(1/2:ℝ) := by
    rw [norm_inv]
    simpa only [one_div] using (inv_le_inv₀ (by linarith) (by norm_num)).mpr hz
  have hb := (rootResolvent_norm_bounds hn ξ hunit z⁻¹ (1/2)
    (by norm_num) (by norm_num) ht).2
  norm_num at hb
  rw [rootResolvent_logDerivative p hp hn ξ hξ hunit z (by linarith),
    norm_div,norm_mul,Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (norm_nonneg z)
  nlinarith [show (0:ℝ)≤p.natDegree by positivity]
theorem sampled_density_unit_root_tail (p : ℂ[X]) (hp : p.Monic)
    (hn : 0<p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖≤1)
    (k : ℕ) (hk : 0<k) (ψ : ℝ) (z : ℂ) (hz : 2≤‖z‖) :
    |‖p.derivative.eval z/p.eval z‖*
      sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)|≤
      (2*(p.natDegree:ℝ)/((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))/‖z‖ := by
  rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (sampledSine_nonneg _ _))]
  have h := mul_le_mul (logDerivative_unit_root_tail p hp hn ξ hξ hunit z hz)
    (sampledSine_bounds k hk (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)).2
    (sampledSine_nonneg _ _) (by positivity)
  convert h using 1; ring
end EHP
