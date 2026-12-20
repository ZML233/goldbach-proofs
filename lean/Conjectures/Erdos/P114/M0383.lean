import Conjectures.Erdos.P114.M0366
import Conjectures.Erdos.P114.M0355
import Conjectures.Erdos.P114.M0041
noncomputable section
open Polynomial Complex Filter Metric Set MeasureTheory
open scoped Topology ENNReal NNReal Real BigOperators
namespace EHP
theorem length_scaleRoots_eq_exterior_mean (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    length (p.scaleRoots (t : ℂ)) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖exteriorJacobian g z‖) 0 t) := by
  have hscale := length_scaleRoots_level p t⁻¹ (inv_pos.mpr ht)
  simp only [Complex.ofReal_inv, inv_inv] at hscale
  rw [hscale, exterior_level_length_eq_mean p hp hn hcv g hg0 hga hg t⁻¹
    ((one_lt_inv₀ ht).mpr ht1), inv_inv, ← ENNReal.ofReal_mul ht.le]
  congr 1
  field_simp
theorem length_scaleRoots_eq_exterior_series (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    length (p.scaleRoots (t : ℂ)) = ∑' k : ℕ, ENNReal.ofReal
      ((2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) * t ^ (2 * k)) := by
  rw [length_scaleRoots_eq_exterior_mean p hp hn hcv g hg0 hga hg t ht ht1]
  have hs := (square_root_circle_parseval (exteriorJacobian g) H 1 t ht ht1 hHa hH).mul_left
    (2 * Real.pi)
  have he : (∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * (‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * t ^ (2 * k)))) =
      ENNReal.ofReal (2 * Real.pi * Real.circleAverage (fun z => ‖exteriorJacobian g z‖) 0 t) := by
    rw [← hs.tsum_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable).symm
  simpa only [mul_assoc] using he.symm
theorem exterior_length_parseval (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (H : ℂ → ℂ) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    length p = ∑' k : ℕ, ENNReal.ofReal
      (2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) := by
  apply ennreal_nonnegative_series_boundary
    (fun k => 2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2)
    (fun k => by positivity) (fun t : ℝ => length (p.scaleRoots (t : ℂ))) (length p)
  · have hc := (continuous_length_scaleRoots p hp hn).comp Complex.continuous_ofReal
    simpa only [Function.comp_def, Complex.ofReal_one, scaleRoots_one] using
      (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  · exact length_scaleRoots_eq_exterior_series p hp hn hcv g hg0 hga hg H hHa hH
theorem exists_exterior_length_parseval (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ g H : ℂ → ℂ, g 0 = 1 ∧ H 0 = 1 ∧ deriv H 0 = 0 ∧
      AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      InjOn (inverseFromMultiplier g) {w : ℂ | 1 < ‖w‖} ∧
      (∀ w, 1 < ‖w‖ → p.eval (inverseFromMultiplier g w) = w ^ p.natDegree) ∧
      (∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) ∧
      length p = ∑' k : ℕ, ENNReal.ofReal
        (2 * Real.pi * ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2) := by
  obtain ⟨g, hg0, hga, hg⟩ := exists_exterior_multiplier_on_unitDisk p hp hn hcv
  obtain ⟨H, hH0, hH1, hHa, hH⟩ := exists_exterior_jacobian_square_root p hn g hg0 hga
    (fun t ht => (hg t ht).1)
  refine ⟨g, H, hg0, hH0, hH1, hga, hHa,
    inverseFromMultiplier_injOn p hp hn hcv g hg0 hga (fun t ht => (hg t ht).1),
    inverseFromMultiplier_power p g (fun t ht => (hg t ht).1),
    (fun t ht => (hH t ht).1), ?_⟩
  exact exterior_length_parseval p hp hn hcv g hg0 hga (fun t ht => (hg t ht).1)
    H hHa (fun t ht => (hH t ht).1)
end EHP
