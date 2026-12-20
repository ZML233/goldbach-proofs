import Conjectures.Erdos.P114.M0228
import Conjectures.Erdos.P114.M0341
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
def exteriorJacobian (g : ℂ → ℂ) (t : ℂ) : ℂ := g t - t * deriv g t
theorem exteriorJacobian_analytic (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) :
    AnalyticOnNhd ℂ (exteriorJacobian g) (ball (0 : ℂ) 1) := by
  intro t ht
  exact (hg t ht).sub (analyticAt_id.mul (hg t ht).deriv)
theorem inverseFromMultiplier_hasDerivAt (g : ℂ → ℂ)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1)) (w : ℂ) (hw : 1 < ‖w‖) :
    HasDerivAt (inverseFromMultiplier g) (exteriorJacobian g w⁻¹) w := by
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have ht : w⁻¹ ∈ ball (0 : ℂ) 1 := by
    simpa only [mem_ball, dist_zero_right, norm_inv] using (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw
  have hd := (hasDerivAt_id w).mul ((hg _ ht).differentiableAt.hasDerivAt.comp w
    (hasDerivAt_inv hw0))
  convert! hd using 1
  simp only [exteriorJacobian, Function.comp_apply, one_mul, id_eq]
  field_simp
  ring
theorem exteriorJacobian_ne_zero (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : exteriorJacobian g t ≠ 0 := by
  by_cases ht0 : t = 0
  · simp [ht0, exteriorJacobian, hg0]
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by rw [norm_inv]; exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [inv_inv, mul_one] at hd
  intro hzero
  rw [hzero, mul_zero] at hd
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    (pow_ne_zero (p.natDegree - 1) (inv_ne_zero ht0))) hd.symm
theorem exteriorJacobian_hasDerivAt_zero (g : ℂ → ℂ)
    (hg : AnalyticAt ℂ g 0) : HasDerivAt (exteriorJacobian g) 0 0 := by
  convert! hg.differentiableAt.hasDerivAt.sub
    ((hasDerivAt_id (0 : ℂ)).mul hg.deriv.differentiableAt.hasDerivAt) using 1
  simp
theorem exists_exterior_jacobian_square_root (p : ℂ[X]) (hn : 0 < p.natDegree)
    (g : ℂ → ℂ) (hg0 : g 0 = 1) (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ deriv H 0 = 0 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        H t ^ 2 = exteriorJacobian g t ∧ H t ≠ 0 ∧ ‖H t‖ ^ 2 = ‖exteriorJacobian g t‖ := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_normalized_analytic_square_root (exteriorJacobian g) 1
    zero_lt_one (exteriorJacobian_analytic g hga)
    (exteriorJacobian_ne_zero p hn g hg0 hga hg) (by simp [exteriorJacobian, hg0])
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have he : (fun t => H t ^ 2) =ᶠ[𝓝 0] exteriorJacobian g := by
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact (hH t ht).1
  have hd := ((hHa 0 h0).differentiableAt.hasDerivAt.pow 2).unique
    ((exteriorJacobian_hasDerivAt_zero g (hga 0 h0)).congr_of_eventuallyEq he)
  have hH1 : deriv H 0 = 0 := by
    simp only [hH0, Nat.cast_ofNat] at hd
    linear_combination (1 / 2 : ℂ) * hd
  exact ⟨H, hH0, hH1, hHa, hH⟩
end EHP
