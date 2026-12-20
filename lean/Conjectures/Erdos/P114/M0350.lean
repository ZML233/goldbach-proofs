import Conjectures.Erdos.P114.M0341
import Conjectures.Erdos.P114.M0004
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology Real BigOperators
namespace EHP
theorem square_root_circle_parseval (J H : ℂ → ℂ) (R r : ℝ) (hr : 0 < r)
    (hrR : r < R) (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = J β) :
    HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
      (Real.circleAverage (fun β => ‖J β‖) 0 r) := by
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have he : Real.circleAverage (fun β => ‖H β‖ ^ 2) 0 r =
      Real.circleAverage (fun β => ‖J β‖) 0 r := by
    apply Real.circleAverage_congr_sphere
    intro β hβ
    have hb : β ∈ ball (0 : ℂ) R :=
      hsub (sphere_subset_closedBall (by simpa only [abs_of_pos hr] using hβ))
    dsimp only
    rw [← norm_pow, hpow β hb]
  rw [← he]
  exact analytic_circle_parseval H r hr (hH.mono hsub)
theorem source_parameter_parseval (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (han : ∀ β ∈ ball (0 : ℂ) R,
      AnalyticOnNhd ℂ (Φ β) {z | R * ‖(F 0).eval z‖ < 1})
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) :
    ∃ H : ℂ → ℂ, H 0 = 1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) R) ∧
      (∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) ∧
      (∀ r : ℝ, 0 < r → r < R →
        HasSum (fun k : ℕ => ‖iteratedDeriv k H 0 / (k.factorial : ℂ)‖ ^ 2 * r ^ (2 * k))
          (Real.circleAverage (fun β => ‖deriv (Φ β) z‖) 0 r)) ∧
      deriv H 0 = (deformationQuotient (F 0)).derivative.eval z / 2 := by
  obtain ⟨H, hH0, hHa, hH⟩ := exists_source_jacobian_square_root n hn F R hR Φ
    hF hder hΦ0 hΦ hcomp han z hz
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  refine ⟨H, hH0, hHa, fun β hβ => (hH β hβ).1,
    fun r hr hrR => square_root_circle_parseval (fun β => deriv (Φ β) z) H R r hr hrR hHa
      (fun β hβ => (hH β hβ).1), ?_⟩
  have hJ0 : deriv (Φ 0) z = 1 := by
    rw [← (hH 0 h0).1, hH0, one_pow]
  have hJ := source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han 0 z h0 hz
  rw [hΦ0 z hz, hJ0, mul_one] at hJ
  have hsq := (hHa 0 h0).differentiableAt.hasDerivAt.pow 2
  have he : (fun β => H β ^ 2) =ᶠ[𝓝 (0 : ℂ)] fun β => deriv (Φ β) z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with β hβ
    exact (hH β hβ).1
  have hsqJ := hsq.congr_of_eventuallyEq he.symm
  have hEq := hsqJ.unique hJ
  simp only [hH0, Nat.cast_ofNat, one_pow, mul_one] at hEq
  exact (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).mpr (by simpa only [mul_comm] using hEq)
end EHP
