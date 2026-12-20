import Conjectures.Erdos.P114.M0053
import Conjectures.Erdos.P114.M0217
import Conjectures.Erdos.P114.M0351
import Conjectures.Erdos.P114.M0099
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology BigOperators
namespace EHP
theorem quartic_formal_inverse_coefficients
    (G : PowerSeries ℂ) (A B C : ℂ)
    (h0 : PowerSeries.coeff 0 G = 1)
    (he : G ^ 4 + PowerSeries.C A * PowerSeries.X ^ 2 * G ^ 2 +
      PowerSeries.C B * PowerSeries.X ^ 3 * G +
      PowerSeries.C C * PowerSeries.X ^ 4 = 1) :
    PowerSeries.coeff 1 G = 0 ∧
    PowerSeries.coeff 2 G = -A / 4 ∧
    PowerSeries.coeff 3 G = -B / 4 ∧
    PowerSeries.coeff 4 G = A ^ 2 / 32 - C / 4 := by
  have e1 := congrArg (PowerSeries.coeff 1) he
  have e2 := congrArg (PowerSeries.coeff 2) he
  have e3 := congrArg (PowerSeries.coeff 3) he
  have e4 := congrArg (PowerSeries.coeff 4) he
  norm_num [pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    PowerSeries.coeff_C, PowerSeries.coeff_X, h0] at e1 e2 e3 e4
  have h1 : PowerSeries.coeff 1 G = 0 := by linear_combination e1 / 4
  have h2 : PowerSeries.coeff 2 G = -A / 4 := by
    rw [h1] at e2
    linear_combination e2 / 4
  have h3 : PowerSeries.coeff 3 G = -B / 4 := by
    rw [h1, h2] at e3
    linear_combination e3 / 4
  have h4 : PowerSeries.coeff 4 G = A ^ 2 / 32 - C / 4 := by
    rw [h1, h2, h3] at e4
    linear_combination e4 / 4
  exact ⟨h1, h2, h3, h4⟩
theorem quartic_formal_square_root_coefficient
    (G H : PowerSeries ℂ) (A B C : ℂ)
    (hG : PowerSeries.coeff 1 G = 0 ∧
      PowerSeries.coeff 2 G = -A / 4 ∧
      PowerSeries.coeff 3 G = -B / 4 ∧
      PowerSeries.coeff 4 G = A ^ 2 / 32 - C / 4)
    (h0 : PowerSeries.coeff 0 H = 1)
    (he : ∀ k, PowerSeries.coeff k (H ^ 2) = (1 - (k : ℂ)) * PowerSeries.coeff k G) :
    PowerSeries.coeff 4 H = 3 * C / 8 - 7 * A ^ 2 / 128 := by
  obtain ⟨g1, g2, g3, g4⟩ := hG
  have e1 := he 1
  have e2 := he 2
  have e3 := he 3
  have e4 := he 4
  norm_num [pow_succ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    h0, g1, g2, g3, g4] at e1 e2 e3 e4
  have h1 : PowerSeries.coeff 1 H = 0 := e1
  have h2 : PowerSeries.coeff 2 H = A / 8 := by
    rw [h1] at e2
    linear_combination e2 / 2
  have h3 : PowerSeries.coeff 3 H = B / 4 := by
    rw [h1, h2] at e3
    linear_combination e3 / 2
  rw [h1, h2, h3] at e4
  linear_combination e4 / 2
theorem quartic_analytic_inverse_coefficient
    (g H : ℂ → ℂ) (A B C : ℂ)
    (hga : AnalyticAt ℂ g 0) (hHa : AnalyticAt ℂ H 0)
    (hg0 : g 0 = 1) (hH0 : H 0 = 1)
    (hg : (fun t => g t ^ 4 + A * t ^ 2 * g t ^ 2 + B * t ^ 3 * g t + C * t ^ 4)
      =ᶠ[𝓝 (0 : ℂ)] (fun _ => 1))
    (hH : (fun t => H t ^ 2) =ᶠ[𝓝 (0 : ℂ)] exteriorJacobian g) :
    iteratedDeriv 4 H 0 / ((4 : ℕ).factorial : ℂ) = 3 * C / 8 - 7 * A ^ 2 / 128 := by
  have eg := analyticTaylorSeries_congr _ _ hg
  have hga2 : AnalyticAt ℂ (fun t => A * t ^ 2 * g t ^ 2) 0 :=
    (analyticAt_const.mul (analyticAt_id.pow 2)).mul (hga.pow 2)
  have hga3 : AnalyticAt ℂ (fun t => B * t ^ 3 * g t) 0 :=
    (analyticAt_const.mul (analyticAt_id.pow 3)).mul hga
  have hga4 : AnalyticAt ℂ (fun t : ℂ => C * t ^ 4) 0 :=
    analyticAt_const.mul (analyticAt_id.pow 4)
  rw [analyticTaylorSeries_add
      (fun t => g t ^ 4 + A * t ^ 2 * g t ^ 2 + B * t ^ 3 * g t)
      (fun t => C * t ^ 4) (((hga.pow 4).add hga2).add hga3) hga4,
    analyticTaylorSeries_add (fun t => g t ^ 4 + A * t ^ 2 * g t ^ 2)
      (fun t => B * t ^ 3 * g t) ((hga.pow 4).add hga2) hga3,
    analyticTaylorSeries_add (fun t => g t ^ 4) (fun t => A * t ^ 2 * g t ^ 2)
      (hga.pow 4) hga2,
    analyticTaylorSeries_mul (fun t => A * t ^ 2) (fun t => g t ^ 2)
      (analyticAt_const.mul (analyticAt_id.pow 2)) (hga.pow 2),
    analyticTaylorSeries_mul (fun t => B * t ^ 3) g
      (analyticAt_const.mul (analyticAt_id.pow 3)) hga,
    analyticTaylorSeries_mul (fun _ => C) (fun t => t ^ 4)
      analyticAt_const (analyticAt_id.pow 4),
    analyticTaylorSeries_mul (fun _ => A) (fun t => t ^ 2)
      analyticAt_const (analyticAt_id.pow 2),
    analyticTaylorSeries_mul (fun _ => B) (fun t => t ^ 3)
      analyticAt_const (analyticAt_id.pow 3),
    analyticTaylorSeries_pow g hga 4, analyticTaylorSeries_pow g hga 2] at eg
  simp only [analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id, analyticTaylorSeries_id,
    analyticTaylorSeries_const, map_one] at eg
  have gcoeff := quartic_formal_inverse_coefficients (analyticTaylorSeries g) A B C
    (by simpa using hg0) eg
  have eh := analyticTaylorSeries_congr _ _ hH
  rw [analyticTaylorSeries_pow H hHa 2] at eh
  have hc (k : ℕ) : PowerSeries.coeff k (analyticTaylorSeries H ^ 2) =
      (1 - (k : ℂ)) * PowerSeries.coeff k (analyticTaylorSeries g) := by
    rw [eh]
    change PowerSeries.coeff k (analyticTaylorSeries (fun t => g t - t * deriv g t)) = _
    rw [analyticTaylorSeries_sub g (fun t => t * deriv g t) hga (analyticAt_id.mul hga.deriv), map_sub,
      analyticTaylorSeries_id_mul_deriv g hga]
    ring
  simpa only [analyticTaylorSeries_coeff] using
    quartic_formal_square_root_coefficient _ _ A B C gcoeff (by simpa using hH0) hc
theorem centered_quartic_homogenized_eval (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial p) t y =
      y ^ 4 + p.coeff 2 * t ^ 2 * y ^ 2 + p.coeff 1 * t ^ 3 * y + p.coeff 0 * t ^ 4 := by
  have hc3 : p.coeff 3 = 0 := by simpa only [IsCentered, hd, Nat.reduceSub] using hc
  have hpoly := monic_quartic_expansion p hp hd
  rw [hc3, C_0, zero_mul, add_zero] at hpoly
  by_cases ht : t = 0
  · subst t
    simp [homogenizedPolynomial_eval_zero p hp, hd]
  · rw [homogenizedPolynomial_eval_nonzero p t y ht, hd]
    conv_lhs => rw [hpoly]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X]
    field_simp
theorem quartic_exterior_sqrt_coefficient (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 4) (hc : IsCentered p)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    iteratedDeriv 4 H 0 / ((4 : ℕ).factorial : ℂ) =
      3 * p.coeff 0 / 8 - 7 * (p.coeff 2) ^ 2 / 128 := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  apply quartic_analytic_inverse_coefficient g H _ _ _ (hga 0 h0) (hHa 0 h0) hg0 hH0
  · filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    rw [← centered_quartic_homogenized_eval p hp hd hc t (g t)]
    exact hg t ht
  · filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    exact hH t ht
end EHP
