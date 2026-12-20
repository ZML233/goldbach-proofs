import Conjectures.Erdos.P114.M0126
import Conjectures.Erdos.P114.M0125
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Conjectures.Erdos.P114.M0287
import Conjectures.Erdos.P114.M0301
import Conjectures.Erdos.P114.M0323
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
def rationalLiftVectorField (N D : ℂ[X]) (x : ℂ × ℂ) : ℂ × ℂ :=
  (N.eval x.1 * x.2, -D.derivative.eval x.1 * N.eval x.1 * x.2 ^ 3)
theorem analytic_rationalLiftVectorField (N D : ℂ[X]) :
    AnalyticOnNhd ℂ (rationalLiftVectorField N D) univ := by
  intro x _
  have hz := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x
  have hy := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x
  have hN := hz.aeval_polynomial N
  have hD := hz.aeval_polynomial D.derivative
  exact (hN.mul hy).prod (((hD.neg).mul hN).mul (hy.pow 3))
theorem rationalLift_invariant (N D : ℂ[X]) (f : ℂ → ℂ × ℂ)
    (R : ℝ) (hR : 0 < R)
    (hf : ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt f (rationalLiftVectorField N D (f t)) t)
    (h0 : D.eval (f 0).1 * (f 0).2 = 1) :
    ∀ t ∈ ball (0 : ℂ) R, D.eval (f t).1 * (f t).2 = 1 := by
  let A : ℂ → ℂ := fun t =>
    -D.derivative.eval (f t).1 * N.eval (f t).1 * (f t).2 ^ 2
  let u : ℂ → ℂ := fun t => D.eval (f t).1 * (f t).2 - 1
  have hfa : AnalyticOnNhd ℂ f (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ f (ball (0 : ℂ) R) from
      fun t ht => (hf t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hf0 := hfa 0 (mem_ball_self hR)
  have hz : AnalyticAt ℂ (fun t => (f t).1) 0 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt (f 0)).comp hf0
  have hy : AnalyticAt ℂ (fun t => (f t).2) 0 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt (f 0)).comp hf0
  have hA : AnalyticAt ℂ A 0 :=
    (((hz.aeval_polynomial D.derivative).neg).mul (hz.aeval_polynomial N)).mul (hy.pow 2)
  have hu (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : HasDerivAt u (A t * u t) t := by
    have hz' := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hy' := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
    have hd := ((D.hasDerivAt (f t).1).comp t hz').mul hy'
    convert hd.sub_const 1 using 1 <;> dsimp [u, A, rationalLiftVectorField]
    ring
  have H := holomorphic_linear_ode_zero A u (ball (0 : ℂ) R) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR) hA hu
    (by simp only [u, h0, sub_self])
  intro t ht
  exact sub_eq_zero.mp (H t ht)
theorem rationalLift_scalar_equation (N D : ℂ[X]) (f : ℂ → ℂ × ℂ)
    (R : ℝ) (hR : 0 < R)
    (hf : ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt f (rationalLiftVectorField N D (f t)) t)
    (h0 : D.eval (f 0).1 * (f 0).2 = 1) :
    ∀ t ∈ ball (0 : ℂ) R,
      D.eval (f t).1 ≠ 0 ∧ (f t).2 = (D.eval (f t).1)⁻¹ ∧
      HasDerivAt (fun s => (f s).1) (N.eval (f t).1 / D.eval (f t).1) t := by
  intro t ht
  have H := rationalLift_invariant N D f R hR hf h0 t ht
  have hD : D.eval (f t).1 ≠ 0 := by
    intro h
    simp only [h, zero_mul, zero_ne_one] at H
  have hy : (f t).2 = (D.eval (f t).1)⁻¹ := by
    apply (mul_left_cancel₀ hD)
    rw [H, mul_inv_cancel₀ hD]
  refine ⟨hD, hy, ?_⟩
  simpa only [rationalLiftVectorField, hy, div_eq_mul_inv]
    using! (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
theorem exists_uniform_rational_flow (N D : ℂ[X]) (B : ℝ) (hB : 0 ≤ B) :
    ∃ r > (0 : ℝ), ∀ z : ℂ, D.eval z ≠ 0 → ‖(z, (D.eval z)⁻¹)‖ ≤ B →
      ∃ f : ℂ → ℂ, f 0 = z ∧
        ∀ t ∈ ball (0 : ℂ) r, D.eval (f t) ≠ 0 ∧
          HasDerivAt f (N.eval (f t) / D.eval (f t)) t := by
  obtain ⟨r, hr, h⟩ := exists_uniform_holomorphic_ode_radius
    (rationalLiftVectorField N D) (analytic_rationalLiftVectorField N D) B hB
  refine ⟨r, hr, fun z hz hbound => ?_⟩
  obtain ⟨γ, hγ0, hγ⟩ := h (z, (D.eval z)⁻¹) hbound
  have hinit : D.eval (γ 0).1 * (γ 0).2 = 1 := by
    simpa only [hγ0] using mul_inv_cancel₀ hz
  refine ⟨fun t => (γ t).1, by simp only [hγ0], fun t ht => ?_⟩
  have H := rationalLift_scalar_equation N D γ r hr hγ hinit t ht
  exact ⟨H.1, H.2.2⟩
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem rational_graph_norm_sub_le (D : ℂ[X]) (x y : ℂ × ℂ) (B C : ℝ)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B)
    (hDx : D.eval x.1 * x.2 = 1) (hDy : D.eval y.1 * y.2 = 1)
    (hLip : ‖D.eval y.1 - D.eval x.1‖ ≤ C * ‖y.1 - x.1‖) :
    ‖x - y‖ ≤ (1 + B ^ 2 * C) * ‖x.1 - y.1‖ := by
  have hx2 := (norm_prod_le_iff.mp hx).2
  have hy2 := (norm_prod_le_iff.mp hy).2
  have hid : x.2 - y.2 = x.2 * y.2 * (D.eval y.1 - D.eval x.1) := by
    calc
      x.2 - y.2 = x.2 * (D.eval y.1 * y.2) - y.2 * (D.eval x.1 * x.2) := by
        rw [hDy, hDx, mul_one, mul_one]
      _ = _ := by ring
  have h2 : ‖x.2 - y.2‖ ≤ B ^ 2 * C * ‖x.1 - y.1‖ := by
    rw [hid, norm_mul, norm_mul]
    calc
      ‖x.2‖ * ‖y.2‖ * ‖D.eval y.1 - D.eval x.1‖ ≤
          B * B * (C * ‖y.1 - x.1‖) := by gcongr
      _ = B ^ 2 * C * ‖x.1 - y.1‖ := by rw [norm_sub_rev y.1 x.1]; ring
  rw [Prod.norm_def]
  apply max_le
  · change ‖x.1 - y.1‖ ≤ _
    nlinarith [norm_nonneg (x.1 - y.1), mul_nonneg (sq_nonneg B) hC]
  · change ‖x.2 - y.2‖ ≤ _
    nlinarith [norm_nonneg (x.1 - y.1)]
theorem exists_regular_rational_flow (N D : ℂ[X]) (hN : N ≠ 0)
    (U : Set ℂ) (hU : IsOpen U) (hD : ∀ z ∈ U, D.eval z ≠ 0)
    (B : ℝ) (hB : 0 ≤ B) (hbound : ∀ z ∈ U, ‖(z, (D.eval z)⁻¹)‖ ≤ B) :
    ∃ R > (0 : ℝ), ∃ M ≥ (0 : ℝ), ∃ χ : ℂ → ℂ → ℂ,
      (∀ z ∈ U, χ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun s => χ s z) (N.eval (χ t z) / D.eval (χ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (χ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (χ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, deriv (χ t) z ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, D.eval (χ t z) ≠ 0) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖χ t z - z‖ ≤ M * ‖t‖) := by
  let α : ℂ → ℂ × ℂ := fun z => (z, (D.eval z)⁻¹)
  let V := rationalLiftVectorField N D
  have hV := analytic_rationalLiftVectorField N D
  obtain ⟨R, hR, M, hM, γ, H⟩ := exists_uniform_holomorphic_ode_family V hV α U B hB hbound
  let χ : ℂ → ℂ → ℂ := fun t z => (γ z t).1
  have h0 : ∀ z ∈ U, γ z 0 = α z := fun z hz => (H z hz).1
  have hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (γ z) (V (γ z t)) t := fun z hz => (H z hz).2.1
  have hγB : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B + 1 :=
    fun z hz => (H z hz).2.2.1
  have hi (z : ℂ) (hz : z ∈ U) : D.eval (γ z 0).1 * (γ z 0).2 = 1 := by
    rw [h0 z hz]
    exact mul_inv_cancel₀ (hD z hz)
  have heq (z : ℂ) (hz : z ∈ U) := rationalLift_scalar_equation N D (γ z) R hR
    (hflow z hz) (hi z hz)
  have hinv (z : ℂ) (hz : z ∈ U) := rationalLift_invariant N D (γ z) R hR
    (hflow z hz) (hi z hz)
  have hχ0 : ∀ z ∈ U, χ 0 z = z := by
    intro z hz
    simp only [χ, h0 z hz, α]
  have hχflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun s => χ s z) (N.eval (χ t z) / D.eval (χ t z)) t :=
    fun z hz t ht => (heq z hz t ht).2.2
  have hα : ContinuousOn α U := by
    exact continuousOn_id.prodMk (D.continuous.continuousOn.inv₀ hD)
  have hcontinuous (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : ContinuousOn (χ t) U := by
    exact (bounded_ode_family_continuousOn V hV α U hα γ R (B + 1)
      h0 hflow hγB t ht).fst
  have han (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : AnalyticOnNhd ℂ (χ t) U := by
    apply scalar_flow_analyticOnNhd (fun z => N.eval z / D.eval z) χ U hU R hR
      (fun z hz => ((AnalyticOnNhd.eval_polynomial N) z (mem_univ _)).div
        ((AnalyticOnNhd.eval_polynomial D) z (mem_univ _)) (hD z hz))
      hχ0 hχflow _ t ht (hcontinuous t ht)
    apply (finite_setOfPred_isRoot hN).countable.mono
    intro z hz
    exact (div_eq_zero_iff.mp hz.2).resolve_right (hD z hz.1)
  have hαinj : InjOn α U := fun z _ w _ h => congrArg Prod.fst h
  have hinj (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : InjOn (χ t) U := by
    intro z hz w hw hzw
    apply bounded_ode_family_injOn V hV α U hαinj γ R (B + 1) h0 hflow hγB t ht hz hw
    apply Prod.ext
    · exact hzw
    · rw [(heq z hz t ht).2.1, (heq w hw t ht).2.1]
      change (D.eval (χ t z))⁻¹ = (D.eval (χ t w))⁻¹
      rw [hzw]
  have hder (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ U) :
      deriv (χ t) z ≠ 0 := by
    obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV (B + 1)
    obtain ⟨C, hC, hDC⟩ := exists_lipschitz_bound_on_bounded_states D.eval
      (AnalyticOnNhd.eval_polynomial D) (B + 1)
    apply derivative_ne_zero_of_lower_lipschitz (χ t) U hU
      ((1 + (B + 1) ^ 2 * C) * Real.exp (‖t‖ * L)) z (deriv (χ t) z) hz
      (han t ht z hz).differentiableAt.hasDerivAt
    intro w hw
    have Hrev := holomorphic_ode_reverse_stability V (γ w) (γ z) R L
      (hflow w hw) (hflow z hz)
      (fun s hs => hLip _ _ (hγB w hw s hs) (hγB z hz s hs)) t ht
    have Hnorm := rational_graph_norm_sub_le D (γ w t) (γ z t) (B + 1) C
      (by linarith) hC (hγB w hw t ht) (hγB z hz t ht)
      (hinv w hw t ht) (hinv z hz t ht)
      (hDC _ _ (norm_prod_le_iff.mp (hγB z hz t ht)).1
        (norm_prod_le_iff.mp (hγB w hw t ht)).1)
    have Hinit : ‖w - z‖ ≤ ‖γ w 0 - γ z 0‖ := by
      rw [h0 w hw, h0 z hz]
      exact norm_fst_le (α w - α z)
    calc
      ‖w - z‖ ≤ ‖γ w 0 - γ z 0‖ := Hinit
      _ ≤ ‖γ w t - γ z t‖ * Real.exp (‖t‖ * L) := Hrev
      _ ≤ ((1 + (B + 1) ^ 2 * C) * ‖χ t w - χ t z‖) * Real.exp (‖t‖ * L) :=
        mul_le_mul_of_nonneg_right Hnorm (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨R, hR, M, hM, χ, hχ0, hχflow, han, hinj, hder,
    (fun z hz t ht => (heq z hz t ht).1), ?_⟩
  intro z hz t ht
  exact (norm_fst_le (γ z t - α z)).trans ((H z hz).2.2.2 t ht)
end EHP
end
end
