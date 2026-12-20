import Conjectures.Erdos.P114.M0408
import Conjectures.Erdos.P114.M0001
section
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
theorem exterior_polynomial_derivative_identity
    (p : ℂ[X]) (g : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) :
    t ^ (p.natDegree - 1) * p.derivative.eval (g t / t) * exteriorJacobian g t =
      (p.natDegree : ℂ) := by
  have htn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  have htn1 : ‖t‖ < 1 := by simpa only [mem_ball, dist_zero_right] using ht
  have hw : 1 < ‖t⁻¹‖ := by
    rw [norm_inv]
    exact (one_lt_inv₀ htn).mpr htn1
  have hcomp := (p.hasDerivAt (inverseFromMultiplier g t⁻¹)).comp t⁻¹
    (inverseFromMultiplier_hasDerivAt g hga t⁻¹ hw)
  have he : (fun w => p.eval (inverseFromMultiplier g w)) =ᶠ[𝓝 t⁻¹]
      (fun w : ℂ => w ^ p.natDegree) := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).mem_nhds hw] with w hw
    exact inverseFromMultiplier_power p g hg w hw
  have hd := hcomp.unique (((hasDerivAt_id t⁻¹).pow p.natDegree).congr_of_eventuallyEq he)
  simp only [inv_inv, mul_one, id_eq] at hd
  have heval : inverseFromMultiplier g t⁻¹ = g t / t := by
    simp only [inverseFromMultiplier, inv_inv, div_eq_mul_inv]
    ring
  rw [heval] at hd
  calc
    t ^ (p.natDegree - 1) * p.derivative.eval (g t / t) * exteriorJacobian g t =
        t ^ (p.natDegree - 1) * (p.derivative.eval (g t / t) * exteriorJacobian g t) := by ring
    _ = t ^ (p.natDegree - 1) * ((p.natDegree : ℂ) * t⁻¹ ^ (p.natDegree - 1)) := by rw [hd]
    _ = (p.natDegree : ℂ) * (t * t⁻¹) ^ (p.natDegree - 1) := by rw [mul_pow]; ring
    _ = (p.natDegree : ℂ) := by rw [mul_inv_cancel₀ ht0, one_pow, mul_one]
theorem exterior_quotient_remainder
    (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (g : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1) :
    ∃ V : ℂ → ℂ, AnalyticAt ℂ V 0 ∧
      (fun t => bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t))
        =ᶠ[𝓝 (0 : ℂ)]
      (fun t => exteriorJacobian g t / (p.natDegree : ℂ) - t ^ (p.natDegree + 2) * V t) := by
  let n := p.natDegree
  let R := deformationRemainder p
  let r := R.natDegree
  have hr : r ≤ n - 2 := by
    have H := deformationRemainder_natDegree_lt p hn
    dsimp only [r, R, n]
    omega
  let V : ℂ → ℂ := fun t => t ^ (n - 2 - r) *
    bivariateEval (homogenizedPolynomial R) t (g t) * exteriorJacobian g t / (n : ℂ)
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hVa : AnalyticOnNhd ℂ V (ball (0 : ℂ) 1) := by
    intro t ht
    exact (((analyticAt_id.pow _).mul
      (bivariateEval_analyticAt (homogenizedPolynomial R) id g t analyticAt_id (hga t ht))).mul
        (exteriorJacobian_analytic g hga t ht)).div_const
  refine ⟨V, hVa 0 h0, ?_⟩
  have hna : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  have hA : AnalyticOnNhd ℂ
      (fun t => bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t))
      (ball (0 : ℂ) 1) := by
    intro t ht
    exact bivariateEval_analyticAt _ id g t analyticAt_id (hga t ht)
  have hid (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) :
      bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t) =
      exteriorJacobian g t / (n : ℂ) - t ^ (n + 2) * V t := by
    have hpval := hg t ht
    rw [homogenizedPolynomial_eval_nonzero p t (g t) ht0] at hpval
    have hpder := exterior_polynomial_derivative_identity p g hga hg t ht ht0
    have hdiv := congrArg (fun q : ℂ[X] => q.eval (g t / t)) (deformation_division p)
    simp only [eval_pow, eval_add, eval_mul] at hdiv
    have he : n + 2 + (n - 2 - r) + r = 2 * n := by omega
    have he' : n - 1 + (n + 1) = 2 * n := by omega
    have H : (n : ℂ) * (t ^ (n + 1) * (deformationQuotient p).eval (g t / t)) +
        t ^ (2 * n) * R.eval (g t / t) * exteriorJacobian g t = exteriorJacobian g t := by
      calc
        _ = (t ^ (n - 1) * p.derivative.eval (g t / t) * exteriorJacobian g t) *
              (t ^ (n + 1) * (deformationQuotient p).eval (g t / t)) +
              t ^ (2 * n) * R.eval (g t / t) * exteriorJacobian g t := by rw [hpder]
        _ = t ^ (2 * n) *
            (p.derivative.eval (g t / t) * (deformationQuotient p).eval (g t / t) +
              R.eval (g t / t)) * exteriorJacobian g t := by
          rw [← he', pow_add]
          ring
        _ = (t ^ n * p.eval (g t / t)) ^ 2 * exteriorJacobian g t := by
          rw [← hdiv]
          rw [show 2 * n = n * 2 by omega, pow_mul]
          ring
        _ = exteriorJacobian g t := by rw [hpval]; ring
    rw [homogenizedPolynomial_eval_nonzero _ t (g t) ht0,
      deformationQuotient_natDegree p (by omega)]
    dsimp only [V]
    rw [homogenizedPolynomial_eval_nonzero R t (g t) ht0]
    change t ^ (n + 1) * _ = _
    have htprod : t ^ (n + 2) * t ^ (n - 2 - r) * t ^ r = t ^ (2 * n) := by
      rw [← pow_add, ← pow_add, he]
    rw [← mul_div_assoc, ← sub_div]
    apply (eq_div_iff hna).mpr
    linear_combination H + R.eval (g t / t) * exteriorJacobian g t * htprod
  have hpunc : (fun t => bivariateEval (homogenizedPolynomial (deformationQuotient p)) t (g t))
      =ᶠ[𝓝[≠] (0 : ℂ)] (fun t => exteriorJacobian g t / (n : ℂ) - t ^ (n + 2) * V t) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0)] with t ht0 ht
    exact hid t ht (by simpa using ht0)
  have hright : AnalyticAt ℂ (fun t => exteriorJacobian g t / (n : ℂ) - t ^ (n + 2) * V t) 0 :=
    ((exteriorJacobian_analytic g hga 0 h0).div_const).sub
      ((analyticAt_id.pow _).mul (hVa 0 h0))
  have he0 := tendsto_nhds_unique
    ((hA 0 h0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hright.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hpunc.symm)
  filter_upwards [isOpen_ball.mem_nhds h0] with t ht
  by_cases ht0 : t = 0
  · simpa only [ht0] using he0
  · exact hid t ht ht0
end EHP
end
end
section
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
theorem homogenizedAlong_derivative
    (Q : ℂ[X]) (hQ : 0 < Q.natDegree) (g : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) (ht0 : t ≠ 0) :
    t * deriv (fun s => bivariateEval (homogenizedPolynomial Q) s (g s)) t =
      (Q.natDegree : ℂ) * bivariateEval (homogenizedPolynomial Q) t (g t) -
        bivariateEval (homogenizedPolynomial Q.derivative) t (g t) * exteriorJacobian g t := by
  have he : (fun s => bivariateEval (homogenizedPolynomial Q) s (g s)) =ᶠ[𝓝 t]
      (fun s => s ^ Q.natDegree * Q.eval (g s / s)) := by
    filter_upwards [eventually_ne_nhds ht0] with s hs
    exact homogenizedPolynomial_eval_nonzero Q s (g s) hs
  have hf : HasDerivAt (fun s : ℂ => g s / s) ((deriv g t * t - g t) / t ^ 2) t := by
    simpa only [Pi.div_apply, id_eq, mul_one] using!
      ((hga t ht).differentiableAt.hasDerivAt.div (hasDerivAt_id t) ht0)
  have hd := ((hasDerivAt_id t).pow Q.natDegree).mul
    ((Q.hasDerivAt (g t / t)).comp (h := fun s : ℂ => g s / s) t hf)
  have hder := (hd.congr_of_eventuallyEq he).deriv
  rw [hder, homogenizedPolynomial_eval_nonzero Q t (g t) ht0,
    homogenizedPolynomial_eval_nonzero Q.derivative t (g t) ht0, natDegree_derivative]
  simp only [Function.comp_def, Pi.pow_apply, id_eq, mul_one, exteriorJacobian]
  have htp : t ^ Q.natDegree = t ^ (Q.natDegree - 1) * t := by
    conv_lhs => rw [← Nat.sub_add_cancel hQ, pow_succ]
  rw [htp]
  field_simp [ht0]
  ring
theorem homogenized_C_mul (Q : ℂ[X]) (c t y : ℂ) :
    bivariateEval (homogenizedPolynomial (C c * Q)) t y =
      c * bivariateEval (homogenizedPolynomial Q) t y := by
  simp only [homogenizedPolynomial_eval, mul_scaleRoots_of_noZeroDivisors,
    scaleRoots_C, eval_mul, eval_C]
theorem weighted_first_coefficient_eq (p : ℂ[X]) (g H : ℂ → ℂ) (t : ℂ) :
    weightedExteriorFunction (C (1 / 2 : ℂ) * (deformationQuotient p).derivative) g H t =
      bivariateEval (homogenizedPolynomial (deformationQuotient p).derivative) t (g t) * H t / 2 := by
  rw [weightedExteriorFunction, homogenized_C_mul]
  ring
end EHP
end
end
