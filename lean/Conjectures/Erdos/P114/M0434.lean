import Conjectures.Erdos.P114.M0424
noncomputable section
open Polynomial Complex Filter Metric Set
open scoped Topology
namespace EHP
theorem exterior_first_weight_remainder
    (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (g H : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧
      weightedExteriorFunction (C (1 / 2 : ℂ) * (deformationQuotient p).derivative) g H
        =ᶠ[𝓝 (0 : ℂ)]
      (fun t => (((p.natDegree : ℂ) + 1) / (2 * p.natDegree)) * H t -
        t * deriv H t / (p.natDegree : ℂ) + t ^ (p.natDegree + 2) * K t) := by
  let n := p.natDegree
  let Q := deformationQuotient p
  let A : ℂ → ℂ := fun t => bivariateEval (homogenizedPolynomial Q) t (g t)
  let W := weightedExteriorFunction (C (1 / 2 : ℂ) * Q.derivative) g H
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [n]; omega)
  obtain ⟨V, hVa, hAV⟩ := exterior_quotient_remainder p hn g hga hg
  let K : ℂ → ℂ := fun t => (V t + t * deriv V t) / (2 * H t)
  have hKa : AnalyticAt ℂ K 0 := by
    exact (hVa.add (analyticAt_id.mul hVa.deriv)).div
      (analyticAt_const.mul (hHa 0 h0)) (by simp [hH0])
  refine ⟨K, hKa, ?_⟩
  have he : A =ᶠ[𝓝 (0 : ℂ)] (fun t => H t ^ 2 / (n : ℂ) - t ^ (n + 2) * V t) := by
    filter_upwards [hAV, isOpen_ball.mem_nhds h0] with t hAt ht
    simpa only [A, Q, n, hH t ht] using hAt
  have hWcont : ContinuousAt W 0 :=
    (weightedExteriorFunction_analytic _ g H hga hHa 0 h0).continuousAt
  have hright : AnalyticAt ℂ (fun t => (((n : ℂ) + 1) / (2 * n)) * H t -
      t * deriv H t / (n : ℂ) + t ^ (n + 2) * K t) 0 :=
    ((analyticAt_const.mul (hHa 0 h0)).sub
      (analyticAt_id.mul (hHa 0 h0).deriv).div_const).add
      ((analyticAt_id.pow _).mul hKa)
  apply continuousAt_eventuallyEq_of_punctured W _ hWcont hright.continuousAt
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0),
    he.filter_mono nhdsWithin_le_nhds, he.deriv.filter_mono nhdsWithin_le_nhds,
    hVa.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    ((hHa 0 h0).continuousAt.eventually_ne (by simp [hH0] : H 0 ≠ 0)).filter_mono nhdsWithin_le_nhds]
      with t ht0 ht hAt hAd hVat hHt
  have htne : t ≠ 0 := by simpa using ht0
  have hQd : Q.natDegree = n + 1 := deformationQuotient_natDegree p (by omega)
  have Hrel := homogenizedAlong_derivative Q (by rw [hQd]; omega) g hga t ht htne
  change t * deriv A t = _ at Hrel
  rw [hQd] at Hrel
  have hdiff := (((hHa t ht).differentiableAt.hasDerivAt.pow 2).div_const (n : ℂ)).sub
    (((hasDerivAt_id t).pow (n + 2)).mul hVat.differentiableAt.hasDerivAt)
  have hdeval : deriv (fun s => H s ^ 2 / (n : ℂ) - s ^ (n + 2) * V s) t =
      2 * H t * deriv H t / (n : ℂ) -
        (((n : ℂ) + 2) * t ^ (n + 1) * V t + t ^ (n + 2) * deriv V t) := by
    simpa only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, id_eq, Nat.cast_add, Nat.cast_ofNat,
      Nat.reduceSub, pow_one, mul_one, show n + 2 - 1 = n + 1 by omega] using! hdiff.deriv
  rw [hdeval] at hAd
  simp only [Nat.cast_add, Nat.cast_one] at hAd Hrel
  have hmul : 2 * W t * H t =
      bivariateEval (homogenizedPolynomial Q.derivative) t (g t) * exteriorJacobian g t := by
    dsimp only [W]
    rw [weighted_first_coefficient_eq, ← hH t ht]
    ring
  rw [← hmul] at Hrel
  change t * deriv A t = ((n : ℂ) + 1) * A t - 2 * W t * H t at Hrel
  rw [hAt, hAd] at Hrel
  change W t = _
  dsimp only [K]
  field_simp [hnc, hHt] at Hrel ⊢
  rw [pow_succ (t : ℂ) (n + 1), pow_succ (t : ℂ) n] at Hrel ⊢
  linear_combination Hrel
theorem exterior_first_weight_coefficient
    (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (g H : ℂ → ℂ)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1,
      bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1))
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t) :
    iteratedDeriv p.natDegree
      (weightedExteriorFunction (C (1 / 2 : ℂ) * (deformationQuotient p).derivative) g H) 0 /
        (p.natDegree.factorial : ℂ) =
      -((1 - (p.natDegree : ℂ)⁻¹) / 2) *
        (iteratedDeriv p.natDegree H 0 / (p.natDegree.factorial : ℂ)) := by
  obtain ⟨K, hKa, he⟩ := exterior_first_weight_remainder p hn g H hga hg hH0 hHa hH
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hHanalytic := hHa 0 h0
  have hmain : AnalyticAt ℂ (fun t => (((p.natDegree : ℂ) + 1) / (2 * p.natDegree)) * H t -
      t * deriv H t / (p.natDegree : ℂ)) 0 :=
    (analyticAt_const.mul hHanalytic).sub (analyticAt_id.mul hHanalytic.deriv).div_const
  have hid := coefficient_of_analytic_power_remainder p.natDegree (p.natDegree + 2)
    (by omega) _ _ K hmain hKa he
  rw [hid]
  have ha : AnalyticAt ℂ (fun t => (((p.natDegree : ℂ) + 1) / (2 * p.natDegree)) * H t) 0 :=
    analyticAt_const.mul hHanalytic
  rw [iteratedDeriv_fun_sub ha.contDiffAt
    (show AnalyticAt ℂ (fun t => t * deriv H t / (p.natDegree : ℂ)) 0 from
      (analyticAt_id.mul hHanalytic.deriv).div_const).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_div_const,
    iteratedDeriv_id_mul_deriv_zero _ H hHanalytic]
  have hn0 : (p.natDegree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]
  ring
end EHP
