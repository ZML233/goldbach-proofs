import Conjectures.Erdos.P114.M0282
noncomputable section
open Polynomial Metric Set
open scoped NNReal
namespace EHP
theorem coupled_of_polynomial_source_flows (n : ℕ) (F : ℂ → ℂ[X])
    (φ : ℂ → ℂ) (β : ℂ) (hF : (F β).Monic) (hd : (F β).natDegree = n)
    (hder : ∀ j, HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hφ : HasDerivAt φ ((deformationQuotient (F β)).eval (φ β)) β) :
    HasDerivAt (fun t => (Polynomial.toFn n (F t), φ t))
      (coupledTargetVectorField n (X ^ 2) (Polynomial.toFn n (F β), φ β)) β := by
  have haeq := monicFromCoefficients_toFn_of_degree (F β) n hF hd
  have ha : HasDerivAt (fun t => Polynomial.toFn n (F t))
      (targetVectorField n (X ^ 2) (Polynomial.toFn n (F β))) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      haeq, deformationRemainder] using! hder j
  simpa only [coupledTargetVectorField, pow_comp, X_comp, haeq, deformationQuotient]
    using! ha.prodMk hφ
theorem source_family_bilipschitz (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
    (R : ℝ) (_hR : 0 < R) (Φ : ℂ → ℂ → ℂ)
    (hF : ∀ β ∈ ball (0 : ℂ) R, (F β).Monic ∧ (F β).natDegree = n)
    (hder : ∀ j β, β ∈ ball (0 : ℂ) R → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hΦ0 : ∀ z, R * ‖(F 0).eval z‖ < 1 → Φ 0 z = z)
    (hΦ : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      HasDerivAt (fun t => Φ t z) ((deformationQuotient (F β)).eval (Φ β z)) β)
    (hcomp : ∀ z, R * ‖(F 0).eval z‖ < 1 → ∀ β ∈ ball (0 : ℂ) R,
      (F β).eval (Φ β z) = mobius β ((F 0).eval z))
    (β : ℂ) (hβ : β ∈ ball (0 : ℂ) R) :
    ∃ K : ℝ≥0, LipschitzOnWith K (Φ β) {z | R * ‖(F 0).eval z‖ < 1} ∧
      ∀ z w : ℂ, R * ‖(F 0).eval z‖ < 1 → R * ‖(F 0).eval w‖ < 1 →
        ‖z - w‖ ≤ K * ‖Φ β z - Φ β w‖ := by
  obtain ⟨r, hβr, hrR⟩ := exists_between (show ‖β‖ < R by simpa using hβ)
  have hr : 0 < r := (norm_nonneg β).trans_lt hβr
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      ContinuousAt a t := by
    apply continuousAt_pi.mpr
    intro j
    exact (hder j t ht).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (fun t ht => (ha t (hsub ht)).continuousWithinAt)
  let C : ℝ := 1 / (R - r)
  let D : ℝ := max B (B + C + 1)
  let γ : ℂ → ℂ → (Fin n → ℂ) × ℂ := fun z t => (a t, Φ t z)
  have hγ (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) :
      HasDerivAt (γ z) (coupledTargetVectorField n (X ^ 2) (γ z t)) t := by
    have htR := (ball_subset_ball hrR.le) ht
    exact coupled_of_polynomial_source_flows n F (fun t => Φ t z) t
      (hF t htR).1 (hF t htR).2 (fun j => hder j t htR) (hΦ z hz t htR)
  have hbound (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1) (t : ℂ)
      (ht : t ∈ ball (0 : ℂ) r) : ‖γ z t‖ ≤ D := by
    have htR := (ball_subset_ball hrR.le) ht
    have haB : ‖a t‖ ≤ B := hB t (ball_subset_closedBall ht)
    have hv : r * ‖(F 0).eval z‖ < 1 :=
      (mul_le_mul_of_nonneg_right hrR.le (norm_nonneg _)).trans_lt hz
    have hval : ‖(F t).eval (Φ t z)‖ ≤ C := by
      rw [hcomp z hz t htR]
      refine (mobius_norm_bound_general t ((F 0).eval z) r hv
        (show ‖t‖ < r by simpa using ht).le).trans ?_
      dsimp [C]
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      nlinarith
    have hrecon := monicFromCoefficients_toFn_of_degree (F t) n (hF t htR).1 (hF t htR).2
    have hzB : ‖Φ t z‖ ≤ B + C + 1 := by
      have H := norm_source_le_coefficients_eval n (by omega) (a t) (Φ t z)
      change ‖Φ t z‖ ≤ ‖a t‖ + ‖(monicFromCoefficients n (a t)).eval (Φ t z)‖ + 1 at H
      rw [show monicFromCoefficients n (a t) = F t from hrecon] at H
      exact H.trans (add_le_add (add_le_add haB hval) le_rfl)
    exact norm_prod_le_iff.mpr ⟨haB.trans (le_max_left _ _), hzB.trans (le_max_right _ _)⟩
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states
    (coupledTargetVectorField n (X ^ 2))
    (analytic_coupledTargetVectorField n (by omega) (X ^ 2)) D
  have Hnorm (z w t : ℂ) : ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
    simp only [γ, Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  refine ⟨⟨Real.exp (‖β‖ * L), (Real.exp_pos _).le⟩, ?_, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    have H := holomorphic_ode_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    simp only [dist_eq_norm]
    change ‖Φ β z - Φ β w‖ ≤ Real.exp (‖β‖ * L) * ‖z - w‖
    simpa only [mul_comm] using H
  · intro z w hz hw
    have H := holomorphic_ode_reverse_stability (coupledTargetVectorField n (X ^ 2))
      (γ z) (γ w) r L (hγ z hz) (hγ w hw)
      (fun t ht => hLip _ _ (hbound z hz t ht) (hbound w hw t ht)) β (by simpa using hβr)
    rw [Hnorm z w β, Hnorm z w 0, hΦ0 z hz, hΦ0 w hw] at H
    change ‖z - w‖ ≤ Real.exp (‖β‖ * L) * ‖Φ β z - Φ β w‖
    simpa only [mul_comm] using H
end EHP
