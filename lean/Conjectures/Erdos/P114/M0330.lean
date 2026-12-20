import Conjectures.Erdos.P114.M0287
import Conjectures.Erdos.P114.M0189
import Conjectures.Erdos.P114.M0293
import Conjectures.Erdos.P114.M0323
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_uniform_polynomial_source_flow (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (s : ℝ) (hs : 0 < s)
    (hF : ∀ t ∈ ball (0 : ℂ) s, (F t).Monic ∧ (F t).natDegree = n)
    (hdF : ∀ j t, t ∈ ball (0 : ℂ) s → HasDerivAt (fun u => (F u).coeff j)
      ((targetRemainder G (F t)).coeff j) t)
    (U : Set ℂ) (B : ℝ) (_hB : 0 ≤ B) (hUbound : ∀ z ∈ U, ‖z‖ ≤ B) :
    ∃ R > (0 : ℝ), R ≤ s ∧ ∃ M ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ D : ℝ,
    ∃ Φ : ℂ → ℂ → ℂ,
      (∀ z ∈ U, Φ 0 z = z) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
        HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t) ∧
      (∀ t ∈ ball (0 : ℂ) R, ContinuousOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, ∀ w ∈ U,
        ‖z - w‖ ≤ C * ‖Φ t z - Φ t w‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z - z‖ ≤ M * ‖t‖) ∧
      (∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖Φ t z‖ ≤ D) := by
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have haeq (t : ℂ) (ht : t ∈ ball (0 : ℂ) s) : monicFromCoefficients n (a t) = F t :=
    monicFromCoefficients_toFn_of_degree (F t) n (hF t ht).1 (hF t ht).2
  have ha (t : ℂ) (ht : t ∈ ball (0 : ℂ) s) :
      HasDerivAt a (targetVectorField n G (a t)) t := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, haeq t ht] using! hdF j t ht
  let α : ℂ → (Fin n → ℂ) × ℂ := fun z => (a 0, z)
  let B₀ := max ‖a 0‖ B
  let V := coupledTargetVectorField n G
  have hV := analytic_coupledTargetVectorField n (by omega) G
  obtain ⟨r, hr, M, hM, γ, H⟩ := exists_uniform_holomorphic_ode_family V hV α U B₀
    ((norm_nonneg (a 0)).trans (le_max_left _ _)) (by
      intro z hz
      exact norm_prod_le_iff.mpr ⟨le_max_left _ _, (hUbound z hz).trans (le_max_right _ _)⟩)
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  have hRr : R ≤ r := min_le_left _ _
  have hRs : R ≤ s := min_le_right _ _
  have h0 : ∀ z ∈ U, γ z 0 = α z := fun z hz => (H z hz).1
  have hflow : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (γ z) (V (γ z t)) t := fun z hz t ht => (H z hz).2.1 t (ball_subset_ball hRr ht)
  have hγB : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R, ‖γ z t‖ ≤ B₀ + 1 :=
    fun z hz t ht => (H z hz).2.2.1 t (ball_subset_ball hRr ht)
  have hfirst (z : ℂ) (hz : z ∈ U) (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      (γ z t).1 = a t := by
    have heq := holomorphic_ode_unique (targetVectorField n G) (a 0)
      (analytic_targetVectorField n (by omega) G (a 0) (mem_univ _))
      a (fun u => (γ z u).1) (ball (0 : ℂ) R) isOpen_ball
      (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
      (fun u hu => ha u (ball_subset_ball hRs hu)) (fun u hu => by
        simpa only [V, coupledTargetVectorField] using!
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt u (hflow z hz u hu))
      rfl (by simp only [h0 z hz, α])
    exact (heq ht).symm
  let Φ : ℂ → ℂ → ℂ := fun t z => (γ z t).2
  have hΦ0 : ∀ z ∈ U, Φ 0 z = z := by intro z hz; simp only [Φ, h0 z hz, α]
  have hnorm (z w t : ℂ) (hz : z ∈ U) (hw : w ∈ U) (ht : t ∈ ball (0 : ℂ) R) :
      ‖γ z t - γ w t‖ = ‖Φ t z - Φ t w‖ := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, hfirst z hz t ht, hfirst w hw t ht,
      sub_self, norm_zero, max_eq_right (norm_nonneg _), Φ]
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_bound_on_bounded_states V hV (B₀ + 1)
  let C := Real.exp (R * L)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  refine ⟨R, hR, hRs, M, hM, C, hC, B₀ + 1, Φ, hΦ0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz t ht
    have Hder := (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ).hasFDerivAt.comp_hasDerivAt t
      (hflow z hz t ht)
    simpa only [V, coupledTargetVectorField, hfirst z hz t ht,
      haeq t (ball_subset_ball hRs ht), Φ] using! Hder
  · intro t ht
    exact (bounded_ode_family_continuousOn V hV α U
      (continuous_const.prodMk continuous_id).continuousOn γ R (B₀ + 1) h0 hflow hγB t ht).snd
  · intro t ht z hz w hw hzw
    apply (bounded_ode_family_injOn V hV α U (fun z _ w _ h => congrArg Prod.snd h)
      γ R (B₀ + 1) h0 hflow hγB t ht) hz hw
    apply Prod.ext
    · rw [hfirst z hz t ht, hfirst w hw t ht]
    · exact hzw
  · intro t ht z hz w hw
    have Hrev := holomorphic_ode_reverse_stability V (γ z) (γ w) R L (hflow z hz) (hflow w hw)
      (fun u hu => hLip _ _ (hγB z hz u hu) (hγB w hw u hu)) t ht
    rw [hnorm z w 0 hz hw (mem_ball_self hR), hnorm z w t hz hw ht, hΦ0 z hz, hΦ0 w hw] at Hrev
    calc
      ‖z - w‖ ≤ ‖Φ t z - Φ t w‖ * Real.exp (‖t‖ * L) := Hrev
      _ ≤ ‖Φ t z - Φ t w‖ * C := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by simpa using (mem_ball.mp ht).le) hL)
      _ = C * ‖Φ t z - Φ t w‖ := mul_comm _ _
  · intro z hz t ht
    exact (norm_snd_le (γ z t - α z)).trans ((H z hz).2.2.2 t (ball_subset_ball hRr ht))
  · intro z hz t ht
    exact (norm_prod_le_iff.mp (hγB z hz t ht)).2
theorem polynomial_source_analytic_of_target_flow (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X])
    (F : ℂ → ℂ[X]) (Φ g : ℂ → ℂ → ℂ) (R : ℝ) (hR : 0 < R)
    (U W : Set ℂ) (hU : IsOpen U)
    (hF : ∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n)
    (hdF : ∀ j t, t ∈ ball (0 : ℂ) R → HasDerivAt (fun u => (F u).coeff j)
      ((targetRemainder G (F t)).coeff j) t)
    (hΦ0 : ∀ z ∈ U, Φ 0 z = z)
    (hΦ : ∀ z ∈ U, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => Φ u z) ((G.comp (F t) / (F t).derivative).eval (Φ t z)) t)
    (hcont : ∀ t ∈ ball (0 : ℂ) R, ContinuousOn (Φ t) U)
    (hinj : ∀ t ∈ ball (0 : ℂ) R, InjOn (Φ t) U)
    (hpW : MapsTo (F 0).eval U W)
    (hg0 : ∀ v ∈ W, g 0 v = v)
    (hg : ∀ v ∈ W, ∀ t ∈ ball (0 : ℂ) R,
      HasDerivAt (fun u => g u v) (G.eval (g t v)) t)
    (hgan : ∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (g t) W) :
    (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ U, (F t).eval (Φ t z) = g t ((F 0).eval z)) ∧
    (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Φ t) U) := by
  have hcomp (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ U) :
      (F t).eval (Φ t z) = g t ((F 0).eval z) := by
    apply holomorphic_ode_unique G.eval ((F 0).eval z)
      ((AnalyticOnNhd.eval_polynomial G) _ (mem_univ _))
      (fun u => (F u).eval (Φ u z)) (fun u => g u ((F 0).eval z))
      (ball (0 : ℂ) R) isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected (mem_ball_self hR)
      _ (hg _ (hpW hz)) (by rw [hΦ0 z hz]) (hg0 _ (hpW hz)) ht
    intro u hu
    apply polynomial_source_flow_eval F (fun t => Φ t z) G u n hn _ (fun j => hdF j u hu) (hΦ z hz u hu)
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds hu) (fun v hv => (hF v hv).2)
  refine ⟨hcomp, fun t ht => ?_⟩
  apply analytic_polynomial_lift (F t) (by rw [(hF t ht).2]; omega)
    (Φ t) (fun z => g t ((F 0).eval z)) U hU (hcont t ht) (hinj t ht) _ (hcomp t ht)
  exact (hgan t ht).comp ((AnalyticOnNhd.eval_polynomial (F 0)).mono (subset_univ U)) hpW
end EHP
