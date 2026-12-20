import Conjectures.Erdos.P114.M0352
import Conjectures.Erdos.P114.M0343
import Conjectures.Erdos.P114.M0339
import Conjectures.Erdos.P114.M0156
import Conjectures.Erdos.P114.M0124
import Conjectures.Erdos.P114.M0188
import Conjectures.Erdos.P114.M0222
import Conjectures.Erdos.P114.M0389
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_fixed_level_deformation (n : ℕ) (hn : 2 ≤ n)
    (p G N D : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hG : G ≠ 0) (hN : N ≠ 0)
    (hD : ∀ z ∈ lemniscate p, D.eval z ≠ 0)
    (hidentity : ∀ z, D.eval z ≠ 0 →
      p.derivative.eval z * (N.eval z / D.eval z) = G.eval (p.eval z)) :
    ∃ R > (0 : ℝ), ∃ V : Set ℂ, ∃ F : ℂ → ℂ[X], ∃ Ψ : ℂ → ℂ → ℂ,
      IsOpen V ∧ lemniscate p ⊆ V ∧ F 0 = p ∧
      (∀ t ∈ ball (0 : ℂ) R, (F t).Monic ∧ (F t).natDegree = n ∧ IsCentered (F t)) ∧
      (∀ z ∈ V, Ψ 0 z = z) ∧
      (∀ t ∈ ball (0 : ℂ) R, AnalyticOnNhd ℂ (Ψ t) V) ∧
      (∀ t ∈ ball (0 : ℂ) R, InjOn (Ψ t) V) ∧
      (∀ z ∈ V, AnalyticOnNhd ℂ (fun t => deriv (Ψ t) z) (ball (0 : ℂ) R)) ∧
      (∀ z ∈ V, deriv (Ψ 0) z = 1) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, deriv (Ψ t) z ≠ 0) ∧
      (∀ t ∈ ball (0 : ℂ) R, ∀ z ∈ V, (F t).eval (Ψ t z) = p.eval z) ∧
      (∀ z ∈ V, deriv (fun t => deriv (Ψ t) z) 0 =
        deriv (fun w => (((G.comp p / p.derivative) * D - N).eval w) / D.eval w) z) ∧
      ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R) := by
  have hn0 : 0 < p.natDegree := by omega
  obtain ⟨U, hU, hKU, hDU, B, hB, hUb⟩ :=
    exists_bounded_rational_neighborhood D (lemniscate p) (isCompact_lemniscate p hn0) hD
  have hzB (z : ℂ) (hz : z ∈ U) : ‖z‖ ≤ B :=
    (norm_fst_le (z, (D.eval z)⁻¹)).trans (hUb z hz)
  obtain ⟨A₀, hA₀⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    p.continuous.continuousOn
  let A := max A₀ 0
  have hA : 0 ≤ A := le_max_right _ _
  have hpU (z : ℂ) (hz : z ∈ U) : ‖p.eval z‖ ≤ A :=
    (hA₀ z (by simpa only [mem_closedBall, dist_zero_right] using hzB z hz)).trans (le_max_left _ _)
  obtain ⟨r₁, hr₁, _, _, BΦ, F, Φ, g, hF0, hF, hdF, hΦ0, hΦ, hΦa,
    hΦi, hΦd, hcomp, _, hΦB, hg0, hg, _⟩ :=
    exists_general_target_deformation n hn p G hp hd hc hG U hU B A hB.le hA hzB hpU
  obtain ⟨r₂, hr₂, M, hM, χ, hχ0, hχ, hχa, hχi, hχd, hχD, hχclose⟩ :=
    exists_regular_rational_flow N D hN U hU hDU B hB.le hUb
  obtain ⟨V, L, ρ, hρ, hV, hKV, hL, hLU, hbuffer⟩ :=
    exists_buffered_neighborhood (lemniscate p) U (isCompact_lemniscate p hn0) hU hKU
  have hVU : V ⊆ U := by
    intro z hz
    exact hLU (hbuffer z hz (mem_closedBall_self (by positivity)))
  let W : ℂ → ℂ := fun z => N.eval z / D.eval z
  have hWa : AnalyticOnNhd ℂ W U := by
    intro z hz
    exact ((AnalyticOnNhd.eval_polynomial N) z (mem_univ _)).div
      ((AnalyticOnNhd.eval_polynomial D) z (mem_univ _)) (hDU z hz)
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn (hWa.continuousOn.mono hLU)
  let R := min r₁ (min r₂ (ρ / (M + 1)))
  have hR : 0 < R := lt_min hr₁ (lt_min hr₂ (div_pos hρ (by linarith)))
  have hR1 : R ≤ r₁ := min_le_left _ _
  have hR2 : R ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hRM : R ≤ ρ / (M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hneg (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : -t ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right, norm_neg] using ht
  have hχnear (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ V) :
      dist (χ t z) z ≤ ρ := by
    have htM : ‖t‖ ≤ ρ / (M + 1) :=
      (show ‖t‖ < R from by simpa only [mem_ball, dist_zero_right] using ht).le.trans hRM
    have htρ := (le_div_iff₀ (show 0 < M + 1 by linarith)).mp htM
    rw [dist_eq_norm]
    exact (hχclose z (hVU hz) t (ball_subset_ball hR2 ht)).trans (by nlinarith [norm_nonneg t])
  have hχbuffer (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) (z : ℂ) (hz : z ∈ V) :
      χ t z ∈ L ∧ closedBall (χ t z) ρ ⊆ U :=
    buffered_ball_subset U V L ρ hρ.le hLU hbuffer z (χ t z) hz (hχnear t ht z hz)
  have hχmap (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : MapsTo (χ t) V U :=
    fun z hz => hLU (hχbuffer t ht z hz).1
  let Q : ℂ → ℂ → ℂ := fun t => (G.comp (F t) / (F t).derivative).eval
  have hFR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) := hF t (ball_subset_ball hR1 ht)
  have hΦaR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) := hΦa t (ball_subset_ball hR1 ht)
  have hχaR (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :=
    (hχa t (ball_subset_ball hR2 ht)).mono hVU
  have hcoeff : ContinuousOn (fun t => Polynomial.toFn n (F t)) (ball (0 : ℂ) R) := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (hdF j t (ball_subset_ball hR1 ht)).continuousAt
  have hb := general_source_velocity_bound n (by omega) G F Φ U R BΦ
    (fun t ht => ⟨(hFR t ht).1, (hFR t ht).2.1⟩) hcoeff
    (fun t ht z hz => hΦB z hz t (ball_subset_ball hR1 ht))
  have hJ (t z : ℂ) (ht : t ∈ ball (0 : ℂ) R) (hz : z ∈ V) :=
    compensatedSource_jacobian Φ χ Q W U V hU hV R ρ BΦ C hρ hΦaR
      (fun t _ => AnalyticOnNhd.eval_polynomial _) hWa
      (fun w hw u hu => hΦ w hw u (ball_subset_ball hR1 hu)) hb
      (fun w hw u hu => hχ w (hVU hw) u (ball_subset_ball hR2 hu)) hχaR hχmap
      (fun u hu w hw => (hχbuffer u hu w hw).2)
      (fun u hu w hw => hΦB w hw u (ball_subset_ball hR1 hu))
      (fun u hu w hw => hC _ (hχbuffer u hu w hw).1) t z ht hz
  let Ψ := compensatedSource Φ χ
  have hΨa (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : AnalyticOnNhd ℂ (Ψ t) V :=
    (hΦaR t ht).comp (hχaR (-t) (hneg t ht)) (hχmap (-t) (hneg t ht))
  have hpW (z : ℂ) (hz : z ∈ U) : p.eval z ∈ ball (0 : ℂ) (A + 1) := by
    simpa only [mem_ball, dist_zero_right] using (hpU z hz).trans_lt (lt_add_one A)
  have hproj (z : ℂ) (hz : z ∈ U) (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      p.eval (χ t z) = g t (p.eval z) := by
    apply rational_flow_polynomial_projection p G N D (fun u => χ u z)
      (fun u => g u (p.eval z)) R hR hidentity
      (fun u hu => hχD z hz u (ball_subset_ball hR2 hu))
      (fun u hu => hχ z hz u (ball_subset_ball hR2 hu))
      (fun u hu => hg (p.eval z) (hpW z hz) u (ball_subset_ball hR1 hu))
      (by rw [hχ0 z hz, hg0 _ (hpW z hz)]) t ht
  refine ⟨R, hR, V, F, Ψ, hV, hKV, hF0, hFR, ?_, hΨa, ?_, ?_, ?_, ?_, ?_, ?_, hcoeff⟩
  · intro z hz
    simp only [Ψ, compensatedSource, neg_zero, hχ0 z (hVU hz), hΦ0 z (hVU hz)]
  · intro t ht z hz w hw he
    apply hχi (-t) (ball_subset_ball hR2 (hneg t ht)) (hVU hz) (hVU hw)
    exact hΦi t (ball_subset_ball hR1 ht) (hχmap (-t) (hneg t ht) hz)
      (hχmap (-t) (hneg t ht) hw) he
  · intro z hz
    exact DifferentiableOn.analyticOnNhd
      (fun t ht => (hJ t z ht hz).differentiableAt.differentiableWithinAt) isOpen_ball
  · intro z hz
    exact compensatedSource_initial_jacobian Φ χ U V hU hV hVU hΦ0
      (fun w hw => hχ0 w (hVU hw)) z hz
  · intro t ht z hz
    have hnt := hneg t ht
    have H := ((hΦaR t ht (χ (-t) z) (hχmap (-t) hnt hz)).differentiableAt.hasDerivAt).comp z
      (hχaR (-t) hnt z hz).differentiableAt.hasDerivAt
    change deriv (Φ t ∘ χ (-t)) z ≠ 0
    rw [H.deriv]
    exact mul_ne_zero (hΦd t (ball_subset_ball hR1 ht) _ (hχmap (-t) hnt hz))
      (hχd (-t) (ball_subset_ball hR2 hnt) z (hVU hz))
  · intro t ht z hz
    have hnt := hneg t ht
    change (F t).eval (Φ t (χ (-t) z)) = p.eval z
    rw [hcomp t (ball_subset_ball hR1 ht) _ (hχmap (-t) hnt hz), hproj z (hVU hz) (-t) hnt]
    apply autonomous_flow_inverse G.eval g (ball (0 : ℂ) (A + 1))
      ((AnalyticOnNhd.eval_polynomial G).mono (subset_univ _)) R hg0
      (fun w hw u hu => hg w hw u (ball_subset_ball hR1 hu)) t (p.eval z) ht (hpW z (hVU hz))
    rw [← hproj z (hVU hz) (-t) hnt]
    exact hpW _ (hχmap (-t) hnt hz)
  · intro z hz
    rw [(hJ 0 z (mem_ball_self hR) hz).deriv]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hV.mem_nhds hz] with w hw
    rw [compensatedVelocity_initial Φ χ Q W U V hU hVU hΦ0
      (fun a ha => hχ0 a (hVU ha)) w hw]
    dsimp only [Q, W]
    rw [hF0, eval_sub, eval_mul]
    field_simp [hDU w (hVU hw)]
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory
open scoped ENNReal
namespace EHP
theorem coprime_quotient_velocity_numerator (N D Q : ℂ[X]) (h : IsCoprime N D) :
    IsCoprime (Q * D - N) D := by
  obtain ⟨a, b, hab⟩ := h
  refine ⟨-a, a * Q + b, ?_⟩
  calc
    -a * (Q * D - N) + (a * Q + b) * D = a * N + b * D := by ring
    _ = 1 := hab
theorem equality_denominator_at_off_circle_critical (p : ℂ[X]) (S : Finset ℂ)
    (hS : ∀ v ∈ S, ‖v‖ = 1) (N D d : ℂ[X])
    (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (ζ : ℂ) (hζ : IsCriticalPoint p ζ)
    (hoff : ‖p.eval ζ‖ ≠ 1) : D.eval ζ = 0 := by
  have hG : (equalityTarget S).eval (p.eval ζ) ≠ 0 := by
    rw [ne_eq, equalityTarget_eval_zero_iff]
    exact fun h => hoff (hS _ h)
  have hNe := congrArg (fun F : ℂ[X] => F.eval ζ) hN
  simp only [eval_mul, eval_comp] at hNe
  have hd : d.eval ζ ≠ 0 := (mul_ne_zero_iff.mp (hNe ▸ hG)).2
  have hDe := congrArg (fun F : ℂ[X] => F.eval ζ) hD
  change p.derivative.eval ζ = 0 at hζ
  rw [eval_mul, hζ] at hDe
  exact (mul_eq_zero.mp hDe).resolve_right hd
theorem equality_velocity_energy_pos (p : ℂ[X]) (hn : 0 < p.natDegree)
    (S : Finset ℂ) (hS : ∀ v ∈ S, ‖v‖ = 1) (N D d Q : ℂ[X])
    (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) (hc : IsCoprime N D)
    (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun w => (Q * D - N).eval w / D.eval w) z‖ ^ 2)
        ∂(μH[1] : Measure ℂ) := by
  have hD0 : D ≠ 0 := left_ne_zero_of_mul
    (hD ▸ (derivative_ne_zero.mpr hn.ne' : p.derivative ≠ 0))
  apply rational_derivative_energy_pos p (Q * D - N) D hn hD0
  exact wronskian_ne_zero_of_coprime_denominator_root _ D
    (coprime_quotient_velocity_numerator N D Q hc) hD0 ζ
    (equality_denominator_at_off_circle_critical p S hS N D d hN hD ζ hζ hoff)
theorem equality_velocity_numerator_identity (p : ℂ[X]) (S : Finset ℂ)
    (N D d : ℂ[X]) (hN : N * d = (equalityTarget S).comp p)
    (hD : D * d = p.derivative) :
    (((equalityTarget S).comp p / p.derivative) * D - N) * d =
      -targetRemainder (equalityTarget S) p := by
  have H := EuclideanDomain.div_add_mod ((equalityTarget S).comp p) p.derivative
  dsimp only [targetRemainder]
  rw [sub_mul, mul_assoc, hD, hN]
  linear_combination H
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set MeasureTheory Filter
open scoped ENNReal Topology
namespace EHP
theorem exists_longer_centered_near_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p) (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1)
    (s : Set (Fin n → ℂ)) (hs : s ∈ 𝓝 (Polynomial.toFn n p)) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧
      Polynomial.toFn n q ∈ s ∧ length p < length q := by
  have hn0 : 0 < p.natDegree := by omega
  obtain ⟨S, hS⟩ := exists_equality_target p hn0
  have hSunit : ∀ v ∈ S, ‖v‖ = 1 := fun v hv => ((hS v).mp hv).2
  have hScover : ∀ a, IsCriticalPoint p a → ‖p.eval a‖ = 1 → p.eval a ∈ S := by
    intro a ha ha1
    exact (hS _).mpr ⟨⟨a, ha, rfl⟩, ha1⟩
  let G := equalityTarget S
  have hGp : G.comp p ≠ 0 := equalityTarget_comp_ne_zero S p hn0
  have hG : G ≠ 0 := by
    intro he
    exact hGp (by rw [he, zero_comp])
  obtain ⟨N, D, d, hN, hD, hcop, _, _⟩ :=
    exists_reduced_polynomial_fraction (G.comp p) p.derivative (derivative_ne_zero.mpr hn0.ne')
  have hN0 : N ≠ 0 := left_ne_zero_of_mul (hN ▸ hGp)
  obtain ⟨R, hR, V, F, Ψ, hV, hcurve, hF0, hF, hΨ0, hΨa, hΨi, hJ, hJ0, hJne, hcomp, hJ1, hcoeff⟩ :=
    exists_fixed_level_deformation n hn p G N D hp hd hc hG hN0
      (equality_reduced_denominator_on_lemniscate p hn0 S hScover N D d hN hD hcop)
      (equality_reduced_field_identity p S N D d hN hD)
  have hpos : 0 < ∫⁻ z in lemniscate p,
      ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
    have he : (∫⁻ z in lemniscate p,
        ENNReal.ofReal (‖deriv (fun t => deriv (Ψ t) z) 0‖ ^ 2) ∂(μH[1] : Measure ℂ)) =
        ∫⁻ z in lemniscate p, ENNReal.ofReal
          (‖deriv (fun w => (((G.comp p / p.derivative) * D - N).eval w) / D.eval w) z‖ ^ 2)
            ∂(μH[1] : Measure ℂ) := by
      apply setLIntegral_congr_fun (isClosed_lemniscate p).measurableSet
      intro z hz
      dsimp only
      rw [hJ1 z (hcurve hz)]
    rw [he]
    exact equality_velocity_energy_pos p hn0 S hSunit N D d (G.comp p / p.derivative)
      hN hD hcop ζ hζ hoff
  have hFs : s ∈ 𝓝 (Polynomial.toFn n (F 0)) := by simpa only [hF0] using hs
  have hnear := (hcoeff.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hR))).eventually hFs
  obtain ⟨δ, hδ, hδsub⟩ := nhds_basis_ball.mem_iff.mp hnear
  let r := min (R / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hR) (half_pos hδ)
  have hrR : r < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have hrδ : r < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  obtain ⟨t, ht, hlong⟩ := exists_length_increase_of_analytic_variation p hn0 F Ψ V hcurve
    R r hr hrR hΨa hΨi
    (fun z hz => hJ z (hcurve hz)) (fun z hz => hJ0 z (hcurve hz))
    (fun t ht z hz => hJne t ht z (hcurve hz)) (by
      intro t ht z hz
      change ‖(F t).eval (Ψ t z)‖ = 1
      rw [hcomp t ht z (hcurve hz)]
      exact hz) hpos
  have htR : t ∈ ball (0 : ℂ) R :=
    closedBall_subset_ball hrR (sphere_subset_closedBall ht)
  exact ⟨F t, (hF t htR).1, (hF t htR).2.1, (hF t htR).2.2,
    hδsub (closedBall_subset_ball hrδ (sphere_subset_closedBall ht)), hlong⟩
theorem exists_longer_centered_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hc : IsCentered p) (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ IsCentered q ∧ length p < length q := by
  obtain ⟨q, hq, hdq, hcq, _, hlong⟩ := exists_longer_centered_near_of_off_circle_critical
    n hn p hp hd hc ζ hζ hoff univ (univ_mem : univ ∈ 𝓝 (Polynomial.toFn n p))
  exact ⟨q, hq, hdq, hcq, hlong⟩
theorem isCriticalPoint_comp_translate (p : ℂ[X]) (a ζ : ℂ) :
    IsCriticalPoint (p.comp (X + C a)) (ζ - a) ↔ IsCriticalPoint p ζ := by
  simp only [IsCriticalPoint, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
theorem exists_longer_of_off_circle_critical
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (ζ : ℂ) (hζ : IsCriticalPoint p ζ) (hoff : ‖p.eval ζ‖ ≠ 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = n ∧ length p < length q := by
  obtain ⟨hpc, hdc, hcc, hlc⟩ := centeredPolynomial_spec p hp (by omega)
  have hζc : IsCriticalPoint (centeredPolynomial p) (ζ - centeringShift p) :=
    (isCriticalPoint_comp_translate p (centeringShift p) ζ).mpr hζ
  have heval : (centeredPolynomial p).eval (ζ - centeringShift p) = p.eval ζ := by
    simp only [centeredPolynomial, eval_comp, eval_add, eval_X, eval_C, sub_add_cancel]
  obtain ⟨q, hq, hdq, _, hlong⟩ := exists_longer_centered_of_off_circle_critical n hn
    (centeredPolynomial p) hpc (hdc.trans hd) hcc (ζ - centeringShift p) hζc (by simpa only [heval] using hoff)
  exact ⟨q, hq, hdq, by simpa only [hlc] using hlong⟩
theorem critical_values_on_unit_circle_of_maximal
    (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hmax : ∀ q : ℂ[X], q.Monic → q.natDegree = n → length q ≤ length p) :
    ∀ v ∈ criticalValues p, ‖v‖ = 1 := by
  rintro v ⟨ζ, hζ, rfl⟩
  by_contra hoff
  obtain ⟨q, hq, hdq, hlong⟩ := exists_longer_of_off_circle_critical n hn p hp hd ζ hζ hoff
  exact (not_lt_of_ge (hmax q hq hdq)) hlong
end EHP
end
end
