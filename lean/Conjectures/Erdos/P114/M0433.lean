import Conjectures.Erdos.P114.M0215
import Conjectures.Erdos.P114.M0415
import Conjectures.Erdos.P114.M0341
import Conjectures.Erdos.P114.M0409
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem square_root_linear_ode (J H A : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hHa : AnalyticOnNhd ℂ H U) (hpow : ∀ t ∈ U, H t ^ 2 = J t)
    (hne : ∀ t ∈ U, H t ≠ 0)
    (hJ : ∀ t ∈ U, HasDerivAt J (A t * J t) t) (t : ℂ) (ht : t ∈ U) :
    HasDerivAt H (A t / 2 * H t) t := by
  have hD := (hHa t ht).differentiableAt.hasDerivAt
  have he : (fun u => H u ^ 2) =ᶠ[𝓝 t] J := by
    filter_upwards [hU.mem_nhds ht] with u hu
    exact hpow u hu
  have hid := ((hD.pow 2).congr_of_eventuallyEq he.symm).unique (hJ t ht)
  rw [← hpow t ht] at hid
  simp only [Nat.cast_ofNat] at hid
  have hder : deriv H t = A t / 2 * H t := by
    apply mul_left_cancel₀ (hne t ht)
    linear_combination (1 / 2 : ℂ) * hid
  rwa [hder] at hD
theorem source_square_root_coefficient (n : ℕ) (hn : 2 ≤ n) (F : ℂ → ℂ[X])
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
    (z : ℂ) (hz : R * ‖(F 0).eval z‖ < 1)
    (H : ℂ → ℂ) (hH0 : H 0 = 1) (hHa : AnalyticOnNhd ℂ H (ball (0 : ℂ) R))
    (hpow : ∀ β ∈ ball (0 : ℂ) R, H β ^ 2 = deriv (Φ β) z) (k : ℕ) :
    iteratedDeriv k H 0 / (k.factorial : ℂ) =
      (sourceSqrtCoefficient n (fun β => deformationQuotient (F β)) k).eval z := by
  have hn0 : 0 < n := by omega
  have hFa (j : ℕ) : AnalyticOnNhd ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) :=
    (show DifferentiableOn ℂ (fun t => (F t).coeff j) (ball (0 : ℂ) R) from
      fun t ht => (hder j t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hQa := deformationQuotient_coeff_analytic n hn0 F _ isOpen_ball hF hFa
  have hQd (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :
      (deformationQuotient (F t)).natDegree ≤ n + 1 :=
    (deformationQuotient_family_degree n hn0 F _ hF t ht).le
  have hHne (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) : H t ≠ 0 := by
    intro he
    have hJne := source_family_derivative_ne_zero n hn F R hR Φ
      hF hder hΦ0 hΦ hcomp han t z ht hz
    rw [← hpow t ht, he, zero_pow (by norm_num : 2 ≠ 0)] at hJne
    exact hJne rfl
  have hHd := square_root_linear_ode (fun t => deriv (Φ t) z) H
    (fun t => (deformationQuotient (F t)).derivative.eval (Φ t z)) _
    isOpen_ball hHa hpow hHne
    (fun t ht => source_jacobian_hasDerivAt n hn F R Φ hF hder hΦ hcomp han t z ht hz)
  exact sourceSqrtCoefficient_eval n (fun β => deformationQuotient (F β)) _ isOpen_ball
    (mem_ball_self hR) hQd hQa (fun t => Φ t z) H z (hΦ0 z hz) hH0
    (hΦ z hz) hHd k
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set MeasureTheory
open scoped ENNReal
namespace EHP
theorem sourceSqrtCoefficient_energy (p : ℂ[X]) (hp : p.Monic) (hnp : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    ENNReal.ofReal (2 * Real.pi * modelSourceCoefficient n k ^ 2) ≤
      ∫⁻ z in lemniscate p, ENNReal.ofReal
        (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ) := by
  have H := weighted_lemniscate_length_ge_leadingCoeff p (sourceSqrtCoefficient n Q k)
    hp hnp hcv
  rwa [sourceSqrtCoefficient_leadingCoeff n hn Q U h0 hdeg hlead k,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (modelSourceCoefficient_pos n k hn)] at H
def sourceCoefficientExcess (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) (k : ℕ) : ℝ :=
  (∫⁻ z in lemniscate p, ENNReal.ofReal
    (‖(sourceSqrtCoefficient n Q k).eval z‖ ^ 2) ∂(μH[1] : Measure ℂ)).toReal -
      2 * Real.pi * modelSourceCoefficient n k ^ 2
theorem sourceCoefficientExcess_nonneg (p : ℂ[X]) (hp : p.Monic) (hnp : 0 < p.natDegree)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (n : ℕ) (hn : 0 < n) (Q : ℂ → ℂ[X]) (U : Set ℂ) (h0 : 0 ∈ U)
    (hdeg : ∀ t ∈ U, (Q t).natDegree ≤ n + 1)
    (hlead : ∀ t ∈ U, (Q t).coeff (n + 1) = (n : ℂ)⁻¹) (k : ℕ) :
    0 ≤ sourceCoefficientExcess p n Q k := by
  apply sub_nonneg.mpr
  have H := ENNReal.toReal_mono (polynomial_weighted_length_lt_top p
    (sourceSqrtCoefficient n Q k) hnp).ne
    (sourceSqrtCoefficient_energy p hp hnp hcv n hn Q U h0 hdeg hlead k)
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤
    2 * Real.pi * modelSourceCoefficient n k ^ 2)] using H
theorem sourceCoefficientExcess_zero (p : ℂ[X]) (n : ℕ) (Q : ℂ → ℂ[X]) :
    sourceCoefficientExcess p n Q 0 = (length p).toReal - 2 * Real.pi := by
  simp [sourceCoefficientExcess, sourceSqrtCoefficient, sourceSqrtJet,
    modelSourceCoefficient, length]
end EHP
end
end
