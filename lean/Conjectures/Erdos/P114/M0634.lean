import Conjectures.Erdos.P114.M0451
import Conjectures.Erdos.P114.M0629
noncomputable section
open Polynomial Complex Metric Set MeasureTheory
open scoped Topology ENNReal
namespace EHP
theorem length_add_first_excess_diameter_le_of_line_bound
    (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL : 0 ≤ L)
    (hline : ∀ p : ℂ[X], p.Monic → p.natDegree = n → IsCentered p →
      (∃ v₁ ∈ criticalValues p, ∃ v₂ ∈ criticalValues p, v₁ ≠ v₂) →
      ∀ w₀ u : ℂ, ‖u‖ = 1 →
        criticalValues p ⊆ range (fun t : ℝ => w₀ + u * (t : ℂ)) →
        L * (Metric.diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹ ≤ affineLineDeficit p w₀ u)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ = 1) :
    length p + ENNReal.ofReal (sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1) +
      ENNReal.ofReal (L * (Metric.diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹) ≤
        ENNReal.ofReal (mobiusUniversalBound n) := by
  have hnpos : 0 < p.natDegree := by rw [hd]; omega
  obtain ⟨F, hF0, hF, hder⟩ := exists_global_mobius_polynomial_flow n hn p hp hd hc
    (fun ζ hζ => (hcv ζ hζ).le)
  have hcvF : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1 := by
    simpa only [hF0] using hcv
  have Hmass := mobius_boundary_mass_bound n hn F hF hder hcvF
  have Hmean : ENNReal.ofReal (L * (Metric.diam (criticalValues p) / 2) ^ (n : ℝ)⁻¹) ≤
      ∫⁻ ξ, boundaryLineDeficit n F ξ ∂unitCircleProbability := by
    by_cases hdiam : Metric.diam (criticalValues p) = 0
    · simp only [hdiam, zero_div, Real.zero_rpow (show (n : ℝ)⁻¹ ≠ 0 by
        exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))), mul_zero, ENNReal.ofReal_zero]
      exact zero_le
    obtain ⟨v₁, hv₁, v₂, hv₂, hdist⟩ := compact_diameter_pair (criticalValues p)
      (criticalValues_finite p hnpos).isCompact
      (criticalValues_nonempty_of_two_le p (by rw [hd]; exact hn))
    have hne : v₁ ≠ v₂ := by
      intro he
      apply hdiam
      simpa only [he, sub_self, norm_zero] using hdist.symm
    have H := mean_boundary_deficit_of_line_bound n hn L hL hline F hF hder hcvF
      v₁ v₂ (by simpa only [hF0] using hv₁) (by simpa only [hF0] using hv₂) hne
    simpa only [hdist] using H
  have Hfirst : ENNReal.ofReal (sourceCoefficientExcess p n (fun _ => deformationQuotient p) 1) ≤
      ∑' k : ℕ, ENNReal.ofReal
        (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1)) := by
    have H := le_tsum (fun k : ℕ => ENNReal.ofReal
      (sourceCoefficientExcess (F 0) n (fun β => deformationQuotient (F β)) (k + 1))) 0
    simpa only [Nat.zero_add, sourceCoefficientExcess_one_eq, hF0] using H
  have H := (add_le_add (add_le_add (le_refl (length p)) Hfirst) Hmean)
  rw [← hF0] at H
  simpa only [hF0] using H.trans Hmass
end EHP
