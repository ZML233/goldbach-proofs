import Conjectures.Erdos.P114.M2776
noncomputable section
open Polynomial Metric Set
open EHP.Certificates
namespace EHP
private theorem linear_lower_of_variance {k : ℕ} (p : ℂ[X]) (C : Fin (k+1) → ℚ)
    (terms : List (ℚ × List (Fin (k+1))))
    (hlower : 2 ≤ ‖variancePolynomialValue (fun i : Fin (k+1) => p.coeff (i.val+1)) terms‖)
    (hupper : variancePolynomialMajorant C terms < 2)
    (hcap : ∀ i : Fin (k+1), i ≠ 0 → ‖p.coeff (i.val+1)‖ ≤ (C i : ℝ)) :
    (C 0 : ℝ) < ‖p.coeff 1‖ := by
  by_contra! h₁
  have hall (i : Fin (k+1)) : ‖p.coeff (i.val+1)‖ ≤ (C i : ℝ) := by
    by_cases hi : i = 0
    · subst i; simpa using h₁
    · exact hcap i hi
  have h := hlower.trans (norm_variancePolynomialValue_le _ C hall terms)
  exact (not_lt_of_ge h) (by exact_mod_cast hupper)
theorem sextic_linear_lower_of_variance_caps (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 6) (hc : IsCentered p) (hdiam : diam (criticalValues p) = 2)
    (v a : ℂ) (ha : a ≠ 0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (C : Fin 4 → ℚ) (hupper : variancePolynomialMajorant C SignedVariance.terms6 < 2)
    (hcap : ∀ i : Fin 4, i ≠ 0 → ‖p.coeff (i.val+1)‖ ≤ (C i : ℝ)) :
    (C 0 : ℝ) < ‖p.coeff 1‖ := by
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 6 (by decide) hp hd hdiam v a ha hcol
  have hc' : p.coeff 5 = 0 := by simpa only [IsCentered,hd] using hc
  rw [SignedVariance.expansion6 p hc' S hS] at hV
  exact linear_lower_of_variance (k:=3) p C _ hV hupper hcap
theorem sextic_linear_lower_on_primary_profile (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 6) (hc : IsCentered p) (hdiam : diam (criticalValues p) = 2)
    (v a : ℂ) (ha : a ≠ 0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (row : Fin 64)
    (hcap : ∀ i : Fin 4, i ≠ 0 → ‖p.coeff (i.val+1)‖ ≤ (SmallVarianceProfiles.caps6 row i : ℝ)) :
    (SmallVarianceProfiles.caps6 row 0 : ℝ) < ‖p.coeff 1‖ :=
  sextic_linear_lower_of_variance_caps p hp hd hc hdiam v a ha hcol
    _ (SmallVarianceProfiles.majorant6 row) hcap
theorem septic_linear_lower_of_variance_caps (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 7) (hc : IsCentered p) (hdiam : diam (criticalValues p) = 2)
    (v a : ℂ) (ha : a ≠ 0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (C : Fin 5 → ℚ) (hupper : variancePolynomialMajorant C SignedVariance.terms7 < 2)
    (hcap : ∀ i : Fin 5, i ≠ 0 → ‖p.coeff (i.val+1)‖ ≤ (C i : ℝ)) :
    (C 0 : ℝ) < ‖p.coeff 1‖ := by
  obtain ⟨S,hS,hV⟩ := exists_signed_critical_variance p 7 (by decide) hp hd hdiam v a ha hcol
  have hc' : p.coeff 6 = 0 := by simpa only [IsCentered,hd] using hc
  rw [SignedVariance.expansion7 p hc' S hS] at hV
  exact linear_lower_of_variance (k:=4) p C _ hV hupper hcap
theorem septic_linear_lower_on_primary_profile (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree = 7) (hc : IsCentered p) (hdiam : diam (criticalValues p) = 2)
    (v a : ℂ) (ha : a ≠ 0) (hcol : criticalValues p ⊆ range (fun t : ℝ => v+a*(t:ℂ)))
    (row : Fin 64)
    (hcap : ∀ i : Fin 5, i ≠ 0 → ‖p.coeff (i.val+1)‖ ≤ (SmallVarianceProfiles.caps7 row i : ℝ)) :
    (SmallVarianceProfiles.caps7 row 0 : ℝ) < ‖p.coeff 1‖ :=
  septic_linear_lower_of_variance_caps p hp hd hc hdiam v a ha hcol
    _ (SmallVarianceProfiles.majorant7 row) hcap
end EHP
