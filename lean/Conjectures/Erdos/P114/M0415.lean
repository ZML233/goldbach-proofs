import Conjectures.Erdos.P114.M0179
import Conjectures.Erdos.P114.M0408
noncomputable section
open Polynomial Set
namespace EHP
theorem analytic_targetQuotient_coeff (n : ℕ) (hn : 0 < n) (G : ℂ[X]) (j : ℕ) :
    AnalyticOnNhd ℂ
      (fun a : Fin n → ℂ =>
        (G.comp (monicFromCoefficients n a) / (monicFromCoefficients n a).derivative).coeff j)
      univ := by
  have H := AnalyticOnNhd.eval_mvPolynomial ((universalTargetQuotient n G).coeff j)
  convert H using 1
  funext a
  have he := congrArg (fun p : ℂ[X] => p.coeff j)
    (universalTargetQuotient_specialize n hn G a)
  simpa only [coeff_map] using he.symm
theorem deformationQuotient_coeff_analytic (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ) (hU : IsOpen U)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n)
    (hFa : ∀ j, AnalyticOnNhd ℂ (fun t => (F t).coeff j) U) (j : ℕ) :
    AnalyticOnNhd ℂ (fun t => (deformationQuotient (F t)).coeff j) U := by
  let a : ℂ → Fin n → ℂ := fun t => Polynomial.toFn n (F t)
  have ha : AnalyticOnNhd ℂ a U := AnalyticOnNhd.pi (fun i => hFa i)
  have H := (analytic_targetQuotient_coeff n hn (X ^ 2) j).comp ha (mapsTo_univ _ _)
  apply AnalyticOnNhd.congr hU H
  intro t ht
  have he := monicFromCoefficients_toFn_of_degree (F t) n (hF t ht).1 (hF t ht).2
  change (((X ^ 2).comp (monicFromCoefficients n (Polynomial.toFn n (F t)))) /
    (monicFromCoefficients n (Polynomial.toFn n (F t))).derivative).coeff j = _
  simp only [he, pow_comp, X_comp, deformationQuotient]
theorem deformationQuotient_family_degree (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
    (deformationQuotient (F t)).natDegree = n + 1 := by
  rw [deformationQuotient_natDegree _ (by rw [(hF t ht).2]; exact hn), (hF t ht).2]
theorem deformationQuotient_family_top_coeff (n : ℕ) (hn : 0 < n)
    (F : ℂ → ℂ[X]) (U : Set ℂ)
    (hF : ∀ t ∈ U, (F t).Monic ∧ (F t).natDegree = n) (t : ℂ) (ht : t ∈ U) :
    (deformationQuotient (F t)).coeff (n + 1) = (n : ℂ)⁻¹ := by
  rw [← deformationQuotient_family_degree n hn F U hF t ht, coeff_natDegree,
    deformationQuotient_leadingCoeff _ (hF t ht).1 (by rw [(hF t ht).2]; exact hn),
    (hF t ht).2]
end EHP
