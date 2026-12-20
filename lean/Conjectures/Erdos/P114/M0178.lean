import Conjectures.Erdos.P114.M0169
import Conjectures.Erdos.P114.M0081
noncomputable section
open Polynomial Metric
namespace EHP
def targetRemainder (G p : ℂ[X]) : ℂ[X] := G.comp p % p.derivative
def targetVectorField (n : ℕ) (G : ℂ[X]) (a : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (targetRemainder G (monicFromCoefficients n a)).coeff j
theorem analytic_targetVectorField (n : ℕ) (hn : 0 < n) (G : ℂ[X]) :
    AnalyticOnNhd ℂ (targetVectorField n G) Set.univ :=
  AnalyticOnNhd.pi (fun j : Fin n => analytic_targetRemainder_coeff n hn G j)
theorem targetRemainder_natDegree_lt (G p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (targetRemainder G p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa only [targetRemainder, natDegree_derivative] using natDegree_mod_lt (G.comp p) hd
theorem targetVectorField_top (n : ℕ) (hn : 2 ≤ n) (G : ℂ[X]) (a : Fin n → ℂ) :
    targetVectorField n G a ⟨n - 1, by omega⟩ = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  simpa only [monicFromCoefficients_natDegree] using targetRemainder_natDegree_lt G
    (monicFromCoefficients n a) (by simpa only [monicFromCoefficients_natDegree])
theorem exists_local_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (G p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p) :
    ∃ r > (0 : ℝ), ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) r, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) r →
        HasDerivAt (fun t => (F t).coeff j) ((targetRemainder G (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p := by
    subst n
    exact monicFromCoefficients_toFn p hp
  obtain ⟨r, hr, a, ha0, ha⟩ := exists_holomorphic_ode (targetVectorField n G)
    (analytic_targetVectorField n (by omega) G) a₀
  have hcoord (j : Fin n) (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
      HasDerivAt (fun t => a t j) (targetVectorField n G (a β) j) β := by
    exact (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt β (ha β hβ)
  have htop (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) : a β ⟨n - 1, by omega⟩ = 0 := by
    have hd0 (t : ℂ) (ht : t ∈ ball (0 : ℂ) r) :
        HasDerivAt (fun t => a t ⟨n - 1, by omega⟩) 0 t := by
      simpa only [targetVectorField_top n hn G] using hcoord ⟨n - 1, by omega⟩ t ht
    have H := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
      (fun t ht => (hd0 t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd0 t ht).deriv) hβ (mem_ball_self hr)
    rw [ha0] at H
    have hc0 : a₀ ⟨n - 1, by omega⟩ = 0 := by
      change p.coeff (n - 1) = 0
      simpa only [IsCentered, hd] using hc
    exact H.trans hc0
  refine ⟨r, hr, (fun β => monicFromCoefficients n (a β)), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _,
      (monicFromCoefficients_centered n (by omega) _).mpr (htop β hβ)⟩
  · intro j β hβ
    by_cases hj : j < n
    · simpa only [monicFromCoefficients_coeff_low n _ ⟨j, hj⟩, targetVectorField] using
        hcoord ⟨j, hj⟩ β hβ
    · have hR : (targetRemainder G (monicFromCoefficients n (a β))).coeff j = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have H := targetRemainder_natDegree_lt G (monicFromCoefficients n (a β))
          (by simpa only [monicFromCoefficients_natDegree])
        rw [monicFromCoefficients_natDegree] at H
        omega
      simp only [monicFromCoefficients_coeff_high n _ j (by omega), hR]
      exact hasDerivAt_const β _
end EHP
