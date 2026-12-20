import Conjectures.Erdos.P114.M0440
import Conjectures.Erdos.P114.M0506
noncomputable section
open Finset Polynomial Metric
namespace EHP
def criticalVarianceFromSums (p : ℂ[X]) (n : ℕ) (S : ℕ → ℂ) : ℂ :=
  (∑ j∈Ico 1 n, ∑ k∈Ico 1 n, (reducedCriticalCoeff p n j * reducedCriticalCoeff p n k)*S (j+k)) -
  (∑ j∈Ico 1 n, reducedCriticalCoeff p n j * S j)^2 / ((n-1:ℕ):ℂ)
theorem exists_signed_critical_variance (p : ℂ[X]) (n : ℕ) (hn : 2≤n) (hp : p.Monic)
    (hd : p.natDegree=n) (hdiam : diam (criticalValues p)=2)
    (w u : ℂ) (hu : u≠0) (hcol : criticalValues p ⊆ Set.range (fun t : ℝ => w+u*(t:ℂ))) :
    ∃ S : ℕ → ℂ, (∀ k, 0<k → S k = -(k:ℂ)*criticalNewtonCoeff p n k -
      ∑ j∈range (k-1), criticalNewtonCoeff p n (j+1)*S (k-(j+1))) ∧
      2 ≤ ‖criticalVarianceFromSums p n S‖ := by
  classical
  let P := monicIteratedDerivative p 1
  have hP : P.Monic := monicIteratedDerivative_monic p hp 1 (by omega)
  have hdeg : P.natDegree=n-1 := (monicIteratedDerivative_natDegree p hp 1 (by omega)).trans (by rw [hd])
  have hh := exists_root_enumeration P
  rw [hdeg] at hh
  obtain ⟨ξ,hξ⟩ := hh
  let S (j : ℕ) : ℂ := ∑ i, ξ i^j
  let v (i : Fin (n-1)) := p.eval (ξ i)-p.coeff 0
  have hcrit (i : Fin (n-1)) : IsCriticalPoint p (ξ i) := by
    have h := root_enumeration_eval_eq_zero P ξ hξ i
    have hpos : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    simpa [P,monicIteratedDerivative,hd,hpos,IsCriticalPoint] using h
  refine ⟨S,?_,?_⟩
  · intro k hk
    have h := signed_root_power_sum P hP (n-1) hdeg ξ hξ k hk
    simpa only [P,S,descendingCoeff_monic_derivative p n (by omega) hd] using h
  · obtain ⟨h₁,h₂⟩ := polynomial_sample_power_sums ξ v (Ico 1 n) (reducedCriticalCoeff p n)
      (fun i => critical_value_as_reduced_sum p (by omega) hd _ (hcrit i))
    have h := critical_sample_variance_lower p n hn hp hd hdiam w u hu hcol ξ hξ
    change 2 ≤ ‖centeredValueVariance v‖ at h
    rwa [centeredValueVariance_eq v (by omega),h₁,h₂] at h
end EHP
