import Conjectures.Erdos.P114.M0158
import Conjectures.Erdos.P114.M0187
import Conjectures.Erdos.P114.M0249
noncomputable section
open Polynomial Metric Set
namespace EHP
theorem exists_global_mobius_polynomial_flow (n : ℕ) (hn : 2 ≤ n) (p : ℂ[X])
    (hp : p.Monic) (hd : p.natDegree = n) (hc : IsCentered p)
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∃ F : ℂ → ℂ[X], F 0 = p ∧
      (∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β)) ∧
      (∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β) := by
  let a₀ : Fin n → ℂ := Polynomial.toFn n p
  have ha₀ : monicFromCoefficients n a₀ = p :=
    monicFromCoefficients_toFn_of_degree p n hp hd
  have hex := exists_holomorphic_ode_on_unitDisk_of_bound (targetVectorField n (X ^ 2))
    (analytic_targetVectorField n (by omega) (X ^ 2)) a₀
  obtain ⟨a, ha0, ha⟩ := hex (by
    intro R hR hR1
    obtain ⟨B, hB⟩ := exists_mobius_flow_coefficient_bound n hn R hR1
    refine ⟨B, ?_⟩
    intro r hr hrR f hf0 hf
    let F : ℂ → ℂ[X] := fun β => monicFromCoefficients n (f β)
    have hinit : F 0 = p := by simp only [F, hf0, ha₀]
    obtain ⟨hcen, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) f
      (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr)
      (by simpa only [hf0, ha₀]) hf
    have hF (β : ℂ) (hβ : β ∈ ball (0 : ℂ) r) :
        (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β) :=
      ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcen β hβ⟩
    have hder' : ∀ j β, β ∈ ball (0 : ℂ) r → HasDerivAt (fun t => (F t).coeff j)
        ((deformationRemainder (F β)).coeff j) β := by
      simpa only [F, targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
    have H := hB F (ball (0 : ℂ) r) isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      (mem_ball_self hr) hF hder' (by simpa only [hinit])
      ((ball_subset_ball hrR).trans ball_subset_closedBall)
    simpa only [F, toFn_monicFromCoefficients] using H)
  obtain ⟨hcenter, hder⟩ := coefficient_trajectory_properties n hn (X ^ 2) a
    (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self zero_lt_one) (by simpa only [ha0, ha₀]) ha
  refine ⟨fun β => monicFromCoefficients n (a β), ?_, ?_, ?_⟩
  · simpa only [ha0] using ha₀
  · intro β hβ
    exact ⟨monicFromCoefficients_monic n _, monicFromCoefficients_natDegree n _, hcenter β hβ⟩
  · simpa only [targetRemainder, pow_comp, X_comp, deformationRemainder] using hder
end EHP
