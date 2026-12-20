import Conjectures.Erdos.P114.M0523
import Conjectures.Erdos.P114.M0510
noncomputable section
open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem angular_line_deficit_root_integral_of_enumeration
    {m : ℕ} (P : ℂ[X]) (hp : P.Monic) (hn : 0 < P.natDegree)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
      ENNReal.ofReal (affineLineDeficit P 0
        (Complex.exp ((φ : ℂ) * Complex.I)))) =
      ∫⁻ z : ℂ, ENNReal.ofReal (rootTriangleDefect ξ z) := by
  have hm : P.natDegree = m := by
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots, ← hξ]
    simp
  subst m
  exact angular_line_deficit_root_integral P hp hn ξ hξ
theorem angular_mean_eq_weightedRootEnergy {m : ℕ}
    (P : ℂ[X]) (hp : P.Monic) (hn : 0 < P.natDegree)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    (ENNReal.ofReal Real.pi)⁻¹ *
      (∫⁻ φ in Ioo (-(Real.pi / 2)) (Real.pi / 2),
        ENNReal.ofReal (affineLineDeficit P 0
          (Complex.exp ((φ : ℂ) * Complex.I)))) =
      weightedRootEnergy ξ (fun _ => 1) := by
  rw [angular_line_deficit_root_integral_of_enumeration P hp hn ξ hξ]
  simp only [weightedRootEnergy, weightedRootDefect_one]
end EHP
