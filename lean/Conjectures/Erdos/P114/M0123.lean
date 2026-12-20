import Conjectures.Erdos.P114.M0072
import Conjectures.Erdos.P114.M0104
noncomputable section
open Polynomial
namespace EHP
def deformationQuotient (p : ℂ[X]) : ℂ[X] := p ^ 2 / p.derivative
def deformationRemainder (p : ℂ[X]) : ℂ[X] := p ^ 2 % p.derivative
theorem deformation_division (p : ℂ[X]) :
    p ^ 2 = p.derivative * deformationQuotient p + deformationRemainder p := by
  exact (EuclideanDomain.div_add_mod (p ^ 2) p.derivative).symm
theorem deformationRemainder_natDegree_lt (p : ℂ[X]) (hn : 2 ≤ p.natDegree) :
    (deformationRemainder p).natDegree < p.natDegree - 1 := by
  have hd : p.derivative.natDegree ≠ 0 := by rw [natDegree_derivative]; omega
  simpa [deformationRemainder, natDegree_derivative] using natDegree_mod_lt (p ^ 2) hd
theorem deformationRemainder_eval_critical (p : ℂ[X]) (ζ : ℂ)
    (hζ : IsCriticalPoint p ζ) :
    (deformationRemainder p).eval ζ = (p.eval ζ) ^ 2 := by
  change p.derivative.eval ζ = 0 at hζ
  have h := congrArg (fun q : ℂ[X] => q.eval ζ) (deformation_division p)
  simpa [hζ] using h.symm
theorem deformation_step_spec (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree) (t : ℂ) :
    (p + C t * deformationRemainder p).Monic ∧
      (p + C t * deformationRemainder p).natDegree = p.natDegree ∧
      (p + C t * deformationRemainder p).coeff (p.natDegree - 1) =
        p.coeff (p.natDegree - 1) := by
  have hd : (C t * deformationRemainder p).natDegree < p.natDegree - 1 :=
    (natDegree_C_mul_le t _).trans_lt (deformationRemainder_natDegree_lt p hn)
  have hd' : (C t * deformationRemainder p).natDegree < p.natDegree := by omega
  refine ⟨hp.add_of_left (degree_lt_degree hd'),
    natDegree_add_eq_left_of_natDegree_lt hd', ?_⟩
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt hd, add_zero]
theorem deformation_step_centered (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hc : IsCentered p) (t : ℂ) : IsCentered (p + C t * deformationRemainder p) := by
  obtain ⟨_, hd, hcoeff⟩ := deformation_step_spec p hp hn t
  unfold IsCentered
  rw [hd, hcoeff]
  exact hc
end EHP
