import Conjectures.Goldbach.DswStepRoughFourthMoment.ExactCoprimeSelector
import Mathlib.Algebra.BigOperators.Fin
import Conjectures.Goldbach.DswStepRoughFourthMoment.TrueWeightedExtraction

section
-- TrueRowEuler
open Finset Polynomial UniqueFactorizationMonoid Score5Weighted
namespace Score5Weights
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]
def g (B:ℕ) (z z':ℂ) (p:K[X]) := (Score5CutEuler.geomP B p.natDegree).eval z * (1-z'^p.natDegree)

theorem g_bound (B:ℕ) (z z':ℂ) (p:K[X]) (hz:‖z‖=1) (hz':‖z'‖=1) :
    ‖g B z z' p‖ ≤ 2*(B/p.natDegree+1:ℕ) := by
  have hf := Score5Filter.truncated_prime_bound z z' hz hz' p.natDegree (B/p.natDegree)
  simpa only [g,Score5CutEuler.geomP,Polynomial.eval_finsetSum,Polynomial.eval_pow,
    Polynomial.eval_X,←pow_mul,Nat.mul_comm p.natDegree,mul_comm] using hf

theorem prod_support (A:Fin 4→K[X]) (h:∀i,A i≠0) :
    supp (∏i,A i)=univ.biUnion (fun i=>supp (A i)) := by
  ext p
  simp only [supp,Fin.prod_univ_four,Multiset.mem_toFinset,mem_biUnion,mem_univ,true_and]
  rw [normalizedFactors_mul (mul_ne_zero (mul_ne_zero (h 0) (h 1)) (h 2)) (h 3),
      normalizedFactors_mul (mul_ne_zero (h 0) (h 1)) (h 2),normalizedFactors_mul (h 0) (h 1)]
  simp only [Multiset.mem_add]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto



theorem factor_actual (A:Fin 4→K[X]) (h:∀i,A i≠0)
    (hc:∀i j:Fin 4,i≠j→IsCoprime (A i) (A j)) (B:ℕ) (z z':ℂ) :
    (cutP (∏i,A i) B).eval z * (signedP (∏i,A i)).eval z' =
       ∏ i, ∏ p∈supp (A i),g B z z' p := by
  have hh:Set.PairwiseDisjoint (↑(univ:Finset (Fin 4))) (fun i=>supp (A i)) :=
    fun i _ j _ hi => (Score5Markers.poly_disjoint_iff _ _ (h i) (h j)).mpr (hc i j hi)
  unfold cutP signedP g
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_X]
  rw [←Finset.prod_mul_distrib,prod_support A h, Finset.prod_biUnion hh]
end
end Score5Weights
end
