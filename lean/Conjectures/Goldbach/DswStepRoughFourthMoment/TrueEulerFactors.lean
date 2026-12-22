import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Inverse
import Conjectures.Goldbach.DswStepRoughFourthMoment.SmoothEuler

section
-- TrueEulerFactors
open Polynomial Finset
namespace Score5Euler
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
open scoped Classical

def G (S : Finset (Polynomial K)) : PowerSeries ℂ :=
   PowerSeries.mk (fun k => ((supportSet S k).card : ℂ))

theorem base_series : G (∅ : Finset (Polynomial K)) = 1 := by
  apply PowerSeries.ext
  intro k
  simp only [G,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  by_cases h : k=0
  · subst k
    have he : supportSet (∅ : Finset (Polynomial K)) 0 = {1} := by
      ext A
      simp only [supportSet,mem_filter,mem_singleton,Mi.miff,notMem_empty]
      constructor
      · intro h; exact eq_one_of_monic_natDegree_zero h.1.1 h.1.2
      · rintro rfl
        refine ⟨⟨monic_one,natDegree_one⟩,?_⟩
        intro P hP hi hd
        exact hi.not_isUnit (isUnit_of_dvd_one hd)
    simp [he]
  · have he : supportSet (∅ : Finset (Polynomial K)) k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A ha
      obtain ⟨hm,hs⟩ := mem_filter.mp ha
      obtain ⟨hm,hd⟩ := Mi.miff.mp hm
      obtain ⟨P,hP,hi,hPA⟩ := Polynomial.exists_monic_irreducible_factor A
        (Polynomial.not_isUnit_of_natDegree_pos A (by omega))
      simpa using hs P hP hi hPA
    simp [he,h]

theorem step_series (S : Finset (Polynomial K)) (P : Polynomial K) (hp : P.Monic)
    (hir : Irreducible P) (hn : P∉S) :
    G (insert P S) * (1-(PowerSeries.X : PowerSeries ℂ)^P.natDegree) = G S := by
  rw [mul_sub,mul_one]
  apply PowerSeries.ext
  intro k
  simp only [map_sub,PowerSeries.coeff_mul_X_pow',G,PowerSeries.coeff_mk]
  have he := congrArg (Nat.cast : ℕ → ℂ) (euler_step S P hp hir hn k)
  split_ifs at he ⊢ <;> push_cast at he <;> linear_combination he

theorem true_euler_inverse (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    G S * (∏ P ∈ S, (1-(PowerSeries.X : PowerSeries ℂ)^P.natDegree)) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp [base_series]
  | @insert p s hps ih =>
    have hp := hS p (Finset.mem_insert_self ..)
    have hs : ∀ P ∈ s, P.Monic ∧ Irreducible P := fun P h => hS P (mem_insert_of_mem h)
    rw [prod_insert hps, ← mul_assoc, step_series s p hp.1 hp.2 hps, ih hs]

end
end Score5Euler
end
