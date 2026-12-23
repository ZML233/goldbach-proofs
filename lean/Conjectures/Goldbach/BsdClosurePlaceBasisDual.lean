import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNormLeOne

theorem Conjectures.Goldbach.BsdClosurePlaceBasisDual : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} (i : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)), ∀ x : NumberField.RingOfIntegers K, ‖(Algebra.trace ℚ K ((x : K) * (NumberField.integralBasis K).traceDual i) : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) := by
  classical
  intro K _ _ p i x
  have h1 := ((NumberField.integralBasis K).traceDual).traceDual_repr_apply (x : K) i
  rw [Module.Basis.traceDual_traceDual, Algebra.traceForm_apply] at h1
  have h2 : Algebra.trace ℚ K ((x : K) * (NumberField.integralBasis K).traceDual i) =
      (((NumberField.RingOfIntegers.basis K).repr x i : ℤ) : ℚ) := by
    rw [← h1]
    change (NumberField.integralBasis K).repr (algebraMap (NumberField.RingOfIntegers K) K x) i = _
    simp [NumberField.integralBasis_repr_apply]
  rw [h2, Rat.cast_intCast]
  exact Conjectures.Bsd.ClosurePlaceCpNormLeOne p _
