import Mathlib
import Conjectures.Bsd.ClosureSeedPlace
import Conjectures.Bsd.ClosurePlaceCpNormLeOne

theorem Conjectures.Goldbach.BsdClosurePlacePadtraceCoordIntLe : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} (x : NumberField.RingOfIntegers K) (i : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K)), ‖(((NumberField.integralBasis K).repr (algebraMap (NumberField.RingOfIntegers K) K x) i : ℚ) : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) := by
  classical
  intro K _ _ p x i
  have hz : ((NumberField.integralBasis K).repr (algebraMap (NumberField.RingOfIntegers K) K x) i : ℚ) =
      (((NumberField.RingOfIntegers.basis K).repr x i : ℤ) : ℚ) := by
    simp [NumberField.integralBasis_repr_apply]
  rw [hz, Rat.cast_intCast]
  exact Conjectures.Bsd.ClosurePlaceCpNormLeOne p _
