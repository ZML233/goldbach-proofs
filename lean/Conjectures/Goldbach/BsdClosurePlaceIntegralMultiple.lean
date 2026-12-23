import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

theorem Conjectures.Goldbach.BsdClosurePlaceIntegralMultiple : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (x : K), ∃ n : ℤ, n ≠ 0 ∧ IsIntegral ℤ ((n : K) * x)) := by
  classical
  intro K _ _ x
  have hxq : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
  have hxz : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 hxq
  obtain ⟨n, hn, hInt⟩ := hxz.exists_integral_multiple
  refine ⟨n, hn, ?_⟩
  simpa [zsmul_eq_mul] using hInt
