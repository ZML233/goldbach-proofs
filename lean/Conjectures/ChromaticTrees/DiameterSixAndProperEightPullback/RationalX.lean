module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

section

public section

namespace DiameterSix

abbrev RationalField := FractionRing (Polynomial ℚ)

noncomputable abbrev rationalX : RationalField :=
  algebraMap (Polynomial ℚ) (RationalField) Polynomial.X

theorem algebraMap_rationalX :
    algebraMap (Polynomial ℚ) (RationalField) Polynomial.X = rationalX := rfl

theorem rationalX_ne_zero : rationalX ≠ 0 := by
  simpa only [rationalX, map_zero] using
    (IsFractionRing.injective (Polynomial ℚ) RationalField).ne Polynomial.X_ne_zero

end DiameterSix
end
end
