module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeSeries
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Basic

section

public section

namespace DiameterSix.Slope
open Classical Polynomial
open scoped BigOperators Polynomial
noncomputable section

private theorem map_twoProducts {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (a d : ℕ) (p : Multiset ℕ) (w : Multiset Wing) (x z t η : R) :
    φ (twoProducts a d p w x z t η) = twoProducts a d p w (φ x) (φ z) (φ t) (φ η) := by
  simp only [twoProducts,product,branch,map_mul,map_pow,map_multiset_prod,Multiset.map_map,
    map_one,map_sub,Function.comp_def]

abbrev JetField (K : Type*) [Field K] := FractionRing (Series K)


theorem normalized_eq_of_measurements {K : Type*} [Field K] {d : ℕ} {p q : Multiset ℕ} {w v : Multiset Wing}
    (total : totalPool p w = totalPool q v)
    (obs : ∀ x z t : JetField K, x ≠ 0 → t ≠ 0 → 1-t ≠ 0 →
      twoProducts 0 d p w x z t (z/x) = twoProducts 0 d q v x z t (z/x))
    (z x : K) (hx : x ≠ 0) (hz : ∀ j, z^(j+1) ≠ 1) :
    normalized z x d p w = normalized z x d q v := by
  let φ := algebraMap (Series K) (JetField K)
  have inj := IsFractionRing.injective (Series K) (JetField K)
  have ux : variableX x ≠ 0 := by
    intro h
    have h0 := congrArg (PowerSeries.constantCoeff (R := K[X])) h
    simp [variableX,pert,const,PC,hx] at h0
  have hT : (T : Series K) ≠ 0 := PowerSeries.X_ne_zero (R := K[X])
  have h1 : (1 - T : Series K) ≠ 0 := by
    intro h
    simpa using congrArg (PowerSeries.constantCoeff (R := K[X])) h
  have nonzero (a : Series K) (ha : a ≠ 0) : φ a ≠ 0 := by
    exact fun h => ha (inj (h.trans (map_zero φ).symm))
  have eqη : φ (variableEta z x) = φ (const z) / φ (variableX x) := by
    apply (eq_div_iff (nonzero _ ux)).mpr
    rw [←map_mul,eta_times_x _ _ hx]
  have o := obs (φ (variableX x)) (φ (const z)) (φ T) (nonzero _ ux) (nonzero _ hT)
    (by simpa only [map_sub,map_one] using nonzero _ h1)
  rw [← eqη,← map_twoProducts,← map_twoProducts] at o
  have eq := inj o
  rw [twoProducts_normalized z x d p w hz,twoProducts_normalized z x d q v hz,total] at eq
  exact mul_left_cancel₀ (denominator_ne z _ hz) eq

end
end DiameterSix.Slope
end
end

section

public section

namespace DiameterSix.Slope

noncomputable abbrev rootPolynomial (k : ℕ) : Polynomial ℚ :=
  Polynomial.X ^ k - Polynomial.C 1

end DiameterSix.Slope
end
end
