module

public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.RationalX
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Polynomial
import Mathlib.Algebra.Polynomial.Expand
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeScalars
import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeRoots

section

public section


namespace DiameterSix.Slope
open Polynomial
open scoped Polynomial
noncomputable section


abbrev PoleField (k : ℕ) := FractionRing (Polynomial (PoleScalars k))
def scalarInclusion (k : ℕ) : PoleScalars k →+* PoleField k :=
  (algebraMap (Polynomial (PoleScalars k)) (PoleField k)).comp C

instance (k : ℕ) : CharZero (PoleField k) :=
  ⟨fun a b h => Nat.cast_injective (R := PoleScalars k) ((scalarInclusion k).injective (by
    simpa only [map_natCast] using h))⟩

def expanded (k : ℕ) : ℚ[X] →+* PoleField k :=
  (algebraMap (Polynomial (PoleScalars k)) (PoleField k)).comp
    ((Polynomial.expand (PoleScalars k) k).toRingHom.comp (Polynomial.mapRingHom (algebraMap ℚ (PoleScalars k))))

theorem expanded_inj {k : ℕ} (hk : 0 < k) : Function.Injective (expanded k) :=
  (IsFractionRing.injective (Polynomial (PoleScalars k)) (PoleField k)).comp
    ((Polynomial.expand_injective hk).comp (Polynomial.map_injective _ (algebraMap ℚ (PoleScalars k)).injective))

def slopeEmbed {k : ℕ} (hk : 0 < k) : RationalField →+* PoleField k :=
  IsFractionRing.lift (expanded_inj hk)

private theorem slopeEmbed_X {k : ℕ} (hk : 0 < k) :
    slopeEmbed hk rationalX = (poleVariable : PoleField k)^k := by
  rw [← algebraMap_rationalX, slopeEmbed, IsFractionRing.lift_algebraMap]
  simp [expanded, Polynomial.expand_X, poleVariable]

def pole {k : ℕ} (hk : 0 < k) (a : ℕ) : PoleField k :=
  poleConstant (primitiveRoot_exists hk).choose / poleVariable ^ a

theorem resonant_iff {k : ℕ} (hk : 0 < k) (a m e : ℕ) :
    (pole hk a)^m * (slopeEmbed hk rationalX)^e = 1 ↔ k*e = a*m ∧ k ∣ m := by
  rw [slopeEmbed_X]
  exact slope_source_iff (primitiveRoot_exists hk).choose_spec a m e

theorem z_pow_ne_one {K : Type*} [Field K] (emb : RationalField →+* K) (j : ℕ) :
    (emb rationalX)^(j+1) ≠ 1 := by
  intro he
  have hp : (X : ℚ[X])^(j+1) = 1 := by
    apply IsFractionRing.injective ℚ[X] (RationalField)
    apply emb.injective
    simpa only [map_one, map_pow, algebraMap_rationalX] using he
  have := congrArg Polynomial.natDegree hp
  simp at this

end
end DiameterSix.Slope
end
end
