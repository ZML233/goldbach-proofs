import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Basic.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

namespace UltrametricInteger

/-- The integral closure of the integers lands in every nonarchimedean unit ball. -/
theorem bounded {F : Type*} [NormedField F] [IsUltrametricDist F]
    {z : F} (hz : IsIntegral ℤ z) : ‖z‖ ≤ 1 := by
  let v : Valuation F NNReal := NormedField.toValued.v
  let O := v.valuationSubring
  have hi : IsIntegral O z := hz.tower_top
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  have hm : z ∈ v.valuationSubring := hy ▸ y.property
  exact NNReal.coe_le_coe.mpr ((v.mem_valuationSubring_iff z).mp hm)

theorem image {K F : Type*} [Field K] [NormedField F] [IsUltrametricDist F]
    (v : K →+* F) {x : K} (hx : IsIntegral ℤ x) : ‖v x‖ ≤ 1 :=
  bounded (hx.map v.toIntAlgHom)

end UltrametricInteger


theorem Conjectures.Goldbach.BsdClosurePlaceFinEmbNormLeOne : (by classical exact ∀ {K : Type*} [Field K] {p : Nat.Primes} (v : Conjectures.Bsd.SeedPlace.FinEmb K p) (x : NumberField.RingOfIntegers K), ‖v x‖ ≤ 1) := by
  intro K _ p v x
  exact UltrametricInteger.image v x.property
