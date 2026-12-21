module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeRootCount
public import Conjectures.ChromaticTrees.DiameterSixAndProperEightPullback.Reconstruction.SlopeScalars

section

public section

namespace DiameterSix.Slope
open Polynomial
open scoped Polynomial
noncomputable section


theorem primitiveRoot_of_splits {F : Type*} [Field F] [Algebra ℚ F] {k : ℕ} (hk : 0 < k)
    (hs : ((rootPolynomial k).map (algebraMap ℚ F)).Splits) :
    ∃ z : F, IsPrimitiveRoot z k := by
  classical
  letI : NeZero k := ⟨hk.ne'⟩
  let f := rootPolynomial k
  have nz : f.map (algebraMap ℚ F) ≠ 0 :=
    (Polynomial.map_injective _ (algebraMap ℚ F).injective).ne (rootPolynomial_ne_zero hk) |>.trans_eq (Polynomial.map_zero _)
  have e : f.rootSet F ≃ {x // x ∈ nthRoots k (1 : F)} :=
    Equiv.subtypeEquivRight fun x => by
      rw [mem_rootSet', and_iff_right nz, mem_nthRoots hk]
      simp [f, rootPolynomial, sub_eq_zero]
  apply card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp
  calc
    Nat.card (rootsOfUnity k F) = Nat.card (f.rootSet F) :=
      Nat.card_congr ((rootsOfUnityEquivNthRoots F k).trans e.symm)
    _ = k := root_count hk hs

end
end DiameterSix.Slope
end
end

section

public section

namespace DiameterSix.Slope
open Polynomial
open scoped Polynomial
noncomputable section


theorem primitiveRoot_exists {k : ℕ} (hk : 0 < k) : ∃ z : PoleScalars k, IsPrimitiveRoot z k :=
  primitiveRoot_of_splits hk (poleScalars_splits k)

end
end DiameterSix.Slope
end
end
