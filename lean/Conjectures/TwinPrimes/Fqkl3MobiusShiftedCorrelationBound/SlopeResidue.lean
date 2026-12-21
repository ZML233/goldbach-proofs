import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeAlgebra
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.SixEisenstein

/- Rank-six residue irreducibility, adapting the approved SixEisenstein
proof in PrimeGap186Kloosterman2Correlation (FriedlanderIwaniec1985Tau3Ap58over115,
source f4c721348ad9eaa771f94ca31ca511989fca50c4, Apache-2.0).
The sixth-root argument uses Google DeepMind formal-papers DifferentialIrred
(Apache-2.0). The approved sixth-root obstruction is reused without changing its statement. -/
noncomputable section
namespace Kl3Mill
open scoped Matrix

abbrev SlopeCoeff (k : Type*) [Field k] := Dwork.Birch.Six.Coeff k
abbrev slopeCoord (k : Type*) [Field k] : SlopeCoeff k := Dwork.Birch.Six.coord k

lemma slopeCoord_ne_zero {k : Type*} [Field k] : slopeCoord k ≠ 0 :=
  Dwork.Birch.Six.coord_ne_zero

section Residue
variable {k : Type*} [Field k]

lemma no_common_gen (n : ℕ)
    (hc : ((2*n+1 : ℕ) : k)^2 * (((2*n+1 : ℕ) : k) + 2*((2*n : ℕ) : k)) ≠ 0) :
    ∀ W : Submodule (SlopeCoeff k) (Fin 6 → SlopeCoeff k), W ≠ ⊥ → W ≠ ⊤ →
      (∀ w ∈ W, first ((2*n+1 : ℕ) : SlopeCoeff k) ((2*n : ℕ) : SlopeCoeff k)
        (slopeCoord k^(2*n+1)) (slopeCoord k^(2*n)) 0 *ᵥ w ∈ W) →
      (∀ w ∈ W, second ((2*n+1 : ℕ) : SlopeCoeff k) ((2*n : ℕ) : SlopeCoeff k)
        (slopeCoord k^(2*n+1)) (slopeCoord k^(2*n)) 0 *ᵥ w ∈ W) → False := by
  let r := ((2*n+1 : ℕ) : SlopeCoeff k)
  let s := ((2*n : ℕ) : SlopeCoeff k)
  let t := slopeCoord k
  have hc' : r^2*(r+2*s) ≠ 0 := by
    change ((2*n+1 : ℕ) : SlopeCoeff k)^2 *
      (((2*n+1 : ℕ) : SlopeCoeff k) + 2*((2*n : ℕ) : SlopeCoeff k)) ≠ 0
    simpa only [map_mul, map_pow, map_add, map_natCast, map_ofNat, map_zero]
      using (algebraMap k (SlopeCoeff k)).injective.ne hc
  intro W hb ht hm hn
  apply Dwork.Birch.Six.sixth_obstruction (k := k)
    ((r^2*(r+2*s)*t^(3*n+1))⁻¹ •
      (first r s (t^(2*n+1)) (t^(2*n)) 0 * second r s (t^(2*n+1)) (t^(2*n)) 0))
    (coordinate r s t slopeCoord_ne_zero hc' n) W hb ht
  intro w hw
  rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
  exact W.smul_mem _ (hm _ (hn _ hw))

end Residue

end Kl3Mill
