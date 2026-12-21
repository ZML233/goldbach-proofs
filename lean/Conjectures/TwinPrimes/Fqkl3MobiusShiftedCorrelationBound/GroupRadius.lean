import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillRadius
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.FrobeniusDescent

/- A single disk on which to compose all d Frobenius steps. -/
open Dwork
noncomputable section
namespace Kl3Mill

lemma group_radius (p r d : ℕ) [Fact p.Prime] :
    ∃ R : PosReal, 1 < R.1 ∧ R.pow (p^d) = millB p r := by
  let B := millB p r
  have hB : 1 < B.1 := millB_gt p r
  have hpd : 0 < ((p^d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pow_pos (Fact.out : p.Prime).pos)
  refine ⟨⟨B.1 ^ (((p^d:ℕ):ℝ)⁻¹), Real.rpow_pos_of_pos B.2 _⟩,
    Real.one_lt_rpow hB (inv_pos.mpr hpd), Subtype.ext ?_⟩
  change (B.1 ^ (((p^d:ℕ):ℝ)⁻¹)) ^ (p^d) = B.1
  rw [← Real.rpow_natCast, ← Real.rpow_mul B.2.le, inv_mul_cancel₀ hpd.ne', Real.rpow_one]

namespace Group
variable {p : ℕ} [Fact p.Prime] {R S : PosReal} {d i : ℕ}

lemma hconn (hR : 1 < R.1) (hrad : R.pow (p^d) = S.pow p) (hi : i ≤ d) :
    (R.pow (p^i)).1 ≤ (S.pow p).1 := by
  rw [← hrad, PosReal.pow_val, PosReal.pow_val]
  exact pow_le_pow_right₀ hR.le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi)

lemma hstep (hR : 1 < R.1) (hrad : R.pow (p^d) = S.pow p) (hi : i < d) :
    (R.pow (p^i)).1 ≤ S.1 := by
  have h : (R.1 ^ (p^i)) ^ p ≤ S.1 ^ p := by
    rw [← pow_mul, ← pow_succ]
    exact hconn hR hrad hi
  exact le_of_pow_le_pow_left₀ (Fact.out : p.Prime).ne_zero S.2.le h

end Group
end Kl3Mill
end
