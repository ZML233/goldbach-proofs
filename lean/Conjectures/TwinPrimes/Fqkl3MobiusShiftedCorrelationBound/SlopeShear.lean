import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.SlopeAlgebra

/- Algebraic similarity and square identities. Adapted from approved
PrimeGap186Kloosterman2Correlation.SixDisk, based on
FriedlanderIwaniec1985Tau3Ap58over115 (Apache-2.0). -/
noncomputable section
namespace Kl3Mill
open Matrix
open scoped Matrix

section Algebraic
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

lemma shear_gen (r s : ℕ) {u z : K} (hu : u ≠ 0) (hz : z ≠ 0)
    (a b : A) (i j : Fin 6) :
    (u • first (r:A) (s:A) a b (algebraMap K A z)) i j =
      (diagWt u z i / diagWt u z j) •
        conn (r:A) (s:A) (-(u^2) • a) ((u^2*z^3) • b) i j := by
  apply smul_right_injective A (diagWt_ne_zero hu hz j)
  dsimp only
  rw [smul_smul, mul_comm (diagWt u z j), div_mul_cancel₀ _ (diagWt_ne_zero hu hz j),
    Matrix.smul_apply]
  simp only [Algebra.smul_def, map_diagWt, map_neg, map_pow, map_mul]
  exact shear (r:A) (s:A) (algebraMap K A u) a b (algebraMap K A z) i j

lemma square_gen (r s : ℕ) {u z : K} (hu : u ≠ 0) (hz : z ≠ 0) (a b : A) :
    let H := u • first (r:A) (s:A) a b (algebraMap K A z)
    (u * (u*z))⁻¹ • (H*H + ((r:A)^2 * (-(u^2) • a)) •
      (1 : Matrix (Fin 6) (Fin 6) A)) =
      second (r:A) (s:A) a b (algebraMap K A z) := by
  let M := first (r:A) (s:A) a b (algebraMap K A z)
  have hx : ((r:A)^2 * (-(u^2) • a)) • (1 : Matrix (Fin 6) (Fin 6) A) =
      -(u^2 • (((r:A)^2*a) • (1 : Matrix (Fin 6) (Fin 6) A))) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply]
    simp only [smul_eq_mul, Algebra.smul_def, map_neg, map_pow]
    ring
  have hs : (algebraMap K A z) • second (r:A) (s:A) a b (algebraMap K A z) =
      z • second (r:A) (s:A) a b (algebraMap K A z) := by
    ext i j
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Algebra.smul_def]
  change (u * (u*z))⁻¹ • ((u • M) * (u • M) + _) = _
  rw [hx, smul_mul_smul_comm, ← sq u, ← sub_eq_add_neg, ← smul_sub]
  unfold M
  rw [square, hs, smul_smul (u^2), sq u, mul_assoc, inv_smul_smul₀
    (mul_ne_zero hu (mul_ne_zero hu hz))]

end Algebraic

end Kl3Mill
