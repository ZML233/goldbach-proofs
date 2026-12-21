import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillRotate
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.TensorDiffPurity

/- Constant changes of coordinates on differential modules. Based on
   isDiffSemisimple_of_linearEquiv in TensorDiffPurity, from Google
   DeepMind formal-papers, Apache-2.0. -/
open Dwork
open scoped Matrix
noncomputable section
namespace Kl3Mill.Cut
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private def equiv (A B : M6 L) (ha : A * B = 1) (hb : B * A = 1) :
    (Fin 6 → L) ≃ₗ[L] (Fin 6 → L) where
  toLinearMap := Matrix.toLin' A
  invFun := B.mulVec
  left_inv v := by
    change B *ᵥ (A *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hb, Matrix.one_mulVec]
  right_inv v := by
    change A *ᵥ (B *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, ha, Matrix.one_mulVec]

lemma rotate_ss (D : Derivation K L L) {U V : M6 K}
    (hu : U * V = 1) (hv : V * U = 1) {G : M6 L}
    (hs : IsDiffSemisimple (DiffMod.ofMatrix D (-G))) :
    IsDiffSemisimple (DiffMod.ofMatrix D (-(rotate U V G))) := by
  let A := U.map (algebraMap K L)
  let B := V.map (algebraMap K L)
  have ha : A * B = 1 := by
    unfold A B
    rw [← Matrix.map_mul,
      hu, Matrix.map_one _ (map_zero _) (map_one _)]
  have hb : B * A = 1 := by
    unfold A B
    rw [← Matrix.map_mul,
      hv, Matrix.map_one _ (map_zero _) (map_one _)]
  refine isDiffSemisimple_of_linearEquiv (equiv A B ha hb) ?_ hs
  intro v
  have hd : A *ᵥ (fun i => D (v i)) = fun i => D ((A *ᵥ v) i) := by
    funext i
    simp only [A, Matrix.mulVec, dotProduct, map_sum, Matrix.map_apply, D.leibniz,
      D.map_algebraMap, mul_zero, add_zero, smul_eq_mul]
  change A *ᵥ ((fun i => D (v i)) - (-G) *ᵥ v) =
    (fun i => D ((A *ᵥ v) i)) - (-(A * G * B)) *ᵥ (A *ᵥ v)
  rw [Matrix.mulVec_sub, hd, Matrix.neg_mulVec, Matrix.neg_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_assoc _ B A, hb, mul_one]

end Kl3Mill.Cut
end
