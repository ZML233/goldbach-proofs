import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

/- BSD closure, Goldbach. Statement from OpenAI math family 386,
   OAI/NumberTheory/RankCircuits/Place/Trace.lean, revision
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/

namespace UltraMatrix

theorem det_columns {R ι : Type*} [SeminormedCommRing R] [NormMulClass R] [NormOneClass R] [IsUltrametricDist R]
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (c : ι → ℝ)
    (hc : ∀ j, 0 ≤ c j) (h : ∀ i j, ‖A i j‖ ≤ c j) :
    ‖A.det‖ ≤ ∏ j, c j := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (Finset.prod_nonneg (fun j _ => hc j))
  intro σ _
  rw [norm_units_zsmul, norm_prod]
  exact Finset.prod_le_prod₀
    (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)

end UltraMatrix


theorem Conjectures.Goldbach.BsdClosurePlacePadtraceDetLe : (by classical exact ∀ {p : Nat.Primes} {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ), (∀ i j, ‖(M i j : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) → ‖(M.det : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) := by
  intro p ι _ _ M h
  let f := Rat.castHom (Conjectures.Bsd.SeedPlace.Cp p)
  have he : ∀ i j, ‖f.mapMatrix M i j‖ ≤ (1:ℝ) := h
  have h' := UltraMatrix.det_columns (f.mapMatrix M) (fun _ => 1) (fun _ => zero_le_one) he
  rw [← RingHom.map_det, Finset.prod_const_one] at h'
  exact h'
