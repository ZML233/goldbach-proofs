import Mathlib
import Conjectures.Bsd.ClosureSeedPlace

private theorem dualNormCross : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (y : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K) → K), (Matrix.of fun i j => Algebra.traceForm ℚ K (NumberField.integralBasis K i) (y j)).det = NumberField.discr K * ((NumberField.integralBasis K).toMatrix y).det) := by
  intro K _ _ y
  rw [NumberField.coe_discr, Algebra.discr_def, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← (NumberField.integralBasis K).sum_repr (y j)]
  simp only [map_sum, map_smul, smul_eq_mul, Algebra.traceMatrix_apply,
    Module.Basis.toMatrix_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem Conjectures.Goldbach.BsdClosurePlacePadtraceDualNorm : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] {p : Nat.Primes} {y : K}, (∀ x : NumberField.RingOfIntegers K, ‖(Algebra.trace ℚ K (x * y) : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) → ‖(NumberField.discr K : Conjectures.Bsd.SeedPlace.Cp p)‖ * ‖(Algebra.norm ℚ y : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1) := by
  intro K _ _ p y hy
  let b := NumberField.integralBasis K
  let z := fun j => y * b j
  have hz : b.toMatrix z = Algebra.leftMulMatrix b y := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, Algebra.leftMulMatrix_apply,
      LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul, z]
    rfl
  let M := Matrix.of fun i j => Algebra.traceForm ℚ K (b i) (z j)
  have hM : M.det = (NumberField.discr K : ℚ) * Algebra.norm ℚ y := by
    rw [Algebra.norm_eq_matrix_det b, ← hz]
    exact dualNormCross z
  have he : ∀ i j, ‖(M i j : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1 := by
    intro i j
    dsimp only [M, Matrix.of_apply, z, b]
    rw [Algebra.traceForm_apply, mul_comm y, ← mul_assoc, NumberField.integralBasis_apply,
      NumberField.integralBasis_apply, ← map_mul]
    exact hy _
  have hd : ‖(M.det : Conjectures.Bsd.SeedPlace.Cp p)‖ ≤ 1 := by
    rw [Matrix.det_apply', Rat.cast_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
    rw [Rat.cast_mul, Rat.cast_intCast, Rat.cast_prod, norm_mul, norm_prod]
    refine le_trans (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one _ _)) ?_
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => he _ i)
  rw [hM, Rat.cast_mul, Rat.cast_intCast, norm_mul] at hd
  exact hd
