import Mathlib

theorem Conjectures.Goldbach.BsdClosurePlacePadtraceCross : (by classical exact ∀ {K : Type*} [Field K] [NumberField K] (y : Module.Free.ChooseBasisIndex ℤ (NumberField.RingOfIntegers K) → K), (Matrix.of fun i j => Algebra.traceForm ℚ K (NumberField.integralBasis K i) (y j)).det = NumberField.discr K * ((NumberField.integralBasis K).toMatrix y).det) := by
  intro K _ _ y
  rw [NumberField.coe_discr, Algebra.discr_def, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← (NumberField.integralBasis K).sum_repr (y j)]
  simp only [map_sum, map_smul, smul_eq_mul, Algebra.traceMatrix_apply,
    Module.Basis.toMatrix_apply]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
