import Mathlib

theorem Conjectures.Goldbach.BsdClosureRadcomJetSlotProdMul : (by classical exact ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R] (deg : ι → ℕ) (aux : ℕ) (A B : (i : ι) → Matrix (Fin (deg i)) (Fin (deg i)) R), (Matrix.of (fun x y : Fin aux × ((i : ι) → Fin (deg i)) => if x.1 = y.1 then ∏ i, (A i * B i) (x.2 i) (y.2 i) else 0) : Matrix (Fin aux × ((i : ι) → Fin (deg i))) (Fin aux × ((i : ι) → Fin (deg i))) R) = (Matrix.of (fun x y : Fin aux × ((i : ι) → Fin (deg i)) => if x.1 = y.1 then ∏ i, A i (x.2 i) (y.2 i) else 0) : Matrix (Fin aux × ((i : ι) → Fin (deg i))) (Fin aux × ((i : ι) → Fin (deg i))) R) * (Matrix.of (fun x y : Fin aux × ((i : ι) → Fin (deg i)) => if x.1 = y.1 then ∏ i, B i (x.2 i) (y.2 i) else 0) : Matrix (Fin aux × ((i : ι) → Fin (deg i))) (Fin aux × ((i : ι) → Fin (deg i))) R)) := by
  classical
  intro ι _ _ R _ deg aux A B
  ext x y
  rw [Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
  · by_cases h : x.1 = y.1
    · simpa only [h, Matrix.of_apply, ite_true, Matrix.mul_apply, Finset.prod_mul_distrib] using
        (Fintype.prod_sum (fun (i : ι) (j : Fin (deg i)) =>
          A i (x.2 i) j * B i j (y.2 i)))
    · simp [h]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp
