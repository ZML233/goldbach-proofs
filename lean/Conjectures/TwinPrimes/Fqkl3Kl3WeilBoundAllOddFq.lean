import Mathlib
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- The expansion below is adapted from the verified Goldbach module
   Deligne1977HyperKloostermanKl3PrimeBound, private theorem hyper_kloosterman_three.
   Dwork's bound comes from Google DeepMind formal-papers, Apache-2.0,
   adapted in the same module's DeligneProof dependency. -/
open Finset

private theorem fqkl3_expand {R : Type*} [Field R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (a : Rˣ) :
    AddChar.hyperKloostermanSum ψ 3 a =
      ∑ x : Rˣ, ∑ y : Rˣ, ψ ((x : R) + (y : R) + (a : R) * ((x : R) * (y : R))⁻¹) := by
  classical
  rw [AddChar.hyperKloostermanSum_succ ψ 2 a]
  simp_rw [AddChar.hyperKloostermanSum_succ ψ 1, AddChar.hyperKloostermanSum_one, sum_mul]
  refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
  rw [← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
  congr 1
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
  ring



theorem Conjectures.TwinPrimes.Fqkl3Kl3WeilBoundAllOddFq : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ) (c : F),
    Odd (Fintype.card F) → ψ ≠ 1 → c ≠ 0 →
    ‖∑ u : Fˣ, ∑ v : Fˣ, ψ ((u : F) + (v : F) + c / ((u : F) * (v : F)))‖ ≤
      3 * (Fintype.card F : ℝ)) := by
  classical
  intro F _ _ ψ c _ hψ hc
  have h := Dwork.deligne_hyperKloosterman_bound_proof (n := 3) hψ (by decide)
    (Units.mk0 c hc)
  rw [fqkl3_expand] at h
  simpa only [div_eq_mul_inv, Units.val_mk0] using h.trans_eq
    (show (↑(3 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (((↑(3 : ℕ) : ℝ) - 1) / 2) =
      3 * (Fintype.card F : ℝ) by norm_num)
