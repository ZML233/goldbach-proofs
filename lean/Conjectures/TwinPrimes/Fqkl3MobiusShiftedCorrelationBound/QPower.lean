import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.BorelDwork
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Adapted for prime-power fields from PrimeGap186Kloosterman2Correlation
   (BirchUpper), based on gfhdhytghd's
   FriedlanderIwaniec1985Tau3Ap58over115 at f4c721348ad9eaa771f94ca31ca511989fca50c4.
   The underlying Dwork theory is from yanshaokai's verified Kl3 formalization
   at 63445203fd0c05cb0e0198d20674c852ec5d0b94. Portions derive from
   Google DeepMind formal-papers, Apache-2.0.
   https://github.com/google-deepmind/formal-papers/tree/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound
   https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/LICENSE
-/
open Dwork
noncomputable section
namespace Kl3Mill.Moments

private lemma norm_le_weight {z : ℂ} {P : ℝ} (hP : 0 < P)
    (hpow : ∀ k : ℕ, 1 ≤ k → ‖z‖ ^ (2*k) ≤ P ^ (5*k + 1)) :
    ‖z‖ ≤ P ^ (5/2 : ℝ) := by
  by_contra! hgt
  let u := ‖z‖ / P ^ (5/2 : ℝ)
  have hδ : 0 < u-1 := sub_pos.mpr ((one_lt_div (Real.rpow_pos_of_pos hP _)).mpr hgt)
  obtain ⟨k,hk⟩ := exists_nat_gt (P / (u - 1))
  have hBk : (P ^ (5/2 : ℝ)) ^ (2 * (k+1)) = P ^ (5 * (k+1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hP.le, ← Real.rpow_natCast P]
    congr 1
    push_cast
    ring
  have huk : u ^ (2 * (k+1)) ≤ P := by
    unfold u
    rw [div_pow, hBk, div_le_iff₀ (pow_pos hP _), ← pow_succ']
    exact hpow (k+1) (Nat.succ_pos k)
  have hbern : 1 + ((2 * (k+1) : ℕ) : ℝ) * (u-1) ≤ u ^ (2 * (k+1)) := by
    simpa only [add_sub_cancel] using
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ u-1) (2 * (k+1))
  have hkq : P < (k : ℝ) * (u-1) := (div_lt_iff₀ hδ).mp hk
  push_cast at hbern
  nlinarith



/-- Extract the first power sum from all even-moment estimates.
    The constants and polynomial degrees may vary with the moment. -/
theorem first_sum {n : ℕ} (α : Fin n → ℂ) {q : ℝ} (hq : 0 < q)
    (hmom : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ m : ℕ, 1 ≤ m →
      ‖∑ j, α j ^ m‖ ^ (2*k) ≤ C * ((m + 1 : ℝ) ^ e) * (q ^ (5*k+1)) ^ m) :
    ‖∑ j, α j‖ ≤ (n : ℝ) * q ^ (5/2 : ℝ) := by
  have hle : ∀ j : Fin n, ‖α j‖ ≤ q ^ (5/2 : ℝ) := by
    intro j
    apply norm_le_weight hq
    intro k hk
    obtain ⟨C, hC, e, hM⟩ := hmom k hk
    let β : (Fin (2*k) → Fin n) → ℂ := fun f => ∏ i, α (f i)
    have hβ : ∀ m : ℕ, 1 ≤ m → ‖∑ f, β f ^ m‖ ≤ C * ((m + 1 : ℝ) ^ e) * (q ^ (5*k+1)) ^ m := by
      intro m hm
      have heq : (∑ f, β f ^ m) = (∑ i, α i ^ m) ^ (2*k) := by
        simp only [β, ← Finset.prod_pow]
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (Fintype.prod_sum (fun (_ : Fin (2*k)) (i : Fin n) => α i ^ m)).symm
      rw [heq, norm_pow]
      exact hM m hm
    have hh := norm_le_of_sum_pow_le β (pow_pos hq (5*k+1)) hC e hβ (fun _ => j)
    simpa only [β, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow] using hh
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hle i).trans_eq (by simp))

end Kl3Mill.Moments
end
