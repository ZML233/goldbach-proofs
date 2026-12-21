import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.MomentZeta

/- Adapted for prime-power fields from PrimeGap186Kloosterman2Correlation
   (BirchZeta), based on gfhdhytghd's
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

/-- Coefficient data for Borel–Dwork, given integral local factors to every order. -/
theorem zeta_data (A : ℕ → ℤ) (hpos : ∀ j, 0 ≤ A j)
    (C : ℝ) (hC : 1 ≤ C) (hM_le : ∀ j : ℕ, (A j : ℝ) ≤ C ^ j)
    (happrox : ∀ N : ℕ, ∃ G : PowerSeries ℤ, PowerSeries.constantCoeff G = 1 ∧
      ∀ k ∈ Finset.Icc 1 N,
        PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative G) =
          PowerSeries.coeff k (PowerSeries.mk (fun j => if j = 0 then 0 else A j) * G)) :
    ∃ (D : ℕ → ℤ) (F : PowerSeries ℚ), PowerSeries.constantCoeff F = 1 ∧
      PowerSeries.X * PowerSeries.derivative F =
        PowerSeries.mk (fun j => if j = 0 then 0 else (A j : ℚ)) * F ∧
      (∀ n, PowerSeries.coeff n F = (D n : ℚ)) ∧
      (∀ n, |(D n : ℝ)| ≤ C ^ n) ∧ (∀ m : ℕ, 1 ≤ m → (A m : ℝ) / m ≤ (D m : ℝ)) := by
  let F := PowerSeries.mk (expSeriesCoeff A)
  have h0 : PowerSeries.constantCoeff F = 1 := by simp [F]
  have hder : PowerSeries.X * PowerSeries.derivative F =
      PowerSeries.mk (fun j => if j = 0 then 0 else (A j : ℚ)) * F := by
    ext m
    cases m with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ r =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
      simp only [PowerSeries.coeff_mk, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero,
        F]
      rw [expSeriesCoeff_succ, mul_comm, ← Nat.cast_succ,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)),
        Fin.sum_univ_eq_sum_range
          (fun j => (A (j + 1) : ℚ) *
            expSeriesCoeff A (r - j)) (r + 1)]
      exact Finset.sum_congr rfl fun j _ => by congr 2; omega

  choose D hD using coeff_exp_int_of_euler_factors A F h0 hder happrox
  have hD0 : D 0 = 1 := by
    have h := hD 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0] at h
    exact_mod_cast h.symm
  have hnonneg : ∀ m : ℕ, (0 : ℝ) ≤ (D m : ℝ) := fun m => by
    have hq := coeff_nonneg_of_X_mul_derivative A F h0 hder (fun j _ => hpos j) m
    rw [hD] at hq
    exact_mod_cast hq
  have hbound : ∀ m : ℕ, (D m : ℝ) ≤ C ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp [hD0]
      | succ r =>
        have hrec_q : ((D (r + 1) : ℤ) : ℚ) =
            ((r + 1 : ℕ) : ℚ)⁻¹ *
              ∑ j : Fin (r + 1),
                (A (j.1 + 1) : ℚ) *
                  ((D (r - j.1) : ℤ) : ℚ) := by
          have h1 := hD (r + 1)
          unfold F at h1
          rw [PowerSeries.coeff_mk, expSeriesCoeff_succ] at h1
          rw [← h1]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          have h2 := hD (r - j.1)
          unfold F at h2
          rw [PowerSeries.coeff_mk] at h2
          rw [h2]
        have hrec : (D (r + 1) : ℝ) =
            ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (A (j.1 + 1) : ℝ) *
                  (D (r - j.1) : ℝ) := by
          simpa using congr_arg (Rat.cast (K := ℝ)) hrec_q
        rw [hrec]
        have hr_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r)
        calc
          ((r + 1 : ℕ) : ℝ)⁻¹ *
              ∑ j : Fin (r + 1),
                (A (j.1 + 1) : ℝ) *
                  (D (r - j.1) : ℝ)
            ≤ ((r + 1 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin (r + 1), C ^ (r + 1) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_)
                (inv_nonneg.mpr hr_pos.le)
              calc
                (A (j.1 + 1) : ℝ) *
                    (D (r - j.1) : ℝ)
                  ≤ C ^ (j.1 + 1) * C ^ (r - j.1) :=
                    mul_le_mul (hM_le (j.1 + 1)) (ih (r - j.1) (by omega)) (hnonneg _)
                      (pow_nonneg (le_trans zero_le_one hC) _)
                _ = C ^ (r + 1) := by rw [← pow_add]; congr 1; omega
          _ = C ^ (r + 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                inv_mul_cancel_left₀ hr_pos.ne']

  refine ⟨D, F, h0, hder, hD, fun m => by rw [abs_of_nonneg (hnonneg m)]; exact hbound m, ?_⟩
  intro m hm
  have hq := div_le_coeff_of_X_mul_derivative A F h0 hder (fun j _ => hpos j) m hm
  rw [hD] at hq
  exact_mod_cast hq

end Kl3Mill.Moments
end
