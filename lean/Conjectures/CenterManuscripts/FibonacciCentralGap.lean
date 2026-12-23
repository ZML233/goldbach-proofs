import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum

theorem Conjectures.CenterManuscripts.FibonacciCentralGap : (by
  classical
  exact ∀ r : ℕ, let F := (((1-PowerSeries.X-PowerSeries.X^2 : PowerSeries ℚ)⁻¹)*PowerSeries.X)^(r+1); let a := fun n : ℤ => if 0 ≤ n then PowerSeries.coeff n.toNat F else (-1 : ℚ)^(-n+1) * PowerSeries.coeff (-n).toNat F; (∀ n : ℤ, -(r : ℤ) ≤ n → n ≤ r → a n = 0) ∧ a (r+1) = 1 ∧ a (-(r : ℤ)-1) = (-1 : ℚ)^(r+2)) := by
  intro r
  let B : PowerSeries ℚ := 1 - PowerSeries.X - PowerSeries.X^2
  let F : PowerSeries ℚ := (B⁻¹ * PowerSeries.X)^(r+1)
  let a (n : ℤ) := if 0 ≤ n then PowerSeries.coeff n.toNat F
    else (-1 : ℚ)^(-n+1) * PowerSeries.coeff (-n).toNat F
  change (∀ n : ℤ, -(r : ℤ) ≤ n → n ≤ r → a n = 0) ∧
    a (r+1) = 1 ∧ a (-(r : ℤ)-1) = (-1 : ℚ)^(r+2)
  have hF : F = (B⁻¹)^(r+1) * PowerSeries.X^(r+1) := mul_pow ..
  have hz (k : ℕ) (hk : k ≤ r) : PowerSeries.coeff k F = 0 := by
    rw [hF, PowerSeries.coeff_mul_X_pow', if_neg (by omega)]
  have hb : PowerSeries.constantCoeff B = 1 := by simp [B, map_pow]
  have hfirst : PowerSeries.coeff (r+1) F = 1 := by
    rw [hF, PowerSeries.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.constantCoeff_inv,
      hb, inv_one, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro n hl hu
    by_cases hn : 0 ≤ n
    · simp only [a, if_pos hn]
      exact hz _ (by omega)
    · simp only [a, if_neg hn, hz _ (by omega : (-n).toNat ≤ r), mul_zero]
  · simpa [a, show (0 : ℤ) ≤ r + 1 by omega, show ((r : ℤ)+1).toNat = r+1 by omega] using hfirst
  · have hn : ¬ (0 : ℤ) ≤ -(r : ℤ)-1 := by omega
    have ht : (-(-(r : ℤ)-1)).toNat = r+1 := by omega
    have he : -(-(r : ℤ)-1)+1 = ((r+2 : ℕ) : ℤ) := by omega
    simp only [a, if_neg hn, ht, hfirst, mul_one, he, zpow_natCast]
