import Conjectures.Goldbach.FcxSquareLarge.EndZeroCore

/-
SPDX-License-Identifier: Apache-2.0
A uniform estimate for the horizontal direction when the discriminant
is large relative to the quadratic coefficient.
-/
namespace EndGrid.Verify
open SquareSmall

variable {neg : Bool} {z b k d : ℕ}

lemma horizontal_mod (hk : 5 ≤ k) (hd : d ∣ z) (hc : d.Coprime b)
    (h₃ : 3 ∣ d → 3*d ∣ z) :
    Modular z (↑(z^k:ℕ)) (↑(d^k:ℕ)) 0 ((b:ℤ)^2) := by
  have h : (d^k).Coprime (b^2) := (hc.pow_left _).pow_right _
  by_cases he : 3 ∣ d
  · have hz : 9 ∣ z := (Nat.mul_dvd_mul_left 3 he).trans (h₃ he)
    have h₁ : 3*d^k ∣ z^k := by
      apply dvd_trans _ (pow_dvd_pow_of_dvd (h₃ he) k)
      rw [mul_pow]
      exact mul_dvd_mul_right (dvd_pow_self (3:ℕ) (by omega : k ≠ 0)) _
    apply SquareSmall.Verify.mod_three hz h₁ (by simp)
    simpa [Int.natAbs_pow] using h.gcd_eq_one
  have hf := (Nat.prime_three.coprime_iff_not_dvd.mpr he).symm.pow_left k
  apply SquareSmall.Verify.mod_regular (pow_dvd_pow_of_dvd hd k) (by simp)
  simpa [Int.natAbs_pow] using (hf.mul_right h).gcd_eq_one

lemma horizontal_height (hk : 5 ≤ k) (hlo : 225*b^2 ≤ z)
    (hb : 0 < b) (he : b ≤ 23) (hd : z ≤ 3*b^2*d) :
    Limit neg z (↑(z^k:ℕ)) (↑(d^k:ℕ)) 0 ((b:ℤ)^2) := by
  have hh : 75 ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*b^2 by positivity)
    linarith only [hlo,hd]
  unfold Limit
  rw [abs_of_nonneg (sq_nonneg (b:ℤ))]
  cases neg
  · left
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero]
    have h₁ : z ≤ d^3 := by
      calc
        z ≤ 3*b^2*d := hd
        _ ≤ d^2*d := Nat.mul_le_mul_right _ (by
          have h₂ := Nat.pow_le_pow_left he 2
          have h₃ := Nat.pow_le_pow_left hh 2
          norm_num at h₂ h₃
          omega)
        _ = d^3 := by ring
    have h₂ : 2*(b^2)^3 < z^2 := by
      calc
        _ = (2*b^2)*b^4 := by ring
        _ < 225^2*b^4 := Nat.mul_lt_mul_of_pos_right (by
          have hx := Nat.pow_le_pow_left he 2
          norm_num at hx
          omega) (by positivity)
        _ = (225*b^2)^2 := by ring
        _ ≤ z^2 := Nat.pow_le_pow_left hlo 2
    have h₃ : (z^k)^2 ≤ (d^k)^6 := by
      apply le_trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁ k) 2)
      rw [← pow_mul,← pow_mul,← pow_mul,show 3*(k*2)=k*6 by omega]
    have h₄ : 2*(z^k)^2*(b^2)^3 < z^2*(d^k)^6 := by
      rw [mul_right_comm]
      exact Nat.mul_lt_mul_of_lt_of_le h₂ h₃ (by positivity)
    exact_mod_cast h₄
  left
  have hn : 75^5 ≤ d^k := le_trans (Nat.pow_le_pow_left hh _) (Nat.pow_le_pow_right (by omega) hk)
  have h : 2^210*(b^2)^3 < z^3*(d^k)^6 := by
    calc
      _ < (225^3*(75^5)^6)*(b^2)^3 := Nat.mul_lt_mul_of_pos_right (by decide +kernel) (by positivity)
      _ = (225*b^2)^3*(75^5)^6 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left hlo 3) (Nat.pow_le_pow_left hn 6)
  exact_mod_cast h

end EndGrid.Verify
