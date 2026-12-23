import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- SPDX-License-Identifier: Apache-2.0

/-!
# Comparing the estimates for equal odd parts

Independent estimates to join the two ranges in the argument of ZeHua Lu,
*Prime divisors of quotients of consecutive products and a problem of Erdős*,
https://doi.org/10.5281/zenodo.25519038, specialized to the single prime 2.
-/
namespace Paired686
open Real

theorem logarithm_bound {m k a b : ℕ} (hm : ∀ t u v, ¬ Conflict m t u v)
    (hk : 4*(m+11) ≤ k) (ha : 2*k ≤ a) (hab : a+k ≤ b)
    (hc : core a k = core b k) :
    log b ≤ 4*((m:ℝ)+11)*log k := by
  have h₀ : 0 < k := by omega
  have hk₀ : 0 < (k:ℝ) := by positivity
  have hkb : 2*k ≤ b := by omega
  have hpos := core_pos (show k ≤ b by omega)
  have hlow : log (core b k) < ((m:ℝ)+10)*rowCharge k a b :=
    lt_of_not_ge fun h => hm _ _ _ (conflict_of_high (by omega) ha hab hc rfl h)
  have hrow := row_log h₀ hpos hkb rfl
  have hposA : 0 ≤ log (2+(a:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) a])
  have hAB : log (2+(a:ℝ)) ≤ log (2+(b:ℝ)) := by
    apply log_le_log (by positivity)
    exact add_le_add_right (Nat.cast_le.mpr (by omega)) _
  have hk₂ : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  have hlog₂ : log (2*(k:ℝ)) ≤ 2*log k := by
    have ht := log_le_log (by positivity : 0 < 2*(k:ℝ))
      (show 2*(k:ℝ) ≤ (k:ℝ)^2 by rw [sq]; gcongr)
    simpa only [Real.log_pow, Nat.cast_ofNat] using ht
  have hsmall : (k:ℝ)*log (2+(b:ℝ)) ≤ ((m:ℝ)+11)*rowCharge k a b := by
    unfold rowCharge at *
    linarith only [hrow, hlow, hposA]
  have hw : rowCharge k a b ≤ (k:ℝ)*(2*log k) + 2*log (2+(b:ℝ)) := by
    unfold rowCharge
    linarith only [hAB, mul_le_mul_of_nonneg_left hlog₂ hk₀.le]
  have hcost := hsmall.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  have hlarge : 4*((m:ℝ)+11) ≤ k := by exact_mod_cast hk
  have hsave := mul_le_mul_of_nonneg_right hlarge (hposA.trans hAB)
  have hb : 0 < b := by omega
  have hb' : log b ≤ log (2+(b:ℝ)) := log_le_log (by positivity) (by linarith)
  apply hb'.trans
  apply le_of_mul_le_mul_left _ hk₀
  linarith only [hcost, hsave]

theorem exponent_bound {b k : ℕ} {C : ℝ} (hb : 1 ≤ b) (hk : 1 ≤ k)
    (hlog : log b ≤ C * log k) (hk' : C^3 ≤ log k) :
    exp (log b ^ ((2:ℝ) / 3 + 1 / 12)) ≤ k := by
  have h₀ := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
  have h₁ := log_nonneg (show (1:ℝ) ≤ b by exact_mod_cast hb)
  have h : log b ^ (3:ℕ) ≤ log k ^ (4:ℕ) := by
    refine (pow_le_pow_left₀ h₁ hlog 3).trans ?_
    rw [mul_pow, pow_succ (log k) 3, mul_comm (log k ^ 3)]
    exact mul_le_mul_of_nonneg_right hk' (by positivity)
  have hh := Real.rpow_le_rpow (by positivity) h (show 0 ≤ (1:ℝ)/4 by norm_num)
  rw [← Real.rpow_natCast_mul h₁, ← Real.rpow_natCast_mul h₀] at hh
  rw [show (↑(4:ℕ):ℝ)*(1/4) = 1 by norm_num, Real.rpow_one,
    show (↑(3:ℕ):ℝ)*(1/4) = 2/3+1/12 by norm_num] at hh
  have he : exp (log k) = k := exp_log (by positivity)
  exact (exp_le_exp.mpr hh).trans_eq he

end Paired686
