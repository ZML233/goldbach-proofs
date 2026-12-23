import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Matching
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Outer010

-- SPDX-License-Identifier: Apache-2.0

/-!
# Common odd parts cannot be too large along a short direction

Independent implementation of the short-direction step of ZeHua Lu,
*Prime divisors of quotients of consecutive products and a problem of Erdős*
(2026), section 4, https://doi.org/10.5281/zenodo.25519038.
The reduction from signed to unsigned coefficients uses the triangle argument
in famininoo/singmaster-lean d645e6b0d695ce6121d4e5594a84c00d60c6ecdd
(Apache-2.0), approved Singmaster module Outer010.
-/

namespace Paired686
open Real

theorem log_endpoint (x : ℕ) : 0 ≤ log (2+(x:ℝ)) :=
  log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) x])

theorem basic_charge (k a b : ℕ) :
    (k:ℝ)*log (2*k) ≤ rowCharge k a b :=
  le_add_of_nonneg_right (add_nonneg (log_endpoint a) (log_endpoint b))

theorem positive_charge {k : ℕ} (hk : 1 ≤ k) (a b : ℕ) :
    0 < rowCharge k a b := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh : 0 < log (2*(k:ℝ)) := log_pos (by linarith)
  exact (mul_pos (Nat.cast_pos.mpr hk) hh).trans_le (basic_charge k a b)

theorem log_le_core {t u : ℕ} (ht : 0 < t) (hu : 0 < u)
    (h : log (u:ℝ) < log (t:ℝ)) : u < t := by
  exact_mod_cast (log_lt_log_iff (Nat.cast_pos.mpr hu) (Nat.cast_pos.mpr ht)).mp h

theorem cost_forces_large {a b k t : ℕ} (hk : 1 ≤ k) (ha : k ≤ a)
    (ht : core a k = t) (h : 3*rowCharge k a b ≤ log t) : k^2 < a := by
  have ht0 := ht ▸ core_pos ha
  have hle : t ≤ a^k := by
    rw [← ht]
    exact (Nat.le_of_dvd (Nat.choose_pos ha) (core_dvd a k)).trans (Nat.choose_le_pow a k)
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  by_contra! hh
  have hh' : (t:ℝ) ≤ ((2*(k:ℝ))^2)^k := by
    have hl : a ≤ (2*k)^2 := hh.trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast hle.trans (Nat.pow_le_pow_left hl k)
  have hl := log_le_log (Nat.cast_pos.mpr ht0) hh'
  rw [log_pow, log_pow, Nat.cast_ofNat] at hl
  linarith [basic_charge k a b, positive_charge hk a b]

theorem loss_log {b k t e : ℕ} (hk : 10 ≤ k) (hb : 2*k ≤ b)
    (ht : 0 < t) (he : e ≤ k) (he0 : 0 < e)
    (h : t ≤ b^(k/2+1)*(e*k).factorial) :
    log (t:ℝ) ≤ 3/5*((k:ℝ)*log (2+b)) + 2*e*((k:ℝ)*log (2*k)) := by
  have hk' : 0 < k := by omega
  have hb' : 0 < b := by omega
  have hm : e*k ≤ (2*k)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hl : (t:ℝ) ≤ (b:ℝ)^(k/2+1) * ((2*(k:ℝ))^2)^(e*k) := by
    exact_mod_cast h.trans (Nat.mul_le_mul_left _
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hm _)))
  have hh := log_le_log (Nat.cast_pos.mpr ht) hl
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
    Nat.cast_ofNat, Nat.cast_mul] at hh
  have hc : ((k/2+1:ℕ):ℝ) ≤ 3/5*(k:ℝ) := by
    have h₁ : (5:ℝ)*((k/2+1:ℕ):ℝ) ≤ 3*(k:ℝ) := by
      exact_mod_cast (by omega : 5*(k/2+1) ≤ 3*k)
    linarith
  have hx := mul_le_mul hc
    (log_le_log (Nat.cast_pos.mpr hb') (by linarith : (b:ℝ) ≤ 2+b))
    (log_nonneg (by exact_mod_cast (show 1 ≤ b by omega) : (1:ℝ) ≤ b))
    (by positivity)
  linarith

theorem cannot_match {a b k t C c d m : ℕ} (hk : 10 ≤ k)
    (ha : 2*k ≤ a) (hab : a+k ≤ b) (hm : m ≤ k)
    (hu : core a k = t) (hv : core b k = t)
    (h : (m:ℝ)*rowCharge k a b ≤ log t)
    (hc : 0 < c) (hd : 0 < d) (hm' : 3*(2+2*(C+c+d)) < m)
    (h₁ : c*a ≤ d*b+C*k) (h₂ : d*b ≤ c*a+C*k) : False := by
  have hb : 2*k ≤ b := by omega
  have ht : 0 < t := by rw [← hu]; exact core_pos (by omega)
  have hu' : t ∣ a.choose k := by rw [← hu]; exact core_dvd _ _
  have hv' : t ∣ b.choose k := by rw [← hv]; exact core_dvd _ _
  have hmt := near_direction_bound (by omega) (by omega) hab hu' hv' hc hd h₁ h₂
  have hl := loss_log hk hb ht (by omega) (by omega) hmt
  have hr := row_log (by omega) ht hb hv
  have hcost := positive_charge (show 1 ≤ k by omega) a b
  have hh : (3:ℝ)*(2+2*((C:ℝ)+c+d)) < m := by exact_mod_cast hm'
  have he : 0 ≤ (C:ℝ)+c+d := by positivity
  have hp := mul_lt_mul_of_pos_right hh hcost
  have hq := mul_le_mul_of_nonneg_left (basic_charge k a b) he
  have hg := mul_nonneg he hcost.le
  have hro : (k:ℝ)*log (2+b) ≤ rowCharge k a b + log t := by
    unfold rowCharge
    linarith [log_endpoint a]
  rw [Nat.cast_add,Nat.cast_add] at hl
  linarith only [hl,h,hp,hq,hg,hro,hcost]

end Paired686
