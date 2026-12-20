import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-
SPDX-License-Identifier: Apache-2.0
Formalize the truncation estimates used in the A380681–A380686 recursion.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#2-existence-and-the-recursion
-/

namespace A380681.Truncation

open PowerSeries

private theorem coeff_eq_of_X_pow_dvd_sub {R : Type*} [CommRing R]
    {N k : ℕ} {F G : PowerSeries R} (h : X ^ N ∣ F - G) (hk : k < N) :
    coeff k F = coeff k G := by
  have hzero := X_pow_dvd_iff.mp h k hk
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

theorem coeff_eq_of_eq_below : (∀ {R : Type*} [CommRing R] (F G : PowerSeries R) (N : ℕ),
    (∀ i < N, PowerSeries.coeff i F = PowerSeries.coeff i G) →
    (∀ (e a k : ℕ) (B : PowerSeries R), k < N + e →
      PowerSeries.coeff k (PowerSeries.X ^ e * (F + B) ^ a) =
        PowerSeries.coeff k (PowerSeries.X ^ e * (G + B) ^ a)) ∧
    (∀ (e m a k : ℕ) (u v : (PowerSeries R)ˣ),
      (u : PowerSeries R) = 1 + PowerSeries.X ^ m * F →
      (v : PowerSeries R) = 1 + PowerSeries.X ^ m * G →
      k < N + m + e →
      PowerSeries.coeff k (PowerSeries.X ^ e * (↑((u⁻¹) ^ a) : PowerSeries R)) =
        PowerSeries.coeff k (PowerSeries.X ^ e * (↑((v⁻¹) ^ a) : PowerSeries R)))) := by
  intro R _ F G N h
  have hdvd : (X : PowerSeries R) ^ N ∣ F - G := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub, h i hi, sub_self]
  constructor
  · intro e a k B hk
    apply coeff_eq_of_X_pow_dvd_sub (N := N + e) _ hk
    have hbase : X ^ N ∣ (F + B) - (G + B) := by
      rwa [show (F + B) - (G + B) = F - G by ring]
    have hp := hbase.trans (sub_dvd_pow_sub_pow (F + B) (G + B) a)
    rw [← mul_sub, pow_add, mul_comm ((X : PowerSeries R) ^ N)]
    exact mul_dvd_mul_left _ hp
  · intro e m a k u v hu hv hk
    have hdiff : (X : PowerSeries R) ^ (N + m) ∣ (v : PowerSeries R) - (u : PowerSeries R) := by
      rw [hu, hv, show (1 + X ^ m * G) - (1 + X ^ m * F) = X ^ m * (-(F - G)) by ring,
        pow_add, mul_comm ((X : PowerSeries R) ^ N)]
      exact mul_dvd_mul_left _ (dvd_neg.mpr hdvd)
    have hinvDiff : ((↑u⁻¹ : PowerSeries R) - (↑v⁻¹ : PowerSeries R)) =
        ((v : PowerSeries R) - (u : PowerSeries R)) * (↑u⁻¹ : PowerSeries R) *
          (↑v⁻¹ : PowerSeries R) := by
      calc
        _ = (↑u⁻¹ : PowerSeries R) * ((v : PowerSeries R) * ↑v⁻¹) -
            (↑v⁻¹ : PowerSeries R) * ((u : PowerSeries R) * ↑u⁻¹) := by
          have huu : (u : PowerSeries R) * (↑u⁻¹ : PowerSeries R) = 1 := u.val_inv
          have hvv : (v : PowerSeries R) * (↑v⁻¹ : PowerSeries R) = 1 := v.val_inv
          rw [huu, hvv, mul_one, mul_one]
        _ = _ := by ring
    have hinv : (X : PowerSeries R) ^ (N + m) ∣
        (↑u⁻¹ : PowerSeries R) - (↑v⁻¹ : PowerSeries R) := by
      rw [hinvDiff]
      exact (hdiff.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)
    have hp := hinv.trans (sub_dvd_pow_sub_pow (↑u⁻¹ : PowerSeries R) (↑v⁻¹ : PowerSeries R) a)
    apply coeff_eq_of_X_pow_dvd_sub (N := N + m + e) _ hk
    rw [← mul_sub, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, pow_add,
      mul_comm ((X : PowerSeries R) ^ (N + m))]
    exact mul_dvd_mul_left _ hp

end A380681.Truncation
