import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityFrobenius.PrimeFrobenius
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralitySubstitutedCancellation.SubstitutedCancellation
import Conjectures.EmberEdisonNumberTheory.OeisPrimeIntegralityBilateralCoefficients.BilateralCoefficients

/-
SPDX-License-Identifier: Apache-2.0
Assemble termwise Frobenius reduction and the substituted bilateral identity.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/dec2026/A380681_A380686_prime_integrality.md#3-p-prime--f--zx
-/

namespace A380681.FrobeniusDivisibility

open PowerSeries Finset
open OEISPrimeFrobenius A380681.Bilateral

private noncomputable def truncated {R : Type*} [CommRing R] (p A B : ℕ)
    (F : PowerSeries R) (u : ℕ → (PowerSeries R)ˣ) : PowerSeries R :=
  (∑ n ∈ range A, (-1 : PowerSeries R) ^ n * X ^ (p * n) * (F + X ^ n) ^ (p * n)) +
    ∑ m ∈ Icc 1 B, (-1 : PowerSeries R) ^ m * X ^ (p * m * (m - 1)) *
      (↑(u m ^ (-((p : ℤ) * (m : ℤ)))) : PowerSeries R)

private theorem truncated_one_coeff {R : Type*} [CommRing R] (k A B : ℕ)
    (hA : k + 1 ≤ A) (hB : k + 1 ≤ B) (F : PowerSeries R) (u : ℕ → (PowerSeries R)ˣ)
    (hu : ∀ m, 0 < m → (u m : PowerSeries R) = 1 + X ^ m * F) :
    coeff k (truncated 1 A B F u) = 0 := by
  have hscalar (n : ℕ) (P : PowerSeries R) :
      coeff k ((-1 : PowerSeries R) ^ n * P) = (-1 : R) ^ n * coeff k P := by
    rw [show (-1 : PowerSeries R) ^ n = C ((-1 : R) ^ n) by simp, coeff_C_mul]
  simpa only [truncated, map_add, map_sum, mul_assoc, hscalar, one_mul, Nat.cast_one,
    zpow_neg, zpow_natCast, ← inv_pow] using A380681.SubstitutedCancellation.normalized F k A B hA hB u hu

theorem coeff_dvd : (∀ (p : ℕ) [Fact p.Prime] (k A B : ℕ) (F : PowerSeries ℤ)
    (u : ℕ → (PowerSeries ℤ)ˣ),
  k + 1 ≤ A → k + 1 ≤ B →
  (∀ m, 0 < m → (u m : PowerSeries ℤ) = 1 + PowerSeries.X ^ m * F) →
  (p : ℤ) ∣ PowerSeries.coeff k
    ((Finset.range A).sum (fun n => (-1 : PowerSeries ℤ) ^ n * PowerSeries.X ^ (p * n) *
        (F + PowerSeries.X ^ n) ^ (p * n)) +
      (Finset.Icc 1 B).sum (fun m => (-1 : PowerSeries ℤ) ^ m * PowerSeries.X ^ (p * m * (m - 1)) *
        (↑(u m ^ (-((p : ℤ) * (m : ℤ)))) : PowerSeries ℤ)))) := by
  intro p hp k A B F u hA hB hu
  change (p : ℤ) ∣ coeff k (truncated p A B F u)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  change (Int.castRingHom (ZMod p)) (coeff k (truncated p A B F u)) = 0
  rw [← coeff_map]
  change coeff k (reduceCoeffs p (truncated p A B F u)) = 0
  let E := expand p hp.out.ne_zero (R := ZMod p)
  let G := reduceCoeffs p F
  let v := fun m : ℕ => shiftedUnit G (m - 1)
  have hv (m : ℕ) (hm : 0 < m) : (v m : PowerSeries (ZMod p)) = 1 + X ^ m * G := by
    simp only [v, shiftedUnit_val, show m - 1 + 1 = m by omega]
  have hreduce : reduceCoeffs p (truncated p A B F u) = E (truncated 1 A B G v) := by
    simp only [truncated, map_add, map_sum]
    congr 1
    · apply sum_congr rfl
      intro n _
      rw [nonnegative_summand p F n]
      simp only [E, G, one_mul, map_pow, map_mul, map_add, map_neg, map_one, expand_X,
        ← pow_mul, Nat.mul_comm p n]
    · apply sum_congr rfl
      intro m hm
      have hm' : 0 < m := (mem_Icc.mp hm).1
      obtain ⟨w, hw, h⟩ := shifted_negative_summand p F m (u m) (hu m hm')
      have hw' : w = Units.map E.toMonoidHom (v m) := by
        apply Units.ext
        change (w : PowerSeries (ZMod p)) = E (↑(v m) : PowerSeries (ZMod p))
        rw [hw, hv m hm']
        simp only [E, G, map_add, map_mul, map_pow, map_one, expand_X, ← pow_mul,
          Nat.mul_comm p m]
      have hpower : E (↑(v m ^ (-(m : ℤ))) : PowerSeries (ZMod p)) =
          (↑((Units.map E.toMonoidHom (v m)) ^ (-(m : ℤ))) : PowerSeries (ZMod p)) := by
        change (↑(Units.map E.toMonoidHom (v m ^ (-(m : ℤ)))) : PowerSeries (ZMod p)) = _
        rw [map_zpow]
      rw [h, hw']
      simp only [Nat.cast_one, one_mul, map_mul, hpower]
      simp only [E, one_mul, map_pow, map_mul, map_neg, map_one, expand_X, ← pow_mul, Nat.mul_assoc]
  rw [hreduce]
  change coeff k (expand p hp.out.ne_zero (truncated 1 A B G v)) = 0
  rw [coeff_expand]
  split_ifs
  · have hbound := Nat.succ_le_succ (Nat.div_le_self k p)
    exact truncated_one_coeff (k / p) A B (hbound.trans hA) (hbound.trans hB) G v hv
  · rfl

end A380681.FrobeniusDivisibility
