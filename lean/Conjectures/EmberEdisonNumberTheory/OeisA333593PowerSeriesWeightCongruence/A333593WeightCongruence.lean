import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open PowerSeries

namespace Oeis.A333593

private theorem prime_pow_dvd_sub_pow {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    {a b : R} (hab : (p : R) ∣ a - b) (r : ℕ) :
    (p : R) ^ (r + 1) ∣ a ^ (p ^ r) - b ^ (p ^ r) := by
  induction r with
  | zero => simpa only [Nat.zero_add, pow_zero, pow_one] using hab
  | succ r ih =>
    let x := a ^ (p ^ r) - b ^ (p ^ r)
    obtain ⟨c, hc⟩ : (p : R) ^ (r + 1) ∣ x := ih
    have h₁ : (p : R) ^ (r + 2) ∣ x ^ p := by
      rw [hc, mul_pow, ← pow_mul]
      have hr : r + 2 ≤ (r + 1) * p := by
        calc
          _ ≤ (r + 1) * 2 := by omega
          _ ≤ _ := Nat.mul_le_mul_left _ hp.two_le
      exact (pow_dvd_pow (p : R) hr).trans (dvd_mul_right _ _)
    have h₂ : (p : R) ^ (r + 2) ∣ (p : R) * x := by
      rw [hc, ← mul_assoc, mul_comm (p : R), ← pow_succ]
      exact dvd_mul_right _ _
    have hh := hp.dvd_add_pow_sub_pow_of_dvd (x := x) (y := b ^ (p ^ r)) h₁ h₂
    simpa only [x, sub_add_cancel, ← pow_mul, ← pow_succ] using hh

private theorem oneSubPow_sub_dvd {p : ℕ} (hp : p.Prime) :
    (p : PowerSeries ℤ) ∣ (1 - X) ^ p - (1 - X ^ p) := by
  let F : PowerSeries ℤ := (1 - X) ^ p - (1 - X ^ p)
  let toMod := Int.castRingHom (ZMod p)
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (PowerSeries (ZMod p)) p :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod p)) p
  have hmap : PowerSeries.map toMod F = 0 := by
    simp only [F, map_sub, map_pow, map_one, PowerSeries.map_X]
    rw [sub_pow_char, one_pow, sub_self]
  have hcoeff (n : ℕ) : (p : ℤ) ∣ F.coeff n := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hs := congrArg (PowerSeries.coeff n) hmap
    simpa only [PowerSeries.coeff_map, map_zero, toMod, Int.coe_castRingHom] using hs
  refine ⟨PowerSeries.mk (fun n => F.coeff n / (p : ℤ)), PowerSeries.ext fun n => ?_⟩
  rw [PowerSeries.coeff_natCast_mul, PowerSeries.coeff_mk, Int.mul_ediv_cancel' (hcoeff n)]

theorem one_sub_X_pow_eq_pow_X_pow {p r m : ℕ} (hp : p.Prime) (hm : p ^ r ∣ m) :
    (1 - X : PowerSeries (ZMod (p ^ (r + 1)))) ^ (p * m) = (1 - X ^ p) ^ m := by
  obtain ⟨d, rfl⟩ := hm
  let toMod := PowerSeries.map (Int.castRingHom (ZMod (p ^ (r + 1))))
  obtain ⟨c, hc⟩ := prime_pow_dvd_sub_pow hp (oneSubPow_sub_dvd hp) r
  have h := congrArg toMod hc
  have hzero : toMod ((p : PowerSeries ℤ) ^ (r + 1)) = 0 := by
    rw [← Nat.cast_pow, map_natCast]
    have hz : (↑(p ^ (r + 1)) : ZMod (p ^ (r + 1))) = 0 := ZMod.natCast_self _
    rw [← map_natCast (PowerSeries.C (R := ZMod (p ^ (r + 1)))), hz, map_zero]
  rw [map_mul, hzero, zero_mul] at h
  have hpow : ((1 - X : PowerSeries (ZMod (p ^ (r + 1)))) ^ p) ^ (p ^ r) =
      (1 - X ^ p) ^ (p ^ r) := by
    apply sub_eq_zero.mp
    simpa only [toMod, map_sub, map_pow, map_one, PowerSeries.map_X] using h
  rw [← Nat.mul_assoc, pow_mul, pow_mul (1 - X) p, pow_mul (1 - X ^ p), hpow]

end Oeis.A333593
