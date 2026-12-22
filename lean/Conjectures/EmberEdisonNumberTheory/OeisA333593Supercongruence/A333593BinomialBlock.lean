import Conjectures.EmberEdisonNumberTheory.OeisA333593PowerSeriesWeightCongruence.A333593WeightCongruence
import Conjectures.EmberEdisonNumberTheory.OeisA333593OddWeightedIteration.A333593OddIteration
import Mathlib.Algebra.Ring.GeomSum

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open PowerSeries

namespace Oeis.A333593

private theorem coeff_geom_sum {R : Type*} [CommRing R] (p i : ℕ) :
    coeff i (∑ j ∈ Finset.range p, (X : PowerSeries R) ^ j) =
      if i < p then 1 else 0 := by
  simp only [map_sum, coeff_X_pow]
  by_cases hi : i < p
  · rw [ite_eq_left hi, Finset.sum_eq_single i]
    · rw [ite_eq_left rfl]
    · exact fun j _ hji => ite_eq_right (Ne.symm hji)
    · exact fun h => (h (Finset.mem_range.mpr hi)).elim
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j hj => ite_eq_right ?_
    intro he
    exact hi (he.symm ▸ Finset.mem_range.mp hj)

private theorem coeff_geom_sum_mul_expand {R : Type*} [CommRing R] {p k b : ℕ}
    (hp : p ≠ 0) (hb : b < p) (f : PowerSeries R) :
    coeff (p * k + b) ((∑ j ∈ Finset.range p, (X : PowerSeries R) ^ j) *
      expand p hp f) = coeff k f := by
  rw [coeff_mul, Finset.sum_eq_single (b, p * k)]
  · rw [coeff_geom_sum, ite_eq_left hb, coeff_expand_mul, one_mul]
  · intro ij hij hne
    rw [Finset.mem_antidiagonal] at hij
    rw [coeff_geom_sum]
    by_cases hi : ij.1 < p
    · rw [ite_eq_left hi, one_mul]
      apply coeff_expand_of_not_dvd
      intro hj
      have hk : p ∣ p * k := dvd_mul_right _ _
      have he : (ij.1 + ij.2) % p = (p * k + b) % p :=
        congrArg (fun n : ℕ => n % p) hij
      rw [Nat.add_mod ij.1 ij.2 p, Nat.add_mod (p * k) b p] at he
      have hi' : ij.1 = b := by
        simpa only [Nat.mod_eq_zero_of_dvd hj, Nat.mod_eq_zero_of_dvd hk,
          Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hb, Nat.add_zero, Nat.zero_add] using he
      exact hne (Prod.ext hi' (by omega))
    · rw [ite_eq_right hi, zero_mul]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr (Nat.add_comm _ _))).elim

private theorem choose_add_symm (a n : ℕ) : Nat.choose (a + n) a = Nat.choose (a + n) n := by
  simpa only [Nat.add_sub_cancel_left] using
    (Nat.choose_symm (show a ≤ a + n by omega)).symm

theorem choose_block_congruence {p r m k b : ℕ} (hp : p.Prime) (hm : p ^ r ∣ m)
    (hb : b < p) :
    (Nat.choose (p * m + (p * k + b)) (p * k + b) : ZMod (p ^ (r + 1))) =
      (Nat.choose (m + k) k : ZMod (p ^ (r + 1))) := by
  let R := ZMod (p ^ (r + 1))
  let B : PowerSeries R := ∑ j ∈ Finset.range p, X ^ j
  let f := (invOneSubPow R (m + 1)).val
  let g := expand p hp.ne_zero f
  have hB : B * (1 - X) = 1 - X ^ p := geom_sum_mul_neg X p
  have hf : f * (1 - X) ^ (m + 1) = 1 := (invOneSubPow R (m + 1)).val_inv
  have hg : g * (1 - X ^ p) ^ (m + 1) = 1 := by
    have h := congrArg (expand p hp.ne_zero (R := R)) hf
    simpa only [g, map_mul, map_pow, map_sub, map_one, expand_X] using h
  have hpow : (1 - X : PowerSeries R) ^ (p * m) = (1 - X ^ p) ^ m :=
    one_sub_X_pow_eq_pow_X_pow hp hm
  have hBg : (B * g) * (1 - X) ^ (p * m + 1) = 1 := by
    rw [pow_succ (1 - X : PowerSeries R) (p * m), hpow]
    calc
      (B * g) * ((1 - X ^ p) ^ m * (1 - X)) =
          g * ((1 - X ^ p) ^ m * (B * (1 - X))) := by ac_rfl
      _ = 1 := by rw [hB, ← pow_succ (1 - X ^ p : PowerSeries R) m, hg]
  have hseries : B * g = (invOneSubPow R (p * m + 1)).val := by
    let u := invOneSubPow R (p * m + 1)
    have huv : (1 - X) ^ (p * m + 1) * u.val = 1 := u.inv_val
    calc
      B * g = (B * g) * ((1 - X) ^ (p * m + 1) * u.val) := by rw [huv, mul_one]
      _ = u.val := by rw [← mul_assoc, hBg, one_mul]
  have hc : coeff (p * k + b) (B * g) = coeff k f :=
    coeff_geom_sum_mul_expand hp.ne_zero hb f
  simpa only [hseries, f, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
    choose_add_symm (p * m) (p * k + b), choose_add_symm m k] using hc

theorem pow_dvd_oddWeightedSum_choose_sq {p : ℕ} (hp : p.Prime) (ho : Odd p)
    (m len r : ℕ) {φ : Polynomial ℤ} (hφ : ReflectsOdd φ) :
    (↑(p ^ r) : ℤ) ∣ oddWeightedSum (len * p ^ r)
      (fun k => (Nat.choose (m * p ^ r + k) k : ℤ) ^ 2) φ := by
  refine pow_dvd_oddWeightedSum ho
    (fun s k => (Nat.choose (m * p ^ s + k) k : ℤ) ^ 2) ?_ r hφ
  intro s k b
  simp only [Int.cast_pow, Int.cast_natCast]
  have hindex : m * p ^ (s + 1) = p * (m * p ^ s) := by
    rw [pow_succ, ← mul_assoc, Nat.mul_comm (m * p ^ s)]
  have hs : p ^ s ∣ m * p ^ s := dvd_mul_left _ _
  rw [hindex, choose_block_congruence hp hs b.isLt]

end Oeis.A333593
