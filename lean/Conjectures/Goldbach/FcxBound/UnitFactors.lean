import Mathlib

/-
Copyright 2026 Yao Xu, author of cadamcat/catalan-lean4. Licensed under Apache-2.0.
The mathematical proof is due to Preda Mihăilescu and follows Yuri Bilu’s exposition.
Ported from cadamcat/catalan-lean4 at 7088db731e4c3e30f865ab0cb6d7c7b361571249.
The class field theory, valued field theory and Galois cohomology sources are copyright
2026 Naganori Yamaguchi, assisted by OpenAI Codex. The upstream repository is
n-yamaguchi-0729/ClassFieldTheory, originally at 2930b56f4b5c33ddab9ef91a45a4811d6f7a683f
and ported by the Catalan project from 7713795234690681b4406ae198b07aa95e82716a.
The present version groups source modules, updates proofs for the 4.36.0 toolchain,
and uses the attribution and Apache License 2.0 in the project distribution.
The source modules DigitValuation and ClassReduction acknowledge xroblot/SKW at
4db8676808a63d892a8f36ead11308ca8dd58520.
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/LICENSE
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/NOTICE
https://github.com/cadamcat/catalan-lean4/blob/7088db731e4c3e30f865ab0cb6d7c7b361571249/THIRD_PARTY.md

Upstream NOTICE (paths refer to the original release)

catalan-lean4
Copyright 2026 Yao Xu

This project includes fixed source files from
n-yamaguchi-0729/ClassFieldTheory at commit
2930b56f4b5c33ddab9ef91a45a4811d6f7a683f.
They are modified for v4.35.0-rc3 and the module system; each
changed file carries a notice, and THIRD_PARTY.md records the changes.
They remain under the Apache License 2.0; the upstream repository
provides no NOTICE file.
See vendor/ClassFieldTheory/LICENSE and THIRD_PARTY.md.
The repository root LICENSE includes the Apache License 2.0.
SPDX-License-Identifier: Apache-2.0
Classical parts regrouped for the case of an exponent two.
-/

-- Catalan.Cassels.PowerFactors
section
namespace Catalan

lemma int_eq_odd_pow_of_natAbs_eq_pow (n : ℕ) (hn : Odd n)
    (z : ℤ) (r : ℕ) (h : z.natAbs = r ^ n) :
    ∃ a : ℤ, z = a ^ n := by
  have habs : |z| = (r : ℤ) ^ n := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow] using
      congrArg (fun k : ℕ => (k : ℤ)) h
  by_cases hz : 0 ≤ z
  · exact ⟨r, by simpa only [abs_of_nonneg hz] using habs⟩
  · refine ⟨-(r : ℤ), ?_⟩
    rw [hn.neg_pow]
    rw [abs_of_neg (lt_of_not_ge hz)] at habs
    omega

lemma cassels_coprime_power_factors (n : ℕ) (hn : Odd n)
    (A B C : ℤ) (_hA : A ≠ 0) (_hB : B ≠ 0)
    (hg : Int.gcd A B = 1) (h : A * B = C ^ n) :
    ∃ a b : ℤ, A = a ^ n ∧ B = b ^ n := by
  have hnat : A.natAbs * B.natAbs = C.natAbs ^ n := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs h
  have hgNat : IsUnit (GCDMonoid.gcd A.natAbs B.natAbs) := by
    change IsUnit (Nat.gcd A.natAbs B.natAbs)
    change Int.gcd A B = 1 at hg
    rw [show Nat.gcd A.natAbs B.natAbs = 1 from hg]
    exact isUnit_one
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow hgNat hnat
  have hgNat' : IsUnit (GCDMonoid.gcd B.natAbs A.natAbs) := by
    simpa only [gcd_comm] using hgNat
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow hgNat' (by
    simpa only [Nat.mul_comm] using hnat)
  obtain ⟨a', ha'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn A a ha
  obtain ⟨b', hb'⟩ := int_eq_odd_pow_of_natAbs_eq_pow n hn B b hb
  exact ⟨a', b', ha', hb'⟩


end Catalan
end


-- Catalan.Cassels.Defs
section
open scoped BigOperators

namespace Catalan

def casselsCyclo (n : ℕ) (x : ℤ) : ℤ :=
  ∑ i ∈ Finset.range n, x ^ i

lemma int_pow_sub_one_factor (n : ℕ) (x : ℤ) :
    x ^ n - 1 = (x - 1) * casselsCyclo n x := by
  exact (mul_geom_sum x n).symm

lemma cassels_cyclo_sub_dvd (n : ℕ) (x : ℤ) :
    x - 1 ∣ casselsCyclo n x - (n : ℤ) := by
  induction n with
  | zero =>
      simp only [casselsCyclo, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, sub_zero]
      exact dvd_zero _
  | succ n ih =>
      have he : casselsCyclo (n + 1) x - ((n + 1 : ℕ) : ℤ) =
          (casselsCyclo n x - (n : ℤ)) + (x ^ n - 1) := by
        simp only [casselsCyclo, Finset.sum_range_succ, Nat.cast_add,
          Nat.cast_one]
        ring
      rw [he]
      exact dvd_add ih (sub_one_dvd_pow_sub_one x n)

lemma gcd_x_sub_one_cyclotomic (p : ℕ) (hp : p.Prime) (x : ℤ) :
    Int.gcd (x - 1) (casselsCyclo p x) = 1 ∨
      Int.gcd (x - 1) (casselsCyclo p x) = p := by
  let g : ℕ := Int.gcd (x - 1) (casselsCyclo p x)
  have hgx : (g : ℤ) ∣ x - 1 := Int.gcd_dvd_left _ _
  have hgs : (g : ℤ) ∣ casselsCyclo p x := Int.gcd_dvd_right _ _
  have hgd : (g : ℤ) ∣ casselsCyclo p x - (p : ℤ) :=
    dvd_trans hgx (cassels_cyclo_sub_dvd p x)
  have hgp : (g : ℤ) ∣ (p : ℤ) := by
    have ht := dvd_sub hgs hgd
    have he : casselsCyclo p x - (casselsCyclo p x - (p : ℤ)) = p := by ring
    rwa [he] at ht
  have hgpN : g ∣ p := by exact_mod_cast hgp
  exact (Nat.dvd_prime hp).mp hgpN

lemma cassels_prime_dvd_of_dvd_pow (p : ℕ) (hp : p.Prime)
    (a : ℤ) (n : ℕ) (h : (p : ℤ) ∣ a ^ n) : (p : ℤ) ∣ a := by
  exact (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h

lemma cassels_bad_factor (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (x y : ℤ) (hy : y ≠ 0)
    (h : x ^ p = y ^ q + 1) (hpy : ¬ (p : ℤ) ∣ y) :
    ∃ a : ℤ, a ≠ 0 ∧ x - 1 = a ^ q := by
  have hprod : (x - 1) * casselsCyclo p x = y ^ q := by
    rw [← int_pow_sub_one_factor p x]
    linarith
  have hA : x - 1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hB : casselsCyclo p x ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact (pow_ne_zero q hy) hprod.symm
  have hg : Int.gcd (x - 1) (casselsCyclo p x) = 1 := by
    rcases gcd_x_sub_one_cyclotomic p hp x with hg | hg
    · exact hg
    · exfalso
      have hpA : (p : ℤ) ∣ x - 1 := by
        have ht := Int.gcd_dvd_left (x - 1) (casselsCyclo p x)
        rwa [hg] at ht
      have hpPow : (p : ℤ) ∣ y ^ q := by
        rw [← hprod]
        exact dvd_mul_of_dvd_left hpA _
      exact hpy (cassels_prime_dvd_of_dvd_pow p hp y q hpPow)
  obtain ⟨a, b, ha, hb⟩ := cassels_coprime_power_factors q
    (hq.odd_of_ne_two hq2) (x - 1) (casselsCyclo p x) y hA hB hg hprod
  refine ⟨a, ?_, ha⟩
  intro ha0
  rw [ha0, zero_pow hq.ne_zero] at ha
  exact hA ha

lemma cassels_consecutive_gap (n : ℕ) (z : ℤ) (hz : 1 ≤ z) :
    (n : ℤ) ≤ (z + 1) ^ n - z ^ n := by
  have hpow : ∀ k : ℕ, (1 : ℤ) ≤ z ^ k := by
    intro k
    induction k with
    | zero => simp only [pow_zero, le_refl]
    | succ k ih =>
        rw [pow_succ]
        have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ z by omega)
        nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ z + 1 by omega)
      have hnz : 0 ≤ (n : ℤ) * z :=
        mul_nonneg (Nat.cast_nonneg n) (by omega)
      have hzpow := hpow n
      rw [pow_succ, pow_succ, Nat.cast_succ]
      nlinarith

end Catalan
end
