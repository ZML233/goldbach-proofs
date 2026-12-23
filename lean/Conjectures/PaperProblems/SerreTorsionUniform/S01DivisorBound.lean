import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Arithmetic/DivisorBound.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

theorem Nat.card_divisors_pow_le (k : ℕ) {N : ℕ} (pos : 0 < N) :
    N.divisors.card ^ k ≤ (k ^ k) ^ 2 ^ k * N := by

  have local_le (p v : ℕ) (hp : 2 ≤ p) :
      (v + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ v := by
    split_ifs with small
    · grw [Nat.add_one_pow_le_pow_self_mul_two_pow, hp]
    · calc (v + 1) ^ k ≤ (2 ^ v) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ ≤ 1 * p ^ v := by grw [pow_right_comm, not_lt.1 small, one_mul]
  have card_le : {p ∈ N.primeFactors | p < 2 ^ k}.card ≤ 2 ^ k :=
    (Finset.card_le_card (t := Finset.range (2 ^ k)) (by grind)).trans (by simp)
  calc N.divisors.card ^ k = ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ k := by
        rw [Nat.card_divisors pos.ne', Finset.prod_pow]
    _ ≤ ∏ p ∈ N.primeFactors, (if p < 2 ^ k then k ^ k else 1) * p ^ N.factorization p :=
        Finset.prod_le_prod fun p hp => local_le p _ (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k ^ k) ^ {p ∈ N.primeFactors | p < 2 ^ k}.card * N := by
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const,
          ← Nat.prod_primeFactors_pow_factorization pos.ne']
    _ ≤ (k ^ k) ^ 2 ^ k * N := by
        gcongr
        exact Nat.pow_self_pos

theorem Nat.card_divisors_le_mul_of_le_pow {k N : ℕ} (hk : k ≠ 0) {X : ℝ} (hX : 0 ≤ X)
    (le : N ≤ X ^ k) : N.divisors.card ≤ k ^ 2 ^ k * X := by
  obtain rfl | pos := N.eq_zero_or_pos
  · simpa using by positivity
  refine le_of_pow_le_pow_left₀ hk (by positivity) ?_
  grw [mul_pow _ X, pow_right_comm, ← le]
  exact_mod_cast Nat.card_divisors_pow_le k pos

theorem Nat.le_of_le_card_divisors_pow {N e : ℕ} (le : N ≤ N.divisors.card ^ e) :
    N ≤ ((2 * e) ^ (2 * e)) ^ 2 ^ (2 * e) := by
  obtain rfl | pos := N.eq_zero_or_pos
  · exact Nat.zero_le _

  refine Nat.le_of_mul_le_mul_right ?_ pos
  calc N * N ≤ N.divisors.card ^ (2 * e) := by grw [pow_mul', sq, ← le]
    _ ≤ ((2 * e) ^ (2 * e)) ^ 2 ^ (2 * e) * N := Nat.card_divisors_pow_le _ pos

theorem GrowthScale.le_of_forall_card_divisors_le_imp_le {τ : GrowthScale} {s a N : ℕ}
    (hτ : τ.DimAbsorbs (ack 4))
    (le : ∀ ρ : GrowthScale, ρ.dim = τ.dim → τ s ≤ ρ s → N ≤ 2 ^ ρ s → N.divisors.card ≤ ρ s →
      N ≤ ρ (s + a)) : N ≤ τ (s + a + 100) := by

  let X := max (τ s) (max (Nat.log 2 N + 1) N.divisors.card)
  have X_le : X ≤ τ.polySameDim X s := τ.le_polySameDim X s
  have le_two_pow : N ≤ 2 ^ τ.polySameDim X s := (Nat.lt_pow_of_log_lt one_lt_two (by omega)).le

  set t := s + a + 5
  have le_pow : N ≤ X ^ τ.dim t := calc
    N ≤ τ.polySameDim X (s + a) := le _ rfl (by omega) le_two_pow (by omega)
    _ ≤ X ^ τ.dim t := hτ.polySameDim_le_pow_dim (le_max_left ..)

  set k := 2 * τ.dim t
  have k_le : k ≤ τ.dim (t + 1) := τ.two_mul_dim_le t
  have exponent_le : 2 ^ k ≤ τ.dim (t + 2) := hτ.two_pow_of_ack _ _ k_le
  have bound_k : k ^ k ≤ τ (t + 2) :=
    pow_le_size_succ_of_le_dim (k_le.trans (τ.dim_le_size _)) k_le
  obtain le_pow | le_pow | le_pow : N ≤ τ s ^ τ.dim t ∨ N ≤ (Nat.log 2 N + 1) ^ τ.dim t ∨
      N ≤ N.divisors.card ^ τ.dim t := by
    simpa [X, max_pow] using le_pow
  ·
    exact le_pow.trans ((pow_le_size_succ_of_le_dim (τ.mono (show s ≤ t by omega))
      (le_refl (τ.dim t))).trans (τ.mono (by omega)))
  · calc N ≤ (k * 1) ^ k := Nat.le_of_le_mul_log_pow (by rwa [one_mul])
      _ ≤ τ (t + 95) := by rw [mul_one]; exact bound_k.trans (τ.mono (by omega))
  · calc N ≤ (k ^ k) ^ 2 ^ k := Nat.le_of_le_card_divisors_pow le_pow
      _ ≤ τ (t + 95) :=
        (pow_le_size_succ_of_le_dim bound_k exponent_le).trans (τ.mono (by omega))
