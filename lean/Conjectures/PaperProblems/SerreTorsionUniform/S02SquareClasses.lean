import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/Arithmetic/SquareClasses.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open Finset Classical in

theorem Finset.card_pow_le_of_card_divisors_le {ι : Type*} {s t : Finset ι} {d : ι → ℕ}
    (subset : t ⊆ s) (ne : ∀ i ∈ s, d i ≠ 0)
    (closed : ∀ i ∈ s, ∀ j ∈ s, ∃ k ∈ s, IsSquare (d i * d j * d k))
    (distinct : ∀ i ∈ s, ∀ j ∈ s, IsSquare (d i * d j) → i = j) {T : ℝ}
    (few : ∀ i ∈ t, #(d i).divisors ≤ T) : (#t : ℝ) ^ 8 ≤ T ^ 32 * #s := by
  obtain rfl | nonempty := s.eq_empty_or_nonempty
  · simp [subset_empty.1 subset]

  let φ (n l : ℕ) : ZMod 2 := n.factorization l
  have mul {m n} (hm : m ≠ 0) (hn : n ≠ 0) : φ (m * n) = φ m - φ n := by
    ext l
    simp [φ, Nat.factorization_mul hm hn, sub_eq_add_neg]
  have square {n} : IsSquare n ↔ φ n = 0 := by
    simp only [φ, Nat.isSquare_iff_even_factorization, funext_iff, Pi.zero_apply,
      ZMod.natCast_eq_zero_iff_even]
    grind [Nat.factorization_eq_zero_of_not_prime]

  let V := AddSubgroup.toZModSubmodule 2 <| .ofSub (φ ∘ d '' s) (by simpa) <| by
    rintro _ ⟨i, hi : i ∈ s, rfl⟩ _ ⟨j, hj : j ∈ s, rfl⟩
    obtain ⟨k, hk, third⟩ := closed i hi j hj
    have sum : φ (d i) - φ (d j) = φ (d k) := by
      simpa [square, mul, ne, hi, hj, hk, sub_eq_zero] using third
    exact ⟨k, hk, sum.symm.trans (sub_eq_add_neg ..)⟩
  have : Finite V := s.finite_toSet.image _
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  let I := univ.image E.pivot
  have small : 2 ^ #I ≤ #s :=
    calc 2 ^ #I ≤ 2 ^ Module.finrank (ZMod 2) V := by grw [card_image_le, card_fin]
      _ = Nat.card V := by simp [Module.natCard_eq_pow_finrank (K := ZMod 2)]
      _ ≤ #s := (Nat.card_image_le s.finite_toSet).trans_eq (by simp)

  let trace (i) := {l ∈ I | φ (d i) l = 1}
  have determined : Set.InjOn trace s := fun i hi j hj same ↦ by
    refine distinct i hi j hj ?_
    rw [square, mul (ne i hi) (ne j hj)]
    refine E.eq_zero_of_pivot (sub_mem ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩) fun k ↦ ?_
    have two {a b : ZMod 2} : (a = 1 ↔ b = 1) → a - b = 0 := by decide +revert
    exact two (by simpa [trace, I] using congr(E.pivot k ∈ $same))
  have pow_le : ((1 / 16 + 1 : ℝ) ^ #I) ^ 8 ≤ #s :=
    calc _ ≤ (2 : ℝ) ^ #I := by
          rw [pow_right_comm]
          gcongr
          norm_num
      _ ≤ #s := mod_cast small

  have one_le (i) (hi : i ∈ t) : (1 : ℝ) ≤ T ^ 4 * (1 / 16) ^ #(trace i) := by
    have many : 2 ^ #(trace i) ≤ #(d i).divisors := by
      have primes : trace i ⊆ (d i).factorization.support := fun l hl ↦
        Finsupp.mem_support_iff.2 fun zero ↦ by simp [trace, φ, zero] at hl
      grw [primes, ← Nat.two_pow_card_primeFactors_le (ne i (subset hi)).bot_lt]
      rfl
    grw [← few i hi, ← many]
    simp [pow_right_comm _ _ 4]
    norm_num
  have card_le : #t ≤ T ^ 4 * (1 / 16 + 1) ^ #I :=
    calc _ = ∑ i ∈ t, (1 : ℝ) := by simp
      _ ≤ ∑ u ∈ I.powerset, (T ^ 4 * (1 / 16) ^ #u : ℝ) :=
          sum_le_sum_of_injOn _ (determined.mono subset)
            (image_subset_iff.2 fun _ _ => by simp [trace]) one_le fun _ _ _ => by positivity
      _ = _ := by simp [← sum_pow_mul_eq_add_pow, mul_sum]
  grw [card_le, mul_pow, pow_le, ← pow_mul]
