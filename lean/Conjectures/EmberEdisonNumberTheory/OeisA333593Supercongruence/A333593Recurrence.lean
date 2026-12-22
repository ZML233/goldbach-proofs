import Conjectures.EmberEdisonNumberTheory.OeisA333593Supercongruence.A333593InverseSquareBlocks

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://oeis.org/A333593
-/

open scoped BigOperators

namespace Oeis.A333593

noncomputable def sequence (A B n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (A * n + 1), (-1 : ℤ) ^ (n + k) *
    (Nat.choose (B * n + k - 1) k : ℤ) ^ 2

@[simp] theorem sequence_zero (A B : ℕ) : sequence A B 0 = 1 := by simp [sequence]

theorem sum_multiples_eq_reindex {R : Type*} [AddCommMonoid R] {p : ℕ}
    (hp : 0 < p) (len : ℕ) (f : ℕ → R) :
    (∑ k ∈ (Finset.range (p * len + 1)).filter (fun k => p ∣ k), f k) =
      ∑ j ∈ Finset.range (len + 1), f (p * j) := by
  have hset : (Finset.range (p * len + 1)).filter (fun k => p ∣ k) =
      (Finset.range (len + 1)).image (fun j => p * j) := by
    ext k
    constructor
    · intro hk
      obtain ⟨hk, j, rfl⟩ := Finset.mem_filter.mp hk
      have hle : p * j ≤ p * len := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hj := (Nat.mul_le_mul_left_iff hp).mp hle
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
    · intro hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hle : j ≤ len := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact Finset.mem_filter.mpr ⟨
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p hle)),
        dvd_mul_right p j⟩
  rw [hset, Finset.sum_image]
  exact fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp h

theorem pow_dvd_sequence_sub_of_multiple_congruence {p : ℕ}
    (hp : p.Prime) (ho : Odd p) (A B m r : ℕ)
    (hmultiple : ∀ j ≤ A * (m * p ^ r),
      (Nat.choose (B * (m * p ^ (r + 1)) + p * j - 1) (p * j) :
        ZMod (p ^ (3 * (r + 1)))) ^ 2 =
      (Nat.choose (B * (m * p ^ r) + j - 1) j : ZMod (p ^ (3 * (r + 1)))) ^ 2) :
    (↑(p ^ (3 * (r + 1))) : ℤ) ∣ sequence A B (m * p ^ (r + 1)) - sequence A B (m * p ^ r) := by
  let N := m * p ^ r
  let n := m * p ^ (r + 1)
  let q := p ^ (3 * (r + 1))
  let f (k : ℕ) := (-1 : ℤ) ^ (n + k) * (Nat.choose (B * n + k - 1) k : ℤ) ^ 2
  have hn : n = p * N := by
    dsimp only [n, N]
    rw [pow_succ p r]
    ac_rfl
  have hA : A * n = p * (A * N) := by rw [hn]; ac_rfl
  have hB : B * n = (B * m) * p ^ (r + 1) := by dsimp only [n]; ac_rfl
  have hlen : A * N = (A * m) * p ^ r := by dsimp only [N]; ac_rfl
  have hnon : (q : ℤ) ∣
      ∑ k ∈ (Finset.range (A * n + 1)).filter (fun k => ¬ p ∣ k), f k := by
    simpa only [hA, hlen, hB, f] using pow_dvd_nonmultiple_signed_sum hp ho (B * m) (A * m) r n
  have hnonzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hnon
  have hsplit : sequence A B n =
      (∑ k ∈ (Finset.range (A * n + 1)).filter (fun k => p ∣ k), f k) +
        (∑ k ∈ (Finset.range (A * n + 1)).filter (fun k => ¬ p ∣ k), f k) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range (A * n + 1)) (fun k => p ∣ k) f).symm
  have hmult : ((∑ k ∈ (Finset.range (A * n + 1)).filter (fun k => p ∣ k), f k : ℤ) : ZMod q) =
      (sequence A B N : ZMod q) := by
    rw [hA, sum_multiples_eq_reindex hp.pos]
    simp only [sequence, Int.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ A * N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsign : (-1 : ZMod q) ^ (n + p * j) = (-1 : ZMod q) ^ (N + j) := by
      calc
        _ = ((-1 : ZMod q) ^ p) ^ (N + j) := by
          rw [← pow_mul (-1 : ZMod q) p (N + j), hn, Nat.mul_add]
        _ = _ := by rw [ho.neg_one_pow]
    simp only [f, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_pow, Int.cast_natCast]
    rw [hsign, hmultiple j hj']
  change (q : ℤ) ∣ sequence A B n - sequence A B N
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  rw [Int.cast_sub, hsplit, Int.cast_add, hmult, hnonzero, add_zero, sub_self]

end Oeis.A333593
