import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.Exclude

-- SPDX-License-Identifier: Apache-2.0

/-!
# Reduction of Erdős 686 to a length bound

This is an independent proof using the obstruction suggested by the abstract of
ZeHua Lu, *Prime divisors of quotients of consecutive products and a problem of Erdős*
(22 December 2026, https://doi.org/10.5281/zenodo.25519038).
-/

open Finset
namespace Block686

def Represents (N k : ℕ) : Prop :=
  ∃ x y : ℕ, x + k ≤ y ∧ N * block k x = block k y

/-- Each finite range of block lengths has a single excluded power of four. -/
theorem excluded_square (K : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ IsSquare N ∧ ∀ k : ℕ, 2 ≤ k → k ≤ K → ¬ Represents N k := by
  refine ⟨2 ^ (2 * K.factorial), ?_, ?_, ?_⟩
  · have := Nat.factorial_pos K
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 2 * K.factorial by omega)
  · rw [mul_comm 2, pow_mul, sq]
    exact ⟨_, rfl⟩
  · rintro k hk hK ⟨x, y, _, h⟩
    exact no_small_length hk hK h

def PowersBounded : Prop :=
  ∃ K : ℕ, ∀ (a k : ℕ), 0 < a → 2 ≤ k → Represents (2 ^ (2 * a)) k → k ≤ K

/-- The right side is exactly the negation of the registered statement. -/
theorem reduce (hb : PowersBounded) : ¬ (
    open scoped Classical in
    letI := Classical.propDecidable;
    ∀ N : ℕ, 2 ≤ N → ∃ k n m : ℕ, 2 ≤ k ∧ n + k ≤ m ∧
      N * (∏ i ∈ Finset.Icc 1 k, (n + i)) = ∏ i ∈ Finset.Icc 1 k, (m + i)) := by
  obtain ⟨K, hK⟩ := hb
  intro hall
  have ha := Nat.factorial_pos K
  have hN : 2 ≤ (2 : ℕ) ^ (2 * K.factorial) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 2 * K.factorial by omega)
  obtain ⟨k, n, m, hk, hnm, he⟩ := hall _ hN
  have hle := hK K.factorial k ha hk ⟨n, m, hnm, he⟩
  exact no_small_length hk hle (x := n) (y := m) he

end Block686
