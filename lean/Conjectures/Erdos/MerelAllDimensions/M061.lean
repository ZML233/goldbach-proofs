import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Circuit.Cost
section
namespace Cost
variable {a b i j : ℕ}
theorem le_two_pow_of_exponent_le (h : a ≤ 2 ^ i) (e : i ≤ j) : a ≤ 2 ^ j :=
  h.trans (Nat.pow_le_pow_right two_pos e)
theorem add_le_two_pow_max_add_one (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) :
    a + b ≤ 2 ^ (max i j + 1) := by
  grw [le_two_pow_of_exponent_le h (le_max_left i j),
    le_two_pow_of_exponent_le h' (le_max_right i j), pow_succ, mul_two]
theorem log_mul (h : a ≤ 2 ^ i) (h' : b ≤ 2 ^ j) : a * b ≤ 2 ^ (i + j) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add ..).symm
theorem log_pow (h : a ≤ 2 ^ i) : a ^ j ≤ 2 ^ (i * j) :=
  (Nat.pow_le_pow_left h j).trans_eq (pow_mul ..).symm
end Cost
end
