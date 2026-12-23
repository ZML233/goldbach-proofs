import Mathlib
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.PairBound
import Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8.OuterMain

-- SPDX-License-Identifier: Apache-2.0

/-!
# Refutation of Erdős problem 686

ZeHua Lu, *Prime divisors of quotients of consecutive products and a problem
of Erdős*, December 22, 2026, https://doi.org/10.5281/zenodo.25519038.
Author's paper at ZEHUALU22/mathematics-research, revision
e26e46022572b1e6081d1c3fcb0303a93d725470. We use only the mathematics of
the paper. This formalization specializes the common-divisor approach to the
prime 2 and equal columns, and uses a centered comparison of finite products
for the last step. Adapted code comes from the approved Apache-2.0
Singmaster library, credited in the individual files.

The statement below is the negation of the frozen Goldbach statement.
-/

theorem Conjectures.Cuts.Refutea7ca7df8b44c0e4bbc23d8d8 :
    ¬ ((
open scoped Classical in
letI := Classical.propDecidable;
∀ N : ℕ, 2 ≤ N → ∃ k n m : ℕ, 2 ≤ k ∧ n + k ≤ m ∧
  N * (∏ i ∈ Finset.Icc 1 k, (n + i)) = ∏ i ∈ Finset.Icc 1 k, (m + i)
)) := by
  exact Block686.reduce (Paired686.bounded_of_outer Paired686.outer)
