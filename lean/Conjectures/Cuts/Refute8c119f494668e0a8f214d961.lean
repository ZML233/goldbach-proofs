import Mathlib
import Conjectures.Cuts.Refute8c119f494668e0a8f214d961.Proof

-- SPDX-License-Identifier: Apache-2.0
/- Refutation of the uniform summable window envelope for Erdős 1210.
Original formalization of a weaker divergent estimate using the construction
of Ke Yu, Admissible tuples of diameter less than k log k, Hexagon 2612.05276v1,
https://hexagonmath.org/2612.05276v1, DOI 10.5281/zenodo.25472547.
We use deterministic thinning and a geometric-series estimate for prime powers.
The prime counting input is the approved ANTPrimeDistributionPrimeNumberTheorem.
The shift into the terminal window and the contradiction are formalized here.
Frozen statement supplied by Goldbach. -/

theorem Conjectures.Cuts.Refute8c119f494668e0a8f214d961 :
    ¬ (∃ e : ℕ → ℝ, (∀ m, 0 ≤ e m) ∧ Summable e ∧ ∀ (n : ℕ) (A : Finset ℕ), (∀ a ∈ A, 1 ≤ a ∧ a < n) → (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) → ∀ m : ℕ, 1 ≤ m → m < n - 1 → (((A ∩ Finset.Ico (n - m) n).card : ℝ) - (((Finset.range (m + 1)).filter Nat.Prime).card : ℝ)) ≤ (m : ℝ) * ((m : ℝ) + 1) * e m) := by
  exact WindowPacking.no_envelope
