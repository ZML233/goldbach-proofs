import Conjectures.BenGreen.BinaryStepCount.Pack068

/-
SPDX-License-Identifier: Apache-2.0
Proof by Asad Shahab, Ben Green Problem 17(ii), PALOMAR-2026-12-19-000127.
Source https://github.com/Asad-Shahab/math-results/tree/939ea440413087d82d4a1e3d37fd63052e3dfc2b
Definitions from Formal Conjectures, revision 9097e2f90e66.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0. You may not use this file except
in compliance with that license. See the license for the specific language
governing permissions and limitations.
See LICENSE at the repository root and https://www.apache.org/licenses/LICENSE-2.0.
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
Adapted for the frozen counting statement. The original modules have been
grouped, their section scopes restored and their proofs ported to version 4.36.0.
The constant and dimension cutoff may depend on the density. We count ordered
pairs with nonzero binary step, using the original definitions verbatim.
-/

theorem Conjectures.BenGreen.BinaryStepCount : (by
  classical
  exact
    ∀ α : ℝ, 0 < α → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset (Fin n → ZMod 3), α*3^n ≤ (A.card : ℝ) → let R := fun x d : Fin n → ZMod 3 => d ≠ 0 ∧ (∀ i, d i = 0 ∨ d i = 1) ∧ x ∈ A ∧ x + d ∈ A ∧ x + (2 : ℕ) • d ∈ A
    c*6^n ≤ (Nat.card {p : (Fin n → ZMod 3) × (Fin n → ZMod 3) // R p.1 p.2} : ℝ)) := by
  exact Green17.fixedDensityCounting
