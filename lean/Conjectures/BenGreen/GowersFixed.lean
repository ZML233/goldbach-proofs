import Mathlib
import Conjectures.BenGreen.GowersFixed.Finite

-- SPDX-License-Identifier: Apache-2.0

/-!
Polynomial inverse theorem over prime fields of high characteristic.

The degree induction in BGFixed.assemble starts at the quadratic phase bound.
At each subsequent step, BGFixed.step_of_fit extracts multilinear twists of
derivatives, fits an affine family, symmetrizes, and integrates on the diagonal.
The exponents in the fitting estimates are chosen before the dimension.

The principal tensor argument is BGFixed.Tensor.all_orders. It uses independence
on collections of supports and successive projections to halve the rank on a
subspace. BGFixed.Tensor.finite_capture transfers this result to the prime-field
spaces in the statement. BGFixed.Chart.refinements then supplies the tests for
BGFixed.Fit.all_probes.

Sources and related arguments:
* Hexagon 2612.01742v1, Polynomial inverse theorems for the Gowers norms over
  prime fields of high characteristic, especially the induction and common factors.
* Q. Chen and K. Ye, arXiv:2611.30721, on partition rank and analytic rank.
* L. Milićević, arXiv:2512.14529, on dense multilinear varieties.
* D. Arisan, Hexagon 2612.03159v2, Section 4, on independence of factors.
* The supplied GowersFixedBase.lean and the verified BenGreen modules imported
  below the entry point, in particular U4Quadratic, U4Transfer.QuadLift
  and U4Lower.PolyDeg. The rank argument generalizes ideas from U4Rank.
-/

theorem Conjectures.BenGreen.GowersFixed : (by
  classical
  exact
    ∀ s : ℕ, 3 ≤ s → ∀ (p : ℕ) [Fact p.Prime], s < p → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (f : (Fin n → ZMod p) → ℂ), (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (s+1) → (Fin n → ZMod p) => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(s+1)) ≤ ((((p:ℂ)^n)^(s+2))⁻¹ * ∑ x : (Fin n → ZMod p), ∑ h : Fin (s+1) → (Fin n → ZMod p), D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ s ∧ c*δ^C ≤ ‖(1/(p^n : ℂ)) * ∑ x : (Fin n → ZMod p), f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  exact BGFixed.Tensor.fixed
