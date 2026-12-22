import Mathlib
import Conjectures.Goldbach.ZwsEffective.Middle

/-
Explicit central Chen lower bound for every even target above 100000.

Reuses the verified central interval analysis and the analytic theorems
of Main through ZwsAllSpectral. Finite blocks up to 1,319,000,000 include
a lower bound on the multiplicity of distinct first summands.
Eight supplementary residue certificates restore the quantitative bounds
for logarithms from 28 through 35. On the remaining middle interval we use a centered residue estimate
and an adjusted reflected sum. Both endpoints are included.

Analytic and finite arguments adapt Zhe Wei, Higgsinos/goldbach,
spectral-chen-grh/Proof at c8c2428650c432de7b09617d66e92834a3c541fa
and spectral-chen-grh-v2/Proof/Second/Frames at
703156dfeb188208565562c46b77f446c3f0462a.
See the repository LICENSE for Apache-2.0 terms. Additional source
history is recorded in ZwsAll.lean and ZwsAllSpectral.lean.
-/

theorem Conjectures.Goldbach.ZwsEffective : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    ∀ N : ℕ, 100000 < N → Even N → (N : ℝ) / (74 * Real.log N ^ 2) < (R N : ℝ)) := by
  exact ChenLoghat.middle_effective
