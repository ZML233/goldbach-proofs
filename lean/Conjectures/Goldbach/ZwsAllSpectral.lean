import Mathlib
import Conjectures.Goldbach.ZwsAllSpectral.LoghatPositiveFinal

/-
Central Chen representations in the middle half of an even target, with a
prime summand coprime to the target and a prime or semiprime complement.

Portions of the analytic and finite proofs adapt Zhe Wei,
Character spectra and Chen representations of every even integer under GRH,
https://github.com/Higgsinos/goldbach
spectral-chen-grh/Proof at c8c2428650c432de7b09617d66e92834a3c541fa
and spectral-chen-grh-v2/Proof/Second/Frames at
703156dfeb188208565562c46b77f446c3f0462a.
Distributed under Apache License 2.0, see the repository LICENSE.
Further provenance for the imported modules is recorded in ZwsAll.lean.
This adaptation uses the verified Dirichlet L-function result in Main.

Modifications include the central interval and its spectral identity,
finite coverings by prime pairs, sieve and reflected estimates, variable
truncations, numerical certificates with checked remaining errors, and
rearrangement and compression of the proof modules. All numerical data
and interval transitions are verified in the proof.
-/

theorem Conjectures.Goldbach.ZwsAllSpectral : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let J := fun m : ℕ => if P m then (1 : ℝ) else 0
    let D := fun m : ℕ => if m.Prime then (1 : ℝ) else 0
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let W := fun (J : ℕ → ℝ) (χ : DirichletCharacter ℂ N) =>
      ∑ m ∈ I N, (J m : ℂ) * star (χ m)
    0 < (∑ χ : DirichletCharacter ℂ N, χ (-1)*W J χ*star (W D χ)).re) := by
  exact ChenLoghat.middle_all
