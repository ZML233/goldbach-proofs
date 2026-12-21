import Mathlib
import Conjectures.Goldbach.ZwsAll.Final
import Main

/-
Chen representations for all even integers above two.
This proof discharges both analytic hypotheses of Zhe Wei's result using
the verified Dirichlet L-function theorem from Main.

Adapted from Zhe Wei, Character spectra and Chen representations of every even integer under GRH.
https://github.com/Higgsinos/goldbach/tree/c8c2428650c432de7b09617d66e92834a3c541fa/spectral-chen-grh
The proof is distributed under the Apache License, Version 2.0. See the repository LICENSE.
Source modules were regrouped, large tables partitioned, some terms and proofs adjusted,
and compiler limits localized for the target environment.

Four analytic modules derive from Change of Basis Project, revision 386c0473ece2a12587eaa507856d592db79d7045,
https://github.com/change-of-basis-project/prime-plus-p2-grh-4e18 .
The other five are used directly from Goldbach Proofs. The upstream acknowledgments follow.

A Kernel-Checked Finite-Range Chen-Type Theorem under GRH
Copyright 2026 Change of Basis Project

This distribution includes five Lean4 modules from Goldbach Proofs
(CGandGameEngineLearner/goldbach-proofs), revision
e06d8c0c836700282de992d9e02bc9a7bd2a370a, under the Apache License 2.0.
See ThirdParty/LICENSE and ThirdParty/ATTRIBUTION.md for the license,
contributors, upstream paths and version history.

See the module headers for the original copyright and attribution notices,
including the MIT permission notice embedded in GmDirichletZeroCount.lean.

RhSchoenfeldPsi.lean and ZetaTruncatedExplicitPsi.lean preserve notices
from Andrew V. Sutherland, James Sundstrom, Stefan Kebekus and Matteo
Cipollina. The files credit Schoenfeld's bound in Sutherland's Lean4
formalization, Prime Number Theorem And, and RHPrimeError.

The private zeta reflection lemma in PrincipalFrozen.lean adapts
the Apache 2.0 RhSchoenfeldPsi.lean, which credits RHPrimeError/Converse.
The project file preserves the copyright notices named above.

The conductor proof in CharacterCRT.lean follows the CRT approach
of BinaryShiftExceptionUnion, submitted by 归零幻想 (@zerofancy) in
Goldbach Proofs PR #4220. That module credits DFQDZZ's PR #316 and
earlier CRT work.

GmDirichletZeroCount.lean credits H. A. Helfgott's RSBounds via the
vendored copy in senamakel/schoenfeld-rh and material from the Ternary
Goldbach project by Charlie Reams and Harald Helfgott. Its source
acknowledgements also record the contributing authors, upstream projects
and original permission notices. See ThirdParty/ATTRIBUTION.md for the
revisions.

The two formulations of Dirichlet GRH follow the Apache 2.0
statements DirichletLNonvanishingRightOfHalf and PrimitiveDirichletLZerosOnLine
from lsernau/grh-lean, credited there to Levent Alpöge. The readable edition
of grh-lean carries a 2026 copyright notice from Anthropic, PBC.
This project uses GRH as a hypothesis. See ThirdParty/ATTRIBUTION.md.

The finite verification includes an adapted Apache 2.0 wheel unit-base proof
by HymnOfLight and credits the finite verification contributions of
NanachiKyubey, SomeoneKong and Hou Muyang. See ThirdParty/ATTRIBUTION.md.
-/

theorem Conjectures.Goldbach.ZwsAll : (by
  classical
  exact
    ∀ N : ℕ, 2 < N → Even N → ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
      ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ N = p + q*r)) := by
  exact SignedReflection.chen_statement
    (fun s hs h1 hz => LFunction_eq_zero_re 1 (1 : DirichletCharacter ℂ 1) s hs h1
      (by rwa [DirichletCharacter.LFunction_modOne_eq]))
    (fun f _ χ _ _ s hs h1 hz => LFunction_eq_zero_re f χ s hs h1 hz)
