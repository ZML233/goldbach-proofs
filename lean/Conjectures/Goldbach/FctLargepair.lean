import Conjectures.Goldbach.FctLargepair.Certificates

/-
SPDX-License-Identifier: Apache-2.0
Bounds and finite certificates for the primitive equation with powers 2,j,k.
The comparison and mask arguments adapt the registered FctQuartic and
OpenAI NumberTheory Beal and OrderTriple constructions to these signatures.
All arithmetic checks use closed natural number expressions.
-/

theorem Conjectures.Goldbach.FctLargepair : (by
  classical
  exact
    let cut := fun (j k : ℕ) =>
      ∀ x y z : ℕ, 1 < x → 1 < y → 1 < z → Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
      (x^2+y^j=z^k ∨ x^2+z^k=y^j ∨ y^j+z^k=x^2) →
      max (x^2) (max (y^j) (z^k)) ≤ 902576261010649
    ∀ j k : ℕ, 5 ≤ j → j ≤ k → cut j k) := by
  exact LargePairReview.FifthMasks.finish LargePairReview.FifthMasks.wideDone LargePairReview.FifthMasks.coreDone LargePairReview.FifthMasks.edgeDone
