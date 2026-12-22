import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748LambdaAnnihilatorData
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748CubicSearchCompact

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables : (∀ (a b : ZMod 9), (a.val + b.val) % 3 ≠ 0 →
      let c := a ^ 2 - b ^ 2
      let d := 2 * a * b - b ^ 2
      let x := c * a - d * b
      let y := c * b + d * a - d * b
      (x, y) = (1, 0) ∨ (x, y) = (-1, 0)) := by
  decide +kernel
