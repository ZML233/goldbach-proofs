import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748UnitClassCoordinates

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

def eisensteinResiduesNine : List EisensteinModNine :=
  (List.finRange 9).flatMap fun a => (List.finRange 9).map fun b => (a, b)

theorem mem_eisensteinResiduesNine (p : EisensteinModNine) :
    p ∈ eisensteinResiduesNine := by
  simp [eisensteinResiduesNine]

def eisensteinCoordCube (x : ℤ × ℤ) : ℤ × ℤ :=
  eisensteinCoordMul (eisensteinCoordMul x x) x

def eisensteinReduceTwentySeven (p : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 % 27, p.2 % 27)

def lambdaSearchCubes : List (ℤ × ℤ) :=
  (eisensteinResiduesNine.map fun p =>
    eisensteinReduceTwentySeven (eisensteinCoordCube (eisensteinLiftNine p))).eraseDups

theorem mem_lambdaSearchCubes (a : ℤ × ℤ) :
    a ∈ lambdaSearchCubes ↔ ∃ p : EisensteinModNine,
      eisensteinReduceTwentySeven (eisensteinCoordCube (eisensteinLiftNine p)) = a := by
  simp [lambdaSearchCubes, mem_eisensteinResiduesNine]

theorem length_lambdaSearchCubes : lambdaSearchCubes.length = 21 := by decide

end OEIS.A060748
