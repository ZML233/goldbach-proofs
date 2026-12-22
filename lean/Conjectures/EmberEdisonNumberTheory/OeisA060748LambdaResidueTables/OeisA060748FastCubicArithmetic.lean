import Conjectures.EmberEdisonNumberTheory.OeisA060748FiniteLocalDescent.OeisA060748LambdaDivision
import Conjectures.EmberEdisonNumberTheory.OeisA060748LambdaResidueTables.OeisA060748LambdaSearchCubes

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Ember Edison number theory library.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/a060748_unconditional.md
-/

namespace OEIS.A060748

def eisensteinSearchAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

def eisensteinUniformizerPow : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => eisensteinCoordMul (eisensteinUniformizerPow n) (1, -1)

def eisensteinSearchDivisible (n : ℕ) (p : ℤ × ℤ) : Bool :=
  match n with
  | 0 => true
  | n + 1 =>
    match divideLambda p with
    | none => false
    | some q => eisensteinSearchDivisible n q

def lambdaCubicChartFast (a b c : ℤ × ℤ) (d : ℕ) : Bool :=
  let c' := eisensteinCoordMul (eisensteinUniformizerPow d) c
  lambdaSearchCubes.any fun u =>
    lambdaSearchCubes.any fun v =>
      eisensteinSearchDivisible (d + 4) (eisensteinSearchAdd (eisensteinSearchAdd (eisensteinCoordMul a u)
        (eisensteinCoordMul b v)) c')

def lambdaCubicSolubleFast (r s : Fin 3) (b c : ℤ × ℤ) : Bool :=
  let b' := eisensteinCoordMul (eisensteinUniformizerPow r.val) b
  let c' := eisensteinCoordMul (eisensteinUniformizerPow s.val) c
  lambdaCubicChartFast b' c' (1, 0) 0 || (lambdaCubicChartFast (1, 0) c' b r.val || lambdaCubicChartFast (1, 0) b' c s.val)

def lambdaClassCubicSolubleFast (m b : LambdaClass) : Bool :=
  let c := lambdaClassSub m b
  lambdaCubicSolubleFast b.1 c.1
    (eisensteinLiftNine (lambdaUnitRep b.2)) (eisensteinLiftNine (lambdaUnitRep c.2))

end OEIS.A060748
