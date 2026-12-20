import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Correct
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.TrueReflection
import Conjectures.Goldbach.OaiDec12B19Schanuel

/- SPDX-License-Identifier: Apache-2.0
Decidability of the real exponential field for the Goldbach stack language.

The compiler, primitive recursiveness and stack simulation are specific to
this encoding. The decision theorem is adapted from Evan Sinclair Smith's
Apache-2.0 formalization with OpenAI Codex, revision
1c54b50c1ae46677805bd24dca0f8018a317d6cc of evnsnclr/tarski-exponential.
See Reduction.lean for notices and license. The Schanuel bound comes from
the verified Goldbach port of OpenAI/math, family 382.
-/

theorem Conjectures.MathEncyclopedia.RealExpTheoryDecision : (by
  classical
  exact
    let X := ℕ → ℝ
    let T := X → ℝ
    let P := X → Prop
    let run := fun (s : List T × List P) (j : ℕ) =>
     let a := s.1.headD (fun _ => 0)
     let b := s.1.tail.headD (fun _ => 0)
     let p := s.2.headD (fun _ => False)
     let q := s.2.tail.headD (fun _ => False)
     let op := fun f : T => (f :: s.1.drop 2, s.2)
     match j with
     | 0 => ((fun _ => 0)::s.1,s.2)
     | 1 => ((fun _ => 1)::s.1,s.2)
     | 2 => op (fun x => a x + b x)
     | 3 => op (fun x => a x * b x)
     | 4 => ((fun x => -a x)::s.1.tail,s.2)
     | 5 => ((fun x => Real.exp (a x))::s.1.tail,s.2)
     | 6 => (s.1.drop 2,(fun x => a x ≤ b x)::s.2)
     | 7 => (s.1,(fun x => ¬ p x)::s.2.tail)
     | 8 => (s.1,(fun x => p x ∧ q x)::s.2.drop 2)
     | k+9 => if Even k then ((fun x => x (k/2))::s.1,s.2) else
        (s.1,(fun x => ∀ r : ℝ, p (Function.update x (k/2) r))::s.2.tail)
    ComputablePred (fun l : List ℕ => ((l.foldl run ([],[])).2.headD (fun _ => False)) (fun _ => 0))) := by
  apply RealExpDecision.of_decidable
  apply TarskiDC.macintyre_wilkie
  exact TarskiExponentialFunctionProblem.realSchanuelConjecture_of_schanuelConjecture
    Conjectures.Goldbach.OaiDec12B19Schanuel
