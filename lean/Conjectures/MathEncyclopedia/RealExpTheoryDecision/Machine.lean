import Mathlib

/- SPDX-License-Identifier: Apache-2.0
The evaluator uses the two independent stacks of the frozen problem.
-/

namespace RealExpDecision

noncomputable section

abbrev X := ℕ → ℝ
abbrev T := X → ℝ
abbrev P := X → Prop
abbrev State := List T × List P

def run : State → ℕ → State :=
  fun (s : List T × List P) (j : ℕ) =>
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

def accepts (l : List ℕ) : Prop :=
  ((l.foldl run ([], [])).2.headD (fun _ => False)) (fun _ => 0)

end

end RealExpDecision
