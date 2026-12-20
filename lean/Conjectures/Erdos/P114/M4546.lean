import Mathlib.Tactic.IntervalCases
import Conjectures.Erdos.P114.M4311
import Conjectures.Erdos.P114.M4278
theorem part3 :
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
∀ n : ℕ, 6 ≤ n → n ≤ 7 → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1) := by
  refine fun n hn hu p hp hd => ?_
  interval_cases n
  · exact (EHP.sextic_comparison_and_equality p hp hd).1
  · exact (EHP.septic_comparison_and_equality p hp hd).1
