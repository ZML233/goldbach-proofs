import Mathlib.Tactic.IntervalCases
import Conjectures.Erdos.P114.M2573
import Conjectures.Erdos.P114.M2581
theorem part2 :
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
∀ n : ℕ, 4 ≤ n → n ≤ 5 → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1) := by
  refine fun n hn hu p hp hd => ?_
  interval_cases n
  · exact EHP.quartic_length_comparison p hp hd
  · exact (EHP.quintic_comparison_and_equality p hp hd).1
