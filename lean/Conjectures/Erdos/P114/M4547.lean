import Conjectures.Erdos.P114.M4542
theorem part4 :
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
∀ n : ℕ, 8 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1) := by
  refine fun n hn p hp hd => ?_
  exact (EHP.comparison_and_equality_of_degree_ge_8 n hn p hp hd).1
