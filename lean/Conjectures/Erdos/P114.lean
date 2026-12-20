import Conjectures.Erdos.P114.M4544
import Conjectures.Erdos.P114.M4545
import Conjectures.Erdos.P114.M4546
import Conjectures.Erdos.P114.M4547
import Conjectures.Erdos.P114.M4543
-- Mathematical proof and original formalization by Teng Zhang, f40d41fa0a73b47d19f36574ed06c0fab387b5f1.
-- Port and degree partition for Erdos 114 with author permission.
theorem Conjectures.Erdos.P114 :
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1) :=
  Conjectures.Cuts.Reduce6832ad913afb614cf26c6ce0 part1 part2 part3 part4
