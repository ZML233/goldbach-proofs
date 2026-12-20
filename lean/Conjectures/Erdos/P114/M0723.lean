import Conjectures.Erdos.P114.M0027
def frozenP114 : Prop :=
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1)
theorem exactBridge : EHP.MainInequality → frozenP114 := by
  intro h
  change ∀ n : ℕ, 1 ≤ n → ∀ p : Polynomial ℂ, p.Monic → p.natDegree = n →
    EHP.length p ≤ EHP.length (EHP.model n)
  exact fun n hn p hp hd => h n p hn hp hd
theorem converseBridge : frozenP114 → EHP.MainInequality := by
  intro h n p hn hp hd
  exact h n hn p hp hd
