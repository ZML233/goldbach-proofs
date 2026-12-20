import Mathlib.Tactic.IntervalCases
import Conjectures.Erdos.P114.M0746
import Conjectures.Erdos.P114.M0734
open Polynomial P114Bridge
theorem part1 :
letI := Classical.propDecidable;
open Polynomial MeasureTheory Filter in
let lemniscate (p : ℂ[X]) : Set ℂ := {z | ‖p.eval z‖ = 1};
let lemniscateLength (p : ℂ[X]) : ENNReal := μH[1] (lemniscate p);
∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∀ p : ℂ[X], p.Monic → p.natDegree = n →
      lemniscateLength p ≤ lemniscateLength (X ^ n - 1) := by
  refine fun n hn hu p hp hd => ?_
  interval_cases n
  · exact (degree_one p hp hd).le
  · obtain ⟨q, hqm, hqdeg, hle, hcircle⟩ := applyZhangH1 2 (by decide) p hp hd
    obtain ⟨v, hv, hcrit⟩ := common_of_degree_two q hqdeg hcircle
    obtain ⟨a, ha⟩ := unique_critical_value q hqm (by omega) v hcrit
    rw [hqdeg, ← sub_neg_eq_add, ← C_neg] at ha
    rw [ha, model_orbit_eq 2 (by decide) a (-v) (by simpa only [norm_neg] using hv)] at hle
    exact hle
  · exact EHP.cubic_length_comparison p hp hd
