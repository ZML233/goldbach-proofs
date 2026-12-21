import Mathlib.NumberTheory.LSeries.Basic

theorem Conjectures.Bsd.SplitLseriesSummableIsBigO : (by classical exact ∀ (f : ℕ → ℂ) (s : ℂ), LSeriesSummable f s → Asymptotics.IsBigO Filter.atTop f (fun n : ℕ => (n : ℝ) ^ s.re)) := by
  classical
  intro f s h
  exact LSeriesSummable.isBigO_rpow h
