import Mathlib.NumberTheory.LSeries.Basic

theorem Conjectures.Bsd.SplitLseriesZero : (by classical exact ∀ s : ℂ, LSeries (fun _ : ℕ => (0 : ℂ)) s = 0) := by
  exact fun s => congrFun LSeries_zero s
