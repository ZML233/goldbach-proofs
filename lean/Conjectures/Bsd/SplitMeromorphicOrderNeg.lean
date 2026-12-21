import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderNeg : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), meromorphicOrderAt (fun x => - f x) z = meromorphicOrderAt f z) := by
  intro f z
  exact meromorphicOrderAt_fun_neg.symm
