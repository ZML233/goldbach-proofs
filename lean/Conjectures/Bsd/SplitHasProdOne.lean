import Mathlib

theorem Conjectures.Bsd.SplitHasProdOne : (by classical exact HasProd (fun _ : ℕ => (1 : ℂ)) 1) := by
  exact hasProd_one
