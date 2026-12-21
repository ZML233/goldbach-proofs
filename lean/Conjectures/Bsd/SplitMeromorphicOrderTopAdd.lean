import Mathlib

theorem Conjectures.Bsd.SplitMeromorphicOrderTopAdd : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), meromorphicOrderAt f z = ⊤ → meromorphicOrderAt (fun x => f x + g x) z = meromorphicOrderAt g z) := by
  classical
  intro f g z h
  exact meromorphicOrderAt_add_of_top_left h
