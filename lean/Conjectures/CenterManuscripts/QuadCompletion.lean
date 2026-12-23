import Mathlib.Tactic.LinearCombination

theorem Conjectures.CenterManuscripts.QuadCompletion : (by
  classical
  exact ∀ (R : Type) [CommRing R] (F G P T : R), T^2=F*G+P → F*(F+G+2*T)+P=(F+T)^2 ∧ F*(F+G-2*T)+P=(F-T)^2 ∧ G*(F+G+2*T)+P=(G+T)^2 ∧ G*(F+G-2*T)+P=(G-T)^2 ∧ (F+G+2*T)*(F+G-2*T)+P=(F-G)^2-3*P) := by
  intro R _ F G P T h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h
  · linear_combination -4 * h
