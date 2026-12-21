import Mathlib

theorem Conjectures.Bsd.SplitTrailingCoeffMul : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), MeromorphicAt f z → MeromorphicAt g z → meromorphicTrailingCoeffAt (fun x => f x * g x) z = meromorphicTrailingCoeffAt f z * meromorphicTrailingCoeffAt g z) := by
  intro f g z hf hg
  exact hf.meromorphicTrailingCoeffAt_fun_mul hg
