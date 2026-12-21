import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order

theorem Conjectures.Bsd.SplitMeromorphicOrderMul : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), MeromorphicAt f z → MeromorphicAt g z → meromorphicOrderAt (f * g) z = meromorphicOrderAt f z + meromorphicOrderAt g z) := by
  classical
  intro f g z hf hg
  exact meromorphicOrderAt_mul hf hg
