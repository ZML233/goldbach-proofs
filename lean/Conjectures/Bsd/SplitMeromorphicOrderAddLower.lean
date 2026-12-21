import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitMeromorphicOrderAddLower : (by classical exact ∀ (f g : ℂ → ℂ) (z : ℂ), MeromorphicAt f z → MeromorphicAt g z → min (meromorphicOrderAt f z) (meromorphicOrderAt g z) ≤ meromorphicOrderAt (fun x => f x + g x) z) := by
  exact fun f g z hf hg => meromorphicOrderAt_add hf hg
