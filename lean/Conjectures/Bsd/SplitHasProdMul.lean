import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

theorem Conjectures.Bsd.SplitHasProdMul : (by classical exact ∀ (f g : ℕ → ℂ) (a b : ℂ), HasProd f a → HasProd g b → HasProd (fun n => f n * g n) (a * b)) := by
  exact fun f g a b hf hg => hf.mul hg
