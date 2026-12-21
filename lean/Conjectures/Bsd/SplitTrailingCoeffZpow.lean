import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.TrailingCoefficient

theorem Conjectures.Bsd.SplitTrailingCoeffZpow : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ) (n : ℤ), MeromorphicAt f z → meromorphicTrailingCoeffAt (fun x => (f x) ^ n) z = (meromorphicTrailingCoeffAt f z) ^ n) := by
  classical
  intro f z n hf
  exact MeromorphicAt.meromorphicTrailingCoeffAt_fun_zpow (x := z) (n := n) hf
