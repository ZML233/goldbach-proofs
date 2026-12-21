import Mathlib

theorem Conjectures.Bsd.SplitTrailingCoeffProd : (by classical exact ∀ (f : ℕ → ℂ → ℂ) (z : ℂ) (n : ℕ), (∀ i < n, MeromorphicAt (f i) z) → meromorphicTrailingCoeffAt (fun x => Finset.prod (Finset.range n) (fun i => f i x)) z = Finset.prod (Finset.range n) (fun i => meromorphicTrailingCoeffAt (f i) z)) := by
  intro f z n hn
  exact meromorphicTrailingCoeffAt_fun_prod (fun i hi => hn i (Finset.mem_range.1 hi))
