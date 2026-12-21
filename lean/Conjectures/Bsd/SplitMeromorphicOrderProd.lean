import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Meromorphic.TrailingCoefficient
import Mathlib.NumberTheory.LSeries.Linearity

open scoped ENat

theorem Conjectures.Bsd.SplitMeromorphicOrderProd : (by classical exact ∀ (f : ℕ → ℂ → ℂ) (z : ℂ) (n : ℕ), (∀ i < n, MeromorphicAt (f i) z) → meromorphicOrderAt (fun x => Finset.prod (Finset.range n) (fun i => f i x)) z = Finset.sum (Finset.range n) (fun i => meromorphicOrderAt (f i) z)) := by
  intro f z n hf
  exact meromorphicOrderAt_fun_prod (f := f) (s := Finset.range n)
    (fun i hi => hf i (Finset.mem_range.mp hi))
