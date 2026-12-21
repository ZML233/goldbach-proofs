import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Meromorphic.Order
open scoped ENat
open Filter

theorem Conjectures.Bsd.SplitMeromorphicOrderTendstoZero : (by classical exact ∀ (f : ℂ → ℂ) (z : ℂ), MeromorphicAt f z → (Filter.Tendsto f (nhdsWithin z {z}ᶜ) (nhds 0) ↔ 0 < meromorphicOrderAt f z)) := by
  exact fun f z hf => tendsto_zero_iff_meromorphicOrderAt_pos hf
