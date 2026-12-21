import Conjectures.ArxivProblems.PointwiseLinear.Detector
import Conjectures.ArxivProblems.PointwiseLinear.Structure
import Conjectures.ArxivProblems.PointwiseLinear.Tree
import Conjectures.ArxivProblems.PointwiseLinear.Transfer

noncomputable section
open Filter
open scoped Classical
namespace Multi
end Multi

theorem Conjectures.ArxivProblems.PointwiseLinear : (by
  classical
  exact
    ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasureTheory.MeasurePreserving T μ μ → ∀ d : ℕ, ∀ a : Fin d → ℤ, ∀ f : Fin d → X → ℂ, (∀ j, MeasureTheory.MemLp (f j) ⊤ μ) → ∀ᵐ x ∂μ, ∃ L : ℂ, Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ∏ j, f j (((T.toEquiv : Equiv.Perm X) ^ (a j * (n : ℤ))) x)) Filter.atTop (nhds L)) := by
  exact Multi.pointwise_of_finite_jump (fun p => Multi.finite_jump p (Multi.local_detect p) (Multi.structured_mean p))
