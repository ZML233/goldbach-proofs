import Conjectures.ArxivProblems.PointwiseThree.Detector
import Conjectures.ArxivProblems.PointwiseThree.Structure
import Conjectures.ArxivProblems.PointwiseThree.Tree
import Conjectures.ArxivProblems.PointwiseThree.Transfer

noncomputable section
open Filter
open scoped Classical
namespace Triple
end Triple

theorem Conjectures.ArxivProblems.PointwiseThree : (by
  classical
  exact
    ∀ (X : Type) [MeasurableSpace X] (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ] (T : X ≃ᵐ X), MeasureTheory.MeasurePreserving T μ μ → ∀ f g h : X → ℂ, MeasureTheory.MemLp f ⊤ μ → MeasureTheory.MemLp g ⊤ μ → MeasureTheory.MemLp h ⊤ μ → ∀ᵐ x ∂μ, ∃ L : ℂ, Filter.Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f ((⇑T)^[n] x) * g ((⇑T)^[2*n] x) * h ((⇑T)^[3*n] x)) Filter.atTop (nhds L)) := by
  exact Triple.pointwise_of_finite_jump (Triple.finite_jump Triple.local_detect Triple.structured_mean)
