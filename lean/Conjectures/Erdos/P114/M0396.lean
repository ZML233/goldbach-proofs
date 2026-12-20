import Conjectures.Erdos.P114.M0388
import Conjectures.Erdos.P114.M0274
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
theorem exists_nonnegative_affine_line_deficit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ d : ℝ, 0 ≤ d ∧ Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 d) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨d, hd, hlim⟩ := exists_nonnegative_line_deficit q hq (by simpa [hdeg] using hn)
  exact ⟨d, hd, by simpa only [hdeg, heq] using hlim⟩
end EHP
