import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Ring.Real

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/FiniteHybridCompletion.lean
section
open Filter
open scoped Topology
namespace Green17.PhaseHaar

 
theorem finiteHybrid_terminal_limit {G T : Type*} [PseudoMetricSpace G] [PseudoMetricSpace T]
    [CompleteSpace T] (g : ℕ → G) (x : ℕ → T) (f : G)
    (hg : Tendsto g atTop (𝓝 f))
    (he : ∀ n m, n ≤ m → dist (x n) (x m) = dist (g n) (g m)) :
    ∃ y : T, Tendsto x atTop (𝓝 y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff] at *
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
  refine ⟨N,fun n hn m hm => ?_⟩
  rcases le_total n m with h | h
  · rw [he n m h]
    exact hN n hn m hm
  · rw [dist_comm,he m n h]
    exact hN m hm n hn

 
theorem finiteHybrid_scalar_limit {G V : Type*} [PseudoMetricSpace G] [PseudoMetricSpace V]
    (g : ℕ → G) (f : G) (hg : Tendsto g atTop (𝓝 f))
    (hybrid terminal : ℕ → V) (z : V) (C : ℝ)
    (hz : Tendsto terminal atTop (𝓝 z))
    (he : ∀ n, dist (hybrid n) (terminal n) ≤ C * dist (g n) f) :
    Tendsto hybrid atTop (𝓝 z) := by
  have hG := tendsto_iff_dist_tendsto_zero.mp hg
  have hZ := tendsto_iff_dist_tendsto_zero.mp hz
  rw [tendsto_iff_dist_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ))
    (h := fun n => C * dist (g n) f + dist (terminal n) z)
  · exact tendsto_const_nhds
  · simpa only [mul_zero,add_zero] using (tendsto_const_nhds (x := C)).mul hG |>.add hZ
  · exact fun _ => dist_nonneg
  · intro n
    exact (dist_triangle (hybrid n) (terminal n) z).trans (add_le_add (he n) le_rfl)

end Green17.PhaseHaar
end
