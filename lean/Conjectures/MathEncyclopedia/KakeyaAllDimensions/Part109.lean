import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part107
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part108

noncomputable section WrapFile1964
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem nonempty_sector_solution_of_physical {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)) (h L : ℝ)
    (hh : 0 < h)
    (s : Finset (Fin (n+2) → ℤ)) (φ : Space (n+2) → ℂ)
    (hpos : ∀ k ∈ s, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k))
    (f : UnitAddTorus (Fin (n+2)) → ℂ)
    (hsolve : ∀ (κ cR cI : s → ℝ) (v : s → Fin (n+1) → ℝ),
      (∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
        (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100) →
      Nonempty (OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R.toContinuousLinearEquiv h (h*L) κ cR cI v
        (OAI.Analysis.PDE.Concentration.largeBackground (n+1) h))) :
    Nonempty (OAI.Analysis.PDE.Concentration.SectorPolynomialSolution R h L s φ f) := by
  dsimp only [OAI.Analysis.PDE.Concentration.SectorPolynomialSolution]
  apply hsolve
  intro j i
  refine ⟨j.val i,?_⟩
  exact sector_frequency_quantized R j.val
    (sector_frequency_positive R hh j.val (hpos j.val j.property)) i

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1964

noncomputable section WrapFile2042
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_physicalPacketSolution
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (hsmall : a ≤ 1/4)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam) :
    Nonempty (OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R h a κ cR cI v lam) := by
  obtain ⟨S⟩ := nonempty_packetSolutionFamily R h a hh ha κ cR cI v hfreq lam hlam
    packetParameterOne (packetParameterOne_mem_annulus hsmall)
  apply S.nonempty_physicalPacketSolution_of_local_smooth R h a hh ha κ cR cI v
    hfreq lam hlam
  intro p hp hx
  exact S.local_smooth_representative hh hfreq hp hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem positive_packet_solvability (n : ℕ) : PositivePacketSolvability n := by
  intro R h L hh hL hsmall s φ hpos f
  apply nonempty_sector_solution_of_physical R h L hh s φ hpos f
  intro κ cR cI v hfreq
  exact nonempty_physicalPacketSolution R.toContinuousLinearEquiv h (h*L) hh
    (mul_pos hh (lt_of_lt_of_le zero_lt_one hL)) hsmall κ cR cI v hfreq
    (OAI.Analysis.PDE.Concentration.largeBackground (n+1) h) (OAI.Analysis.PDE.Concentration.largeBackground_pos (n+1) hh)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2042

noncomputable section WrapFile2043
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmic_refinement : LogarithmicRefinement :=
  WavePackets.logarithmicRefinement_of_packet_solvability WavePackets.positive_packet_solvability

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclidean_local_smoothing : EuclideanLocalSmoothing :=
  euclideanLocalSmoothing_of_logarithmicRefinement logarithmic_refinement

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmic_sobolev : LogarithmicSobolev :=
  logarithmicSobolev_of_logarithmicRefinement logarithmic_refinement

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile2043
