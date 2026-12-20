import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part101

noncomputable section WrapFile2019
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PacketSmoothCoefficients {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) where
  jacobian : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
  curvature : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4
  background : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →
    OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 →L[ℝ] ℝ
  source : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ
  jacobian_smooth : ContDiff ℝ ∞ jacobian
  curvature_smooth : ContDiff ℝ ∞ curvature
  background_smooth : ContDiff ℝ ∞ background
  source_smooth : ContDiff ℝ ∞ source
  jacobian_periodic : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => jacobian (z,x))
  curvature_periodic : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => curvature (z,x))
  background_periodic : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => background (z,x))
  source_periodic : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => source (z,x))
  exact_germs : ∀ z ∈ T, ∀ x, paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
    jacobian =ᶠ[𝓝 (z,x)] packetTransportJ (n + 1) a z₀ ∧
    curvature =ᶠ[𝓝 (z,x)] packetTransportK (n + 1) a z₀ ∧
    background =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedBackgroundHessian n a ha lam) ∧
    source =ᶠ[𝓝 (z,x)] pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedSource R h a ha κ cR cI v lam)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_packetSmoothCoefficients {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hT : IsCompact T)
    (hTreg : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    Nonempty (PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ T) := by
  obtain ⟨J,K,hJ,hK,hJp,hKp,heJK⟩ := exists_packetTransport_extensions (n + 1) a z₀ ha hz₀
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) hT hTreg
  obtain ⟨B,F,hB,hF,hBp,hFp,heBF⟩ := exists_packet_data_extensions R h a hh ha κ cR cI v hfreq lam z₀ hz₀ hT
  refine ⟨⟨J,K,B,F,hJ,hK,hB,hF,hJp,hKp,hBp,hFp,?_⟩⟩
  intro z hz x hx
  exact ⟨(heJK z hz x hx).1,(heJK z hz x hx).2,(heBF z hz x hx).1,(heBF z hz x hx).2⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2019

noncomputable section WrapFile1972
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open scoped Topology ContDiff ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_fixed_fiber_of_fourSlot (hsolve : FourSlotDirichletExistence)
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ht : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (ht' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4) :
    ∃ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiff ℝ ∞ u ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) u ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → u y = 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 → u y ≤ 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y)).PosDef) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + u w) y) =
        lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  obtain ⟨D, hn, hl, hg⟩ := exists_packet_fixed_data R h a hh ha κ cR cI v hfreq lam hlam z ht ht'
  obtain ⟨S4⟩ := hsolve (n + 2) ((Fin (n + 2) → ℝ) × (Fin (n + 2) → ℝ))
    (Option (Fin (n + 1)) → ℂ) (Fin (n + 2) ⊕ Fin (n + 2))
    (paddedLatticeSplit (OAI.Analysis.PDE.Concentration.physicalSpatialSplit (n + 1)))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D.padFourth
  let S := S4.descend D
  have hH (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3)
      (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun w => D.background w + S.u w) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun w => lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) w + S.u w) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [(hg y hy).2.1] with w hw
    rw [hw]
  refine ⟨S.u, S.smooth, S.periodic, ?_, ?_, ?_, ?_⟩
  · intro y hy
    apply S.boundary
    exact (hg y hy.le).1.eq_of_nhds.trans hy
  · intro y hy
    change S4.u (insertFourth (n + 2) y) ≤ 0
    apply S4.nonpositive
    change D.defining (dropFourth (n + 2) (insertFourth (n + 2) y)) ≤ 0
    rw [dropFourth_insertFourth]
    exact (hl y).mpr hy
  · intro y hy
    rw [← hH y hy.le]
    exact S.admissible y ((hn y).mpr hy)
  · intro y hy
    rw [← hH y hy.le, S.equation y ((hn y).mpr hy)]
    exact (hg y hy.le).2.2

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1972
