import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part104
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part105
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part106

noncomputable section WrapFile2020
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PacketFlowFields (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r) (U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (α : ℝ) where
  analytic : OAI.Analysis.PDE.Schauder.ParameterJetFields r α (U ×ˢ {t : T | ‖t‖ < D.radius}) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
  jacobian_value : ∀ p ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.jacobian p) x = flowJacobian D.map A.jacobian (p,x)
  curvature_value : ∀ p ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.curvature p) x = flowCurvature D.map A.jacobian A.curvature (p,x)
  background_value : ∀ p ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.background p) x = flowPullback D.map A.background (p,x)
  source_value : ∀ p ∈ U ×ˢ {t : T | ‖t‖ < D.radius}, ∀ x : {x | r x ≤ 0},
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.source p) x = flowPullback D.map A.source (p,x)

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_packetFlowFields
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    {K : Set (Option (Fin (n + 1)) → ℂ)} (hK : IsCompact K)
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hbounded : ∀ x, r x ≤ 0 → ((paddedPhysicalSplit (n + 1)) x).2 ∈ K)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hU : IsOpen U) : Nonempty (PacketFlowFields A D U α) := by
  obtain ⟨F,hJ,hK,hB,hF⟩ := exists_flow_parameterJetFields D hK hr hrp hbounded hα hα1 hU
    A.jacobian A.curvature A.background A.source A.jacobian_smooth A.curvature_smooth
    A.background_smooth A.source_smooth A.jacobian_periodic A.curvature_periodic
    A.background_periodic A.source_periodic
  exact ⟨⟨F,hJ,hK,hB,hF⟩⟩

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketFlowFields.base_values
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (hzU : z₀ ∈ U) (hzC : z₀ ∈ C) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (hrl : ∀ x, r x ≤ 0 → paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (x : {x | r x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.jacobian (z₀,0)) x = ContinuousLinearMap.id ℝ _ ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.curvature (z₀,0)) x = 0 ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z₀,0)) x =
      fderiv ℝ (fderiv ℝ (fun y => packetPaddedBackground n a ha lam (z₀,y))) x ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z₀,0)) x = packetPaddedSource R h a ha κ cR cI v lam (z₀,x) := by
  have hp : (z₀,(0:T)) ∈ U ×ˢ {t : T | ‖t‖ < D.radius} :=
    ⟨hzU,by simpa only [Set.mem_ofPred_eq,norm_zero] using D.radius_pos⟩
  have h := A.exact_germs z₀ hzC x (hrl x x.property)
  refine ⟨?_,?_,?_,?_⟩
  · rw [F.jacobian_value _ hp,flowJacobian_zero D.at_zero,h.1.eq_of_nhds]
    exact packetTransportJ_base (n + 1) a z₀ ha hz₀ (hrl x x.property)
  · rw [F.curvature_value _ hp,flowCurvature_zero D.at_zero,h.2.1.eq_of_nhds]
    exact packetTransportK_base (n + 1) a z₀ ha hz₀ (hrl x x.property)
  · rw [F.background_value _ hp,flowPullback_zero D.at_zero,h.2.2.1.eq_of_nhds]
    rw [pullPhysicalCoefficient_base (n + 1) a z₀ ha hz₀ _ (hrl x x.property)]
    rfl
  · rw [F.source_value _ hp,flowPullback_zero D.at_zero,h.2.2.2.eq_of_nhds]
    exact pullPhysicalCoefficient_base (n + 1) a z₀ ha hz₀ _ (hrl x x.property)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2020

noncomputable section WrapFile2030
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Matrix.Norms.Elementwise

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketFlowFields.inverse_coefficient_values
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius})
    (x : {x | r x ≤ 0}) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4))
    (hmap : D.map (t,x) = paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y)
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.jacobian (z,t)) x = fderiv ℝ (packetFlowInverse D a z₀ z t) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.curvature (z,t)) x = fderiv ℝ (fderiv ℝ (packetFlowInverse D a z₀ z t)) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z,t)) x =
      fderiv ℝ (fderiv ℝ (fun y => packetPaddedBackground n a ha lam (z,y))) y ∧
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z,t)) x = packetPaddedSource R h a ha κ cR cI v lam (z,y) := by
  let Ψ := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  have hbase : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (D.map (t,x)) ≤ 0 := by
    rw [hmap,paddedPhysicalTransport_defining (n + 1) a _ _ ha hz₀ hy]
    exact hy
  have hback : paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z)
      (D.map (t,x)) = y := by
    rw [hmap]
    exact paddedPhysicalTransport_inverse (n + 1) a _ _ ha hz hz₀ hy
  have he := A.exact_germs z hzC (D.map (t,x)) hbase
  have hj : A.jacobian (z,D.map (t,x)) = fderiv ℝ Ψ y := by
    rw [he.1.eq_of_nhds]
    simp only [packetTransportJ,physicalTransportJ,hback]
    rfl
  have hk : A.curvature (z,D.map (t,x)) = fderiv ℝ (fderiv ℝ Ψ) y := by
    rw [he.2.1.eq_of_nhds]
    simp only [packetTransportK,physicalTransportK,hback]
    rfl
  have hi : ContDiffAt ℝ 2 (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily D.map t) (D.map (t,x)) :=
    (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiff_inverseFamily_slice (U := {s : T | ‖s‖ < D.radius})
      (Φ := D.map) D.inverse_smooth hp.2).contDiffAt.of_le (by norm_num)
  have hΨ : ContDiffAt ℝ 2 Ψ y :=
    (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy).of_le (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · rw [F.jacobian_value _ hp]
    exact flowJacobian_eq_fderiv D.map Ψ A.jacobian z t x y hmap.symm hi hΨ hj
  · rw [F.curvature_value _ hp]
    exact flowCurvature_eq_second_fderiv D.map Ψ A.jacobian A.curvature z t x y hmap.symm hi hΨ hj hk
  · rw [F.background_value _ hp]
    change A.background (z,D.map (t,x)) = _
    rw [he.2.2.1.eq_of_nhds]
    simp only [pullPhysicalCoefficient,hback,packetPaddedBackgroundHessian]
  · rw [F.source_value _ hp]
    change A.source (z,D.map (t,x)) = _
    rw [he.2.2.2.eq_of_nhds]
    simp only [pullPhysicalCoefficient,hback]

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2030

noncomputable section WrapFile2032
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
open scoped OAI.Analysis.PDE.Schauder.Inst_latticeJetsDualGroup OAI.Analysis.PDE.Schauder.Inst_latticeJetsDualSpace OAI.Analysis.PDE.Schauder.Inst_latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.Inst_latticeJetsSecondSpace

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketFlowFields.hessianField_eq_packetFlowPushback
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    let x := packetFlowInverse D a z₀ z t y
    let hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.hessianField J hα ((z,t),w)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y := by
  dsimp only
  have hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
  have he := F.inverse_coefficient_values hz₀ hz hzC hp ⟨_,hx.le⟩ y
    (packetFlowInverse_map D a z₀ z hp.2 y) hy.le
  apply F.analytic.hessianField_eq_local_pushback J hα hr (z,t) w
    (fun y => packetPaddedBackground n a ha lam (z,y)) (packetFlowInverse D a z₀ z t)
    _ y hx
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  · exact (contDiffAt_packetFlowInverse D a ha z₀ z hz hp.2 hy.le).of_le (by norm_num)
  · rfl
  · exact he.2.2.1
  · exact he.1
  · exact he.2.1

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketFlowFields.packetFlowPushback_equation
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hzero : F.analytic.periodicOperator J hrp hα ((z,t),w) = 0)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y) =
      packetPaddedSource R h a ha κ cR cI v lam (z,y) := by
  have hx := packetFlowInverse_into_domain D a ha z₀ z hz₀ hp.2 hrd hy
  have he := F.inverse_coefficient_values hz₀ hz hzC hp ⟨_,hx.le⟩ y
    (packetFlowInverse_map D a z₀ z hp.2 y) hy.le
  exact (F.analytic.local_pushback_equation J hα hrp hp w hzero _ _ _ y
    (F.hessianField_eq_packetFlowPushback J hα hr hrd hz₀ hz hzC hp w hy)).trans he.2.2.2

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketFlowFields.packetFlowPushback_positive
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y)).PosDef := by
  exact F.analytic.local_pushback_positive J hα (z,t) w hpos _ _ _ y
    (contDiffAt_packetFlowPushback D hr a ha lam z₀ z hz₀ hz hp.2 hrd w hy)
    (F.hessianField_eq_packetFlowPushback J hα hr hrd hz₀ hz hzC hp w hy)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2032

noncomputable section WrapFile2033
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

omit [CompleteSpace T] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketFlowFields.packetFlowPushback_identified
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r} (F : PacketFlowFields A D U α)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hzC : z ∈ C) {t : T}
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius}) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hzero : F.analytic.periodicOperator J hrp hα ((z,t),w) = 0)
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    {D' : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))}
    (S : PeriodicQuaternionicSolution D')
    (hDd : ∀ y, D'.defining y < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0)
    (hDc : ∀ y, D'.defining y ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0)
    (hB : D'.background = fun y => packetPaddedBackground n a ha lam (z,y))
    (hF : D'.density = fun y => packetPaddedSource R h a ha κ cR cI v lam (z,y)) :
    ∀ y, D'.defining y ≤ 0 →
      packetFlowPushback D a ha lam z₀ z t w y = D'.background y + S.u y := by
  have hu : ContDiffOn ℝ 2 (packetFlowPushback D a ha lam z₀ z t w) {y | D'.defining y < 0} := by
    intro y hy
    exact (contDiffAt_packetFlowPushback D hr a ha lam z₀ z hz₀ hz hp.2 hrd w
      ((hDd y).mp hy)).contDiffWithinAt
  have huc : ContinuousOn (packetFlowPushback D a ha lam z₀ z t w) {y | D'.defining y ≤ 0} :=
    (continuousOn_packetFlowPushback D a ha lam z₀ z hz₀ hz hp.2 hrc w).mono
      (fun y hy => (hDc y).mp hy)
  have hpositive : ∀ y, D'.defining y < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y)).PosDef :=
    fun y hy => F.packetFlowPushback_positive J hα hr hrd hz₀ hz hzC hp w hpos ((hDd y).mp hy)
  have he : ∀ y, D'.defining y < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetFlowPushback D a ha lam z₀ z t w) y) = D'.density y := by
    intro y hy
    rw [hF]
    exact F.packetFlowPushback_equation J hα hr hrp hrd hz₀ hz hzC hp w hzero ((hDd y).mp hy)
  apply OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice D'.dimension (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D'.compact
    hu ((D'.background_smooth.add S.smooth).of_le (by simp)).contDiffOn
    (D'.defining_smooth.of_le (by simp)) huc
    (D'.background_smooth.add S.smooth).continuous.continuousOn D'.bounded
    D'.defining_periodic (packetFlowPushback_periodic D a ha lam z₀ z hp.2 w)
    (D'.background_periodic.add S.periodic)
    (fun y hy => D'.defining_positive y hy.le) hpositive S.admissible
    (fun y hy => (he y hy).trans (S.equation y hy).symm)
  intro y hy
  have hphy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 := by
    refine le_antisymm ((hDc y).mp hy.le) (le_of_not_gt ?_)
    intro hn
    have hdy := (hDd y).mpr hn
    linarith
  rw [packetFlowPushback_boundary D a ha lam z₀ z hz₀ hp.2 hrd hrc w hphy,
    S.boundary y hy,add_zero,hB]

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2033

noncomputable section WrapFile2034
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ}

omit [CompleteSpace T] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.referenceValue_eq_of_packet_flow_branch
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {α : ℝ} {U C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    {A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C}
    {D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (S.data z₀).defining} (F : PacketFlowFields A D U α)
    {hΩK : {x | (S.data z₀).defining x < 0} ⊆ {x | (S.data z₀).defining x ≤ 0}}
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))
    (hα : 0 ≤ α) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {t : T}
    (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) (hzC : z ∈ C)
    (hp : (z,t) ∈ U ×ˢ {t : T | ‖t‖ < D.radius})
    (w : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α)
      (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))
    (hzero : F.analytic.periodicOperator J (S.data z₀).defining_periodic hα ((z,t),w) = 0)
    (hpos : F.analytic.PositiveAt J hα ((z,t),w))
    (x : {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) | (S.data z₀).defining x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val x = S.referenceValue z₀ (z,D.map (t,x)) := by
  have hxD : (S.data z₀).defining (D.map (t,x)) ≤ 0 :=
    (D.closed_domain t hp.2 x).mpr x.property
  have hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (D.map (t,x)) ≤ 0 :=
    ((S.physical z₀ hz₀).closed _).mp hxD
  let y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
    (OAI.Analysis.PDE.Green.energyComplexTime z) (D.map (t,x))
  have hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 :=
    (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx
  have hv := F.packetFlowPushback_identified J hα (S.data z₀).defining_smooth.continuous
    (S.data z₀).defining_periodic (S.physical z₀ hz₀).interior
    (S.physical z₀ hz₀).closed hz₀.1.le hz.1.le hzC hp w hzero hpos (S.solution z)
    (S.physical z hz).interior (S.physical z hz).closed
    (S.physical z hz).background (S.physical z hz).density
    y (((S.physical z hz).closed y).mpr hy)
  rw [(S.physical z hz).background] at hv
  change packetPaddedBackground n a ha lam (z,y) +
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val) (packetFlowInverse D a z₀ z t y) =
      packetPaddedBackground n a ha lam (z,y) + (S.solution z).u y at hv
  have hinv : packetFlowInverse D a z₀ z t y = x := by
    apply (D.bijective t hp.2).injective
    exact (packetFlowInverse_map D a z₀ z (t := t) hp.2 y).trans
      (paddedPhysicalTransport_inverse (n + 1) a _ _ ha hz₀.1.le hz.1.le hx)
  rw [hinv,OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (x := (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4))) _ x.property] at hv
  exact add_left_cancel hv

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2034

noncomputable section WrapFile2035
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Topology

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ}
open scoped OAI.Analysis.PDE.Schauder.Inst_latticeJetsDualGroup OAI.Analysis.PDE.Schauder.Inst_latticeJetsDualSpace OAI.Analysis.PDE.Schauder.Inst_latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.Inst_latticeJetsSecondSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.hasJointGeometricSolutionFamiliesAt
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hΩK : {x | (S.data z₀).defining x < 0} ⊆ {x | (S.data z₀).defining x ≤ 0}) :
    OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (S.data z₀).defining
      (S.referenceValue z₀) hΩK α z₀ := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hz₀)
  have hρ : 0 < δ / 2 := half_pos hδ
  have hclosed : closedBall z₀ (δ / 2) ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    (closedBall_subset_ball (by linarith)).trans hsub
  obtain ⟨A⟩ := nonempty_packetSmoothCoefficients R h a hh ha κ cR cI v hfreq lam z₀ hz₀.1.le
    (isCompact_closedBall z₀ (δ / 2)) (fun z hz => (hclosed hz).1.le)
  obtain ⟨J⟩ := OAI.Analysis.PDE.Schauder.nonempty_latticeJetLifts (by omega : 0 < n + 2) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
    (S.data z₀).compact (S.data z₀).defining_smooth (S.data z₀).defining_periodic
    (S.data z₀).bounded (S.data z₀).regular hΩK hα hα1.le
  intro D
  obtain ⟨F⟩ := nonempty_packetFlowFields A D (S.data z₀).compact
    (S.data z₀).defining_smooth.continuous (S.data z₀).defining_periodic
    (S.data z₀).bounded hα.le hα1.le (isOpen_ball (x := z₀) (ε := δ / 2))
  have hp₀ : (z₀,(0:T)) ∈ ball z₀ (δ/2) ×ˢ {t : T | ‖t‖ < D.radius} :=
    ⟨mem_ball_self hρ,by simpa only [norm_zero,Set.mem_ofPred_eq] using D.radius_pos⟩
  have hrl : ∀ x, (S.data z₀).defining x ≤ 0 →
      paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 :=
    fun x hx => ((S.physical z₀ hz₀).closed x).mp hx
  obtain ⟨x,hx⟩ := paddedPhysicalDefining_nonempty (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀.1.le
  let : Nonempty {x | (S.data z₀).defining x ≤ 0} :=
    ⟨⟨x,((S.physical z₀ hz₀).closed x).mpr hx⟩⟩
  have hb := F.base_values (mem_ball_self hρ) (mem_closedBall_self hρ.le) hz₀.1.le hrl
  have hB : ∀ x : {x | (S.data z₀).defining x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.background (z₀,0)) x =
        fderiv ℝ (fderiv ℝ (S.data z₀).background) x := by
    intro x
    rw [(S.physical z₀ hz₀).background]
    exact (hb x).2.2.1
  have hF : ∀ x : {x | (S.data z₀).defining x ≤ 0},
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (F.analytic.source (z₀,0)) x = (S.data z₀).density x := by
    intro x
    rw [(S.physical z₀ hz₀).density]
    exact (hb x).2.2.2
  obtain ⟨w,W,hW,hW₀,hWsub,hw,_,hsolve⟩ := (S.solution z₀).exists_positive_parameter_family
    F.analytic J hα hα1 (isOpen_ball.prod (isOpen_lt continuous_norm continuous_const)) hp₀
    (fun x => (hb x).1) (fun x => (hb x).2.1) hB hF
  let inc := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))).subtypeL
  refine ⟨fun p => inc (w p),W,hW,hW₀,inc.contDiff.comp_contDiffOn hw,?_⟩
  filter_upwards [hW.mem_nhds hW₀] with p hp
  intro x
  exact S.referenceValue_eq_of_packet_flow_branch hz₀ F J hα.le
    (hclosed (ball_subset_closedBall (hWsub hp).1))
    (ball_subset_closedBall (hWsub hp).1) (hWsub hp) (w p)
    (hsolve p hp).1 (hsolve p hp).2 x

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2035

noncomputable section WrapFile2039
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped Topology ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n+1) → ℝ} {lam : ℝ}
variable (S : PaddedSolutionFamily (n+1) a
  (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
  (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
  (hh : 0 < h)
  (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
    (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
include hh hfreq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.referenceValue_joint_contDiffAt_self
    {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0) :
    ContDiffAt ℝ ∞ (S.referenceValue z) (z,x) := by
  have hΩK : {y | (S.data z).defining y < 0} ⊆ {y | (S.data z).defining y ≤ 0} := by
    intro y hy
    exact show (S.data z).defining y ≤ 0 from (show (S.data z).defining y < 0 from hy).le
  have hc := S.hasJointGeometricSolutionFamiliesAt (T := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)) hh hfreq hz
    (α := 1/2) (by norm_num) (by norm_num) hΩK
  exact hc.joint_contDiffAt_interior (S.data z).defining_smooth.continuous
    (S.data z).defining_periodic (((S.physical z hz).interior x).mpr hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.physicalValue_joint_contDiffAt_interior
    {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0) :
    ContDiffAt ℝ ∞ S.physicalValue (z,x) := by
  let H : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) := fun p =>
    (p.1,paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) (OAI.Analysis.PDE.Green.energyComplexTime z) p.2)
  have hc : ContDiff ℝ ∞ (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
    ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
  have hcomp := (contDiffAt_paddedPhysicalTransport_reverse_joint (n+1) a
    (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz.1.le hx.le).comp (z,x) hc.contDiffAt
  have hH : ContDiffAt ℝ ∞ H (z,x) := contDiffAt_fst.prodMk hcomp
  have hHself : H (z,x) = (z,x) := by
    dsimp only [H]
    rw [paddedPhysicalTransport_self (n+1) a _ ha hz.1.le hx.le]
  have hs : ContDiffAt ℝ ∞ (S.referenceValue z) (H (z,x)) := by
    rw [hHself]
    exact S.referenceValue_joint_contDiffAt_self hh hfreq hz hx
  apply (hs.comp (z,x) hH).congr_of_eventuallyEq
  have hnear : ∀ᶠ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) in 𝓝 (z,x),
      paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 < 0 :=
    (contDiffAt_paddedPhysicalDefining_joint (n+1) a ha (z,x) hz.1.le hx.le).continuousAt
      |>.eventually_lt continuousAt_const hx
  have hznear : ∀ᶠ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) in 𝓝 (z,x), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    continuous_fst.continuousAt.preimage_mem_nhds (OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a |>.mem_nhds hz)
  filter_upwards [hnear,hznear] with p hp hpz
  exact (S.referenceValue_inverse ha hz.1.le hpz.1.le hp.le).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.referenceValue_joint_contDiffAt_interior
    {z₀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)} (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0) :
    ContDiffAt ℝ ∞ (S.referenceValue z₀) (z,x) := by
  let y := paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x
  have hy : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
    dsimp only [y]
    rwa [paddedPhysicalTransport_defining (n+1) a _ _ ha hz.1.le hx.le]
  have hc : ContDiff ℝ ∞ (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
    ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
  have hcomp := (contDiffAt_paddedPhysicalTransport_joint (n+1) a
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz₀.1.le hx.le).comp (z,x) hc.contDiffAt
  have hH : ContDiffAt ℝ ∞ (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) =>
      (p.1,paddedPhysicalTransport (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2))
      (z,x) := contDiffAt_fst.prodMk hcomp
  exact (S.physicalValue_joint_contDiffAt_interior hh hfreq hz hy).comp (z,x) hH

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.local_physical_interior_representative
    {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0) :
    ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)), IsOpen O ∧ (z,x) ∈ O ∧
      ∃ g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∀ p ∈ O, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
          paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
          g p = S.physicalValue p := by
  let O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)) := {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
    paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 < 0}
  have hO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hpn : ∀ᶠ q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) in 𝓝 p, q.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
      continuous_fst.continuousAt.preimage_mem_nhds
        ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hp.1)
    have hqn : ∀ᶠ q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) in 𝓝 p,
        paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 < 0 :=
      (contDiffAt_paddedPhysicalDefining_joint (n+1) a ha p hp.1.1.le hp.2.le).continuousAt
        |>.eventually_lt continuousAt_const hp.2
    exact hpn.and hqn
  refine ⟨O,hO,⟨hz,hx⟩,S.physicalValue,?_,?_⟩
  · intro p hp
    exact (S.physicalValue_joint_contDiffAt_interior hh hfreq hp.1 hp.2).contDiffWithinAt
  · intro p hp hpz hpx
    rfl

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2039

noncomputable section WrapFile1973
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.exists_descended_slice
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam)
    (S : PaddedSolutionFamily (n + 1) a
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    ∃ w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 → ℝ,
      ContDiff ℝ ∞ w ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
        w y = S.physicalValue (z,insertFourth (n + 2) y)) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 → w y = 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 → w y ≤ 0) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q + w q) y)).PosDef) ∧
      (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
          (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q + w q) y) =
          lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
            (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  obtain ⟨D,hi,hc,hg,hB,hF⟩ := exists_packet_fixed_data_exact
    R h a hh ha κ cR cI v hfreq lam hlam z hz.1.le hz.2.le
  obtain ⟨S4⟩ := D.padFourth.nonempty_solution
  let w := S4.descend D
  have hci (x) : D.padFourth.defining x < 0 ↔ (S.data z).defining x < 0 := by
    change D.defining (dropFourth (n + 2) x) < 0 ↔ _
    rw [hi, (S.physical z hz).interior, paddedPhysicalDefining_eq]
  have hcc (x) : D.padFourth.defining x ≤ 0 ↔ (S.data z).defining x ≤ 0 := by
    change D.defining (dropFourth (n + 2) x) ≤ 0 ↔ _
    rw [hc, (S.physical z hz).closed, paddedPhysicalDefining_eq]
  have hcb : D.padFourth.background = (S.data z).background := by
    rw [(S.physical z hz).background]
    funext x
    change D.background (dropFourth (n + 2) x) = _
    rw [hB]
    rfl
  have hcf (x) (_hx : (S.data z).defining x < 0) :
      D.padFourth.density x = (S.data z).density x := by
    rw [(S.physical z hz).density]
    change D.density (dropFourth (n + 2) x) = _
    rw [hF]
    rfl
  have he := (S.solution z).eq_on_closed_of_same_data S4 hci hcc hcb hcf
  have hH (y) (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun q ↦ D.background q + w.u q) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q + w.u q) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    filter_upwards [(hg y hy).2.1] with q hq
    rw [hq]
  refine ⟨w.u,w.smooth,?_,?_,?_,?_,?_⟩
  · intro y hy
    apply he
    apply (hcc _).mp
    change D.defining (dropFourth (n + 2) (insertFourth (n + 2) y)) ≤ 0
    rw [dropFourth_insertFourth]
    exact (hc y).mpr hy
  · intro y hy
    exact w.boundary y ((hg y hy.le).1.eq_of_nhds.trans hy)
  · intro y hy
    apply S4.nonpositive
    change D.defining (dropFourth (n + 2) (insertFourth (n + 2) y)) ≤ 0
    rw [dropFourth_insertFourth]
    exact (hc y).mpr hy
  · intro y hy
    rw [← hH y hy.le]
    exact w.admissible y ((hi y).mpr hy)
  · intro y hy
    rw [← hH y hy.le, w.equation y ((hi y).mpr hy)]
    exact (hg y hy.le).2.2

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1973

noncomputable section WrapFile1974
noncomputable section
open Set Filter Module
open scoped Topology ContDiff
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def unpadPacketFunction (d : ℕ)
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3) : ℝ :=
  g ((OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).1,
    insertFourth (d + 1) (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unpadPacketFunction_fiber (d : ℕ)
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3) :
    unpadPacketFunction d g (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y) =
      g (z,insertFourth (d + 1) y) := by
  rw [unpadPacketFunction, ← OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm, ContinuousLinearEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unpadPacketFunction_smooth {d : ℕ} {a : ℝ}
    {g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
    (hg : ContDiffOn ℝ ∞ g (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ)) :
    OAI.Analysis.PDE.Concentration.PacketLocalSmooth d a (unpadPacketFunction d g) := by
  let Q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 :=
    fun x ↦ ((OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).1,
      insertFourth (d + 1) (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).2)
  have hQ : ContDiff ℝ ∞ Q :=
    (contDiff_fst.comp (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3).contDiff).prodMk
      ((insertFourth (d + 1)).contDiff.comp
        (contDiff_snd.comp (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3).contDiff))
  let U := Q ⁻¹' (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ)
  refine ⟨U, ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).prod isOpen_univ).preimage hQ.continuous,
    hg.comp hQ.contDiffOn (fun _ h ↦ h), ?_⟩
  intro x ht _hx
  change (OAI.Analysis.PDE.Concentration.timeSpaceSplit (d + 1) 3 x).1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ True
  refine ⟨?_, trivial⟩
  rw [OAI.Analysis.PDE.Concentration.fullPhysicalSplit_fullProjection, OAI.Analysis.PDE.Concentration.fullPhysicalSplit_snd_fst] at ht
  simpa only [OAI.Analysis.PDE.Concentration.timeSpaceSplit_fst, OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq] using ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem full_latticePeriodic_of_fiber {d : ℕ}
    {ι : Type*} [Fintype ι] (b : Basis ι ℝ (Fin (d + 1) → ℝ))
    {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hf : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) b
      (fun y ↦ f (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z y))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) b f := by
  intro x l
  let p := OAI.Analysis.PDE.Concentration.fullPhysicalSplit d x
  have heval (v : Fin (d + 1) → ℝ) :
      f ((OAI.Analysis.PDE.Concentration.fullPhysicalSplit d).symm (v,p.2.1,p.2.2)) =
        f (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.2.1 ((OAI.Analysis.PDE.Concentration.physicalSpatialSplit d).symm (v,p.2.2))) := by
    rw [OAI.Analysis.PDE.Concentration.fullPhysicalSplit_symm, OAI.Analysis.PDE.Concentration.physicalSpatialSplit_symm]
  change f ((OAI.Analysis.PDE.Concentration.fullPhysicalSplit d).symm (p.1 + (l : _),p.2)) = _
  calc
    _ = f (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.2.1
        ((OAI.Analysis.PDE.Concentration.physicalSpatialSplit d).symm (p.1 + (l : _),p.2.2))) := heval _
    _ = f (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 p.2.1
        ((OAI.Analysis.PDE.Concentration.physicalSpatialSplit d).symm (p.1,p.2.2))) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        hf p.2.1 ((OAI.Analysis.PDE.Concentration.physicalSpatialSplit d).symm (p.1,p.2.2)) l
    _ = f x := by
      rw [← heval]
      exact congrArg f ((OAI.Analysis.PDE.Concentration.fullPhysicalSplit d).symm_apply_apply x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem unpadPacketFunction_periodic {d : ℕ}
    {ι : Type} [Fintype ι] (b : Basis ι ℝ (Fin (d + 1) → ℝ))
    {g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
    (hp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d)
      (paddedLatticeBasis (m := d + 1) b) (fun x ↦ g (z,x))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.fullPhysicalSplit d) b (unpadPacketFunction d g) := by
  apply full_latticePeriodic_of_fiber b
  intro z
  have hpz := hp z
  dsimp only [paddedPhysicalSplit] at hpz
  have hh : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) b
      (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3 ↦ g (z,insertFourth (d + 1) y)) :=
    latticePeriodic_insertFourth (m := d + 1) (P := Fin (d + 1) → ℝ)
      (V := Option (Fin d) → ℂ) (ι := ι) (W := ℝ)
      (e := OAI.Analysis.PDE.Concentration.physicalSpatialSplit d) (b := b)
      (f := fun x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 ↦ g (z,x)) hpz
  simpa only [unpadPacketFunction_fiber] using hh

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1974

noncomputable section WrapFile1975
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.glued_descended_properties
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam)
    (S : PaddedSolutionFamily (n + 1) a
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ)
    (he : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, ∀ x,
      paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
        g (z,x) = S.physicalValue (z,x))
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 →
      g (z,insertFourth (n + 2) y) = 0) ∧
    (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 →
      g (z,insertFourth (n + 2) y) ≤ 0) ∧
    (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q +
          g (z,insertFourth (n + 2) q)) y)).PosDef) ∧
    (∀ y, OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q +
          g (z,insertFourth (n + 2) q)) y) =
        lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v
          (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z y) 0 0).re) := by
  obtain ⟨w,hw,hwe,hwb,hwn,hwp,hwq⟩ :=
    S.exists_descended_slice R h a hh ha κ cR cI v hfreq lam hlam z hz
  have hge (y) (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
      g (z,insertFourth (n + 2) y) = w y := by
    rw [he z hz _ (by simpa only [paddedPhysicalDefining_eq, dropFourth_insertFourth] using hy)]
    exact (hwe y hy).symm
  have hH (y) (hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q +
          g (z,insertFourth (n + 2) q)) y =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.spatialBackgroundFunction (n + 1) (OAI.Analysis.PDE.Green.energyComplexTime z) q + w q) y := by
    apply OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ
    have ho : IsOpen {q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3 |
        (S.data z).defining (insertFourth (n + 2) q) < 0} :=
      isOpen_lt ((S.data z).defining_smooth.continuous.comp
        (insertFourth (n + 2)).continuous) continuous_const
    have hmem : (S.data z).defining (insertFourth (n + 2) y) < 0 := by
      rw [(S.physical z hz).interior, paddedPhysicalDefining_eq, dropFourth_insertFourth]
      exact hy
    filter_upwards [ho.mem_nhds hmem] with q hq
    rw [hge q]
    have hh := (S.physical z hz).interior (insertFourth (n + 2) q) |>.mp hq
    simpa only [paddedPhysicalDefining_eq, dropFourth_insertFourth] using hh.le
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    rw [hge y hy.le]
    exact hwb y hy
  · intro y hy
    rw [hge y hy]
    exact hwn y hy
  · intro y hy
    rw [hH y hy]
    exact hwp y hy
  · intro y hy
    rw [hH y hy]
    exact hwq y hy

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1975

noncomputable section WrapFile1976
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.exists_physicalPacketSolution_of_gluing
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam)
    (S : PaddedSolutionFamily (n + 1) a
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (g : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ)
    (hg : ContDiffOn ℝ ∞ g (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ))
    (hp : ∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x ↦ g (z,x)))
    (he : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, ∀ x,
      paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
        g (z,x) = S.physicalValue (z,x)) :
    ∃ P : OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R h a κ cR cI v lam,
      P.u = unpadPacketFunction (n + 1) g := by
  let u := unpadPacketFunction (n + 1) g
  have hu : OAI.Analysis.PDE.Concentration.PacketLocalSmooth (n + 1) a u := unpadPacketFunction_smooth hg
  have hprops := S.glued_descended_properties R h a hh ha κ cR cI v hfreq lam hlam g he
  have hnon : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a, u x ≤ 0 := by
    intro x hx
    obtain ⟨⟨z,y⟩,rfl⟩ := (OAI.Analysis.PDE.Concentration.timeSpaceSplit (n + 2) 3).symm.surjective x
    rw [OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm] at hx ⊢
    have hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
      simpa only [OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using hx.1
    have hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hx.2
    simpa only [u, unpadPacketFunction_fiber] using (hprops z hz).2.1 y hy.le
  have hboundary : ∀ x,
      (a < ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ ∧
        ‖(OAI.Analysis.PDE.Green.fullPhysicalProjection (n + 1) x).1‖ < 4) →
      OAI.Analysis.PDE.Green.physicalFullDefining (n + 1) a x = 0 → u x = 0 := by
    intro x ht hx
    obtain ⟨⟨z,y⟩,rfl⟩ := (OAI.Analysis.PDE.Concentration.timeSpaceSplit (n + 2) 3).symm.surjective x
    rw [OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm] at ht hx ⊢
    have hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
      simpa only [OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using ht
    have hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0 := by
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hx
    simpa only [u, unpadPacketFunction_fiber] using (hprops z hz).1 y hy
  have hpositive : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      (OAI.OLinearAlgebra.Moore.complexify ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.physicalBackground (n + 1) q + u q) x).submatrix Fin.succ Fin.succ)).PosDef := by
    intro x hx
    obtain ⟨⟨z,y⟩,rfl⟩ := (OAI.Analysis.PDE.Concentration.timeSpaceSplit (n + 2) 3).symm.surjective x
    rw [OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm] at hx ⊢
    have hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
      simpa only [OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using hx.1
    have hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hx.2
    rw [← OAI.Analysis.PDE.Concentration.packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt hx.1 hx.2.le).of_le (by simp))
      (OAI.Analysis.PDE.Concentration.physicalNullHeight_ne_zero_on_domain ha hx)]
    simpa only [u, unpadPacketFunction_fiber] using (hprops z hz).2.2.1 y hy
  have hequation : ∀ x ∈ OAI.Analysis.PDE.Green.physicalPropagationDomain (n + 1) a,
      OAI.OLinearAlgebra.Moore.mooreDet (n + 2) ((OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun q ↦ lam * OAI.Analysis.PDE.Concentration.physicalBackground (n + 1) q + u q) x).submatrix Fin.succ Fin.succ) =
          lam * (OAI.Analysis.PDE.Concentration.physicalLatticeCurrent R h a κ cR cI v x 0 0).re := by
    intro x hx
    obtain ⟨⟨z,y⟩,rfl⟩ := (OAI.Analysis.PDE.Concentration.timeSpaceSplit (n + 2) 3).symm.surjective x
    rw [OAI.Analysis.PDE.Concentration.timeSpaceSplit_symm] at hx ⊢
    have hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
      simpa only [OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus, Set.mem_ofPred_eq, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber] using hx.1
    have hy : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0 := by
      simpa only [OAI.Analysis.PDE.Green.physicalFullDefining, OAI.Analysis.PDE.Green.fullPhysicalProjection_fiber,
        OAI.Analysis.PDE.Concentration.spatialDefiningFunction, Function.comp_apply] using hx.2
    rw [← OAI.Analysis.PDE.Concentration.packetPotential_spatial_hessian_at lam z y
      ((hu.contDiffAt hx.1 hx.2.le).of_le (by simp))
      (OAI.Analysis.PDE.Concentration.physicalNullHeight_ne_zero_on_domain ha hx)]
    simpa only [u, unpadPacketFunction_fiber] using (hprops z hz).2.2.2 y hy
  let P : OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R h a κ cR cI v lam := {
    u := u
    smooth := hu
    periodic := OAI.Analysis.PDE.Concentration.cell_period_of_latticePeriodic_full (OAI.Analysis.PDE.Concentration.packetFullCoordinates n) R
      (unpadPacketFunction_periodic (OAI.Analysis.PDE.Concentration.packetSpatialBasis R) hp)
    nonpositive := hnon
    boundary := hboundary
    admissible := hpositive
    equation := hequation }
  exact ⟨P,rfl⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1976

noncomputable section WrapFile2037
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder
open scoped Topology ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartMatrix_eq_local_composition {m : ℕ}
    (B f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ) (Ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)
    (x y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (hxy : Ψ y = x)
    (hB : ContDiffAt ℝ 2 B y) (hf : ContDiffAt ℝ 2 f x) (hΨ : ContDiffAt ℝ 2 Ψ y) :
    OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (fderiv ℝ (fderiv ℝ B) y) (fderiv ℝ Ψ y)
      (fderiv ℝ (fderiv ℝ Ψ) y) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun q => B q + f (Ψ q)) y := by
  have hf' : ContDiffAt ℝ 2 f (Ψ y) := by simpa only [hxy] using hf
  unfold OAI.Analysis.PDE.Dirichlet.mooreChartMatrix OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  funext i j
  have hadd : fderiv ℝ (fderiv ℝ (fun q => B q + f (Ψ q))) y =
      fderiv ℝ (fderiv ℝ B) y + fderiv ℝ (fderiv ℝ (fun q => f (Ψ q))) y := by
    simpa only [Function.comp_def] using! OAI.Analysis.PDE.Schauder.second_fderiv_add_at hB (hf'.comp y hΨ)
  rw [hadd]
  simp only [add_apply]
  congr 1
  simpa only [hxy] using (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf' hΨ
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)).symm

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketSmoothCoefficients.jacobian_surjective
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzC : z ∈ C) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    Function.Surjective (A.jacobian (z,x)) := by
  rw [(A.exact_germs z hzC x hx).1.eq_of_nhds]
  exact physicalTransportJ_surjective (n + 1) a _ _ ha hz₀ hz hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketSmoothCoefficients.referenceValue_matrix
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzC : z ∈ C) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (A.background (z,x)) (A.jacobian (z,x)) (A.curvature (z,x))
      (fderiv ℝ (fun q => S.referenceValue z₀ (z,q)) x)
      (fderiv ℝ (fderiv ℝ (fun q => S.referenceValue z₀ (z,q))) x) =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun q => (S.data z).background q + (S.solution z).u q)
        (paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x) := by
  let y := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x
  let Ψ := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  let B := fun q => packetPaddedBackground n a ha lam (z,q)
  let f := fun q => S.referenceValue z₀ (z,q)
  have hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0 :=
    (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx
  have hxy : Ψ y = x := paddedPhysicalTransport_inverse (n + 1) a _ _ ha hz₀ hz.1.le hx
  have hB : ContDiffAt ℝ 2 B y := ((contDiff_packetPaddedBackground n a ha lam).comp
    (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  have hf : ContDiffAt ℝ 2 f x := (S.referenceValue_slice_smooth ha hz₀ z hx).of_le (by norm_num)
  have hΨ : ContDiffAt ℝ 2 Ψ y :=
    (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz.1.le hy).of_le (by norm_num)
  have he := A.exact_germs z hzC x hx
  rw [he.1.eq_of_nhds,he.2.1.eq_of_nhds,he.2.2.1.eq_of_nhds]
  change OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (fderiv ℝ (fderiv ℝ B) y) (fderiv ℝ Ψ y)
    (fderiv ℝ (fderiv ℝ Ψ) y) (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ f) x) = _
  rw [mooreChartMatrix_eq_local_composition B f Ψ x y hxy hB hf hΨ]
  have hgerm : (fun q => B q + f (Ψ q)) =ᶠ[𝓝 y]
      (fun q => (S.data z).background q + (S.solution z).u q) := by
    filter_upwards [paddedPhysicalTransport_inverse_germ (n + 1) a
      (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz.1.le hz₀ hy] with q hq
    dsimp only [B,f,Ψ,OAI.Analysis.Fourier.WavePackets.PaddedSolutionFamily.referenceValue]
    rw [hq,(S.physical z hz).background]
    rfl
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  ext i j
  rw [(hgerm.fderiv (𝕜 := ℝ)).fderiv_eq]

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2037

noncomputable section WrapFile2038
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Schauder
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {C : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketSmoothCoefficients.referenceValue_positive
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzC : z ∈ C) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (A.background (z,x)) (A.jacobian (z,x)) (A.curvature (z,x))
      (fderiv ℝ (fun q => S.referenceValue z₀ (z,q)) x)
      (fderiv ℝ (fderiv ℝ (fun q => S.referenceValue z₀ (z,q))) x))).PosDef := by
  rw [A.referenceValue_matrix S hz₀ hzC hz hx]
  apply (S.solution z).closed_positive
  apply ((S.physical z hz).closed _).mpr
  exact (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketSmoothCoefficients.referenceValue_equation
    (A : PacketSmoothCoefficients R h a ha κ cR cI v lam z₀ C)
    (S : PaddedSolutionFamily (n + 1) a (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzC : z ∈ C) (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hx : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    OAI.OLinearAlgebra.Moore.mooreDet (n + 2)
      (OAI.Analysis.PDE.Dirichlet.mooreChartMatrix (A.background (z,x)) (A.jacobian (z,x)) (A.curvature (z,x))
        (fderiv ℝ (fun q => S.referenceValue z₀ (z,q)) x)
        (fderiv ℝ (fderiv ℝ (fun q => S.referenceValue z₀ (z,q))) x)) = A.source (z,x) := by
  rw [A.referenceValue_matrix S hz₀ hzC hz hx]
  have hy := (paddedPhysicalTransport_defining (n + 1) a _ _ ha hz.1.le hx).trans_le hx
  rw [(S.solution z).closed_equation _ (((S.physical z hz).closed _).mpr hy)]
  rw [(S.physical z hz).density,(A.exact_germs z hzC x hx).2.2.2.eq_of_nhds]
  rfl

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2038

noncomputable section WrapFile2040
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n+1) → ℝ} {lam : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.referenceValue_local_boundary
    (S : PaddedSolutionFamily (n+1) a (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx₀ : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x₀ = 0) :
    ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)), IsOpen O ∧ (z₀,x₀) ∈ O ∧
      ∃ g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ, ContDiff ℝ ∞ g ∧
        ∀ p ∈ O, paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) p.2 ≤ 0 →
          g p = S.referenceValue z₀ p := by
  let D := S.data z₀
  have hDphysical : PaddedPhysicalDataAt a z₀
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam) D :=
    S.physical z₀ hz₀
  have hDx : D.defining x₀ = 0 := (hDphysical.defining_eq hx₀.le).trans hx₀
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hz₀)
  let ρ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hC : closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    (closedBall_subset_ball (show ρ < δ by dsimp [ρ]; linarith)).trans hδsub
  obtain ⟨A⟩ := nonempty_packetSmoothCoefficients R h a hh ha κ cR cI v hfreq lam z₀ hz₀.1.le
    (isCompact_closedBall z₀ ρ) (fun z hz => (hC hz).1.le)
  let j : (EuclideanSpace ℝ (Fin ((n+2)*4))) ≃ₗᵢ[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) := (OAI.Analysis.PDE.Dirichlet.flattenFourSlots (n+2)).symm
  let k : Fin ((n+2)*4) := ⟨0,by omega⟩
  obtain ⟨c,G,P,hc,hG,hP,hG0,hP0,hchart,V,hV,hxV,hGPV,hPV⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_joint_boundary_chart j k D.defining_smooth x₀ hDx (D.regular x₀ hDx)
  let hΩK : {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) | D.defining x < 0} ⊆ {x | D.defining x ≤ 0} :=
    fun x hx => show D.defining x ≤ 0 from le_of_lt hx
  have hbase : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasJointGeometricSolutionFamiliesAt (T := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)) (paddedPhysicalSplit (n+1)) (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D.defining
      (S.referenceValue z₀) hΩK (1/2) z₀ :=
    S.hasJointGeometricSolutionFamiliesAt hh hfreq hz₀ (by norm_num) (by norm_num) hΩK
  have htangent : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasJointGeometricSolutionFamiliesAt
      (T := (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin ((n+2)*4))) →L[ℝ] ℝ).ker) (paddedPhysicalSplit (n+1)) (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D.defining
      (S.referenceValue z₀) hΩK (1/2) z₀ :=
    S.hasJointGeometricSolutionFamiliesAt hh hfreq hz₀ (by norm_num) (by norm_num) hΩK
  obtain ⟨O,hO,hxO,g,hg,hge⟩ := OAI.Analysis.PDE.Dirichlet.ParameterDeformation.exists_smooth_joint_physical_chart (paddedPhysicalSplit (n+1)) (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) D.defining
    D.defining_smooth D.defining_periodic D.regular D.closed_subset_closure hΩK (1/2)
    (S.referenceValue z₀) isOpen_ball (mem_ball_self hρ) hbase
    (fun z hz x hx => S.referenceValue_joint_contDiffAt_interior hh hfreq hz₀
      (hC (ball_subset_closedBall hz)) ((hDphysical.interior x).mp hx))
    j G P hG hP (EuclideanSpace.proj k) (EuclideanSpace.single k 1) (by simp)
    hc (fun x hx => (hchart x hx).2.2) (fun x hx => (hchart x hx).1)
    (fun x hx => (hchart x hx).2.1) htangent
    (fun z hz x hx => (S.referenceValue_slice_smooth ha hz₀.1.le z
      ((hDphysical.closed x).mp hx)).of_le (by simp))
    A.background A.jacobian A.curvature A.source
    A.background_smooth A.jacobian_smooth A.curvature_smooth A.source_smooth
    (fun z hz x hx => A.jacobian_surjective hz₀.1.le (ball_subset_closedBall hz)
      (hC (ball_subset_closedBall hz)).1.le ((hDphysical.closed x).mp hx))
    (fun z hz x hx => A.referenceValue_positive S hz₀.1.le (ball_subset_closedBall hz)
      (hC (ball_subset_closedBall hz)) ((hDphysical.closed x).mp hx))
    (fun z hz x hx => A.referenceValue_equation S hz₀.1.le (ball_subset_closedBall hz)
      (hC (ball_subset_closedBall hz)) ((hDphysical.closed x).mp hx))
    hP0 hV hxV hGPV hPV
  exact ⟨O,hO,hxO,g,hg,fun p hp hx => hge p hp ((hDphysical.closed p.2).mpr hx)⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.local_physical_boundary_representative
    (S : PaddedSolutionFamily (n+1) a (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx₀ : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x₀ = 0) :
    ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)), IsOpen O ∧ (z₀,x₀) ∈ O ∧
      ∃ g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∀ p ∈ O, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
          paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
          g p = S.physicalValue p := by
  obtain ⟨O,hO,hxO,g,hg,hge⟩ := S.referenceValue_local_boundary hh hfreq hz₀ hx₀
  exact S.local_physical_representative ha hz₀ hx₀.le hO hxO hg.contDiffOn
    (fun p hp _ hx => hge p hp hx)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2040

noncomputable section WrapFile1966
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Calculus.SmoothExtension
open scoped Topology ContDiff

variable {d : ℕ} {ι : Type*} [Fintype ι] {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.smooth_extension_on_compact_parameters
    (S : PaddedSolutionFamily d a b B F) (ha : 0 < a)
    (hl : ∀ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
      ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)), IsOpen O ∧ p ∈ O ∧
        ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiffOn ℝ ∞ u O ∧
          ∀ q ∈ O, q.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
            paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ≤ 0 →
            u q = S.physicalValue q)
    {A : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hA : IsCompact A) (hAann : A ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiff ℝ ∞ u ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => u (z,x))) ∧
      ∀ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4), p.1 ∈ A →
        paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
        u p = S.physicalValue p := by
  let e := parameterLatticeSplit (Z := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (paddedPhysicalSplit d)
  let C := OAI.Analysis.PDE.Concentration.packetCompactTransverse d a A
  let K : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) :=
    {p | p.1 ∈ A ∧ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0}
  have hC : IsCompact C :=
    OAI.Analysis.PDE.Concentration.isCompact_packetCompactTransverse d a ha hA (fun z hz => (hAann hz).1.le)
  have hK : IsClosed K := by
    change IsClosed ((fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) => (e p).2) ⁻¹' C)
    exact hC.isClosed.preimage (continuous_snd.comp e.continuous)
  let C' := e.symm '' (parallelepiped b ×ˢ C)
  have hC' : IsCompact C' :=
    (b.parallelepiped.isCompact.prod hC).image e.symm.continuous
  have hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun p => p ∈ K) := by
    intro p l
    change ((e (e.symm ((e p).1 + (l : _),(e p).2))).2 ∈ C) = ((e p).2 ∈ C)
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hrep : ∀ p ∈ K, OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b p ∈ C' := by
    intro p hp
    refine ⟨(ZSpan.fract b (e p).1,(e p).2),⟨?_,hp⟩,rfl⟩
    exact ZSpan.fundamentalDomain_subset_parallelepiped b
      (ZSpan.fract_mem_fundamentalDomain b (e p).1)
  have hper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b S.physicalValue :=
    (parameter_latticePeriodic_iff (paddedPhysicalSplit d) b S.physicalValue).mpr
      S.physicalValue_periodic
  obtain ⟨u,hu,hup,hue⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_latticePeriodic_smooth_extension_of_local_on
    e b hK hC' hKper hrep S.physicalValue hper (by
      intro p hp
      obtain ⟨O,hO,hpO,g,hg,hge⟩ := hl p (hAann hp.1) hp.2
      exact ⟨O,hO,hpO,g,hg,fun q hq => hge q hq.2 (hAann hq.1.1) hq.1.2⟩)
  exact ⟨u,hu,(parameter_latticePeriodic_iff (paddedPhysicalSplit d) b u).mp hup,
    fun p hp hx => hue p ⟨hp,hx⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1966

noncomputable section WrapFile1970
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green OAI.Analysis.Calculus.SmoothExtension
open scoped Topology ContDiff

variable {d : ℕ} {ι : Type*} [Fintype ι] {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.smooth_representative_on_annulus
    (S : PaddedSolutionFamily d a b B F) (ha : 0 < a)
    (hl : ∀ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
      ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)), IsOpen O ∧ p ∈ O ∧
        ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiffOn ℝ ∞ u O ∧
          ∀ q ∈ O, q.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
            paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ≤ 0 →
            u q = S.physicalValue q) :
    ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiffOn ℝ ∞ u (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => u (z,x))) ∧
      ∀ p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4), p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
        paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
        u p = S.physicalValue p := by
  let K : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) :=
    {p | paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0}
  obtain ⟨u,hu,hup,hue⟩ := OAI.Analysis.Calculus.SmoothExtension.exists_spatially_periodic_smooth_on_of_compact_bands
    (paddedPhysicalSplit d) b (OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a) K S.physicalValue (by
      intro C hC hCsub
      obtain ⟨g,hg,hgp,hge⟩ := S.smooth_extension_on_compact_parameters ha hl hC hCsub
      exact ⟨g,hg,hgp,fun p hp hpC => hge p hpC hp⟩)
  exact ⟨u,hu,hup,fun p hp hx => hue p hx hp⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1970

noncomputable section WrapFile2041
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n+1) → ℝ} {lam : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.local_smooth_representative
    (S : PaddedSolutionFamily (n+1) a (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)}
    (hx₀ : paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x₀ ≤ 0) :
    ∃ O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4)), IsOpen O ∧ (z₀,x₀) ∈ O ∧
      ∃ g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ, ContDiffOn ℝ ∞ g O ∧
        ∀ p ∈ O, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
          paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
          g p = S.physicalValue p := by
  rcases hx₀.lt_or_eq with hx | hx
  · exact S.local_physical_interior_representative hh hfreq hz₀ hx
  · exact S.local_physical_boundary_representative hh hfreq hz₀ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.exists_joint_smooth_representative
    (S : PaddedSolutionFamily (n+1) a (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hh : 0 < h)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100) :
    ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4) → ℝ,
      ContDiffOn ℝ ∞ u (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ univ) ∧
      (∀ z, OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n+1)) (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (fun x => u (z,x))) ∧
      ∀ p, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
        paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
        u p = S.physicalValue p := by
  exact S.smooth_representative_on_annulus ha
    (fun p hp hx => S.local_smooth_representative hh hfreq hp hx)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2041

noncomputable section WrapFile1977
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.nonempty_physicalPacketSolution_of_local_smooth
    {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l:ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam)
    (S : PaddedSolutionFamily (n+1) a
      (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam))
    (hl : ∀ p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4,
      p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
      paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
      ∃ O : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4), IsOpen O ∧ p ∈ O ∧
        ∃ u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n+2) 4 → ℝ, ContDiffOn ℝ ∞ u O ∧
          ∀ q ∈ O, q.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
            paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2 ≤ 0 →
            u q = S.physicalValue q) :
    Nonempty (OAI.Analysis.PDE.Concentration.PhysicalPacketSolution R h a κ cR cI v lam) := by
  obtain ⟨g,hg,hp,he⟩ := S.smooth_representative_on_annulus ha hl
  obtain ⟨P,_⟩ := S.exists_physicalPacketSolution_of_gluing R h a hh ha κ cR cI v
    hfreq lam hlam g hg hp (fun z hz x hx => he (z,x) hz hx)
  exact ⟨P⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1977

noncomputable section WrapFile1963
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sector_frequency_positive {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    {h : ℝ} (hh : 0 < h) (k : Fin (n+2) → ℤ)
    (hk : 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k)) :
    0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k) := by
  rw [OAI.Analysis.PDE.Concentration.gaussianFrequencyK_smul hh.le] at hk
  exact (mul_pos_iff_of_pos_left hh).mp hk

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem sector_frequency_quantized {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (k : Fin (n+2) → ℤ) (hk : 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k))
    (j : Fin (n+2)) :
    inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (OAI.Analysis.PDE.Concentration.gaussianFrequencyK (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k))
      (OAI.Analysis.PDE.Concentration.realGaussianVelocity (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k)))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) =
        (k j : ℝ)*(2*Real.pi)/100 := by
  rw [OAI.Analysis.PDE.Concentration.packet_frequency_parameters _ hk]
  simpa only [Equiv.symm_apply_apply] using
    OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency_quantized R k (finSuccEquiv (n+1) j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetParameterOne : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 := EuclideanSpace.single (0,1) 1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem energyComplexTime_packetParameterOne : OAI.Analysis.PDE.Green.energyComplexTime packetParameterOne = 1 := by
  simp [OAI.Analysis.PDE.Green.energyComplexTime,packetParameterOne]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetParameterOne_mem_annulus {a : ℝ} (ha : a ≤ 1/4) :
    packetParameterOne ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
  change a < ‖OAI.Analysis.PDE.Green.energyComplexTime packetParameterOne‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime packetParameterOne‖ < 4
  rw [energyComplexTime_packetParameterOne,norm_one]
  constructor <;> linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
set_option maxRecDepth 8000 in
theorem nonempty_sector_packet_family {n : ℕ}
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃ₗᵢ[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1)) (h L : ℝ)
    (hh : 0 < h) (hL : 1 ≤ L) (hsmall : h*L ≤ 1/4)
    (s : Finset (Fin (n+2) → ℤ)) (φ : Space (n+2) → ℂ)
    (hpos : ∀ k ∈ s, 0 < OAI.Analysis.PDE.Concentration.gaussianFrequencyK (h • OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R k))
    (f : UnitAddTorus (Fin (n+2)) → ℂ) :
    let κ := fun j : s => OAI.Analysis.PDE.Concentration.gaussianFrequencyK (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R j.val)
    let v := fun j : s => OAI.Analysis.PDE.Concentration.realGaussianVelocity (OAI.Analysis.PDE.Concentration.orientedPeriodicFrequency R j.val)
    let c := fun j : s => φ (h • periodicFrequency j.val)*UnitAddTorus.mFourierCoeff f j.val
    let P := OAI.Analysis.PDE.Concentration.packetSupNorm κ (fun j => (c j).re) (fun j => (c j).im) v
    let ha : 0 < h*L := mul_pos hh (lt_of_lt_of_le zero_lt_one hL)
    Nonempty (PaddedSolutionFamily (n+1) (h*L)
      (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R.toContinuousLinearEquiv))
      (packetPaddedBackground n (h*L) ha (OAI.Analysis.PDE.Concentration.largeBackground (n+1) h))
      (packetPaddedSource R.toContinuousLinearEquiv h (h*L) ha κ
        (fun j => P⁻¹*(c j).re) (fun j => P⁻¹*(c j).im) v (OAI.Analysis.PDE.Concentration.largeBackground (n+1) h))) := by
  dsimp only
  apply nonempty_packetSolutionFamily R.toContinuousLinearEquiv h (h*L) hh
    (mul_pos hh (lt_of_lt_of_le zero_lt_one hL)) _ _ _ _ _ _
    (OAI.Analysis.PDE.Concentration.largeBackground_pos (n+1) hh) packetParameterOne (packetParameterOne_mem_annulus hsmall)
  intro j i
  refine ⟨j.val i,?_⟩
  exact sector_frequency_quantized R j.val
    (sector_frequency_positive R hh j.val (hpos j.val j.property)) i

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1963
