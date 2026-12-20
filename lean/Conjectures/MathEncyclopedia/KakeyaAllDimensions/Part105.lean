import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part101
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part102
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part103

noncomputable section WrapFile1008
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packet_padded_data {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (hlam : 0 < lam) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz₀' : ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖ ≤ 4) :
    ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n + 1))
        (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)),
      (∀ x, D.defining x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0) ∧
      (∀ x, D.defining x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) ∧
      D.background = (fun x => packetPaddedBackground n a ha lam (z₀,x)) ∧
      D.density = (fun x => packetPaddedSource R h a ha κ cR cI v lam (z₀,x)) := by
  obtain ⟨D,hn,hl,_,hB,hF⟩ := exists_packet_fixed_data_exact R h a hh ha κ cR cI v hfreq
    lam hlam z₀ hz₀ hz₀'
  refine ⟨D.padFourth,?_,?_,?_,?_⟩
  · intro x
    simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, paddedPhysicalDefining_eq] using hn (dropFourth (n + 2) x)
  · intro x
    simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth, paddedPhysicalDefining_eq] using hl (dropFourth (n + 2) x)
  · funext x
    change D.background (dropFourth (n + 2) x) = _
    rw [hB]
    rfl
  · funext x
    change D.density (dropFourth (n + 2) x) = _
    rw [hF]
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetTransportJ_base (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    packetTransportJ d a z₀ (z₀,x) = ContinuousLinearMap.id ℝ _ :=
  physicalTransportJ_base d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetTransportK_base (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    packetTransportK d a z₀ (z₀,x) = 0 :=
  physicalTransportK_base d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pullPhysicalCoefficient_base {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : ℕ) (a : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (ha : 0 < a) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → F) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    pullPhysicalCoefficient d a z₀ f (z₀,x) = f (z₀,x) := by
  unfold pullPhysicalCoefficient
  rw [paddedPhysicalTransport_self d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀ hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalDefining_nonempty (d : ℕ) (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) :
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 | paddedPhysicalDefining d a τ x ≤ 0}.Nonempty := by
  have hq : {q : Option (Fin d) → ℂ | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0}.Nonempty := by
    rw [← OAI.Analysis.PDE.Green.physicalFiberInverse_image_closed_ball a τ ha ht]
    exact (OAI.Analysis.Calculus.Current.fiberParameterBall_nonempty d).image _
  obtain ⟨q,hq⟩ := hq
  refine ⟨(paddedPhysicalSplit d).symm (0,q),?_⟩
  change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ
    ((paddedPhysicalSplit d) ((paddedPhysicalSplit d).symm (0,q))).2 ≤ 0
  simpa only [Set.mem_ofPred_eq,ContinuousLinearEquiv.apply_symm_apply] using hq

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1008

noncomputable section WrapFile1960
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PacketParameterFields {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ)
    (α : ℝ) (U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) where
  analytic : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U (paddedPhysicalSplit (n + 1))
    (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
  jacobian_value : ∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.jacobian z) x =
    packetTransportJ (n + 1) a z₀ (z,x)
  curvature_value : ∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.curvature z) x =
    packetTransportK (n + 1) a z₀ (z,x)
  background_value : ∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.background z) x =
    pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedBackgroundHessian n a ha lam) (z,x)
  source_value : ∀ z ∈ U, ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (analytic.source z) x =
    pullPhysicalCoefficient (n + 1) a z₀ (packetPaddedSource R h a ha κ cR cI v lam) (z,x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_packetParameterFields {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrl : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {U T : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hU : IsOpen U) (hT : IsCompact T) (hUT : U ⊆ T)
    (hTreg : ∀ z ∈ T, a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) :
    Nonempty (PacketParameterFields R h a ha κ cR cI v lam z₀ r α U) := by
  obtain ⟨C,hJ,hK,hB,hF⟩ := exists_packet_parameterJetFields R h a hh ha κ cR cI v hfreq
    lam z₀ hz₀ hr hrp hrl hα hα1 hU hT hUT hTreg
  exact ⟨⟨C,hJ,hK,hB,hF⟩⟩

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketParameterFields.jacobian_base
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (h0 : z₀ ∈ U)
    (hrl : ∀ x, r x ≤ 0 → paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    C.analytic.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ _) := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [C.jacobian_value z₀ h0,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant]
  exact packetTransportJ_base (n + 1) a z₀ ha hz₀ (hrl x x.property)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketParameterFields.curvature_base
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (h0 : z₀ ∈ U)
    (hrl : ∀ x, r x ≤ 0 → paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    C.analytic.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [C.curvature_value z₀ h0,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant]
  exact packetTransportK_base (n + 1) a z₀ ha hz₀ (hrl x x.property)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketParameterFields.background_base_value
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (h0 : z₀ ∈ U)
    (hrl : ∀ x, r x ≤ 0 → paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (x : {x | r x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.analytic.background z₀) x =
      fderiv ℝ (fderiv ℝ (fun y => packetPaddedBackground n a ha lam (z₀,y))) x := by
  rw [C.background_value z₀ h0,pullPhysicalCoefficient_base (n + 1) a z₀ ha hz₀ _ (hrl x x.property)]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketParameterFields.source_base_value
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (h0 : z₀ ∈ U)
    (hrl : ∀ x, r x ≤ 0 → paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (x : {x | r x ≤ 0}) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.analytic.source z₀) x = packetPaddedSource R h a ha κ cR cI v lam (z₀,x) := by
  rw [C.source_value z₀ h0,pullPhysicalCoefficient_base (n + 1) a z₀ ha hz₀ _ (hrl x x.property)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packetParameterFields_near
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n + 1) j) 1)) = (l : ℝ) * (2 * Real.pi) / 100)
    (lam : ℝ) (z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrl : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      Nonempty (PacketParameterFields R h a ha κ cR cI v lam z₀ r α (Metric.ball z₀ ρ)) := by
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hz₀)
  have hρ : 0 < δ / 2 := half_pos hδ
  have hclosed : Metric.closedBall z₀ (δ / 2) ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  refine ⟨δ / 2,hρ,hclosed,?_⟩
  exact nonempty_packetParameterFields R h a hh ha κ cR cI v hfreq lam z₀ hz₀.1.le
    hr hrp hrl hα hα1 Metric.isOpen_ball (isCompact_closedBall z₀ (δ / 2))
    Metric.ball_subset_closedBall (fun z hz => (hclosed hz).1.le)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1960

noncomputable section WrapFile1961
open Set Module
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Current

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_paddedPhysicalTransport_slice (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4}
    (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    ContDiffAt ℝ ∞ (paddedPhysicalTransport d a τ₀ τ) x := by
  exact (contDiffAt_paddedPhysicalTransport_joint d a τ₀ τ ha ht₀ hx).comp x
    (contDiffAt_const.prodMk contDiffAt_id)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_into_domain (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining d a τ₀ x < 0)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hy : paddedPhysicalDefining d a τ y < 0) :
    r (paddedPhysicalTransport d a τ τ₀ y) < 0 := by
  apply (hrd _).mpr
  rw [paddedPhysicalTransport_defining d a τ τ₀ ha ht₀ hy.le]
  exact hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_into_boundary (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining d a τ₀ x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining d a τ₀ x ≤ 0)
    {y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hy : paddedPhysicalDefining d a τ y = 0) :
    r (paddedPhysicalTransport d a τ τ₀ y) = 0 := by
  have he := (paddedPhysicalTransport_defining d a τ τ₀ ha ht₀ hy.le).trans hy
  apply le_antisymm ((hrc _).mpr he.le)
  apply le_of_not_gt
  intro hneg
  have := (hrd _).mp hneg
  rw [he] at this
  exact lt_irrefl _ this

variable {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetPushback (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) → ℝ :=
  OAI.Analysis.PDE.Schauder.physicalPushback (fun y => packetPaddedBackground n a ha lam (z,y))
    (paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)) v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetPushback_periodic (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1))
      (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPushback a ha lam z₀ z v) := by
  apply OAI.Analysis.PDE.Schauder.latticePeriodic_physicalPushback (packetPaddedBackground_periodic R a ha lam z)
  intro l x
  exact paddedPhysicalTransport_add (n + 1) a _ _ x l

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetPushback_boundary (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0) :
    packetPushback a ha lam z₀ z v y = packetPaddedBackground n a ha lam (z,y) := by
  have hb := paddedPhysicalTransport_into_boundary (n + 1) a
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz₀ hrd hrc hy
  unfold packetPushback OAI.Analysis.PDE.Schauder.physicalPushback
  let x := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y
  have hbx : r x = 0 := hb
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val) (show x ∈ {x | r x ≤ 0} from hb.le)]
  have hv := v.property.1 (⟨x,hb.le⟩ : {x | r x ≤ 0})
    (show x ∉ {x | r x < 0} by simpa only [Set.mem_ofPred_eq,hbx] using (not_lt.mpr (le_refl (0 : ℝ))))
  rw [hv,add_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_packetPushback (a : ℝ) (ha : 0 < a) (lam : ℝ)
    (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖)
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) : ContinuousOn (packetPushback a ha lam z₀ z v)
      {y | paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} := by
  have hB : Continuous (fun y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) => packetPaddedBackground n a ha lam (z,y)) :=
    (contDiff_packetPaddedBackground n a ha lam).continuous.comp
      (continuous_const.prodMk continuous_id)
  apply hB.continuousOn.add ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension _).comp ?_ ?_)
  · intro y hy
    exact (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy).continuousAt.continuousWithinAt
  · intro y hy
    apply (hrc _).mpr
    rw [paddedPhysicalTransport_defining (n + 1) a _ _ ha hz₀ hy]
    exact hy

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1961

noncomputable section WrapFile2028
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Current

variable {n : ℕ} {ι : Type*} [Fintype ι]
  {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {h a : ℝ} {ha : 0 < a} {κ cR cI : ι → ℝ} {v : ι → Fin (n + 1) → ℝ}
  {lam : ℝ} {z₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3} {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ}
  {α : ℝ} {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance packetFieldDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance packetFieldDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance packetFieldSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance packetFieldSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_packetPushback (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    ContDiffAt ℝ 2 (packetPushback a ha lam z₀ z w) y := by
  apply OAI.Analysis.PDE.Schauder.contDiffAt_physicalPushback_local hr
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  · exact (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy.le).of_le (by norm_num)
  · exact paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketParameterFields.hessianField_eq_packetPushback
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzU : z ∈ U) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)}
    (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    let x := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y
    let hx := paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.analytic.hessianField J hα (z,w)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetPushback a ha lam z₀ z w) y := by
  dsimp only
  let Ψ := paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)
  have hx := paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy
  have hxy := paddedPhysicalTransport_inverse (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz hz₀ hy.le
  apply C.analytic.hessianField_eq_local_pushback J hα hr z w
    (fun y => packetPaddedBackground n a ha lam (z,y)) Ψ (Ψ y) y hx
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  · exact (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy.le).of_le (by norm_num)
  · rfl
  · rw [C.background_value z hzU]
    simp only [pullPhysicalCoefficient,Ψ,hxy,packetPaddedBackgroundHessian]
  · rw [C.jacobian_value z hzU]
    simp only [packetTransportJ,physicalTransportJ,Ψ,hxy]
  · rw [C.curvature_value z hzU]
    simp only [packetTransportK,physicalTransportK,Ψ,hxy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketParameterFields.packetPushback_equation
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzU : z ∈ U) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hzero : C.analytic.periodicOperator J hrp hα (z,w) = 0)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    OAI.OLinearAlgebra.Moore.mooreDet (n + 2) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetPushback a ha lam z₀ z w) y) =
      packetPaddedSource R h a ha κ cR cI v lam (z,y) := by
  have hfield := C.hessianField_eq_packetPushback J hα hr hrd hz₀ hzU hz w hy
  have he := C.analytic.local_pushback_equation J hα hrp hzU w hzero _ _ _ y hfield
  rw [C.source_value z hzU] at he
  have hxy := paddedPhysicalTransport_inverse (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z)
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz hz₀ hy.le
  simpa only [pullPhysicalCoefficient,hxy,packetPushback] using! he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PacketParameterFields.packetPushback_positive
    (C : PacketParameterFields R h a ha κ cR cI v lam z₀ r α U)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))) (hα : 0 ≤ α) (hr : Continuous r)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3}
    (hzU : z ∈ U) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))))
    (hpos : C.analytic.PositiveAt J hα (z,w))
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (packetPushback a ha lam z₀ z w) y)).PosDef := by
  exact C.analytic.local_pushback_positive J hα z w hpos _ _ _ y
    (contDiffAt_packetPushback hr hrd hz₀ z hz w hy)
    (C.hessianField_eq_packetPushback J hα hr hrd hz₀ hzU hz w hy)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2028

noncomputable section WrapFile2029
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetFlowInverse (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (t : T) : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) :=
  flowInverse D.map (paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀)) t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (t : T) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) → ℝ :=
  OAI.Analysis.PDE.Schauder.physicalPushback (fun y => packetPaddedBackground n a ha lam (z,y))
    (packetFlowInverse D a z₀ z t) w

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetFlowInverse_map (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) {t : T} (ht : ‖t‖ < D.radius) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)) :
    D.map (t,packetFlowInverse D a z₀ z t y) =
      paddedPhysicalTransport (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y :=
  Function.invFun_eq ((D.bijective t ht).surjective _)

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetFlowInverse_into_domain (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    r (packetFlowInverse D a z₀ z t y) < 0 := by
  apply (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_preserves_domain (D.bijective t ht) (D.open_domain t ht) _).mpr
  exact paddedPhysicalTransport_into_domain (n + 1) a _ _ ha hz₀ hrd hy

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetFlowInverse_into_closed (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    r (packetFlowInverse D a z₀ z t y) ≤ 0 := by
  apply (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_preserves_closed_domain (D.bijective t ht) (D.closed_domain t ht) _).mpr
  apply (hrc _).mpr
  rw [paddedPhysicalTransport_defining (n + 1) a _ _ ha hz₀ hy]
  exact hy

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_packetFlowInverse (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) {t : T} (ht : ‖t‖ < D.radius)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    ContDiffAt ℝ ∞ (packetFlowInverse D a z₀ z t) y := by
  exact (OAI.Analysis.PDE.Dirichlet.ParameterDeformation.contDiff_inverseFamily_slice (U := {s : T | ‖s‖ < D.radius})
    (Φ := D.map) D.inverse_smooth ht).contDiffAt.comp y
    (contDiffAt_paddedPhysicalTransport_slice (n + 1) a _ _ ha hz hy)

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (hr : Continuous r) (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y < 0) :
    ContDiffAt ℝ 2 (packetFlowPushback D a ha lam z₀ z t w) y := by
  apply OAI.Analysis.PDE.Schauder.contDiffAt_physicalPushback_local hr
  · exact ((contDiff_packetPaddedBackground n a ha lam).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt.of_le (by norm_num)
  · exact (contDiffAt_packetFlowInverse D a ha z₀ z hz ht hy.le).of_le (by norm_num)
  · exact packetFlowInverse_into_domain D a ha z₀ z hz₀ ht hrd hy

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2029

noncomputable section WrapFile2031
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet
open OAI.Analysis.PDE.Dirichlet.ParameterDeformation OAI.Analysis.PDE.Green OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
  {n : ℕ} {R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4 → ℝ} {α : ℝ}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetFlowPushback_periodic (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    {t : T} (ht : ‖t‖ < D.radius) (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) (packetFlowPushback D a ha lam z₀ z t w) := by
  apply OAI.Analysis.PDE.Schauder.latticePeriodic_physicalPushback (packetPaddedBackground_periodic R a ha lam z)
  intro l x
  change OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily D.map t
    (paddedPhysicalTransport (n + 1) a _ _ (x + (paddedPhysicalSplit (n + 1)).symm (l,0))) = _
  rw [paddedPhysicalTransport_add]
  exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.inverseFamily_equivariant t (D.bijective t ht)
    ((paddedPhysicalSplit (n + 1)).symm (l,0)) (D.equivariant t l) _

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packetFlowPushback_boundary (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {t : T} (ht : ‖t‖ < D.radius)
    (hrd : ∀ x, r x < 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x < 0)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4)} (hy : paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y = 0) :
    packetFlowPushback D a ha lam z₀ z t w y = packetPaddedBackground n a ha lam (z,y) := by
  let x := packetFlowInverse D a z₀ z t y
  have hx : r x ≤ 0 := packetFlowInverse_into_closed D a ha z₀ z hz₀ ht hrc hy.le
  have hn : ¬ r x < 0 := by
    intro hn
    have hm := (D.open_domain t ht x).mpr hn
    rw [packetFlowInverse_map D a z₀ z ht y] at hm
    have hb := paddedPhysicalTransport_into_boundary (n + 1) a
      (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz₀ hrd hrc hy
    linarith
  unfold packetFlowPushback OAI.Analysis.PDE.Schauder.physicalPushback
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply (OAI.Analysis.Normed.Function.Holder.C2Holder.value w.val) (show x ∈ {x | r x ≤ 0} from hx)]
  have hw := w.property.1 (⟨x,hx⟩ : {x | r x ≤ 0}) hn
  rw [hw,add_zero]

omit [CompleteSpace T] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousOn_packetFlowPushback (D : OAI.Analysis.PDE.Dirichlet.ParameterDeformation.PeriodicDomainDeformation (Z := T) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)) r)
    (a : ℝ) (ha : 0 < a) (lam : ℝ) (z₀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {t : T} (ht : ‖t‖ < D.radius)
    (hrc : ∀ x, r x ≤ 0 ↔ paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) (paddedPhysicalSplit (n + 1)) (paddedLatticeBasis (m := n + 2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)))) : ContinuousOn (packetFlowPushback D a ha lam z₀ z t w)
      {y | paddedPhysicalDefining (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0} := by
  have hB : Continuous (fun y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 4) => packetPaddedBackground n a ha lam (z,y)) :=
    (contDiff_packetPaddedBackground n a ha lam).continuous.comp
      (continuous_const.prodMk continuous_id)
  apply hB.continuousOn.add ((OAI.Analysis.Normed.Function.Holder.continuousOn_boundedZeroExtension _).comp ?_ ?_)
  · intro y hy
    exact (contDiffAt_packetFlowInverse D a ha z₀ z hz ht hy).continuousAt.continuousWithinAt
  · intro y hy
    exact packetFlowInverse_into_closed D a ha z₀ z hz₀ ht hrc hy

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2031

noncomputable section WrapFile1009
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packet_padded_barrier_data {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖) (hz' : ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4) :
    ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n+1))
        (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)),
      PaddedPhysicalDataAt a z (packetPaddedBackground n a ha lam)
        (packetPaddedSource R h a ha κ cR cI v lam) D := by
  obtain ⟨D,hn,hl,hg,hB,hF⟩ := exists_packet_fixed_data_exact R h a hh ha κ cR cI v hfreq
    lam hlam z hz hz'
  refine ⟨D.padFourth,⟨?_,?_,?_,?_⟩⟩
  · intro x
    simpa only [OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData.padFourth,paddedPhysicalDefining_eq] using
      hl (dropFourth (n+2) x)
  · intro x hx
    have hx' : OAI.Analysis.PDE.Concentration.spatialDefiningFunction (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) (dropFourth (n+2) x) ≤ 0 := by
      simpa only [paddedPhysicalDefining_eq] using hx
    have he := (hg _ hx').1.comp_tendsto (dropFourth (n+2)).continuous.continuousAt
    filter_upwards [he] with y hy
    change D.defining (dropFourth (n+2) y) = paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) y
    rw [paddedPhysicalDefining_eq]
    exact hy
  · funext x
    change D.background (dropFourth (n+2) x) = _
    rw [hB]
    rfl
  · funext x
    change D.density (dropFourth (n+2) x) = _
    rw [hF]
    rfl

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1009

noncomputable section WrapFile1010
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_packet_family_with_locally_uniform_barriers {n : ℕ} {ι : Type*} [Fintype ι]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a) (κ cR cI : ι → ℝ) (v : ι → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam) (zbase : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hzbase : zbase ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    ∃ D : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n+1))
        (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)),
      (∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a,
        PaddedPhysicalDataAt a z (packetPaddedBackground n a ha lam)
          (packetPaddedSource R h a ha κ cR cI v lam) (D z)) ∧
      ∀ z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a,
        ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
          ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ z ∈ closedBall z₀ ρ,
            ∀ S : PeriodicQuaternionicSolution (D z), ∀ x,
              paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
              B*paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ S.u x ∧
              S.u x ≤ c*paddedPhysicalDefining (n+1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x := by
  classical
  obtain ⟨D₀,hD₀⟩ := exists_packet_padded_barrier_data R h a hh ha κ cR cI v hfreq
    lam hlam zbase hzbase.1.le hzbase.2.le
  have hex : ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3,
      ∃ D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit (n+1))
        (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R)),
        z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a → PaddedPhysicalDataAt a z
          (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam) D := by
    intro z
    by_cases hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a
    · obtain ⟨D,hD⟩ := exists_packet_padded_barrier_data R h a hh ha κ cR cI v hfreq
        lam hlam z hz.1.le hz.2.le
      exact ⟨D,fun _ => hD⟩
    · exact ⟨D₀,fun h => (hz h).elim⟩
  choose D hD using hex
  refine ⟨D,hD,?_⟩
  intro z₀ hz₀
  exact local_uniform_paddedPhysical_barriers_of_smooth_data a ha z₀ hz₀
    (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam)
    (contDiff_packetPaddedBackground n a ha lam)
    (contDiff_packetPaddedSource R h a hh ha κ cR cI v lam) D hD

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1010

noncomputable section WrapFile2036
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem paddedPhysicalTransport_inverse_germ (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    (fun y => paddedPhysicalTransport d a τ τ₀ (paddedPhysicalTransport d a τ₀ τ y))
      =ᶠ[𝓝 x] id := by
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ₀ ha ht₀
    (hx.trans (show (0 : ℝ) ≤ 1 by norm_num))
  have hp : Continuous (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 => (paddedPhysicalSplit d y).2) :=
    continuous_snd.comp (paddedPhysicalSplit d).continuous
  have hc : ContinuousAt (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ (paddedPhysicalSplit d y).2) x := by
    have hc₀ : ContinuousAt (fun q : Option (Fin d) → ℂ => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q)
        (paddedPhysicalSplit d x).2 :=
      (contDiffAt_physicalCoordinates_joint a τ₀ _ hr.1).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    exact ContinuousAt.comp (g := fun q : Option (Fin d) → ℂ => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q)
      (f := fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 => (paddedPhysicalSplit d y).2)
      (x := x) hc₀ hp.continuousAt
  have hN : ContinuousAt (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 =>
      Real.sqrt 2 • τ + a • OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ (paddedPhysicalSplit d y).2 none) x :=
    continuousAt_const.add (((continuous_apply none).continuousAt.comp hc).const_smul a)
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hx
  filter_upwards [hp.continuousAt.preimage_mem_nhds ((OAI.Analysis.Calculus.Current.isOpen_physicalRegularDomain τ₀).mem_nhds hr),
    hN.eventually_ne (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu)] with y hy hNy
  apply (paddedPhysicalSplit d).injective
  rw [paddedPhysicalTransport_split,paddedPhysicalTransport_split]
  refine Prod.ext rfl ?_
  change OAI.Analysis.Calculus.Current.physicalFiberInverse a τ₀
    (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ (OAI.Analysis.Calculus.Current.physicalFiberInverse a τ
      (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ (paddedPhysicalSplit d y).2))) = _
  rw [OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ _ ha.ne' hNy hy.2]
  exact OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ₀ _ ha.ne' hy.1 hy.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalTransportJ_surjective (d : ℕ) (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖)
    {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4} (hx : paddedPhysicalDefining d a τ₀ x ≤ 0) :
    Function.Surjective (physicalTransportJ d a τ₀ (τ,x)) := by
  have hy : paddedPhysicalDefining d a τ (paddedPhysicalTransport d a τ₀ τ x) ≤ 0 :=
    (paddedPhysicalTransport_defining d a τ₀ τ ha ht hx).trans_le hx
  have hf := (contDiffAt_paddedPhysicalTransport_slice d a τ₀ τ ha ht₀ hx).differentiableAt (by simp)
  have hg := (contDiffAt_paddedPhysicalTransport_slice d a τ τ₀ ha ht hy).differentiableAt (by simp)
  have hcomp := hg.hasFDerivAt.comp x hf.hasFDerivAt
  have hid : HasFDerivAt
      (fun y => paddedPhysicalTransport d a τ τ₀ (paddedPhysicalTransport d a τ₀ τ y))
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).congr_of_eventuallyEq
    (paddedPhysicalTransport_inverse_germ d a τ₀ τ ha ht₀ ht hx)
  have he := hcomp.unique hid
  intro w
  refine ⟨(fderiv ℝ (paddedPhysicalTransport d a τ₀ τ) x) w,?_⟩
  exact congrArg (fun L => L w) he

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2036

noncomputable section WrapFile1794
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricIFTDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricIFTDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricIFTSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricIFTSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricIFTC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance geometricIFTC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasGeometricSolutionCurves_of_invertible
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (B₀ f : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hB₀p : LatticePeriodic e b B₀) (hfp : LatticePeriodic e b f)
    (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hBp : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiff ℝ 2 ψ) (hψp : LatticePeriodic e b ψ)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψ₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hinv : (fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots B hBp) u).IsInvertible) :
    HasSmoothGeometricSolutionCurves e b r ψ B₀ hΩK α := by
  obtain ⟨J⟩ := OAI.Analysis.PDE.Schauder.nonempty_latticeJetLifts (by omega) e b hK hr hrp hbounded hreg hΩK hα hα1
  have hgp : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (B+u.val))) := by
    change LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B+OAI.Analysis.Normed.Function.Holder.C2Holder.value u.val))
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_add]
    exact hBp.add u.property.2
  have hH (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val) ψ x (hψ₂ x)
  intro D
  obtain ⟨C⟩ := D.nonempty_fields hK hr.continuous hrp hbounded hα.le hα1
    B₀ f hB₀ hf hB₀p.fderiv.fderiv hfp
  have hI : IsOpen {t : ℝ | |t| < D.radius} := isOpen_lt continuous_abs continuous_const
  have h0 : (0 : ℝ) ∈ {t | |t| < D.radius} := by simpa using D.radius_pos
  have hbase := C.fields.background_add_second_eq J h0 D.at_zero B hB₂ u
  have hzero := C.periodicOperator_zero_of_equation J hrp h0 D.at_zero hα.le (B+u.val) u hbase
    (fun x ↦ by rw [hH x]; exact heq x x.property)
  have hshift := fderiv_periodicMooreDirichletOperator_shift hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots
    B (B+u.val) hBp hgp u rfl
  have hder := C.partial_fderiv_zero_isInvertible J hrp hα.le hI h0 D.at_zero hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) (B+u.val) hgp u hbase
    (by rw [hshift]; exact hinv)
  have hpositive := C.fields.positiveAt_zero_of_quadratic J h0 D.at_zero hα.le (B+u.val) u hbase
    (fun x ↦ by
      rw [hH x]
      exact (complexify_posDef_iff_unit_sphere _
        (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp (hpos x x.property))
  obtain ⟨v,hv,hv0,hvalue⟩ := C.exists_smooth_geometric_curve hn J hK
    (hr.of_le (by simp)) hrp hbounded hrpos (hB₀.of_le (by simp)) hB₀p
    ψ hψ.contDiffOn hψ.continuous.continuousOn hψp (fun x hx ↦ hpos x hx.le) hψbd
    (fun x hx ↦ heq x hx.le) D.bijective D.inverse_smooth
    (fun t ht l x ↦ D.equivariant t l x) D.open_domain D.closed_domain
    hα.le hI h0 u hzero hder hpositive
  let inc : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) →L[ℝ] (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  refine ⟨fun t ↦ inc (v t),?_,hvalue⟩
  exact inc.contDiff.contDiffAt.comp 0 hv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1794

noncomputable section WrapFile1802
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC4DualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC4DualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC4SecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC4SecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC4C2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance roughC4C2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_C4_representative_of_invertible [Nontrivial (CoordinateSpace n 4)]
    (hn : 1 ≤ n) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (B₀ f : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hB₀p : LatticePeriodic e b B₀) (hfp : LatticePeriodic e b f)
    (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hBp : LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value B)))
    (hB₀v : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value B x = B₀ x)
    (hB₁ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative B x = fderiv ℝ B₀ x)
    (hB₂ : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (u : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hpos : ∀ x : {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x)).PosDef)
    (heq : ∀ x : {x | r x ≤ 0},
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x) = f x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hinv : (fderiv ℝ (periodicMooreDirichletOperator hΩ hclosure
      (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots B hBp) u).IsInvertible) :
    ∃ ψ : (CoordinateSpace n 4) → ℝ, ContDiff ℝ 4 ψ ∧ LatticePeriodic e b ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (B+u.val) x = ψ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (B+u.val) x = fderiv ℝ ψ x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
        fderiv ℝ (fderiv ℝ ψ) x) ∧
      (∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) ∧
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x) := by
  obtain ⟨v,hv,hvp,hvbd,hv₀,hv₁,hv₂⟩ := exists_full_potential_C2_representative hn hK
    hr hrp hbounded hreg B₀ (hB₀.of_le (by simp)) hB₀p B hB₀v hB₁ hB₂ u
  have hH (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val)) x =
        quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val) v x (hv₂ x)
  have hvpos (x : (CoordinateSpace n 4)) (hx : r x ≤ 0) : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x)).PosDef := by
    rw [← hH ⟨x,hx⟩]
    exact hpos ⟨x,hx⟩
  have hveq (x : (CoordinateSpace n 4)) (hx : r x ≤ 0) : OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots v x) = f x := by
    rw [← hH ⟨x,hx⟩]
    exact heq ⟨x,hx⟩
  have hc := hasGeometricSolutionCurves_of_invertible hn hK hr hrp hbounded hreg hrpos
    hα hα1 B₀ f hB₀ hf hB₀p hfp B hBp hB₂ u v hv hvp hvbd hv₂ hvpos hveq hΩ hclosure hinv
  obtain ⟨ψ,hψ,hψp,hψ₀,hψ₁,hψ₂⟩ := hc.to_two.exists_periodic_C4_representative hn hK
    hr hrp hbounded hreg hv hvp hB₀ f hf hvpos hveq
  have hjet₂ (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (B+u.val) x =
      fderiv ℝ (fderiv ℝ ψ) x := (hv₂ x).trans (hψ₂ x x.property).symm
  have hnew (x : {x | r x ≤ 0}) :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (B+u.val) ψ x (hjet₂ x)
  refine ⟨ψ,hψ,hψp,(fun x hx ↦ (hψ₀ x hx.le).trans (hvbd x hx)),
    (fun x ↦ (hv₀ x).trans (hψ₀ x x.property).symm),
    (fun x ↦ (hv₁ x).trans (hψ₁ x x.property).symm),hjet₂,?_,?_⟩
  · intro x hx
    rw [← hnew ⟨x,hx⟩]
    exact hpos ⟨x,hx⟩
  · intro x hx
    rw [← hnew ⟨x,hx⟩]
    exact heq ⟨x,hx⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1802

noncomputable section WrapFile1803
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityOpenFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityOpenFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityOpenSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance continuityOpenSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolution.solvable_near
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀)
    (hF₀ : ContDiff ℝ ∞ F₀) (hF₁ : ContDiff ℝ ∞ F₁)
    (hrp : LatticePeriodic e lat r) (hB₀p : LatticePeriodic e lat B₀)
    (hF₀p : LatticePeriodic e lat F₀) (hF₁p : LatticePeriodic e lat F₁)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) [Nonempty {x | r x ≤ 0}]
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    (s : SmoothPathSolution e lat r B₀ F₀ F₁) :
    ∀ᶠ t in 𝓝 s.t, t ∈ Icc (0 : ℝ) 1 → SmoothPathSolvable e lat r B₀ F₀ F₁ t := by
  let : NeZero n := ⟨by omega⟩
  let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := fun x hx => (show r x < 0 from hx).le
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
    rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
  obtain ⟨B,_,_,_,hBv,hB₁,hB₂,hBp⟩ := exists_periodic_C2Holder_jet
    (hΩD := hΩD) (α := (1/2:ℝ)) e lat hK hr.continuous hrp hbounded B₀
    (hB₀.of_le (by simp)) hB₀p (by norm_num) (by norm_num)
  have hrough := s.rough_continuation hn e lat hK hr (hB₀.of_le (by simp))
    (hF₀.of_le (by simp)) (hF₁.of_le (by simp)) hrp hB₀p hF₀p hF₁p hbounded
    hreg hrpos hpos₀ hpos₁ hΩ hclosure (by norm_num : (0:ℝ)<1/2) (by norm_num)
    B hBp hB₂
  filter_upwards [hrough] with t ht
  intro hparam
  obtain ⟨u,hupos,hueq,huinv⟩ := ht
  have hft : ContDiff ℝ ∞ (densityPath F₀ F₁ t) :=
    (contDiff_const.mul hF₀).add (contDiff_const.mul hF₁)
  obtain ⟨ψ,hψ,hψp,hψbd,_,_,_,hψpos,hψeq⟩ :=
    exists_periodic_C4_representative_of_invertible hn hK hr hrp hbounded hreg
      (fun x hx => hrpos x hx.le) (by norm_num : (0:ℝ)<1/2) (by norm_num)
      B₀ (densityPath F₀ F₁ t) hB₀ hft hB₀p (densityPath_periodic e lat hF₀p hF₁p t)
      B hBp hBv hB₁ hB₂ u hupos hueq hΩ hclosure huinv
  exact OAI.Analysis.PDE.Dirichlet.SmoothPathSolvable.of_classical_potential e lat hparam (hB₀.of_le (by simp)) hB₀p
    ψ hψ hψp hψbd hψpos hψeq

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1803

noncomputable section WrapFile1908
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_densityPath_solvable
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (CoordinateSpace (n+1) 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hFp : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∀ t ∈ Icc (0 : ℝ) 1, SmoothPathSolvable e lat r B₀ (initialDensity B₀ r) F t := by
  let : Nonempty {x | r x ≤ 0} := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  have hF₀ : ContDiff ℝ ∞ (initialDensity B₀ r) := contDiff_initialDensity_infty hB₀ hr
  have hp₀ := initialDensity_periodic e lat hBp hrp
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by simp)) (hr.of_le (by simp)) (hbase x hx) (hrpos x hx)
  apply moore_densityPath_solvable_of_open e lat hK hr hB₀ hF hrp hBp hFp
    hbounded hne hreg hrpos hbase hdet hpos
  intro s
  exact s.solvable_near (by omega) e lat hK hr hB₀ hF₀ hF hrp hBp hp₀ hFp
    hbounded hreg hrpos hpos₀ hpos

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_moore_dirichlet_C4
    (e : (CoordinateSpace (n+1) 4) ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r B₀ F : (CoordinateSpace (n+1) 4) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hB₀ : ContDiff ℝ ∞ B₀) (hF : ContDiff ℝ ∞ F)
    (hrp : LatticePeriodic e lat r) (hBp : LatticePeriodic e lat B₀)
    (hFp : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K) (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hpos : ∀ x, r x ≤ 0 → 0 < F x) :
    ∃ ψ : (CoordinateSpace (n+1) 4) → ℝ, ContDiff ℝ 4 ψ ∧ LatticePeriodic e lat ψ ∧
      (∀ x, r x = 0 → ψ x = B₀ x) ∧
      (∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) ∧
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n+1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) := by
  have hs := moore_densityPath_solvable e lat hK hr hB₀ hF hrp hBp hFp
    hbounded hne hreg hrpos hbase hdet hpos 1 (by constructor <;> norm_num)
  have hF₀ := contDiff_initialDensity_infty hB₀ hr
  have hpos₀ : ∀ x, r x ≤ 0 → 0 < initialDensity B₀ r x := fun x hx =>
    initialDensity_pos (hB₀.of_le (by simp)) (hr.of_le (by simp)) (hbase x hx) (hrpos x hx)
  exact hs.classical_endpoint (hr.of_le (by simp)) (hB₀.of_le (by simp))
    hF₀.continuous hF.continuous hBp hreg hpos₀ hpos

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1908

noncomputable section WrapFile1909
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicData.exists_C4_potential
    {m : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    ∃ ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ, ContDiff ℝ 4 ψ ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b ψ ∧
      (∀ x, D.defining x = 0 → ψ x = D.background x) ∧
      (∀ x, D.defining x ≤ 0 →
        (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) ∧
      (∀ x, D.defining x ≤ 0 →
        OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = D.density x) := by
  cases m with
  | zero => have hm := D.dimension; omega
  | succ n =>
    let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
    let : FiniteDimensional ℝ V := finiteDimensional_transverse_of_split (e := e)
    by_cases hne : {x | D.defining x ≤ 0}.Nonempty
    · exact OAI.Analysis.PDE.Dirichlet.exists_periodic_moore_dirichlet_C4 e b D.compact
        D.defining_smooth D.background_smooth D.density_smooth
        D.defining_periodic D.background_periodic D.density_periodic
        D.bounded hne D.regular D.defining_positive D.background_nonnegative
        D.background_degenerate D.density_positive
    · refine ⟨D.background, D.background_smooth.of_le (by simp),
        D.background_periodic, ?_, ?_, ?_⟩
      · intro x hx; rfl
      · intro x hx; exact (hne ⟨x, hx⟩).elim
      · intro x hx; exact (hne ⟨x, hx⟩).elim

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1909

noncomputable section WrapFile1959
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicData.nonempty_solution
    {m : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    Nonempty (PeriodicQuaternionicSolution D) := by
  let : FiniteDimensional ℝ P := b.finiteDimensional_of_finite
  let : FiniteDimensional ℝ V := finiteDimensional_transverse_of_split e
  let : Nontrivial (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) := by
    obtain ⟨v,w,hvw⟩ := exists_pair_ne V
    exact ⟨⟨e.symm (0,v),e.symm (0,w),fun h =>
      hvw (congrArg Prod.snd (e.symm.injective h))⟩⟩
  obtain ⟨ψ,hψ,hψp,hψbd,hψpos,hψeq⟩ := D.exists_C4_potential
  obtain ⟨g,hg,hgp,hgv,_hgD,hgDD⟩ :=
    OAI.Analysis.PDE.Dirichlet.exists_smooth_periodic_moore_representative D.dimension e b D.compact
      D.defining_smooth D.defining_periodic D.bounded D.regular D.defining_positive
      D.background D.density ψ D.background_smooth D.density_smooth
      (hψ.of_le (by norm_num)) D.background_periodic D.density_periodic
      hψp hψbd hψpos hψeq
  have hH (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) (hx : D.defining x ≤ 0) :
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x = OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x := by
    unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
    congr 1
    ext i j
    rw [hgDD x hx]
  refine ⟨D.solutionOfPotential g hg hgp ?_ ?_ ?_⟩
  · intro x hx
    exact (hgv x hx.le).trans (hψbd x hx)
  · intro x hx
    rw [hH x hx]
    exact hψpos x hx
  · intro x hx
    rw [hH x hx]
    exact hψeq x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourSlotDirichletExistence : FourSlotDirichletExistence := by
  intro m P V ι _ _ _ _ _ _ e b D
  exact D.nonempty_solution

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem threeSlotDirichletExistence
    {m : ℕ} {P V ι : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] [Fintype ι]
    {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 3 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.threeSlots e b) :
    Nonempty (PeriodicQuaternionicSolution D) :=
  threeSlotDirichlet_of_fourSlot fourSlotDirichletExistence D

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1959

noncomputable section WrapFile1962
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

section Data
variable {d : ℕ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedPhysicalDataAt.defining_eq
    {a : ℝ} {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))} {B F : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b}
    (hD : PaddedPhysicalDataAt a z B F D) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0) :
    D.defining x = paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x :=
  (hD.defining_germ x hx).eq_of_nhds

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedPhysicalDataAt.interior
    {a : ℝ} {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))} {B F : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ}
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b}
    (hD : PaddedPhysicalDataAt a z B F D) (x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) :
    D.defining x < 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0 := by
  constructor
  · intro hx
    rwa [hD.defining_eq ((hD.closed x).mp hx.le)] at hx
  · intro hx
    rwa [hD.defining_eq hx.le]

end Data

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PaddedSolutionFamily (dim : ℕ) (a : ℝ)
    {ι : Type*} [Fintype ι]
    (b : Basis ι ℝ ((Fin (dim + 1) → ℝ) × (Fin (dim + 1) → ℝ)))
    (B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (dim + 1) 4 → ℝ) where
  data : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit dim) b
  solution : ∀ z, PeriodicQuaternionicSolution (data z)
  physical : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, PaddedPhysicalDataAt a z B F (data z)
  barriers : ∀ z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a,
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ C c : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z ∈ closedBall z₀ ρ, ∀ x,
        paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
          C * paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ (solution z).u x ∧
          (solution z).u x ≤ c * paddedPhysicalDefining dim a (OAI.Analysis.PDE.Green.energyComplexTime z) x

namespace PaddedSolutionFamily

variable {d : ℕ} {ι : Type*} [Fintype ι]

variable {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}
  (S : PaddedSolutionFamily d a b B F)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalValue (p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) : ℝ := (S.solution p.1).u p.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def referenceValue (z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) : ℝ :=
  (S.solution p.1).u
    (paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalValue_periodic (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => S.physicalValue (z,x)) :=
  (S.solution z).periodic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem referenceValue_periodic (z₀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b (fun x => S.referenceValue z₀ (z,x)) := by
  let f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ := (S.solution z).u
  have hf : OAI.Analysis.PDE.Dirichlet.LatticePeriodic (paddedPhysicalSplit d) b f := (S.solution z).periodic
  exact latticePeriodic_comp_paddedPhysicalTransport d a
    (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) b (f := f) hf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem referenceValue_self (ha : 0 < a) {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    S.referenceValue z₀ (z₀,x) = (S.solution z₀).u x := by
  unfold PaddedSolutionFamily.referenceValue
  rw [paddedPhysicalTransport_self d a _ ha hz₀ hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem referenceValue_slice_smooth (ha : 0 < a) {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0) :
    ContDiffAt ℝ ∞ (fun y => S.referenceValue z₀ (z,y)) x := by
  let f : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ := (S.solution z).u
  have hf : ContDiff ℝ ∞ f := (S.solution z).smooth
  have hT : ContDiffAt ℝ ∞
      (paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z)) x :=
    contDiffAt_paddedPhysicalTransport_slice d a _ _ ha hz₀ hx
  exact hf.contDiffAt.comp x hT

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem referenceValue_boundary (ha : 0 < a) (z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) {z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz : z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x = 0) :
    S.referenceValue z₀ (z,x) = 0 := by
  have he := (paddedPhysicalTransport_defining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
    (OAI.Analysis.PDE.Green.energyComplexTime z) ha hz.1.le hx.le).trans hx
  exact (S.solution z).boundary _ (((S.physical z hz).defining_eq he.le).trans he)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem referenceValue_inverse (ha : 0 < a) {z₀ z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz₀ : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z₀‖) (hz : a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖)
    {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)} (hy : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) y ≤ 0) :
    S.referenceValue z₀
      (z,paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) y) =
      S.physicalValue (z,y) := by
  unfold PaddedSolutionFamily.referenceValue PaddedSolutionFamily.physicalValue
  rw [paddedPhysicalTransport_inverse d a _ _ ha hz hz₀ hy]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem referenceValue_barriers (ha : 0 < a) {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)}
    (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ C c : ℝ, 0 < c ∧ c ≤ C ∧ ∀ z ∈ closedBall z₀ ρ, ∀ x,
        paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0 →
          C * paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤
            S.referenceValue z₀ (z,x) ∧
          S.referenceValue z₀ (z,x) ≤
            c * paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x := by
  obtain ⟨ρ,hρ,hρsub,C,c,hc,hcC,hbound⟩ := S.barriers z₀ hz₀
  refine ⟨ρ,hρ,hρsub,C,c,hc,hcC,?_⟩
  intro z hz x hx
  have he := paddedPhysicalTransport_defining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
    (OAI.Analysis.PDE.Green.energyComplexTime z) ha (hρsub hz).1.le hx
  simpa only [he,PaddedSolutionFamily.referenceValue] using
    hbound z hz (paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
      (OAI.Analysis.PDE.Green.energyComplexTime z) x) (he.trans_le hx)

end PaddedSolutionFamily

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_packetSolutionFamily {n : ℕ} {κIndex : Type*} [Fintype κIndex]
    (R : OAI.Analysis.Calculus.Current.SpatialSpace (n+1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n+1))
    (h a : ℝ) (hh : 0 < h) (ha : 0 < a)
    (κ cR cI : κIndex → ℝ) (v : κIndex → Fin (n+1) → ℝ)
    (hfreq : ∀ i j, ∃ l : ℤ, inner ℝ (OAI.Analysis.PDE.Concentration.packetSpatialFrequency (κ i) (v i))
      (R (EuclideanSpace.single (finSuccEquiv (n+1) j) 1)) = (l : ℝ)*(2*Real.pi)/100)
    (lam : ℝ) (hlam : 0 < lam) (zbase : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)
    (hzbase : zbase ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) :
    Nonempty (PaddedSolutionFamily (n+1) a
      (paddedLatticeBasis (m := n+2) (OAI.Analysis.PDE.Concentration.packetSpatialBasis R))
      (packetPaddedBackground n a ha lam) (packetPaddedSource R h a ha κ cR cI v lam)) := by
  classical
  obtain ⟨D,hD,hbar⟩ := exists_packet_family_with_locally_uniform_barriers
    R h a hh ha κ cR cI v hfreq lam hlam zbase hzbase
  let S : ∀ z, PeriodicQuaternionicSolution (D z) :=
    fun z => Classical.choice (D z).nonempty_solution
  refine ⟨⟨D,S,hD,?_⟩⟩
  intro z₀ hz₀
  obtain ⟨ρ,hρ,hρsub,C,c,hc,hcC,hbound⟩ := hbar z₀ hz₀
  exact ⟨ρ,hρ,hρsub,C,c,hc,hcC,fun z hz => hbound z hz (S z)⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1962

noncomputable section WrapFile1971
noncomputable section
open Set Filter Module
open scoped Topology ContDiff ComplexOrder
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.eq_on_closed_of_same_data
    {D D' : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
    (S : PeriodicQuaternionicSolution D) (S' : PeriodicQuaternionicSolution D')
    (hi : ∀ x, D'.defining x < 0 ↔ D.defining x < 0)
    (hc : ∀ x, D'.defining x ≤ 0 ↔ D.defining x ≤ 0)
    (hB : D'.background = D.background)
    (hF : ∀ x, D.defining x < 0 → D'.density x = D.density x) :
    ∀ x, D.defining x ≤ 0 → S'.u x = S.u x := by
  have hz (x) (hx : D.defining x = 0) : D'.defining x = 0 := by
    apply le_antisymm ((hc x).mpr hx.le)
    by_contra hn
    have hn' : D'.defining x < 0 := lt_of_not_ge hn
    have := (hi x).mp hn'
    linarith
  have hh := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice D.dimension e b D.compact
    ((D.background_smooth.add S'.smooth).of_le (by simp)).contDiffOn
    ((D.background_smooth.add S.smooth).of_le (by simp)).contDiffOn
    (D.defining_smooth.of_le (by simp))
    (D.background_smooth.continuous.add S'.smooth.continuous).continuousOn
    (D.background_smooth.continuous.add S.smooth.continuous).continuousOn
    D.bounded D.defining_periodic (D.background_periodic.add S'.periodic)
    (D.background_periodic.add S.periodic)
    (fun x hx ↦ D.defining_positive x hx.le)
    (fun x hx ↦ by simpa only [hB] using S'.admissible x ((hi x).mpr hx))
    S.admissible
    (fun x hx ↦ by
      rw [← hB, S'.equation x ((hi x).mpr hx), hB, S.equation x hx, hF x hx])
    (fun x hx ↦ by rw [S'.boundary x (hz x hx), S.boundary x hx])
  intro x hx
  exact add_left_cancel (hh x hx)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1971

noncomputable section WrapFile1965
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Concentration OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Topology ContDiff

variable {d : ℕ} {ι : Type*} [Fintype ι] {a : ℝ}
  {b : Basis ι ℝ ((Fin (d + 1) → ℝ) × (Fin (d + 1) → ℝ))}
  {B F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 × OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4 → ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PaddedSolutionFamily.local_physical_representative
    (S : PaddedSolutionFamily d a b B F) (ha : 0 < a)
    {z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)} (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a) {x₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)}
    (hx₀ : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x₀ ≤ 0)
    {O : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4))} (hO : IsOpen O) (hxO : (z₀,x₀) ∈ O)
    {g : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ} (hg : ContDiffOn ℝ ∞ g O)
    (he : ∀ p ∈ O, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
      paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) p.2 ≤ 0 →
      g p = S.referenceValue z₀ p) :
    ∃ V : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)), IsOpen V ∧ (z₀,x₀) ∈ V ∧
      ∃ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → ℝ, ContDiffOn ℝ ∞ u V ∧
        ∀ p ∈ V, p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a →
          paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2 ≤ 0 →
          u p = S.physicalValue p := by
  let H : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) := fun p =>
    (p.1,paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) (OAI.Analysis.PDE.Green.energyComplexTime z₀) p.2)
  let R : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) :=
    {p | (paddedPhysicalSplit d p.2).2 ∈ OAI.Analysis.Calculus.Current.physicalRegularDomain (OAI.Analysis.PDE.Green.energyComplexTime p.1)}
  have hR : IsOpen R :=
    (isOpen_jointPhysicalRegular d).preimage
      (((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).continuous.comp continuous_fst).prodMk
        (continuous_snd.comp ((paddedPhysicalSplit d).continuous.comp continuous_snd)))
  have hH : ∀ p ∈ R, ContDiffAt ℝ ∞ H p := by
    intro p hp
    have hc : ContDiff ℝ ∞ (fun q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4) => (OAI.Analysis.PDE.Green.energyComplexTime q.1,q.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
    have hcomp := (contDiffAt_paddedPhysicalTransport_reverse_regular d a
      (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime p.1) hp).comp p hc.contDiffAt
    exact contDiffAt_fst.prodMk hcomp
  let V : Set ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 4)) := R ∩ H ⁻¹' O
  have hV : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    exact inter_mem (hR.mem_nhds hp.1)
      ((hH p hp.1).continuousAt.preimage_mem_nhds (hO.mem_nhds hp.2))
  have hxR : (z₀,x₀) ∈ R :=
    OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀.1.le
      (hx₀.trans (by norm_num : (0 : ℝ) ≤ 1))
  have hxH : H (z₀,x₀) = (z₀,x₀) := by
    dsimp only [H]
    rw [paddedPhysicalTransport_self d a _ ha hz₀.1.le hx₀]
  refine ⟨V,hV,⟨hxR,by simpa only [mem_preimage,hxH] using hxO⟩,
    g ∘ H,?_,?_⟩
  · exact hg.comp (fun p hp => (hH p hp.1).contDiffWithinAt) (fun p hp => hp.2)
  · intro p hp hpz hpx
    have href : paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (H p).2 ≤ 0 :=
      (paddedPhysicalTransport_defining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1)
        (OAI.Analysis.PDE.Green.energyComplexTime z₀) ha hz₀.1.le hpx).trans_le hpx
    exact (he (H p) hp.2 hpz href).trans
      (S.referenceValue_inverse ha hz₀.1.le hpz.1.le hpx)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1965
