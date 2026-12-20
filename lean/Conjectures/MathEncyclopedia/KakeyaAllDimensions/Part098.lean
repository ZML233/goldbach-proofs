import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part088
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part090
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part092
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part093

noncomputable section WrapFile1921
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterHessianDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterHessianDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterHessianSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterHessianSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterHessianEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterHessianEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterHessianMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterHessianMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ParameterJetFields.hessianField (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
    (C.background p.1 + transformedHessianField hα (C.jacobian p.1)
      (C.curvature p.1) (J.first p.2) (J.second p.2))

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.contDiffOn_hessianField
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) :
    ContDiffOn ℝ ∞ (C.hessianField J hα) {p | p.1 ∈ U} := by
  have hB₀ : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.background p.1) {p | p.1 ∈ U} :=
    C.background_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hJ : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.jacobian p.1) {p | p.1 ∈ U} :=
    C.jacobian_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hT : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.curvature p.1) {p | p.1 ∈ U} :=
    C.curvature_smooth.comp contDiffOn_fst (fun p hp => hp)
  have hp : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.first p.2) {p | p.1 ∈ U} :=
    (J.first.contDiff.comp contDiff_snd).contDiffOn
  have hB : ContDiffOn ℝ ∞ (fun p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => J.second p.2) {p | p.1 ∈ U} :=
    (J.second.contDiff.comp contDiff_snd).contDiffOn
  let L : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
  exact L.contDiff.comp_contDiffOn (hB₀.add (contDiffOn_transformedHessianField hα hJ hT hp hB))

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.hessianField_periodic
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) {z : Z} (hz : z ∈ U) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)))) := by
  apply holder_periodic_of_value_eq e b hr
  intro x y l hy
  have hBg := holder_value_eq_of_periodic e b (C.background z) (C.background_periodic z hz) x y l hy
  have hJ := holder_value_eq_of_periodic e b (C.jacobian z) (C.jacobian_periodic z hz) x y l hy
  have hT := holder_value_eq_of_periodic e b (C.curvature z) (C.curvature_periodic z hz) x y l hy
  have hp := holder_value_eq_of_periodic e b (J.first v) (J.first_periodic v) x y l hy
  have hB := holder_value_eq_of_periodic e b (J.second v) (J.second_periodic v) x y l hy
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) y +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα (C.jacobian z)
        (C.curvature z) (J.first v) (J.second v)) y) (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) =
    OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x +
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα (C.jacobian z)
        (C.curvature z) (J.first v) (J.second v)) x) (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j))
  congr 1
  funext i j
  simp only [add_apply,value_transformedHessianField,hBg,hJ,hT,hp,hB]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1921

noncomputable section WrapFile1925
open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance familyPositiveDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance familyPositiveDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance familyPositiveSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance familyPositiveSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def ParameterJetFields.PositiveAt (C : ParameterJetFields r α U e b)
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : Prop :=
  ∀ x : {x | r x ≤ 0}, ∀ q ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
    0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα p) x) q).re

omit [CompleteSpace Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.eventually_positive_hessianField
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hpos : C.PositiveAt J hα (z₀,v₀)) :
    ∀ᶠ p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) in 𝓝 (z₀,v₀), p.1 ∈ U ∧ C.PositiveAt J hα p := by
  have hopen : IsOpen {p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) | p.1 ∈ U} := hU.preimage continuous_fst
  have hA : ContinuousAt (C.hessianField J hα) (z₀,v₀) :=
    ((C.contDiffOn_hessianField J hα (z₀,v₀) hz₀).contDiffAt
      (hopen.mem_nhds hz₀)).continuousAt
  have hnear : ∀ᶠ p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) in 𝓝 (z₀,v₀), p.1 ∈ U := hopen.mem_nhds hz₀
  have hp := eventually_unit_positive_periodic_holder e b hK hr hrp hbounded
    (C.hessianField J hα) hA
    (hnear.mono (fun p hp => C.hessianField_periodic J hrp hα hp p.2)) hpos
  exact hnear.and hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.exists_implicit_family_near
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    {N : Set (Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, (z,v z) ∈ N ∧ C.periodicOperator J hrp hα (z,v z) = 0 := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr continuous_const⟩
  have hopen : IsOpen {p : Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) | p.1 ∈ U} := hU.preimage continuous_fst
  have hQ := (C.contDiffOn_periodicOperator J hrp hα hU (z₀,v₀) hz₀).contDiffAt
    (hopen.mem_nhds hz₀)
  exact exists_smooth_implicit_family (C.periodicOperator J hrp hα) z₀ v₀ hQ hzero hder hN

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.exists_positive_implicit_family
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.PositiveAt J hα (z₀,v₀)) :
    ∃ v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v z₀ ∧ v z₀ = v₀ ∧
      ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ C.periodicOperator J hrp hα (z,v z) = 0 ∧
        C.PositiveAt J hα (z,v z) := by
  let N : Set (Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) := {p | p.1 ∈ U ∧ C.PositiveAt J hα p}
  have hN : N ∈ 𝓝 (z₀,v₀) := C.eventually_positive_hessianField J hK hr hrp hbounded hα hU hz₀ v₀ hpos
  obtain ⟨v,hv,hv0,hev⟩ := C.exists_implicit_family_near J hr hrp hα hU hz₀ v₀ hzero hder hN
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [hev] with z hz
  exact ⟨hz.1.1,hz.2,hz.1.2⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1925

noncomputable section WrapFile1923
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterValueDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterValueDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterValueSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterValueSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterValueEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterValueEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterValueMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterValueMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.mooreOperator_value
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (B₀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x : {x | r x ≤ 0}) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hB₀ : ContDiffAt ℝ 2 B₀ y) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = fderiv ℝ (fderiv ℝ B₀) y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = fderiv ℝ Ψ y)
    (hK : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = fderiv ℝ (fderiv ℝ Ψ) y)
    (hD₁ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.first v) x = fderiv ℝ u x)
    (hD₂ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.second v) x = fderiv ℝ (fderiv ℝ u) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.mooreOperator J hα (z,v)) x =
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y + u (Ψ y)) y) -
        OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x := by
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v)) x - _ = _
  congr 1
  exact transformedBackgroundMooreField_eq_composition hα _ _ _ _ _ B₀ u Ψ x x y
    hB₀ hu hi hinv hBg hJ hK hD₁ hD₂

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.hessianField_value
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (B₀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x : {x | r x ≤ 0}) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hB₀ : ContDiffAt ℝ 2 B₀ y) (hu : ContDiffAt ℝ 2 u x)
    (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) x = fderiv ℝ (fderiv ℝ B₀) y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) x = fderiv ℝ Ψ y)
    (hK : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) x = fderiv ℝ (fderiv ℝ Ψ) y)
    (hD₁ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.first v) x = fderiv ℝ u x)
    (hD₂ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (J.second v) x = fderiv ℝ (fderiv ℝ u) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y + u (Ψ y)) y := by
  exact transformedBackgroundHessianField_eq_composition hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v) B₀ u Ψ x x y
    hB₀ hu hi hinv hBg hJ hK hD₁ hD₂

end OAI.Analysis.PDE.Schauder
end
end WrapFile1923

noncomputable section WrapFile1928
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
open scoped Inst_latticeJetsDualGroup Inst_latticeJetsDualSpace Inst_latticeJetsSecondGroup Inst_latticeJetsSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterZeroEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterZeroEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterZeroMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterZeroMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transformedHessianField_eq_of_identity
    {Y : Type*} [MetricSpace Y] (hα : 0 ≤ α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap Y ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap Y ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap Y ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap Y ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (hJ : J = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hT : T = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) :
    transformedHessianField hα J T p B = B := by
  rw [hJ,hT,transformedHessianField_identity]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.hessianField_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.hessianField J hα (z₀,v) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) (C.background z₀ + J.second v) := by
  exact congrArg (fun H => OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
    (C.background z₀ + H))
    (transformedHessianField_eq_of_identity hα _ _ (J.first v) (J.second v) hJ hK)

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.mooreOperator_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z₀,v) =
      OAI.Analysis.Normed.Function.Holder.mooreDetField hα n (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
        (C.background z₀ + J.second v)) - C.source z₀ := by
  exact congrArg (fun H => OAI.Analysis.Normed.Function.Holder.mooreDetField hα n
    (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) (C.background z₀ + H)) - C.source z₀)
    (transformedHessianField_eq_of_identity hα _ _ (J.first v) (J.second v) hJ hK)

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.mooreOperator_base_affine
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z₀,v) =
      OAI.Analysis.Normed.Function.Holder.mooreDetField hα n
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background z₀) +
          ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v) -
        C.source z₀ := by
  exact (C.mooreOperator_base J hα z₀ hJ hK v).trans
    (congrArg (fun H => OAI.Analysis.Normed.Function.Holder.mooreDetField hα n H - C.source z₀)
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).map_add _ _))

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.hasFDerivAt_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    HasFDerivAt (fun w => C.mooreOperator J hα (z₀,w))
      ((fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n)
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background z₀) +
          ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v)).comp
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second)) v := by
  exact (hasFDerivAt_mooreDetField_affine hα
    ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second)
    ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background z₀))
    (C.source z₀) v).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun w => C.mooreOperator_base_affine J hα z₀ hJ hK w))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1928

noncomputable section WrapFile2027
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance packetPushDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance packetPushDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance packetPushSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance packetPushSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalPushback_local (hr : Continuous r)
    {B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} {y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)}
    (hB : ContDiffAt ℝ 2 B y) (hi : ContDiffAt ℝ 2 Ψ y)
    (hy : r (Ψ y) < 0) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    ContDiffAt ℝ 2 (physicalPushback B Ψ v) y := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  exact hB.add (((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt
    (hΩ.mem_nhds hy)).comp y hi)

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.hessianField_eq_local_pushback
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (hx : r x < 0)
    (hB : ContDiffAt ℝ 2 B y) (hi : ContDiffAt ℝ 2 Ψ y) (hinv : Ψ y = x)
    (hBg : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z) ⟨x,hx.le⟩ = fderiv ℝ (fderiv ℝ B) y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z) ⟨x,hx.le⟩ = fderiv ℝ Ψ y)
    (hK : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z) ⟨x,hx.le⟩ = fderiv ℝ (fderiv ℝ Ψ) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) ⟨x,hx.le⟩ =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.hessianField_value J hα z v B (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val))
    Ψ ⟨x,hx.le⟩ y hB
    ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt (hΩ.mem_nhds hx)) hi hinv hBg hJ hK
  · rw [J.first_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).2.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.local_pushback_equation
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) {z : Z} (hz : z ∈ U) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z,v) = 0)
    (x : {x | r x ≤ 0}) (B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hfield : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) :
    OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x := by
  have hz' : C.mooreOperator J hα (z,v) = 0 := by
    rw [← C.coe_periodicOperator J hrp hα (z,v) hz,hzero]
    rfl
  have hv := congrArg (fun A => OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) hz'
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα (C.background z)
    (C.jacobian z) (C.curvature z) (J.first v) (J.second v)) x -
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z) x = 0 at hv
  rw [transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hv
  change OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x) - _ = 0 at hv
  rw [hfield] at hv
  exact sub_eq_zero.mp hv

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.local_pushback_positive
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hpos : C.PositiveAt J hα (z,v))
    (x : {x | r x ≤ 0}) (B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hc : ContDiffAt ℝ 2 (physicalPushback B Ψ v) y)
    (hfield : OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z,v)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B Ψ v) y)).PosDef := by
  apply (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _ (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hc)).mpr
  intro q hq
  rw [← hfield]
  exact hpos x q hq

end OAI.Analysis.PDE.Schauder
end
end WrapFile2027

noncomputable section WrapFile1934
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff Matrix.Norms.Elementwise

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ} {α : ℝ} {U : Set Z}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
open scoped OAI.Analysis.PDE.Schauder.Inst_latticeJetsDualGroup OAI.Analysis.PDE.Schauder.Inst_latticeJetsDualSpace OAI.Analysis.PDE.Schauder.Inst_latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.Inst_latticeJetsSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := inferInstance

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_add_second_eq (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4) →L[ℝ] ℝ) α)
    (h : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value B x + OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v.val x =
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x) : B + J.second v = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g := by
  have hv : J.second v = v.val.val.2.2 := OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective (J.second_value v)
  change B + J.second v = g.val.2.2
  rw [hv]
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  exact BoundedContinuousFunction.ext h

omit [CompleteSpace Z] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_hessianField_base (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (z₀ : Z) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hj : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)))
    (hk : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0)
    (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    C.hessianField J hα (z₀,v₀) = OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g := by
  exact (C.hessianField_base J hα z₀ hj hk v₀).trans
    (congrArg (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) hbase)

omit [CompleteSpace Z] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_mooreOperator_eq_hessianField (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (z : Z) (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) :
    C.mooreOperator J hα (z,v) = OAI.Analysis.Normed.Function.Holder.mooreDetField hα m (C.hessianField J hα (z,v)) - C.source z := rfl

omit [CompleteSpace Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_periodicOperator_zero (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α)
    {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (heq : ∀ x : {x | r x ≤ 0}, OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (z₀,v₀)) x) =
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x) :
    C.periodicOperator J hr hα (z₀,v₀) = 0 := by
  apply Subtype.ext
  rw [C.coe_periodicOperator J hr hα (z₀,v₀) hz₀,parameter_mooreOperator_eq_hessianField]
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.mooreDetField hα m (C.hessianField J hα (z₀,v₀))) x -
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = 0
  rw [OAI.Analysis.Normed.Function.Holder.value_mooreDetField,heq x,sub_self]

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1934

noncomputable section WrapFile2024
open Set Metric Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance positiveOpenDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance positiveOpenDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance positiveOpenSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance positiveOpenSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.exists_positive_implicit_family_open
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    {K : Set V} (hK : IsCompact K) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hα : 0 ≤ α) (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (z₀,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.PositiveAt J hα (z₀,v₀)) :
    ∃ (v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ v W ∧ v z₀ = v₀ ∧
      ∀ z ∈ W, C.periodicOperator J hrp hα (z,v z) = 0 ∧
        C.PositiveAt J hα (z,v z) := by
  let : Fact (IsOpen {x | r x < 0}) := ⟨isOpen_lt hr continuous_const⟩
  let N : Set (Z × (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) := {p | p.1 ∈ U ∧ C.PositiveAt J hα p}
  have hN : N ∈ 𝓝 (z₀,v₀) :=
    C.eventually_positive_hessianField J hK hr hrp hbounded hα hU hz₀ v₀ hpos
  obtain ⟨v,W,hW,hW0,hv,hv0,he⟩ := exists_smooth_implicit_family_open
    (C.periodicOperator J hrp hα) z₀ v₀ (hU.preimage continuous_fst)
    (C.contDiffOn_periodicOperator J hrp hα hU) hz₀ hzero hder hN
  refine ⟨v,W,hW,hW0,fun z hz => (he z hz).1.1,hv,hv0,?_⟩
  intro z hz
  exact ⟨(he z hz).2,(he z hz).1.2⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile2024

noncomputable section WrapFile1791
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
  {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
open scoped Inst_latticeJetsDualGroup Inst_latticeJetsDualSpace Inst_latticeJetsSecondGroup Inst_latticeJetsSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance diffEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance diffEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance diffMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance diffMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance diffC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance diffC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreDirichlet_fderiv_factorization (hα : 0 ≤ α) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g =
      (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n) (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g)).comp
        (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots) := by
  exact (hasFDerivAt_mooreDetField_comp hα (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots) g).fderiv

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticeJetLifts.hessian_map_eq (J : LatticeJetLifts hΩK α e b) :
    OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM.comp
      (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL = J.second := by
  ext v : 1
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective (J.second_value v)).symm

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticeJetLifts.quaternion_map_eq (J : LatticeJetLifts hΩK α e b) :
    (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots).comp
        (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL =
      (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second := by
  have hh := congrArg
    (fun L => (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp L)
    J.hessian_map_eq
  simpa only [OAI.Analysis.PDE.Dirichlet.quaternionHessianField,ContinuousLinearMap.comp_assoc] using! hh

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.quaternion_base_relation
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0 + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background 0) +
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v₀ =
        OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g := by
  have hb := congrArg (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) hbase
  simpa only [map_add] using! hb

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.mooreOperator_zero_affine
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α) :
    (fun v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.mooreOperator hα J.first J.second (0,v)) =
      (fun v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => OAI.Analysis.Normed.Function.Holder.mooreDetField hα n
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background 0) +
          ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v) - C.source 0) := by
  funext v
  exact C.mooreOperator_zero_affine_general hI hΦ hα J.first J.second v

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.zero_slice_linearization_eq
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0 + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n)
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) (C.background 0) +
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v₀)).comp
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) =
      ((fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
        (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL) := by
  let pin := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hb := congrArg (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n))
    (C.quaternion_base_relation J g v₀ hbase)
  have hm := congrArg (fun T => T.comp pin)
    (mooreDirichlet_fderiv_factorization hα g)
  have hh := congrArg₂ (fun F L => F.comp L) hb J.quaternion_map_eq.symm
  exact hh.trans ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans hm.symm)

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.hasFDerivAt_zero_slice
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (hI : 0 ∈ I) (hΦ : ∀ x, Φ (0,x) = x) (hα : 0 ≤ α)
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background 0 + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    HasFDerivAt (fun v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.mooreOperator hα J.first J.second (0,v))
      ((fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
        (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL) v₀ := by
  exact (C.hasFDerivAt_zero_general hI hΦ hα J.first J.second v₀).congr_fderiv
    (C.zero_slice_linearization_eq J hα g v₀ hbase)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.coe_partial_fderiv_zero
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.fields.background 0 + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (((fderiv ℝ (C.periodicOperator J hr hα) (0,v₀)).comp
        (ContinuousLinearMap.inr ℝ ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))) w).val =
      fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g w.val := by
  have hQ : DifferentiableAt ℝ (C.periodicOperator J hr hα) (0,v₀) :=
    ((C.contDiffOn_periodicOperator J hr hα hI (0,v₀) h0).contDiffAt
      ((hI.preimage continuous_fst).mem_nhds h0)).differentiableAt (by simp)
  have he := coe_partial_fderiv_of_slice
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeL
    (C.periodicOperator J hr hα)
    (fun v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.fields.mooreOperator hα J.first J.second (0,v))
    _ v₀ hQ (C.fields.hasFDerivAt_zero_slice J h0 hΦ hα g v₀ hbase)
    (fun v => C.coe_periodicOperator J hr hα (0,v) h0)
  exact congrArg (fun L => L w) he

end OAI.Analysis.PDE.Schauder
end
end WrapFile1791

noncomputable section WrapFile1792
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
  {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance inverseC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.partial_fderiv_zero
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x < 0))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : C.fields.background 0 + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (fderiv ℝ (C.periodicOperator J hr hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) =
        fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg) 0 := by
  ext w : 1
  apply Subtype.ext
  have hleft := C.coe_partial_fderiv_zero J hr hα hI h0 hΦ g v₀ w hbase
  have hright := OAI.Analysis.PDE.Dirichlet.fderiv_periodicMooreDirichletOperator_coe
    hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) w
  have heq : g + (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)).val = g := by simp only [ZeroMemClass.coe_zero,add_zero]
  exact hleft.trans ((congrArg
    (fun z : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) => fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) z w.val) heq).symm.trans
      hright.symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.partial_fderiv_zero_isInvertible
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hI : IsOpen I) (h0 : 0 ∈ I)
    (hΦ : ∀ x, Φ (0,x) = x)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x < 0))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : C.fields.background 0 + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g)
    (hinv : (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg) 0).IsInvertible) :
    ((fderiv ℝ (C.periodicOperator J hr hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  rw [C.partial_fderiv_zero J hr hα hI h0 hΦ hΩ hclosure hΩper hKper g hg v₀ hbase]
  exact hinv

end OAI.Analysis.PDE.Schauder
end
end WrapFile1792

noncomputable section WrapFile1931
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
open scoped Inst_latticeJetsDualGroup Inst_latticeJetsDualSpace Inst_latticeJetsSecondGroup Inst_latticeJetsSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance latticeLinearC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance latticeLinearC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticeJetLifts.quaternion_base_relation
    (J : LatticeJetLifts hΩK α e b)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : B + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) B +
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v₀ =
        OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g := by
  have hb := congrArg (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) hbase
  simpa only [map_add] using! hb

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticeJetLifts.affine_linearization_eq
    (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : B + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n)
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)) B +
        ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) v₀)).comp
      ((OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)).comp J.second) =
      ((fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
        (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL) := by
  let pin := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  have hb := congrArg (fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n))
    (J.quaternion_base_relation B g v₀ hbase)
  have hm := congrArg (fun T => T.comp pin)
    (mooreDirichlet_fderiv_factorization hα g)
  have hh := congrArg₂ (fun F L => F.comp L) hb J.quaternion_map_eq.symm
  exact hh.trans ((ContinuousLinearMap.comp_assoc _ _ _).symm.trans hm.symm)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1931

noncomputable section WrapFile1933
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
open scoped Inst_latticeJetsDualGroup Inst_latticeJetsDualSpace Inst_latticeJetsSecondGroup Inst_latticeJetsSecondSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterInverseC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterInverseC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.hasFDerivAt_base_slice
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b) (hα : 0 ≤ α)
    (z₀ : Z) (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    HasFDerivAt (fun v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.mooreOperator J hα (z₀,v))
      ((fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g).comp
        (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL) v₀ := by
  exact (C.hasFDerivAt_base J hα z₀ hJ hK v₀).congr_fderiv
    (J.affine_linearization_eq hα (C.background z₀) g v₀ hbase)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.coe_partial_fderiv_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (v₀ w : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (((fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
        (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))) w).val =
      fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) g w.val := by
  have hQ : DifferentiableAt ℝ (C.periodicOperator J hr hα) (z₀,v₀) :=
    ((C.contDiffOn_periodicOperator J hr hα hU (z₀,v₀) hz₀).contDiffAt
      ((hU.preimage continuous_fst).mem_nhds hz₀)).differentiableAt (by simp)
  have he := coe_parameter_partial_fderiv_of_slice
    (OAI.Analysis.Normed.Function.Holder.latticeHolder (K := {x | r x ≤ 0}) (α := α) e b).subtypeL
    (C.periodicOperator J hr hα) (fun v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) => C.mooreOperator J hα (z₀,v))
    _ z₀ v₀ hQ (C.hasFDerivAt_base_slice J hα z₀ hJ hK g v₀ hbase)
    (fun v => C.coe_periodicOperator J hr hα (z₀,v) hz₀)
  exact congrArg (fun L => L w) he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.partial_fderiv_base
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x < 0))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    (fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) =
        fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg) 0 := by
  ext w : 1
  apply Subtype.ext
  have hleft := C.coe_partial_fderiv_base J hr hα hU z₀ hz₀ hJ hK g v₀ w hbase
  have hright := OAI.Analysis.PDE.Dirichlet.fderiv_periodicMooreDirichletOperator_coe
    hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) w
  have heq : g + (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)).val = g := by simp only [ZeroMemClass.coe_zero,add_zero]
  exact hleft.trans ((congrArg
    (fun z : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) => fderiv ℝ (OAI.Analysis.PDE.Dirichlet.mooreDirichletOperator hα OAI.Analysis.Calculus.Quaternion.fourSlots) z w.val) heq).symm.trans
      hright.symm)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ParameterJetFields.partial_fderiv_base_isInvertible
    (C : ParameterJetFields r α U e b) (J : LatticeJetLifts hΩK α e b)
    (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hα : 0 ≤ α) (hU : IsOpen U)
    (z₀ : Z) (hz₀ : z₀ ∈ U)
    (hJ : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
    (hK : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0)
    (hΩ : IsOpen {x | r x < 0}) (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (hΩper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x < 0))
    (hKper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (fun x => r x ≤ 0))
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g)
    (hinv : (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots g hg) 0).IsInvertible) :
    ((fderiv ℝ (C.periodicOperator J hr hα) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  rw [C.partial_fderiv_base J hr hα hU z₀ hz₀ hJ hK hΩ hclosure hΩper hKper g hg v₀ hbase]
  exact hinv

end OAI.Analysis.PDE.Schauder
end
end WrapFile1933

noncomputable section WrapFile1788
open Set Metric Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {α : ℝ} {I : Set ℝ}
  {Φ : ℝ × OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
  {B₀ f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ}
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_preserves_domain {t : ℝ}
    (hb : Function.Bijective (fun x => Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) :
    r (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y) < 0 ↔ r y < 0 := by
  simpa only [OAI.Analysis.PDE.Dirichlet.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_preserves_closed_domain {t : ℝ}
    (hb : Function.Bijective (fun x => Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0) (y : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) :
    r (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y) ≤ 0 ↔ r y ≤ 0 := by
  simpa only [OAI.Analysis.PDE.Dirichlet.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicDeformationFields.pushback_equation_of_domain
    (C : PeriodicDeformationFields r α I Φ B₀ f e b) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hB : ContDiff ℝ 2 B₀)
    {t : ℝ} (ht : t ∈ I) (hbij : Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hzero : C.periodicOperator J hrp hα (t,v) = 0) :
    ∀ y, r y < 0 → OAI.OLinearAlgebra.Moore.mooreDet n
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) v) y) = f y := by
  intro y hy
  let x := OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y
  have hx : r x < 0 := (inverseFamily_preserves_domain hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hfield := C.fields.hessianField_eq_pushback J hα hr hB ht hbij hi v hx
  have hz : C.fields.mooreOperator hα J.first J.second (t,v) = 0 := by
    rw [← C.coe_periodicOperator J hrp hα (t,v) ht,hzero]
    rfl
  have hv := congrArg (fun A => OAI.Analysis.Normed.Function.Holder.HolderMap.value A (⟨x,hx.le⟩ : {x | r x ≤ 0})) hz
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα (C.fields.background t)
    (C.fields.jacobian t) (C.fields.curvature t) (J.first v) (J.second v)) ⟨x,hx.le⟩ -
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hv
  change OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.hessianField hα J.first J.second (t,v))
    ⟨x,hx.le⟩) - OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.fields.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [hfield,C.fields.source_value t ht,hxy] at hv
  exact sub_eq_zero.mp hv

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem DeformationFields.pushback_positive_of_domain
    (C : DeformationFields r α I Φ B₀ f) (J : LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : ℝ} (ht : t ∈ I) (hbij : Function.Bijective (fun x => Φ (t,x)))
    (hi : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hpos : ∀ x : {x | r x ≤ 0}, ∀ z ∈ sphere (0 : Fin n → Quaternion ℝ) 1,
      0 < (OAI.Analysis.PDE.Dirichlet.quaternionForm (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField hα J.first J.second (t,v)) x) z).re) :
    ∀ y, r y < 0 → (OAI.OLinearAlgebra.Moore.complexify
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ (OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t) v) y)).PosDef := by
  intro y hy
  let x := OAI.Analysis.PDE.Dirichlet.inverseFamily Φ t y
  have hx : r x < 0 := (inverseFamily_preserves_domain hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hc := contDiffOn_physicalPushback_of_mapsTo hr hB hi
    (fun y hy => (inverseFamily_preserves_domain hbij hdom y).mpr hy) v
  have hherm := OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots
    (hc.contDiffAt ((isOpen_lt hr (continuous_const : Continuous fun _ => (0 : ℝ))).mem_nhds
      (show _ ∈ {z | r z < 0} from hy)))
  apply (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _ hherm).mpr
  intro z hz
  have hh := C.hessianField_eq_pushback J hα hr hB ht hbij hi v hx
  rw [hxy] at hh
  rw [← hh]
  exact hpos ⟨x,hx.le⟩ z hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalPushback_identified_of_domain
    (hn : 1 ≤ n) (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ}
    (hr : ContDiff ℝ 2 r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b B₀)
    (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0}) (hψc : ContinuousOn ψ {x | r x ≤ 0})
    (hψp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b ψ)
    (hψpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    {F Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)} (hΨ : ContDiff ℝ 2 Ψ) (hleft : Function.LeftInverse Ψ F)
    (hFclosed : MapsTo F {x | r x ≤ 0} {x | r x ≤ 0})
    (hΨdom : MapsTo Ψ {x | r x < 0} {x | r x < 0})
    (hΨclosed : MapsTo Ψ {x | r x ≤ 0} {x | r x ≤ 0})
    (hΨbd : MapsTo Ψ {x | r x = 0} {x | r x = 0})
    (hΨp : ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Ψ (x+e.symm ((l:P),0)) = Ψ x+e.symm ((l:P),0))
    (v : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
    (hvpos : ∀ x, r x < 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ Ψ v) x)).PosDef)
    (hvdet : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (physicalPushback B₀ Ψ v) x) =
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) :
    ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val x = ψ (F x)-B₀ (F x) := by
  have heq := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice hn e b hK
    (contDiffOn_physicalPushback_of_mapsTo hr.continuous hB hΨ hΨdom v) hψ hr
    (continuousOn_physicalPushback_of_mapsTo hB.continuous hΨ.continuous hΨclosed v) hψc hbounded
    hrp (latticePeriodic_physicalPushback hBp hΨp v) hψp hrpos hvpos hψpos hvdet
    (fun x hx => (physicalPushback_boundary_of_mapsTo hΨbd v hx).trans (hψbd x hx).symm)
  intro x
  rw [← physicalPushback_pullback hleft v x,heq (F x) (hFclosed x.property)]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1788

noncomputable section WrapFile1926
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ f : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_preserves_domain {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0) (y : (CoordinateSpace n 4)) :
    r (ParameterDeformation.inverseFamily Φ t y) < 0 ↔ r y < 0 := by
  simpa only [ParameterDeformation.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.inverseFamily Φ t y)).symm

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverseFamily_preserves_closed_domain {t : Z}
    (hb : Function.Bijective (fun x ↦ Φ (t,x)))
    (hdom : ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0) (y : (CoordinateSpace n 4)) :
    r (ParameterDeformation.inverseFamily Φ t y) ≤ 0 ↔ r y ≤ 0 := by
  simpa only [ParameterDeformation.inverseFamily, Function.invFun_eq (hb.surjective y)] using
    (hdom (ParameterDeformation.inverseFamily Φ t y)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_inverseFamily_slice
    (hi : ContDiffOn ℝ ∞ (fun p : Z × (CoordinateSpace n 4) ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ U})
    {t : Z} (ht : t ∈ U) : ContDiff ℝ ∞ (ParameterDeformation.inverseFamily Φ t) := by
  apply contDiffOn_univ.mp
  exact hi.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ ↦ ht)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterPushDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterPushDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterPushSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterPushSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_hessianField_eq_pushback
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hJ : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) {x : (CoordinateSpace n 4)} (hx : r x < 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (t,v)) ⟨x,hx.le⟩ =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.PDE.Schauder.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) (Φ (t,x)) := by
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr continuous_const
  apply C.hessianField_value J hα t v B₀
    (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v.val)) (ParameterDeformation.inverseFamily Φ t) ⟨x,hx.le⟩ (Φ (t,x))
    hB.contDiffAt ((OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value hΩ v.val).contDiffAt (hΩ.mem_nhds hx))
    hi.contDiffAt (Function.leftInverse_invFun hbij.injective x) (hBg _)
    (hJ _) (hT _)
  · rw [J.first_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).1.symm
  · rw [J.second_value]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives hΩ v.val hx).2.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_pushback_equation
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hrp : LatticePeriodic e b r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (ht : t ∈ U) (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hJ : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (hF : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) x = f (Φ (t,x)))
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hzero : C.periodicOperator J hrp hα (t,v) = 0) :
    ∀ y, r y < 0 → OAI.OLinearAlgebra.Moore.mooreDet n
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.PDE.Schauder.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) y) = f y := by
  intro y hy
  let x := ParameterDeformation.inverseFamily Φ t y
  have hx : r x < 0 := (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hfield := ParameterDeformation.parameter_hessianField_eq_pushback C J hα hr hB hbij hi hJ hT hBg v hx
  have hz : C.mooreOperator J hα (t,v) = 0 := by
    rw [← C.coe_periodicOperator J hrp hα (t,v) ht,hzero]
    rfl
  have hv := congrArg (fun A ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value A (⟨x,hx.le⟩ : {x | r x ≤ 0})) hz
  change OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Schauder.transformedBackgroundMooreField hα (C.background t)
    (C.jacobian t) (C.curvature t) (J.first v) (J.second v)) ⟨x,hx.le⟩ -
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [OAI.Analysis.PDE.Schauder.transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField] at hv
  change OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.hessianField J hα (t,v))
    ⟨x,hx.le⟩) - OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) ⟨x,hx.le⟩ = 0 at hv
  rw [hfield,hF,hxy] at hv
  exact sub_eq_zero.mp hv

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_pushback_positive
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b)
    (hα : 0 ≤ α) (hr : Continuous r) (hB : ContDiff ℝ 2 B₀)
    {t : Z} (hbij : Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t))
    (hdom : ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hJ : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x = fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (hpos : C.PositiveAt J hα (t,v)) :
    ∀ y, r y < 0 → (OAI.OLinearAlgebra.Moore.complexify
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.PDE.Schauder.physicalPushback B₀ (ParameterDeformation.inverseFamily Φ t) v) y)).PosDef := by
  intro y hy
  let x := ParameterDeformation.inverseFamily Φ t y
  have hx : r x < 0 := (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy
  have hxy : Φ (t,x) = y := Function.invFun_eq (hbij.surjective y)
  have hc := OAI.Analysis.PDE.Schauder.contDiffOn_physicalPushback_of_mapsTo hr hB hi
    (fun y hy ↦ (ParameterDeformation.inverseFamily_preserves_domain hbij hdom y).mpr hy) v
  have hherm := quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots
    (hc.contDiffAt ((isOpen_lt hr (continuous_const : Continuous fun _ => (0 : ℝ))).mem_nhds
      (show _ ∈ {z | r z < 0} from hy)))
  apply (complexify_posDef_iff_unit_sphere _ hherm).mpr
  intro z hz
  have hh := ParameterDeformation.parameter_hessianField_eq_pushback C J hα hr hB hbij hi hJ hT hBg v hx
  rw [hxy] at hh
  rw [← hh]
  exact hpos ⟨x,hx.le⟩ z hz

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1926

noncomputable section WrapFile1901
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthRestriction1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthRestriction1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthRestriction2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthRestriction2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthRestriction3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthRestriction3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthRestriction4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthRestriction4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasFourthHolderBound.restrict {S K : Set E} {α M : ℝ} {u : E → ℝ}
    (h : HasFourthHolderBound K α u M) (hSK : S ⊆ K) (hα : 0 ≤ α) :
    HasFourthHolderBound S α u M := by
  obtain ⟨T,hT,hTn⟩ := h
  let g : S → K := fun x => ⟨x,hSK x.property⟩
  have hg : Isometry g := fun x y => rfl
  exact ⟨OAI.Analysis.PDE.Schauder.holderIsometricPullback hα g hg T,fun x => hT (g x),
    (OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα g hg T).trans hTn⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1901
