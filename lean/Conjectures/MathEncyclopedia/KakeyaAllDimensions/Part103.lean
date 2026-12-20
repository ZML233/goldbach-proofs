import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part095
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part096
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part097
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part098
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part099

noncomputable section WrapFile1927
noncomputable section
open Set Metric Filter Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ f : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_geometric_solution_family
    (hn : 1 ≤ n) (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) {K : Set V} (hK : IsCompact K)
    (hr : ContDiff ℝ 2 r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (hB : ContDiff ℝ 2 B₀) (hBp : LatticePeriodic e b B₀)
    (ψ : (CoordinateSpace n 4) → ℝ) (hψ : ContDiffOn ℝ 2 ψ {x | r x < 0})
    (hψc : ContinuousOn ψ {x | r x ≤ 0}) (hψp : LatticePeriodic e b ψ)
    (hψpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hψeq : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x)
    (hbij : ∀ t ∈ U, Function.Bijective (fun x ↦ Φ (t,x)))
    (hi : ContDiffOn ℝ ∞ (fun p : Z × (CoordinateSpace n 4) ↦ ParameterDeformation.inverseFamily Φ p.1 p.2) {p | p.1 ∈ U})
    (hper : ∀ t ∈ U, ∀ l : Submodule.span ℤ (Set.range b), ∀ x,
      Φ (t,x+e.symm ((l:P),0)) = Φ (t,x)+e.symm ((l:P),0))
    (hdom : ∀ t ∈ U, ∀ x, r (Φ (t,x)) < 0 ↔ r x < 0)
    (hclosed : ∀ t ∈ U, ∀ x, r (Φ (t,x)) ≤ 0 ↔ r x ≤ 0)
    (hJ : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian t) x = ParameterDeformation.inverseJacobian Φ (t,x))
    (hT : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature t) x = ParameterDeformation.inverseHessian Φ (t,x))
    (hBg : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background t) x =
      fderiv ℝ (fderiv ℝ B₀) (Φ (t,x)))
    (hF : ∀ t ∈ U, ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source t) x = f (Φ (t,x)))
    (hα : 0 ≤ α) (hU : IsOpen U) (h0 : (0 : Z) ∈ U) (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))
    (hzero : C.periodicOperator J hrp hα (0,v₀) = 0)
    (hder : ((fderiv ℝ (C.periodicOperator J hrp hα) (0,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible)
    (hpos : C.PositiveAt J hα (0,v₀)) :
    ∃ v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b), ContDiffAt ℝ ∞ v 0 ∧ v 0 = v₀ ∧
      ∀ᶠ t in 𝓝 0, ∀ x : {x | r x ≤ 0},
        OAI.Analysis.Normed.Function.Holder.C2Holder.value (v t).val x = ψ (Φ (t,x))-B₀ (Φ (t,x)) := by
  obtain ⟨v,hv,hv0,he⟩ := C.exists_positive_implicit_family J hK hr.continuous hrp
    hbounded hα hU h0 v₀ hzero hder hpos
  refine ⟨v,hv,hv0,?_⟩
  filter_upwards [he] with t ht
  have hit : ContDiff ℝ 2 (ParameterDeformation.inverseFamily Φ t) :=
    (ParameterDeformation.contDiff_inverseFamily_slice hi ht.1).of_le (by simp)
  have hipt := ParameterDeformation.inverseFamily_preserves_domain (hbij t ht.1) (hdom t ht.1)
  have hipc := ParameterDeformation.inverseFamily_preserves_closed_domain (hbij t ht.1) (hclosed t ht.1)
  have hiv : Function.LeftInverse (ParameterDeformation.inverseFamily Φ t) (fun x ↦ Φ (t,x)) :=
    Function.leftInverse_invFun (hbij t ht.1).injective
  apply OAI.Analysis.PDE.Schauder.physicalPushback_identified_of_domain hn e b hK hr hrp hbounded hrpos hB hBp
    hψ hψc hψp hψpos hψbd hit hiv
    (fun x hx ↦ (hclosed t ht.1 x).mpr hx)
    (fun x hx ↦ (hipt x).mpr hx) (fun x hx ↦ (hipc x).mpr hx)
    (fun x hx ↦ le_antisymm ((hipc x).mpr hx.le)
      (not_lt.mp (fun h ↦ (ne_of_lt ((hipt x).mp h)) hx)))
    (fun l x ↦ ParameterDeformation.inverseFamily_equivariant t (hbij t ht.1) _ (hper t ht.1 l) x) (v t)
  · exact ParameterDeformation.parameter_pushback_positive C J hα hr.continuous hB (hbij t ht.1) hit
      (hdom t ht.1) (hJ t ht.1) (hT t ht.1) (hBg t ht.1) (v t) ht.2.2
  · intro y hy
    exact (ParameterDeformation.parameter_pushback_equation C J hα hr.continuous hrp hB ht.1 (hbij t ht.1) hit
      (hdom t ht.1) (hJ t ht.1) (hT t ht.1) (hBg t ht.1) (hF t ht.1) (v t) ht.2.1 y hy).trans
      (hψeq y hy).symm

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1927

noncomputable section WrapFile1929
noncomputable section
open Set Module
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ} {U : Set Z}
  {Φ : Z × CoordinateSpace n 4 → CoordinateSpace n 4}
  {B₀ : CoordinateSpace n 4 → ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseEndGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseEndSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseMapGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseMapSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterBaseC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_jacobian_zero
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (hΦ : ∀ x, Φ (0,x) = x)
    (hJ : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian 0) x = ParameterDeformation.inverseJacobian Φ (0,x)) :
    C.jacobian 0 = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (CoordinateSpace n 4)) := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [hJ,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant,ParameterDeformation.inverseJacobian_zero hΦ]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_curvature_zero
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (hΦ : ∀ x, Φ (0,x) = x)
    (hT : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature 0) x = ParameterDeformation.inverseHessian Φ (0,x)) :
    C.curvature 0 = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
  apply BoundedContinuousFunction.ext
  intro x
  rw [hT,OAI.Analysis.Normed.Function.Holder.HolderMap.value_constant,ParameterDeformation.inverseHessian_zero hΦ]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameter_background_add_second_eq
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields r α U e b) (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b)
    (hΦ : ∀ x, Φ (0,x) = x) (B : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hB : ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative B x = fderiv ℝ (fderiv ℝ B₀) x)
    (hBg : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background 0) x = fderiv ℝ (fderiv ℝ B₀) (Φ (0,x)))
    (v : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) : C.background 0 + J.second v = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (B+v.val) := by
  have hb : C.background 0 = B.val.2.2 := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    apply BoundedContinuousFunction.ext
    intro x
    rw [hBg,hΦ]
    exact (hB x).symm
  have hv : J.second v = v.val.val.2.2 :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective (J.second_value v)
  change C.background 0 + J.second v = B.val.2.2 + v.val.val.2.2
  exact congrArg₂ (· + ·) hb hv

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1929

noncomputable section WrapFile1935
noncomputable section
open Set Filter Module Metric
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet.ParameterDeformation

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {r : CoordinateSpace n 4 → ℝ} {α : ℝ}
  {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterIFTDualGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterIFTDualSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterIFTSecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterIFTSecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterIFTC2Bounded : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterIFTC2Continuous : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasGeometricSolutionFamilies_of_invertible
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
    ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B₀ hΩK α := by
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
  obtain ⟨C,hCJ,hCT,hCB,hCF⟩ := D.exists_parameter_fields hK hr.continuous hrp hbounded
    hα.le hα1 B₀ f hB₀ hf hB₀p.fderiv.fderiv hfp
  have hI : IsOpen {t : Z | ‖t‖ < D.radius} := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : Z) ∈ {t | ‖t‖ < D.radius} := by simpa using D.radius_pos
  have hj := ParameterDeformation.parameter_jacobian_zero C D.at_zero (hCJ 0 h0)
  have hk := ParameterDeformation.parameter_curvature_zero C D.at_zero (hCT 0 h0)
  have hbase := ParameterDeformation.parameter_background_add_second_eq C J D.at_zero B hB₂ (hCB 0 h0) u
  have hh := OAI.Analysis.Fourier.WavePackets.parameter_hessianField_base C J hα.le 0 u (B+u.val) hj hk hbase
  have hzero : C.periodicOperator J hrp hα.le (0,u) = 0 := by
    apply OAI.Analysis.Fourier.WavePackets.parameter_periodicOperator_zero C J hrp hα.le h0 u
    intro x
    rw [hh,hH x,hCF 0 h0,D.at_zero]
    exact heq x x.property
  have hshift := fderiv_periodicMooreDirichletOperator_shift hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots
    B (B+u.val) hBp hgp u rfl
  have hder := C.partial_fderiv_base_isInvertible J hrp hα.le hI 0 h0 hj hk hΩ hclosure
    (hrp.comp (fun t ↦ t < 0)) (hrp.comp (fun t ↦ t ≤ 0)) (B+u.val) hgp u hbase
    (by rw [hshift]; exact hinv)
  have hpositive : C.PositiveAt J hα.le (0,u) := by
    intro x z hz
    rw [hh,hH x]
    exact (complexify_posDef_iff_unit_sphere _
      (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hψ.contDiffAt)).mp (hpos x x.property) z hz
  obtain ⟨v,hv,hv0,hvalue⟩ := ParameterDeformation.exists_smooth_geometric_solution_family hn C J hK
    (hr.of_le (by simp)) hrp hbounded hrpos (hB₀.of_le (by simp)) hB₀p
    ψ hψ.contDiffOn hψ.continuous.continuousOn hψp (fun x hx ↦ hpos x hx.le) hψbd
    (fun x hx ↦ heq x hx.le) D.bijective D.inverse_smooth
    (fun t ht l x ↦ D.equivariant t l x) D.open_domain D.closed_domain
    hCJ hCT hCB hCF hα.le hI h0 u hzero hder hpositive
  let inc : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b) →L[ℝ] (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := (OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet (hΩK := hΩK) (α := α) e b).subtypeL
  refine ⟨fun t ↦ inc (v t),?_,hvalue⟩
  exact inc.contDiff.contDiffAt.comp 0 hv

end OAI.Analysis.PDE.Dirichlet.ParameterDeformation
end
end WrapFile1935

noncomputable section WrapFile1958
noncomputable section
open Set Module
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V]

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_periodic_moore_representative [Nontrivial (CoordinateSpace n 4)]
    (hn : 1 ≤ n) (e : (CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r : (CoordinateSpace n 4) → ℝ} (hr : ContDiff ℝ ∞ r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hrpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef)
    (B₀ f ψ : (CoordinateSpace n 4) → ℝ) (hB₀ : ContDiff ℝ ∞ B₀) (hf : ContDiff ℝ ∞ f)
    (hψ : ContDiff ℝ 3 ψ)
    (hB₀p : LatticePeriodic e b B₀) (hfp : LatticePeriodic e b f)
    (hψp : LatticePeriodic e b ψ) (hψbd : ∀ x, r x = 0 → ψ x = B₀ x)
    (hpos : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = f x) :
    ∃ g : (CoordinateSpace n 4) → ℝ, ContDiff ℝ ∞ g ∧ LatticePeriodic e b g ∧
      (∀ x, r x ≤ 0 → g x = ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ g x = fderiv ℝ ψ x) ∧
      (∀ x, r x ≤ 0 → fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ ψ) x) := by
  classical
  by_cases hne : Nonempty {x | r x ≤ 0}
  · let := hne
    let hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} :=
      fun x (hx : r x < 0) ↦ (show r x ≤ 0 from hx.le)
    have hα : (0 : ℝ) < 1/2 := by norm_num
    have hα1 : (1/2 : ℝ) < 1 := by norm_num
    have hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0} := by
      rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular r (hr.of_le (by simp)) hreg]
    obtain ⟨B,u,hBp,hB₂,hψ₂⟩ := exists_smooth_moore_jet_data (hΩK := hΩD)
      hK hr hrp hbounded hα hα1 B₀ ψ (hB₀.of_le (by simp)) hψ hB₀p hψp hψbd
    have hinv := smooth_moore_data_invertible hn hK hr hrp hbounded hreg hrpos
      hα hα1 ψ hψ hψp hpos hclosure B u hBp hψ₂
    have hfamily (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] :
        OAI.Analysis.PDE.Dirichlet.ParameterDeformation.HasGeometricSolutionFamilies (Z := Z) e b r ψ B₀ hΩD (1/2) := by
      exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.hasGeometricSolutionFamilies_of_invertible
        hn hK hr hrp hbounded hreg (fun x hx ↦ hrpos x hx.le) hα hα1.le
        B₀ f hB₀ hf hB₀p hfp B hBp hB₂ u ψ (hψ.of_le (by norm_num)) hψp hψbd
        hψ₂ hpos heq (isOpen_lt hr.continuous continuous_const) hclosure hinv
    exact OAI.Analysis.PDE.Dirichlet.ParameterDeformation.exists_smooth_periodic_representative_of_parameter_families
      hn hK (hfamily (CoordinateSpace n 4)) (fun k ↦ hfamily (EuclideanSpace.proj k).ker)
      hr hrp hbounded hreg (hψ.of_le (by norm_num)) hψp hB₀ f hf hpos heq
  · refine ⟨fun _ ↦ 0,contDiff_const,(fun _ _ ↦ rfl),?_,?_,?_⟩ <;>
      intro x hx <;> exact False.elim (hne ⟨⟨x,hx⟩⟩)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1958

noncomputable section WrapFile0856
noncomputable section
open Set Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Fourier.WavePackets

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green

variable {d : ℕ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_uniform_paddedPhysical_barriers
    {b : Basis ι ℝ ((Fin (d+1) → ℝ) × (Fin (d+1) → ℝ))} (a : ℝ) (ha : 0 < a) (z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3))
    (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    (D₀ : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b)
    (D : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b)
    (hbase : ∀ x, D₀.defining x ≤ 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) x ≤ 0)
    (hclosed : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, ∀ x,
      (D z).defining x ≤ 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0)
    (hA : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).background p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0})
    (hR : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).defining p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0})
    (hF : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => (D p.1).density p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0}) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ B c : ℝ, 0 < c ∧ c ≤ B ∧ ∀ z ∈ closedBall z₀ ρ,
        ∀ S : PeriodicQuaternionicSolution (D z), ∀ x, (D z).defining x ≤ 0 →
          B*(D z).defining x ≤ S.u x ∧ S.u x ≤ c*(D z).defining x := by
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp ((OAI.Analysis.PDE.Concentration.isOpen_physicalEnergyAnnulus a).mem_nhds hz₀)
  have hsub : closedBall z₀ (δ/2) ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a := by
    intro z hz
    apply hδsub
    exact lt_of_le_of_lt (show dist z z₀ ≤ δ/2 from hz) (half_lt_self hδ)
  refine ⟨δ/2,half_pos hδ,hsub,?_⟩
  let Φ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) := fun z x =>
    paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime z) x
  let Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) := fun z x =>
    paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) x
  have hΦ : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => Φ p.1 p.2)
      (OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ×ˢ {x | D₀.defining x ≤ 0}) := by
    intro p hp
    have hc : ContDiffAt ℝ ∞ (fun q : ℂ × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) =>
        paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) q.1 q.2)
        (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2) :=
      contDiffAt_paddedPhysicalTransport_joint d a (OAI.Analysis.PDE.Green.energyComplexTime z₀)
        (OAI.Analysis.PDE.Green.energyComplexTime p.1) ha hz₀.1.le ((hbase p.2).mp hp.2)
    have hm : ContDiff ℝ ∞ (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => (OAI.Analysis.PDE.Green.energyComplexTime p.1,p.2)) :=
      ((OAI.Analysis.PDE.Green.contDiff_energyComplexTime ∞).comp contDiff_fst).prodMk contDiff_snd
    have hh := hc.comp p hm.contDiffAt
    have hcomp : ContinuousAt (fun q : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) =>
        paddedPhysicalTransport d a (OAI.Analysis.PDE.Green.energyComplexTime z₀) (OAI.Analysis.PDE.Green.energyComplexTime q.1) q.2) p := by
      simpa only [Function.comp_def] using hh.continuousAt
    exact hcomp.continuousWithinAt
  apply uniform_barriers_of_closure_transport D₀ D
    (isCompact_closedBall z₀ (δ/2)) hsub Φ Ψ hΦ
  · intro z hz x hx
    apply (hclosed z hz _).mpr
    rw [paddedPhysicalTransport_defining d a _ _ ha hz.1.le ((hbase x).mp hx)]
    exact (hbase x).mp hx
  · intro z hz x hx
    apply (hbase _).mpr
    rw [paddedPhysicalTransport_defining d a _ _ ha hz₀.1.le ((hclosed z hz x).mp hx)]
    exact (hclosed z hz x).mp hx
  · intro z hz x hx
    exact paddedPhysicalTransport_inverse d a _ _ ha hz.1.le hz₀.1.le
      ((hclosed z hz x).mp hx)
  · intro z hz x
    change (paddedPhysicalSplit d (paddedPhysicalTransport d a
      (OAI.Analysis.PDE.Green.energyComplexTime z) (OAI.Analysis.PDE.Green.energyComplexTime z₀) x)).1 = (paddedPhysicalSplit d x).1
    rw [paddedPhysicalTransport_split]
  · exact hA
  · exact hR
  · exact hF

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0856

noncomputable section WrapFile0888
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter Module Metric OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Concentration OAI.Analysis.PDE.Green
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {d : ℕ} {ι : Type*} [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure PaddedPhysicalDataAt {b : Basis ι ℝ ((Fin (d+1) → ℝ) × (Fin (d+1) → ℝ))} (a : ℝ) (z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3))
    (B F : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) → ℝ)
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b) : Prop where
  closed : ∀ x, D.defining x ≤ 0 ↔ paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0
  defining_germ : ∀ x, paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
    D.defining =ᶠ[𝓝 x] paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z)
  background : D.background = fun x => B (z,x)
  density : D.density = fun x => F (z,x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem local_uniform_paddedPhysical_barriers_of_smooth_data
    {b : Basis ι ℝ ((Fin (d+1) → ℝ) × (Fin (d+1) → ℝ))} (a : ℝ) (ha : 0 < a) (z₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3))
    (hz₀ : z₀ ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a)
    (B F : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) → ℝ) (hB : ContDiff ℝ ∞ B) (hF : ContDiff ℝ ∞ F)
    (D : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) → PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots (paddedPhysicalSplit d) b)
    (hD : ∀ z ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a, PaddedPhysicalDataAt a z B F (D z)) :
    ∃ ρ : ℝ, 0 < ρ ∧ closedBall z₀ ρ ⊆ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧
      ∃ b₁ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ b₁ ∧ ∀ z ∈ closedBall z₀ ρ,
        ∀ S : PeriodicQuaternionicSolution (D z), ∀ x,
          paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
          b₁*paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ S.u x ∧
          S.u x ≤ b₀*paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime z) x := by
  have hA : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).background p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0} := by
    apply continuousOn_family_quaternionHessian_of_germs (Z := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (m := d+1)
      (s := 4) OAI.Analysis.Calculus.Quaternion.fourSlots (f := B) (g := fun z => (D z).background)
      (fun _ _ => hB.contDiffAt)
    intro p hp
    rw [(hD p.1 hp.1).background]
  have hR : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (D p.1).defining p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0} := by
    apply continuousOn_family_quaternionHessian_of_germs (Z := (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3)) (m := d+1)
      (s := 4) OAI.Analysis.Calculus.Quaternion.fourSlots (g := fun z => (D z).defining)
      (f := fun p => paddedPhysicalDefining d a (OAI.Analysis.PDE.Green.energyComplexTime p.1) p.2)
    · intro p hp
      exact contDiffAt_paddedPhysicalDefining_joint d a ha p hp.1.1.le
        (((hD p.1 hp.1).closed p.2).mp hp.2)
    · intro p hp
      exact (hD p.1 hp.1).defining_germ p.2 (((hD p.1 hp.1).closed p.2).mp hp.2)
  have hFc : ContinuousOn (fun p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) × (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d+1) 4) => (D p.1).density p.2)
      {p | p.1 ∈ OAI.Analysis.PDE.Concentration.physicalEnergyAnnulus a ∧ (D p.1).defining p.2 ≤ 0} := by
    apply hF.continuous.continuousOn.congr
    intro p hp
    change (D p.1).density p.2 = F p
    rw [(hD p.1 hp.1).density]
  obtain ⟨ρ,hρ,hρsub,b₁,b₀,hb₀,hb,hbound⟩ :=
    local_uniform_paddedPhysical_barriers a ha z₀ hz₀ (D z₀) D
      (hD z₀ hz₀).closed (fun z hz => (hD z hz).closed) hA hR hFc
  refine ⟨ρ,hρ,hρsub,b₁,b₀,hb₀,hb,?_⟩
  intro z hz S x hx
  have hr := ((hD z (hρsub hz)).defining_germ x hx).eq_of_nhds
  simpa only [hr] using hbound z hz S x (((hD z (hρsub hz)).closed x).mpr hx)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0888

noncomputable section WrapFile1011
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped ContDiff ComplexOrder

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finiteDimensional_transverse_of_split
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V) : FiniteDimensional ℝ V := by
  let T : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 →ₗ[ℝ] V :=
    (LinearMap.snd ℝ P V).comp e.toLinearEquiv.toLinearMap
  apply FiniteDimensional.of_surjective T
  intro v
  obtain ⟨x, hx⟩ := e.surjective (0, v)
  exact ⟨x, congrArg Prod.snd hx⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PeriodicQuaternionicData.solutionOfPotential
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (ψ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b ψ)
    (hb : ∀ x, D.defining x = 0 → ψ x = D.background x)
    (hpos : ∀ x, D.defining x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x, D.defining x ≤ 0 →
      OAI.OLinearAlgebra.Moore.mooreDet m (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = D.density x) :
    PeriodicQuaternionicSolution D where
  u := ψ - D.background
  smooth := hψ.sub D.background_smooth
  periodic := by
    intro x l
    change ψ _ - D.background _ = ψ x - D.background x
    rw [hp x l, D.background_periodic x l]
  boundary := by
    intro x hx
    exact sub_eq_zero.mpr (hb x hx)
  admissible := by
    have h : (fun y => D.background y + (ψ - D.background) y) = ψ := by
      funext y
      simp
    intro x hx
    rw [h]
    exact hpos x hx.le
  equation := by
    have h : (fun y => D.background y + (ψ - D.background) y) = ψ := by
      funext y
      simp
    intro x hx
    rw [h]
    exact heq x hx.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def PeriodicQuaternionicData.solutionOfEmpty
    (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b)
    (hD : ¬ {x | D.defining x ≤ 0}.Nonempty) :
    PeriodicQuaternionicSolution D where
  u := 0
  smooth := contDiff_const
  periodic := by intro x l; rfl
  boundary := by intro x hx; rfl
  admissible := by
    intro x hx
    exact (hD ⟨x, hx.le⟩).elim
  equation := by
    intro x hx
    exact (hD ⟨x, hx.le⟩).elim

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.eq_on_closed
    {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
    (S T : PeriodicQuaternionicSolution D) :
    ∀ x, D.defining x ≤ 0 → S.u x = T.u x := by
  have he := OAI.Analysis.PDE.Dirichlet.quaternionic_dirichlet_uniqueness_continuous_lattice D.dimension e b D.compact
    ((D.background_smooth.add S.smooth).of_le (by simp)).contDiffOn
    ((D.background_smooth.add T.smooth).of_le (by simp)).contDiffOn
    (D.defining_smooth.of_le (by simp))
    (D.background_smooth.continuous.add S.smooth.continuous).continuousOn
    (D.background_smooth.continuous.add T.smooth.continuous).continuousOn
    D.bounded D.defining_periodic
    (D.background_periodic.add S.periodic) (D.background_periodic.add T.periodic)
    (fun x hx => D.defining_positive x hx.le) S.admissible T.admissible
    (fun x hx => (S.equation x hx).trans (T.equation x hx).symm)
    (fun x hx => by simp only [S.boundary x hx, T.boundary x hx])
  intro x hx
  exact add_left_cancel (he x hx)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile1011

noncomputable section WrapFile2021
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {U : Set Z}
  {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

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
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

omit [CompleteSpace Z] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.parameter_base_of_jets
    (S : PeriodicQuaternionicSolution D)
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (_ : α ≤ 1)
    {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hJ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z₀) x = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hK : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z₀) x = 0)
    (hB : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x =
      fderiv ℝ (fderiv ℝ D.background) x)
    (hF : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = D.density x)
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hv₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v₀.val x =
      fderiv ℝ (fderiv ℝ S.u) x)
    (hg₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
      fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x) :
      C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) ∧
      C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 ∧
      C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g ∧
      C.periodicOperator J D.defining_periodic hα (z₀,v₀) = 0 ∧
      C.PositiveAt J hα (z₀,v₀) := by
  have hj : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)) := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    exact BoundedContinuousFunction.ext hJ
  have hk : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
    exact BoundedContinuousFunction.ext hK
  have hsum (x : {x | D.defining x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x + OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v₀.val x =
        OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x := by
    rw [hB,hv₂,hg₂]
    exact (OAI.Analysis.PDE.Dirichlet.second_fderiv_add (D.background_smooth.of_le (by simp))
      (S.smooth.of_le (by simp)) x).symm
  have hbase := holder_add_second_eq J v₀ g (C.background z₀) hsum
  have hq (x : {x | D.defining x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => D.background y + S.u y) x :=
    OAI.Analysis.PDE.Dirichlet.quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots g _ x (hg₂ x)
  have hh := parameter_hessianField_base C J hα z₀ v₀ g hj hk hbase
  refine ⟨hj,hk,hbase,?_,?_⟩
  · apply parameter_periodicOperator_zero C J D.defining_periodic hα hz₀ v₀
    intro x
    rw [hh,hq,hF,S.closed_equation x x.property]
  · unfold OAI.Analysis.PDE.Schauder.ParameterJetFields.PositiveAt
    rw [hh]
    intro x q hq'
    rw [hq]
    exact (OAI.Analysis.PDE.Dirichlet.complexify_posDef_iff_unit_sphere _
      (OAI.Analysis.PDE.Dirichlet.quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots ((D.background_smooth.add S.smooth).of_le (by simp)).contDiffAt)).mp
      (S.closed_positive x x.property) q hq'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure ClassicalParameterBase
    (S : PeriodicQuaternionicSolution D) (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (z₀ : Z) where
  correction : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)
  full : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
  value : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value correction.val x = S.u x
  second : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative full x =
    fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x
  periodic : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value full))
  jacobian : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
  curvature : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0
  hessian : C.background z₀ + J.second correction = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM full
  zero : C.periodicOperator J D.defining_periodic hα (z₀,correction) = 0
  positive : C.PositiveAt J hα (z₀,correction)

omit [CompleteSpace Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.nonempty_parameter_base
    (S : PeriodicQuaternionicSolution D) (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hJ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z₀) x = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hK : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z₀) x = 0)
    (hB : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x =
      fderiv ℝ (fderiv ℝ D.background) x)
    (hF : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = D.density x) :
    Nonempty (ClassicalParameterBase S C J hα z₀) := by
  obtain ⟨v₀,g,hv₀,hv₁,hv₂,hg₂,hg₀,hgp⟩ := S.exists_full_banach_jet (hΩD := hΩK) hα hα1
  have hb := S.parameter_base_of_jets C J hα hα1 hz₀ hJ hK hB hF v₀ g hv₂ hg₂
  exact ⟨⟨v₀,g,hv₀,hg₂,hgp,hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2⟩⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2021

noncomputable section WrapFile2022
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore
open scoped ContDiff Matrix.Norms.Elementwise

variable {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ V] [Nontrivial V] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicData.closed_subset_closure (D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b) :
    {x | D.defining x ≤ 0} ⊆ closure {x | D.defining x < 0} := by
  rw [OAI.Analysis.PDE.Weak.closure_strict_sublevel_of_regular D.defining
    (D.defining_smooth.of_le (by simp)) D.regular]

omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.full_jet_inverse
    [Nonempty {x | D.defining x ≤ 0}]
    (S : PeriodicQuaternionicSolution D) (hα : 0 < α) (hα1 : α < 1)
    (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)) (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (hg₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
      fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x) :
    (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.periodicMooreDirichletOperator
      (isOpen_lt D.defining_smooth.continuous continuous_const) D.closed_subset_closure
      (D.defining_periodic.comp (fun t => t < 0))
      (D.defining_periodic.comp (fun t => t ≤ 0)) hα.le OAI.Analysis.Calculus.Quaternion.fourSlots g hg) (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  have hH (x : {x | D.defining x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (g + (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)).val)) x =
        OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => D.background y + S.u y) x := by
    simp only [ZeroMemClass.coe_zero,add_zero]
    exact OAI.Analysis.PDE.Dirichlet.quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots g _ x (hg₂ x)
  obtain ⟨L,hL⟩ := OAI.Analysis.PDE.Dirichlet.exists_periodicMooreDirichlet_derivative_equiv_unconditional
    D.dimension e b D.compact D.defining_smooth D.defining_periodic D.bounded D.regular
    D.defining_positive D.closed_subset_closure hα hα1 (fun y => D.background y + S.u y)
    ((D.background_smooth.add S.smooth).of_le (by simp))
    (D.background_periodic.add S.periodic) S.closed_positive g hg (0 : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) hH
  exact ⟨L,hL.symm⟩

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2022

noncomputable section WrapFile2025
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module Filter OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise Topology

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [Nontrivial V]
  [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {U : Set Z}
  {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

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
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) := IsBoundedSMul.continuousSMul

omit [CompleteSpace Z] [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.parameter_partial_isInvertible
    [Nonempty {x | D.defining x ≤ 0}]
    (S : PeriodicQuaternionicSolution D)
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 < α) (hα1 : α < 1)
    (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hj : C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4)))
    (hk : C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0)
    (v₀ : (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (g : (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α))
    (hg : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)))
    (hg₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
      fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x)
    (hbase : C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g) :
    ((fderiv ℝ (C.periodicOperator J D.defining_periodic hα.le) (z₀,v₀)).comp
      (ContinuousLinearMap.inr ℝ Z (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b))).IsInvertible := by
  apply C.partial_fderiv_base_isInvertible J D.defining_periodic hα.le hU z₀ hz₀ hj hk
    (isOpen_lt D.defining_smooth.continuous continuous_const) D.closed_subset_closure
    (D.defining_periodic.comp (fun t => t < 0))
    (D.defining_periodic.comp (fun t => t ≤ 0)) g hg v₀ hbase
  exact S.full_jet_inverse hα hα1 g hg hg₂

omit [FiniteDimensional ℝ P] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ClassicalParameterBase.exists_positive_family
    [Nonempty {x | D.defining x ≤ 0}]
    {S : PeriodicQuaternionicSolution D} {C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b}
    {J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b} (hα : 0 < α) (hα1 : α < 1)
    (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U)
    (B : ClassicalParameterBase S C J hα.le z₀) :
    ∃ (v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ v W ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v z₀).val x = S.u x) ∧
      ∀ z ∈ W, C.periodicOperator J D.defining_periodic hα.le (z,v z) = 0 ∧
        C.PositiveAt J hα.le (z,v z) := by
  have hder := S.parameter_partial_isInvertible C J hα hα1 hU hz₀ B.jacobian B.curvature
    B.correction B.full B.periodic B.second B.hessian
  obtain ⟨v,W,hW,hW0,hWU,hv,hv0,hev⟩ := C.exists_positive_implicit_family_open J D.compact
    D.defining_smooth.continuous D.defining_periodic D.bounded hα.le hU hz₀ B.correction B.zero hder B.positive
  refine ⟨v,W,hW,hW0,hWU,hv,?_,hev⟩
  simpa only [hv0] using B.value

omit [FiniteDimensional ℝ P] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem PeriodicQuaternionicSolution.exists_positive_parameter_family
    [Nonempty {x | D.defining x ≤ 0}]
    (S : PeriodicQuaternionicSolution D)
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 < α) (hα1 : α < 1)
    (hU : IsOpen U) {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hJ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z₀) x = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4))
    (hK : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z₀) x = 0)
    (hB : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x =
      fderiv ℝ (fderiv ℝ D.background) x)
    (hF : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = D.density x) :
    ∃ (v : Z → (OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b)) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧ W ⊆ U ∧
      ContDiffOn ℝ ∞ v W ∧
      (∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (v z₀).val x = S.u x) ∧
      ∀ z ∈ W, C.periodicOperator J D.defining_periodic hα.le (z,v z) = 0 ∧
        C.PositiveAt J hα.le (z,v z) := by
  obtain ⟨B⟩ := S.nonempty_parameter_base C J hα.le hα1.le hz₀ hJ hK hB hF
  exact B.exists_positive_family hα hα1 hU hz₀

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile2025

noncomputable section WrapFile0547
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def inwardAnnulus {n : ℕ} (ξ : Space n) : ℂ := OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inwardAnnulus_eq {n : ℕ} (ξ : Space n) :
    inwardAnnulus ξ = OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ) • ξ) := by
  simp [inwardAnnulus,OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff,smul_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_inwardAnnulus (n : ℕ) : ContDiff ℝ ∞ (@inwardAnnulus n) :=
  (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingAnnularCutoff n).comp (contDiff_id.const_smul _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_inwardAnnulus (n : ℕ) : HasCompactSupport (@inwardAnnulus n) :=
  (OAI.Analysis.Fourier.LocalSmoothing.hasCompactSupport_smoothingAnnularCutoff n).comp_smul (by norm_num)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem zero_notMem_tsupport_inwardAnnulus (n : ℕ) :
    (0 : Space n) ∉ tsupport inwardAnnulus := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ)<1/2)] with ξ hξ
  have hn : ‖ξ‖ < 1/2 := by simpa only [Metric.mem_ball,dist_zero_right] using hξ
  change OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff ((2:ℝ) • ξ) = 0
  apply OAI.Analysis.Fourier.LocalSmoothing.smoothingAnnularCutoff_eq_zero
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowRemainder {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) : ℂ :=
  χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) * OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowWaveAnnulus_sum {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (N : ℕ) (ξ : Space n) :
    ∑ k ∈ Finset.range N, lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ =
      χ ξ * (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1) *
        (OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ,ih]
      simp only [lowWaveAnnulus,inwardAnnulus_eq,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale,inv_pow,inv_inv,
        smul_smul,pow_succ]
      ring_nf

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_smoothingLowCutoff_inward_zero {n : ℕ} {ξ : Space n} (hξ : ξ ≠ 0) :
    ∀ᶠ N : ℕ in atTop, OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ) = 0 := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hg : Tendsto (fun N : ℕ => (2:ℝ)^N*‖ξ‖) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const hn
  filter_upwards [hg.eventually (eventually_ge_atTop (16:ℝ))] with N hN
  unfold OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff
  rw [(OAI.Analysis.Fourier.LocalSmoothing.smoothingLowBump n).zero_of_le_dist]
  · simp
  · simpa only [OAI.Analysis.Fourier.LocalSmoothing.smoothingLowBump,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) N)] using hN

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_lowWaveAnnulus_sum {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (ξ : Space n) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N,
      lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ)
      atTop (𝓝 (lowRemainder χ T ξ)) := by
  simp only [lowWaveAnnulus_sum]
  by_cases hξ : ξ = 0
  · subst ξ
    simp [lowRemainder]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_smoothingLowCutoff_inward_zero hξ] with N hN
    simp only [lowRemainder,hN,sub_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_lowWaveAnnulus_sum_le {n : ℕ} (χ : Space n → ℂ) (T : ℝ) (N : ℕ) (ξ : Space n) :
    ‖∑ k ∈ Finset.range N,lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ‖ ≤
      4*‖χ ξ‖ := by
  rw [lowWaveAnnulus_sum,norm_mul,norm_mul]
  have he : ‖Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))-1‖ ≤ 2 := by
    have H := norm_sub_le (Complex.exp (-Complex.I * (T*‖ξ‖ : ℝ))) (1:ℂ)
    norm_num [Complex.norm_exp] at H
    simpa only [Complex.ofReal_mul,neg_mul] using H
  have hl : ‖OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ((2:ℝ)^N • ξ)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith [OAI.Analysis.Fourier.LocalSmoothing.norm_smoothingLowCutoff_le_one ξ,
      OAI.Analysis.Fourier.LocalSmoothing.norm_smoothingLowCutoff_le_one ((2:ℝ)^N • ξ)])
  calc
    _ ≤ (‖χ ξ‖*2)*2 := mul_le_mul
      (mul_le_mul_of_nonneg_left he (norm_nonneg _)) hl (norm_nonneg _) (by positivity)
    _ = _ := by ring

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0547

noncomputable section WrapFile0548
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_lowWaveAnnulus {n : ℕ} {b χ : Space n → ℂ}
    (hb : Continuous b) (hχ : Continuous χ) (r T : ℝ) :
    Continuous (lowWaveAnnulus b χ r T) := by
  unfold lowWaveAnnulus
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_lowWaveAnnulus {n : ℕ} {b χ : Space n → ℂ}
    (hb : Continuous b) (hχ : Continuous χ) (hc : HasCompactSupport χ) (r T : ℝ) :
    Integrable (lowWaveAnnulus b χ r T) := by
  apply (continuous_lowWaveAnnulus hb hχ r T).integrable_of_hasCompactSupport
  exact (hc.mul_left).mul_right

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_finset_sum {n : ℕ} {I : Type*} (s : Finset I)
    (f : I → Space n → ℂ) (hf : ∀ i ∈ s, Integrable (f i)) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ i ∈ s,f i ξ) = fun x => ∑ i ∈ s, OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f i) x := by
  funext x
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,Finset.mul_sum,integral_finsetSum s
    (fun i hi => OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul (hf i hi) x),Finset.smul_sum]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_lowRemainder {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (T : ℝ) :
    Integrable (lowRemainder χ T) := by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold lowRemainder
    have := (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff n).continuous
    fun_prop
  · exact hc.mul_right.mul_right

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_angularInverse_low_sum {n : ℕ} {χ : Space n → ℂ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ) (T : ℝ) (x : Space n) :
    Tendsto (fun N : ℕ => OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ k ∈ Finset.range N,
      lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T ξ) x)
      atTop (𝓝 (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowRemainder χ T) x)) := by
  unfold OAI.Analysis.Fourier.LocalSmoothing.angularInverse
  apply Tendsto.const_smul
  apply tendsto_integral_of_dominated_convergence (fun ξ => 4*‖χ ξ‖)
  · intro N
    apply (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul _ x).aestronglyMeasurable
    exact integrable_finsetSum _ (fun k _ => integrable_lowWaveAnnulus
      (contDiff_inwardAnnulus n).continuous hχ hc _ T)
  · exact (hχ.integrable_of_hasCompactSupport hc).norm.const_mul 4
  · intro N
    filter_upwards [] with ξ
    simpa [norm_mul,Complex.norm_exp] using norm_lowWaveAnnulus_sum_le χ T N ξ
  · filter_upwards [] with ξ
    exact tendsto_const_nhds.mul (tendsto_lowWaveAnnulus_sum χ T ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_lowRemainder_kernel {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (lowRemainder χ T)) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := uniform_lowWaveAnnulus_kernel
    (contDiff_inwardAnnulus n) (hasCompactSupport_inwardAnnulus n)
    (zero_notMem_tsupport_inwardAnnulus n) hχ
  refine ⟨2*C,mul_nonneg (by norm_num) hC,?_⟩
  intro T hT
  let f : ℕ → Space n → ℂ := fun k => lowWaveAnnulus inwardAnnulus χ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) T
  have hi (k : ℕ) : Integrable (f k) := integrable_lowWaveAnnulus
    (contDiff_inwardAnnulus n).continuous hχ.continuous hc _ T
  have hsum (N : ℕ) : (∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) ≤ 2 := by
    have ht : (∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k) = 2*(1-OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale N) := by
      induction N with
      | zero => simp [OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale]
      | succ N ih => rw [Finset.sum_range_succ,ih,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_succ]; ring
    rw [ht]
    linarith [OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos N]
  have hpartial (N : ℕ) :
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => ∑ k ∈ Finset.range N,f k ξ)) 1 volume ≤
        ENNReal.ofReal (2*C) := by
    rw [angularInverse_finset_sum _ f (fun k _ => hi k)]
    calc
      _ ≤ ∑ k ∈ Finset.range N,eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f k)) 1 volume := by
        simpa only [Finset.sum_fn] using
          (eLpNorm_sum_le (s := Finset.range N) (f := fun k => OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f k)) le_rfl)
      _ ≤ ∑ k ∈ Finset.range N,ENNReal.ofReal (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k*C) :=
        Finset.sum_le_sum (fun k _ => hbound _ (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos k)
          (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_le_one k) T hT)
      _ = ENNReal.ofReal ((∑ k ∈ Finset.range N,OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale k)*C) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
          mul_nonneg (OAI.Analysis.Fourier.LocalSmoothing.smoothingDyadicScale_pos k).le hC),Finset.sum_mul]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hsum N) hC)
  apply Lp.eLpNorm_le_of_ae_tendsto (u := atTop) (Eventually.of_forall hpartial)
  · intro N
    exact (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse
      (integrable_finsetSum _ (fun k _ => hi k))).aestronglyMeasurable
  · exact (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse
      (integrable_lowRemainder hχ.continuous hc T)).aestronglyMeasurable
  · exact Eventually.of_forall (tendsto_angularInverse_low_sum hχ.continuous hc T)

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0548

noncomputable section WrapFile0549
open OAI.Analysis.Fourier.Wave

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Filter MeasureTheory
open scoped ContDiff Topology FourierTransform ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem angularInverse_add_integrable {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    OAI.Analysis.Fourier.LocalSmoothing.angularInverse (f+g) = OAI.Analysis.Fourier.LocalSmoothing.angularInverse f+OAI.Analysis.Fourier.LocalSmoothing.angularInverse g := by
  funext x
  simp only [OAI.Analysis.Fourier.LocalSmoothing.angularInverse,mul_add,integral_add (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul hf x)
    (OAI.Analysis.Fourier.LocalSmoothing.integrable_angularKernel_mul hg x),smul_add,Pi.add_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def highCore {n : ℕ} (χ : Space n → ℂ) (ξ : Space n) := χ ξ*(1-OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowCore_smooth {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (lowCore χ) := hχ.mul (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff _)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem highCore_smooth {n : ℕ} {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (highCore χ) := hχ.mul (contDiff_const.sub (OAI.Analysis.Fourier.LocalSmoothing.contDiff_smoothingLowCutoff _))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowCore_compact {n : ℕ} {χ : Space n → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (lowCore χ) := hc.mul_right
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem highCore_compact {n : ℕ} {χ : Space n → ℂ} (hc : HasCompactSupport χ) :
    HasCompactSupport (highCore χ) := hc.mul_right
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem highCore_away {n : ℕ} (χ : Space n → ℂ) : (0 : Space n) ∉ tsupport (highCore χ) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [Metric.ball_mem_nhds (0 : Space n) (by norm_num : (0:ℝ)<1)] with ξ hξ
  have hnorm : ‖ξ‖ ≤ 1 := (by simpa only [Metric.mem_ball,dist_zero_right] using hξ : ‖ξ‖<1).le
  simp only [highCore,OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff_eq_one hnorm,sub_self,mul_zero,Pi.zero_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem waveAmplitude_low_decomposition {n : ℕ} (χ : Space n → ℂ) (T : ℝ) :
    waveAmplitude χ 1 T = (lowCore χ+lowRemainder χ T)+waveAmplitude (highCore χ) 1 T := by
  funext ξ
  simp only [lowCore,highCore,lowRemainder,waveAmplitude,div_one,Pi.add_apply]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inverse_kernel_triple_bound {n : ℕ} {f g h : Space n → ℂ}
    (hf : Integrable f) (hg : Integrable g) (hh : Integrable h) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hfa : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse f) 1 volume ≤ .ofReal A)
    (hgb : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse g) 1 volume ≤ .ofReal B)
    (hhd : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse h) 1 volume ≤ .ofReal D) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse ((f+g)+h)) 1 volume ≤ .ofReal (A+B+D) := by
  rw [angularInverse_add_integrable (hf.add hg) hh,angularInverse_add_integrable hf hg]
  exact ((eLpNorm_add_le le_rfl).trans (add_le_add (eLpNorm_add_le le_rfl) le_rfl)).trans
    ((add_le_add (add_le_add hfa hgb) hhd).trans_eq (by
      rw [ENNReal.ofReal_add (add_nonneg hA hB) hD,ENNReal.ofReal_add hA hB]))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fixed_smooth_kernel_bound {n : ℕ} {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ A : ℝ, 0 ≤ A ∧ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse χ) 1 volume ≤ .ofReal A := by
  have ht := (memLp_one_iff_integrable.mpr
    (OAI.Analysis.Fourier.BochnerRiesz.integrable_angularInverse_cutoff hχ hc)).eLpNorm_ne_top
  exact ⟨_,ENNReal.toReal_nonneg,le_of_eq (ENNReal.ofReal_toReal ht).symm⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_fixed_frequency_kernel {d : ℕ} {χ : Space (d+1) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (waveAmplitude χ 1 T)) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨A,hA,ha⟩ := fixed_smooth_kernel_bound (lowCore_smooth hχ) (lowCore_compact hc)
  obtain ⟨B,hB,hb⟩ := uniform_lowRemainder_kernel hχ hc
  obtain ⟨D,hD,hd⟩ := uniform_wave_annular_kernel
    (highCore_smooth hχ) (highCore_compact hc) (highCore_away χ)
  refine ⟨A+B+D,by positivity,?_⟩
  intro T hT
  have hai : Integrable (lowCore χ) volume :=
    (lowCore_smooth hχ).continuous.integrable_of_hasCompactSupport (lowCore_compact hc)
  have hdi := waveAmplitude_integrable (highCore_smooth hχ).continuous (highCore_compact hc) 1 T
  rw [waveAmplitude_low_decomposition]
  apply inverse_kernel_triple_bound hai (integrable_lowRemainder hχ.continuous hc T) hdi hA hB hD.le ha (hb T hT)
  rw [← eLpNorm_fourierInv_eq_angularInverse hdi]
  simpa only [Real.one_rpow,mul_one] using hd 1 (by norm_num) le_rfl T hT

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_fixed_semiclassicalWaveKernel_L1 {d : ℕ} {χ : Space (d+1) → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T ∈ Icc (1:ℝ) 2,
      eLpNorm (fun x => (((2*Real.pi:ℝ):ℂ)^(d+1))⁻¹*
        semiclassicalWaveKernel volume χ 1 T x) 1 volume ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,hbound⟩ := uniform_fixed_frequency_kernel hχ hc
  refine ⟨C,hC,?_⟩
  intro T hT
  have he := funext (normalized_semiclassicalWaveKernel_eq_angularInverse χ
    (by norm_num : (0:ℝ)<1) T)
  rw [he]
  simpa only [one_smul] using hbound T hT

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0549

noncomputable section WrapFile0550
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing.Interpolation

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_fixed_waveKernel_L1 {n : ℕ} (hn : 0 < n) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (1 : ℝ) 2,
      eLpNorm (waveKernel χ 1 t) 1 volume ≤ .ofReal C := by
  cases n with
  | zero => omega
  | succ d =>
    obtain ⟨C,hC,hb⟩ := OAI.Analysis.Fourier.WavePackets.uniform_fixed_semiclassicalWaveKernel_L1 hχ hc
    refine ⟨C,hC,?_⟩
    intro t ht
    simpa only [waveKernel] using! hb t ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fixedFrequency_weighted_bound {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p)
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {m : Space n → ℝ} (hm : m.HasTemperateGrowth) (hne : ∀ ξ, m ξ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave χ 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤ .ofReal C *
          eLpNorm (OAI.Analysis.Fourier.BesselPotential.angularSchwartzMultiplier m f) (.ofReal p) volume := by
  exact fixedFrequency_weighted_bound_of_kernel hp hχ hc hm hne
    (uniform_fixed_waveKernel_L1 hn (contDiff_unweightedCutoff hχ hm hne)
      (hasCompactSupport_unweightedCutoff m hc))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowFrequency_bessel_bound {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.besselPotential σ f) (.ofReal p) volume := by
  exact lowFrequency_bessel_bound_of_kernel hp σ
    (fun _ hχ hc => uniform_fixed_waveKernel_L1 hn hχ hc)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowFrequency_logBessel_bound {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 ≤ p) (s B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (fun z : Space n × ℝ => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.smoothingLowCutoff 1 z.2 f z.1)
        (.ofReal p) (OAI.Analysis.Fourier.LocalSmoothing.observationMeasure n) ≤
      .ofReal C * eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.logBesselPotential s B f) (.ofReal p) volume := by
  exact lowFrequency_logBessel_bound_of_kernel hp s B
    (fun _ hχ hc => uniform_fixed_waveKernel_L1 hn hχ hc)

end OAI.Analysis.Fourier.LocalSmoothing.Interpolation
end
end WrapFile0550

noncomputable section WrapFile0551
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem euclideanLocalSmoothing_of_logarithmicRefinement
    (hlog : LogarithmicRefinement) : EuclideanLocalSmoothing := by
  intro n hn p ε hp hε
  rcases hε with hε | ⟨rfl, rfl⟩
  · obtain ⟨C,hC,hfreq⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.frequency_bound_of_logarithmicRefinement
      hlog hn hp (contDiff_smoothingAnnularCutoff n)
      (hasCompactSupport_smoothingAnnularCutoff n) (zero_notMem_tsupport_smoothingAnnularCutoff n)
    obtain ⟨C₀,hC₀,hlow⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.lowFrequency_bessel_bound
      (show 0 < n by omega) (show 1 ≤ p by linarith) (smoothingOrder n p + ε)
    have hpp : 1 ≤ ENNReal.ofReal p := by
      simpa only [← ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
    exact localSmoothing_sobolev_of_frequency_bounds hpp ENNReal.ofReal_ne_top
      (smoothingOrder n p) (2*n+5) hC.le
      (fun h hh h1 f ↦ (hfreq h hh h1 f).2) hε hC₀.le hlow
  · refine ⟨1, by norm_num, ?_⟩
    intro f
    simpa only [add_zero, ENNReal.ofReal_ofNat, ENNReal.ofReal_one, one_mul] using
      localSmoothing_two f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem logarithmicSobolev_of_logarithmicRefinement
    (hlog : LogarithmicRefinement) : LogarithmicSobolev := by
  intro n hn p B hp hB
  obtain ⟨C,hC,hfreq⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.frequency_bound_of_logarithmicRefinement
    hlog hn hp.le (contDiff_smoothingAnnularCutoff n)
    (hasCompactSupport_smoothingAnnularCutoff n) (zero_notMem_tsupport_smoothingAnnularCutoff n)
  obtain ⟨C₀,hC₀,hlow⟩ := OAI.Analysis.Fourier.LocalSmoothing.Interpolation.lowFrequency_logBessel_bound
    (show 0 < n by omega) (show 1 ≤ p by linarith) (smoothingOrder n p) B
  have hpp : 1 ≤ ENNReal.ofReal p := by
    simpa only [← ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ p by linarith)
  have hB' : ((2*n+5 : ℕ) : ℝ) + 1 < B := by
    push_cast
    linarith
  exact localSmoothing_log_of_frequency_bounds hpp ENNReal.ofReal_ne_top
    (smoothingOrder n p) (2*n+5) hC.le
    (fun h hh h1 f ↦ (hfreq h hh h1 f).2) hB' hC₀.le hlow

end OAI.Analysis.Fourier.LocalSmoothing
end
end WrapFile0551
