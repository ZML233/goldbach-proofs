import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part079
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part080
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part082
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part085

noncomputable section WrapFile1842
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance secondSourceCLMGroup (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance secondSourceCLMSpace (E F : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] F) := inferInstance

variable {I : Type*} [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprMatrixValueGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprMatrixValueSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprScalar1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprScalar1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprScalar2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprScalar2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprScalar3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprScalar3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprVector1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprVector1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprVector2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprVector2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprVector3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprVector3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprMatrixGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprMatrixSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprFirstGroup : NormedAddCommGroup (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprFirstSpace : NormedSpace ℝ (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprFirstDualGroup : NormedAddCommGroup (FirstFieldJet I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprFirstDualSpace : NormedSpace ℝ (FirstFieldJet I →L[ℝ] ℝ) := by
  exact ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldFirstExpression (z : FirstFieldJet I) (v : (EuclideanSpace ℝ I)) : ℝ :=
  z.1.1.2 (z.2.1.1 v) + z.1.2.1 v z.1.2.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldSecondExpression (z : FirstFieldJet I) (U : (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ)
    (v w : (EuclideanSpace ℝ I)) : ℝ :=
  U v w z.1.2.2 + z.1.2.1 v (z.2.1.1 w) + z.1.2.1 w (z.2.1.1 v) +
    z.1.1.2 (z.2.1.2 v w)

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fieldFirstExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {v : V → (EuclideanSpace ℝ I)} (hz : ContDiff ℝ k z) (hv : ContDiff ℝ k v) :
    ContDiff ℝ k (fun x => fieldFirstExpression (z x) (v x)) := by
  unfold fieldFirstExpression
  fun_prop

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fieldSecondExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {U : V → (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ}
    {v w : V → (EuclideanSpace ℝ I)} (hz : ContDiff ℝ k z) (hU : ContDiff ℝ k U)
    (hv : ContDiff ℝ k v) (hw : ContDiff ℝ k w) :
    ContDiff ℝ k (fun x => fieldSecondExpression (z x) (U x) (v x) (w x)) := by
  unfold fieldSecondExpression
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev SecondFieldRestJet (I : Type*) [Fintype I] :=
  ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) ×
    (EuclideanSpace ℝ I →L[ℝ] Matrix I I ℝ)) ×
    (EuclideanSpace ℝ I × ((EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) ×
      (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprRestGroup : NormedAddCommGroup (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprRestSpace : NormedSpace ℝ (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldCommutatorExpression (z : FirstFieldJet I) (q : SecondFieldRestJet I) : ℝ :=
  (∑ i : I, ∑ j : I, z.1.1.1 i j *
    (fieldSecondExpression z q.1.1 (EuclideanSpace.single i 1)
        (q.2.2.1 (EuclideanSpace.single j 1)) +
      fieldSecondExpression z q.1.1 (EuclideanSpace.single j 1)
        (q.2.2.1 (EuclideanSpace.single i 1)) +
      fieldFirstExpression z (q.2.2.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) -
    ∑ i : I, ∑ j : I, (q.1.2 q.2.1) i j *
      fieldSecondExpression z q.1.1 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fieldCommutatorExpression {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {k : WithTop ℕ∞}
    {z : V → FirstFieldJet I} {q : V → SecondFieldRestJet I}
    (hz : ContDiff ℝ k z) (hq : ContDiff ℝ k q) :
    ContDiff ℝ k (fun x => fieldCommutatorExpression (z x) (q x)) := by
  unfold fieldCommutatorExpression fieldSecondExpression fieldFirstExpression
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev SecondFieldSourceJet (I : Type*) [Fintype I] :=
  (FirstFieldJet I × FirstFieldJet I) × SecondFieldRestJet I

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprFullGroup : NormedAddCommGroup (SecondFieldSourceJet I) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceExprFullSpace : NormedSpace ℝ (SecondFieldSourceJet I) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondFieldExpression (z : SecondFieldSourceJet I) : ℝ :=
  fderiv ℝ firstFieldExpression z.1.1 z.1.2 + fieldCommutatorExpression z.1.1 z.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_secondFieldExpression (k : WithTop ℕ∞) :
    ContDiff ℝ k (secondFieldExpression (I := I)) := by
  have hD : ContDiff ℝ k (fderiv ℝ (firstFieldExpression (I := I))) :=
    (contDiff_firstFieldExpression (I := I) (k + 1)).fderiv_right (m := k) le_rfl
  unfold secondFieldExpression
  apply ContDiff.add
  · exact (hD.comp (contDiff_fst.comp contDiff_fst)).clm_apply
      (contDiff_snd.comp contDiff_fst)
  · exact contDiff_fieldCommutatorExpression (contDiff_fst.comp contDiff_fst) contDiff_snd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondFieldRestJet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u : (EuclideanSpace ℝ I) → ℝ) (S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I))
    (x : (EuclideanSpace ℝ I)) : SecondFieldRestJet I :=
  ((fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x, fderiv ℝ A x),
    (S x, (fderiv ℝ S x, fderiv ℝ (fderiv ℝ S) x)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldCommutatorExpression_jet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hT : ContDiff ℝ 2 T) (x : (EuclideanSpace ℝ I)) :
    fieldCommutatorExpression (firstFieldJet A u f T x) (secondFieldRestJet A u S x) =
      indexedFieldCommutator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x := by
  have hAe (i j : I) :
      fderiv ℝ (fun y => A y i j) x (S x) = (fderiv ℝ A x (S x)) i j := by
    rw [fderiv_apply ((contDiff_pi.mp hA i).differentiable one_ne_zero x) j,
      fderiv_apply (hA.differentiable one_ne_zero x) i]
    rfl
  unfold fieldCommutatorExpression indexedFieldCommutator indexedFieldCorrection
    indexedNondivergenceOperator
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT, OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT]
    have h1 := OAI.Analysis.PDE.Elliptic.directionalDerivative_fieldDerivative (hu.of_le (by norm_num))
      (hT.differentiable (by norm_num))
      (fderiv ℝ (fderiv ℝ S) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) x
    exact congrArg (fun z => A x i j *
      (fieldSecondExpression (firstFieldJet A u f T x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) (EuclideanSpace.single i 1)
        (fderiv ℝ S x (EuclideanSpace.single j 1)) +
      fieldSecondExpression (firstFieldJet A u f T x)
        (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) (EuclideanSpace.single j 1)
        (fderiv ℝ S x (EuclideanSpace.single i 1)) + z)) h1.symm
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [OAI.Analysis.PDE.Elliptic.hessian_fieldDerivative hu hT]
    change (fderiv ℝ A x (S x)) i j * _ = fderiv ℝ (fun y => A y i j) x (S x) * _
    rw [hAe]
    rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondFieldSourceJet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : (EuclideanSpace ℝ I)) : SecondFieldSourceJet I :=
  ((firstFieldJet A u f T x, firstFieldJetDifferential A u f T x (S x)),
    secondFieldRestJet A u S x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondFieldExpression_jet (A : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ)
    (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u)
    (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T) (x : (EuclideanSpace ℝ I)) :
    secondFieldExpression (secondFieldSourceJet A u f T S x) =
      OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => OAI.Analysis.PDE.Elliptic.fieldDerivative f T y + indexedFieldCorrection A u T y) S x +
        indexedFieldCommutator A (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x := by
  change fderiv ℝ firstFieldExpression (firstFieldJet A u f T x)
    (firstFieldJetDifferential A u f T x (S x)) +
    fieldCommutatorExpression (firstFieldJet A u f T x) (secondFieldRestJet A u S x) = _
  rw [← first_field_source_derivative A u f T S hA hu hf hT,
    fieldCommutatorExpression_jet A u f T S hA hu (hT.of_le (by norm_num))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreSecondFieldForcing_eq_expression {n : ℕ}
    (u f : CoordinateSpace n 4 → ℝ) (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 2 f) (hT : ContDiff ℝ 3 T)
    (x : CoordinateSpace n 4) :
    mooreSecondFieldForcing u f T S x = secondFieldExpression
      (secondFieldSourceJet (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
        u f T S x) := by
  exact (secondFieldExpression_jet _ u f T S
    ((contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hu))
    hu hf hT x).symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1842

noncomputable section WrapFile1843
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
namespace Inst_sourceBoundMatrixValueGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundMatrixValueGroup : NormedAddCommGroup (Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup (I → I → ℝ))
end Inst_sourceBoundMatrixValueGroup
open scoped Inst_sourceBoundMatrixValueGroup
namespace Inst_sourceBoundMatrixValueSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundMatrixValueSpace : NormedSpace ℝ (Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ (I → I → ℝ))
end Inst_sourceBoundMatrixValueSpace
open scoped Inst_sourceBoundMatrixValueSpace
namespace Inst_sourceBoundScalar1Group
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundScalar1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
end Inst_sourceBoundScalar1Group
open scoped Inst_sourceBoundScalar1Group
namespace Inst_sourceBoundScalar1Space
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundScalar1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
end Inst_sourceBoundScalar1Space
open scoped Inst_sourceBoundScalar1Space
namespace Inst_sourceBoundScalar2Group
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundScalar2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
end Inst_sourceBoundScalar2Group
open scoped Inst_sourceBoundScalar2Group
namespace Inst_sourceBoundScalar2Space
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundScalar2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
end Inst_sourceBoundScalar2Space
open scoped Inst_sourceBoundScalar2Space
namespace Inst_sourceBoundScalar3Group
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundScalar3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
end Inst_sourceBoundScalar3Group
open scoped Inst_sourceBoundScalar3Group
namespace Inst_sourceBoundScalar3Space
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundScalar3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
end Inst_sourceBoundScalar3Space
open scoped Inst_sourceBoundScalar3Space
namespace Inst_sourceBoundVector1Group
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundVector1Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
end Inst_sourceBoundVector1Group
open scoped Inst_sourceBoundVector1Group
namespace Inst_sourceBoundVector1Space
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundVector1Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
end Inst_sourceBoundVector1Space
open scoped Inst_sourceBoundVector1Space
namespace Inst_sourceBoundVector2Group
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundVector2Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
end Inst_sourceBoundVector2Group
open scoped Inst_sourceBoundVector2Group
namespace Inst_sourceBoundVector2Space
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundVector2Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
end Inst_sourceBoundVector2Space
open scoped Inst_sourceBoundVector2Space
namespace Inst_sourceBoundVector3Group
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundVector3Group : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
end Inst_sourceBoundVector3Group
open scoped Inst_sourceBoundVector3Group
namespace Inst_sourceBoundVector3Space
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundVector3Space : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
end Inst_sourceBoundVector3Space
open scoped Inst_sourceBoundVector3Space
namespace Inst_sourceBoundMatrixGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundMatrixGroup : NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
end Inst_sourceBoundMatrixGroup
open scoped Inst_sourceBoundMatrixGroup
namespace Inst_sourceBoundMatrixSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundMatrixSpace : NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
end Inst_sourceBoundMatrixSpace
open scoped Inst_sourceBoundMatrixSpace
namespace Inst_sourceBoundFirstGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundFirstGroup : NormedAddCommGroup (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
end Inst_sourceBoundFirstGroup
open scoped Inst_sourceBoundFirstGroup
namespace Inst_sourceBoundFirstSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundFirstSpace : NormedSpace ℝ (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
end Inst_sourceBoundFirstSpace
open scoped Inst_sourceBoundFirstSpace
namespace Inst_sourceBoundRestGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundRestGroup : NormedAddCommGroup (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
end Inst_sourceBoundRestGroup
open scoped Inst_sourceBoundRestGroup
namespace Inst_sourceBoundRestSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundRestSpace : NormedSpace ℝ (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
end Inst_sourceBoundRestSpace
open scoped Inst_sourceBoundRestSpace
namespace Inst_sourceBoundFullGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundFullGroup : NormedAddCommGroup (SecondFieldSourceJet I) := inferInstance
end Inst_sourceBoundFullGroup
open scoped Inst_sourceBoundFullGroup
namespace Inst_sourceBoundFullSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
scoped instance sourceBoundFullSpace : NormedSpace ℝ (SecondFieldSourceJet I) := inferInstance
end Inst_sourceBoundFullSpace
open scoped Inst_sourceBoundFullSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundScalar1Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundScalar2Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundScalar3Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundVector1Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundVector2Proper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundMatrixProper : ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) :=
  inferInstanceAs (ProperSpace ((EuclideanSpace ℝ I) →L[ℝ] (I → I → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundFirstProper : ProperSpace (FirstFieldJet I) := by
  unfold FirstFieldJet
  infer_instance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundRestProper : ProperSpace (SecondFieldRestJet I) := by
  unfold SecondFieldRestJet
  infer_instance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance sourceBoundFullProper : ProperSpace (SecondFieldSourceJet I) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def firstFieldJetHolder
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α)
    (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) : OAI.Analysis.Normed.Function.Holder.HolderMap X (FirstFieldJet I) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair A U1) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U2 T0)) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair T1 T2) F1)

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_firstFieldJetHolder_le (hα : 0 ≤ α) {R : ℝ}
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α)
    (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α) (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hA : ‖A‖ ≤ R) (hU1 : ‖U1‖ ≤ R) (hU2 : ‖U2‖ ≤ R) (hT0 : ‖T0‖ ≤ R)
    (hT1 : ‖T1‖ ≤ R) (hT2 : ‖T2‖ ≤ R) (hF1 : ‖F1‖ ≤ R) :
    ‖firstFieldJetHolder A U1 U2 T0 T1 T2 F1‖ ≤ R :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hA hU1) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hT0))
    (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hT1 hT2) hF1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def secondFieldJetHolder (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet I) α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (firstFieldJetHolder A U1 U2 T0 T1 T2 F1)
    (firstFieldJetHolder (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα DA S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U3 S0)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T1 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T3 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα F2 S0)))
    (OAI.Analysis.Normed.Function.Holder.HolderMap.pair (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U3 DA) (OAI.Analysis.Normed.Function.Holder.HolderMap.pair S0 (OAI.Analysis.Normed.Function.Holder.HolderMap.pair S1 S2)))

omit [DecidableEq I] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_secondFieldJetHolder_le (hα : 0 ≤ α) {R : ℝ} (hR : 1 ≤ R)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (hA : ‖A‖ ≤ R) (hDA : ‖DA‖ ≤ R) (hU1 : ‖U1‖ ≤ R) (hU2 : ‖U2‖ ≤ R)
    (hU3 : ‖U3‖ ≤ R) (hT0 : ‖T0‖ ≤ R) (hT1 : ‖T1‖ ≤ R) (hT2 : ‖T2‖ ≤ R)
    (hT3 : ‖T3‖ ≤ R) (hS0 : ‖S0‖ ≤ R) (hS1 : ‖S1‖ ≤ R) (hS2 : ‖S2‖ ≤ R)
    (hF1 : ‖F1‖ ≤ R) (hF2 : ‖F2‖ ≤ R) :
    ‖secondFieldJetHolder hα A DA U1 U2 U3 T0 T1 T2 T3 S0 S1 S2 F1 F2‖ ≤ 2 * R ^ 2 := by
  have hR0 : 0 ≤ R := le_trans (by norm_num) hR
  have hRR : R ≤ 2 * R ^ 2 := by nlinarith
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
  · apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα
    · exact (norm_firstFieldJetHolder_le hα A U1 U2 T0 T1 T2 F1
        hA hU1 hU2 hT0 hT1 hT2 hF1).trans hRR
    · have h1 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 DA S0 hDA hS0
      have h2 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 U2 S0 hU2 hS0
      have h3 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 U3 S0 hU3 hS0
      have h4 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T1 S0 hT1 hS0
      have h5 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T2 S0 hT2 hS0
      have h6 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 T3 S0 hT3 hS0
      have h7 := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le_of_norm_le hα hR0 F2 S0 hF2 hS0
      exact norm_firstFieldJetHolder_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα DA S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U2 S0)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα U3 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T1 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T2 S0) (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα T3 S0)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα F2 S0) h1 h2 h3 h4 h5 h6 h7
  · exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU3 hDA)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hS0 (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hS1 hS2))).trans hRR

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_secondFieldExpression_holder_bound (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet I) α, ‖J‖ ≤ R →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = secondFieldExpression (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := @OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound X (SecondFieldSourceJet I) ℝ
    _ Inst_sourceBoundFullGroup.sourceBoundFullGroup Inst_sourceBoundFullSpace.sourceBoundFullSpace sourceBoundFullProper _ _ α
    (secondFieldExpression (I := I)) (contDiff_secondFieldExpression (I := I) 1) hα R hR
  refine ⟨C * (1 + R), by positivity, ?_⟩
  intro J hJ
  obtain ⟨F, hF, hFn⟩ := hbound J hJ
  exact ⟨F, hF, hFn.trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1843

noncomputable section WrapFile1844
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {I X : Type} [Fintype I] [DecidableEq I] [MetricSpace X] {α : ℝ}
open scoped Inst_sourceBoundMatrixValueGroup Inst_sourceBoundMatrixValueSpace Inst_sourceBoundScalar1Group Inst_sourceBoundScalar1Space Inst_sourceBoundScalar2Group Inst_sourceBoundScalar2Space Inst_sourceBoundScalar3Group Inst_sourceBoundScalar3Space Inst_sourceBoundVector1Group Inst_sourceBoundVector1Space Inst_sourceBoundVector2Group Inst_sourceBoundVector2Space Inst_sourceBoundVector3Group Inst_sourceBoundVector3Space Inst_sourceBoundMatrixGroup Inst_sourceBoundMatrixSpace Inst_sourceBoundFirstGroup Inst_sourceBoundFirstSpace Inst_sourceBoundRestGroup Inst_sourceBoundRestSpace Inst_sourceBoundFullGroup Inst_sourceBoundFullSpace

omit [DecidableEq I] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem secondFieldJetHolder_actual (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix I I ℝ) α) (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] Matrix I I ℝ) α)
    (U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (EuclideanSpace ℝ I) α) (S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)) α)
    (F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] ℝ) α) (F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I) →L[ℝ] ℝ) α)
    (a : (EuclideanSpace ℝ I) → Matrix I I ℝ) (u f : (EuclideanSpace ℝ I) → ℝ) (T S : (EuclideanSpace ℝ I) → (EuclideanSpace ℝ I)) (x : X) (y : (EuclideanSpace ℝ I))
    (hA : OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = a y) (hDA : OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ a y)
    (hU1 : OAI.Analysis.Normed.Function.Holder.HolderMap.value U1 x = fderiv ℝ u y) (hU2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x = fderiv ℝ (fderiv ℝ u) y)
    (hU3 : OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y)
    (hT0 : OAI.Analysis.Normed.Function.Holder.HolderMap.value T0 x = T y) (hT1 : OAI.Analysis.Normed.Function.Holder.HolderMap.value T1 x = fderiv ℝ T y)
    (hT2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value T2 x = fderiv ℝ (fderiv ℝ T) y)
    (hT3 : OAI.Analysis.Normed.Function.Holder.HolderMap.value T3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ T)) y)
    (hS0 : OAI.Analysis.Normed.Function.Holder.HolderMap.value S0 x = S y) (hS1 : OAI.Analysis.Normed.Function.Holder.HolderMap.value S1 x = fderiv ℝ S y)
    (hS2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value S2 x = fderiv ℝ (fderiv ℝ S) y)
    (hF1 : OAI.Analysis.Normed.Function.Holder.HolderMap.value F1 x = fderiv ℝ f y) (hF2 : OAI.Analysis.Normed.Function.Holder.HolderMap.value F2 x = fderiv ℝ (fderiv ℝ f) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F := SecondFieldSourceJet I)
      (secondFieldJetHolder (I := I) (X := X) hα A DA U1 U2 U3 T0 T1 T2 T3 S0 S1 S2 F1 F2) x =
      secondFieldSourceJet a u f T S y := by
  have he : OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα DA S0) x = (fderiv ℝ a y) (S y) := by
    change (OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value S0 x) = _
    rw [hDA,hS0]
  simp only [secondFieldJetHolder, firstFieldJetHolder, OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair, OAI.Analysis.Normed.Function.Holder.HolderMap.value_action,
    he, hA, hDA, hU1, hU2, hU3, hT0, hT1, hT2, hT3, hS0, hS1, hS2, hF1, hF2,
    secondFieldSourceJet, firstFieldJet, firstFieldJetDifferential, secondFieldRestJet,
    ContinuousLinearMap.prod_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_moore_second_source_bound_of_jet {n : ℕ}
    (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u f : CoordinateSpace n 4 → ℝ)
        (T S : CoordinateSpace n 4 → CoordinateSpace n 4),
        ContDiff ℝ 3 u → ContDiff ℝ 2 f → ContDiff ℝ 3 T →
        ∀ (ι : X → CoordinateSpace n 4)
          (J : OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet (Fin n × Fin 4)) α), ‖J‖ ≤ R →
          (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = secondFieldSourceJet
            (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
              u f T S (ι x)) →
          ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
            (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing u f T S (ι x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_secondFieldExpression_holder_bound
    (I := Fin n × Fin 4) (X := X) hα hR
  refine ⟨C, hC, ?_⟩
  intro u f T S hu hf hT ι J hJ hval
  obtain ⟨F, hF, hFn⟩ := hbound J hJ
  refine ⟨F, ?_, hFn⟩
  intro x
  rw [hF x, hval x, ← mooreSecondFieldForcing_eq_expression u f T S hu hf hT]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1844

noncomputable section WrapFile1845
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ}
open scoped Inst_sourceBoundMatrixValueGroup Inst_sourceBoundMatrixValueSpace Inst_sourceBoundScalar1Group Inst_sourceBoundScalar1Space Inst_sourceBoundScalar2Group Inst_sourceBoundScalar2Space Inst_sourceBoundScalar3Group Inst_sourceBoundScalar3Space Inst_sourceBoundMatrixGroup Inst_sourceBoundMatrixSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientJetDerivativeGroup :
    NormedAddCommGroup ((((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedAddCommGroup ((((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance coefficientJetDerivativeSpace :
    NormedSpace ℝ ((((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) :=
  inferInstanceAs (NormedSpace ℝ ((((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) →L[ℝ] ((Fin n × Fin 4) → (Fin n × Fin 4) → ℝ)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreCoefficientJetMap (H : (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ))) : Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  mooreRealMatrix (secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots H)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreCoefficientJetMap (k : WithTop ℕ∞) :
    ContDiff ℝ k (mooreCoefficientJetMap (n := n)) :=
  (contDiff_mooreRealMatrix n k).comp (secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem mooreCoefficientJetMap_actual (u : (CoordinateSpace n 4) → ℝ) (x : (CoordinateSpace n 4)) :
    mooreCoefficientJetMap (fderiv ℝ (fderiv ℝ u) x) =
      mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreCoefficientDerivativeJetMap (q : (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) × (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ))) :
    (CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ :=
  (fderiv ℝ mooreCoefficientJetMap q.1).comp q.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreCoefficientDerivativeJetMap (k : WithTop ℕ∞) :
    ContDiff ℝ k (mooreCoefficientDerivativeJetMap (n := n)) := by
  have hd : ContDiff ℝ k (fderiv ℝ (mooreCoefficientJetMap (n := n))) :=
    (contDiff_mooreCoefficientJetMap ⊤).fderiv_right (by simp)
  exact (hd.comp contDiff_fst).clm_comp contDiff_snd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreCoefficientDerivativeJetMap_actual (u : (CoordinateSpace n 4) → ℝ) (hu : ContDiff ℝ 3 u) (x : (CoordinateSpace n 4)) :
    mooreCoefficientDerivativeJetMap
      (fderiv ℝ (fderiv ℝ u) x, fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) =
        fderiv ℝ (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) x := by
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  exact (((contDiff_mooreCoefficientJetMap (n := n) 1).differentiable one_ne_zero _).hasFDerivAt.comp x
    (hH.differentiable one_ne_zero x).hasFDerivAt).fderiv.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_mooreCoefficient_jet_holder_bound {X : Type*} [MetricSpace X]
    {α R : ℝ} (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) α) (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) α),
      ‖U2‖ ≤ R → ‖U3‖ ≤ R →
      ∃ (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = mooreCoefficientJetMap (OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x)) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = mooreCoefficientDerivativeJetMap (OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x)) ∧
        ‖A‖ ≤ C ∧ ‖DA‖ ≤ C := by
  obtain ⟨C1, hC1, h1⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound (X := X)
    (contDiff_mooreCoefficientJetMap (n := n) 1) hα hR
  obtain ⟨C2, hC2, h2⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound (X := X)
    (contDiff_mooreCoefficientDerivativeJetMap (n := n) 1) hα hR
  refine ⟨(C1 + C2) * (1 + R), by positivity, ?_⟩
  intro U2 U3 hU2 hU3
  obtain ⟨A, hA, hAn⟩ := h1 U2 hU2
  obtain ⟨DA, hDA, hDAn⟩ := h2 (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U2 U3) (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hU3)
  refine ⟨A, DA, hA, ?_, ?_, ?_⟩
  · intro x
    simpa only [OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair] using hDA x
  · exact hAn.trans (mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity))
  · apply hDAn.trans
    exact mul_le_mul (by linarith) (by linarith [OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU2 hU3])
      (by positivity) (by positivity)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1845

noncomputable section WrapFile1846
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
open scoped Inst_sourceBoundMatrixValueGroup Inst_sourceBoundMatrixValueSpace Inst_sourceBoundScalar1Group Inst_sourceBoundScalar1Space Inst_sourceBoundScalar2Group Inst_sourceBoundScalar2Space Inst_sourceBoundScalar3Group Inst_sourceBoundScalar3Space Inst_sourceBoundMatrixGroup Inst_sourceBoundMatrixSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_actual_mooreCoefficient_jet_holder_bound {R : ℝ}
    (hα : 0 ≤ α) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : (CoordinateSpace n 4) → ℝ), ContDiff ℝ 3 u → ∀ (ι : X → (CoordinateSpace n 4))
      (U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α)
      (U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) α),
      ‖U2‖ ≤ R → ‖U3‖ ≤ R →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U2 x = fderiv ℝ (fderiv ℝ u) (ι x)) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (ι x)) →
      ∃ (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
        (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (ι x))) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ
          (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (ι x)) ∧
        ‖A‖ ≤ C ∧ ‖DA‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := exists_mooreCoefficient_jet_holder_bound (n := n) (X := X) hα hR
  refine ⟨C,hC,?_⟩
  intro u hu ι U2 U3 hU2 hU3 eU2 eU3
  obtain ⟨A,DA,eA,eDA,nA,nDA⟩ := hbound U2 U3 hU2 hU3
  refine ⟨A,DA,?_,?_,nA,nDA⟩
  · intro x
    rw [eA x,eU2 x,mooreCoefficientJetMap_actual]
  · intro x
    rw [eDA x,eU2 x,eU3 x,mooreCoefficientDerivativeJetMap_actual u hu]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1846

noncomputable section WrapFile1847
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
open scoped Inst_sourceBoundMatrixValueGroup Inst_sourceBoundMatrixValueSpace Inst_sourceBoundScalar1Group Inst_sourceBoundScalar1Space Inst_sourceBoundScalar2Group Inst_sourceBoundScalar2Space Inst_sourceBoundScalar3Group Inst_sourceBoundScalar3Space Inst_sourceBoundVector1Group Inst_sourceBoundVector1Space Inst_sourceBoundVector2Group Inst_sourceBoundVector2Space Inst_sourceBoundVector3Group Inst_sourceBoundVector3Space Inst_sourceBoundMatrixGroup Inst_sourceBoundMatrixSpace Inst_sourceBoundFirstGroup Inst_sourceBoundFirstSpace Inst_sourceBoundRestGroup Inst_sourceBoundRestSpace Inst_sourceBoundFullGroup Inst_sourceBoundFullSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure SecondSourceData (n : ℕ) (X : Type) [MetricSpace X] (α : ℝ) where
  U1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] ℝ) α
  U2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α
  U3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α
  T0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4) α
  T1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  T2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  T3 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  S0 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4) α
  S1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  S2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4) α
  F1 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] ℝ) α
  F2 : OAI.Analysis.Normed.Function.Holder.HolderMap X (CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ) α

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SecondSourceData.Bounded (a : SecondSourceData n X α) (R : ℝ) : Prop :=
  ‖a.U1‖ ≤ R ∧ ‖a.U2‖ ≤ R ∧ ‖a.U3‖ ≤ R ∧
  ‖a.T0‖ ≤ R ∧ ‖a.T1‖ ≤ R ∧ ‖a.T2‖ ≤ R ∧ ‖a.T3‖ ≤ R ∧
  ‖a.S0‖ ≤ R ∧ ‖a.S1‖ ≤ R ∧ ‖a.S2‖ ≤ R ∧ ‖a.F1‖ ≤ R ∧ ‖a.F2‖ ≤ R

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SecondSourceData.Realizes (a : SecondSourceData n X α)
    (u f : (CoordinateSpace n 4) → ℝ) (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (ι : X → (CoordinateSpace n 4)) : Prop :=
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U1 x = fderiv ℝ u (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U2 x = fderiv ℝ (fderiv ℝ u) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.U3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T0 x = T (ι x)) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T1 x = fderiv ℝ T (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T2 x = fderiv ℝ (fderiv ℝ T) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.T3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ T)) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S0 x = S (ι x)) ∧ (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S1 x = fderiv ℝ S (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.S2 x = fderiv ℝ (fderiv ℝ S) (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.F1 x = fderiv ℝ f (ι x)) ∧
  (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value a.F2 x = fderiv ℝ (fderiv ℝ f) (ι x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SecondSourceData.Bounded.mono {a : SecondSourceData n X α} {R Q : ℝ}
    (h : a.Bounded R) (hRQ : R ≤ Q) : a.Bounded Q := by
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact ⟨h1.trans hRQ,h2.trans hRQ,h3.trans hRQ,h4.trans hRQ,h5.trans hRQ,h6.trans hRQ,
    h7.trans hRQ,h8.trans hRQ,h9.trans hRQ,h10.trans hRQ,h11.trans hRQ,h12.trans hRQ⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def SecondSourceData.jet (a : SecondSourceData n X α) (hα : 0 ≤ α)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X (SecondFieldSourceJet (Fin n × Fin 4)) α :=
  secondFieldJetHolder hα A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3 a.S0 a.S1 a.S2 a.F1 a.F2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SecondSourceData.norm_jet_le (a : SecondSourceData n X α) (hα : 0 ≤ α)
    {Q : ℝ} (hQ : 1 ≤ Q) (ha : a.Bounded Q)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (hA : ‖A‖ ≤ Q) (hDA : ‖DA‖ ≤ Q) : ‖a.jet hα A DA‖ ≤ 2*Q^2 := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact norm_secondFieldJetHolder_le hα hQ A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3
    a.S0 a.S1 a.S2 a.F1 a.F2 hA hDA h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SecondSourceData.jet_actual (a : SecondSourceData n X α) (hα : 0 ≤ α)
    (u f : (CoordinateSpace n 4) → ℝ) (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (ι : X → (CoordinateSpace n 4)) (ha : a.Realizes u f T S ι)
    (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (DA : OAI.Analysis.Normed.Function.Holder.HolderMap X ((CoordinateSpace n 4) →L[ℝ] Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ) α)
    (eA : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x = mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (ι x)))
    (eDA : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DA x = fderiv ℝ
      (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) (ι x)) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (F := SecondFieldSourceJet (Fin n × Fin 4)) (a.jet hα A DA) x = secondFieldSourceJet
      (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) u f T S (ι x) := by
  rcases ha with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  exact secondFieldJetHolder_actual hα A DA a.U1 a.U2 a.U3 a.T0 a.T1 a.T2 a.T3
    a.S0 a.S1 a.S2 a.F1 a.F2 _ u f T S x (ι x)
    (eA x) (eDA x) (h1 x) (h2 x) (h3 x) (h4 x) (h5 x) (h6 x) (h7 x)
    (h8 x) (h9 x) (h10 x) (h11 x) (h12 x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_moore_second_source_bound (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u f : (CoordinateSpace n 4) → ℝ) (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)),
      ContDiff ℝ 3 u → ContDiff ℝ 2 f → ContDiff ℝ 3 T → ∀ (ι : X → (CoordinateSpace n 4))
      (a : SecondSourceData n X α), a.Bounded R → a.Realizes u f T S ι →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing u f T S (ι x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨B,hB,hcoef⟩ := exists_actual_mooreCoefficient_jet_holder_bound (n := n) (X := X) hα hR
  let Q := 1 + R + B
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  have hRQ : R ≤ Q := by dsimp [Q]; linarith
  have hBQ : B ≤ Q := by dsimp [Q]; linarith
  obtain ⟨C,hC,hsource⟩ := exists_moore_second_source_bound_of_jet (n := n) (X := X)
    hα (show 0 ≤ 2 * Q^2 by positivity)
  refine ⟨C,hC,?_⟩
  intro u f T S hu hf hT ι a ha ea
  obtain ⟨A,DA,eA,eDA,hA,hDA⟩ :=
    hcoef u hu ι a.U2 a.U3 ha.2.1 ha.2.2.1 ea.2.1 ea.2.2.1
  exact hsource u f T S hu hf hT ι (a.jet hα A DA)
    (a.norm_jet_le hα hQ (ha.mono hRQ) A DA (hA.trans hBQ) (hDA.trans hBQ))
    (a.jet_actual hα u f T S ι ea A DA eA eDA)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1847

noncomputable section WrapFile0797
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open scoped Matrix Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem timeComponent_le_two_norm {d : ℕ}
    (A : Matrix (OAI.Analysis.Calculus.Current.Index d) (OAI.Analysis.Calculus.Current.Index d) (Quaternion ℝ)) : OAI.Analysis.Calculus.Current.timeComponent A ≤ 2 * ‖A‖ := by
  have hre (q : Quaternion ℝ) : |q.re| ≤ ‖q‖ := by
    have he := Quaternion.normSq_eq_norm_mul_self q
    rw [Quaternion.normSq_def'] at he
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK, norm_nonneg q]
  have he (i j : OAI.Analysis.Calculus.Current.Index d) : |(A i j).re| ≤ ‖A‖ :=
    (hre _).trans ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i))
  have h00 := abs_le.mp (he none none)
  have h01 := abs_le.mp (he none (some none))
  have h10 := abs_le.mp (he (some none) none)
  have h11 := abs_le.mp (he (some none) (some none))
  simp only [OAI.Analysis.Calculus.Current.timeComponent, Quaternion.re_add, Quaternion.re_sub]
  linarith [h00.2, h01.1, h10.1, h11.2]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_packet_density_crude_bound (d : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) {ι : Type} [Fintype ι]
      (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ)
      (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3),
      0 < h → h ≤ 1 → h ≤ a → a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (d + 1) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      spatialDefiningFunction d a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z x) 0 0).re ≤
        D / h ^ (5 * (d + 1)) := by
  obtain ⟨D, hD, hb⟩ := latticeRegularizedCurrent_crude_bound d N K C hN hK hC0
  refine ⟨2 * D, by positivity, ?_⟩
  intro R ι _ h a κ cR cI v z x hh hh1 hha ht hκ hcount hfreq hC hv hr
  let q := physicalToNullCurrentPoint d (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z x)
  have ha : 0 < a := hh.trans_le hha
  have hr' : OAI.Analysis.Calculus.Current.fiberDefining (1 / 10) a q.2 ≤ 0 := by
    dsimp only [q]
    rw [physicalToNullCurrentPoint_fiber_imaginary]
    exact hr
  have hay : a ≤ ‖q.2 none‖ := by
    dsimp only [q]
    rw [physicalToNullCurrentPoint_fiber_imaginary]
    exact (OAI.Analysis.Calculus.Current.fiber_collar_height_bounds a _ ha
      (by simpa only [OAI.Analysis.Calculus.Current.imaginaryTime_physicalEmbedding] using ht) (hr.trans (by norm_num))).1
  rw [physicalLatticeCurrent_time_entry]
  have hu := (timeComponent_le_two_norm _).trans
    (mul_le_mul_of_nonneg_left (hb R h a κ cR cI v q.1 q.2 hh hh1 hha hay
      hκ hcount hfreq hC hv hr') (by norm_num : (0 : ℝ) ≤ 2))
  convert hu using 1 ; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_crude_absorption_scale (p q : ℕ) (hpq : p + 1 ≤ q) {D : ℝ} (hD : 0 ≤ D) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      D / h ^ p ≤ 1 / h ^ q := by
  let h₀ := min 1 (1 / (D + 1))
  have hden : 0 < D + 1 := by positivity
  refine ⟨h₀, lt_min zero_lt_one (one_div_pos.mpr hden), min_le_left _ _, ?_⟩
  intro h hh hsmall
  have hh1 : h ≤ 1 := hsmall.trans (min_le_left _ _)
  have hdh : D * h ≤ 1 := by
    have hs := (le_div_iff₀ hden).mp (hsmall.trans (min_le_right _ _))
    nlinarith
  have hp : h ^ q ≤ h ^ p * h := by
    simpa only [pow_succ] using pow_le_pow_of_le_one hh.le hh1 hpq
  apply (div_le_div_iff₀ (pow_pos hh p) (pow_pos hh q)).mpr
  calc
    D * h ^ q ≤ D * (h ^ p * h) := mul_le_mul_of_nonneg_left hp hD
    _ = (D * h) * h ^ p := by ring
    _ ≤ 1 * h ^ p := mul_le_mul_of_nonneg_right hdh (pow_nonneg hh.le _)

end OAI.Analysis.PDE.Concentration
end
end WrapFile0797

noncomputable section WrapFile0798
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def largeBackground (d : ℕ) (h : ℝ) : ℝ := (h ^ (30 * (d + 1)))⁻¹

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem largeBackground_pos (d : ℕ) {h : ℝ} (hh : 0 < h) : 0 < largeBackground d h :=
  inv_pos.mpr (pow_pos hh _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_density_le_largeBackground (n : ℕ) (N K C : ℝ)
    (hN : 0 ≤ N) (hK : 0 ≤ K) (hC0 : 0 ≤ C) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ 1 ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace (n + 1) ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace (n + 1)) {ι : Type} [Fintype ι]
      (h a : ℝ) (κ cR cI : ι → ℝ) (v : ι → Fin (n + 1) → ℝ)
      (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 2) 3),
      0 < h → h ≤ h₀ → h ≤ a → a ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      (∀ j, 0 < κ j) → (Fintype.card ι : ℝ) ≤ N / h ^ (n + 2) →
      (∀ j, κ j ≤ K / h) → (∀ j, ‖(⟨cR j, cI j⟩ : ℂ)‖ ≤ C) →
      (∀ j, (∑ i, |v j i| ^ 2) ≤ 1 / 1600) →
      spatialDefiningFunction (n + 1) a (OAI.Analysis.PDE.Green.energyComplexTime z) x ≤ 0 →
      (physicalLatticeCurrent R h a κ cR cI v (OAI.Analysis.PDE.Green.fiberEmbedding (n + 2) 3 z x) 0 0).re ≤
        largeBackground (n + 1) h ^ (n + 1) := by
  obtain ⟨D, hD, hb⟩ := physical_packet_density_crude_bound (n + 1) N K C hN hK hC0
  have hpq : 5 * (n + 2) + 1 ≤ 30 * (n + 2) * (n + 1) := by nlinarith
  obtain ⟨h₀, hh₀, hh₀1, habs⟩ :=
    exists_crude_absorption_scale (5 * (n + 2)) (30 * (n + 2) * (n + 1)) hpq hD.le
  refine ⟨h₀, hh₀, hh₀1, ?_⟩
  intro R ι _ h a κ cR cI v z x hh hsmall hha ht hκ hcount hfreq hC hv hr
  have hbound := (hb R h a κ cR cI v z x hh (hsmall.trans hh₀1) hha ht
    hκ hcount hfreq hC hv hr).trans (habs h hh hsmall)
  simpa only [largeBackground, inv_pow, ← pow_mul, one_div, Nat.add_assoc] using hbound

end OAI.Analysis.PDE.Concentration
end
end WrapFile0798

noncomputable section WrapFile1852
noncomputable section
open Set Module Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticePeriodic.fieldDerivative {e : E ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u : E → ℝ} {T : E → E} (hu : LatticePeriodic e b u) (hT : LatticePeriodic e b T) :
    LatticePeriodic e b (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) := by
  intro x l
  unfold OAI.Analysis.PDE.Elliptic.fieldDerivative
  have hfd := hu.fderiv x l
  unfold r_fderiv at hfd
  rw [hfd, hT x l]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fieldDerivative_zero_on_level [CompleteSpace E]
    {r u : E → ℝ} {T : E → E} (hr : ContDiff ℝ 1 r) (hu : Differentiable ℝ u)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (hT : ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0)
    {x : E} (hx : r x = 0) : OAI.Analysis.PDE.Elliptic.fieldDerivative u T x = 0 := by
  apply level_set_derivative_zero (hr.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero)
    (hreg x hx) (hu x).hasFDerivAt
  · filter_upwards [] with y hy
    exact hzero y (hy.trans hx)
  · exact hT x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem twice_fieldDerivative_zero_on_level [CompleteSpace E]
    {r u : E → ℝ} {T S : E → E} (hr : ContDiff ℝ 1 r) (hu : ContDiff ℝ 2 u)
    (hTc : ContDiff ℝ 1 T) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hzero : ∀ x, r x = 0 → u x = 0)
    (hT : ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0)
    (hS : ∀ x, r x = 0 → fderiv ℝ r x (S x) = 0)
    {x : E} (hx : r x = 0) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S x = 0 := by
  apply fieldDerivative_zero_on_level hr
    ((OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hTc (by norm_num)).differentiable one_ne_zero) hreg
    (fun y hy => fieldDerivative_zero_on_level hr (hu.differentiable (by norm_num))
      hreg hzero hT hy) hS hx

section Indexed
variable {I : Type*} [Fintype I] [DecidableEq I]
  {e : EuclideanSpace ℝ I ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_indexedNondivergence {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} (hA : LatticePeriodic e b A) (hu : LatticePeriodic e b u) :
    LatticePeriodic e b (indexedNondivergenceOperator A u) := by
  intro x l
  have hu2 := hu.fderiv.fderiv x l
  unfold r_fderiv at hu2
  simp only [indexedNondivergenceOperator, hA x l, hu2]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_indexedFieldCorrection {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} {T : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hA : LatticePeriodic e b A) (hu : LatticePeriodic e b u) (hT : LatticePeriodic e b T) :
    LatticePeriodic e b (indexedFieldCorrection A u T) := by
  intro x l
  have hu1 := hu.fderiv x l
  have hu2 := hu.fderiv.fderiv x l
  have hT1 := hT.fderiv x l
  have hT2 := hT.fderiv.fderiv x l
  unfold r_fderiv at hu1 hu2 hT1 hT2
  simp only [indexedFieldCorrection, hA x l, hu1, hu2, hT1, hT2]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_indexedFieldCommutator {A : EuclideanSpace ℝ I → Matrix I I ℝ}
    {u : EuclideanSpace ℝ I → ℝ} {T : EuclideanSpace ℝ I → EuclideanSpace ℝ I}
    (hA : LatticePeriodic e b A) (hu : LatticePeriodic e b u) (hT : LatticePeriodic e b T) :
    LatticePeriodic e b (indexedFieldCommutator A u T) := by
  have hd : LatticePeriodic e b (fun y i j => OAI.Analysis.PDE.Elliptic.fieldDerivative (fun z => A z i j) T y) := by
    intro x l
    funext i j
    exact ((hA.comp (fun a => a i j)).fieldDerivative hT) x l
  intro x l
  unfold indexedFieldCommutator
  rw [periodic_indexedFieldCorrection hA hu hT x l, periodic_indexedNondivergence hd hu x l]

end Indexed

section Moore
variable {n : ℕ} {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_mooreSecondFieldForcing {u f : CoordinateSpace n 4 → ℝ}
    {T S : CoordinateSpace n 4 → CoordinateSpace n 4}
    (hu : LatticePeriodic e b u) (hf : LatticePeriodic e b f)
    (hT : LatticePeriodic e b T) (hS : LatticePeriodic e b S) :
    LatticePeriodic e b (mooreSecondFieldForcing u f T S) := by
  have hA := (hu.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp mooreRealMatrix
  have hfirst : LatticePeriodic e b (mooreFirstFieldForcing u f T) :=
    (hf.fieldDerivative hT).add (periodic_indexedFieldCorrection hA hu hT)
  exact (hfirst.fieldDerivative hS).add
    (periodic_indexedFieldCommutator hA (hu.fieldDerivative hT) hS)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_second_field_forcing
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u f : CoordinateSpace n 4 → ℝ) (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S)
    (hup : LatticePeriodic e b u) (hfp : LatticePeriodic e b f)
    (hTp : LatticePeriodic e b T) (hSp : LatticePeriodic e b S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ℝ α,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreSecondFieldForcing u f T S x :=
  exists_periodic_holder_field e b hK hr hrp hbounded _
    (contDiff_mooreSecondFieldForcing u f T S hu hf hT hS)
    (periodic_mooreSecondFieldForcing hup hfp hTp hSp) hα hα1

end Moore
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1852

noncomputable section WrapFile1854
noncomputable section
open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBackgroundFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBackgroundFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBackgroundSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthBackgroundSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem indexedNondivergence_sub {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u v : EuclideanSpace ℝ I → ℝ)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : EuclideanSpace ℝ I) :
    indexedNondivergenceOperator A (fun y => u y - v y) x =
      indexedNondivergenceOperator A u x - indexedNondivergenceOperator A v x := by
  unfold indexedNondivergenceOperator
  rw [OAI.Analysis.PDE.Schauder.second_fderiv_sub u v hu hv x]
  simp only [sub_apply, mul_sub, Finset.sum_sub_distrib]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_indexedNondivergence {I : Type*} [Fintype I] [DecidableEq I]
    (A : EuclideanSpace ℝ I → Matrix I I ℝ) (u : EuclideanSpace ℝ I → ℝ)
    (hA : ContDiff ℝ 1 A) (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 1 (indexedNondivergenceOperator A u) := by
  have hH : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp hA i) j).mul
    ((hH.clm_apply contDiff_const).clm_apply contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreSecondBackgroundForcing {n : ℕ} (u B f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4) (x : CoordinateSpace n 4) : ℝ :=
  mooreSecondFieldForcing u f T S x -
    indexedNondivergenceOperator (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) S) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_second_background_equation {n : ℕ} (u B f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 4 B)
    (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S) (hf : ContDiff ℝ 1 f)
    (x : CoordinateSpace n 4)
    (heq : (fun y => OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) =ᶠ[𝓝 x] f) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u)
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative (fun y => u y - B y) T) S) x =
        mooreSecondBackgroundForcing u B f T S x := by
  have huT : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hu hT (by norm_num)
  have hBT : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hB hT (by norm_num)
  have huTS : ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative huT hS (by norm_num)
  have hBTS : ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) S) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hBT hS (by norm_num)
  rw [OAI.Analysis.PDE.Elliptic.fieldDerivative_sub (hu.differentiable (by norm_num)) (hB.differentiable (by norm_num)),
    OAI.Analysis.PDE.Elliptic.fieldDerivative_sub (huT.differentiable (by norm_num)) (hBT.differentiable (by norm_num)),
    ← mooreRealMatrix_linearization_at _ (huTS.sub hBTS).contDiffAt,
    indexedNondivergence_sub _ _ _ huTS hBTS x,
    moore_second_field_equation u f T S hu hT hS hf x heq]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreSecondBackgroundForcing {n : ℕ} (u B f : CoordinateSpace n 4 → ℝ)
    (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 5 B) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S) :
    ContDiff ℝ 1 (mooreSecondBackgroundForcing u B f T S) := by
  have hBT : ContDiff ℝ 4 (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) := OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hB hT (by norm_num)
  have hBTS : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative B T) S) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hBT hS (by norm_num)
  exact (contDiff_mooreSecondFieldForcing u f T S hu hf hT hS).sub
    (contDiff_indexedNondivergence _ _ ((contDiff_mooreRealMatrix _ 1).comp
      (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots (hu.of_le (by norm_num)))) hBTS)

variable {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_mooreSecondBackgroundForcing {n : ℕ}
    {e : CoordinateSpace n 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
    {u B f : CoordinateSpace n 4 → ℝ} {T S : CoordinateSpace n 4 → CoordinateSpace n 4}
    (hu : LatticePeriodic e b u) (hB : LatticePeriodic e b B) (hf : LatticePeriodic e b f)
    (hT : LatticePeriodic e b T) (hS : LatticePeriodic e b S) :
    LatticePeriodic e b (mooreSecondBackgroundForcing u B f T S) := by
  intro x l
  unfold mooreSecondBackgroundForcing
  rw [periodic_mooreSecondFieldForcing hu hf hT hS x l,
    periodic_indexedNondivergence ((hu.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots).comp mooreRealMatrix)
      ((hB.fieldDerivative hT).fieldDerivative hS) x l]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_second_background_forcing {n : ℕ}
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K) {r : CoordinateSpace n 4 → ℝ}
    (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u B f : CoordinateSpace n 4 → ℝ) (T S : CoordinateSpace n 4 → CoordinateSpace n 4)
    (hu : ContDiff ℝ 4 u) (hB : ContDiff ℝ 5 B) (hf : ContDiff ℝ 3 f)
    (hT : ContDiff ℝ 4 T) (hS : ContDiff ℝ 3 S)
    (hup : LatticePeriodic e b u) (hBp : LatticePeriodic e b B) (hfp : LatticePeriodic e b f)
    (hTp : LatticePeriodic e b T) (hSp : LatticePeriodic e b S)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ F : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e b,
      ∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value F.val x = mooreSecondBackgroundForcing u B f T S x := by
  have hp := periodic_mooreSecondBackgroundForcing hup hBp hfp hTp hSp
  obtain ⟨F, hF⟩ := exists_periodic_holder_field e b hK hr hrp hbounded _
    (contDiff_mooreSecondBackgroundForcing u B f T S hu hB hf hT hS) hp hα hα1
  refine ⟨⟨F, ?_⟩, hF⟩
  exact latticePeriodic_restriction_zeroExtension e b (hrp.comp (fun t => t ≤ 0))
    _ hp (OAI.Analysis.Normed.Function.Holder.HolderMap.value F) hF

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1854

noncomputable section WrapFile1855
noncomputable section
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.Normed.Function.Holder OAI.Analysis.Normed.Function.Holder.HolderMap

variable {n : ℕ} {X : Type} [MetricSpace X] {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bgFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bgFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bgSecondGroup : NormedAddCommGroup (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance bgSecondSpace : NormedSpace ℝ (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreTraceJetExpression (p : (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) × (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ))) : ℝ :=
  ∑ i : Fin n × Fin 4, ∑ j : Fin n × Fin 4,
    mooreCoefficientJetMap p.1 i j * p.2 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreTraceJetExpression (k : WithTop ℕ∞) :
    ContDiff ℝ k (mooreTraceJetExpression (n := n)) := by
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact (contDiff_pi.mp (contDiff_pi.mp
    ((contDiff_mooreCoefficientJetMap k).comp contDiff_fst) i) j).mul
    ((contDiff_snd.clm_apply contDiff_const).clm_apply contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_moore_trace_holder_bound (hα : 0 ≤ α) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U W : OAI.Analysis.Normed.Function.Holder.HolderMap X (((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) α, ‖U‖ ≤ R → ‖W‖ ≤ R →
      ∃ F : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α,
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = mooreTraceJetExpression (OAI.Analysis.Normed.Function.Holder.HolderMap.value U x,OAI.Analysis.Normed.Function.Holder.HolderMap.value W x)) ∧ ‖F‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound (X := X)
    (contDiff_mooreTraceJetExpression (n := n) 1) hα hR
  refine ⟨C*(1+R),by positivity,?_⟩
  intro U W hU hW
  have hn := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_pair_le_of_le hα hU hW
  obtain ⟨F,hF,hFn⟩ := hbound (OAI.Analysis.Normed.Function.Holder.HolderMap.pair U W) hn
  refine ⟨F,?_,hFn.trans (mul_le_mul_of_nonneg_left (by linarith) hC)⟩
  intro x
  simpa only [OAI.Analysis.Normed.Function.Holder.HolderMap.value_pair] using hF x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreTraceJetExpression_actual (u w : (CoordinateSpace n 4) → ℝ) (x : (CoordinateSpace n 4)) :
    mooreTraceJetExpression (fderiv ℝ (fderiv ℝ u) x,fderiv ℝ (fderiv ℝ w) x) =
      indexedNondivergenceOperator
        (fun y => mooreRealMatrix (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)) w x := rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1855

noncomputable section WrapFile1859
noncomputable section
open Set Module Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolution.second_tangent_classical_equation
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x=0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T S : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 3 T) (hS : ContDiff ℝ 2 S)
    (hTp : LatticePeriodic e lat T) (hSp : LatticePeriodic e lat S)
    (hTtan : ∀ x, r x=0 → fderiv ℝ r x (T x)=0)
    (hStan : ∀ x, r x=0 → fderiv ℝ r x (S x)=0) :
    ContDiff ℝ 2 (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) ∧
      LatticePeriodic e lat (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) ∧
      (∀ x, r x=0 → OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S x=0) ∧
      (∀ x, r x<0 →
        mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y))
          (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) S) x =
        mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀
          (densityPath F₀ F₁ s.t) T S x) := by
  refine ⟨OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative (OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative s.smooth hT (by norm_num))
      hS (by norm_num), (s.periodic.fieldDerivative hTp).fieldDerivative hSp, ?_, ?_⟩
  · intro x hx
    exact twice_fieldDerivative_zero_on_level hr (s.smooth.of_le (by norm_num))
      (hT.of_le (by norm_num)) hreg s.zero hTtan hStan hx
  · intro x hx
    have he := moore_second_background_equation (fun y => B₀ y+s.u y) B₀
      (densityPath F₀ F₁ s.t) T S (hB₀.add s.smooth) hB₀ hT hS
      ((contDiff_densityPath hF₀ hF₁ s.t).of_le (by norm_num)) x
      (show ∀ᶠ y in 𝓝 x,
        OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y) =
          densityPath F₀ F₁ s.t y from by
        filter_upwards [(isOpen_lt hr.continuous (continuous_const : Continuous fun _ => (0 : ℝ))).mem_nhds
          (show _ ∈ {z | r z < 0} from hx)] with y hy
        exact s.equation y hy)
    have hsub : (fun y => B₀ y+s.u y-B₀ y) = s.u := by funext y; ring
    simpa only [hsub] using he

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1859

noncomputable section WrapFile1874
noncomputable section
open Set Filter Module
open scoped Topology ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Nonlinear OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Schauder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedEquationContinuityFirstGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedEquationContinuityFirstSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedEquationContinuitySecondGroup : NormedAddCommGroup ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedEquationContinuitySecondSpace : NormedSpace ℝ ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedEquationContinuityMatrixGroup :
    NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedEquationContinuityMatrixSpace :
    NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem continuous_moore_linearization_of_C2
    (A : (CoordinateSpace n 4) → Matrix (Fin n) (Fin n) (Quaternion ℝ)) (hA : Continuous A)
    (q : (CoordinateSpace n 4) → ℝ) (hq : ContDiff ℝ 2 q) : Continuous (mooreLinearization A q) := by
  have hHq : Continuous (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots q) :=
    continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots hq
  have hc := (OAI.OLinearAlgebra.Moore.continuous_mooreDifferential n).comp (hA.prodMk hHq)
  change Continuous (fun x => OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots q x))
  exact hc

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem SmoothPathSolution.second_field_equation_interior
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : Continuous r) (hB₀ : ContDiff ℝ 4 B₀)
    (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (T W : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 3 T) (hW : ContDiff ℝ 2 W)
    {x : (CoordinateSpace n 4)} (hx : r x < 0) :
    mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y))
      (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) W) x =
    mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀
      (densityPath F₀ F₁ s.t) T W x := by
  have hsource := moore_second_background_equation (fun y => B₀ y+s.u y) B₀
    (densityPath F₀ F₁ s.t) T W (hB₀.add s.smooth) hB₀ hT hW
    ((contDiff_densityPath hF₀ hF₁ s.t).of_le (by norm_num)) x (by
      filter_upwards [(isOpen_lt hr (continuous_const : Continuous fun _ => (0 : ℝ))).mem_nhds
        (show _ ∈ {z | r z < 0} from hx)] with y hy
      exact s.equation y hy)
  have hsub : (fun y => B₀ y+s.u y-B₀ y) = s.u := by funext y; ring
  rw [hsub] at hsource
  exact hsource

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem SmoothPathSolution.second_field_equation_on_closed_sublevel
    {e : (CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P} {r B₀ F₀ F₁ : (CoordinateSpace n 4) → ℝ}
    (s : SmoothPathSolution e lat r B₀ F₀ F₁)
    (hr : ContDiff ℝ 1 r) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hB₀ : ContDiff ℝ 5 B₀) (hF₀ : ContDiff ℝ 3 F₀) (hF₁ : ContDiff ℝ 3 F₁)
    (T W : (CoordinateSpace n 4) → (CoordinateSpace n 4)) (hT : ContDiff ℝ 4 T) (hW : ContDiff ℝ 3 W) :
    ∀ x, r x ≤ 0 →
      OAI.Analysis.PDE.Elliptic.ellipticTrace
        (fun y => detRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => B₀ z+s.u z) y))
        (OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) W) x =
      mooreSecondBackgroundForcing (fun y => B₀ y+s.u y) B₀
        (densityPath F₀ F₁ s.t) T W x := by
  let ψ := fun y => B₀ y+s.u y
  let q := OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) W
  have hψ : ContDiff ℝ 4 ψ := (hB₀.of_le (by norm_num)).add s.smooth
  have hq₁ : ContDiff ℝ 3 (OAI.Analysis.PDE.Elliptic.fieldDerivative s.u T) :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative s.smooth (hT.of_le (by norm_num)) (by norm_num)
  have hq : ContDiff ℝ 2 q :=
    OAI.Analysis.PDE.Elliptic.contDiff_fieldDerivative hq₁ (hW.of_le (by norm_num)) (by norm_num)
  have hleft : Continuous (mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) q) :=
    continuous_moore_linearization_of_C2 _
      (continuous_quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (hψ.of_le (by norm_num))) q hq
  have hright : Continuous (mooreSecondBackgroundForcing ψ B₀
      (densityPath F₀ F₁ s.t) T W) :=
    (contDiff_mooreSecondBackgroundForcing ψ B₀ _ T W hψ hB₀
      ((hF₀.const_smul (1-s.t)).add (hF₁.const_smul s.t)) hT hW).continuous
  have heq : ∀ x, r x ≤ 0 →
      mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ) q x =
        mooreSecondBackgroundForcing ψ B₀ (densityPath F₀ F₁ s.t) T W x := by
    apply equality_on_regular_sublevel_of_interior hr hreg hleft hright
    intro x hx
    exact s.second_field_equation_interior hr.continuous (hB₀.of_le (by norm_num))
      (hF₀.of_le (by norm_num)) (hF₁.of_le (by norm_num)) T W
      (hT.of_le (by norm_num)) (hW.of_le (by norm_num))
      (neg_of_mem_interior_regular_sublevel hreg hx)
  intro x hx
  exact (detRealOperator_linearization _ hq x).trans (heq x hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1874

noncomputable section WrapFile0789
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Metric OAI.Analysis.Calculus.Current OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem packet_output_full_ball {d : ℕ} {K : Set (OAI.Analysis.Calculus.Current.SpatialSpace d)}
    (hK : IsCompact K) (hpos : ∀ η ∈ K, 0 < gaussianFrequencyK η)
    (hv : ∀ η ∈ K, ‖gaussianVelocity η‖ < 1) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C L₀ : ℝ, 0 < C ∧ 10000 ≤ L₀ ∧
      ∀ (R : OAI.Analysis.Calculus.Current.SpatialSpace d ≃L[ℝ] OAI.Analysis.Calculus.Current.SpatialSpace d) (h L : ℝ), 0 < h → L₀ ≤ L →
      ∀ {ι : Type} [Fintype ι] (κ cR cI : ι → ℝ) (v : ι → Fin d → ℝ),
      (∀ k, 0 < κ k) →
      (∀ k i, ∃ m : ℤ, inner ℝ (packetSpatialFrequency (κ k) (v k))
        (R (EuclideanSpace.single i 1)) = (m : ℝ) * (2 * Real.pi) / 100) →
      (∀ k, h • packetSpatialFrequency (κ k) (v k) ∈ K) →
      (∀ k, Real.sqrt L * ‖gaussianVelocity (h • packetSpatialFrequency (κ k) (v k))‖ ≤ A) →
      ∀ z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3, h * L ≤ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ →
      ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ≤ 4 * (h * L) →
      ∀ (y : OAI.Analysis.Calculus.Current.SpatialSpace d) (q : Option (Fin d) → ℂ),
      q ∈ physicalOutputPatch (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) (Real.sqrt L)⁻¹ →
      closedBall (spatialPacketEmbedding d y q) h ⊆
        {x | spatialDefiningFunction d (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) x < 0} ∧
      ∀ x ∈ closedBall (spatialPacketEmbedding d y q) h,
      ‖packetBaseWave κ cR cI v (physicalNullTime d (z (0, 0))) y‖ ^ 2 ≤
        C * h ^ (2 * d) * L ^ ((gaussianDerivativeOrder d : ℝ) + d) *
          (physicalLatticeCurrent R h (h * L) κ cR cI v
            (OAI.Analysis.PDE.Green.fiberEmbedding (d + 1) 3 z x) 0 0).re := by
  obtain ⟨C, hC, hb⟩ := packet_sector_density_recovery hK hpos hv A hA
  obtain ⟨L₀, hL₀, hgeom⟩ := output_full_ball_geometry d
  refine ⟨C, L₀, hC, hL₀, ?_⟩
  intro R h L hh hL ι _ κ cR cI v hκ hm hf hs z ht ht' y q hq
  obtain ⟨p, hp, rfl⟩ := hq
  have hg (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 1) 3)
      (hx : x ∈ closedBall (spatialPacketEmbedding d y
        (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) p)) h) :=
    hgeom h L (OAI.Analysis.PDE.Green.energyComplexTime z) hh hL ht ht' y p hp x
      (show ‖x - spatialPacketEmbedding d y (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) p)‖ ≤ h from
        by simpa only [mem_closedBall, dist_eq_norm] using hx)
  refine ⟨fun x hx => (hg x hx).1, ?_⟩
  intro x hx
  have hdist : ‖y - physicalSpatialRealVector d x‖ ≤ h := by
    rw [norm_sub_rev]
    have hd := physicalSpatialRealVector_distance d x
      (spatialPacketEmbedding d y (OAI.Analysis.Calculus.Current.physicalFiberInverse (h * L) (OAI.Analysis.PDE.Green.energyComplexTime z) p))
    rw [spatialPacketEmbedding_real] at hd
    exact hd.trans (by simpa only [mem_closedBall, dist_eq_norm] using hx)
  rw [physicalLatticeCurrent_output_density]
  apply hb R h L hh (hL₀.trans hL) κ cR cI v hκ hm hf hs
    (physicalNullTime d (z (0, 0))) (OAI.Analysis.PDE.Green.energyComplexTime z) ht ht'
    (OAI.Analysis.PDE.Green.physicalSpatialProjection d x) (hg x hx).1.le (hg x hx).2.2.1 (hg x hx).2.2.2
    y (physicalSpatialRealVector d x) hdist

end OAI.Analysis.PDE.Concentration
end
end WrapFile0789

noncomputable section WrapFile1900
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthGerm1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthGerm1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthGerm2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthGerm2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthGerm3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthGerm3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthGerm4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthGerm4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem HasFourthHolderBound.congr_germ {S : Set E} {α M : ℝ} {u v : E → ℝ}
    (h : HasFourthHolderBound S α u M) (heq : ∀ x ∈ S, u =ᶠ[𝓝 x] v) :
    HasFourthHolderBound S α v M := by
  obtain ⟨T,hT,hTn⟩ := h
  refine ⟨T,?_,hTn⟩
  intro x
  exact (hT x).trans (heq x x.property).fderiv.fderiv.fderiv.fderiv_eq

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1900
