import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part078
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part079
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part083
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part085

noncomputable section WrapFile1876
noncomputable section
open Set Module
open scoped Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPathCoefficient1Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPathCoefficient1Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPathCoefficient2Group : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPathCoefficient2Space : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPathCoefficientEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthPathCoefficientEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem InteriorThirdPathData.uniform_det_coefficient_half
    {e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V} {lat : Basis ι ℝ P}
    {r B₀ F₀ F₁ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}}
    (d : InteriorThirdPathData e lat r B₀ F₀ F₁ hΩK) :
    ∃ N > 0, ∀ s : OAI.Analysis.PDE.Dirichlet.SmoothPathSolution e lat r B₀ F₀ F₁,
      ∃ A : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (d.exponent/2),
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value A x =
          OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y => B₀ y+s.u y) x)) ∧ ‖A‖ ≤ N := by
  have hg : ContDiff ℝ 1 (fun H : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ =>
      OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots H)) :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_detRealOperator n 1).comp (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM (m := n) OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff
  have hα : 0 ≤ d.exponent/2 := (half_pos d.exponent_pos).le
  have hd : 0 ≤ d.normBound := d.normBound_pos.le
  have hR : 0 ≤ 2*d.normBound := by positivity
  obtain ⟨C,hC,hcomp⟩ := OAI.Analysis.Normed.Function.Holder.HolderMap.exists_compose_contDiff_bound
    (X := {x | r x ≤ 0}) hg hα hR
  refine ⟨C*(1+2*d.normBound)+1,by positivity,?_⟩
  intro s
  let J := OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf d.exponent_pos.le (d.jets s)
  let U := OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM J
  have hUn : ‖U‖ ≤ 2*d.normBound :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le J).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_lowerHalf_le_twice d.exponent_pos.le (d.jets s)).trans
        (mul_le_mul_of_nonneg_left (d.jet_norm s) (by norm_num)))
  obtain ⟨A,hA,hAn⟩ := hcomp U hUn
  refine ⟨A,?_,?_⟩
  · intro x
    rw [hA]
    change OAI.Analysis.PDE.Dirichlet.detRealOperator (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative J x)) = _
    rw [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf,d.jet_second]
    rfl
  · calc
      ‖A‖ ≤ C*(1+‖U‖) := hAn
      _ ≤ C*(1+2*d.normBound) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hUn) hC
      _ ≤ C*(1+2*d.normBound)+1 := by linarith

end OAI.Analysis.PDE.Schauder
end
end WrapFile1876

noncomputable section WrapFile1978
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialGradientRestriction (i : E →L[ℝ] W) :
    (W →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E W ℝ).flip i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialHessianRestriction (i : E →L[ℝ] W) :
    (W →L[ℝ] W →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ E W (E →L[ℝ] ℝ)).flip i).comp
    ((ContinuousLinearMap.compL ℝ W (W →L[ℝ] ℝ) (E →L[ℝ] ℝ))
      (spatialGradientRestriction i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem spatialGradientRestriction_apply (i : E →L[ℝ] W)
    (a : W →L[ℝ] ℝ) (v : E) : spatialGradientRestriction i a v = a (i v) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem spatialHessianRestriction_apply (i : E →L[ℝ] W)
    (A : W →L[ℝ] W →L[ℝ] ℝ) (v w : E) :
    spatialHessianRestriction i A v w = A (i v) (i w) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def parameterJetProjection (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W) :
    NonlinearJet W →L[ℝ] (Z × NonlinearJet E) :=
  let point : NonlinearJet W →L[ℝ] W :=
    (ContinuousLinearMap.fst ℝ W (W →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ))
  let gradient : NonlinearJet W →L[ℝ] (W →L[ℝ] ℝ) :=
    (ContinuousLinearMap.snd ℝ W (W →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.fst ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ))
  let hessian : NonlinearJet W →L[ℝ] (W →L[ℝ] W →L[ℝ] ℝ) :=
    ContinuousLinearMap.snd ℝ (W × (W →L[ℝ] ℝ)) (W →L[ℝ] W →L[ℝ] ℝ)
  (p.comp point).prod (((q.comp point).prod
    ((spatialGradientRestriction i).comp gradient)).prod
      ((spatialHessianRestriction i).comp hessian))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem parameterJetProjection_apply
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W) (j : NonlinearJet W) :
    parameterJetProjection p q i j =
      (p j.1.1, ((q j.1.1, spatialGradientRestriction i j.1.2),
        spatialHessianRestriction i j.2)) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterJetProjection_normal
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (ℓ : W →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (hk : ℓ.comp i = k) :
    parameterJetProjection p q i (0,ℓ.smulRight ℓ) = (0,(0,k.smulRight k)) := by
  have hg : spatialGradientRestriction i (0 : W →L[ℝ] ℝ) = 0 := map_zero _
  have hH : spatialHessianRestriction i (ℓ.smulRight ℓ) = k.smulRight k := by
    ext v w
    have hv : ℓ (i v) = k v := congrArg (fun L : E →L[ℝ] ℝ => L v) hk
    have hw : ℓ (i w) = k w := congrArg (fun L : E →L[ℝ] ℝ => L w) hk
    change ℓ (i v) * ℓ (i w) = k v * k w
    rw [hv,hw]
  simp only [parameterJetProjection_apply,Prod.fst_zero,Prod.snd_zero,map_zero,hg,hH]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def parameterResidual (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (F : Z × NonlinearJet E → ℝ) : NonlinearJet W → ℝ :=
  F ∘ parameterJetProjection p q i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_parameterResidual
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    {F : Z × NonlinearJet E → ℝ} {r : ℕ∞ω} (hF : ContDiff ℝ r F) :
    ContDiff ℝ r (parameterResidual p q i F) :=
  hF.comp (parameterJetProjection p q i).contDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterResidual_normal_symbol
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (F : Z × NonlinearJet E → ℝ) (j : NonlinearJet W)
    (ℓ : W →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (hk : ℓ.comp i = k)
    (hF : DifferentiableAt ℝ F (parameterJetProjection p q i j)) :
    fderiv ℝ (parameterResidual p q i F) j (0,ℓ.smulRight ℓ) =
      fderiv ℝ F (parameterJetProjection p q i j) (0,(0,k.smulRight k)) := by
  have hd := (hF.hasFDerivAt.comp j (parameterJetProjection p q i).hasFDerivAt).fderiv
  change fderiv ℝ (F ∘ parameterJetProjection p q i) j _ = _
  rw [hd,ContinuousLinearMap.comp_apply,parameterJetProjection_normal p q i ℓ k hk]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterResidual_product_normal_symbol
    (F : Z × NonlinearJet E → ℝ) (j : NonlinearJet (Z × E))
    (k : E →L[ℝ] ℝ)
    (hF : DifferentiableAt ℝ F
      (parameterJetProjection (ContinuousLinearMap.fst ℝ Z E)
        (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E) j)) :
    fderiv ℝ (parameterResidual (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E) F) j
      (0,(k.comp (ContinuousLinearMap.snd ℝ Z E)).smulRight
        (k.comp (ContinuousLinearMap.snd ℝ Z E))) =
    fderiv ℝ F (parameterJetProjection (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E) j)
      (0,(0,k.smulRight k)) := by
  apply parameterResidual_normal_symbol _ _ _ F j _ k _ hF
  ext v
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1978

noncomputable section WrapFile1979
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterJetProjection_product_twoJet
    {f : Z × E → ℝ} (hf : ContDiff ℝ 2 f) (z : Z) (x : E) :
    parameterJetProjection (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E)
      (nonlinearTwoJet f (z,x)) = (z,nonlinearTwoJet (fun y => f (z,y)) x) := by
  have hD : fderiv ℝ (fun y => f (z,y)) x =
      (fderiv ℝ f (z,x)).comp (ContinuousLinearMap.inr ℝ Z E) :=
    ((hf.differentiable (by norm_num) (z,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right z x)).fderiv
  have hH (v w : E) : fderiv ℝ (fderiv ℝ (fun y => f (z,y))) x v w =
      fderiv ℝ (fderiv ℝ f) (z,x) (0,v) (0,w) := by
    have h := second_fderiv_comp_between (fun a : Z × E => f ((z,0)+a))
      (hf.comp (contDiff_const.add contDiff_id)) (ContinuousLinearMap.inr ℝ Z E) x v w
    rw [second_fderiv_translation] at h
    simpa only [Function.comp_def,ContinuousLinearMap.inr_apply,
      Prod.mk_add_mk,zero_add,add_zero] using h
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Prod.ext
      · rfl
      · change spatialGradientRestriction (ContinuousLinearMap.inr ℝ Z E)
          (fderiv ℝ f (z,x)) = fderiv ℝ (fun y => f (z,y)) x
        exact hD.symm
    · ext v w
      exact (hH v w).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterResidual_product_twoJet
    (F : Z × NonlinearJet E → ℝ) {f : Z × E → ℝ}
    (hf : ContDiff ℝ 2 f) (z : Z) (x : E) :
    parameterResidual (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E) F
      (nonlinearTwoJet f (z,x)) = F (z,nonlinearTwoJet (fun y => f (z,y)) x) := by
  exact congrArg F (parameterJetProjection_product_twoJet hf z x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterResidual_normal_symbol_slice
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    (F : Z × NonlinearJet E → ℝ) (j : NonlinearJet W)
    (ℓ : W →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (hk : ℓ.comp i = k)
    (hF : DifferentiableAt ℝ F (parameterJetProjection p q i j)) :
    fderiv ℝ (parameterResidual p q i F) j (0,ℓ.smulRight ℓ) =
      fderiv ℝ (fun a => F ((parameterJetProjection p q i j).1,a))
        (parameterJetProjection p q i j).2 (0,k.smulRight k) := by
  have hd := (hF.hasFDerivAt.comp (parameterJetProjection p q i j).2
    (hasFDerivAt_prodMk_right (parameterJetProjection p q i j).1
      (parameterJetProjection p q i j).2)).fderiv
  rw [parameterResidual_normal_symbol p q i F j ℓ k hk hF]
  exact (congrArg (fun A : NonlinearJet E →L[ℝ] ℝ => A (0,k.smulRight k)) hd).symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1979

noncomputable section WrapFile1980
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Dirichlet

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reindexParameterProjection (e : W ≃L[ℝ] Z × E) : W →L[ℝ] Z :=
  (ContinuousLinearMap.fst ℝ Z E).comp e.toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reindexSpatialProjection (e : W ≃L[ℝ] Z × E) : W →L[ℝ] E :=
  (ContinuousLinearMap.snd ℝ Z E).comp e.toContinuousLinearMap

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reindexSpatialInclusion (e : W ≃L[ℝ] Z × E) : E →L[ℝ] W :=
  e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Z E)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem reindexParameterProjection_apply (e : W ≃L[ℝ] Z × E) (w : W) :
    reindexParameterProjection e w = (e w).1 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem reindexSpatialProjection_apply (e : W ≃L[ℝ] Z × E) (w : W) :
    reindexSpatialProjection e w = (e w).2 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem reindexSpatialInclusion_apply (e : W ≃L[ℝ] Z × E) (v : E) :
    e (reindexSpatialInclusion e v) = (0,v) := by
  exact e.apply_symm_apply (0,v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reindexSpatialProjection_comp_inclusion (e : W ≃L[ℝ] Z × E) :
    (reindexSpatialProjection e).comp (reindexSpatialInclusion e) =
      ContinuousLinearMap.id ℝ E := by
  ext v
  change (e (reindexSpatialInclusion e v)).2 = v
  rw [reindexSpatialInclusion_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reindexNormal_comp_inclusion (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) :
    (k.comp (reindexSpatialProjection e)).comp (reindexSpatialInclusion e) = k := by
  ext v
  change k ((e (reindexSpatialInclusion e v)).2) = k v
  rw [reindexSpatialInclusion_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterJetProjection_reindex_ambient
    (e : W ≃L[ℝ] Z × E) {f : Z × E → ℝ} (hf : ContDiff ℝ 2 f) (w : W) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet (fun y => f (e y)) w) =
    parameterJetProjection (ContinuousLinearMap.fst ℝ Z E)
      (ContinuousLinearMap.snd ℝ Z E) (ContinuousLinearMap.inr ℝ Z E)
      (nonlinearTwoJet f (e w)) := by
  have hD : fderiv ℝ (fun y => f (e y)) w =
      (fderiv ℝ f (e w)).comp e.toContinuousLinearMap :=
    ((hf.differentiable (by norm_num) (e w)).hasFDerivAt.comp w
      e.toContinuousLinearMap.hasFDerivAt).fderiv
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Prod.ext
      · rfl
      · ext v
        change fderiv ℝ (fun y => f (e y)) w (reindexSpatialInclusion e v) =
          fderiv ℝ f (e w) (0,v)
        rw [hD,ContinuousLinearMap.comp_apply]
        change fderiv ℝ f (e w) (e (reindexSpatialInclusion e v)) = _
        rw [reindexSpatialInclusion_apply]
    · ext v v'
      change fderiv ℝ (fderiv ℝ (fun y => f (e y))) w
        (reindexSpatialInclusion e v) (reindexSpatialInclusion e v') =
          fderiv ℝ (fderiv ℝ f) (e w) (0,v) (0,v')
      have h := second_fderiv_comp_between f hf e.toContinuousLinearMap w
        (reindexSpatialInclusion e v) (reindexSpatialInclusion e v')
      simpa only [Function.comp_def,ContinuousLinearEquiv.coe_coe,
        reindexSpatialInclusion_apply] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterJetProjection_reindex_twoJet
    (e : W ≃L[ℝ] Z × E) {f : Z × E → ℝ} (hf : ContDiff ℝ 2 f) (w : W) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet (fun y => f (e y)) w) =
        ((e w).1,nonlinearTwoJet (fun y => f ((e w).1,y)) (e w).2) := by
  rw [parameterJetProjection_reindex_ambient e hf]
  exact parameterJetProjection_product_twoJet hf (e w).1 (e w).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterResidual_reindex_twoJet
    (e : W ≃L[ℝ] Z × E) (F : Z × NonlinearJet E → ℝ)
    {f : Z × E → ℝ} (hf : ContDiff ℝ 2 f) (w : W) :
    parameterResidual (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) F (nonlinearTwoJet (fun y => f (e y)) w) =
        F ((e w).1,nonlinearTwoJet (fun y => f ((e w).1,y)) (e w).2) :=
  congrArg F (parameterJetProjection_reindex_twoJet e hf w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterResidual_reindex_normal_symbol
    (e : W ≃L[ℝ] Z × E) (F : Z × NonlinearJet E → ℝ)
    (j : NonlinearJet W) (k : E →L[ℝ] ℝ)
    (hF : DifferentiableAt ℝ F (parameterJetProjection (reindexParameterProjection e)
      (reindexSpatialProjection e) (reindexSpatialInclusion e) j)) :
    fderiv ℝ (parameterResidual (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) F) j
      (0,(k.comp (reindexSpatialProjection e)).smulRight
        (k.comp (reindexSpatialProjection e))) =
      fderiv ℝ (fun a => F ((reindexParameterProjection e) j.1.1,a))
        (parameterJetProjection (reindexParameterProjection e)
          (reindexSpatialProjection e) (reindexSpatialInclusion e) j).2
        (0,k.smulRight k) :=
  parameterResidual_normal_symbol_slice _ _ _ F j _ k
    (reindexNormal_comp_inclusion e k) hF

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonlinearTwoJet_congr_germ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} {x : X} (h : f =ᶠ[𝓝 x] g) :
    nonlinearTwoJet f x = nonlinearTwoJet g x := by
  change ((x,fderiv ℝ f x),fderiv ℝ (fderiv ℝ f) x) =
    ((x,fderiv ℝ g x),fderiv ℝ (fderiv ℝ g) x)
  rw [h.fderiv_eq,(h.fderiv (𝕜 := ℝ)).fderiv_eq]

section Local
variable [FiniteDimensional ℝ Z] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterJetProjection_reindex_twoJet_at
    (e : W ≃L[ℝ] Z × E) {f : Z × E → ℝ} (w : W)
    (hf : ContDiffAt ℝ 2 f (e w)) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet (fun y => f (e y)) w) =
        ((e w).1,nonlinearTwoJet (fun y => f ((e w).1,y)) (e w).2) := by
  obtain ⟨g,hg,hgf⟩ := exists_contDiff_extension_near_point hf
  have heq : (fun y => g (e y)) =ᶠ[𝓝 w] (fun y => f (e y)) :=
    hgf.comp_tendsto (e.continuous.tendsto w)
  have hs : (fun y => g ((e w).1,y)) =ᶠ[𝓝 (e w).2]
      (fun y => f ((e w).1,y)) :=
    hgf.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  rw [← nonlinearTwoJet_congr_germ heq,parameterJetProjection_reindex_twoJet e hg,
    nonlinearTwoJet_congr_germ hs]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterResidual_reindex_twoJet_at
    (e : W ≃L[ℝ] Z × E) (F : Z × NonlinearJet E → ℝ)
    {f : Z × E → ℝ} (w : W) (hf : ContDiffAt ℝ 2 f (e w)) :
    parameterResidual (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) F (nonlinearTwoJet (fun y => f (e y)) w) =
        F ((e w).1,nonlinearTwoJet (fun y => f ((e w).1,y)) (e w).2) :=
  congrArg F (parameterJetProjection_reindex_twoJet_at e w hf)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterResidual_reindex_equation_on
    (e : W ≃L[ℝ] Z × E) (F : Z × NonlinearJet E → ℝ)
    {f : Z × E → ℝ} {S : Set (Z × E)} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 2 f S)
    (heq : ∀ z x, (z,x) ∈ S → F (z,nonlinearTwoJet (fun y => f (z,y)) x) = 0) :
    ∀ w ∈ e ⁻¹' S, parameterResidual (reindexParameterProjection e)
      (reindexSpatialProjection e) (reindexSpatialInclusion e) F
        (nonlinearTwoJet (fun y => f (e y)) w) = 0 := by
  intro w hw
  rw [parameterResidual_reindex_twoJet_at e F w ((hf (e w) hw).contDiffAt (hS.mem_nhds hw))]
  exact heq (e w).1 (e w).2 hw

end Local

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1980

noncomputable section WrapFile1984
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def reindexTangentEquiv (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) :
    (k.comp (reindexSpatialProjection e)).ker ≃L[ℝ] Z × k.ker where
  toFun u := ((e u).1,⟨(e u).2,u.property⟩)
  invFun u := ⟨e.symm (u.1,(u.2:E)),by
    change k ((e (e.symm (u.1,(u.2:E)))).2) = 0
    rw [e.apply_symm_apply]
    exact u.2.property⟩
  left_inv u := by
    apply Subtype.ext
    exact e.symm_apply_apply u
  right_inv u := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (e.apply_symm_apply (u.1,(u.2:E)))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (e.apply_symm_apply (u.1,(u.2:E)))
  map_add' u v := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (map_add e (u:W) (v:W))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (map_add e (u:W) (v:W))
  map_smul' a u := by
    apply Prod.ext
    · exact congrArg (fun p : Z × E => p.1) (map_smul e a (u:W))
    · apply Subtype.ext
      exact congrArg (fun p : Z × E => p.2) (map_smul e a (u:W))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem reindexTangentEquiv_fst
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (v : (k.comp (reindexSpatialProjection e)).ker) :
    (reindexTangentEquiv e k v).1 = (e v).1 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem reindexTangentEquiv_snd
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (v : (k.comp (reindexSpatialProjection e)).ker) :
    ((reindexTangentEquiv e k v).2:E) = (e v).2 := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem reindexTangentEquiv_translation
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) (w : W)
    (v : (k.comp (reindexSpatialProjection e)).ker) :
    e (w+(v:W)) = ((e w).1+(reindexTangentEquiv e k v).1,
      (e w).2+((reindexTangentEquiv e k v).2:E)) := by
  exact map_add e w (v:W)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1984

noncomputable section WrapFile1985
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {Z E W F A B : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedFDeriv_linearEquiv_apply
    (L : A ≃L[ℝ] B) (f : B → F) (x : A) (N : ℕ) (v : Fin N → A) :
    iteratedFDeriv ℝ N (f ∘ L) x v =
      iteratedFDeriv ℝ N f (L x) (fun j => L (v j)) := by
  have h := L.iteratedFDerivWithin_comp_right f (s := univ)
    uniqueDiffOn_univ (x := x) (mem_univ _) N
  have hv := congrArg (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin N => A) F => T v) h
  simpa only [preimage_univ,iteratedFDerivWithin_univ,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,ContinuousLinearEquiv.coe_coe] using hv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem iteratedFDeriv_reindex_tangent
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ) (f : Z × E → F)
    (w : W) (N : ℕ) (v : Fin N → (k.comp (reindexSpatialProjection e)).ker) :
    iteratedFDeriv ℝ N (fun t : (k.comp (reindexSpatialProjection e)).ker =>
      f (e (w+(t:W)))) 0 v =
    iteratedFDeriv ℝ N (fun t : Z × k.ker =>
      f ((e w).1+t.1,(e w).2+(t.2:E))) 0 (fun j => reindexTangentEquiv e k (v j)) := by
  have he : (fun t : (k.comp (reindexSpatialProjection e)).ker => f (e (w+(t:W)))) =
      (fun t : Z × k.ker => f ((e w).1+t.1,(e w).2+(t.2:E))) ∘ reindexTangentEquiv e k := by
    funext t
    rw [reindexTangentEquiv_translation e k w t]
    rfl
  rw [he,iteratedFDeriv_linearEquiv_apply,map_zero]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tangent_translation_germ_of_eqOn
    (ℓ : W →L[ℝ] ℝ) {O : Set W} (hO : IsOpen O)
    {f g : W → F} (he : EqOn g f ({x | 0 ≤ ℓ x} ∩ O))
    {w : W} (hw : w ∈ ({x | 0 ≤ ℓ x} ∩ O)) :
    (fun t : ℓ.ker => g (w+(t:W))) =ᶠ[𝓝 0] fun t : ℓ.ker => f (w+(t:W)) := by
  have hc : Continuous (fun t : ℓ.ker => w+(t:W)) := by fun_prop
  have hn : O ∈ 𝓝 (w+((0:ℓ.ker):W)) := by simpa using hO.mem_nhds hw.2
  filter_upwards [hc.continuousAt.tendsto.eventually hn] with t ht
  apply he ⟨?_,ht⟩
  have hz : ℓ (t:W) = 0 := t.property
  simpa only [Set.mem_ofPred_eq,map_add,hz,add_zero] using hw.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_tangent_jets_of_mixed_reindex
    (e : W ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    {O : Set W} (hO : IsOpen O) {S : Set (Z × E)}
    {f : Z × E → F} {g : W → F}
    (he : EqOn g (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O))
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) S)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × E => iteratedFDeriv ℝ N
        (fun t : Z × k.ker => f (p.1+t.1,p.2+(t.2:E))) 0 v) S) :
    ∀ (N : ℕ) (v : Fin N → (k.comp (reindexSpatialProjection e)).ker),
      ContDiffOn ℝ 2 (fun w => iteratedFDeriv ℝ N
        (fun t : (k.comp (reindexSpatialProjection e)).ker => g (w+(t:W))) 0 v)
        ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) := by
  intro N v
  apply ((hmixed N (fun j => reindexTangentEquiv e k (v j))).comp
    e.contDiff.contDiffOn hmaps).congr
  intro w hw
  have hgerm := tangent_translation_germ_of_eqOn (k.comp (reindexSpatialProjection e)) hO he hw
  have hjet := congrArg (fun T : ContinuousMultilinearMap ℝ
    (fun _ : Fin N => (k.comp (reindexSpatialProjection e)).ker) F => T v)
    ((hgerm.iteratedFDeriv ℝ N).eq_of_nhds)
  exact hjet.trans (iteratedFDeriv_reindex_tangent e k f w N v)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1985

noncomputable section WrapFile1983
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace

variable {m : ℕ} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_infty_parameter_halfspace_of_mixed_tangents
    (p : (EuclideanSpace ℝ (Fin m)) →L[ℝ] Z) (q : (EuclideanSpace ℝ (Fin m)) →L[ℝ] E) (i : E →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (F : Z × NonlinearJet E → ℝ) (hF : ContDiff ℝ ∞ F)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (k : E →L[ℝ] ℝ) (hk : ℓ.comp i = k)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      F (parameterJetProjection p q i (nonlinearTwoJet f x)) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      fderiv ℝ (fun a => F (p x,a))
        (parameterJetProjection p q i (nonlinearTwoJet f x)).2
        (0,k.smulRight k) ≠ 0) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  apply contDiffOn_infty_halfspace_of_mixed_tangents
    (parameterResidual p q i F) (contDiff_parameterResidual p q i hF)
    ℓ ν hν hO hf hi ht
  · intro x hx
    exact he x hx
  · intro x hx
    have hdiff : DifferentiableAt ℝ F
        (parameterJetProjection p q i (nonlinearTwoJet f x)) :=
      hF.differentiable (by simp) _
    rw [parameterResidual_normal_symbol_slice p q i F (nonlinearTwoJet f x) ℓ k hk hdiff]
    exact hell x hx

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1983

noncomputable section WrapFile1986
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace

variable {m : ℕ} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_infty_joint_extension
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (F : Z × NonlinearJet E → ℝ) (hF : ContDiff ℝ ∞ F)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : (k.comp (reindexSpatialProjection e)) ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {S : Set (Z × E)}
    {f : Z × E → ℝ} {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 2 g)
    (hext : EqOn g (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O))
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) S)
    (hi : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection e)) x → ContDiffAt ℝ ∞ g x)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × E ↦ iteratedFDeriv ℝ N
        (fun t : Z × k.ker ↦ f (p.1+t.1,p.2+(t.2:E))) 0 v) S)
    (he : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      F (parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
        (reindexSpatialInclusion e) (nonlinearTwoJet g x)) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      fderiv ℝ (fun a ↦ F ((e x).1,a))
        (parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
          (reindexSpatialInclusion e) (nonlinearTwoJet g x)).2
        (0,k.smulRight k) ≠ 0) :
    ContDiffOn ℝ ∞ g ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) := by
  exact contDiffOn_infty_parameter_halfspace_of_mixed_tangents
    (reindexParameterProjection e) (reindexSpatialProjection e) (reindexSpatialInclusion e)
    F hF (k.comp (reindexSpatialProjection e)) k (reindexNormal_comp_inclusion e k)
    ν hν hO hg hi
    (contDiffOn_tangent_jets_of_mixed_reindex e k hO hext hmaps hmixed) he hell

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1986

noncomputable section WrapFile1989
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder

namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace
open scoped Inst_residualFirstGroup Inst_residualFirstSpace Inst_residualSecondGroup Inst_residualSecondSpace

variable {n : ℕ} {Z E W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def parameterMooreResidual (Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ))
    (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E) (T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E))
    (load : Z × E → ℝ) (p : Z × NonlinearJet E) : ℝ :=
  mooreChartResidual (fun x => Bg (p.1,x)) (fun x => J (p.1,x))
    (fun x => T (p.1,x)) (fun x => load (p.1,x)) p.2

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterMooreResidual_apply
    (Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)) (load : Z × E → ℝ)
    (z : Z) (j : NonlinearJet E) :
    parameterMooreResidual Bg J T load (z,j) =
      OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (z,j.1.1)) (J (z,j.1.1))
        (T (z,j.1.1)) j.1.2 j.2) - load (z,j.1.1) := rfl

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterMooreResidual_twoJet
    (Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)) (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)) (load : Z × E → ℝ)
    (f : Z × E → ℝ) (z : Z) (x : E) :
    parameterMooreResidual Bg J T load
      (z,nonlinearTwoJet (fun y => f (z,y)) x) =
      OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (z,x)) (J (z,x)) (T (z,x))
        (fderiv ℝ (fun y => f (z,y)) x)
        (fderiv ℝ (fderiv ℝ (fun y => f (z,y))) x)) - load (z,x) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_parameterMooreResidual {k : ℕ∞ω}
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (hBg : ContDiff ℝ k Bg) (hJ : ContDiff ℝ k J)
    (hT : ContDiff ℝ k T) (hl : ContDiff ℝ k load) :
    ContDiff ℝ k (parameterMooreResidual Bg J T load) := by
  let M : Z × NonlinearJet E →
      Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun p a b =>
    Bg (p.1,p.2.1.1) (coordinateVector a) (coordinateVector b) +
      (p.2.2 (J (p.1,p.2.1.1) (coordinateVector a))
        (J (p.1,p.2.1.1) (coordinateVector b)) +
      p.2.1.2 (T (p.1,p.2.1.1) (coordinateVector a) (coordinateVector b)))
  have hx : ContDiff ℝ k (fun p : Z × NonlinearJet E => (p.1,p.2.1.1)) :=
    contDiff_fst.prodMk contDiff_snd.fst.fst
  have hM : ContDiff ℝ k M := by
    apply contDiff_pi.mpr
    intro a
    apply contDiff_pi.mpr
    intro b
    have hb := hBg.comp hx
    have hj := hJ.comp hx
    have ht := hT.comp hx
    exact ((hb.clm_apply contDiff_const).clm_apply contDiff_const).add
      (((contDiff_snd.snd.clm_apply (hj.clm_apply contDiff_const)).clm_apply
        (hj.clm_apply contDiff_const)).add
        (contDiff_snd.fst.snd.clm_apply
          ((ht.clm_apply contDiff_const).clm_apply contDiff_const)))
  exact ((OAI.OLinearAlgebra.Moore.contDiff_mooreDet n k).comp
    ((hessianMatrixCLM OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff.comp hM)).sub (hl.comp hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_parameterMooreResidual {k : ℕ∞ω}
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (p : Z × NonlinearJet E)
    (hBg : ContDiffAt ℝ k Bg (p.1,p.2.1.1))
    (hJ : ContDiffAt ℝ k J (p.1,p.2.1.1))
    (hT : ContDiffAt ℝ k T (p.1,p.2.1.1))
    (hl : ContDiffAt ℝ k load (p.1,p.2.1.1)) :
    ContDiffAt ℝ k (parameterMooreResidual Bg J T load) p := by
  let M : Z × NonlinearJet E →
      Matrix (Fin n × Fin 4) (Fin n × Fin 4) ℝ := fun p a b =>
    Bg (p.1,p.2.1.1) (coordinateVector a) (coordinateVector b) +
      (p.2.2 (J (p.1,p.2.1.1) (coordinateVector a))
        (J (p.1,p.2.1.1) (coordinateVector b)) +
      p.2.1.2 (T (p.1,p.2.1.1) (coordinateVector a) (coordinateVector b)))
  have hx : ContDiffAt ℝ k (fun p : Z × NonlinearJet E => (p.1,p.2.1.1)) p :=
    (contDiff_fst.prodMk contDiff_snd.fst.fst).contDiffAt
  have hM : ContDiffAt ℝ k M p := by
    apply contDiffAt_pi.mpr
    intro a
    apply contDiffAt_pi.mpr
    intro b
    have hb := hBg.comp p hx
    have hj := hJ.comp p hx
    have ht := hT.comp p hx
    exact ((hb.clm_apply contDiffAt_const).clm_apply contDiffAt_const).add
      (((contDiff_snd.snd.contDiffAt.clm_apply (hj.clm_apply contDiffAt_const)).clm_apply
        (hj.clm_apply contDiffAt_const)).add
        (contDiff_snd.fst.snd.contDiffAt.clm_apply
          ((ht.clm_apply contDiffAt_const).clm_apply contDiffAt_const)))
  exact ((OAI.OLinearAlgebra.Moore.contDiff_mooreDet n k).contDiffAt.comp p
    ((hessianMatrixCLM OAI.Analysis.Calculus.Quaternion.fourSlots).contDiff.contDiffAt.comp p hM)).sub (hl.comp p hx)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterMooreResidual_slice_normal_symbol
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (z : Z) (j : NonlinearJet E) (k : E →L[ℝ] ℝ)
    (hd : DifferentiableAt ℝ (fun a => parameterMooreResidual Bg J T load (z,a)) j) :
    fderiv ℝ (fun a => parameterMooreResidual Bg J T load (z,a)) j
        (0,k.smulRight k) =
      OAI.OLinearAlgebra.Moore.mooreDifferential n (mooreChartMatrix (Bg (z,j.1.1)) (J (z,j.1.1))
        (T (z,j.1.1)) j.1.2 j.2)
        (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun a b =>
          k (J (z,j.1.1) (coordinateVector a)) *
          k (J (z,j.1.1) (coordinateVector b)))) := by
  exact mooreChartResidual_normal_symbol (n := n) (E := E)
    (Bg := fun x => Bg (z,x)) (J := fun x => J (z,x))
    (T := fun x => T (z,x)) (load := fun x => load (z,x)) j k hd

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterMooreResidual_slice_normal_pos
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (z : Z) (j : NonlinearJet E) (k : E →L[ℝ] ℝ) (hk : k ≠ 0)
    (hJ : Function.Surjective (J (z,j.1.1)))
    (hA : (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix (Bg (z,j.1.1)) (J (z,j.1.1))
      (T (z,j.1.1)) j.1.2 j.2)).PosDef)
    (hd : DifferentiableAt ℝ (fun a => parameterMooreResidual Bg J T load (z,a)) j) :
    0 < fderiv ℝ (fun a => parameterMooreResidual Bg J T load (z,a)) j
      (0,k.smulRight k) := by
  exact mooreChartResidual_normal_pos (n := n) (E := E)
    (Bg := fun x => Bg (z,x)) (J := fun x => J (z,x))
    (T := fun x => T (z,x)) (load := fun x => load (z,x)) j k hk hJ hA hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterMooreResidual_lift_normal_pos
    (p : W →L[ℝ] Z) (q : W →L[ℝ] E) (i : E →L[ℝ] W)
    {Bg : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)} {J : Z × E → (CoordinateSpace n 4) →L[ℝ] E}
    {T : Z × E → ((CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E)} {load : Z × E → ℝ}
    (j : NonlinearJet W) (ℓ : W →L[ℝ] ℝ) (k : E →L[ℝ] ℝ)
    (hℓ : ℓ.comp i = k) (hk : k ≠ 0)
    (hJ : Function.Surjective (J (p j.1.1,q j.1.1)))
    (hA : (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix
      (Bg (p j.1.1,q j.1.1)) (J (p j.1.1,q j.1.1))
      (T (p j.1.1,q j.1.1))
      (spatialGradientRestriction i j.1.2) (spatialHessianRestriction i j.2))).PosDef)
    (hd : DifferentiableAt ℝ (parameterMooreResidual Bg J T load)
      (parameterJetProjection p q i j)) :
    0 < fderiv ℝ (parameterResidual p q i (parameterMooreResidual Bg J T load))
      j (0,ℓ.smulRight ℓ) := by
  rw [parameterResidual_normal_symbol_slice p q i _ j ℓ k hℓ hd]
  have hds := hd.comp (parameterJetProjection p q i j).2
    ((differentiableAt_const (parameterJetProjection p q i j).1).prodMk differentiableAt_id)
  simp only [parameterJetProjection_apply] at hds ⊢
  exact parameterMooreResidual_slice_normal_pos (n := n) (E := E)
    (Bg := Bg) (J := J) (T := T) (load := load) (p j.1.1)
    ((q j.1.1,spatialGradientRestriction i j.1.2),spatialHessianRestriction i j.2)
    k hk hJ hA hds

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1989

noncomputable section WrapFile1981
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem derivatives_eq_on_dense_closed_domain_at
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {f g : E → ℝ} (hf : ∀ x ∈ K, ContDiffAt ℝ 2 f x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x) (he : EqOn f g K) :
    ∀ x ∈ K, fderiv ℝ f x = fderiv ℝ g x ∧
      fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have hlocal (x : E) (hx : x ∈ Ω) : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he (hΩK hy)
  have hD : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun x hx => (hlocal x hx).fderiv_eq
  have hH : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) Ω := by
    intro x hx
    have hDlocal : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hD hy
    exact hDlocal.fderiv_eq
  have hfD : ContinuousOn (fderiv ℝ f) K := fun x hx =>
    ((hf x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hgD : ContinuousOn (fderiv ℝ g) K := fun x hx =>
    ((hg x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hfH : ContinuousOn (fderiv ℝ (fderiv ℝ f)) K := fun x hx =>
    (((hf x hx).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hgH : ContinuousOn (fderiv ℝ (fderiv ℝ g)) K := fun x hx =>
    (((hg x hx).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hDK := hD.of_subset_closure hfD hgD hΩK hKΩ
  have hHK := hH.of_subset_closure hfH hgH hΩK hKΩ
  exact fun x hx => ⟨hDK hx,hHK hx⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem derivatives_eq_on_dense_closed_domain
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : EqOn f g K) :
    ∀ x ∈ K, fderiv ℝ f x = fderiv ℝ g x ∧
      fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have hlocal (x : E) (hx : x ∈ Ω) : f =ᶠ[𝓝 x] g := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact he (hΩK hy)
  have hD : EqOn (fderiv ℝ f) (fderiv ℝ g) Ω := fun x hx => (hlocal x hx).fderiv_eq
  have hH : EqOn (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ g)) Ω := by
    intro x hx
    have hDlocal : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact hD hy
    exact hDlocal.fderiv_eq
  have hfD : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hgD : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hfH : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := hfD.fderiv_right (by norm_num)
  have hgH : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ g)) := hgD.fderiv_right (by norm_num)
  have hDK := hD.of_subset_closure hfD.continuous.continuousOn
    hgD.continuous.continuousOn hΩK hKΩ
  have hHK := hH.of_subset_closure hfH.continuous.continuousOn
    hgH.continuous.continuousOn hΩK hKΩ
  exact fun x hx => ⟨hDK hx,hHK hx⟩

variable {Z W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterJetProjection_of_classical_family
    (e : W ≃L[ℝ] Z × E) {Ω K : Set E} {S : Set Z}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {F : Z × E → ℝ} (hF : ∀ z ∈ S, ContDiff ℝ 2 (fun x => F (z,x)))
    {g : W → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ S, ∀ x ∈ K, g (e.symm (z,x)) = F (z,x))
    (w : W) (hz : (e w).1 ∈ S) (hx : (e w).2 ∈ K) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet g w) =
        ((e w).1,nonlinearTwoJet (fun x => F ((e w).1,x)) (e w).2) := by
  have hprod : ContDiff ℝ 2 (fun p : Z × E => g (e.symm p)) := hg.comp e.symm.contDiff
  have hp := parameterJetProjection_reindex_twoJet e hprod w
  have hcomp : (fun y : W => g (e.symm (e y))) = g := by
    funext y
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp] at hp
  have hslice : ContDiff ℝ 2 (fun x : E => g (e.symm ((e w).1,x))) :=
    hprod.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hD,hH⟩ := derivatives_eq_on_dense_closed_domain hΩ hΩK hKΩ
    hslice (hF (e w).1 hz) (he (e w).1 hz) (e w).2 hx
  simpa only [nonlinearTwoJet,hD,hH] using hp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterJetProjection_of_classical_family_at
    (e : W ≃L[ℝ] Z × E) {Ω K : Set E} {S : Set Z}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {F : Z × E → ℝ}
    (hF : ∀ z ∈ S, ∀ x ∈ K, ContDiffAt ℝ 2 (fun y => F (z,y)) x)
    {g : W → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ S, ∀ x ∈ K, g (e.symm (z,x)) = F (z,x))
    (w : W) (hz : (e w).1 ∈ S) (hx : (e w).2 ∈ K) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e) (nonlinearTwoJet g w) =
        ((e w).1,nonlinearTwoJet (fun x => F ((e w).1,x)) (e w).2) := by
  have hprod : ContDiff ℝ 2 (fun p : Z × E => g (e.symm p)) := hg.comp e.symm.contDiff
  have hp := parameterJetProjection_reindex_twoJet e hprod w
  have hcomp : (fun y : W => g (e.symm (e y))) = g := by
    funext y
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hcomp] at hp
  have hslice : ContDiff ℝ 2 (fun x : E => g (e.symm ((e w).1,x))) :=
    hprod.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hD,hH⟩ := derivatives_eq_on_dense_closed_domain_at hΩ hΩK hKΩ
    (fun _ _ => hslice.contDiffAt) (hF (e w).1 hz) (he (e w).1 hz) (e w).2 hx
  simpa only [nonlinearTwoJet,hD,hH] using hp

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1981

noncomputable section WrapFile1988
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace

variable {m : ℕ} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_joint_halfpatch_representative
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (F : Z × NonlinearJet E → ℝ) (hF : ContDiff ℝ ∞ F)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : (k.comp (reindexSpatialProjection e)) ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {S : Set (Z × E)}
    {f : Z × E → ℝ} {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 2 g)
    (hext : EqOn g (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O))
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) S)
    (hi : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection e)) x → ContDiffAt ℝ ∞ g x)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × E ↦ iteratedFDeriv ℝ N
        (fun t : Z × k.ker ↦ f (p.1+t.1,p.2+(t.2:E))) 0 v) S)
    (he : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      F (parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
        (reindexSpatialInclusion e) (nonlinearTwoJet g x)) = 0)
    (hell : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      fderiv ℝ (fun a ↦ F ((e x).1,a))
        (parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
          (reindexSpatialInclusion e) (nonlinearTwoJet g x)).2
        (0,k.smulRight k) ≠ 0)
    {x₀ : (EuclideanSpace ℝ (Fin m))} (hx₀ : x₀ ∈ O) (hxk : (k.comp (reindexSpatialProjection e)) x₀ = 0) :
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ O ∧
      ∃ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ u ∧
        EqOn u (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ V) := by
  have hginfty := contDiffOn_infty_joint_extension e k F hF ν hν hO hg hext hmaps hi hmixed he hell
  obtain ⟨V,hV,hxV,hVO,u,hu,hug⟩ := exists_smooth_extension_halfpatch
    (k.comp (reindexSpatialProjection e)) ν hν hO hx₀ hxk g hginfty
  refine ⟨V,hV,hxV,hVO,u,hu,?_⟩
  intro x hx
  exact (hug hx).trans (hext ⟨hx.1,hVO hx.2⟩)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1988

noncomputable section WrapFile1990
noncomputable section
open Set
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace
open scoped Inst_residualFirstGroup Inst_residualFirstSpace Inst_residualSecondGroup Inst_residualSecondSpace

variable {m n : ℕ} {Z E : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_joint_moore_halfpatch
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Z × E) (k : E →L[ℝ] ℝ)
    (Bg : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)
    (J : Z × E → (CoordinateSpace n 4) →L[ℝ] E)
    (T : Z × E → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] E) (load : Z × E → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hload : ContDiff ℝ ∞ load)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : (k.comp (reindexSpatialProjection e)) ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {S : Set (Z × E)}
    {f : Z × E → ℝ} {g : (EuclideanSpace ℝ (Fin m)) → ℝ} (hg : ContDiff ℝ 2 g)
    (hext : EqOn g (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O))
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) S)
    (hi : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection e)) x → ContDiffAt ℝ ∞ g x)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × E ↦ iteratedFDeriv ℝ N
        (fun t : Z × k.ker ↦ f (p.1+t.1,p.2+(t.2:E))) 0 v) S)
    (honto : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      Function.Surjective (J (e x)))
    (hpositive : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix (Bg (e x)) (J (e x)) (T (e x))
        (spatialGradientRestriction (reindexSpatialInclusion e) (fderiv ℝ g x))
        (spatialHessianRestriction (reindexSpatialInclusion e) (fderiv ℝ (fderiv ℝ g) x)))).PosDef)
    (heq : ∀ x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O),
      OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (e x)) (J (e x)) (T (e x))
        (spatialGradientRestriction (reindexSpatialInclusion e) (fderiv ℝ g x))
        (spatialHessianRestriction (reindexSpatialInclusion e) (fderiv ℝ (fderiv ℝ g) x))) = load (e x))
    {x₀ : (EuclideanSpace ℝ (Fin m))} (hx₀ : x₀ ∈ O) (hxk : (k.comp (reindexSpatialProjection e)) x₀ = 0) :
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ O ∧
      ∃ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ u ∧
        EqOn u (f ∘ e) ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ V) := by
  have hF := contDiff_parameterMooreResidual hBg hJ hT hload
  have hk : k ≠ 0 := by
    intro hk
    have hbad : (0:ℝ) = 1 := by
      simpa only [hk,ContinuousLinearMap.zero_comp,zero_apply] using hν
    exact zero_ne_one hbad
  apply exists_smooth_joint_halfpatch_representative e k
    (parameterMooreResidual Bg J T load) hF ν hν hO hg hext hmaps hi hmixed
    ?_ ?_ hx₀ hxk
  · intro x hx
    change OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg (e x)) (J (e x)) (T (e x))
      (spatialGradientRestriction (reindexSpatialInclusion e) (fderiv ℝ g x))
      (spatialHessianRestriction (reindexSpatialInclusion e) (fderiv ℝ (fderiv ℝ g) x))) - load (e x) = 0
    exact sub_eq_zero.mpr (heq x hx)
  · intro x hx
    apply ne_of_gt
    apply parameterMooreResidual_slice_normal_pos _ _ k hk
    · exact honto x hx
    · exact hpositive x hx
    · exact (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1990

noncomputable section WrapFile1982
noncomputable section
open Set
open scoped ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace

variable {Z E X W : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem derivatives_comp_eq_of_twoJet
    {f g : E → ℝ} {G : X → E} {x : X}
    (hf : ContDiffAt ℝ 2 f (G x)) (hg : ContDiffAt ℝ 2 g (G x))
    (hG : ContDiffAt ℝ 2 G x)
    (hD : fderiv ℝ f (G x) = fderiv ℝ g (G x))
    (hH : fderiv ℝ (fderiv ℝ f) (G x) = fderiv ℝ (fderiv ℝ g) (G x)) :
    fderiv ℝ (fun y => f (G y)) x = fderiv ℝ (fun y => g (G y)) x ∧
      fderiv ℝ (fderiv ℝ (fun y => f (G y))) x =
        fderiv ℝ (fderiv ℝ (fun y => g (G y))) x := by
  constructor
  · rw [fderiv_fun_comp x (hf.differentiableAt (by norm_num))
      (hG.differentiableAt (by norm_num)),
      fderiv_fun_comp x (hg.differentiableAt (by norm_num))
      (hG.differentiableAt (by norm_num)),hD]
  · ext v w
    rw [OAI.Analysis.PDE.Elliptic.second_fderiv_comp hf hG,OAI.Analysis.PDE.Elliptic.second_fderiv_comp hg hG,hD,hH]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem parameterJetProjection_of_classical_chart
    (e : W ≃L[ℝ] Z × X) {Ω K : Set E} {S : Set Z}
    (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {F : Z × E → ℝ}
    (hF : ∀ z ∈ S, ∀ x ∈ K, ContDiffAt ℝ 2 (fun y => F (z,y)) x)
    {g : Z × E → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ S, ∀ x ∈ K, g (z,x) = F (z,x))
    {G : X → E} (hG : ContDiff ℝ 2 G)
    (w : W) (hz : (e w).1 ∈ S) (hx : G (e w).2 ∈ K) :
    parameterJetProjection (reindexParameterProjection e) (reindexSpatialProjection e)
      (reindexSpatialInclusion e)
      (nonlinearTwoJet (fun y => g ((e y).1,G (e y).2)) w) =
        ((e w).1,nonlinearTwoJet (fun x => F ((e w).1,G x)) (e w).2) := by
  have hprod : ContDiff ℝ 2 (fun p : Z × X => g (p.1,G p.2)) :=
    hg.comp (contDiff_fst.prodMk (hG.comp contDiff_snd))
  have hp := parameterJetProjection_reindex_twoJet e hprod w
  have hslice : ContDiff ℝ 2 (fun x : E => g ((e w).1,x)) :=
    hg.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hD,hH⟩ := derivatives_eq_on_dense_closed_domain_at hΩ hΩK hKΩ
    (fun _ _ => hslice.contDiffAt) (hF (e w).1 hz) (he (e w).1 hz) (G (e w).2) hx
  obtain ⟨hD',hH'⟩ := derivatives_comp_eq_of_twoJet
    hslice.contDiffAt (hF (e w).1 hz _ hx) hG.contDiffAt hD hH
  simpa only [nonlinearTwoJet,hD',hH'] using hp

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1982

noncomputable section WrapFile1991
noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexOrder Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

open scoped Inst_linearizedFirstGroup Inst_linearizedFirstSpace Inst_linearizedSecondGroup Inst_linearizedSecondSpace
open scoped Inst_residualFirstGroup Inst_residualFirstSpace Inst_residualSecondGroup Inst_residualSecondSpace

variable {m n : ℕ} {Z E X : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_joint_classical_halfpatch
    (e : (EuclideanSpace ℝ (Fin m)) ≃L[ℝ] Z × X) (k : X →L[ℝ] ℝ)
    (Bg : Z × X → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ)
    (J : Z × X → (CoordinateSpace n 4) →L[ℝ] X)
    (T : Z × X → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] X) (load : Z × X → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hload : ContDiff ℝ ∞ load)
    (ν : (EuclideanSpace ℝ (Fin m))) (hν : (k.comp (reindexSpatialProjection e)) ν = 1)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) (hKΩ : K ⊆ closure Ω)
    {S : Set Z} {F : Z × E → ℝ}
    (hF : ∀ z ∈ S, ∀ x ∈ K, ContDiffAt ℝ 2 (fun y => F (z,y)) x)
    {g : Z × E → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ∀ z ∈ S, ∀ x ∈ K, g (z,x) = F (z,x))
    (G : X → E) (hG : ContDiff ℝ ∞ G)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {Q : Set (Z × X)}
    (hmaps : MapsTo e ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) Q)
    (hQ : ∀ p ∈ Q, p.1 ∈ S ∧ G p.2 ∈ K)
    (hi : ∀ x ∈ O, 0 < (k.comp (reindexSpatialProjection e)) x →
      ContDiffAt ℝ ∞ (fun y : (EuclideanSpace ℝ (Fin m)) => F ((e y).1,G (e y).2)) x)
    (hmixed : ∀ (N : ℕ) (v : Fin N → Z × k.ker),
      ContDiffOn ℝ 2 (fun p : Z × X ↦ iteratedFDeriv ℝ N
        (fun t : Z × k.ker ↦ F (p.1+t.1,G (p.2+(t.2:X)))) 0 v) Q)
    (honto : ∀ p ∈ Q, Function.Surjective (J p))
    (hpositive : ∀ p ∈ Q,
      (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix (Bg p) (J p) (T p)
        (fderiv ℝ (fun y => F (p.1,G y)) p.2)
        (fderiv ℝ (fderiv ℝ (fun y => F (p.1,G y))) p.2))).PosDef)
    (heq : ∀ p ∈ Q,
      OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg p) (J p) (T p)
        (fderiv ℝ (fun y => F (p.1,G y)) p.2)
        (fderiv ℝ (fderiv ℝ (fun y => F (p.1,G y))) p.2)) = load p)
    {x₀ : (EuclideanSpace ℝ (Fin m))} (hx₀ : x₀ ∈ O) (hxk : (k.comp (reindexSpatialProjection e)) x₀ = 0) :
    ∃ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V ∧ x₀ ∈ V ∧ V ⊆ O ∧
      ∃ u : (EuclideanSpace ℝ (Fin m)) → ℝ, ContDiff ℝ ∞ u ∧
        EqOn u (fun y => F ((e y).1,G (e y).2))
          ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ V) := by
  let g' : (EuclideanSpace ℝ (Fin m)) → ℝ := fun y => g ((e y).1,G (e y).2)
  have hg' : ContDiff ℝ 2 g' :=
    hg.comp ((contDiff_fst.prodMk ((hG.of_le (by simp)).comp contDiff_snd)).comp e.contDiff)
  have he' : EqOn g' ((fun p : Z × X => F (p.1,G p.2)) ∘ e)
      ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O) := by
    intro x hx
    obtain ⟨hz,hxK⟩ := hQ (e x) (hmaps hx)
    exact he (e x).1 hz (G (e x).2) hxK
  have hj (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ (k.comp (reindexSpatialProjection e)) x} ∩ O)) :
      spatialGradientRestriction (reindexSpatialInclusion e) (fderiv ℝ g' x) =
        fderiv ℝ (fun y => F ((e x).1,G y)) (e x).2 ∧
      spatialHessianRestriction (reindexSpatialInclusion e) (fderiv ℝ (fderiv ℝ g') x) =
        fderiv ℝ (fderiv ℝ (fun y => F ((e x).1,G y))) (e x).2 := by
    obtain ⟨hz,hxK⟩ := hQ (e x) (hmaps hx)
    have hh := parameterJetProjection_of_classical_chart e hΩ hΩK hKΩ hF hg he
      (hG.of_le (by simp)) x hz hxK
    exact ⟨congrArg (fun a : Z × NonlinearJet X => a.2.1.2) hh,
      congrArg (fun a : Z × NonlinearJet X => a.2.2) hh⟩
  apply exists_smooth_joint_moore_halfpatch e k Bg J T load hBg hJ hT hload ν hν
    hO hg' he' hmaps ?_ hmixed ?_ ?_ ?_ hx₀ hxk
  · intro x hx hpos
    apply (hi x hx hpos).congr_of_eventuallyEq
    have hposopen : IsOpen {y : (EuclideanSpace ℝ (Fin m)) | 0 < (k.comp (reindexSpatialProjection e)) y} :=
      isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) (k.comp (reindexSpatialProjection e)).continuous
    filter_upwards [hO.mem_nhds hx,hposopen.mem_nhds hpos] with y hy hyp
    exact he' ⟨hyp.le,hy⟩
  · exact fun x hx => honto (e x) (hmaps hx)
  · intro x hx
    rw [(hj x hx).1,(hj x hx).2]
    exact hpositive (e x) (hmaps hx)
  · intro x hx
    rw [(hj x hx).1,(hj x hx).2]
    exact heq (e x) (hmaps hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1991

noncomputable section WrapFile1951
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {m n : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothLocalFirstGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothLocalFirstSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothLocalSecondGroup (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance smoothLocalSecondSpace (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreChartMatrix_background_of_local_inverse
    {ψ B : (CoordinateSpace n 4) → ℝ} {G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)} {P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))} {x : (EuclideanSpace ℝ (Fin m))}
    (hψ : ContDiffAt ℝ 2 ψ (G x)) (hB : ContDiffAt ℝ 2 B (G x))
    (hG : ContDiffAt ℝ 2 G x) (hP : ContDiffAt ℝ 2 P (G x))
    (hPG : P (G x) = x) (hGP : (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id) :
    mooreChartMatrix (fderiv ℝ (fderiv ℝ B) (G x))
      (fderiv ℝ P (G x)) (fderiv ℝ (fderiv ℝ P) (G x))
      (fderiv ℝ (fun z ↦ ψ (G z) - B (G z)) x)
      (fderiv ℝ (fderiv ℝ (fun z ↦ ψ (G z) - B (G z))) x) =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x) := by
  have hf : ContDiffAt ℝ 2 (fun z ↦ ψ (G z) - B (G z)) (P (G x)) := by
    rw [hPG]
    exact (hψ.comp x hG).sub (hB.comp x hG)
  have hm := mooreChartMatrix_eq_quaternionHessian hB hf hP
  rw [hPG] at hm
  refine hm.trans (quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots ?_)
  filter_upwards [hGP] with y hy
  simp only [hy,id_eq]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_infty_moore_halfpatch
    (Bg : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ) (J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)))
    (T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m))) (load : (EuclideanSpace ℝ (Fin m)) → ℝ)
    (hBg : ContDiff ℝ ∞ Bg) (hJ : ContDiff ℝ ∞ J)
    (hT : ContDiff ℝ ∞ T) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O) {f : (EuclideanSpace ℝ (Fin m)) → ℝ} (hf : ContDiff ℝ 2 f)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ f x)
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N (fun t : ℓ.ker ↦ f (z+(t:(EuclideanSpace ℝ (Fin m))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (honto : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), Function.Surjective (J x))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      (OAI.OLinearAlgebra.Moore.complexify (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      OAI.OLinearAlgebra.Moore.mooreDet n (mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x)) = load x) :
    ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
  have hF := contDiff_mooreChartResidual hBg hJ hT hl
  apply contDiffOn_infty_halfspace_of_mixed_tangents
    (mooreChartResidual Bg J T load) hF ℓ ν hν hO hf hi ht
  · intro x hx
    exact sub_eq_zero.mpr (he x hx)
  · intro x hx
    have hℓ : ℓ ≠ 0 := by
      intro hz
      simp [hz] at hν
    exact (mooreChartResidual_normal_pos (nonlinearTwoJet f x) ℓ hℓ (honto x hx)
      (hpos x hx) (hF.differentiable (by simp) _)).ne'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_infty_moore_chart
    {ψ B : (CoordinateSpace n 4) → ℝ} (hψ : ContDiff ℝ 2 ψ) (hB : ContDiff ℝ ∞ B)
    (G : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4)) (P : (CoordinateSpace n 4) → (EuclideanSpace ℝ (Fin m))) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (load : (CoordinateSpace n 4) → ℝ) (hl : ContDiff ℝ ∞ load)
    (ℓ : (EuclideanSpace ℝ (Fin m)) →L[ℝ] ℝ) (ν : (EuclideanSpace ℝ (Fin m))) (hν : ℓ ν = 1)
    {O : Set (EuclideanSpace ℝ (Fin m))} (hO : IsOpen O)
    (hPG : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), (fun y ↦ P (G y)) =ᶠ[𝓝 x] id)
    (hGP : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O), (fun y ↦ G (P y)) =ᶠ[𝓝 (G x)] id)
    (hi : ∀ x ∈ O, 0 < ℓ x → ContDiffAt ℝ ∞ ψ (G x))
    (ht : ∀ (N : ℕ) (v : Fin N → ℓ.ker), ContDiffOn ℝ 2
      (fun z ↦ iteratedFDeriv ℝ N
        (fun t : ℓ.ker ↦ ψ (G (z+(t:(EuclideanSpace ℝ (Fin m))))) - B (G (z+(t:(EuclideanSpace ℝ (Fin m)))))) 0 v)
      ({x | 0 ≤ ℓ x} ∩ O))
    (hpos : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef)
    (he : ∀ x ∈ ({x | 0 ≤ ℓ x} ∩ O),
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) = load (G x)) :
    ContDiffOn ℝ ∞ (ψ ∘ G) ({x | 0 ≤ ℓ x} ∩ O) := by
  let f : (EuclideanSpace ℝ (Fin m)) → ℝ := fun z ↦ ψ (G z) - B (G z)
  let Bg : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] ℝ := fun x ↦ fderiv ℝ (fderiv ℝ B) (G x)
  let J : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ P (G x)
  let T : (EuclideanSpace ℝ (Fin m)) → (CoordinateSpace n 4) →L[ℝ] (CoordinateSpace n 4) →L[ℝ] (EuclideanSpace ℝ (Fin m)) := fun x ↦ fderiv ℝ (fderiv ℝ P) (G x)
  have hBg : ContDiff ℝ ∞ Bg :=
    ((hB.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hG
  have hJ : ContDiff ℝ ∞ J := (hP.fderiv_right (m := ∞) (by simp)).comp hG
  have hT : ContDiff ℝ ∞ T :=
    ((hP.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).comp hG
  have hm (x : (EuclideanSpace ℝ (Fin m))) (hx : x ∈ ({x | 0 ≤ ℓ x} ∩ O)) :
      mooreChartMatrix (Bg x) (J x) (T x) (fderiv ℝ f x)
        (fderiv ℝ (fderiv ℝ f) x) = quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x) :=
    mooreChartMatrix_background_of_local_inverse hψ.contDiffAt
      (hB.contDiffAt.of_le (by simp)) (hG.contDiffAt.of_le (by simp))
      (hP.contDiffAt.of_le (by simp)) (hPG x hx).eq_of_nhds (hGP x hx)
  have hf : ContDiff ℝ 2 f :=
    (hψ.comp (hG.of_le (by simp))).sub ((hB.comp hG).of_le (by simp))
  have hs : ContDiffOn ℝ ∞ f ({x | 0 ≤ ℓ x} ∩ O) := by
    apply contDiffOn_infty_moore_halfpatch Bg J T (load ∘ G) hBg hJ hT (hl.comp hG)
      ℓ ν hν hO hf
    · intro x hx hp
      exact ((hi x hx hp).comp x hG.contDiffAt).sub (hB.comp hG).contDiffAt
    · exact ht
    · intro x hx
      exact fderiv_left_inverse_surjective (hG.differentiable (by simp) x)
        (hP.differentiable (by simp) (G x)) (hPG x hx)
    · intro x hx
      rw [hm x hx]
      exact hpos x hx
    · intro x hx
      rw [hm x hx]
      exact he x hx
  have heq : (ψ ∘ G) = fun z ↦ f z + B (G z) := by
    funext z
    simp [f]
  rw [heq]
  exact hs.add (hB.comp hG).contDiffOn

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1951

noncomputable section WrapFile1905
open Set Metric Module
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Elliptic

variable {E P V ι A : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLocal1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLocal1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLocal2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLocal2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLocal3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLocal3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLocal4Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthLocal4Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_fourth_holder_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (u : A → E → ℝ) (hu : ∀ a, ContDiff ℝ 4 (u a)) (hup : ∀ a, LatticePeriodic e b (u a))
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ x, r x ≤ 0 → ∃ δ > 0, ∃ C > 0, ∀ a,
      OAI.Analysis.PDE.Elliptic.HasFourthHolderBound (closedBall x δ ∩ {y | r y ≤ 0}) α (u a) C) :
    ∃ M > 0, ∀ a, OAI.Analysis.PDE.Elliptic.HasFourthHolderBound {x | r x ≤ 0} α (u a) M := by
  let g (a : A) := fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u a))))
  have hg (a : A) : Continuous (g a) := by
    have h₁ : ContDiff ℝ 3 (fderiv ℝ (u a)) := (hu a).fderiv_right (by norm_num)
    have h₂ : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u a))) := h₁.fderiv_right (by norm_num)
    have h₃ : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u a)))) := h₂.fderiv_right (by norm_num)
    exact h₃.continuous_fderiv one_ne_zero
  have hgp (a : A) : LatticePeriodic e b (g a) := (hup a).fderiv.fderiv.fderiv.fderiv
  apply exists_uniform_periodic_holder_fields_of_local e b hK hr hrp hbounded g hg hgp hα
  intro x hx
  obtain ⟨δ,hδ,C,hC,hlocal⟩ := hlocal x hx
  refine ⟨δ,hδ,C,hC,?_⟩
  intro a y hy hry
  obtain ⟨T,hT,hTn⟩ := hlocal a
  have hv (z) (hz : z ∈ closedBall x δ ∩ {y | r y ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨z,hz⟩ = g a z := hT _
  constructor
  · rw [← hv y ⟨hy,hry⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T _).trans hTn
  · intro z hz hrz
    rw [← hv y ⟨hy,hry⟩,← hv z ⟨hz,hrz⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T _ _).trans
      (mul_le_mul_of_nonneg_right hTn (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1905

noncomputable section WrapFile2023
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_of_continuous_implicit_solution
    {Q : Z × X → Y} {v : Z → X} {z : Z}
    (hQ : ContDiffAt ℝ ∞ Q (z,v z)) (hv : ContinuousAt v z)
    (hder : ((fderiv ℝ Q (z,v z)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    (heq : ∀ᶠ t in 𝓝 z, Q (t,v t) = Q (z,v z)) :
    ContDiffAt ℝ ∞ v z := by
  have hp : Tendsto (fun t => (t,v t)) (𝓝 z) (𝓝 (z,v z)) :=
    continuousAt_id.tendsto.prodMk_nhds hv.tendsto
  have hi := hp.eventually (hQ.eventually_apply_eq_iff_implicitFunction (by simp) hder)
  apply (hQ.contDiffAt_implicitFunction (by simp) hder).congr_of_eventuallyEq
  filter_upwards [hi,heq] with t ht he
  exact ((ht).mp he).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_implicit_family_open
    (Q : Z × X → Y) (z₀ : Z) (v₀ : X) {S : Set (Z × X)}
    (hS : IsOpen S) (hQ : ContDiffOn ℝ ∞ Q S) (hbase : (z₀,v₀) ∈ S)
    (hzero : Q (z₀,v₀) = 0)
    (hder : ((fderiv ℝ Q (z₀,v₀)).comp (ContinuousLinearMap.inr ℝ Z X)).IsInvertible)
    {N : Set (Z × X)} (hN : N ∈ 𝓝 (z₀,v₀)) :
    ∃ (v : Z → X) (W : Set Z), IsOpen W ∧ z₀ ∈ W ∧
      ContDiffOn ℝ ∞ v W ∧ v z₀ = v₀ ∧
      ∀ z ∈ W, (z,v z) ∈ N ∧ Q (z,v z) = 0 := by
  have hQa := (hQ (z₀,v₀) hbase).contDiffAt (hS.mem_nhds hbase)
  obtain ⟨v,hv,hv0,he⟩ := exists_smooth_implicit_family Q z₀ v₀ hQa hzero hder hN
  have hp : Tendsto (fun z => (z,v z)) (𝓝 z₀) (𝓝 (z₀,v₀)) := by
    simpa only [hv0,id_eq] using continuousAt_id.tendsto.prodMk_nhds hv.continuousAt.tendsto
  have hd : ContinuousAt (fun p : Z × X =>
      (fderiv ℝ Q p).comp (ContinuousLinearMap.inr ℝ Z X)) (z₀,v₀) :=
    ((hQa.fderiv_right (m := 0) (by simp)).continuousAt).clm_comp continuousAt_const
  have hdi := hp.eventually (hd.tendsto.eventually hder.eventually_nhds)
  have hvc : ∀ᶠ z in 𝓝 z₀, ContinuousAt v z :=
    ((hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
      (fun z hz => hz.continuousAt)
  have hall := ((he.and (hp.eventually (hS.eventually_mem hbase))).and hdi).and hvc
  obtain ⟨W,hWsub,hW,hW0⟩ := mem_nhds_iff.mp hall
  refine ⟨v,W,hW,hW0,?_,hv0,fun z hz => (hWsub hz).1.1.1⟩
  intro z hz
  have hh := hWsub hz
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_of_continuous_implicit_solution
    ((hQ (z,v z) hh.1.1.2).contDiffAt (hS.mem_nhds hh.1.1.2)) hh.2 hh.1.2
  filter_upwards [hW.eventually_mem hz] with t ht
  exact (hWsub ht).1.1.1.2.trans hh.1.1.1.2.symm

end OAI.Analysis.PDE.Schauder
end
end WrapFile2023
