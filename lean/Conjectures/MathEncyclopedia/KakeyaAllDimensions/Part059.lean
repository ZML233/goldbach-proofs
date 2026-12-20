import Mathlib.Analysis.Normed.Operator.Banach
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part042
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part044
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part046
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part048
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part049
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part050

noncomputable section WrapFile1497
noncomputable section
open MeasureTheory Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedTrace_holder_add (h g : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) :
    regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value (h + g)) t z =
      regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z + regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value g) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value h (z - t • y) + OAI.Analysis.Normed.Function.Holder.HolderMap.value g (z - t • y))) = _
  simp only [mul_add]
  exact integral_add (integrable_regularizedTrace _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value h).continuous t z)
    (integrable_regularizedTrace _ (OAI.Analysis.Normed.Function.Holder.HolderMap.value g).continuous t z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem regularizedTrace_holder_smul (c : ℝ) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) :
    regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value (c • h)) t z =
      c * regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z := by
  change (∫ y, (boundaryMollifier m).normed volume y *
    (c * OAI.Analysis.Normed.Function.Holder.HolderMap.value h (z - t • y))) = _
  simp only [mul_left_comm _ c]
  exact integral_const_mul c _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def regularizedTraceEvaluation (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun h ↦ regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z
    map_add' := fun h g ↦ regularizedTrace_holder_add h g t z
    map_smul' := fun c h ↦ regularizedTrace_holder_smul c h t z
  } 1 (fun h ↦ by
    change ‖regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z‖ ≤ 1 * ‖h‖
    simpa only [one_mul, Real.norm_eq_abs] using norm_regularizedTrace_le h t z)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem regularizedTraceEvaluation_apply (t : ℝ) (z : (EuclideanSpace ℝ (Fin m))) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    regularizedTraceEvaluation t z h = regularizedTrace (OAI.Analysis.Normed.Function.Holder.HolderMap.value h) t z := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def compactBoundaryLiftEvaluation (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (x : (EuclideanSpace ℝ (Fin m))) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] ℝ :=
  (radialCutoff R x * (inner ℝ e x) ^ 2 / 2) •
    regularizedTraceEvaluation (inner ℝ e x) (normalProjection e x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem compactBoundaryLiftEvaluation_apply (e : (EuclideanSpace ℝ (Fin m))) (R : ℝ) (x : (EuclideanSpace ℝ (Fin m)))
    (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) :
    compactBoundaryLiftEvaluation e R x h = compactBoundaryLift e R h x := by
  simp only [compactBoundaryLiftEvaluation, smul_apply, smul_eq_mul,
    regularizedTraceEvaluation_apply, compactBoundaryLift, regularizedBoundaryLift]
  ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1497

noncomputable section WrapFile1498
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder
variable {m : ℕ} {α R : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundedLiftOpen : Fact (IsOpen (univ : Set (EuclideanSpace ℝ (Fin m)))) := ⟨isOpen_univ⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def globalC2Evaluation (x : (EuclideanSpace ℝ (Fin m))) : GlobalC2Holder m α →L[ℝ] ℝ :=
  LinearMap.mkContinuous {
    toFun := fun W ↦ OAI.Analysis.Normed.Function.Holder.fullValue W x
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
  } 1 (fun W ↦ by
    change ‖OAI.Analysis.Normed.Function.Holder.fullValue W x‖ ≤ 1 * ‖W‖
    simpa only [one_mul] using OAI.Analysis.Normed.Function.Holder.fullValue_norm_le W x)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem globalC2Evaluation_apply (x : (EuclideanSpace ℝ (Fin m))) (W : GlobalC2Holder m α) :
    globalC2Evaluation x W = OAI.Analysis.Normed.Function.Holder.fullValue W x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem globalC2_ext {W V : GlobalC2Holder m α}
    (h : ∀ x, OAI.Analysis.Normed.Function.Holder.fullValue W x = OAI.Analysis.Normed.Function.Holder.fullValue V x) : W = V := by
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.value_injective (by simp)
  apply BoundedContinuousFunction.ext
  intro x
  exact h x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryLift (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) : GlobalC2Holder m α :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundaryLift_value (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) :
    OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  (exists_globalC2Holder_compactBoundaryLift hα hαone e he hR h).choose_spec x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →ₗ[ℝ] GlobalC2Holder m α where
  toFun := boundaryLift hα hαone e he hR
  map_add' := by
    intro h g
    apply globalC2_ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR (h + g)) x =
      OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x + OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR g) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_add]
  map_smul' := by
    intro c h
    apply globalC2_ext
    intro x
    change OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR (c • h)) x =
      c • OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLift hα hαone e he hR h) x
    simp only [boundaryLift_value, ← compactBoundaryLiftEvaluation_apply, map_smul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_boundaryLiftLinear (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) :
    Continuous (boundaryLiftLinear hα hαone e he hR) := by
  apply LinearMap.continuous_of_seq_closed_graph
  intro u h W hu hW
  apply globalC2_ext
  intro x
  have ha := ((globalC2Evaluation (α := α) x).continuous.tendsto W).comp hW
  have hb := ((compactBoundaryLiftEvaluation (α := α) e R x).continuous.tendsto h).comp hu
  have heq : (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n))) =
      (fun n ↦ compactBoundaryLiftEvaluation e R x (u n)) := by
    funext n
    simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply]
    exact boundaryLift_value hα hαone e he hR (u n) x
  change Tendsto (fun n ↦ globalC2Evaluation x (boundaryLiftLinear hα hαone e he hR (u n)))
    atTop (𝓝 (globalC2Evaluation x W)) at ha
  rw [heq] at ha
  have hv := tendsto_nhds_unique ha hb
  simp only [globalC2Evaluation_apply, compactBoundaryLiftEvaluation_apply] at hv
  exact hv.trans (boundaryLift_value hα hαone e he hR h x).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryLiftCLM (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α →L[ℝ] GlobalC2Holder m α :=
  ⟨boundaryLiftLinear hα hαone e he hR, continuous_boundaryLiftLinear hα hαone e he hR⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundaryLiftCLM_value (hα : 0 < α) (hαone : α < 1)
    (e : (EuclideanSpace ℝ (Fin m))) (he : ‖e‖ = 1) (hR : 0 < R) (h : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α) (x : (EuclideanSpace ℝ (Fin m))) :
    OAI.Analysis.Normed.Function.Holder.fullValue (boundaryLiftCLM hα hαone e he hR h) x = compactBoundaryLift e R h x :=
  boundaryLift_value hα hαone e he hR h x

end OAI.Analysis.PDE.Schauder
end
end WrapFile1498

noncomputable section WrapFile1246
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_eq_cellGradient_pairing (u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    fderiv ℝ u x (WithLp.ofLp v) = inner ℝ v (OAI.Analysis.PDE.Variational.cellGradient u x) := by
  have hv : WithLp.ofLp v = ∑ i : Fin (m + 1), v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul]
  simp [PiLp.inner_apply, OAI.Analysis.PDE.Variational.cellGradient, RCLike.inner_apply, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem weakDivergenceEquation_iff_weakFluxEquation
    (Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (H : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m)
    (f : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) :
    WeakDivergenceEquation Ω H f ↔
      WeakFluxEquation volume Ω (fun x => WithLp.ofLp (H x)) f := by
  unfold WeakDivergenceEquation WeakFluxEquation
  simp only [fderiv_eq_cellGradient_pairing]

end OAI.Analysis.PDE.Weak
end
end WrapFile1246

noncomputable section WrapFile1247
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def chartGradientMap (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1)))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartGradientMap_apply (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) (i : Fin (m + 1)) :
    chartGradientMap G x v i = inner ℝ v (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))) := by
  simp [chartGradientMap, real_inner_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_chartGradientMap {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ 1 G) : Continuous (chartGradientMap G) := by
  have hd : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hp : Continuous (fun x => ContinuousLinearMap.pi (fun i : Fin (m + 1) =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))))) :=
    (ContinuousLinearMap.piEquivL ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (fun _ : Fin (m + 1) => ℝ)).continuous.comp
      (by fun_prop)
  unfold chartGradientMap
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cellGradient_comp_chart {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    {u : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ} {x : OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : DifferentiableAt ℝ G x) (hu : DifferentiableAt ℝ u (G x)) :
    OAI.Analysis.PDE.Variational.cellGradient (u ∘ G) x = chartGradientMap G x (OAI.Analysis.PDE.Variational.cellGradient u (G x)) := by
  ext i
  rw [chartGradientMap_apply]
  change fderiv ℝ (u ∘ G) x (Pi.single i 1) = _
  rw [(hu.hasFDerivAt.comp x hG.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  exact fderiv_eq_cellGradient_pairing u (G x)
    (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))) |>.trans (real_inner_comm _ _)

end OAI.Analysis.PDE.Weak
end
end WrapFile1247

noncomputable section WrapFile1248
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ContDiff Topology
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def coordinateTangentMap (T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m) :
    OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).symm.toContinuousLinearMap.comp
    (T.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+1) => ℝ)).toContinuousLinearMap)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateTangentMap_apply (T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m)
    (v : OAI.Analysis.PDE.Variational.CellVectors m) : coordinateTangentMap T v = WithLp.toLp 2 (T (WithLp.ofLp v)) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateTangentMap_comp (T S : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m) :
    coordinateTangentMap (T.comp S) = (coordinateTangentMap T).comp (coordinateTangentMap S) := by
  ext v i
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem coordinateTangentMap_id :
    coordinateTangentMap (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellCoordinates m)) =
      ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Variational.CellVectors m) := by
  ext v i
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartGradientMap_eq_adjoint (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m)
    (x : OAI.Analysis.PDE.Variational.CellCoordinates m) :
    chartGradientMap G x = (coordinateTangentMap (fderiv ℝ G x)).adjoint := by
  ext v i
  rw [chartGradientMap_apply]
  have h := (coordinateTangentMap (fderiv ℝ G x)).adjoint_inner_left (EuclideanSpace.single i 1) v
  simpa [coordinateTangentMap_apply, EuclideanSpace.inner_single_right] using h.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartGradientMap_inverse
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (_ : IsOpen U) (hV : IsOpen V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGU : MapsTo G U V) (hPG : ∀ y ∈ U, P (G y) = y) (hGP : ∀ z ∈ V, G (P z) = z)
    {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (chartGradientMap P (G y)).comp (chartGradientMap G y) = ContinuousLinearMap.id ℝ _ := by
  have he : (fun z => G (P z)) =ᶠ[𝓝 (G y)] id := by
    filter_upwards [hV.mem_nhds (hGU hy)] with z hz
    exact hGP z hz
  have hd := ((hG.differentiable one_ne_zero (P (G y))).hasFDerivAt.comp (G y)
    (hP.differentiable one_ne_zero (G y)).hasFDerivAt).fderiv
  rw [hPG y hy] at hd
  have hJ : (fderiv ℝ G y).comp (fderiv ℝ P (G y)) = ContinuousLinearMap.id ℝ _ := by
    simpa using hd.symm.trans he.fderiv_eq
  rw [chartGradientMap_eq_adjoint, chartGradientMap_eq_adjoint, ← ContinuousLinearMap.adjoint_comp,
    ← coordinateTangentMap_comp, hJ, coordinateTangentMap_id]
  exact ContinuousLinearMap.adjoint_id

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_fderiv_inverse
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (fderiv ℝ P (G y)).comp (fderiv ℝ G y) = ContinuousLinearMap.id ℝ _ := by
  have he : (fun z => P (G z)) =ᶠ[𝓝 y] id := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hPG z hz
  have hd := ((hP.differentiable one_ne_zero (G y)).hasFDerivAt.comp y
    (hG.differentiable one_ne_zero y).hasFDerivAt).fderiv
  simpa using hd.symm.trans he.fderiv_eq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartGradientMap_inverse_other
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (chartGradientMap G y).comp (chartGradientMap P (G y)) = ContinuousLinearMap.id ℝ _ := by
  rw [chartGradientMap_eq_adjoint, chartGradientMap_eq_adjoint, ← ContinuousLinearMap.adjoint_comp,
    ← coordinateTangentMap_comp, chart_fderiv_inverse hU hG hP hPG hy, coordinateTangentMap_id]
  exact ContinuousLinearMap.adjoint_id

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartJacobian_ne_zero
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hPG : ∀ y ∈ U, P (G y) = y) {y : OAI.Analysis.PDE.Variational.CellCoordinates m} (hy : y ∈ U) :
    (fderiv ℝ G y).det ≠ 0 := by
  have hd := congrArg (fun T : OAI.Analysis.PDE.Variational.CellCoordinates m →L[ℝ] OAI.Analysis.PDE.Variational.CellCoordinates m => T.det)
    (chart_fderiv_inverse hU hG hP hPG hy)
  change LinearMap.det ((fderiv ℝ P (G y)).toLinearMap.comp (fderiv ℝ G y).toLinearMap) =
    LinearMap.det LinearMap.id at hd
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  exact right_ne_zero_of_mul_eq_one hd

end OAI.Analysis.PDE.Weak
end
end WrapFile1248

noncomputable section WrapFile1251
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def chartGradientL2 (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) :
    Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) →L[ℝ]
      Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m)) :=
  (zeroExtendL2 volume U hU).comp
    ((fieldMultiplierCLM (μ := volume.restrict U) (chartGradientMap G)
      (continuous_chartGradientMap hG).aestronglyMeasurable
      ((ae_restrict_iff' hU).mpr (Eventually.of_forall hM))).comp
      (boundedComposeL2 (volume.restrict U) volume G hG.continuous.measurable hc hmap))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartGradientL2_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    (u : Lp (OAI.Analysis.PDE.Variational.CellVectors m) 2 (volume : Measure (OAI.Analysis.PDE.Variational.CellCoordinates m))) :
    chartGradientL2 U hU G hG hc hmap hM u =ᵐ[volume]
      U.indicator (fun y => chartGradientMap G y (u (G y))) := by
  let w := boundedComposeL2 (volume.restrict U) volume G hG.continuous.measurable hc hmap u
  let hJ := (continuous_chartGradientMap hG).aestronglyMeasurable (μ := volume.restrict U)
  let hB : ∀ᵐ y ∂volume.restrict U, ‖chartGradientMap G y‖ ≤ M :=
    (ae_restrict_iff' hU).mpr (Eventually.of_forall hM)
  let v := fieldMultiplierCLM (chartGradientMap G) hJ hB w
  have hw := (ae_restrict_iff' hU).mp
    (boundedComposeL2_ae (volume.restrict U) volume G hG.continuous.measurable hc hmap u)
  have hv := (ae_restrict_iff' hU).mp (fieldMultiplierCLM_ae (chartGradientMap G) hJ hB w)
  change zeroExtendL2 volume U hU v =ᵐ[volume] _
  filter_upwards [zeroExtendL2_ae volume U hU v, hw, hv] with y hy hw hv
  rw [hy]
  by_cases hh : y ∈ U
  · simp only [indicator_of_mem hh]
    exact (hv hh).trans (congrArg (chartGradientMap G y) (hw hh))
  · simp only [indicator_of_notMem hh]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def chartH1Pair (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) :
    H1Pair m →L[ℝ] H1Pair m :=
  (chartComposeL2 volume volume U hU G hG.continuous.measurable hc hmap).prodMap
    (chartGradientL2 U hU G hG hc hmap hM)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartH1Pair_value_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) (p : H1Pair m) :
    (chartH1Pair U hU G hG hc hmap hM p).1 =ᵐ[volume] U.indicator (fun y => p.1 (G y)) :=
  chartComposeL2_ae volume volume U hU G hG.continuous.measurable hc hmap p.1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartH1Pair_gradient_ae (U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (hU : MeasurableSet U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ 1 G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M) (p : H1Pair m) :
    (chartH1Pair U hU G hG hc hmap hM p).2 =ᵐ[volume]
      U.indicator (fun y => chartGradientMap G y (p.2 (G y))) :=
  chartGradientL2_ae U hU G hG hc hmap hM p.2

end OAI.Analysis.PDE.Weak
end
end WrapFile1251

noncomputable section WrapFile1249
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_chartGradientMap {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (chartGradientMap G) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hp : ContDiff ℝ ∞ (fun x => ContinuousLinearMap.pi (fun i : Fin (m+1) =>
      innerSL ℝ (WithLp.toLp 2 (fderiv ℝ G x (Pi.single i 1))))) :=
    (ContinuousLinearMap.piEquivL ℝ (OAI.Analysis.PDE.Variational.CellVectors m) (fun _ : Fin (m+1) => ℝ)).contDiff.comp
      (by
        apply contDiff_pi.mpr
        intro i
        exact (innerSL ℝ : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] ℝ).contDiff.comp
          (by fun_prop))
  unfold chartGradientMap
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def chartCoefficient (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) : OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m :=
  w y • (chartGradientMap P (G y)).adjoint.comp
    ((A (G y)).comp (chartGradientMap P (G y)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartCoefficient_form (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    inner ℝ (chartCoefficient A G P w y v) v =
      w y * inner ℝ (A (G y) (chartGradientMap P (G y) v))
        (chartGradientMap P (G y) v) := by
  simp only [chartCoefficient, smul_apply, ContinuousLinearMap.comp_apply,
    real_inner_smul_left]
  rw [ContinuousLinearMap.adjoint_inner_left]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_chartCoefficient
    {A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m}
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m} {w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ}
    (hA : ContDiff ℝ ∞ A) (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ (chartCoefficient A G P w) := by
  have hC := (contDiff_chartGradientMap hP).comp hG
  have hCA : ContDiff ℝ ∞ (fun y => (chartGradientMap P (G y)).adjoint) :=
    (ContinuousLinearMap.adjoint : (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m) ≃ₗᵢ[ℝ]
      (OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)).contDiff.comp hC
  unfold chartCoefficient
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_chartJacobian {G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (fun y => (fderiv ℝ G y).det) :=
  (OAI.Analysis.PDE.Green.contDiff_continuousLinearMap_det (OAI.Analysis.PDE.Variational.CellCoordinates m) ∞).comp
    (hG.fderiv_right (by simp))

end OAI.Analysis.PDE.Weak
end
end WrapFile1249

noncomputable section WrapFile1252
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartH1Pair_smooth
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    (G : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (hG : ContDiff ℝ ∞ G)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    (u ψ : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (hu : ContDiff ℝ ∞ u) (hψ : ContDiff ℝ ∞ ψ)
    (hsu : HasCompactSupport u) (hsψ : HasCompactSupport ψ)
    (hψU : tsupport ψ ⊆ U) (hψG : ∀ y ∈ U, ψ y = u (G y)) :
    chartH1Pair U hU.measurableSet G (hG.of_le (by simp)) hc hmap hM (smoothH1Pair u hu hsu) =
      smoothH1Pair ψ hψ hsψ := by
  have hq : MeasureTheory.QuasiMeasurePreserving G (volume.restrict U) volume :=
    ⟨hG.continuous.aemeasurable, Measure.absolutelyContinuous_of_le_smul hmap⟩
  have hvalue := (ae_restrict_iff' hU.measurableSet).mp
    (hq.ae (smoothH1Pair_value_ae u hu hsu))
  have hgradient := (ae_restrict_iff' hU.measurableSet).mp
    (hq.ae (smoothH1Pair_gradient_ae u hu hsu))
  have hchain (y) (hy : y ∈ U) :
      OAI.Analysis.PDE.Variational.cellGradient ψ y = chartGradientMap G y (OAI.Analysis.PDE.Variational.cellGradient u (G y)) := by
    have he : ψ =ᶠ[𝓝 y] u ∘ G := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact hψG z hz
    have hh := cellGradient_comp_chart (hG.differentiable (by simp) y)
      (hu.differentiable (by simp) (G y))
    have heq : OAI.Analysis.PDE.Variational.cellGradient ψ y = OAI.Analysis.PDE.Variational.cellGradient (u ∘ G) y := by
      ext i
      exact congrArg (fun T => T (Pi.single i 1)) (he.fderiv_eq (𝕜 := ℝ))
    exact heq.trans hh
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [chartH1Pair_value_ae U hU.measurableSet G (hG.of_le (by simp)) hc hmap hM
        (smoothH1Pair u hu hsu), smoothH1Pair_value_ae ψ hψ hsψ, hvalue] with y hy hψy huy
    rw [hy, hψy]
    by_cases hh : y ∈ U
    · rw [indicator_of_mem hh, huy hh, hψG y hh]
    · rw [indicator_of_notMem hh, image_eq_zero_of_notMem_tsupport (fun ht => hh (hψU ht))]
  · apply Lp.ext
    filter_upwards [chartH1Pair_gradient_ae U hU.measurableSet G (hG.of_le (by simp)) hc hmap hM
        (smoothH1Pair u hu hsu), smoothH1Pair_gradient_ae ψ hψ hsψ, hgradient] with y hy hψy huy
    rw [hy, hψy]
    by_cases hh : y ∈ U
    · rw [indicator_of_mem hh, huy hh, hchain y hh]
    · rw [indicator_of_notMem hh]
      ext i
      simp only [PiLp.zero_apply, OAI.Analysis.PDE.Variational.cellGradient_apply,
        fderiv_of_notMem_tsupport ℝ (fun ht => hh (hψU ht)), zero_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem H1Zero.chart_pullback
    {U V Ω : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hΩ : Ω ⊆ V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x)
    {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hmap : Measure.map G (volume.restrict U) ≤ c • volume)
    {M : ℝ} (hM : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M)
    {p : H1Pair m} (hp : p ∈ H1Zero Ω) :
    chartH1Pair U hU.measurableSet G (hG.of_le (by simp)) hc hmap hM p ∈
      H1Zero (U ∩ G ⁻¹' Ω) := by
  have hclosed : IsClosed {q : H1Pair m |
      chartH1Pair U hU.measurableSet G (hG.of_le (by simp)) hc hmap hM q ∈
        H1Zero (U ∩ G ⁻¹' Ω)} :=
    isClosed_closure.preimage (chartH1Pair U hU.measurableSet G (hG.of_le (by simp)) hc hmap hM).continuous
  apply closure_minimal (s := smoothH1Graph Ω) _ hclosed hp
  rintro q ⟨u, hu, hsu, huΩ, rfl⟩
  obtain ⟨ψ, hψ, hsψ, hψU, hψP, _⟩ :=
    exists_compact_chart_test hV hU hUb hP hG hPV hGP u hu hsu (huΩ.trans hΩ)
  have hψG : ∀ y ∈ U, ψ y = u (G y) := by
    intro y hy
    have hh := hψP (G y) (hGU hy)
    rwa [hPG y hy] at hh
  change chartH1Pair U hU.measurableSet G (hG.of_le (by simp)) hc hmap hM (smoothH1Pair u hu hsu) ∈
    H1Zero (U ∩ G ⁻¹' Ω)
  rw [chartH1Pair_smooth hU G hG hc hmap hM u ψ hu hψ hsu hsψ hψU hψG]
  apply smoothH1Pair_mem_H1Zero
  have hsupport : tsupport ψ ⊆ G ⁻¹' tsupport u := by
    apply closure_minimal _ ((isClosed_tsupport u).preimage hG.continuous)
    intro y hy
    have hyU : y ∈ U := hψU (subset_closure hy)
    apply subset_closure
    change u (G y) ≠ 0
    rwa [← hψG y hyU]
  intro y hy
  exact ⟨hψU hy, huΩ (hsupport hy)⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1252

noncomputable section WrapFile1256
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartCoefficient_elliptic
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    (G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ)
    (y : OAI.Analysis.PDE.Variational.CellCoordinates m) {lam c M : ℝ} (hlam : 0 ≤ lam) (hc : 0 ≤ c)
    (hM : 0 < M) (hw : c ≤ w y)
    (hCM : ‖chartGradientMap G y‖ ≤ M)
    (hinv : (chartGradientMap G y).comp (chartGradientMap P (G y)) =
      ContinuousLinearMap.id ℝ _)
    (hA : ∀ v, lam * ‖v‖ ^ 2 ≤ inner ℝ (A (G y) v) v) (v : OAI.Analysis.PDE.Variational.CellVectors m) :
    (c * lam / M^2) * ‖v‖^2 ≤ inner ℝ (chartCoefficient A G P w y v) v := by
  let z := chartGradientMap P (G y) v
  have he : chartGradientMap G y z = v := congrArg (fun T => T v) hinv
  have hn : ‖v‖ ≤ M * ‖z‖ := by
    rw [← he]
    exact (chartGradientMap G y).le_opNorm z |>.trans
      (mul_le_mul_of_nonneg_right hCM (norm_nonneg z))
  have hs : ‖v‖^2 ≤ M^2 * ‖z‖^2 := by nlinarith [norm_nonneg v, norm_nonneg z]
  have hcz : c * lam * ‖z‖^2 ≤ w y * inner ℝ (A (G y) z) z := by
    calc
      c * lam * ‖z‖^2 = c * (lam * ‖z‖^2) := by ring
      _ ≤ c * inner ℝ (A (G y) z) z := mul_le_mul_of_nonneg_left (hA z) hc
      _ ≤ w y * inner ℝ (A (G y) z) z :=
        mul_le_mul_of_nonneg_right hw ((mul_nonneg hlam (sq_nonneg _)).trans (hA z))
  rw [chartCoefficient_form]
  calc
    (c * lam / M^2) * ‖v‖^2 = (c * lam * ‖v‖^2) / M^2 := by ring
    _ ≤ (c * lam * (M^2 * ‖z‖^2)) / M^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (mul_nonneg hc hlam)) (sq_nonneg M)
    _ = c * lam * ‖z‖^2 := by field_simp
    _ ≤ w y * inner ℝ (A (G y) z) z := hcz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_smooth_positive_chartWeight
    {U : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hPG : ∀ y ∈ U, P (G y) = y)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) :
    ∃ (W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (c : ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ w ∧ 0 < c ∧
      (∀ y ∈ W, c ≤ w y ∧ w y = |(fderiv ℝ G y).det|) := by
  have hd := contDiff_chartJacobian hG
  have hn := chartJacobian_ne_zero hU (hG.of_le (by simp)) (hP.of_le (by simp)) hPG hx
  rcases lt_or_gt_of_ne hn with hn | hn
  · let c := -(fderiv ℝ G x).det / 2
    let W := U ∩ {y | (fderiv ℝ G y).det < -c}
    refine ⟨W, fun y => -(fderiv ℝ G y).det, c, hU.inter (isOpen_lt hd.continuous continuous_const),
      ⟨hx, ?_⟩, inter_subset_left, hd.neg, ?_, ?_⟩
    · dsimp [c]; linarith
    · dsimp [c]; linarith
    · intro y hy
      have hc : 0 < c := by dsimp [c]; linarith
      have hdy : (fderiv ℝ G y).det < -c := hy.2
      refine ⟨by dsimp only; linarith, ?_⟩
      rw [abs_of_neg (show (fderiv ℝ G y).det < 0 by linarith)]
  · let c := (fderiv ℝ G x).det / 2
    let W := U ∩ {y | c < (fderiv ℝ G y).det}
    refine ⟨W, fun y => (fderiv ℝ G y).det, c, hU.inter (isOpen_lt (continuous_const : Continuous fun _ => (_ : ℝ)) hd.continuous),
      ⟨hx, ?_⟩, inter_subset_left, hd, ?_, ?_⟩
    · dsimp [c]; linarith
    · dsimp [c]; linarith
    · intro y hy
      have hc : 0 < c := by dsimp [c]; linarith
      refine ⟨le_of_lt hy.2, (abs_of_pos (show 0 < (fderiv ℝ G y).det from hc.trans hy.2)).symm⟩

end OAI.Analysis.PDE.Weak
end
end WrapFile1256

noncomputable section WrapFile1254
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chartH1Pullback
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U) (hV : IsOpen V)
    (hUb : Bornology.IsBounded U) (hVb : Bornology.IsBounded V)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPV : MapsTo P V U)
    (hPG : ∀ x ∈ U, P (G x) = x) (hGP : ∀ x ∈ V, G (P x) = x) :
    ∃ T : H1Pair m →L[ℝ] H1Pair m,
      (∀ p, (T p).1 =ᵐ[volume] U.indicator (fun y => p.1 (G y))) ∧
      (∀ p, (T p).2 =ᵐ[volume]
        U.indicator (fun y => chartGradientMap G y (p.2 (G y)))) ∧
      (∀ Ω ⊆ V, ∀ p ∈ H1Zero Ω, T p ∈ H1Zero (U ∩ G ⁻¹' Ω)) := by
  have hUc : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure
  have hVc : IsCompact (closure V) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hVb.closure
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by simp)
  have hP1 : ContDiff ℝ 1 P := hP.of_le (by simp)
  have hd : Continuous (fun y => (fderiv ℝ P y).det) :=
    ContinuousLinearMap.continuous_det.comp (hP1.continuous_fderiv (by norm_num))
  obtain ⟨C, hC⟩ := hVc.exists_bound_of_continuousOn hd.continuousOn
  obtain ⟨M, hM⟩ := hUc.exists_bound_of_continuousOn
    (continuous_chartGradientMap hG1).continuousOn
  have hmap : Measure.map G (volume.restrict U) ≤ ENNReal.ofReal C • volume := by
    apply chart_map_measure_le_of_fderiv volume hU hV hG.continuous
      (hP.differentiable (by simp)) hGU hPV hPG hGP
    intro y hy
    simpa only [Real.norm_eq_abs] using hC y (subset_closure hy)
  have hb : ∀ y ∈ U, ‖chartGradientMap G y‖ ≤ M :=
    fun y hy => hM y (subset_closure hy)
  refine ⟨chartH1Pair U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb,
    ?_, ?_, ?_⟩
  · exact chartH1Pair_value_ae U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb
  · exact chartH1Pair_gradient_ae U hU.measurableSet G hG1 ENNReal.ofReal_ne_top hmap hb
  · intro Ω hΩ p hp
    exact OAI.Analysis.PDE.Weak.H1Zero.chart_pullback hU hV hUb hΩ hG hP hGU hPV hPG hGP
      ENNReal.ofReal_ne_top hmap hb hp

end OAI.Analysis.PDE.Weak
end
end WrapFile1254

noncomputable section WrapFile1257
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Weak

open OAI.Analysis.PDE.Variational

variable {m : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_local_ellipticity
    {U V : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)} (hU : IsOpen U)
    {G P : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellCoordinates m}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hGU : MapsTo G U V) (hPG : ∀ y ∈ U, P (G y) = y)
    (A : OAI.Analysis.PDE.Variational.CellCoordinates m → OAI.Analysis.PDE.Variational.CellVectors m →L[ℝ] OAI.Analysis.PDE.Variational.CellVectors m)
    {lam : ℝ} (hlam : 0 < lam)
    (hell : ∀ z ∈ V, ∀ v, lam * ‖v‖^2 ≤ inner ℝ (A z v) v)
    {x : OAI.Analysis.PDE.Variational.CellCoordinates m} (hx : x ∈ U) :
    ∃ (W : Set (OAI.Analysis.PDE.Variational.CellCoordinates m)) (w : OAI.Analysis.PDE.Variational.CellCoordinates m → ℝ) (lam' : ℝ),
      IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧ ContDiff ℝ ∞ w ∧ 0 < lam' ∧
      (∀ y ∈ W, w y = |(fderiv ℝ G y).det|) ∧
      (∀ y ∈ W, ∀ v, lam' * ‖v‖^2 ≤ inner ℝ (chartCoefficient A G P w y v) v) := by
  obtain ⟨W, w, c, hW, hxW, hWU, hw, hc, hwc⟩ :=
    exists_smooth_positive_chartWeight hU hG hP hPG hx
  let M := ‖chartGradientMap G x‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let W' := W ∩ {y | ‖chartGradientMap G y‖ < M}
  refine ⟨W', w, c * lam / M^2,
    hW.inter (isOpen_lt (continuous_chartGradientMap (hG.of_le (by simp))).norm continuous_const),
    ⟨hxW, by dsimp [M]; linarith⟩, inter_subset_left.trans hWU, hw,
    div_pos (mul_pos hc hlam) (sq_pos_of_pos hM), ?_, ?_⟩
  · intro y hy
    exact (hwc y hy.1).2
  · intro y hy v
    exact chartCoefficient_elliptic A G P w y hlam.le hc.le hM (hwc y hy.1).1
      (le_of_lt hy.2) (chartGradientMap_inverse_other hU (hG.of_le (by simp))
        (hP.of_le (by simp)) hPG (hWU hy.1)) (hell _ (hGU (hWU hy.1))) v

end OAI.Analysis.PDE.Weak
end
end WrapFile1257

noncomputable section WrapFile1027
open Set Metric
open scoped Topology

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_boundaryFieldFactor {P : Type*} [TopologicalSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    Continuous (fun p ↦ boundaryFieldFactor r (z p) (e p)) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ r)) :=
    (hD.fderiv_right (m := 0) (by norm_num)).continuous
  have hν : Continuous (fun p ↦ covectorNormal (fderiv ℝ r (z p))) := by
    rw [continuous_iff_continuousAt]
    intro p
    exact continuousAt_covectorNormal (hD.continuous.comp hz).continuousAt (hreg p)
  exact (((hD2.comp hz).clm_apply hν).clm_apply he).div (hD.continuous.comp hz).norm
    (fun p ↦ norm_ne_zero_iff.mpr (hreg p))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_boundary_quadratic
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, r (z p) = 0 → fderiv ℝ r (z p) (e p) = 0 →
      ∀ y, ‖y - z p‖ ≤ 1 → r y = 0 →
        |affineDerivative r (boundaryFieldTranslation r (z p) (e p))
          (boundaryFieldLinear r (z p) (e p)) y| ≤ C * ‖y - z p‖ ^ 2 := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hRot := continuous_boundaryRotation hr2 hz he hreg
  have hA : Continuous (fun p ↦ boundaryFieldLinear r (z p) (e p)) :=
    continuous_realMatrixAction.comp (continuous_realRepresentation hRot)
  have htrans : Continuous (fun p ↦ boundaryFieldTranslation r (z p) (e p)) :=
    he.sub (hA.clm_apply hz)
  obtain ⟨R₀, hR₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hz.norm.continuousOn
  let R := max R₀ 0 + 2
  let W := closedBall (0 : CoordinateSpace n 4) R
  have hW : IsCompact W := isCompact_closedBall _ _
  have hball : ∀ p, closedBall (z p) 1 ⊆ W := by
    intro p y hy
    have hzR : ‖z p‖ ≤ R₀ := hR₀ (mem_image_of_mem _ (mem_univ p))
    have hyz : ‖y - z p‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hy
    have hn : ‖y‖ ≤ ‖y - z p‖ + ‖z p‖ := by simpa only [sub_add_cancel] using norm_add_le (y - z p) (z p)
    change dist y 0 ≤ R
    rw [dist_zero_right]
    dsimp [R]
    linarith [le_max_left R₀ 0]
  obtain ⟨D, hD, hDf⟩ := exists_compact_family_affine_hessian_bound hr htrans hA hW
  have hD2 : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ r) x‖) :=
    (((hr2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous).norm
  obtain ⟨B₀, hB₀⟩ := hW.bddAbove_image hD2.continuousOn
  let B := max B₀ 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hDr : ∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ r) y‖ ≤ B := by
    intro y hy
    have h := hB₀ (mem_image_of_mem _ hy)
    exact h.trans (by dsimp [B]; linarith [le_max_left B₀ 0])
  have hfac := continuous_boundaryFieldFactor hr2 hz he hreg
  obtain ⟨L₀, hL₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hfac.abs.continuousOn
  let L := max L₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hfactor : ∀ p, |boundaryFieldFactor r (z p) (e p)| ≤ L := by
    intro p
    have h := hL₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [L]; linarith [le_max_left L₀ 0])
  refine ⟨D + L * B, by positivity, ?_⟩
  intro p hrp hep y hy hry
  have hfx : affineDerivative r (boundaryFieldTranslation r (z p) (e p))
      (boundaryFieldLinear r (z p) (e p)) (z p) = 0 := by
    simpa only [affineDerivative, boundaryFieldTranslation, sub_add_cancel] using hep
  apply quadratic_level_set_bound_from_data
    (contDiff_affineDerivative hr (by norm_num) _ _) hr2 hfx hrp
    (boundaryField_first_jet hr2 (hreg p) (e p)) hL.le hD.le hB.le (by norm_num)
    (hfactor p) (fun t ht ↦ hDf p t (hball p ht)) (fun t ht ↦ hDr t (hball p ht)) y
    (by simpa only [mem_closedBall, dist_eq_norm] using hy) hry

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1027

noncomputable section WrapFile1030
open Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder Matrix InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_family_mixed_hessian_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ} (hn : 1 ≤ n)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hcenter : ∀ p, r (z p) = 0) {b B G κ r₀ : ℝ}
    (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ p, fderiv ℝ r (z p) (e p) = 0 →
        |fderiv ℝ (fderiv ℝ u) (z p) (covectorNormal (fderiv ℝ r (z p))) (e p)| ≤ M := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  let K : Set (CoordinateSpace n 4) :=
    (fun p : P × CoordinateSpace n 4 ↦ z p.1 + p.2) ''
      (univ ×ˢ closedBall 0 1) ∩ {x | r x ≤ 0}
  have hK : IsCompact K :=
    (((isCompact_univ : IsCompact (univ : Set P)).prod (isCompact_closedBall 0 1)).image
      ((hz.comp continuous_fst).add continuous_snd)).inter_right
        (isClosed_le hr.continuous continuous_const)
  have hKm (p : P) (y : CoordinateSpace n 4) (hy : r y ≤ 0) (hball : ‖y - z p‖ ≤ 1) :
      y ∈ K := by
    refine ⟨⟨(p, y - z p), ⟨mem_univ p, ?_⟩, ?_⟩, hy⟩
    · simpa only [mem_closedBall, dist_zero_right] using hball
    · dsimp
      abel
  have hregp := fun p ↦ hreg (z p) (hcenter p)
  let R : P → Matrix (Fin n) (Fin n) Q := fun p ↦ boundaryRotation r (z p) (e p)
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ boundaryFieldLinear r (z p) (e p)
  let t : P → CoordinateSpace n 4 := fun p ↦ boundaryFieldTranslation r (z p) (e p)
  have hR : Continuous R := continuous_boundaryRotation hr2 hz he hregp
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  have ht : Continuous t := he.sub (hA.clm_apply hz)
  have hskew : ∀ p, (R p)ᴴ = -R p := fun p ↦ (adaptedRotation_spec (hregp p) _ _).1
  obtain ⟨C, hC, hforce⟩ := exists_compact_family_rigid_forcing hB₀ hF ht hR hskew hK hκ
  obtain ⟨D, hD, hquad⟩ := exists_compact_boundary_quadratic hr hz he hregp
  obtain ⟨L, hL, hsize⟩ := exists_compact_family_affine_size_bound ht hA hK
  have hnorm : Continuous (fun p ↦ ‖fderiv ℝ r (z p)‖) :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).continuous.comp hz).norm
  obtain ⟨N₀, hN₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hnorm.continuousOn
  let N := max N₀ 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hNbound : ∀ p, ‖fderiv ℝ r (z p)‖ ≤ N := by
    intro p
    have h := hN₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [N]; linarith [le_max_left N₀ 0])
  have hB : 0 ≤ B := hb.trans hbB
  let c := (C + 8 * (B * D + G * L)) / r₀
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * N, mul_pos hc hN, ?_⟩
  intro u hu huz hub hug hup hutr hueq p hep
  let x := z p
  let ν := covectorNormal (fderiv ℝ r x)
  have hnear (y : CoordinateSpace n 4) :
      ∀ᶠ w in 𝓝 y, r w < 0 → w ∈ {x | r x ≤ 0} :=
    Eventually.of_forall fun _ hw ↦ hw.le
  obtain ⟨a, hba, haB, hfac⟩ := boundary_gradient_factor_of_barriers
    (hu.differentiable (by norm_num) x) (hr2.differentiable (by norm_num) x)
    (huz x (hcenter p)) (hcenter p) (hregp p) hb hbB hub (hnear x)
  have hnormal : fderiv ℝ r x ν = ‖fderiv ℝ r x‖ := by
    have h := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l ν)
      (covectorNormal_form (hregp p))
    simpa [ν, x, innerSL_apply_apply, covectorNormal_unit (hregp p)] using h
  have hrot : fderiv ℝ r x (A p ν) = 0 := (adaptedRotation_jet (hregp p) _ _).1
  have hneg : fderiv ℝ r x (-ν) < 0 := by
    rw [map_neg, hnormal]
    exact neg_neg_of_pos (norm_pos_iff.mpr (hregp p))
  have hrotneg : fderiv ℝ r x (A p (-ν)) = 0 := by rw [map_neg, map_neg, hrot, neg_zero]
  have hboundary : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |affineDerivative u (e p - A p x) (A p) y| ≤ B * D * ‖y - x‖ ^ 2 := by
    intro y hy hyx hry
    have hbnd := affineDerivative_abs_le_of_barriers (e p - A p x) (A p)
      (hu.differentiable (by norm_num) y) (hr2.differentiable (by norm_num) y)
      (huz y hry) hry (hreg y hry) hb hbB hub (hnear y)
    have hq := hquad p (hcenter p) hep y hyx hry
    exact hbnd.trans (by simpa only [x, A, boundaryFieldTranslation, mul_assoc] using
      mul_le_mul_of_nonneg_left hq hB)
  have hforcing : ∀ y ∈ interior {x | r x ≤ 0}, ‖y - x‖ ≤ 1 →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y))
        (affineDerivative u (e p - A p x) (A p)) y| ≤
        C * OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) y) 1 := by
    intro y hy hyball
    have heq : (fun w ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun v ↦ B₀ v + u v) w)) =ᶠ[𝓝 y] F := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
      exact hueq w hw
    exact hforce p u hu y (hKm p y (interior_subset (s := {x | r x ≤ 0}) hy) hyball)
      (hup y hy) (hutr y hy) heq
  have h := boundary_mixed_hessian_centered hn (mul_nonneg hB hD.le) (mul_nonneg hG hL.le)
    hC.le hr₀ hu hr2 (hcenter p) hfac hep hrotneg hneg hup hconvex hforcing hboundary
    (fun y hy hyball ↦ hsize u G hG (fun w hw ↦ hug w hw.2) p y (hKm p y hy hyball))
  have hbound : |fderiv ℝ (fderiv ℝ u) x ν (e p)| ≤ c * ‖fderiv ℝ r x‖ := by
    have hnormal' : fderiv ℝ r (z p) ν = ‖fderiv ℝ r (z p)‖ := hnormal
    simpa only [x, map_neg, neg_apply, abs_neg, hnormal', neg_mul_neg, c] using h
  exact hbound.trans (mul_le_mul_of_nonneg_left (hNbound p) hc.le)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1030

noncomputable section WrapFile1031
open Set Metric
open scoped Topology ComplexOrder MatrixOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem linear_bound_on_kernel_of_unit_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l g : E →L[ℝ] ℝ) {C : ℝ}
    (h : ∀ v, g v = 0 → ‖v‖ ≤ 1 → |l v| ≤ C) :
    ∀ v, g v = 0 → |l v| ≤ C * ‖v‖ := by
  intro v hv
  by_cases hz : v = 0
  · simp [hz]
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hz
  let w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, hn.ne']
  have hgw : g w = 0 := by simp [w, hv]
  have hb := h w hgw hw.le
  have heq : l v = ‖v‖ * l w := by
    simp only [w, map_smul, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
  rw [heq, abs_mul, abs_of_pos hn]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb hn.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_mixed_hessian_bound {n : ℕ} (hn : 1 ≤ n)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact {x | r x ≤ 0}) (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B G κ r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖ := by
  let S := {x | r x = 0}
  have hS : IsCompact S := hK.of_isClosed_subset
    (isClosed_eq hr.continuous continuous_const) (fun _ hx ↦ le_of_eq hx)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let P := S × closedBall (0 : CoordinateSpace n 4) 1
  let z : P → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e : P → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e := continuous_subtype_val.comp continuous_snd
  have hcenter : ∀ p, r (z p) = 0 := fun p ↦ p.1.2
  obtain ⟨M, hM, hbound⟩ := compact_family_mixed_hessian_bound hn hr hB₀ hF hreg
    hz he hcenter hb hbB hG hκ hr₀ hconvex
  refine ⟨M, hM, ?_⟩
  intro u hu huz hub hug hup hutr hueq x hx
  apply linear_bound_on_kernel_of_unit_ball (fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)))
    (fderiv ℝ r x)
  intro v hv hnv
  have hv' : v ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using hnv
  exact hbound u hu huz hub hug hup hutr hueq (⟨x, hx⟩, ⟨v, hv'⟩) hv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1031

noncomputable section WrapFile1037
open Set Filter
open scoped Topology InnerProductSpace ComplexOrder MatrixOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_second_derivative_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C := by
  have hc : Continuous (fun x ↦ ‖fderiv ℝ (fderiv ℝ f) x‖) :=
    (((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous).norm
  obtain ⟨C, hC⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨max C 0 + 1, by positivity, ?_⟩
  intro x hx
  exact (hC (mem_image_of_mem _ hx)).trans (by linarith [le_max_left C 0])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_hessian_bound_from_mixed_of_fixed_bounds {n : ℕ}
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 2 B₀)
    {K₀ Kᵣ : ℝ} (hK₀ : 0 < K₀) (hKᵣ : 0 < Kᵣ)
    (hD₀ : ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ B₀) x‖ ≤ K₀)
    (hDᵣ : ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ r) x‖ ≤ Kᵣ)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ M F : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hbase : ∀ x, r x = 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x = 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 2 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖) →
      (∀ x, r x = 0 →
        |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)| ≤ F) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hB : 0 ≤ B := hb.le.trans hbB
  obtain ⟨C, hC, hfull⟩ := full_hessian_bound_of_tangential_data n
    (K₀ + B * Kᵣ) (K₀ + M) (b * r₀) F
    (show 0 ≤ K₀ + B * Kᵣ by positivity) (show 0 ≤ K₀ + M by positivity)
    (mul_pos hb hr₀)
  refine ⟨C, hC, ?_⟩
  intro u hu huz hub hum hud x hx
  let ν := covectorNormal (fderiv ℝ r x)
  have hg := hreg x hx
  have hν : ‖ν‖ = 1 := covectorNormal_unit hg
  have hnormal : fderiv ℝ r x = ‖fderiv ℝ r x‖ • innerSL ℝ ν := covectorNormal_form hg
  have hzero : ∀ᶠ y in 𝓝 x, r y = r x → u y = 0 :=
    Eventually.of_forall (fun y hy ↦ huz y (hy.trans hx))
  obtain ⟨a, hba, haB, hfactor⟩ := boundary_gradient_factor_of_barriers (K := {y | r y ≤ 0})
    (hu.differentiable (by norm_num) x) (hr.differentiable (by norm_num) x)
    (huz x hx) hx hg hb.le hbB (fun y (hy : y ∈ {y | r y ≤ 0}) ↦ hub y hy)
    (Eventually.of_forall (fun y hy ↦ show y ∈ {y | r y ≤ 0} from hy.le))
  have htangent : ∀ v, ⟪ν, v⟫_ℝ = 0 → fderiv ℝ r x v = 0 := by
    intro v hv
    have he := congrArg (fun l : CoordinateSpace (n + 1) 4 →L[ℝ] ℝ ↦ l v) hnormal
    simpa only [smul_apply, innerSL_apply_apply, smul_eq_mul, hv, mul_zero] using he
  apply hfull _ x ν (hB₀.add hu).contDiffAt hν
  · intro v w hv hw
    have ht := boundary_tangent_hessian_bound hB₀ hr hu hg hzero hfactor
      (hb.le.trans hba) haB (htangent v hv) (htangent w hw)
    exact ht.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (add_le_add (hD₀ x hx) (mul_le_mul_of_nonneg_left (hDᵣ x hx) hB))
        (norm_nonneg v)) (norm_nonneg w))
  · intro v hv
    rw [second_fderiv_add hB₀ hu]
    simp only [add_apply]
    calc
      |fderiv ℝ (fderiv ℝ B₀) x ν v + fderiv ℝ (fderiv ℝ u) x ν v| ≤
          |fderiv ℝ (fderiv ℝ B₀) x ν v| + |fderiv ℝ (fderiv ℝ u) x ν v| := abs_add_le _ _
      _ ≤ K₀ * ‖v‖ + M * ‖v‖ := add_le_add
        ((bilinear_abs_le _ ν v).trans (by
          rw [hν, mul_one]
          exact mul_le_mul_of_nonneg_right (hD₀ x hx) (norm_nonneg v)))
        (hum x hx v (htangent v hv))
      _ = (K₀ + M) * ‖v‖ := (add_mul _ _ _).symm
  · intro z hz
    exact boundary_quaternionHessian_coercive hB₀ hr hu hg hzero hfactor hnormal
      hb.le hba hr₀.le (hbase x hx) (hconvex x hx) z hz
  · exact hud x hx

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundary_hessian_bound_from_mixed {n : ℕ}
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 2 B₀) (hK : IsCompact {x | r x ≤ 0})
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ M F : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀) (hM : 0 ≤ M)
    (hbase : ∀ x, r x = 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x = 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 2 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖) →
      (∀ x, r x = 0 →
        |OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)| ≤ F) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hS : IsCompact {x | r x = 0} := hK.of_isClosed_subset
    (isClosed_eq hr.continuous continuous_const) (fun _ hx ↦ le_of_eq hx)
  obtain ⟨K₀, hK₀, hD₀⟩ := exists_compact_second_derivative_bound hB₀ hS
  obtain ⟨Kᵣ, hKᵣ, hDᵣ⟩ := exists_compact_second_derivative_bound hr hS
  exact boundary_hessian_bound_from_mixed_of_fixed_bounds hr hB₀ hK₀ hKᵣ hD₀ hDᵣ
    hreg hb hbB hr₀ hM hbase hconvex

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1037

noncomputable section WrapFile1033
open Set Filter Metric
open scoped Topology ComplexOrder MatrixOrder Matrix InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_family_mixed_hessian_bound_bounded_density
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n : ℕ} (hn : 1 ≤ n)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hcenter : ∀ p, r (z p) = 0) {b B G κ r₀ L₀ : ℝ}
    (hL₀ : 0 ≤ L₀) (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₀) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ p, fderiv ℝ r (z p) (e p) = 0 →
        |fderiv ℝ (fderiv ℝ u) (z p) (covectorNormal (fderiv ℝ r (z p))) (e p)| ≤ M := by
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  let K : Set (CoordinateSpace n 4) :=
    (fun p : P × CoordinateSpace n 4 ↦ z p.1 + p.2) ''
      (univ ×ˢ closedBall 0 1) ∩ {x | r x ≤ 0}
  have hK : IsCompact K :=
    (((isCompact_univ : IsCompact (univ : Set P)).prod (isCompact_closedBall 0 1)).image
      ((hz.comp continuous_fst).add continuous_snd)).inter_right
        (isClosed_le hr.continuous continuous_const)
  have hKm (p : P) (y : CoordinateSpace n 4) (hy : r y ≤ 0) (hball : ‖y - z p‖ ≤ 1) :
      y ∈ K := by
    refine ⟨⟨(p, y - z p), ⟨mem_univ p, ?_⟩, ?_⟩, hy⟩
    · simpa only [mem_closedBall, dist_zero_right] using hball
    · dsimp
      abel
  have hregp := fun p ↦ hreg (z p) (hcenter p)
  let R : P → Matrix (Fin n) (Fin n) Q := fun p ↦ boundaryRotation r (z p) (e p)
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ boundaryFieldLinear r (z p) (e p)
  let t : P → CoordinateSpace n 4 := fun p ↦ boundaryFieldTranslation r (z p) (e p)
  have hR : Continuous R := continuous_boundaryRotation hr2 hz he hregp
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  have ht : Continuous t := he.sub (hA.clm_apply hz)
  have hskew : ∀ p, (R p)ᴴ = -R p := fun p ↦ (adaptedRotation_spec (hregp p) _ _).1
  obtain ⟨C, hC, hforce⟩ := exists_bounded_density_rigid_forcing hB₀ ht hR hskew hK hκ hL₀
  obtain ⟨D, hD, hquad⟩ := exists_compact_boundary_quadratic hr hz he hregp
  obtain ⟨L, hL, hsize⟩ := exists_compact_family_affine_size_bound ht hA hK
  have hnorm : Continuous (fun p ↦ ‖fderiv ℝ r (z p)‖) :=
    ((hr2.fderiv_right (m := 1) (by norm_num)).continuous.comp hz).norm
  obtain ⟨N₀, hN₀⟩ := (isCompact_univ : IsCompact (univ : Set P)).bddAbove_image hnorm.continuousOn
  let N := max N₀ 0 + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hNbound : ∀ p, ‖fderiv ℝ r (z p)‖ ≤ N := by
    intro p
    have h := hN₀ (mem_image_of_mem _ (mem_univ p))
    exact h.trans (by dsimp [N]; linarith [le_max_left N₀ 0])
  have hB : 0 ≤ B := hb.trans hbB
  let c := (C + 8 * (B * D + G * L)) / r₀
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * N, mul_pos hc hN, ?_⟩
  intro F hF hFL u hu huz hub hug hup hutr hueq p hep
  let x := z p
  let ν := covectorNormal (fderiv ℝ r x)
  have hnear (y : CoordinateSpace n 4) :
      ∀ᶠ w in 𝓝 y, r w < 0 → w ∈ {x | r x ≤ 0} :=
    Eventually.of_forall fun _ hw ↦ hw.le
  obtain ⟨a, hba, haB, hfac⟩ := boundary_gradient_factor_of_barriers
    (hu.differentiable (by norm_num) x) (hr2.differentiable (by norm_num) x)
    (huz x (hcenter p)) (hcenter p) (hregp p) hb hbB hub (hnear x)
  have hnormal : fderiv ℝ r x ν = ‖fderiv ℝ r x‖ := by
    have h := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l ν)
      (covectorNormal_form (hregp p))
    simpa [ν, x, innerSL_apply_apply, covectorNormal_unit (hregp p)] using h
  have hrot : fderiv ℝ r x (A p ν) = 0 := (adaptedRotation_jet (hregp p) _ _).1
  have hneg : fderiv ℝ r x (-ν) < 0 := by
    rw [map_neg, hnormal]
    exact neg_neg_of_pos (norm_pos_iff.mpr (hregp p))
  have hrotneg : fderiv ℝ r x (A p (-ν)) = 0 := by rw [map_neg, map_neg, hrot, neg_zero]
  have hboundary : ∀ y, r y ≤ 0 → ‖y - x‖ ≤ 1 → r y = 0 →
      |affineDerivative u (e p - A p x) (A p) y| ≤ B * D * ‖y - x‖ ^ 2 := by
    intro y hy hyx hry
    have hbnd := affineDerivative_abs_le_of_barriers (e p - A p x) (A p)
      (hu.differentiable (by norm_num) y) (hr2.differentiable (by norm_num) y)
      (huz y hry) hry (hreg y hry) hb hbB hub (hnear y)
    have hq := hquad p (hcenter p) hep y hyx hry
    exact hbnd.trans (by simpa only [x, A, boundaryFieldTranslation, mul_assoc] using
      mul_le_mul_of_nonneg_left hq hB)
  have hforcing : ∀ y ∈ interior {x | r x ≤ 0}, ‖y - x‖ ≤ 1 →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y))
        (affineDerivative u (e p - A p x) (A p)) y| ≤
        C * OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) y) 1 := by
    intro y hy hyball
    have heq : (fun w ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun v ↦ B₀ v + u v) w)) =ᶠ[𝓝 y] F := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
      exact hueq w hw
    exact hforce F hF (fun w hw ↦ hFL w hw.2) p u hu y (hKm p y (interior_subset (s := {x | r x ≤ 0}) hy) hyball)
      (hup y hy) (hutr y hy) heq
  have h := boundary_mixed_hessian_centered hn (mul_nonneg hB hD.le) (mul_nonneg hG hL.le)
    hC.le hr₀ hu hr2 (hcenter p) hfac hep hrotneg hneg hup hconvex hforcing hboundary
    (fun y hy hyball ↦ hsize u G hG (fun w hw ↦ hug w hw.2) p y (hKm p y hy hyball))
  have hbound : |fderiv ℝ (fderiv ℝ u) x ν (e p)| ≤ c * ‖fderiv ℝ r x‖ := by
    have hnormal' : fderiv ℝ r (z p) ν = ‖fderiv ℝ r (z p)‖ := hnormal
    simpa only [x, map_neg, neg_apply, abs_neg, hnormal', neg_mul_neg, c] using h
  exact hbound.trans (mul_le_mul_of_nonneg_left (hNbound p) hc.le)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1033

noncomputable section WrapFile1035
open Set Metric Module
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_mixed_hessian_bound_lattice {n : ℕ} (hn : 1 ≤ n)
    (split : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hrper : LatticePeriodic split lat r)
    (hbounded : ∀ x, r x ≤ 0 → (split x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B G κ r₀ : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic split lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖ := by
  let K := latticeSublevelCell split lat C r
  let S := K ∩ {x | r x = 0}
  have hK : IsCompact K := isCompact_latticeSublevelCell split lat hC hr.continuous
  have hS : IsCompact S := hK.inter_right (isClosed_eq hr.continuous continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := S × closedBall (0 : CoordinateSpace n 4) 1
  let z : T → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e : T → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e := continuous_subtype_val.comp continuous_snd
  have hcenter : ∀ p, r (z p) = 0 := fun p ↦ p.1.2.2
  obtain ⟨M, hM, hbound⟩ := compact_family_mixed_hessian_bound hn hr hB₀ hF hreg
    hz he hcenter hb hbB hG hκ hr₀ hconvex
  refine ⟨M, hM, ?_⟩
  intro u hu huper huz hub hug hup hutr hueq x hx
  let y := latticeRepresentative split lat x
  have hy : y ∈ S := ⟨latticeRepresentative_mem_sublevelCell split lat hrper hbounded hx.le,
    by change r (latticeRepresentative split lat x) = 0; rw [hrper.representative, hx]⟩
  have hDr : fderiv ℝ r y = fderiv ℝ r x := hrper.fderiv.representative x
  have hD2u : fderiv ℝ (fderiv ℝ u) y = fderiv ℝ (fderiv ℝ u) x :=
    huper.fderiv.fderiv.representative x
  apply linear_bound_on_kernel_of_unit_ball (fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)))
    (fderiv ℝ r x)
  intro v hv hnv
  have hv' : v ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using hnv
  have h := hbound u hu huz hub hug hup hutr hueq (⟨y, hy⟩, ⟨v, hv'⟩)
  change fderiv ℝ r y v = 0 →
    |fderiv ℝ (fderiv ℝ u) y (covectorNormal (fderiv ℝ r y)) v| ≤ M at h
  rw [hDr, hD2u] at h
  exact h hv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1035

noncomputable section WrapFile1536
open Set
open scoped Topology Matrix ComplexOrder

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_boundary_hessian_bound_from_barriers {n : ℕ}
    {r B₀ F : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact {x | r x ≤ 0}) (hKne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    {b B r₀ : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x = 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x ≤ 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  have hci : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef :=
    fun x hx ↦ hconvex x (interior_subset (s := {x | r x ≤ 0}) hx)
  obtain ⟨G, hG, hgrad⟩ := uniform_gradient_bound_from_barriers hn hr2 hB₀ hF hK hKne
    hreg hFpos hb.le hbB hr₀ hci
  obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hKne hF.continuous.continuousOn
  obtain ⟨U, hU, hFU⟩ := exists_compact_norm_bound hF.continuous hK
  let κ := F y / (2 * (U ^ 2 + 1))
  have hκ : 0 < κ := div_pos (hFpos y hy) (by positivity)
  obtain ⟨M, hM, hmix⟩ := uniform_mixed_hessian_bound hn hr hB₀ hF hK hreg
    hb.le hbB hG.le hκ hr₀ hci
  obtain ⟨C, hC, hfull⟩ := boundary_hessian_bound_from_mixed hr2 hB2 hK hreg
    hb hbB hr₀ hM.le (F := U) hbase (fun x hx ↦ hconvex x hx.le)
  refine ⟨C, hC, ?_⟩
  intro u hu huz hub hup hueq
  have hgr := hgrad u hu huz hub hup
    (fun x hx ↦ hueq x (interior_subset (s := {x | r x ≤ 0}) hx))
  have htrace : ∀ x ∈ interior {x | r x ≤ 0},
      κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1 := by
    intro x hx
    have heq := hueq x (interior_subset (s := {x | r x ≤ 0}) hx)
    have hm : F y ≤ OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) := by
      rw [heq]
      exact hmin (interior_subset hx)
    have hmax : OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) ≤ U := by
      rw [heq]
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hFU x (interior_subset hx))
    exact (div_le_div_of_nonneg_right hm (by positivity)).trans
      (mooreDifferential_one_lower hn _ (hup x hx) hmax)
  apply hfull u (hu.of_le (by norm_num)) huz hub (hmix u hu huz hub hgr hup htrace hueq)
  intro x hx
  rw [hueq x hx.le]
  simpa only [Real.norm_eq_abs] using hFU x hx.le

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_boundary_hessian_bound {n : ℕ}
    {r B₀ F : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hK : IsCompact {x | r x ≤ 0}) (hKne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hdet : ∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x) = 0)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 3 u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x ≤ 0 →
        OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  have hR : ∀ x ∈ {x | r x ≤ 0}, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef := by
    intro x hx
    have hu : (OAI.OLinearAlgebra.Moore.complexify (r₀ • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosDef := by
      rw [OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_one]
      exact Matrix.PosDef.one.smul hr₀
    simpa only [← OAI.OLinearAlgebra.Moore.complexify_add, sub_add_cancel] using
      Matrix.PosDef.posSemidef_add (hconvex x hx) hu
  have hbd : ∀ x ∈ {x | r x ≤ 0}, x ∉ interior {x | r x ≤ 0} → r x = 0 :=
    fun _ hx hxi ↦ sublevel_boundary_zero hr.continuous hx hxi
  obtain ⟨b, B, hb, hbB, hbar⟩ := uniform_dirichlet_solution_barriers hn hK hKne
    hB2 hr2 F hF.continuous hbase hR hdet hFpos hbd
  obtain ⟨C, hC, hbound⟩ := uniform_boundary_hessian_bound_from_barriers hr hB₀ hF hK hKne
    hreg hFpos hb hbB hr₀ (fun x hx ↦ hbase x hx.le) hconvex
  refine ⟨C, hC, ?_⟩
  intro u hu huz hup hueq
  apply hbound u hu huz
    (hbar u (hu.of_le (by norm_num)) hup
      (fun x hx ↦ hueq x (interior_subset (s := {x | r x ≤ 0}) hx))
      (fun x hx hxi ↦ huz x (hbd x hx hxi))) hup hueq

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1536

noncomputable section WrapFile1034
open Set Metric Module
open scoped Topology ComplexOrder MatrixOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_mixed_hessian_bound_bounded_density_lattice {n : ℕ} (hn : 1 ≤ n)
    (split : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C)
    {r B₀ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic split lat r)
    (hbounded : ∀ x, r x ≤ 0 → (split x).2 ∈ C)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B G κ r₀ L₀ : ℝ} (hL₀ : 0 ≤ L₀) (hb : 0 ≤ b) (hbB : b ≤ B) (hG : 0 ≤ G) (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hconvex : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin n) (Fin n) Q))).PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L₀) →
      ∀ u : CoordinateSpace n 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic split lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ u x‖ ≤ G) →
      (∀ x ∈ interior {x | r x ≤ 0},
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x ∈ interior {x | r x ≤ 0},
        κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1) →
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ∀ v, fderiv ℝ r x v = 0 →
        |fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)) v| ≤ M * ‖v‖ := by
  let K := latticeSublevelCell split lat C r
  let S := K ∩ {x | r x = 0}
  have hK : IsCompact K := isCompact_latticeSublevelCell split lat hC hr.continuous
  have hS : IsCompact S := hK.inter_right (isClosed_eq hr.continuous continuous_const)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let T := S × closedBall (0 : CoordinateSpace n 4) 1
  let z : T → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e : T → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e := continuous_subtype_val.comp continuous_snd
  have hcenter : ∀ p, r (z p) = 0 := fun p ↦ p.1.2.2
  obtain ⟨M, hM, hbound⟩ := compact_family_mixed_hessian_bound_bounded_density hn hr hB₀ hreg
    hz he hcenter hL₀ hb hbB hG hκ hr₀ hconvex
  refine ⟨M, hM, ?_⟩
  intro F hF hFL u hu huper huz hub hug hup hutr hueq x hx
  let y := latticeRepresentative split lat x
  have hy : y ∈ S := ⟨latticeRepresentative_mem_sublevelCell split lat hrper hbounded hx.le,
    by change r (latticeRepresentative split lat x) = 0; rw [hrper.representative, hx]⟩
  have hDr : fderiv ℝ r y = fderiv ℝ r x := hrper.fderiv.representative x
  have hD2u : fderiv ℝ (fderiv ℝ u) y = fderiv ℝ (fderiv ℝ u) x :=
    huper.fderiv.fderiv.representative x
  apply linear_bound_on_kernel_of_unit_ball (fderiv ℝ (fderiv ℝ u) x (covectorNormal (fderiv ℝ r x)))
    (fderiv ℝ r x)
  intro v hv hnv
  have hv' : v ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using hnv
  have h := hbound F hF hFL u hu huz hub hug hup hutr hueq (⟨y, hy⟩, ⟨v, hv'⟩)
  change fderiv ℝ r y v = 0 →
    |fderiv ℝ (fderiv ℝ u) y (covectorNormal (fderiv ℝ r y)) v| ≤ M at h
  rw [hDr, hD2u] at h
  exact h hv

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1034

noncomputable section WrapFile1534
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_boundary_hessian_bound_from_barriers_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hFper : LatticePeriodic e lat F)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hne : {x | r x ≤ 0}.Nonempty)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hFpos : ∀ x, r x ≤ 0 → 0 < F x)
    {b B r₀ : ℝ} (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x = 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  obtain ⟨G, hG, hgrad⟩ := uniform_gradient_bound_from_barriers_lattice hn e lat hK hr2 hB₀ hF
    hrper hBper hFper hbounded hne hreg hFpos hb.le hbB hr₀ (fun x hx ↦ hconvex x hx.le)
  obtain ⟨m, hm, hmin⟩ := exists_lattice_positive_lower e lat hK hr.continuous
    hrper hbounded hne hF.continuous.continuousOn hFper hFpos
  obtain ⟨U, hU, hFU⟩ := exists_lattice_norm_bound e lat hK hr.continuous
    hrper hbounded hF.continuous.continuousOn hFper
  let κ := m / (2 * (U ^ 2 + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hci : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef :=
    fun x hx ↦ hconvex x (interior_subset (s := {x | r x ≤ 0}) hx)
  obtain ⟨M, hM, hmixed⟩ := uniform_mixed_hessian_bound_lattice hn e lat hK hr hB₀ hF
    hrper hbounded hreg hb.le hbB hG.le hκ hr₀ hci
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_second_derivative_bound e lat hK hr.continuous
    hrper hbounded hB2 hBper
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_second_derivative_bound e lat hK hr.continuous
    hrper hbounded hr2 hrper
  obtain ⟨C, hC, hfull⟩ := boundary_hessian_bound_from_mixed_of_fixed_bounds hr2 hB2 hD₀ hDᵣ
    (fun x hx ↦ hBD x hx.le) (fun x hx ↦ hrD x hx.le) hreg hb hbB hr₀ hM.le hbase
    (fun x hx ↦ hconvex x hx.le) (F := U)
  refine ⟨C, hC, ?_⟩
  intro u hu huper huz hub hup hueq
  have hupi : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef :=
    fun x hx ↦ hup x (neg_of_mem_interior_regular_sublevel hreg hx)
  have hug := hgrad u hu huper huz hub hup (fun x hx ↦ hueq x hx.le)
  have hutr : ∀ x ∈ interior {x | r x ≤ 0},
      κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1 := by
    intro x hx
    have hxD : r x ≤ 0 := interior_subset (s := {x | r x ≤ 0}) hx
    have hupper : F x ≤ U := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hFU x hxD)
    have h := mooreDifferential_one_lower hn
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) (hupi x hx)
      (M := U)
      (by rw [hueq x hxD]; exact hupper)
    rw [hueq x hxD] at h
    exact (div_le_div_of_nonneg_right (hmin x hxD) (by positivity)).trans h
  apply hfull u (hu.of_le (by norm_num)) huz hub
    (hmixed u hu huper huz hub hug hupi hutr hueq)
  intro x hx
  rw [hueq x hx.le]
  simpa only [Real.norm_eq_abs] using hFU x hx.le

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1534

noncomputable section WrapFile1038
open Set Module
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_boundary_hessian_bound_bounded_density_lattice {n : ℕ}
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 3 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {b B r₀ m U L : ℝ} (hm : 0 < m) (hU : 0 ≤ U) (hL : 0 ≤ L) (hb : 0 < b) (hbB : b ≤ B) (hr₀ : 0 < r₀)
    (hbase : ∀ x, r x = 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots B₀ x)).PosSemidef)
    (hconvex : ∀ x, r x ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x, r x ≤ 0 → m ≤ F x) → (∀ x, r x ≤ 0 → F x ≤ U) →
      (∀ x, r x ≤ 0 → ‖fderiv ℝ F x‖ ≤ L) →
      ∀ u : CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 3 u →
      LatticePeriodic e lat u →
      (∀ x, r x = 0 → u x = 0) →
      (∀ x, r x ≤ 0 → B * r x ≤ u x ∧ u x ≤ b * r x) →
      (∀ x, r x < 0 →
        (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef) →
      (∀ x, r x ≤ 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) = F x) →
      ∀ x, r x = 0 → ‖fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + u y)) x‖ ≤ C := by
  have hn : 1 ≤ n + 1 := by omega
  have hr2 : ContDiff ℝ 2 r := hr.of_le (by norm_num)
  have hB2 : ContDiff ℝ 2 B₀ := hB₀.of_le (by norm_num)
  obtain ⟨G, hG, hgrad⟩ := uniform_gradient_bound_from_bounded_densities_lattice hn e lat hK hr2 hB₀
    hrper hBper hbounded hreg hb.le hbB hr₀ (fun x hx ↦ hconvex x hx.le) hm hU hL
  let κ := m / (2 * (U ^ 2 + 1))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hci : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x - r₀ •
        (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) Q))).PosSemidef :=
    fun x hx ↦ hconvex x (interior_subset (s := {x | r x ≤ 0}) hx)
  obtain ⟨M, hM, hmixed⟩ := uniform_mixed_hessian_bound_bounded_density_lattice hn e lat hK hr hB₀
    hrper hbounded hreg hL hb.le hbB hG.le hκ hr₀ hci
  obtain ⟨D₀, hD₀, hBD⟩ := exists_lattice_second_derivative_bound e lat hK hr.continuous
    hrper hbounded hB2 hBper
  obtain ⟨Dᵣ, hDᵣ, hrD⟩ := exists_lattice_second_derivative_bound e lat hK hr.continuous
    hrper hbounded hr2 hrper
  obtain ⟨C, hC, hfull⟩ := boundary_hessian_bound_from_mixed_of_fixed_bounds hr2 hB2 hD₀ hDᵣ
    (fun x hx ↦ hBD x hx.le) (fun x hx ↦ hrD x hx.le) hreg hb hbB hr₀ hM.le hbase
    (fun x hx ↦ hconvex x hx.le) (F := U)
  refine ⟨C, hC, ?_⟩
  intro F hF hmin hFU hFL u hu huper huz hub hup hueq
  have hupi : ∀ x ∈ interior {x | r x ≤ 0},
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x)).PosDef :=
    fun x hx ↦ hup x (neg_of_mem_interior_regular_sublevel hreg hx)
  have hug := hgrad F hF hmin hFU hFL u hu huper huz hub hup (fun x hx ↦ hueq x hx.le)
  have hutr : ∀ x ∈ interior {x | r x ≤ 0},
      κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) 1 := by
    intro x hx
    have hxD : r x ≤ 0 := interior_subset (s := {x | r x ≤ 0}) hx
    have hupper : F x ≤ U := hFU x hxD
    have h := mooreDifferential_one_lower hn
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + u y) x) (hupi x hx)
      (M := U)
      (by rw [hueq x hxD]; exact hupper)
    rw [hueq x hxD] at h
    exact (div_le_div_of_nonneg_right (hmin x hxD) (by positivity)).trans h
  apply hfull u (hu.of_le (by norm_num)) huz hub
    (hmixed F hF hFL u hu huper huz hub hug hupi hutr hueq)
  intro x hx
  rw [hueq x hx.le]
  rw [abs_of_pos (hm.trans_le (hmin x hx.le))]
  exact hFU x hx.le

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1038

noncomputable section WrapFile1468
noncomputable section
open Set Metric InnerProductSpace Laplacian
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_holder_of_hessian_holder {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) {α H : ℝ}
    (x y : EuclideanSpace ℝ (Fin m))
    (hh : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ H * ‖x - y‖ ^ α) :
    |laplacian u x - laplacian u y| ≤ (m : ℝ) * H * ‖x - y‖ ^ α := by
  simp only [laplacian_coordinate, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin m, |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) -
        fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, H * ‖x - y‖ ^ α := by
      apply Finset.sum_le_sum
      intro i _
      exact (euclidean_bilinear_entry_le_norm
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) i i).trans hh
    _ = _ := by simp; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfspace_schauder_from_lift {m : ℕ} (hm : 3 ≤ m) (k : Fin m)
    {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C > 0, ∀ (u W : EuclideanSpace ℝ (Fin m) → ℝ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 W → HasCompactSupport u → HasCompactSupport W →
      (∀ x, x k = 0 → u x = 0) → (∀ x, x k = 0 → W x = 0) →
      (∀ x, x k = 0 → laplacian W x = laplacian u x) →
      ∀ H L, 0 ≤ H → 0 ≤ L →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        |laplacian u x - laplacian u y| ≤ H * ‖x - y‖ ^ α) →
      (∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ ≤ L * ‖x - y‖ ^ α) →
      ∀ x, 0 ≤ x k → ∀ y, 0 ≤ y k →
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (C * (H + m * L) + L) * ‖x - y‖ ^ α := by
  obtain ⟨C, hC, hb⟩ := halfspace_schauder_zero_trace_forcing hm k hα hα1
  refine ⟨C, hC, ?_⟩
  intro u W hu hW huc hWc hzero hWzero hmatch H L hH hL hHolder hWHolder x hx y hy
  let v := fun z => u z - W z
  have hv : ContDiff ℝ 2 v := hu.sub hW
  have hvc : HasCompactSupport v := huc.sub hWc
  have hlap (z) : laplacian v z = laplacian u z - laplacian W z :=
    hu.contDiffAt.laplacian_sub hW.contDiffAt
  have hz (z) (hz' : z k = 0) : v z = 0 := by simp [v, hzero z hz', hWzero z hz']
  have hlz (z) (hz' : z k = 0) : laplacian v z = 0 := by rw [hlap, hmatch z hz', sub_self]
  have hforce (a) (ha : 0 ≤ a k) (b) (hb' : 0 ≤ b k) :
      |laplacian v a - laplacian v b| ≤ (H + m * L) * ‖a - b‖ ^ α := by
    rw [hlap, hlap]
    calc
      _ = |(laplacian u a - laplacian u b) - (laplacian W a - laplacian W b)| := by congr 1; ring
      _ ≤ |laplacian u a - laplacian u b| + |laplacian W a - laplacian W b| := abs_sub _ _
      _ ≤ H * ‖a - b‖ ^ α + (m : ℝ) * L * ‖a - b‖ ^ α := add_le_add (hHolder a ha b hb') (laplacian_holder_of_hessian_holder W a b (hWHolder a ha b hb'))
      _ = _ := by ring
  have hvHolder := hb v hv hvc hz hlz (H + m * L) (by positivity) hforce x hx y hy
  have heq : fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y =
      (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y) +
      (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y) := by
    rw [second_fderiv_sub u W hu hW, second_fderiv_sub u W hu hW]
    abel
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ +
        ‖fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y‖ := by
      simpa only using! norm_add_le
        (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)
        (fderiv ℝ (fderiv ℝ W) x - fderiv ℝ (fderiv ℝ W) y)
    _ ≤ C * (H + m * L) * ‖x - y‖ ^ α + L * ‖x - y‖ ^ α := add_le_add hvHolder (hWHolder x hx y hy)
    _ = _ := by ring

end OAI.Analysis.PDE.Schauder
end
end WrapFile1468
