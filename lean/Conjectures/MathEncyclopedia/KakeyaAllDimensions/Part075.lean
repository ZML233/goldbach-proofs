import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part054
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part058
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part062
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part063

noncomputable section WrapFile1751
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMooreDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMooreDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMooreEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMooreEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMooreSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMooreSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMooreMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedMooreMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transformedMooreField (hα : 0 ≤ α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.mooreDetField hα n (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
    (transformedHessianField hα J T p B))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_transformedMooreField
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω}
    (hα : 0 ≤ α)
    {J : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α} {T : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α}
    {p : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α} {B : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α}
    (hJ : ContDiff ℝ q J) (hT : ContDiff ℝ q T)
    (hp : ContDiff ℝ q p) (hB : ContDiff ℝ q B) :
    ContDiff ℝ q (fun y => transformedMooreField hα (J y) (T y) (p y) (B y)) := by
  let L : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
  have hH : ContDiff ℝ q (fun y => transformedHessianField hα (J y) (T y) (p y) (B y)) :=
    contDiff_transformedHessianField hα hJ hT hp hB
  have hQ : ContDiff ℝ q (fun y => L (transformedHessianField hα (J y) (T y) (p y) (B y))) :=
    L.contDiff.comp hH
  exact (OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField (X := X) hα n q).comp hQ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transformedMooreField_identity (hα : 0 ≤ α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) :
    transformedMooreField hα (OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)))
      (OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0) p B =
        OAI.Analysis.Normed.Function.Holder.mooreDetField hα n (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots) B) := by
  unfold transformedMooreField
  rw [transformedHessianField_identity]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transformedMooreField_eq_composition (hα : 0 ≤ α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x : X) (y z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hu : ContDiffAt ℝ 2 u y) (hΨ : ContDiffAt ℝ 2 Ψ z) (hinv : Ψ z = y)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ Ψ z)
    (hT : OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ Ψ) z)
    (hp : OAI.Analysis.Normed.Function.Holder.HolderMap.value p x = fderiv ℝ u y)
    (hB : OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ u) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedMooreField hα J T p B) x =
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u ∘ Ψ) z) := by
  rw [transformedMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField]
  congr 1
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα J T p B) x (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  funext i j
  rw [value_transformedHessianField,hJ,hT,hp,hB]
  have hu' : ContDiffAt ℝ 2 u (Ψ z) := by simpa only [hinv] using hu
  simpa only [hinv,Function.comp_def] using! (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hu' hΨ (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)).symm

section BanachUnknown
variable {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transformedMooreMap (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : P → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (T : P → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (z : P × Z) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  transformedMooreField hα (J z.1) (T z.1) (D₁ z.2) (D₂ z.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_transformedMooreMap (hα : 0 ≤ α)
    (D₁ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (D₂ : Z →L[ℝ] OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    {J : P → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α} {T : P → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α}
    {q : ℕ∞ω} (hJ : ContDiff ℝ q J) (hT : ContDiff ℝ q T) :
    ContDiff ℝ q (transformedMooreMap hα D₁ D₂ J T) :=
  contDiff_transformedMooreField hα (hJ.comp contDiff_fst) (hT.comp contDiff_fst)
    (D₁.contDiff.comp contDiff_snd) (D₂.contDiff.comp contDiff_snd)

end BanachUnknown
end OAI.Analysis.PDE.Schauder
end
end WrapFile1751

noncomputable section WrapFile1752
open Set Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_add_at
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ (fun y => f y+g y)) x =
      fderiv ℝ (fderiv ℝ f) x+fderiv ℝ (fderiv ℝ g) x := by
  have he : fderiv ℝ (fun y => f y+g y) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ f y+fderiv ℝ g y) := by
    filter_upwards [hf.eventually (by norm_num),hg.eventually (by norm_num)] with y hfy hgy
    simpa only [Pi.add_apply] using! fderiv_add
      (hfy.differentiableAt (by norm_num)) (hgy.differentiableAt (by norm_num))
  exact he.fderiv_eq.trans
    (((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.add
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv

variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance backgroundDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance backgroundDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance backgroundEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance backgroundEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance backgroundSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance backgroundSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance backgroundMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance backgroundMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transformedBackgroundMooreField (hα : 0 ≤ α)
    (B₀ : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) :
    OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.mooreDetField hα n (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
    (B₀+transformedHessianField hα J T p B))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_transformedBackgroundMooreField
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {q : ℕ∞ω} {S : Set Y}
    (hα : 0 ≤ α) {B₀ : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α}
    {J : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α} {T : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α}
    {p : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α} {B : Y → OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α}
    (hB₀ : ContDiffOn ℝ q B₀ S) (hJ : ContDiffOn ℝ q J S) (hT : ContDiffOn ℝ q T S)
    (hp : ContDiffOn ℝ q p S) (hB : ContDiffOn ℝ q B S) :
    ContDiffOn ℝ q (fun y => transformedBackgroundMooreField hα (B₀ y) (J y) (T y) (p y) (B y)) S := by
  let L : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α →L[ℝ]
      OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
  have hH := hB₀.add (contDiffOn_transformedHessianField hα hJ hT hp hB)
  have hQ := L.contDiff.comp_contDiffOn hH
  exact (OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField (X := X) hα n q).comp_contDiffOn hQ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transformedBackgroundMooreField_eq_composition (hα : 0 ≤ α)
    (B₀ : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (u₀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x : X) (y z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hu₀ : ContDiffAt ℝ 2 u₀ z) (hu : ContDiffAt ℝ 2 u y)
    (hΨ : ContDiffAt ℝ 2 Ψ z) (hinv : Ψ z = y)
    (hB₀ : OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x = fderiv ℝ (fderiv ℝ u₀) z)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ Ψ z)
    (hT : OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ Ψ) z)
    (hp : OAI.Analysis.Normed.Function.Holder.HolderMap.value p x = fderiv ℝ u y)
    (hB : OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ u) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα B₀ J T p B) x =
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => u₀ z+u (Ψ z)) z) := by
  rw [transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField]
  congr 1
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x+OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα J T p B) x)
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  funext i j
  have hu' : ContDiffAt ℝ 2 u (Ψ z) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun z => u₀ z+u (Ψ z))) z =
      fderiv ℝ (fderiv ℝ u₀) z+fderiv ℝ (fderiv ℝ (fun z => u (Ψ z))) z := by
    simpa only [Function.comp_def] using! second_fderiv_add_at hu₀ (hu'.comp z hΨ)
  rw [hadd]
  simp only [add_apply,value_transformedHessianField,hB₀,hJ,hT,hp,hB]
  congr 1
  simpa only [hinv] using! (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hu' hΨ (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)).symm

end OAI.Analysis.PDE.Schauder
end
end WrapFile1752

noncomputable section WrapFile1753
open Set Module
open scoped Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedValueDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedValueDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedValueEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedValueEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedValueSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedValueSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedValueMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance transformedValueMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def transformedJetMoore
    (B₀ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) (J : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (T : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (p : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) (B : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) : ℝ :=
  OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    B₀ (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j) +
      (B (J (OAI.Analysis.PDE.Dirichlet.coordinateVector i)) (J (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) +
        p (T (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)))))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_transformedBackgroundMooreField (hα : 0 ≤ α)
    (B₀ : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα B₀ J T p B) x =
      transformedJetMoore (OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value J x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value T x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value p x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value B x) := by
  rw [transformedBackgroundMooreField,OAI.Analysis.Normed.Function.Holder.value_mooreDetField]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transformedBackgroundMooreField_periodic
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) ≃L[ℝ] P × V) (b : Basis ι ℝ P) {r : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ} (hr : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hα : 0 ≤ α)
    (B₀ : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (B : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (hB₀ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀)))
    (hJ : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value J)))
    (hT : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value T)))
    (hp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value p)))
    (hB : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value B))) :
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedBackgroundMooreField hα B₀ J T p B))) := by
  apply holder_periodic_of_value_eq e b hr
  intro x y l hy
  rw [value_transformedBackgroundMooreField,value_transformedBackgroundMooreField,
    holder_value_eq_of_periodic e b B₀ hB₀ x y l hy,
    holder_value_eq_of_periodic e b J hJ x y l hy,
    holder_value_eq_of_periodic e b T hT x y l hy,
    holder_value_eq_of_periodic e b p hp x y l hy,
    holder_value_eq_of_periodic e b B hB x y l hy]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1753

noncomputable section WrapFile1922
noncomputable section
open Set
open scoped ContDiff Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

variable {n : ℕ} {X : Type*} [MetricSpace X] {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterCoreDualGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterCoreDualSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterCoreSecondGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterCoreSecondSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterCoreEndGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterCoreEndSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterCoreMapGroup : NormedAddCommGroup ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance parameterCoreMapSpace : NormedSpace ℝ ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem transformedBackgroundHessianField_eq_composition (hα : 0 ≤ α)
    (B₀ : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (J : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α) (T : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) α)
    (p : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α) (B : OAI.Analysis.Normed.Function.Holder.HolderMap X ((OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) →L[ℝ] ℝ) α)
    (u₀ u : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → ℝ) (Ψ : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) → (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)) (x : X) (y z : (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hu₀ : ContDiffAt ℝ 2 u₀ z) (hu : ContDiffAt ℝ 2 u y)
    (hΨ : ContDiffAt ℝ 2 Ψ z) (hinv : Ψ z = y)
    (hB₀ : OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x = fderiv ℝ (fderiv ℝ u₀) z)
    (hJ : OAI.Analysis.Normed.Function.Holder.HolderMap.value J x = fderiv ℝ Ψ z)
    (hT : OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ Ψ) z)
    (hp : OAI.Analysis.Normed.Function.Holder.HolderMap.value p x = fderiv ℝ u y)
    (hB : OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = fderiv ℝ (fderiv ℝ u) y) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.Normed.Function.Holder.HolderMap.map (OAI.Analysis.PDE.Dirichlet.secondJetToQuaternionCLM OAI.Analysis.Calculus.Quaternion.fourSlots)
      (B₀ + transformedHessianField hα J T p B)) x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z => u₀ z+u (Ψ z)) z := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap OAI.Analysis.Calculus.Quaternion.fourSlots (fun i j =>
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value B₀ x + OAI.Analysis.Normed.Function.Holder.HolderMap.value (transformedHessianField hα J T p B) x)
      (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.PDE.Dirichlet.realHessian
  congr 1
  funext i j
  have hu' : ContDiffAt ℝ 2 u (Ψ z) := by simpa only [hinv] using hu
  have hadd : fderiv ℝ (fderiv ℝ (fun z => u₀ z+u (Ψ z))) z =
      fderiv ℝ (fderiv ℝ u₀) z+fderiv ℝ (fderiv ℝ (fun z => u (Ψ z))) z := by
    simpa only [Function.comp_def] using! second_fderiv_add_at hu₀ (hu'.comp z hΨ)
  rw [hadd]
  simp only [add_apply,value_transformedHessianField,hB₀,hJ,hT,hp,hB]
  congr 1
  simpa only [hinv] using! (OAI.Analysis.PDE.Elliptic.second_fderiv_comp hu' hΨ
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)).symm

end OAI.Analysis.PDE.Schauder
end
end WrapFile1922

noncomputable section WrapFile1717
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance injectiveC2BoundedSMul {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : IsBoundedSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  NormedSpace.toIsBoundedSMul
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance injectiveC2ContinuousSMul {Ω K : Set (CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ} : ContinuousSMul ℝ (OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) :=
  IsBoundedSMul.continuousSMul

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodic_linearMap_injective_of_barrier
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    (A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q)
    (hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef)
    (hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (L : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat →L[ℝ] Z)
    (hL : ∀ w, L w = 0 → ∀ x : {x | r x ≤ 0},
      OAI.OLinearAlgebra.Moore.mooreDifferential n (A x)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots w.val) x) = 0) :
    Function.Injective L := by
  have hker (w) (hw : L w = 0) : w = 0 := by
    apply Subtype.ext
    exact moore_linearized_banach_eq_zero e lat hC hr hrper hbounded hclosure
      A hA hrL w.val w.property (hL w hw)
  intro w z hwz
  apply sub_eq_zero.mp
  apply hker (w - z)
  rw [L.map_sub, hwz, sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodicMooreDirichletOperator_injective_of_barrier
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩper : LatticePeriodic e lat (fun x ↦ r x < 0))
    (hKper : LatticePeriodic e lat (fun x ↦ r x ≤ 0))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (OAI.OLinearAlgebra.Moore.complexify
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hbarrier : ∀ x (hx : r x < 0), 0 < OAI.OLinearAlgebra.Moore.mooreDifferential n
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)
      (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)) :
    Function.Injective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  let hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  let F := periodicMooreDirichletOperator hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv
  let A : CoordinateSpace n 4 → Matrix (Fin n) (Fin n) Q :=
    OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)))
  have hA : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (A x)).PosDef := by
    intro x hx
    dsimp [A]
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
    exact hpos x hx
  have hrL : ∀ x, r x < 0 → 0 < mooreLinearization A r x := by
    intro x hx
    change 0 < OAI.OLinearAlgebra.Moore.mooreDifferential n (A x) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)
    dsimp [A]
    rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ (hΩK hx)]
    exact hbarrier x hx
  change Function.Injective (fderiv ℝ F u)
  refine periodic_linearMap_injective_of_barrier e lat hC hr hrper hbounded hclosure
    A hA hrL (hΩK := hΩK) (α := α) (fderiv ℝ F u) ?_
  intro w hw x
  dsimp [A]
  rw [OAI.Analysis.Normed.Function.Holder.boundedZeroExtension_apply _ x.property]
  have heq := fderiv_periodicMooreDirichletOperator_closed_value
    hΩ hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv u w x
  have heq0 : OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ F u w).val x = 0 := by
    rw [hw]
    rfl
  exact heq.symm.trans heq0

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1717

noncomputable section WrapFile1718
open Set Module
open scoped ContDiff Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

variable {n : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_periodicMooreDirichletOperator_injective
    (hn : 1 ≤ n)
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hclosure : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α : ℝ}
    (hΩper : LatticePeriodic e lat (fun x ↦ r x < 0))
    (hKper : LatticePeriodic e lat (fun x ↦ r x ≤ 0))
    (hα : 0 ≤ α) (v : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hv : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value v)))
    (u : OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e lat)
    (hpos : ∀ x (hx : r x < 0), (OAI.OLinearAlgebra.Moore.complexify
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (v + u.val)) ⟨x, hΩK hx⟩)).PosDef)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots r x)).PosDef) :
    Function.Injective (fderiv ℝ (periodicMooreDirichletOperator
      (isOpen_lt hr.continuous continuous_const) hclosure hΩper hKper hα OAI.Analysis.Calculus.Quaternion.fourSlots v hv) u) := by
  apply fderiv_periodicMooreDirichletOperator_injective_of_barrier
    e lat hC hr hrper hbounded hclosure hΩper hKper hα v hv u hpos
  intro x hx
  apply OAI.OLinearAlgebra.Moore.mooreDifferential_pos_of_posDef _ _ (hpos x hx) (hrpos x hx).posSemidef
  intro he
  have hd := (hrpos x hx).diag_pos (i := (⟨0, hn⟩, 0))
  rw [he, OAI.OLinearAlgebra.Moore.complexify_zero] at hd
  exact (lt_irrefl 0) (by simp at hd)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1718

noncomputable section WrapFile0707
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green
open Laplacian Set
open scoped ContDiff Matrix.Norms.Elementwise

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalEnergyAnnulus (a : ℝ) : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :=
  {z | a < ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ∧ ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ < 4}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isOpen_physicalEnergyAnnulus (a : ℝ) : IsOpen (physicalEnergyAnnulus a) := by
  unfold physicalEnergyAnnulus
  simp only [Set.ofPred_and]
  have hc := (OAI.Analysis.PDE.Green.contDiff_energyComplexTime 0).continuous.norm
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem energyComplexTime_norm_sq (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
    ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2 = (z (0, 1)) ^ 2 + (z (0, 2)) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp [OAI.Analysis.PDE.Green.energyComplexTime, Complex.normSq_apply, pow_two]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem actualEnergy_laplacian_le {d : ℕ} (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) {δ : ℝ}
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u z) ≤
        δ * ∫ z, η z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    Δ (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u) z ≤ δ := by
  have hF : ContDiffOn ℝ 2 (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u)
      (physicalEnergyAnnulus a) :=
    ((OAI.Analysis.PDE.Green.contDiffOn_physicalCombinedEnergy a ha e lam hA hB hu).of_le (by simp)).mono
      (fun z hz => hz.1)
  exact laplacian_le_of_weak_inequality_on (isOpen_physicalEnergyAnnulus a) hF hweak z hz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem corrected_actualEnergy_superharmonic {d : ℕ} (a : ℝ) (ha : 0 < a)
    (e : Fin 3 → Quaternion ℝ) (lam : ℝ)
    {A : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → Matrix (Fin (d + 2)) (Fin (d + 2)) (Quaternion ℝ)}
    (hA : ContDiff ℝ ∞ A) {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (d + 2) 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (hu : ContDiff ℝ ∞ u) {δ : ℝ} (hδ : 0 ≤ δ)
    (hweak : ∀ η : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ physicalEnergyAnnulus a → (∀ z, 0 ≤ η z) →
      (∫ z, Δ η z * OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u z) ≤
        δ * ∫ z, η z)
    (hnonneg : ∀ z ∈ physicalEnergyAnnulus a,
      0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u z)
    (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) (hz : z ∈ physicalEnergyAnnulus a) :
    0 ≤ OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u z +
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime z‖ ^ 2) ∧
    Δ ((fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 =>
      OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u y +
      (δ / 4) * (16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2)) : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) z ≤ 0 := by
  have hF : ContDiffOn ℝ 2 (OAI.Analysis.PDE.Green.setFiberCombinedEnergy e lam (OAI.Analysis.PDE.Green.physicalEnergyCell d a) A B u)
      (physicalEnergyAnnulus a) :=
    ((OAI.Analysis.PDE.Green.contDiffOn_physicalCombinedEnergy a ha e lam hA hB hu).of_le (by simp)).mono
      (fun z hz => hz.1)
  have he (y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3) :
      16 - ‖OAI.Analysis.PDE.Green.energyComplexTime y‖ ^ 2 = coordinateCylinderCorrection (0, 1) (0, 2) y := by
    rw [energyComplexTime_norm_sq]
    unfold coordinateCylinderCorrection
    ring
  simp_rw [he]
  apply corrected_energy_of_weak_bound (0, 1) (0, 2) (isOpen_physicalEnergyAnnulus a)
    hF hδ hweak hz (hnonneg z hz)
  rw [← energyComplexTime_norm_sq]
  have hn := norm_nonneg (OAI.Analysis.PDE.Green.energyComplexTime z)
  have ht := hz.2
  nlinarith

end OAI.Analysis.PDE.Concentration
end WrapFile0707

noncomputable section WrapFile0756
namespace OAI.Analysis.PDE.Concentration

open OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Green InnerProductSpace Laplacian Set
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderEnergyEquiv : CylinderSpace ≃ₗᵢ[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.uniqueProd (Fin 3) (Fin 1)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem cylinderEnergyEquiv_apply (x : CylinderSpace) (i : Fin 1) (j : Fin 3) :
    cylinderEnergyEquiv x (i, j) = x j := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem energyComplexTime_cylinderEnergyEquiv (x : CylinderSpace) :
    OAI.Analysis.PDE.Green.energyComplexTime (cylinderEnergyEquiv x) = (cylinderComplexEquiv x).2 := by
  simp [OAI.Analysis.PDE.Green.energyComplexTime, cylinderComplexEquiv_apply, mul_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderEnergyEquiv_preimage_annulus (a : ℝ) :
    cylinderEnergyEquiv ⁻¹' physicalEnergyAnnulus a = cylinderAnnulus a := by
  ext x
  simp only [mem_preimage, physicalEnergyAnnulus, cylinderAnnulus,
    energyComplexTime_cylinderEnergyEquiv, Set.mem_ofPred_eq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem laplacian_comp_cylinderEnergyEquiv (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ) (x : CylinderSpace) :
    Δ (f ∘ cylinderEnergyEquiv) x = Δ f (cylinderEnergyEquiv x) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f (b.map cylinderEnergyEquiv)]
  dsimp only
  have hd : iteratedFDeriv ℝ 2 (f ∘ cylinderEnergyEquiv) x =
      (iteratedFDeriv ℝ 2 f (cylinderEnergyEquiv x)).compContinuousLinearMap
        (fun _ => cylinderEnergyEquiv.toContinuousLinearEquiv.toContinuousLinearMap) := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      cylinderEnergyEquiv.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right
        f uniqueDiffOn_univ (Set.mem_univ (cylinderEnergyEquiv x)) 2
  rw [hd]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  funext j
  fin_cases j <;> rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_comp_cylinderEnergyEquiv {f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace 1 3 → ℝ} {a : ℝ}
    (hf : ContDiffOn ℝ ∞ f (physicalEnergyAnnulus a)) :
    ContDiffOn ℝ ∞ (f ∘ cylinderEnergyEquiv) (cylinderAnnulus a) := by
  have h := hf.comp_continuousLinearMap
    cylinderEnergyEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    cylinderEnergyEquiv_preimage_annulus a] using h

end OAI.Analysis.PDE.Concentration
end WrapFile0756

noncomputable section WrapFile1634
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_densityPath_banach_subsequence {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α N : ℝ} (hα : 0 < α) (hN : 0 ≤ N)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    (Φ : SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ s, ‖Φ s‖ ≤ N ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s) x = B₀ x + s.u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ s) x =
        fderiv ℝ (fun z ↦ B₀ z + s.u z) x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ s) x =
        fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x) ∧
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s)))) :
    ∃ (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα.le (Φ (s (φ k)))) atTop (𝓝 g) := by
  let u : ℕ → CoordinateSpace (n + 1) 4 → ℝ := fun k x ↦ B₀ x + (s k).u x
  let f : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α := fun k ↦ Φ (s k)
  have hu (k) : ContDiff ℝ 2 (u k) := (hB₀.add (s k).smooth).of_le (by norm_num)
  have hper (k) : LatticePeriodic e lat (u k) := hBper.add (s k).periodic
  have hn (k) : ‖f k‖ ≤ N := (hΦ (s k)).1
  have hv (k) (x : {x | r x ≤ 0}) : OAI.Analysis.Normed.Function.Holder.C2Holder.value (f k) x = u k x := (hΦ (s k)).2.1 x
  have hG (k) (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (f k) x = fderiv ℝ (u k) x := (hΦ (s k)).2.2.1 x
  have hH (k) (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (f k) x = fderiv ℝ (fderiv ℝ (u k)) x := (hΦ (s k)).2.2.2.1 x
  simpa only using! (exists_closed_banach_subsequence
    (E := CoordinateSpace (n + 1) 4) (P := P) (V := V) (ι := ι) (K := K) (r := r)
    (hΩK := hΩK) (α := α) (M := N) e lat hK hr hrper hbounded hreg hα hN u hu hper f hn hv hG hH)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1634

noncomputable section WrapFile1635
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFirstNormedGroup (n : ℕ) :
    NormedAddCommGroup (CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathFirstNormedSpace (n : ℕ) :
    NormedSpace ℝ (CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathSecondNormedGroup (n : ℕ) :
    NormedAddCommGroup (CoordinateSpace (n + 1) 4 →L[ℝ] CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) :=
  inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pathSecondNormedSpace (n : ℕ) :
    NormedSpace ℝ (CoordinateSpace (n + 1) 4 →L[ℝ] CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) :=
  inferInstance

variable {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace (n + 1) 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {K : Set V} (hK : IsCompact K)
    {r B₀ F₀ F₁ : CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hrper : LatticePeriodic e lat r) (hBper : LatticePeriodic e lat B₀)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α N : ℝ} (hα : 0 < α) (hN : 0 ≤ N)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hslim : Tendsto (fun k ↦ (s k).t) atTop (𝓝 t))
    (Φ : SmoothPathSolution e lat r B₀ F₀ F₁ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ s, ‖Φ s‖ ≤ N ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s) x = B₀ x + s.u x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ s) x =
        fderiv ℝ (fun z ↦ B₀ z + s.u z) x) ∧
      (∀ x : {x | r x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ s) x =
        fderiv ℝ (fderiv ℝ (fun z ↦ B₀ z + s.u z)) x) ∧
      LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ s))))

include hK hr hB₀ hF₀ hF₁ hrper hBper hbounded hreg hpos₀ hpos₁ hα hN ht hslim hΦ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nonempty_densityPath_banach_limit_of_bound :
    Nonempty (BanachPathLimit e lat r B₀ F₀ F₁ hΩK (α / 2) s t) := by
  have hsub := exists_densityPath_banach_subsequence
    (n := n) (P := P) (V := V) (ι := ι) (K := K) (r := r) (B₀ := B₀)
    (F₀ := F₀) (F₁ := F₁) (hΩK := hΩK) (α := α) (N := N)
    e lat hK hr hB₀ hrper hBper hbounded hreg hα hN s Φ hΦ
  obtain ⟨g, φ, hφ, hlim⟩ := hsub
  obtain ⟨hp, hbdy, heq, hpoint⟩ := densityPath_banach_limit_properties e lat hr hB₀ hF₀ hF₁
    hreg hpos₀ hpos₁ (fun k ↦ s (φ k)) ht (hslim.comp hφ.tendsto_atTop)
    (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα.le (Φ (s (φ k)))) g hlim
    (fun k x ↦ by
      rw [OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf]
      exact (hΦ (s (φ k))).2.1 x)
    (fun k x ↦ by
      rw [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf]
      exact (hΦ (s (φ k))).2.2.2.1 x)
    (fun k ↦ by
      rw [OAI.Analysis.Normed.Function.Holder.C2Holder.value_lowerHalf]
      exact (hΦ (s (φ k))).2.2.2.2)
  exact ⟨⟨g, hp, hbdy, heq, φ, hφ, hpoint⟩⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1635

noncomputable section WrapFile1726
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_homeomorph_of_lipschitz_displacement [CompleteSpace E] [Nontrivial E]
    (g : E → E) {K : NNReal} (hg : LipschitzWith K g) (hK : K < 1) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + g x := by
  have happ : ApproximatesLinearOn (fun x : E ↦ x + g x)
      (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ K := by
    intro x hx y hy
    simpa only [ContinuousLinearEquiv.coe_refl, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearMap.id_apply, id_eq,
      show x + g x - (y + g y) - (x-y) = g x - g y by abel] using hg.norm_sub_le x y
  have hsmall : Subsingleton E ∨ K <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    right
    simpa using hK
  exact ⟨happ.toHomeomorph (fun x : E ↦ x + g x) hsmall, fun _ ↦ rfl⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cutoffShift (η : E → ℝ) (v : E) (t : ℝ) (x : E) : E := x + (t * η x) • v

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cutoffShift {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (v : E) :
    ContDiff ℝ ∞ (fun tx : ℝ × E ↦ cutoffShift η v tx.1 tx.2) := by
  exact contDiff_snd.add ((contDiff_fst.mul (hη.comp contDiff_snd)).smul contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffShift_zero (η : E → ℝ) (v x : E) : cutoffShift η v 0 x = x := by
  simp [cutoffShift]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffShift_eq_self {η : E → ℝ} (v : E) (t : ℝ) {x : E} (hx : η x = 0) :
    cutoffShift η v t x = x := by simp [cutoffShift, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffShift_preserves_linear (η : E → ℝ) (v : E) (t : ℝ)
    (ℓ : E →L[ℝ] ℝ) (hv : ℓ v = 0) (x : E) :
    ℓ (cutoffShift η v t x) = ℓ x := by simp [cutoffShift, hv]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffShift_displacement_lipschitz {η : E → ℝ} {K : NNReal}
    (hη : LipschitzWith K η) (v : E) (t : ℝ) :
    LipschitzWith (‖t‖₊ * K * ‖v‖₊) (fun x ↦ (t * η x) • v) := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro x y
  rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul]
  change |t| * |η x - η y| * ‖v‖ ≤ (|t| * (K : ℝ) * ‖v‖) * ‖x-y‖
  calc
    _ ≤ |t| * ((K : ℝ) * ‖x-y‖) * ‖v‖ := by
      gcongr
      simpa only [Real.norm_eq_abs] using hη.norm_sub_le x y
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffShift_homeomorph [CompleteSpace E] [Nontrivial E]
    {η : E → ℝ} {K : NNReal} (hη : LipschitzWith K η) (v : E) (t : ℝ)
    (ht : ‖t‖₊ * K * ‖v‖₊ < 1) :
    ∃ H : E ≃ₜ E, ∀ x, H x = cutoffShift η v t x :=
  exists_homeomorph_of_lipschitz_displacement _
    (cutoffShift_displacement_lipschitz hη v t) ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eventually_cutoffShift_homeomorph [CompleteSpace E] [Nontrivial E]
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η) (v : E) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ H : E ≃ₜ E, ∀ x, H x = cutoffShift η v t x := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hη (by simp)
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, ‖t‖₊ * K * ‖v‖₊ < 1 := by
    have hcont : Continuous (fun t : ℝ ↦ ‖t‖₊ * K * ‖v‖₊) := by fun_prop
    exact hcont.continuousAt.eventually_lt continuousAt_const (by simp)
  exact hsmall.mono (fun t ht ↦ cutoffShift_homeomorph hK v t ht)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1726

noncomputable section WrapFile1727
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mapsTo_of_injective_eq_self_off {F : E → E} (hi : Function.Injective F)
    {S : Set E} (hoff : ∀ x ∉ S, F x = x) : MapsTo F S S := by
  intro x hx
  by_contra hn
  have he : F (F x) = F x := hoff (F x) hn
  have hxF : F x = x := hi he
  exact hn (hxF.symm ▸ hx)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoffShift_mapsTo {η : E → ℝ} (v : E) (t : ℝ) {S : Set E}
    (hs : Function.support η ⊆ S) (hi : Function.Injective (cutoffShift η v t)) :
    MapsTo (cutoffShift η v t) S S := by
  apply mapsTo_of_injective_eq_self_off hi
  intro x hx
  apply cutoffShift_eq_self
  by_contra hn
  exact hx (hs hn)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def chartShiftDisplacement (G P : E → E) (ρ η : E → ℝ) (v : E)
    (t : ℝ) (x : E) : E :=
  ρ x • (G (cutoffShift η v t (P x)) - G (P x))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_chartShiftDisplacement {G P : E → E} {ρ η : E → ℝ}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    (hρ : ContDiff ℝ ∞ ρ) (hη : ContDiff ℝ ∞ η) (v : E) :
    ContDiff ℝ ∞ (fun p : ℝ × E ↦ chartShiftDisplacement G P ρ η v p.1 p.2) := by
  exact (hρ.comp contDiff_snd).smul
    ((hG.comp ((contDiff_cutoffShift hη v).comp
      (contDiff_fst.prodMk (hP.comp contDiff_snd)))).sub (hG.comp (hP.comp contDiff_snd)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartShiftDisplacement_zero (G P : E → E) (ρ η : E → ℝ) (v x : E) :
    chartShiftDisplacement G P ρ η v 0 x = 0 := by
  simp [chartShiftDisplacement, cutoffShift_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartShiftDisplacement_eq_zero (G P : E → E) (ρ η : E → ℝ) (v : E)
    (t : ℝ) {x : E} (hx : ρ x = 0) : chartShiftDisplacement G P ρ η v t x = 0 := by
  simp [chartShiftDisplacement, hx]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartShiftDisplacement_preserves_level
    (G P : E → E) (ρ η r : E → ℝ) (v : E) (t : ℝ)
    {U W : Set E} (hρ : Function.support ρ ⊆ U) (hη : Function.support η ⊆ W)
    (hP : MapsTo P U W) (hGP : ∀ x ∈ U, G (P x) = x)
    (hplateau : ∀ x ∈ U, η (P x) ≠ 0 → ρ x = 1)
    (hi : Function.Injective (cutoffShift η v t))
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) (hlevel : ∀ z ∈ W, r (G z) = c + ℓ z)
    (hv : ℓ v = 0) (x : E) :
    r (x + chartShiftDisplacement G P ρ η v t x) = r x := by
  by_cases hρx : ρ x = 0
  · simp [chartShiftDisplacement_eq_zero G P ρ η v t hρx]
  by_cases hηx : η (P x) = 0
  · simp [chartShiftDisplacement, cutoffShift_eq_self v t hηx]
  have hx : x ∈ U := hρ hρx
  have hz : P x ∈ W := hP hx
  have hs : cutoffShift η v t (P x) ∈ W := cutoffShift_mapsTo v t hη hi hz
  rw [chartShiftDisplacement, hplateau x hx hηx, one_smul, hGP x hx, add_sub_cancel]
  rw [hlevel _ hs, cutoffShift_preserves_linear η v t ℓ hv]
  rw [← hlevel _ hz, hGP x hx]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1727

noncomputable section WrapFile1732
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def periodicPerturbation (L : T →+ E) (h : E → E) (x : E) : E :=
  x + OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L h x

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicPerturbation_add (L : T →+ E) (h : E → E) (z : T) (x : E) :
    periodicPerturbation L h (x + L z) = periodicPerturbation L h x + L z := by
  simp only [periodicPerturbation, OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization_add]
  abel

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicPerturbation_at (L : T →+ E) (h : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (x : E) (z : T) (hz : x + L z ∈ K) :
    periodicPerturbation L h x = x + h (x + L z) := by
  classical
  unfold periodicPerturbation OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization
  congr 1
  apply tsum_eq_single z
  intro w hw
  apply hs
  intro hh
  exact hw (hdis x w z hh hz)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicPerturbation_eq_self (L : T →+ E) (h : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (x : E) (hx : ∀ z, x + L z ∉ K) :
    periodicPerturbation L h x = x := by
  have he : (fun z ↦ h (x + L z)) = 0 := funext (fun z ↦ hs _ (hx z))
  rw [periodicPerturbation, OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization, he]
  change x + (∑' _ : T, (0 : E)) = x
  rw [tsum_zero, add_zero]

omit [NormedSpace ℝ E] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicPerturbation_leftInverse (L : T →+ E) (h g : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (gs : ∀ x ∉ K, g x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hinv : Function.LeftInverse (fun x ↦ x + g x) (fun x ↦ x + h x)) :
    Function.LeftInverse (periodicPerturbation L g) (periodicPerturbation L h) := by
  classical
  intro x
  by_cases hx : ∃ z, x + L z ∈ K
  · obtain ⟨z, hz⟩ := hx
    have hm : MapsTo (fun x ↦ x + h x) K K :=
      mapsTo_of_injective_eq_self_off hinv.injective (fun x hx ↦ by simp [hs x hx])
    have he : periodicPerturbation L h x + L z = (x + L z) + h (x + L z) := by
      rw [periodicPerturbation_at L h hs hdis x z hz]
      abel
    rw [periodicPerturbation_at L g gs hdis _ z (he.symm ▸ hm hz), he,
      periodicPerturbation_at L h hs hdis x z hz]
    have hh := hinv (x + L z)
    dsimp at hh
    have : h (x + L z) + g (x + L z + h (x + L z)) = 0 := by
      apply add_left_cancel (a := x + L z)
      simpa only [add_assoc, add_zero] using hh
    simpa only [add_assoc, add_zero] using congrArg (fun y ↦ x + y) this
  · have ho : ∀ z, x + L z ∉ K := by simpa only [not_exists] using hx
    rw [periodicPerturbation_eq_self L h hs x ho, periodicPerturbation_eq_self L g gs x ho]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicPerturbation_bijective (L : T →+ E) (h g : E → E) {K : Set E}
    (hs : ∀ x ∉ K, h x = 0) (gs : ∀ x ∉ K, g x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hl : Function.LeftInverse (fun x ↦ x + g x) (fun x ↦ x + h x))
    (hr : Function.LeftInverse (fun x ↦ x + h x) (fun x ↦ x + g x)) :
    Function.Bijective (periodicPerturbation L h) :=
  ⟨(periodicPerturbation_leftInverse L h g hs gs hdis hl).injective,
    (periodicPerturbation_leftInverse L g h gs hs hdis hr).surjective⟩

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem periodicPerturbation_preserves_level (L : T →+ E) (h : E → E) (r : E → ℝ)
    {K : Set E} (hs : ∀ x ∉ K, h x = 0)
    (hdis : ∀ x z w, x + L z ∈ K → x + L w ∈ K → z = w)
    (hr : ∀ x z, r (x + L z) = r x)
    (hl : ∀ x, r (x + h x) = r x) (x : E) :
    r (periodicPerturbation L h x) = r x := by
  classical
  by_cases hx : ∃ z, x + L z ∈ K
  · obtain ⟨z, hz⟩ := hx
    rw [periodicPerturbation_at L h hs hdis x z hz]
    calc
      r (x + h (x + L z)) = r (x + h (x + L z) + L z) := (hr _ z).symm
      _ = r ((x + L z) + h (x + L z)) := by congr 1; abel
      _ = r (x + L z) := hl _
      _ = r x := hr x z
  · rw [periodicPerturbation_eq_self L h hs x (by simpa only [not_exists] using hx)]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1732

noncomputable section WrapFile1733
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem locallyFinite_compact_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) :
    LocallyFinite (fun z : T ↦ {x | x + L z ∈ K}) := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) hy
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    (p : ℝ × E) {q : ℕ∞ω} (hh : ∀ z, ContDiffAt ℝ q h (p.1, p.2 + L z)) :
    ContDiffAt ℝ q (fun a : ℝ × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) p := by
  classical
  obtain ⟨U, hU, hfin⟩ := locallyFinite_compact_translates L hL hK p.2
  have heq : (fun a : ℝ × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) =ᶠ[𝓝 p]
      (fun a ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hU] with a ha
    apply tsum_eq_sum
    intro z hz
    apply hs
    intro hmem
    exact hz (hfin.mem_toFinset.mpr ⟨a.2, hmem, ha⟩)
  have hf : ContDiffAt ℝ q (fun a : ℝ × E ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) p := by
    apply ContDiffAt.sum
    intro z hz
    exact (hh z).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  exact hf.congr_of_eventuallyEq heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    {I : Set ℝ} (hI : IsOpen I) {q : ℕ∞ω}
    (hh : ContDiffOn ℝ q h {p | p.1 ∈ I}) :
    ContDiffOn ℝ q (fun a : ℝ × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2)
      {p | p.1 ∈ I} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_parametricPeriodization L hL hK h hs p
  intro z
  exact (hh (p.1, p.2 + L z) hp).contDiffAt
    ((hI.preimage continuous_fst).mem_nhds hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : ℝ × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) {q : ℕ∞ω}
    (hh : ContDiff ℝ q h) :
    ContDiff ℝ q (fun a : ℝ × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact contDiffAt_parametricPeriodization L hL hK h hs p (fun _ ↦ hh.contDiffAt)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1733

noncomputable section WrapFile1729
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem disjoint_period_translates_of_radius (L : T →+ E)
    {d R : ℝ} (hgap : ∀ z : T, z ≠ 0 → d ≤ ‖L z‖) (hR : 2 * R < d) (a : E) :
    ∀ x z w, x + L z ∈ closedBall a R → x + L w ∈ closedBall a R → z = w := by
  intro x z w hz hw
  by_contra hne
  have hzw : z - w ≠ 0 := sub_ne_zero.mpr hne
  have hl := hgap (z - w) hzw
  have ht := dist_triangle (x + L z) a (x + L w)
  have he : dist (x + L z) (x + L w) = ‖L (z-w)‖ := by
    simp only [dist_eq_norm, map_sub]
    congr 1
    abel
  rw [he, dist_comm a] at ht
  have hz' : dist (x + L z) a ≤ R := hz
  have hw' : dist (x + L w) a ≤ R := hw
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_nested_chart_cutoffs {G : E → E} (hG : Continuous G)
    {a : E} (hG0 : G 0 = a) {R : ℝ} (hR : 0 < R) :
    ∃ ρ η : E → ℝ, ContDiff ℝ ∞ ρ ∧ ContDiff ℝ ∞ η ∧
      HasCompactSupport η ∧
      (∀ x, R ≤ dist x a → ρ x = 0) ∧
      Function.support η ⊆ ball 0 1 ∧
      (∀ z, η z ≠ 0 → ρ (G z) = 1) ∧
      (ρ =ᶠ[𝓝 a] fun _ ↦ 1) ∧ (η =ᶠ[𝓝 (0 : E)] fun _ ↦ 1) := by
  let ρ : ContDiffBump a := ⟨R/2, R, by positivity, by linarith⟩
  have hpre : G ⁻¹' ball a (R/2) ∈ 𝓝 (0 : E) :=
    hG.continuousAt.preimage_mem_nhds (by rw [hG0]; exact ball_mem_nhds a (by positivity : (0 : ℝ) < R / 2))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hpre
  let s : ℝ := min (ε/2) (1/2)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hsε : s < ε := (min_le_left _ _).trans_lt (by linarith)
  have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let η : ContDiffBump (0 : E) := ⟨s/2, s, by positivity, by linarith⟩
  refine ⟨ρ, η, ρ.contDiff, η.contDiff, η.hasCompactSupport, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ρ.zero_of_le_dist hx
  · intro z hz
    have hdist : dist z 0 < s := by
      by_contra hn
      exact hz (η.zero_of_le_dist (le_of_not_gt hn))
    exact hdist.trans hs1
  · intro z hz
    have hdist : dist z 0 < s := by
      by_contra hn
      exact hz (η.zero_of_le_dist (le_of_not_gt hn))
    have him : G z ∈ ball a (R/2) := hb (hdist.trans hsε)
    exact ρ.one_of_mem_closedBall (ball_subset_closedBall him)
  · filter_upwards [ball_mem_nhds a (show 0 < R/2 by positivity)] with x hx
    exact ρ.one_of_mem_closedBall (ball_subset_closedBall hx)
  · filter_upwards [ball_mem_nhds (0 : E) (show 0 < s/2 by positivity)] with x hx
    exact η.one_of_mem_closedBall (ball_subset_closedBall hx)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1729

noncomputable section WrapFile1912
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace OAI.Analysis.PDE.Dirichlet

namespace ParameterDeformation

open OAI.Analysis.Calculus.SmoothExtension

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup T]

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem locallyFinite_compact_translates (L : T →+ E)
    (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) :
    LocallyFinite (fun z : T ↦ {x | x + L z ∈ K}) := by
  obtain ⟨R, hR, hb⟩ := hK.isBounded.exists_pos_norm_le
  intro x
  refine ⟨ball x 1, ball_mem_nhds x (by norm_num), ?_⟩
  apply (hL (R + (‖x‖ + 1))).subset
  rintro z ⟨y, hy, hyx⟩
  have hn := hb (y + L z) hy
  have hd : ‖y - x‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hyx
  have hny : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by simpa using norm_add_le (y - x) x
  have hz : ‖L z‖ ≤ ‖y + L z‖ + ‖y‖ := by simpa using norm_sub_le (y + L z) y
  change ‖L z‖ ≤ R + (‖x‖ + 1)
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    (p : Z × E) {q : ℕ∞ω} (hh : ∀ z, ContDiffAt ℝ q h (p.1, p.2 + L z)) :
    ContDiffAt ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) p := by
  classical
  obtain ⟨U, hU, hfin⟩ := ParameterDeformation.locallyFinite_compact_translates L hL hK p.2
  have heq : (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) =ᶠ[𝓝 p]
      (fun a ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) := by
    filter_upwards [(continuous_snd.tendsto p).eventually hU] with a ha
    apply tsum_eq_sum
    intro z hz
    apply hs
    intro hmem
    exact hz (hfin.mem_toFinset.mpr ⟨a.2, hmem, ha⟩)
  have hf : ContDiffAt ℝ q (fun a : Z × E ↦ ∑ z ∈ hfin.toFinset, h (a.1, a.2 + L z)) p := by
    apply ContDiffAt.sum
    intro z hz
    exact (hh z).comp p (contDiffAt_fst.prodMk (contDiffAt_snd.add contDiffAt_const))
  exact hf.congr_of_eventuallyEq heq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0)
    {I : Set Z} (hI : IsOpen I) {q : ℕ∞ω}
    (hh : ContDiffOn ℝ q h {p | p.1 ∈ I}) :
    ContDiffOn ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2)
      {p | p.1 ∈ I} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply ParameterDeformation.contDiffAt_parametricPeriodization L hL hK h hs p
  intro z
  exact (hh (p.1, p.2 + L z) hp).contDiffAt
    ((hI.preimage continuous_fst).mem_nhds hp)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_parametricPeriodization
    (L : T →+ E) (hL : ∀ R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K : Set E} (hK : IsCompact K) (h : Z × E → E)
    (hs : ∀ t x, x ∉ K → h (t, x) = 0) {q : ℕ∞ω}
    (hh : ContDiff ℝ q h) :
    ContDiff ℝ q (fun a : Z × E ↦ OAI.Analysis.Calculus.SmoothExtension.vectorPeriodization L (fun x ↦ h (a.1, x)) a.2) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact ParameterDeformation.contDiffAt_parametricPeriodization L hL hK h hs p (fun _ ↦ hh.contDiffAt)

end ParameterDeformation
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1912

noncomputable section WrapFile0210
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_add_integrable {n : ℕ} {a b : Space n → ℂ}
    (ha : Integrable a) (hb : Integrable b) :
    𝓕⁻ (fun ξ ↦ a ξ + b ξ) = fun x ↦ 𝓕⁻ a x + 𝓕⁻ b x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, smul_add]
  exact integral_add (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x ha) (OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x hb)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_finset_sum {n : ℕ} {I : Type*} (s : Finset I) (a : I → Space n → ℂ)
    (ha : ∀ i ∈ s, Integrable (a i)) :
    𝓕⁻ (fun ξ ↦ ∑ i ∈ s, a i ξ) = fun x ↦ ∑ i ∈ s, 𝓕⁻ (a i) x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, Finset.smul_sum]
  exact integral_finsetSum s (fun i hi ↦ OAI.Analysis.Fourier.SquareFunction.integrable_spatialPhase_smul x (ha i hi))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourierInv_const_mul {n : ℕ} (c : ℂ) (a : Space n → ℂ) :
    𝓕⁻ (fun ξ ↦ c * a ξ) = fun x ↦ c * 𝓕⁻ a x := by
  funext x
  simp only [OAI.Analysis.Fourier.SquareFunction.fourierInv_eq_spatialPhase_smul, smul_eq_mul]
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul c _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_mul_of_bounded_left {n : ℕ} {a b : Space n → ℂ}
    (ha : AEStronglyMeasurable a volume) {C : ℝ} (hC : 0 ≤ C)
    (hbnd : ∀ ξ, ‖a ξ‖ ≤ C) (hb : Integrable b) : Integrable (fun ξ ↦ a ξ * b ξ) := by
  apply (hb.norm.const_mul C).mono (ha.mul hb.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ ↦ by
    simpa only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC, abs_norm] using
      mul_le_mul_of_nonneg_right (hbnd ξ) (norm_nonneg (b ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fourierInv_finite_sum_le {n : ℕ} {I : Type*} (s : Finset I)
    (a : Space n → ℂ) (b : I → Space n → ℂ) (ha : Integrable a)
    (hb : ∀ i ∈ s, Integrable (b i)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (𝓕⁻ (fun ξ ↦ a ξ + ∑ i ∈ s, b i ξ)) p volume ≤
      eLpNorm (𝓕⁻ a) p volume + ∑ i ∈ s, eLpNorm (𝓕⁻ (b i)) p volume := by
  have hs : Integrable (fun ξ : Space n ↦ ∑ i ∈ s, b i ξ) (volume : Measure (Space n)) :=
    integrable_finsetSum s hb
  rw [fourierInv_add_integrable ha hs, fourierInv_finset_sum s b hb]
  have hsum := eLpNorm_sum_le (μ := (volume : Measure (Space n)))
    (f := fun i ↦ 𝓕⁻ (b i)) (s := s) hp
  have hadd := eLpNorm_add_le (μ := (volume : Measure (Space n)))
    (f := 𝓕⁻ a) (g := fun x ↦ ∑ i ∈ s, 𝓕⁻ (b i) x) hp
  apply hadd.trans
  apply add_le_add le_rfl
  have he : (∑ i ∈ s, 𝓕⁻ (b i)) = fun x ↦ ∑ i ∈ s, 𝓕⁻ (b i) x := by
    funext x
    simp only [Finset.sum_apply]
  rw [he] at hsum
  exact hsum

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0210

noncomputable section WrapFile0212
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_dilatedShellSymbol {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Integrable (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  apply integrable_mul_of_bounded_left
    (show AEStronglyMeasurable (fun ξ : Space n ↦ φ (Λ - ρ * ‖ξ‖)) (volume : Measure (Space n)) from
      (φ.continuous.comp (continuous_const.sub (continuous_const.mul continuous_norm))).aestronglyMeasurable)
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 φ from by positivity)
    (fun ξ ↦ SchwartzMap.norm_le_seminorm ℝ φ _)
    (𝓕 f).integrable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_dilatedShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ ρ : ℝ)
    (f : SchwartzMap (Space n) ℂ) : Continuous (dilatedShellCycles φ Λ ρ f) :=
  continuous_fourierInv_of_integrable (integrable_dilatedShellSymbol φ Λ ρ f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_dilatedShellCycles_le_maximal {n : ℕ} (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (f : SchwartzMap (Space n) ℂ) (p : ℝ≥0∞) :
    eLpNorm (dilatedShellCycles φ Λ ρ f) p volume ≤
      eLpNorm (maximalShellCycles φ Λ f) p volume := by
  apply eLpNorm_mono_enorm (continuous_dilatedShellCycles φ Λ ρ f).aestronglyMeasurable
  intro x
  rw [enorm_eq_self]
  exact le_iSup_of_le ⟨ρ, hρ⟩ le_rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_smooth_dilatedShell_le {n : ℕ} {a : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (φ : SchwartzMap ℝ ℂ) (Λ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (𝓕⁻ (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ) *
      (φ (Λ - ρ * ‖ξ‖) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ))) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume * eLpNorm (maximalShellCycles φ Λ f) p volume := by
  have H := eLpNorm_fourierInv_dilated_smooth_factor_le ha hc (show (0 : ℝ) < 1 by norm_num)
    (integrable_dilatedShellSymbol φ Λ ρ f) hp hpt
  simp only [one_smul] at H
  exact H.trans (mul_le_mul' le_rfl (eLpNorm_dilatedShellCycles_le_maximal φ Λ hρ f p))

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0212

noncomputable section WrapFile0217
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Filter
open scoped ENNReal ContDiff Topology
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def brInteriorSymbol {n : ℕ} (δ : ℝ) (J : ℕ) (ξ : Space n) : ℂ :=
  brInteriorReal δ J ξ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_brInteriorSymbol {n : ℕ} {δ : ℝ} (hδ : 0 < δ) {J : ℕ} (hJ : 2 ≤ J) :
    ContDiff ℝ ∞ (brInteriorSymbol (n := n) δ J) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_brInteriorReal hδ hJ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_brInteriorSymbol {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    HasCompactSupport (brInteriorSymbol (n := n) δ J) := by
  have he : tsupport (brInteriorSymbol (n := n) δ J) = tsupport (brInteriorReal (n := n) δ J) := by
    apply congrArg (closure : Set (Space n) → Set (Space n))
    ext ξ
    simp [Function.mem_support, brInteriorSymbol]
  unfold HasCompactSupport
  rw [he]
  exact hasCompactSupport_brInteriorReal hδ J

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_smooth_cycles_mul {n : ℕ} {a b : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hb : Integrable b) :
    Integrable (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ) * b ξ) := by
  let aS : SchwartzMap (Space n) ℂ := hc.toSchwartzMap ha
  apply integrable_mul_of_bounded_left
    (show AEStronglyMeasurable (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ)) (volume : Measure (Space n)) from
      (show Continuous (fun ξ : Space n ↦ a ((2 * Real.pi) • ξ)) from by fun_prop).aestronglyMeasurable)
    (show 0 ≤ SchwartzMap.seminorm ℝ 0 0 aS from by positivity)
    (fun ξ ↦ SchwartzMap.norm_le_seminorm ℝ aS _) hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def brInteriorCycles {n : ℕ} (δ : ℝ) (J : ℕ) (f : SchwartzMap (Space n) ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ brInteriorSymbol δ J ((2 * Real.pi) • ξ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def brShellPacket {n : ℕ} (δ : ℝ) (χ : Space n → ℂ) (j : ℕ)
    (f : SchwartzMap (Space n) ℂ) : Space n → ℂ :=
  𝓕⁻ (fun ξ : Space n ↦ brExteriorSymbol δ χ ((2 * Real.pi) • ξ) *
    (dyadicPowerProfile δ ((2 : ℝ) ^ j - (2 * Real.pi * (2 : ℝ) ^ j) * ‖ξ‖) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_unit_fourierInv {n : ℕ} (δ : ℝ) (f : SchwartzMap (Space n) ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f = 𝓕⁻ (fun ξ : Space n ↦
      (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ((2 * Real.pi) • ξ) : ℂ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ) := by
  funext x
  rw [OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz, OAI.Analysis.Fourier.Wave.angularInverse_eq_fourierInv_scaled]
  apply Real.fourierInv_congr_ae
  filter_upwards [] with ξ
  rw [Complex.real_smul, OAI.Analysis.Fourier.Wave.angularFourier_scaled]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem brInteriorCycles_finite_partition {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) {χ : Space n → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hzero : 0 ∉ tsupport χ)
    (hone : ∀ ξ, 1 / 2 ≤ ‖ξ‖ → ‖ξ‖ ≤ 2 → χ ξ = 1)
    (N : ℕ) (f : SchwartzMap (Space n) ℂ) :
    brInteriorCycles δ (J + N) f = fun x ↦ brInteriorCycles δ J f x +
      ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * brShellPacket δ χ (J + j) f x := by
  have ha := contDiff_brExteriorSymbol δ hχ hzero
  have hca := hasCompactSupport_brExteriorSymbol δ hc
  let b (j : ℕ) (ξ : Space n) : ℂ := brExteriorSymbol δ χ ((2 * Real.pi) • ξ) *
    (dyadicPowerProfile δ ((2 : ℝ) ^ (J + j) - (2 * Real.pi * (2 : ℝ) ^ (J + j)) * ‖ξ‖) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ)
  have hb (j : ℕ) : Integrable (b j) :=
    integrable_smooth_cycles_mul ha hca (integrable_dilatedShellSymbol _ _ _ f)
  have he : (fun ξ : Space n ↦ brInteriorSymbol δ (J + N) ((2 * Real.pi) • ξ) *
      (𝓕 f : SchwartzMap (Space n) ℂ) ξ) = fun ξ ↦
      brInteriorSymbol δ J ((2 * Real.pi) • ξ) * (𝓕 f : SchwartzMap (Space n) ℂ) ξ +
        ∑ j ∈ Finset.range N, Complex.ofReal (((2 : ℝ) ^ (J + j)) ^ (-δ)) * b j ξ := by
    funext ξ
    rw [brInteriorSymbol, ← bochnerRiesz_symbol_finite_partition hδ hJ hone N]
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [b]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rw [show (2 : ℝ) ^ (J + j) * (1 - 2 * Real.pi * ‖ξ‖) =
      (2 : ℝ) ^ (J + j) - (2 * Real.pi * (2 : ℝ) ^ (J + j)) * ‖ξ‖ by ring]
    ring
  change 𝓕⁻ _ = _
  rw [he, fourierInv_add_integrable
    (integrable_smooth_cycles_mul (contDiff_brInteriorSymbol hδ hJ)
      (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable)
    (integrable_finsetSum _ (fun j _ ↦ (hb j).const_mul _)),
    fourierInv_finset_sum _ _ (fun j _ ↦ (hb j).const_mul _)]
  simp_rw [fourierInv_const_mul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_brInteriorCycles {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) :
    Continuous (brInteriorCycles δ J f) :=
  continuous_fourierInv_of_integrable (integrable_smooth_cycles_mul
    (contDiff_brInteriorSymbol hδ hJ) (hasCompactSupport_brInteriorSymbol hδ J) (𝓕 f).integrable)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_bochnerRiesz_schwartz {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : ℝ) (f : SchwartzMap (Space n) ℂ) : Continuous (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) := by
  rw [bochnerRiesz_eq_fourierInv]
  exact continuous_fourierInv_of_integrable (integrable_bochnerRieszSymbol_mul hδ R
    (⇑(𝓕 f : SchwartzMap (Space n) ℂ)) (𝓕 f).integrable)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_brInteriorCycles {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Tendsto (fun N : ℕ ↦ brInteriorCycles δ (J + N) f x) atTop (𝓝 (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f x)) := by
  rw [bochnerRiesz_unit_fourierInv]
  refine tendsto_fourierInv_bounded_symbols
    (m := fun N ξ ↦ brInteriorSymbol δ (J + N) ((2 * Real.pi) • ξ))
    (C := 1) ?_ ?_ (𝓕 f).integrable ?_ x
  · intro N
    apply Continuous.aestronglyMeasurable
    exact (contDiff_brInteriorSymbol hδ (show 2 ≤ J + N by omega)).continuous.comp
      (show Continuous (fun ξ : Space n ↦ (2 * Real.pi) • ξ) from by fun_prop)
  · intro N ξ
    rw [brInteriorSymbol, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (brInteriorReal_mem_Icc hδ.le (J + N) _).1]
    exact (brInteriorReal_mem_Icc hδ.le (J + N) _).2
  · intro ξ
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_brInteriorReal hδ J ((2 * Real.pi) • ξ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_brInteriorCycles_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {J : ℕ} (hJ : 2 ≤ J) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ⊤) :
    eLpNorm (brInteriorCycles δ J f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (brInteriorSymbol (n := n) δ J)) 1 volume * eLpNorm f p volume := by
  have H := eLpNorm_frequencyHalfWave_zero_le
    (contDiff_brInteriorSymbol hδ hJ).continuous (hasCompactSupport_brInteriorSymbol hδ J)
    (show (0 : ℝ) < 1 by norm_num) f.integrable hp hpt
  rw [frequencyHalfWave_zero_eq_fourierInv] at H
  rw [← SchwartzMap.fourier_coe] at H
  simpa only [one_smul, brInteriorCycles, SchwartzMap.fourier_coe] using H

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0217

noncomputable section WrapFile0220
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem finite_dyadic_eLpNorm_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (a : X → ℂ) (T : ℕ → X → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {A B δ σ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hgap : σ < δ)
    (J N : ℕ) (F : ℝ≥0∞) (ha : eLpNorm a p μ ≤ ENNReal.ofReal B * F)
    (hT : ∀ j, eLpNorm (T j) p μ ≤
      ENNReal.ofReal (A * (((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ)) * F) :
    eLpNorm (fun x ↦ a x + ∑ j ∈ Finset.range N, T j x) p μ ≤
      ENNReal.ofReal (B + A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F := by
  let w (j : ℕ) : ℝ := ((2 : ℝ) ^ (J + j)) ^ (-δ) * ((2 : ℝ) ^ (J + j)) ^ σ
  have hw (j : ℕ) : 0 ≤ w j := by dsimp [w]; positivity
  have hs : eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, T j x) p μ ≤
      ∑ j ∈ Finset.range N, eLpNorm (T j) p μ := by
    have he : (∑ j ∈ Finset.range N, T j) = fun x ↦ ∑ j ∈ Finset.range N, T j x := by
      funext x
      simp only [Finset.sum_apply]
    rw [← he]
    exact eLpNorm_sum_le hp
  have hsum : (∑ j ∈ Finset.range N, eLpNorm (T j) p μ) ≤
      ENNReal.ofReal (A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, ENNReal.ofReal (A * w j) * F :=
        Finset.sum_le_sum (fun j _ ↦ hT j)
      _ = ENNReal.ofReal (A * (∑ j ∈ Finset.range N, w j)) * F := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg hA (hw j)),
          ← Finset.mul_sum]
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (sum_dyadic_rpow_product_le hgap J N) hA)) le_rfl
  calc
    _ ≤ eLpNorm a p μ + eLpNorm (fun x ↦ ∑ j ∈ Finset.range N, T j x) p μ := eLpNorm_add_le hp
    _ ≤ ENNReal.ofReal B * F + ENNReal.ofReal (A * (1 - (2 : ℝ) ^ (σ - δ))⁻¹) * F := add_le_add ha (hs.trans hsum)
    _ = _ := by
      rw [← add_mul, ← ENNReal.ofReal_add hB (mul_nonneg hA (dyadic_rpow_sum_constant_pos hgap).le)]

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0220

noncomputable section WrapFile0221
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform
open scoped ENNReal ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_weighted_brShellPacket_le {n : ℕ} {δ σ C K : ℝ}
    {χ : Space n → ℂ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hzero : 0 ∉ tsupport χ) (hK : 0 ≤ K) (_ : 0 ≤ C)
    (hkernel : eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (brExteriorSymbol δ χ)) 1 volume ≤ ENNReal.ofReal K)
    (j : ℕ) (f : SchwartzMap (Space n) ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hshell : eLpNorm (maximalShellCycles (dyadicPowerProfile δ) ((2 : ℝ) ^ j) f) p volume ≤
      ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ σ) * eLpNorm f p volume) :
    eLpNorm (fun x ↦ Complex.ofReal (((2 : ℝ) ^ j) ^ (-δ)) * brShellPacket δ χ j f x) p volume ≤
      ENNReal.ofReal ((K * C) * (((2 : ℝ) ^ j) ^ (-δ) * ((2 : ℝ) ^ j) ^ σ)) * eLpNorm f p volume := by
  have H := eLpNorm_smooth_dilatedShell_le (contDiff_brExteriorSymbol δ hχ hzero)
    (hasCompactSupport_brExteriorSymbol δ hc) (dyadicPowerProfile δ) ((2 : ℝ) ^ j)
    (show 0 < 2 * Real.pi * (2 : ℝ) ^ j by positivity) f hp hpt
  have H' : eLpNorm (brShellPacket δ χ j f) p volume ≤
      ENNReal.ofReal K * (ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ σ) * eLpNorm f p volume) :=
    H.trans (mul_le_mul' hkernel hshell)
  change eLpNorm ((Complex.ofReal (((2 : ℝ) ^ j) ^ (-δ))) • brShellPacket δ χ j f) p volume ≤ _
  rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((2 : ℝ) ^ j) ^ (-δ))]
  apply (mul_le_mul' le_rfl H').trans_eq
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_angularInverse_kernel_bound {n : ℕ} {a : Space n → ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) :
    ∃ K : ℝ, 0 < K ∧ eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume ≤ ENNReal.ofReal K := by
  let D := eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse a) 1 volume
  have hD : D ≠ ⊤ := (memLp_one_iff_integrable.mpr (integrable_angularInverse_cutoff ha hc)).eLpNorm_ne_top
  refine ⟨D.toReal + 1, by positivity, ?_⟩
  calc
    D = ENNReal.ofReal D.toReal := (ENNReal.ofReal_toReal hD).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0221
