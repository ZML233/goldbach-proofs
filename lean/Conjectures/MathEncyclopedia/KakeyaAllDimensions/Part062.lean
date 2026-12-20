import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part042
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part043
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part045
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part047
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part048
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part049
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part051

noncomputable section WrapFile1824
noncomputable section
open Set MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceQuotient_holder_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) :
    (∀ x, ‖OAI.Analysis.PDE.Weak.differenceQuotient v h u x‖ ≤ ‖D‖ * ‖v‖) ∧
    (∀ x y, ‖OAI.Analysis.PDE.Weak.differenceQuotient v h u x - OAI.Analysis.PDE.Weak.differenceQuotient v h u y‖ ≤
      (‖D‖ * ‖v‖) * (dist x y) ^ α) := by
  have hc (x : E) : Continuous (fun t : ℝ => fderiv ℝ u (x + t • (h • v)) v) :=
    ((hu.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  constructor
  · intro x
    rw [OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v x hh]
    have hb (t : ℝ) (_ : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖fderiv ℝ u (x + t • (h • v)) v‖ ≤ ‖D‖ * ‖v‖ := by
      rw [← hD]
      exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value D _).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le D _) (norm_nonneg v))
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  · intro x y
    rw [OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v x hh, OAI.Analysis.PDE.Weak.differenceQuotient_eq_integral u hu v y hh,
      ← intervalIntegral.integral_sub ((hc x).intervalIntegrable 0 1) ((hc y).intervalIntegrable 0 1)]
    have hb (t : ℝ) (_ : t ∈ Set.uIoc (0 : ℝ) 1) :
        ‖fderiv ℝ u (x + t • (h • v)) v - fderiv ℝ u (y + t • (h • v)) v‖ ≤
          (‖D‖ * ‖v‖) * (dist x y) ^ α := by
      rw [← hD, ← hD, ← sub_apply]
      have hdist : dist (x + t • (h • v)) (y + t • (h • v)) = dist x y := dist_add_right _ _ _
      calc
        _ ≤ ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value D (x + t • (h • v)) - OAI.Analysis.Normed.Function.Holder.HolderMap.value D (y + t • (h • v))‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖D‖ * (dist x y) ^ α) * ‖v‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
          simpa only [hdist] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le D (x + t • (h • v)) (y + t • (h • v))
        _ = _ := by ring
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hb

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def differenceHolder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α := by
  have hb := differenceQuotient_holder_bounds u hu D hD v hh
  have hc : Continuous (OAI.Analysis.PDE.Weak.differenceQuotient v h u) :=
    continuous_const.smul ((hu.continuous.comp (continuous_id.add continuous_const)).sub hu.continuous)
  let f : E →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (OAI.Analysis.PDE.Weak.differenceQuotient v h u) hc (‖D‖ * ‖v‖) hb.1
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα f hb.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem differenceHolder_value {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) (x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (differenceHolder hα u hu D hD v hh) x = OAI.Analysis.PDE.Weak.differenceQuotient v h u x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceHolder_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {α : ℝ} (hα : 0 ≤ α) (u : E → F) (hu : ContDiff ℝ 1 u)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap E (E →L[ℝ] F) α) (hD : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ u x)
    (v : E) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceHolder hα u hu D hD v hh‖ ≤ ‖D‖ * ‖v‖ := by
  have hb := differenceQuotient_holder_bounds u hu D hD v hh
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (by positivity) _ hb.1 hb.2

end OAI.Analysis.PDE.Schauder
end
end WrapFile1824

noncomputable section WrapFile1825
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_differenceQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (u : E → F) (hu : ContDiff ℝ n u) (v : E) (h : ℝ) :
    ContDiff ℝ n (OAI.Analysis.PDE.Weak.differenceQuotient v h u) :=
  ((hu.comp (contDiff_id.add contDiff_const)).sub hu).const_smul _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_differenceQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (hu : Differentiable ℝ u) (v : E) (h : ℝ) (x : E) :
    fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u) x = OAI.Analysis.PDE.Weak.differenceQuotient v h (fderiv ℝ u) x := by
  have hd : HasFDerivAt (fun y => u (y + h • v)) (fderiv ℝ u (x + h • v)) x :=
    (hasFDerivAt_comp_add_right (h • v)).mpr (hu (x + h • v)).hasFDerivAt
  exact ((hd.sub (hu x).hasFDerivAt).const_smul (h⁻¹)).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_differenceQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (hu : ContDiff ℝ 2 u) (v : E) (h : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u)) x =
      OAI.Analysis.PDE.Weak.differenceQuotient v h (fderiv ℝ (fderiv ℝ u)) x := by
  have he : fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u) = OAI.Analysis.PDE.Weak.differenceQuotient v h (fderiv ℝ u) :=
    funext (fderiv_differenceQuotient u (hu.differentiable (by norm_num)) v h)
  rw [he]
  exact fderiv_differenceQuotient (fderiv ℝ u)
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) v h x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem tendsto_differenceQuotient {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : E → F) (v x : E) (hu : DifferentiableAt ℝ u x) :
    Tendsto (fun h => OAI.Analysis.PDE.Weak.differenceQuotient v h u x) (𝓝[≠] 0) (𝓝 (fderiv ℝ u x v)) := by
  exact (hu.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero

end OAI.Analysis.PDE.Schauder
end
end WrapFile1825

noncomputable section WrapFile1826
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bilinear_difference_identity {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : A →L[ℝ] B →L[ℝ] C) (I a₀ a₁ : A) (b₀ b₁ : B) (t : ℝ) :
    L (I - a₀) (t • (b₁ - b₀)) =
      t • (L (I - a₁) b₁ - L (I - a₀) b₀) + L (t • (a₁ - a₀)) b₁ := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_sub]
  abel

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem nondivergence_differenceQuotient {m : ℕ}
    (B : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ)
    (u f : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (v : EuclideanSpace ℝ (Fin m)) (h : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (hx : nondivergenceOperator (fun y => 1 - B y) u x = f x)
    (hx' : nondivergenceOperator (fun y => 1 - B y) u (x + h • v) = f (x + h • v)) :
    nondivergenceOperator (fun y => 1 - B y) (OAI.Analysis.PDE.Weak.differenceQuotient v h u) x =
      OAI.Analysis.PDE.Weak.differenceQuotient v h f x +
        matrixHessianFunctional (OAI.Analysis.PDE.Weak.differenceQuotient v h B x)
          (fderiv ℝ (fderiv ℝ u) (x + h • v)) := by
  change matrixHessianFunctional (1 - B x) (fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Weak.differenceQuotient v h u)) x) = _
  rw [second_fderiv_differenceQuotient u hu v h x]
  have hid := bilinear_difference_identity (matrixHessianFunctionalCLM m) 1 (B x) (B (x + h • v))
    (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) (x + h • v)) (h⁻¹)
  change matrixHessianFunctional (1 - B x) (OAI.Analysis.PDE.Weak.differenceQuotient v h (fderiv ℝ (fderiv ℝ u)) x) =
    h⁻¹ • (nondivergenceOperator (fun y => 1 - B y) u (x + h • v) -
      nondivergenceOperator (fun y => 1 - B y) u x) +
      matrixHessianFunctional (OAI.Analysis.PDE.Weak.differenceQuotient v h B x) (fderiv ℝ (fderiv ℝ u) (x + h • v)) at hid
  rw [hx, hx'] at hid
  exact hid

end OAI.Analysis.PDE.Schauder
end
end WrapFile1826

noncomputable section WrapFile1827
noncomputable section
open Set
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Weak

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingFirstGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingFirstSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingHessianGroup (m : ℕ) : NormedAddCommGroup (EuclideanHessian m) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingHessianSpace (m : ℕ) : NormedSpace ℝ (EuclideanHessian m) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingFunctionalGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanHessian m →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingFunctionalSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanHessian m →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingMatrixGroup (m : ℕ) : NormedAddCommGroup (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedAddCommGroup (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingMatrixSpace (m : ℕ) : NormedSpace ℝ (Matrix (Fin m) (Fin m) ℝ) :=
  inferInstanceAs (NormedSpace ℝ (Fin m → Fin m → ℝ))
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingMatrixDerivativeGroup (m : ℕ) :
    NormedAddCommGroup (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance forcingMatrixDerivativeSpace (m : ℕ) :
    NormedSpace ℝ (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderTranslation {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (z : E) : OAI.Analysis.Normed.Function.Holder.HolderMap E F α :=
  holderIsometricPullback hα (fun x => x + z) (Isometry.of_dist_eq (fun _ _ => dist_add_right _ _ _)) f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem holderTranslation_value {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (z x : E) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (holderTranslation hα f z) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (x + z) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_holderTranslation_le {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ} (hα : 0 ≤ α)
    (f : OAI.Analysis.Normed.Function.Holder.HolderMap E F α) (z : E) : ‖holderTranslation hα f z‖ ≤ ‖f‖ :=
  norm_holderIsometricPullback_le _ _ _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def differenceEquationForcing {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (B : EuclideanSpace ℝ (Fin m) → (Fin m → Fin m → ℝ)) (hB : ContDiff ℝ 1 B)
    (DB : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) α)
    (hDB : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DB x = fderiv ℝ B x)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f)
    (Df : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hDf : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Df x = fderiv ℝ f x)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α)
    (v : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : h ≠ 0) :
    OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α :=
  differenceHolder hα f hf Df hDf v hh +
    OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (matrixCoefficientField (differenceHolder hα B hB DB hDB v hh))
      (holderTranslation hα H (h • v))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differenceEquationForcing_value {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (B : EuclideanSpace ℝ (Fin m) → (Fin m → Fin m → ℝ)) (hB : ContDiff ℝ 1 B)
    (DB : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) α)
    (hDB : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DB x = fderiv ℝ B x)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f)
    (Df : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hDf : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Df x = fderiv ℝ f x)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α)
    (v : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : h ≠ 0) (x : EuclideanSpace ℝ (Fin m)) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (differenceEquationForcing hα B hB DB hDB f hf Df hDf H v hh) x =
      OAI.Analysis.PDE.Weak.differenceQuotient v h f x +
        matrixHessianFunctional (OAI.Analysis.PDE.Weak.differenceQuotient v h B x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value H (x + h • v)) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_matrix_forcing_of_bounds {m : ℕ} {α p q : ℝ} (hα : 0 ≤ α)
    (g : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (b : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ((Fin m → Fin m → ℝ)) α)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α)
    (z : EuclideanSpace ℝ (Fin m)) (hg : ‖g‖ ≤ p) (hb : ‖b‖ ≤ q) :
    ‖g + OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (matrixCoefficientField b) (holderTranslation hα H z)‖ ≤
      p + 2 * ((m : ℝ) * m) * q * ‖H‖ := by
  have hq : 0 ≤ q := (norm_nonneg b).trans hb
  have ha : ‖matrixCoefficientField b‖ ≤ ((m : ℝ) * m) * q :=
    (norm_matrixCoefficientField_le b).trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have ht : ‖holderTranslation hα H z‖ ≤ ‖H‖ := norm_holderTranslation_le hα H z
  have hp : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (matrixCoefficientField b) (holderTranslation hα H z)‖ ≤
      2 * ‖matrixCoefficientField b‖ * ‖holderTranslation hα H z‖ :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα (matrixCoefficientField b) (holderTranslation hα H z)
  have hp' : ‖OAI.Analysis.Normed.Function.Holder.HolderMap.action hα (matrixCoefficientField b) (holderTranslation hα H z)‖ ≤
      2 * ((m : ℝ) * m) * q * ‖H‖ := by
    apply hp.trans
    calc
      _ ≤ (2 * (((m : ℝ) * m) * q)) * ‖H‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) ht (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add hg hp')

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_differenceEquationForcing_le {m : ℕ} {α : ℝ} (hα : 0 ≤ α)
    (B : EuclideanSpace ℝ (Fin m) → (Fin m → Fin m → ℝ)) (hB : ContDiff ℝ 1 B)
    (DB : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m))
      (EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin m → Fin m → ℝ)) α)
    (hDB : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value DB x = fderiv ℝ B x)
    (f : EuclideanSpace ℝ (Fin m) → ℝ) (hf : ContDiff ℝ 1 f)
    (Df : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hDf : ∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value Df x = fderiv ℝ f x)
    (H : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanHessian m) α)
    (v : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : h ≠ 0) :
    ‖differenceEquationForcing hα B hB DB hDB f hf Df hDf H v hh‖ ≤
      (‖Df‖ + 2 * ((m : ℝ) * m) * ‖DB‖ * ‖H‖) * ‖v‖ := by
  have hg : ‖differenceHolder hα f hf Df hDf v hh‖ ≤ ‖Df‖ * ‖v‖ :=
    norm_differenceHolder_le hα f hf Df hDf v hh
  have hb : ‖differenceHolder hα B hB DB hDB v hh‖ ≤ ‖DB‖ * ‖v‖ :=
    norm_differenceHolder_le hα B hB DB hDB v hh
  have hbound := norm_matrix_forcing_of_bounds hα
    (differenceHolder hα f hf Df hDf v hh) (differenceHolder hα B hB DB hDB v hh) H (h • v)
    hg hb
  exact hbound.trans_eq (by ring)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1827

noncomputable section WrapFile1818
noncomputable section
open Set Metric
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_cutoff_schauder {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R) :
    ∃ C > 0, ∀ (B : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
      (_ : ∀ x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value B x = 0),
      2 * ((m : ℝ) * m * ‖B‖) * ‖poissonHolderOperator hm hα hα1 R‖ ≤ 1 / 2 →
      (∀ x, (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B x).PosDef) →
      ∀ (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 2 u →
      ∀ (F U : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
        (V : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α),
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value U x = u x) →
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = fderiv ℝ u x) →
      (∀ x ∈ Function.support χ, nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value B y) u x = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x) →
      ∃ W : GlobalC2Holder m α, globalC2Value W = (fun x => χ x * u x) ∧
        ‖W‖ ≤ C * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖)) := by
  let I : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α := OAI.Analysis.Normed.Function.Holder.HolderMap.constant 1
  let P := poissonHolderOperator hm hα hα1 R
  obtain ⟨C₀, hC₀, hbound⟩ := cutoffJetForcing_uniform_bound hα.le hα1.le χ hχ hχc
  let C := (2 * ‖P‖ + 1) * C₀ * (‖I‖ + 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro B hB hhalf hPD u hu F U V hU hV heq
  have hsmall : 2 * ((m : ℝ) * m * ‖B‖) * ‖P‖ < 1 := lt_of_le_of_lt hhalf (by norm_num)
  let A := I - B
  let T := smallMatrixSolutionOperator hm hα hα1 B hB hsmall
  let G : SupportedHolder m α R :=
    ⟨cutoffJetForcing hα.le hα1.le A χ hχ hχc F U V, by
      intro x hx
      exact cutoffJetForcing_zero hα.le hα1.le A χ hχ hχc F U V x (fun h => hx (hχR h))⟩
  obtain ⟨W, hW, hn⟩ := compact_C2_small_coefficient_holder hm hα hα1 B hB hsmall hPD
    (fun x => χ x * u x) ((hχ.of_le (by norm_num)).mul hu) hχc.mul_right G (by
      intro x
      exact cutoffJetForcing_equation hα.le hα1.le A χ u hχ hχc hu F U V hU hV heq x)
  refine ⟨W, hW, ?_⟩
  have hT : ‖T‖ ≤ 2 * ‖P‖ := smallMatrixSolutionOperator_norm_le hm hα hα1 B hB hsmall hhalf
  have hA : ‖A‖ ≤ (‖I‖ + 1) * (1 + ‖B‖) := by
    apply (norm_sub_le I B).trans
    nlinarith only [norm_nonneg I, norm_nonneg B, mul_nonneg (norm_nonneg I) (norm_nonneg B)]
  have hG : ‖G‖ ≤ C₀ * (‖I‖ + 1) * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖)) := by
    apply (hbound A F U V).trans
    have hj : 0 ≤ ‖U‖ + ‖V‖ := by positivity
    have hi : 1 ≤ ‖I‖ + 1 := by linarith [norm_nonneg I]
    have hf : ‖F‖ ≤ (‖I‖ + 1) * ‖F‖ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hi (norm_nonneg F)
    have ha := mul_le_mul_of_nonneg_right hA hj
    calc
      C₀ * (‖F‖ + ‖A‖ * (‖U‖ + ‖V‖)) ≤
          C₀ * ((‖I‖ + 1) * ‖F‖ + ((‖I‖ + 1) * (1 + ‖B‖)) * (‖U‖ + ‖V‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add hf ha) hC₀.le
      _ = _ := by ring
  calc
    ‖W‖ ≤ ‖T‖ * ‖G‖ := hn
    _ ≤ (2 * ‖P‖) * (C₀ * (‖I‖ + 1) * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖))) :=
      mul_le_mul hT hG (norm_nonneg G) (by positivity)
    _ ≤ C * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖)) := by
      dsimp only [C]
      have hh : 0 ≤ C₀ * (‖I‖ + 1) * (‖F‖ + (1 + ‖B‖) * (‖U‖ + ‖V‖)) := by positivity
      nlinarith only [hh]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1818

noncomputable section WrapFile1819
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cutoff_limit_C2_of_uniform_equations {m : ℕ} (hm : 3 ≤ m) {α R : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (u : ℕ → EuclideanSpace ℝ (Fin m) → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    (U : ℕ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (V : ℕ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α)
    (hU : ∀ k x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (U k) x = u k x)
    (hV : ∀ k x, OAI.Analysis.Normed.Function.Holder.HolderMap.value (V k) x = fderiv ℝ (u k) x)
    (B : ℕ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α)
    (F : ℕ → OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α)
    (hB : ∀ k x, x ∉ closedBall 0 R → OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) x = 0)
    (hhalf : ∀ k, 2 * ((m : ℝ) * m * ‖B k‖) * ‖OAI.Analysis.PDE.Schauder.poissonHolderOperator hm hα hα1 R‖ ≤ 1 / 2)
    (hPD : ∀ k x, (1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) x).PosDef)
    {N K N₀ N₁ : ℝ} (hBN : ∀ k, ‖B k‖ ≤ N) (hFK : ∀ k, ‖F k‖ ≤ K)
    (hUN : ∀ k, ‖U k‖ ≤ N₀) (hVN : ∀ k, ‖V k‖ ≤ N₁)
    (χ : EuclideanSpace ℝ (Fin m) → ℝ) (hχ : ContDiff ℝ 3 χ) (hχc : HasCompactSupport χ)
    (hχR : tsupport χ ⊆ closedBall 0 R)
    (heq : ∀ k x, x ∈ Function.support χ →
      OAI.Analysis.PDE.Schauder.nondivergenceOperator (fun y => 1 - OAI.Analysis.Normed.Function.Holder.HolderMap.value (B k) y) (u k) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value (F k) x)
    (w : EuclideanSpace ℝ (Fin m) → ℝ)
    (hw : ∀ x, Tendsto (fun k => u k x) atTop (𝓝 (w x))) :
    ContDiff ℝ 2 (fun x => χ x * w x) := by
  obtain ⟨C, hC, hc⟩ := OAI.Analysis.PDE.Schauder.uniform_cutoff_schauder hm hα hα1 χ hχ hχc hχR
  have hex (k : ℕ) := hc (B k) (hB k) (hhalf k) (hPD k)
    (u k) (hu k) (F k) (U k) (V k) (hU k) (hV k) (heq k)
  choose W hW hnorm using hex
  let M := C * (|K| + (1 + |N|) * (|N₀| + |N₁|))
  have hb (k) : ‖W k‖ ≤ M := by
    apply (hnorm k).trans
    dsimp only [M]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply add_le_add ((hFK k).trans (le_abs_self K))
    apply mul_le_mul
    · exact add_le_add le_rfl ((hBN k).trans (le_abs_self N))
    · exact add_le_add ((hUN k).trans (le_abs_self N₀)) ((hVN k).trans (le_abs_self N₁))
    · positivity
    · positivity
  rw [contDiff_iff_contDiffAt]
  intro x
  have hx : x ∈ interior (closedBall x 1) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x zero_lt_one)
  have hh := OAI.Analysis.PDE.Schauder.globalC2Holder_pointwise_limit hα (isCompact_closedBall x 1)
    (convex_closedBall x 1) W hb (fun y => χ y * w y) (by
      intro y _
      simpa only [hW] using (tendsto_const_nhds.mul (hw y)))
  exact (hh.1 x hx).contDiffAt (isOpen_interior.mem_nhds hx)

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1819

noncomputable section WrapFile1410
open Set
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x v : E) :
    fderiv ℝ (u ∘ e) x v = fderiv ℝ u (e x) (e v) := by
  have hd := ((hu (e x)).hasFDerivAt.comp x
    e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fderiv_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖fderiv ℝ u (e x)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [fderiv_isometry_comp e u hu]
  simpa only [e.norm_map] using (fderiv ℝ u (e x)).le_opNorm (e v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_second_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_second_sub_isometry_comp_le (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bilinear_norm_eq_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ = ‖B‖ := by
  apply le_antisymm (OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e A B h)
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback e.symm B A
  intro v w
  simpa only [LinearIsometryEquiv.apply_symm_apply] using (h (e.symm v) (e.symm w)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fderiv_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : Differentiable ℝ u) (x : E) :
    ‖fderiv ℝ (u ∘ e) x‖ = ‖fderiv ℝ u (e x)‖ := by
  apply le_antisymm (norm_fderiv_isometry_comp_le e u hu x)
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have h := (fderiv ℝ (u ∘ e) x).le_opNorm (e.symm v)
  simpa only [fderiv_isometry_comp e u hu, LinearIsometryEquiv.apply_symm_apply,
    e.symm.norm_map] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_second_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ = ‖fderiv ℝ (fderiv ℝ u) (e x)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_second_sub_isometry_comp (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ =
      ‖fderiv ℝ (fderiv ℝ u) (e x) - fderiv ℝ (fderiv ℝ u) (e y)‖ := by
  apply bilinear_norm_eq_isometric_pullback e
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap y v w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem C2Holder_norm_le_isometry_pullback
    {Ω K : Set F} (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 2 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (V : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (preimage_mono hΩK : e ⁻¹' Ω ⊆ e ⁻¹' K) α)
    (h0 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (h1 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (h2 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x)
    (hv0 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.value V x = u (e x))
    (hv1 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V x = fderiv ℝ (u ∘ e) x)
    (hv2 : ∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ (u ∘ e)) x) :
    ‖U‖ ≤ ‖V‖ := by
  let lift (x : K) : e ⁻¹' K := ⟨e.symm x, by simpa only [mem_preimage,
    LinearIsometryEquiv.apply_symm_apply] using x.property⟩
  have he (x : K) : e (lift x) = (x : F) := e.apply_symm_apply x
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg V)
  · intro x
    rw [h0, ← he x, ← hv0]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value V).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le V)
  · intro x
    rw [h1, ← he x, ← norm_fderiv_isometry_comp e u (hu.differentiable (by norm_num)), ← hv1]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V).norm_coe_le_norm _).trans
      (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le V)
  · intro x
    rw [h2, ← he x, ← norm_second_isometry_comp e u hu, ← hv2]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le V.val.2.2 _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · intro x y
    rw [h2, h2, ← he x, ← he y, ← norm_second_sub_isometry_comp e u hu, ← hv2, ← hv2]
    have h := OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder V (lift x) (lift y)
    have hd : dist (lift x) (lift y) = dist x y := by
      exact e.symm.isometry.dist_eq x y
    simpa only [hd, Subtype.dist_eq, e.isometry.dist_eq] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_bounded_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) {K : Set F}
    (f : K →ᵇ ℝ) (g : (e ⁻¹' K) →ᵇ ℝ)
    (h : ∀ x : e ⁻¹' K, g x = f ⟨e x, x.property⟩) : ‖g‖ = ‖f‖ := by
  apply le_antisymm
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr
    intro x
    rw [h]
    exact f.norm_coe_le_norm _
  · apply (BoundedContinuousFunction.norm_le (norm_nonneg g)).mpr
    intro x
    let y : e ⁻¹' K := ⟨e.symm x, by simpa only [mem_preimage,
      LinearIsometryEquiv.apply_symm_apply] using x.property⟩
    have heq : g y = f x := by
      rw [h]
      congr 1
      exact Subtype.ext (e.apply_symm_apply x)
    rw [← heq]
    exact g.norm_coe_le_norm y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_C2Holder_isometry_pullback
    {Ω K : Set F} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K) {α : ℝ} (hα : 0 ≤ α)
    (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ) (hu : ContDiff ℝ 3 u)
    (U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (h0 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = u x)
    (h1 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ u x)
    (h2 : ∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ u) x) :
    ∃ V : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) (preimage_mono hΩK : e ⁻¹' Ω ⊆ e ⁻¹' K) α,
      ContDiff ℝ 3 (u ∘ e) ∧ ‖V‖ = ‖U‖ ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.value V x = u (e x)) ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative V x = fderiv ℝ (u ∘ e) x) ∧
      (∀ x : e ⁻¹' K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative V x = fderiv ℝ (fderiv ℝ (u ∘ e)) x) := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have huv : ContDiff ℝ 3 (u ∘ e) := hu.comp e.contDiff
  have hval (x : E) (hx : x ∈ e ⁻¹' K) : ‖u (e x)‖ ≤ ‖U‖ := by
    rw [← h0 ⟨e x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value U).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le U)
  have hfirst (x : E) (hx : x ∈ e ⁻¹' K) : ‖fderiv ℝ (u ∘ e) x‖ ≤ ‖U‖ := by
    apply (norm_fderiv_isometry_comp_le e u (hu2.differentiable (by norm_num)) x).trans
    rw [← h1 ⟨e x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U).norm_coe_le_norm _).trans
      (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le U)
  have hsecond (x : E) (hx : x ∈ e ⁻¹' K) : ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x‖ ≤ ‖U‖ := by
    apply (norm_second_isometry_comp_le e u hu2 x).trans
    rw [← h2 ⟨e x, hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le U.val.2.2 _).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hholder (x : E) (hx : x ∈ e ⁻¹' K) (y : E) (hy : y ∈ e ⁻¹' K) :
      ‖fderiv ℝ (fderiv ℝ (u ∘ e)) x - fderiv ℝ (fderiv ℝ (u ∘ e)) y‖ ≤
        ‖U‖ * dist x y ^ α := by
    apply (norm_second_sub_isometry_comp_le e u hu2 x y).trans
    rw [← h2 ⟨e x, hx⟩, ← h2 ⟨e y, hy⟩]
    simpa only [Subtype.dist_eq, e.isometry.dist_eq] using
      OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder U ⟨e x, hx⟩ ⟨e y, hy⟩
  let V := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff (hΩ.preimage e.continuous) (preimage_mono hΩK)
    hα (u ∘ e) (huv.of_le (by norm_num)) hval hfirst hsecond hholder
  refine ⟨V, huv, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  apply le_antisymm ?_ (C2Holder_norm_le_isometry_pullback hΩK hα e u hu2 U V
    h0 h1 h2 (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl))
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg U)
  · intro x
    exact hval x x.property
  · intro x
    exact hfirst x x.property
  · intro x
    exact hsecond x x.property
  · intro x y
    exact hholder x x.property y y.property

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1410

noncomputable section WrapFile1411
open Set InnerProductSpace
open scoped ContDiff
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) : E →L[ℝ] E :=
  e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp e.toContinuousLinearEquiv.toContinuousLinearMap)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem isometryConjugate_apply (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v : E) :
    isometryConjugate e A v = e.symm (A (e v)) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_isometryConjugate_le (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [isometryConjugate_apply, e.symm.norm_map, e.norm_map] using A.le_opNorm (e v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem isometryConjugate_symm (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    isometryConjugate e.symm (isometryConjugate e A) = A := by
  ext v
  simp only [isometryConjugate_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem norm_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    ‖isometryConjugate e A‖ = ‖A‖ := by
  apply le_antisymm (norm_isometryConjugate_le e A)
  simpa only [isometryConjugate_symm] using norm_isometryConjugate_le e.symm (isometryConjugate e A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem isometryConjugate_sub (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    isometryConjugate e (A - B) = isometryConjugate e A - isometryConjugate e B := by
  ext v
  simp only [isometryConjugate_apply, sub_apply, map_sub]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem inner_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) (v w : E) :
    inner ℝ (isometryConjugate e A v) w = inner ℝ (A (e v)) (e w) := by
  rw [← e.inner_map_map]
  simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isometryConjugate_isSymmetric (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F)
    (hA : A.toLinearMap.IsSymmetric) : (isometryConjugate e A).toLinearMap.IsSymmetric := by
  intro v w
  change inner ℝ (isometryConjugate e A v) w = inner ℝ v (isometryConjugate e A w)
  have hr : inner ℝ v (isometryConjugate e A w) = inner ℝ (e v) (A (e w)) := by
    rw [← e.inner_map_map]
    simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [inner_isometryConjugate, hr]
  exact hA (e v) (e w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_isometryConjugate_field (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) (hA : Continuous A) :
    Continuous (fun x ↦ isometryConjugate e (A (e x))) := by
  exact continuous_const.clm_comp ((hA.comp e.continuous).clm_comp continuous_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_isometryConjugate_field (e : E ≃ₗᵢ[ℝ] F)
    (A : F → F →L[ℝ] F) {k : WithTop ℕ∞} (hA : ContDiff ℝ k A) :
    ContDiff ℝ k (fun x ↦ isometryConjugate e (A (e x))) := by
  exact contDiff_const.clm_comp ((hA.comp e.contDiff).clm_comp contDiff_const)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isometryConjugate_elliptic (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) {lam : ℝ}
    (hA : ∀ v : F, lam * ‖v‖ ^ 2 ≤ inner ℝ (A v) v) (v : E) :
    lam * ‖v‖ ^ 2 ≤ inner ℝ (isometryConjugate e A v) v := by
  rw [inner_isometryConjugate]
  simpa only [e.norm_map] using hA (e v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isometryConjugate_holder (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    {K : Set F} {M α : ℝ}
    (hA : ∀ x ∈ K, ∀ y ∈ K, ‖A x - A y‖ ≤ M * dist x y ^ α)
    {x y : E} (hx : x ∈ e ⁻¹' K) (hy : y ∈ e ⁻¹' K) :
    ‖isometryConjugate e (A (e x)) - isometryConjugate e (A (e y))‖ ≤
      M * dist x y ^ α := by
  rw [← isometryConjugate_sub, norm_isometryConjugate]
  simpa only [e.isometry.dist_eq] using hA (e x) hx (e y) hy

section FiniteDimensional
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessianOperator_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (u : F → ℝ)
    (hu : ContDiff ℝ 2 u) (x : E) :
    fderiv ℝ (gradient (u ∘ e)) x =
      isometryConjugate e (fderiv ℝ (gradient u) (e x)) := by
  ext v
  apply ext_inner_right ℝ
  intro w
  rw [inner_isometryConjugate]
  rw [OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at (hu.comp e.contDiff).contDiffAt,
    OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient_at hu.contDiffAt]
  exact second_fderiv_comp_between u hu e.toContinuousLinearEquiv.toContinuousLinearMap x v w

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isometryConjugate_comp (e : E ≃ₗᵢ[ℝ] F) (A B : F →L[ℝ] F) :
    (isometryConjugate e A).comp (isometryConjugate e B) = isometryConjugate e (A.comp B) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trace_isometryConjugate (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    LinearMap.trace ℝ E (isometryConjugate e A).toLinearMap =
      LinearMap.trace ℝ F A.toLinearMap := by
  change LinearMap.trace ℝ E (e.symm.toLinearEquiv.conj A.toLinearMap) = _
  exact LinearMap.trace_conj' _ _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ellipticTrace_isometry_pullback (e : E ≃ₗᵢ[ℝ] F) (A : F → F →L[ℝ] F)
    (u : F → ℝ) (hu : ContDiff ℝ 2 u) (x : E) :
    OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ isometryConjugate e (A (e y))) (u ∘ e) x =
      OAI.Analysis.PDE.Elliptic.ellipticTrace A u (e x) := by
  unfold OAI.Analysis.PDE.Elliptic.ellipticTrace
  rw [hessianOperator_isometry_pullback e u hu, isometryConjugate_comp,
    trace_isometryConjugate]

end FiniteDimensional
end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1411

noncomputable section WrapFile1417
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isometryConjugate_adjoint (e : E ≃ₗᵢ[ℝ] F) (A : F →L[ℝ] F) :
    (isometryConjugate e A).adjoint = isometryConjugate e A.adjoint := by
  ext v
  apply ext_inner_right ℝ
  intro w
  calc
    inner ℝ ((isometryConjugate e A).adjoint v) w = inner ℝ v (isometryConjugate e A w) :=
      ContinuousLinearMap.adjoint_inner_left _ _ _
    _ = inner ℝ (e v) (A (e w)) := by
      rw [← e.inner_map_map]
      simp only [isometryConjugate_apply, LinearIsometryEquiv.apply_symm_apply]
    _ = inner ℝ (A.adjoint (e v)) (e w) := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    _ = inner ℝ (isometryConjugate e A.adjoint v) w := (inner_isometryConjugate e A.adjoint v w).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isometryConjugate_pullback (e : E ≃ₗᵢ[ℝ] F) (J A : F →L[ℝ] F) :
    isometryConjugate e (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator J A) =
      OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (isometryConjugate e J) (isometryConjugate e A) := by
  unfold OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator
  rw [isometryConjugate_adjoint]
  ext v
  simp only [ContinuousLinearMap.comp_apply, isometryConjugate_apply,
    LinearIsometryEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_isometry_conjugate_map (e : E ≃ₗᵢ[ℝ] F) (P : F → F)
    (hP : Differentiable ℝ P) (x : E) :
    fderiv ℝ (fun z => e.symm (P (e z))) x = isometryConjugate e (fderiv ℝ P (e x)) := by
  exact (e.symm.toContinuousLinearEquiv.hasFDerivAt.comp x
    ((hP (e x)).hasFDerivAt.comp x e.toContinuousLinearEquiv.hasFDerivAt)).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isometryConjugate_chart_coefficient (e : E ≃ₗᵢ[ℝ] F) (G P : F → F)
    (hP : Differentiable ℝ P) (A : F → F →L[ℝ] F) (x : E) :
    isometryConjugate e (OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator (fderiv ℝ P (G (e x))) (A (G (e x)))) =
      OAI.Analysis.PDE.Elliptic.pullbackEllipticOperator
        (fderiv ℝ (fun z => e.symm (P (e z))) (e.symm (G (e x))))
        (isometryConjugate e (A (G (e x)))) := by
  rw [fderiv_isometry_conjugate_map e P hP, e.apply_symm_apply, isometryConjugate_pullback]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1417

noncomputable section WrapFile1666
open Set Filter MeasureTheory Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance secondENormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance firstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance secondFNormedGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem first_fderiv_isometric_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (hf : Differentiable ℝ f) (x : E) :
    ‖fderiv ℝ (f ∘ L) x‖ ≤ ‖fderiv ℝ f (L x)‖ := by
  have he : fderiv ℝ (f ∘ L) x = (fderiv ℝ f (L x)).comp L.toContinuousLinearEquiv.toContinuousLinearMap :=
    ((hf (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  rw [he]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  simpa only [ContinuousLinearMap.comp_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe,L.norm_map] using (fderiv ℝ f (L x)).le_opNorm (L v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem first_fderiv_isometric_sub_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x y : E) :
    ‖fderiv ℝ (f ∘ L) x-fderiv ℝ (g ∘ L) y‖ ≤
      ‖fderiv ℝ f (L x)-fderiv ℝ g (L y)‖ := by
  have hf' := ((hf (L x)).hasFDerivAt.comp x L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  have hg' := ((hg (L y)).hasFDerivAt.comp y L.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ L) x = _ at hf'
  change fderiv ℝ (g ∘ L) y = _ at hg'
  rw [hf',hg']
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖fderiv ℝ f (L x) (L v)-fderiv ℝ g (L y) (L v)‖ ≤ _
  simpa only [sub_apply,L.norm_map] using
    (fderiv ℝ f (L x)-fderiv ℝ g (L y)).le_opNorm (L v)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_isometric_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f : F → ℝ) (hf : ContDiff ℝ 2 f) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ L)) x‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (L x)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback L
  intro v w
  exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between f hf L.toContinuousLinearEquiv.toContinuousLinearMap x v w

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_isometric_sub_norm_le
    (L : E ≃ₗᵢ[ℝ] F) (f g : F → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (f ∘ L)) x-fderiv ℝ (fderiv ℝ (g ∘ L)) y‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) (L x)-fderiv ℝ (fderiv ℝ g) (L y)‖ := by
  apply OAI.Analysis.Normed.Function.Holder.bilinear_norm_le_isometric_pullback L
  intro v w
  simp only [sub_apply]
  exact congrArg₂ (· - ·)
    (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between f hf L.toContinuousLinearEquiv.toContinuousLinearMap x v w)
    (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between g hg L.toContinuousLinearEquiv.toContinuousLinearMap y v w)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem first_jet_uniform_isometric_pullback
    (L : E ≃ₗᵢ[ℝ] F) (u : ℕ → F → ℝ) (f : F → ℝ)
    (hu : ∀ j, Differentiable ℝ (u j)) (hf : Differentiable ℝ f) {K : Set E}
    (h : TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j)) (fderiv ℝ f) atTop (L '' K)) :
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (u j ∘ L)) (fderiv ℝ (f ∘ L)) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := F →L[ℝ] ℝ)).mp h ε hε] with j hj
  intro x hx
  have hn := first_fderiv_isometric_sub_norm_le L f (u j) hf (hu j) x x
  simpa only [dist_eq_norm] using
    hn.trans_lt (by simpa only [dist_eq_norm] using hj (L x) ⟨x,hx,rfl⟩)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_jet_uniform_isometric_pullback
    (L : E ≃ₗᵢ[ℝ] F) (u : ℕ → F → ℝ) (f : F → ℝ)
    (hu : ∀ j, ContDiff ℝ 2 (u j)) (hf : ContDiff ℝ 2 f) {K : Set E}
    (h : TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j)))
      (fderiv ℝ (fderiv ℝ f)) atTop (L '' K)) :
    TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (u j ∘ L)))
      (fderiv ℝ (fderiv ℝ (f ∘ L))) atTop K := by
  refine (Metric.tendstoUniformlyOn_iff (α := E →L[ℝ] E →L[ℝ] ℝ)).mpr ?_
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff (α := F →L[ℝ] F →L[ℝ] ℝ)).mp h ε hε] with j hj
  intro x hx
  have hn := second_fderiv_isometric_sub_norm_le L f (u j) hf (hu j) x x
  have hjx := hj (L x) ⟨x,hx,rfl⟩
  rw [dist_eq_norm] at hjx ⊢
  exact hn.trans_lt hjx

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile1666

noncomputable section WrapFile1667
open Set Filter Module
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.Coefficients

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_isometric_periodic_smooth_potential_approximation {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : E → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : ℕ → E → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (v j)) ∧
      ∀ K : Set E, IsCompact K →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (v j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (v j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖v j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (v j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (v j)) x-fderiv ℝ (fderiv ℝ (v j)) y‖ ≤ B*dist x y^α) := by
  let f' := f ∘ L.symm
  let e' := L.symm.toContinuousLinearEquiv.trans e
  have hf' : ContDiff ℝ 3 f' := hf.comp L.symm.contDiff
  have hp' : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e' b f' := by
    intro x l
    simpa [e',f'] using hfp (L.symm x) l
  have heq : f' ∘ L = f := by funext x; simp [f']
  obtain ⟨u,hu,hup,hudata⟩ := exists_periodic_smooth_potential_approximation e' b f' hf' hp' hα hα1
  refine ⟨fun j ↦ u j ∘ L,fun j ↦ (hu j).comp L.contDiff,?_,?_⟩
  · intro j x l
    have h := hup j (L x) l
    simpa [e'] using h
  · intro K hK
    obtain ⟨h₀,h₁,h₂,B,hB,hB₀,hB₁,hB₂,hBH⟩ := hudata (L '' K) (hK.image L.continuous)
    refine ⟨?_,?_,?_,B,hB,?_,?_,?_,?_⟩
    · apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp h₀ ε hε] with j hj
      intro x hx
      simpa [f'] using hj (L x) ⟨x,hx,rfl⟩
    · have h := first_jet_uniform_isometric_pullback L u f'
        (fun j ↦ (hu j).differentiable (by simp)) (hf'.differentiable (by norm_num)) h₁
      rwa [heq] at h
    · have h := second_jet_uniform_isometric_pullback L u f'
        (fun j ↦ (hu j).of_le (by simp)) (hf'.of_le (by norm_num)) h₂
      rwa [heq] at h
    · intro j x hx
      exact hB₀ j (L x) ⟨x,hx,rfl⟩
    · intro j x hx
      exact (first_fderiv_isometric_norm_le L (u j) ((hu j).differentiable (by simp)) x).trans
        (hB₁ j (L x) ⟨x,hx,rfl⟩)
    · intro j x hx
      exact (second_fderiv_isometric_norm_le L (u j) ((hu j).of_le (by simp)) x).trans
        (hB₂ j (L x) ⟨x,hx,rfl⟩)
    · intro j x hx y hy
      apply (second_fderiv_isometric_sub_norm_le L (u j) (u j)
        ((hu j).of_le (by simp)) ((hu j).of_le (by simp)) x y).trans
      simpa only [L.isometry.dist_eq] using hBH j (L x) ⟨x,hx,rfl⟩ (L y) ⟨y,hy,rfl⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourSlot_periodic_smooth_potential_approximation {n : ℕ}
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ) (hf : ContDiff ℝ 3 f) (hfp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : ℕ → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ,
      (∀ j, ContDiff ℝ ∞ (v j)) ∧ (∀ j, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (v j)) ∧
      ∀ K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4), IsCompact K →
        TendstoUniformlyOn v f atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (v j)) (fderiv ℝ f) atTop K ∧
        TendstoUniformlyOn (fun j ↦ fderiv ℝ (fderiv ℝ (v j))) (fderiv ℝ (fderiv ℝ f)) atTop K ∧
        ∃ B : ℝ, 0 < B ∧
          (∀ j x, x ∈ K → ‖v j x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (v j) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ‖fderiv ℝ (fderiv ℝ (v j)) x‖ ≤ B) ∧
          (∀ j x, x ∈ K → ∀ y, y ∈ K →
            ‖fderiv ℝ (fderiv ℝ (v j)) x-fderiv ℝ (fderiv ℝ (v j)) y‖ ≤ B*dist x y^α) :=
  exists_isometric_periodic_smooth_potential_approximation (OAI.Analysis.PDE.Dirichlet.flattenFourSlots n) e b f hf hfp hα hα1

end OAI.Analysis.Calculus.Coefficients
end
end WrapFile1667

noncomputable section WrapFile0578
noncomputable section
namespace OAI.Analysis.PDE.Green

open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def cellPeriod {ι : Type*} [Fintype ι] {m : ℕ} (c : ι ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : EuclideanSpace ℝ ι :=
  (euclideanCoordinates c).symm (Pi.single i (b i - a i))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cell_face_translate {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) (y : Fin m → ℝ) :
    (euclideanCoordinates c).symm (i.insertNth (b i) y) =
      (euclideanCoordinates c).symm (i.insertNth (a i) y) + cellPeriod c a b i := by
  rw [insertNth_eq_add_single i (a i) (b i) y, map_add]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def CompatiblePencilData {n s m : ℕ} (c : (Fin n × Fin s) ≃ Fin (m + 1))
    (a b : Fin (m + 1) → ℝ) (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) : Prop :=
  ∀ i,
    (∀ x, r (x + cellPeriod c a b i) = r x ∧
      B (x + cellPeriod c a b i) = B x ∧
      u (x + cellPeriod c a b i) = u x ∧
      v (x + cellPeriod c a b i) = v x) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (b i) y)) ∧
      0 ≤ r ((euclideanCoordinates c).symm (i.insertNth (a i) y))) ∨
    (∀ y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      v ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      fderiv ℝ v ((euclideanCoordinates c).symm (i.insertNth (b i) y)) = 0 ∧
      v ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0 ∧
      fderiv ℝ v ((euclideanCoordinates c).symm (i.insertNth (a i) y)) = 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem pencil_compatible_faces {n s m : ℕ} (e : Fin s → Quaternion ℝ)
    (c : (Fin n × Fin s) ≃ Fin (m + 1)) (a b : Fin (m + 1) → ℝ)
    (r B u v : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (hdata : CompatiblePencilData c a b r B u v)
    (t : ℝ) :
    CompatibleCellFaces c a b r (secondGreenFlux OAI.Analysis.PDE.Dirichlet.coordinateVector
      (fun p q x => OAI.Analysis.Calculus.Quaternion.realCoefficients e (OAI.OLinearAlgebra.Moore.mooreCofactor n
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e (fun y => B y + t * u y) x)) p q) u v) := by
  intro i y hy
  rcases hdata i with hp | ho | hv
  · left
    constructor
    · rw [cell_face_translate c a b i y]
      exact (hp _).1
    · rw [cell_face_translate c a b i y]
      apply cofactor_secondGreenFlux_periodic_add e _ u v (cellPeriod c a b i)
      · intro x
        rw [(hp x).2.1, (hp x).2.2.1]
      · exact fun x => (hp x).2.2.1
      · exact fun x => (hp x).2.2.2
  · exact Or.inr (Or.inl (ho y hy))
  · right
    right
    obtain ⟨hvu, hdvu, hvl, hdvl⟩ := hv y hy
    exact ⟨secondGreenFlux_zero_of_test_jet _ _ _ _ _ hvu hdvu _,
      secondGreenFlux_zero_of_test_jet _ _ _ _ _ hvl hdvl _⟩

end OAI.Analysis.PDE.Green
end
end WrapFile0578

noncomputable section WrapFile1683
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α β M : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance strongFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance strongFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance strongSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance strongSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) :=
  OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private def rebuildExponent (hα : 0 ≤ α) (g : C2Holder (F := F) hΩK β)
    (hh : ∀ x y : K, ‖C2Holder.secondDerivative g x - C2Holder.secondDerivative g y‖ ≤ M * dist x y ^ α) :
    C2Holder (F := F) hΩK α :=
  ⟨(g.val.1, g.val.2.1, OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα (C2Holder.secondDerivative g) hh),
    ⟨fun _ hx => C2Holder.hasFDerivAt_value g hx, fun x hx => by
      have h := C2Holder.hasFDerivAt_firstDerivative g hx
      have hvx : OAI.Analysis.Normed.Function.Holder.HolderMap.value
          (OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα (C2Holder.secondDerivative g) hh) ⟨x, hΩK hx⟩ =
          C2Holder.secondDerivative g ⟨x, hΩK hx⟩ :=
        congrFun (congrArg DFunLike.coe
          (OAI.Analysis.Normed.Function.Holder.HolderMap.value_ofBounded hα (C2Holder.secondDerivative g) hh)) ⟨x, hΩK hx⟩
      rwa [← hvx] at h⟩⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem value_rebuildExponent (hα : 0 ≤ α) (g : C2Holder (F := F) hΩK β)
    (hh : ∀ x y : K, ‖C2Holder.secondDerivative g x - C2Holder.secondDerivative g y‖ ≤ M * dist x y ^ α) :
    C2Holder.value (rebuildExponent hα g hh) = C2Holder.value g := by
  rcases g with ⟨⟨v0, G0, H0⟩, hg⟩
  exact Eq.refl v0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem firstDerivative_rebuildExponent (hα : 0 ≤ α) (g : C2Holder (F := F) hΩK β)
    (hh : ∀ x y : K, ‖C2Holder.secondDerivative g x - C2Holder.secondDerivative g y‖ ≤ M * dist x y ^ α) :
    C2Holder.firstDerivative (rebuildExponent hα g hh) = C2Holder.firstDerivative g := by
  rcases g with ⟨⟨v0, G0, H0⟩, hg⟩
  exact Eq.refl G0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem secondDerivative_rebuildExponent (hα : 0 ≤ α) (g : C2Holder (F := F) hΩK β)
    (hh : ∀ x y : K, ‖C2Holder.secondDerivative g x - C2Holder.secondDerivative g y‖ ≤ M * dist x y ^ α) :
    C2Holder.secondDerivative (rebuildExponent hα g hh) = C2Holder.secondDerivative g :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value_ofBounded hα (C2Holder.secondDerivative g) hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_original_exponent_of_jet_limit (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : ℕ → C2Holder (F := F) hΩK α) (g : C2Holder (F := F) hΩK β)
    (hf : ∀ k, ‖f k‖ ≤ M)
    (hv : ∀ x : K, Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)))
    (hG : ∀ x : K, Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop
      (𝓝 (C2Holder.firstDerivative g x)))
    (hH : ∀ x : K, Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop
      (𝓝 (C2Holder.secondDerivative g x))) :
    ∃ u : C2Holder (F := F) hΩK α, ‖u‖ ≤ M ∧
      C2Holder.value u = C2Holder.value g ∧ C2Holder.firstDerivative u = C2Holder.firstDerivative g ∧
      C2Holder.secondDerivative u = C2Holder.secondDerivative g := by
  have hb₀ (x : K) : ‖C2Holder.value g x‖ ≤ M := by
    apply le_of_tendsto (hv x).norm
    exact Eventually.of_forall fun k ↦ ((C2Holder.value (f k)).norm_coe_le_norm x).trans
      ((C2Holder.norm_value_le (f k)).trans (hf k))
  have hb₁ (x : K) : ‖C2Holder.firstDerivative g x‖ ≤ M := by
    apply le_of_tendsto (hG x).norm
    exact Eventually.of_forall fun k ↦ ((C2Holder.firstDerivative (f k)).norm_coe_le_norm x).trans
      ((C2Holder.norm_firstDerivative_le (f k)).trans (hf k))
  have hb₂ (x : K) : ‖C2Holder.secondDerivative g x‖ ≤ M := by
    apply le_of_tendsto (hH x).norm
    exact Eventually.of_forall fun k ↦ (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (C2Holder.hessianCLM (f k)) x).trans
      ((C2Holder.norm_hessianCLM_apply_le (f k)).trans (hf k))
  have hh (x y : K) : ‖C2Holder.secondDerivative g x - C2Holder.secondDerivative g y‖ ≤
      M * dist x y ^ α := by
    apply le_of_tendsto ((hH x).sub (hH y)).norm
    exact Eventually.of_forall fun k ↦ (C2Holder.secondDerivative_holder (f k) x y).trans
      (mul_le_mul_of_nonneg_right (hf k) (Real.rpow_nonneg dist_nonneg _))
  refine ⟨rebuildExponent hα g hh, ?_, value_rebuildExponent hα g hh,
    firstDerivative_rebuildExponent hα g hh, secondDerivative_rebuildExponent hα g hh⟩
  exact C2Holder.norm_le_of_bounds hα hM (rebuildExponent hα g hh)
    (fun x => by rw [value_rebuildExponent]; exact hb₀ x)
    (fun x => by rw [firstDerivative_rebuildExponent]; exact hb₁ x)
    (fun x => by rw [secondDerivative_rebuildExponent]; exact hb₂ x)
    (fun x y => by rw [secondDerivative_rebuildExponent]; exact hh x y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jet_value_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) := by
  have ht := ((C2Holder.valueCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x : (K →ᵇ F) →L[ℝ] F).continuous.tendsto
    (C2Holder.value g)).comp ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jet_first_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop (𝓝 (C2Holder.firstDerivative g x)) := by
  have ht := ((C2Holder.firstDerivativeCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x :
    (K →ᵇ (E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] F)).continuous.tendsto
    (C2Holder.firstDerivative g)).comp ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem jet_second_tendsto {f : ℕ → C2Holder (F := F) hΩK β}
    {g : C2Holder (F := F) hΩK β} (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop (𝓝 (C2Holder.secondDerivative g x)) := by
  have ht := ((C2Holder.secondDerivativeCLM (F := F) (hΩK := hΩK) (α := β)).continuous.tendsto g).comp h
  exact ((BoundedContinuousFunction.evalCLM ℝ x :
    (K →ᵇ (E →L[ℝ] E →L[ℝ] F)) →L[ℝ] (E →L[ℝ] E →L[ℝ] F)).continuous.tendsto
    (C2Holder.secondDerivative g)).comp ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_original_exponent_of_lowerHalf_limit (hα : 0 ≤ α) (hM : 0 ≤ M)
    (f : ℕ → C2Holder (F := F) hΩK α) (g : C2Holder (F := F) hΩK (α / 2))
    (hf : ∀ k, ‖f k‖ ≤ M)
    (hlim : Tendsto (fun k ↦ C2Holder.lowerHalf hα (f k)) atTop (𝓝 g)) :
    ∃ u : C2Holder (F := F) hΩK α, ‖u‖ ≤ M ∧ C2Holder.lowerHalf hα u = g := by
  have hv (x : K) : Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) := by
    simpa only [C2Holder.value_lowerHalf] using C2Holder.jet_value_tendsto hlim x
  have hG (x : K) : Tendsto (fun k ↦ C2Holder.firstDerivative (f k) x) atTop
      (𝓝 (C2Holder.firstDerivative g x)) := by
    simpa only [C2Holder.firstDerivative_lowerHalf] using C2Holder.jet_first_tendsto hlim x
  have hH (x : K) : Tendsto (fun k ↦ C2Holder.secondDerivative (f k) x) atTop
      (𝓝 (C2Holder.secondDerivative g x)) := by
    simpa only [C2Holder.secondDerivative_lowerHalf] using C2Holder.jet_second_tendsto hlim x
  obtain ⟨u, hu, huv, huG, huH⟩ :=
    C2Holder.exists_original_exponent_of_jet_limit hα hM f g hf hv hG hH
  refine ⟨u, hu, ?_⟩
  apply Subtype.ext
  exact Prod.ext ((C2Holder.value_lowerHalf hα u).trans huv)
    (Prod.ext ((C2Holder.firstDerivative_lowerHalf hα u).trans huG)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
        ((C2Holder.secondDerivative_lowerHalf hα u).trans huH)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lowerHalf_mem_latticeDirichlet_iff
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hα : 0 ≤ α) (e : E ≃L[ℝ] P × V) (lat : Module.Basis ι ℝ P)
    (u : C2Holder (F := ℝ) hΩK α) :
    C2Holder.lowerHalf hα u ∈ C2Holder.latticeDirichlet e lat ↔
      u ∈ C2Holder.latticeDirichlet e lat := by
  rw [C2Holder.latticeDirichlet, C2Holder.latticeDirichlet, Submodule.mem_inf, Submodule.mem_inf,
    Submodule.mem_comap, Submodule.mem_comap]
  change ((∀ x : K, x.val ∉ Ω → C2Holder.value (C2Holder.lowerHalf hα u) x = 0) ∧
      C2Holder.value (C2Holder.lowerHalf hα u) ∈ OAI.Analysis.Normed.Function.Holder.latticeBCF e lat) ↔
    ((∀ x : K, x.val ∉ Ω → C2Holder.value u x = 0) ∧
      C2Holder.value u ∈ OAI.Analysis.Normed.Function.Holder.latticeBCF e lat)
  rw [C2Holder.value_lowerHalf]

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1683

noncomputable section WrapFile1684
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {Ω K : Set E} {hΩK : Ω ⊆ K} {α M : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearLimitFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearLimitFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearLimitSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance linearLimitSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

omit [Fintype ι] in

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_linear_dirichlet_solution_of_lowerHalf_limit
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) (hα : 0 ≤ α) (hM : 0 ≤ M)
    (A : K → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : ℕ → K → ℝ) (f₀ : K → ℝ)
    (hf : ∀ x, Tendsto (fun j ↦ f j x) atTop (𝓝 (f₀ x)))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α)
    (hΦ : ∀ j, ‖Φ j‖ ≤ M)
    (hmem : ∀ j, Φ j ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat)
    (heq : ∀ j x, A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x) = f j x)
    (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2))
    (hlim : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j)) atTop (𝓝 g)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖u‖ ≤ M ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      (∀ x, A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u x) = f₀ x) ∧
      OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα u = g := by
  obtain ⟨u, hu, hug⟩ :=
    OAI.Analysis.Normed.Function.Holder.C2Holder.exists_original_exponent_of_lowerHalf_limit hα hM Φ g hΦ hlim
  have hmem' : ∀ j, OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα (Φ j) ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    fun j => (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf_mem_latticeDirichlet_iff hα e lat (Φ j)).mpr (hmem j)
  have hg : g ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.isClosed_latticeDirichlet e lat).mem_of_tendsto hlim
      (Eventually.of_forall hmem')
  have humem : u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat :=
    (OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf_mem_latticeDirichlet_iff hα e lat u).mp (hug.symm ▸ hg)
  refine ⟨u, hu, humem, ?_, hug⟩
  intro x
  have hH : Tendsto (fun j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ j) x) atTop
      (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x)) := by
    simpa only [OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using OAI.Analysis.Normed.Function.Holder.C2Holder.jet_second_tendsto hlim x
  have hA := ((A x).continuous.tendsto (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x)).comp hH
  have heqg : A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x) = f₀ x := by
    apply tendsto_nhds_unique hA
    simpa only [Function.comp_def, heq] using hf x
  simpa only [← hug, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_lowerHalf] using heqg

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1684

noncomputable section WrapFile1316
open Set Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω K : Set E} {hΩK : Ω ⊆ K} {α : ℝ}
    {f : ℕ → C2Holder (F := F) hΩK α} {g : C2Holder (F := F) hΩK α}
    (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ C2Holder.value (f k) x) atTop (𝓝 (C2Holder.value g x)) :=
  ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp C2Holder.valueCLM.continuous).tendsto g |>.comp h

end OAI.Analysis.Normed.Function.Holder.C2Holder
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.Normed.Function.Holder OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessianField_tendsto {n s : ℕ} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)}
    {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q)
    {f : ℕ → C2Holder (F := ℝ) hΩK α} {g : C2Holder (F := ℝ) hΩK α}
    (h : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots (f k)) x)
      atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots g) x)) := by
  have hc : Continuous (fun u : C2Holder (F := ℝ) hΩK α ↦
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots u) x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      (OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM.continuous.comp (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots).continuous)
  exact (hc.tendsto g).comp h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem mooreField_equation_posDef_limit {n : ℕ} {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)}
    {hΩK : Ω ⊆ K} {α : ℝ}
    {f : ℕ → C2Holder (F := ℝ) hΩK α} {g : C2Holder (F := ℝ) hΩK α}
    (h : Tendsto f atTop (𝓝 g)) (x : K) {F : ℕ → ℝ} {b : ℝ}
    (hF : Tendsto F atTop (𝓝 b)) (hb : 0 < b)
    (heq : ∀ k, OAI.OLinearAlgebra.Moore.mooreDet n
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (f k)) x) = F k)
    (hpos : ∀ k, (OAI.OLinearAlgebra.Moore.complexify
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (f k)) x)).PosDef) :
    OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x) = b ∧
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x)).PosDef := by
  have hA := OAI.Analysis.PDE.Dirichlet.quaternionHessianField_tendsto OAI.Analysis.Calculus.Quaternion.fourSlots h x
  have hd := (OAI.OLinearAlgebra.Moore.continuous_mooreDet n).continuousAt.tendsto.comp hA
  have he : OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots g) x) = b := by
    apply tendsto_nhds_unique hd
    change Tendsto (fun k ↦ OAI.OLinearAlgebra.Moore.mooreDet n
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α OAI.Analysis.Calculus.Quaternion.fourSlots (f k)) x)) atTop (𝓝 b)
    simpa only [heq] using hF
  have hsem := OAI.Analysis.PDE.Dirichlet.complexify_posSemidef_of_tendsto hA (fun k ↦ (hpos k).posSemidef)
  exact ⟨he, OAI.Analysis.PDE.Dirichlet.complexify_posDef_of_posSemidef_mooreDet_pos _ hsem (by rwa [he])⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessianField_eq_of_secondDerivative_eq {n s : ℕ}
    {Ω K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} {hΩK : Ω ⊆ K} {α : ℝ} (slots : Fin s → OAI.Analysis.PDE.Dirichlet.Q)
    (g : C2Holder (F := ℝ) hΩK α) (f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ) (x : K)
    (h : OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x = fderiv ℝ (fderiv ℝ f) x) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (OAI.Analysis.PDE.Dirichlet.quaternionHessianField hΩK α slots g) x = OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x := by
  change OAI.Analysis.Calculus.Quaternion.hessianMap slots (fun i j ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x
    (OAI.Analysis.PDE.Dirichlet.coordinateVector i) (OAI.Analysis.PDE.Dirichlet.coordinateVector j)) = _
  rw [h]
  rfl

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1316

noncomputable section WrapFile1317
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem densityPath_banach_limit_properties {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    {r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 3 r)
    (hB₀ : ContDiff ℝ 4 B₀) (hF₀ : ContDiff ℝ 2 F₀) (hF₁ : ContDiff ℝ 2 F₁)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (hpos₀ : ∀ x, r x ≤ 0 → 0 < F₀ x) (hpos₁ : ∀ x, r x ≤ 0 → 0 < F₁ x)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {β : ℝ}
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hslim : Tendsto (fun k ↦ (s k).t) atTop (𝓝 t))
    (ψ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK β) (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK β)
    (hlim : Tendsto ψ atTop (𝓝 g))
    (hv : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (ψ k) x = B₀ x + (s k).u x)
    (hH : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (ψ k) x =
      fderiv ℝ (fderiv ℝ (fun y ↦ B₀ y + (s k).u y)) x)
    (hp : ∀ k, LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value (ψ k)))) :
    LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)) ∧
      (∀ x : {x | r x ≤ 0}, r x = 0 → OAI.Analysis.Normed.Function.Holder.C2Holder.value g x = B₀ x) ∧
      (∀ x : {x | r x ≤ 0},
        OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots g) x) =
          densityPath F₀ F₁ t x ∧
        (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots g) x)).PosDef) ∧
      ∀ x : {x | r x ≤ 0},
        Tendsto (fun k ↦ B₀ x + (s k).u x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.value g x)) := by
  have hpoint (x : {x | r x ≤ 0}) :
      Tendsto (fun k ↦ B₀ x + (s k).u x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.value g x)) := by
    simpa only [hv] using OAI.Analysis.Normed.Function.Holder.C2Holder.value_tendsto hlim x
  have hperiod : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value g)) := by
    apply (OAI.Analysis.Normed.Function.Holder.isClosed_latticeBCF e lat).mem_of_tendsto
      (OAI.Analysis.Normed.Function.Holder.C2Holder.valueCLM.continuous.tendsto g |>.comp hlim)
    exact Eventually.of_forall hp
  have hboundary (x : {x | r x ≤ 0}) (hx : r x = 0) : OAI.Analysis.Normed.Function.Holder.C2Holder.value g x = B₀ x := by
    apply tendsto_nhds_unique (hpoint x)
    simpa only [(s _).zero x hx, add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ B₀ x) atTop (𝓝 (B₀ x)))
  have hfield (k) (x : {x | r x ≤ 0}) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots (ψ k)) x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + (s k).u y) x :=
    quaternionHessianField_eq_of_secondDerivative_eq OAI.Analysis.Calculus.Quaternion.fourSlots (ψ k) _ x (hH k x)
  have heq (k) (x : {x | r x ≤ 0}) :
      OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + (s k).u y) x) =
        densityPath F₀ F₁ (s k).t x := by
    exact equality_on_regular_sublevel_of_interior (hr.of_le (by norm_num)) hreg
      (continuous_mooreHessian OAI.Analysis.Calculus.Quaternion.fourSlots ((hB₀.add (s k).smooth).of_le (by norm_num)))
      (contDiff_densityPath hF₀ hF₁ _).continuous
      (fun y hy ↦ (s k).equation y (neg_of_mem_interior_regular_sublevel hreg hy)) x x.property
  have hpositive (k) (x : {x | r x ≤ 0}) :
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun y ↦ B₀ y + (s k).u y) x)).PosDef :=
    quaternionHessian_posDef_on_regular_sublevel (hr.of_le (by norm_num)) hreg
      ((hB₀.add (s k).smooth).of_le (by norm_num))
      (contDiff_densityPath hF₀ hF₁ _).continuous
      (fun y hy ↦ densityPath_pos (hpos₀ y hy) (hpos₁ y hy) (s k).parameter)
      (s k).positive (s k).equation x x.property
  refine ⟨hperiod, hboundary, ?_, hpoint⟩
  intro x
  have hc : Continuous (fun t : ℝ ↦ densityPath F₀ F₁ t x) := by
    unfold densityPath
    fun_prop
  apply mooreField_equation_posDef_limit hlim x ((hc.tendsto t).comp hslim)
    (densityPath_pos (hpos₀ x x.property) (hpos₁ x x.property) ht)
  · intro k
    rw [hfield]
    exact heq k x
  · intro k
    rw [hfield]
    exact hpositive k x

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1317

noncomputable section WrapFile1318
open Set Module Filter
open scoped Topology BoundedContinuousFunction Matrix.Norms.Elementwise ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure BanachPathLimit {n : ℕ} {P V ι : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : CoordinateSpace n 4 ≃L[ℝ] P × V) (lat : Basis ι ℝ P)
    (r B₀ F₀ F₁ : CoordinateSpace n 4 → ℝ)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}) (β : ℝ)
    (s : ℕ → SmoothPathSolution e lat r B₀ F₀ F₁) (t : ℝ) where
  value : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK β
  periodic : LatticePeriodic e lat (OAI.Analysis.Normed.Function.Holder.boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value value))
  boundary : ∀ x : {x | r x ≤ 0}, r x = 0 → OAI.Analysis.Normed.Function.Holder.C2Holder.value value x = B₀ x
  admissible : ∀ x : {x | r x ≤ 0},
    OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots value) x) =
      densityPath F₀ F₁ t x ∧
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value (quaternionHessianField hΩK β OAI.Analysis.Calculus.Quaternion.fourSlots value) x)).PosDef
  subsequence : ℕ → ℕ
  strict : StrictMono subsequence
  converges : ∀ x : {x | r x ≤ 0},
    Tendsto (fun k ↦ B₀ x + (s (subsequence k)).u x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.C2Holder.value value x))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1318

noncomputable section WrapFile1633
open Set Module Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_closed_banach_subsequence {E P V ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    (huper : ∀ k, LatticePeriodic e lat (u k))
    (Φ : ℕ → OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α) (hΦ : ∀ k, ‖Φ k‖ ≤ M)
    (hv : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ k) x = u k x)
    (hG : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ k) x = fderiv ℝ (u k) x)
    (hH : ∀ k (x : {x | r x ≤ 0}), OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ k) x =
      fderiv ℝ (fderiv ℝ (u k)) x) :
    ∃ (g : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK (α / 2)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.lowerHalf hα.le (Φ (φ k))) atTop (𝓝 g) := by
  have hb₀ (k x) (hx : r x ≤ 0) : ‖u k x‖ ≤ M := by
    rw [← hv k ⟨x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ k)).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le (Φ k)).trans (hΦ k))
  have hb₁ (k x) (hx : r x ≤ 0) : ‖fderiv ℝ (u k) x‖ ≤ M := by
    rw [← hG k ⟨x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ k)).norm_coe_le_norm _).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le (Φ k)).trans (hΦ k))
  have hb₂ (k x) (hx : r x ≤ 0) : ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M := by
    rw [← hH k ⟨x, hx⟩]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le (OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM (Φ k)) ⟨x, hx⟩).trans
      ((OAI.Analysis.Normed.Function.Holder.C2Holder.norm_hessianCLM_apply_le (Φ k)).trans (hΦ k))
  have hholder (k x) (hx : r x ≤ 0) (y) (hy : r y ≤ 0) :
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤
        M * (dist x y) ^ α := by
    rw [← hH k ⟨x, hx⟩, ← hH k ⟨y, hy⟩]
    exact (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder (Φ k) ⟨x, hx⟩ ⟨y, hy⟩).trans
      (mul_le_mul_of_nonneg_right (hΦ k) (Real.rpow_nonneg dist_nonneg _))
  obtain ⟨v, G, H, _, _, _, φ, hφ, hlv, hlG, hlH⟩ :=
    exists_jet_uniform_limit_on_regular_closed_domain hr hreg
      (isCompact_latticeSublevelCell e lat hK hr.continuous) inter_subset_right
      u hu hα hM hM hb₀ hb₁ hb₂ hholder
  have cv : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.value (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ u (φ k)) (fun k ↦ huper (φ k)) (fun k ↦ hv (φ k)) v hlv
  have cG : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ fderiv ℝ (u (φ k))) (fun k ↦ (huper (φ k)).fderiv)
      (fun k ↦ hG (φ k)) G hlG
  have cH : CauchySeq (fun k ↦ OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative (Φ (φ k))) :=
    cauchySeq_bcf_of_lattice_uniform_limit e lat hrper hbounded _
      (fun k ↦ fderiv ℝ (fderiv ℝ (u (φ k)))) (fun k ↦ (huper (φ k)).fderiv.fderiv)
      (fun k ↦ hH (φ k)) H hlH
  obtain ⟨g, hg⟩ := OAI.Analysis.Normed.Function.Holder.C2Holder.exists_lowerHalf_limit
    (isOpen_lt hr.continuous continuous_const) hα.le (fun k ↦ Φ (φ k)) hM
    (fun k ↦ hΦ (φ k)) cv cG cH
  exact ⟨g, φ, hφ, hg⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1633

noncomputable section WrapFile1685
open Set Module Filter
open scoped Topology ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance approximationFirstNormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance approximationFirstNormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance approximationSecondNormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance approximationSecondNormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
structure SmoothLinearDirichletSolution
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {Ω D : Set E}
    (hΩD : Ω ⊆ D) (α M : ℝ)
    (A : D → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) (F : E → ℝ) where
  u : E → ℝ
  smooth : ContDiff ℝ 2 u
  periodic : LatticePeriodic e lat u
  jet : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α
  bound : ‖jet‖ ≤ M
  dirichlet : jet ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat
  value : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.value jet x = u x
  first : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative jet x = fderiv ℝ u x
  second : ∀ x : D, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative jet x = fderiv ℝ (fderiv ℝ u) x
  equation : ∀ x : D, A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative jet x) = F x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_linear_dirichlet_solution_of_smooth_solutions {m : ℕ}
    (L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (e : E ≃L[ℝ] P × V) (lat : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (hrper : LatticePeriodic e lat r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    [Nonempty {x | r x ≤ 0}]
    {hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0}} {α C : ℝ}
    (hα : 0 < α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (A : {x | r x ≤ 0} → (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace (K := {x | r x ≤ 0}) (α := α) e lat)
    (hsolve : ∀ F : E → ℝ, ContDiff ℝ ∞ F → LatticePeriodic e lat F →
      (∀ x, |F x| ≤ ‖f‖) →
      (∀ x y, |F x - F y| ≤ ‖f‖ * dist x y ^ α) →
      Nonempty (SmoothLinearDirichletSolution e lat hΩD α (C * ‖f‖) A F)) :
    ∃ u : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩD α, ‖u‖ ≤ C * ‖f‖ ∧
      u ∈ OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet e lat ∧
      ∀ x, A x (OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u x) = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x := by
  have hD : LatticePeriodic e lat (fun x ↦ x ∈ ({x | r x ≤ 0} : Set E)) :=
    hrper.comp (fun t ↦ t ≤ 0)
  obtain ⟨F, hFs, hFp, hFB, hFH, hFlim⟩ :=
    exists_isometric_periodic_smooth_holder_approximation L e lat hD hα hα1 f.val f.property
  let s (j : ℕ) : SmoothLinearDirichletSolution e lat hΩD α (C * ‖f‖) A (F j) :=
    Classical.choice (hsolve (F j) (hFs j) (hFp j) (hFB j) (hFH j))
  have hM : 0 ≤ C * ‖f‖ := mul_nonneg hC (norm_nonneg f)
  obtain ⟨g, φ, hφ, hlim⟩ := exists_closed_banach_subsequence e lat hK hr hrper hbounded hreg
    hα hM (fun j ↦ (s j).u) (fun j ↦ (s j).smooth) (fun j ↦ (s j).periodic)
    (fun j ↦ (s j).jet) (fun j ↦ (s j).bound) (fun j ↦ (s j).value)
    (fun j ↦ (s j).first) (fun j ↦ (s j).second)
  have hFsub (x : {x | r x ≤ 0}) :
      Tendsto (fun j ↦ F (φ j) x) atTop (𝓝 (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val x)) :=
    (hFlim.tendsto_at x).comp hφ.tendsto_atTop
  obtain ⟨u, hu, humem, hueq, _⟩ := exists_linear_dirichlet_solution_of_lowerHalf_limit
    e lat hα.le hM A (fun j x ↦ F (φ j) x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val) hFsub
    (fun j ↦ (s (φ j)).jet) (fun j ↦ (s (φ j)).bound)
    (fun j ↦ (s (φ j)).dirichlet) (fun j ↦ (s (φ j)).equation) g hlim
  exact ⟨u, hu, humem, hueq⟩

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1685

noncomputable section WrapFile1857
noncomputable section
open Set Module
namespace OAI.Analysis.Normed.Function.Holder

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {K : Set E} {α : ℝ} {e : E ≃L[ℝ] P × V} {lat : Basis ι ℝ P}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def LatticeHolderSpace.lowerHalf (hα : 0 ≤ α)
    (f : LatticeHolderSpace (K := K) (α := α) e lat) :
    LatticeHolderSpace (K := K) (α := α/2) e lat :=
  ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα f.val, by
    change OAI.Analysis.Normed.Function.Holder.HolderMap.value
      (OAI.Analysis.Normed.Function.Holder.HolderMap.lowerHalf hα f.val) ∈ latticeBCF e lat
    rw [OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf]
    exact f.property⟩

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem LatticeHolderSpace.value_lowerHalf (hα : 0 ≤ α)
    (f : LatticeHolderSpace (K := K) (α := α) e lat) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (f.lowerHalf hα).val = OAI.Analysis.Normed.Function.Holder.HolderMap.value f.val :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.value_lowerHalf hα f.val

omit [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem LatticeHolderSpace.norm_lowerHalf_le_twice (hα : 0 ≤ α)
    (f : LatticeHolderSpace (K := K) (α := α) e lat) :
    ‖f.lowerHalf hα‖ ≤ 2*‖f‖ :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.norm_lowerHalf_le_twice hα f.val

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1857
