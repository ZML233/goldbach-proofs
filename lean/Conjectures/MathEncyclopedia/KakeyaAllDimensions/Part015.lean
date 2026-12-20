import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.Cauchy
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part003
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part004
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part005
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part006
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part007
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part008
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part009

noncomputable section WrapFile1477
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_boundary_firstJet
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (g b : E → F)
    {α C H : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (_ : 0 ≤ H)
    (hb : ∀ x y, ‖b x - b y‖ ≤ H * ‖x - y‖ ^ α)
    (herr : ∀ y, ‖g y - ℓ y • b y‖ ≤ C * |ℓ y| ^ (1 + α))
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt g (ℓ.smulRight (b x)) x := by
  have hgx : g x = 0 := by
    have ht := herr x
    rw [hx, zero_smul, sub_zero, abs_zero, Real.zero_rpow (by linarith : 1 + α ≠ 0), mul_zero] at ht
    exact norm_eq_zero.mp (le_antisymm ht (norm_nonneg _))
  apply hasFDerivAt_of_holder_remainder _ _ _ hα (C := C + H)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hpow : |ℓ y| ^ (1 + α) ≤ ‖y - x‖ ^ (1 + α) :=
    Real.rpow_le_rpow (abs_nonneg _) hl (by linarith)
  have hp : ‖y - x‖ * ‖y - x‖ ^ α = ‖y - x‖ ^ (1 + α) := by
    by_cases hy : y = x
    · subst y
      simp [Real.zero_rpow hα.ne', Real.zero_rpow (by linarith : 1 + α ≠ 0)]
    · rw [Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hy)), Real.rpow_one]
  have he : g y - g x - (ℓ.smulRight (b x)) (y - x) =
      (g y - ℓ y • b y) + ℓ y • (b y - b x) := by
    simp only [hgx, sub_zero, ContinuousLinearMap.smulRight_apply, map_sub, hx, smul_sub, zero_smul]
    abel
  rw [he]
  calc
    _ ≤ ‖g y - ℓ y • b y‖ + ‖ℓ y • (b y - b x)‖ := norm_add_le _ _
    _ ≤ C * ‖y - x‖ ^ (1 + α) + ‖y - x‖ * (H * ‖y - x‖ ^ α) := by
      apply add_le_add ((herr y).trans (mul_le_mul_of_nonneg_left hpow hC))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hl (hb y x) (norm_nonneg _) (norm_nonneg _)
    _ = (C + H) * ‖y - x‖ ^ (1 + α) := by
      rw [mul_left_comm ‖y - x‖ H, hp]
      ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_two_of_derivative_fields
    (f : E → F) (g : E → E →L[ℝ] F) (h : E → E →L[ℝ] E →L[ℝ] F)
    (hf : ∀ x, HasFDerivAt f (g x) x)
    (hg : ∀ x, HasFDerivAt g (h x) x) (hh : Continuous h) :
    ContDiff ℝ 2 f := by
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f
  apply contDiff_succ_iff_fderiv.mpr
  refine ⟨fun x ↦ (hf x).differentiableAt, ?_, ?_⟩
  · intro hn
    norm_num at hn
  · have he : fderiv ℝ f = g := funext (fun x ↦ (hf x).fderiv)
    rw [he]
    exact contDiff_one_iff_hasFDerivAt.mpr ⟨h, hh, hg⟩

end OAI.Analysis.PDE.Schauder
end
end WrapFile1477

noncomputable section WrapFile1478
noncomputable section
open Filter
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eq_boundary_of_scale_error (ℓ : E →L[ℝ] ℝ) (s b : E → ℝ)
    {α C : ℝ} (hα : 0 < α) (herr : ∀ y, |s y - b y| ≤ C * |ℓ y| ^ α)
    {x : E} (hx : ℓ x = 0) : s x = b x := by
  have he := herr x
  rw [hx, abs_zero, Real.zero_rpow hα.ne', mul_zero] at he
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm he (abs_nonneg _)))

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holder_smul_fixed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : E → ℝ) {α H : ℝ}
    (hb : ∀ x y, |b x - b y| ≤ H * ‖x - y‖ ^ α)
    (T : F) (hT : ‖T‖ ≤ 1) (x y : E) :
    ‖b x • T - b y • T‖ ≤ H * ‖x - y‖ ^ α := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |b x - b y| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    _ ≤ _ := by simpa only [mul_one] using hb x y

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_quadraticLift_boundary
    (ℓ : E →L[ℝ] ℝ) (hℓ : ‖ℓ‖ ≤ 1) (s : E → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hs : ∀ y, |s y| ≤ M)
    {x : E} (hx : ℓ x = 0) :
    HasFDerivAt (fun y ↦ (ℓ y) ^ 2 / 2 * s y) (0 : E →L[ℝ] ℝ) x := by
  apply hasFDerivAt_of_holder_remainder _ _ _ (α := 1) (C := M / 2) (by norm_num)
  filter_upwards with y
  have hl : |ℓ y| ≤ ‖y - x‖ := by
    simpa only [hx, sub_zero] using abs_linear_height_sub_le ℓ hℓ y x
  have hsquare : (ℓ y) ^ 2 ≤ ‖y - x‖ ^ 2 := by
    have hh := mul_le_mul hl hl (abs_nonneg (ℓ y)) (norm_nonneg (y - x))
    nlinarith [sq_abs (ℓ y)]
  have hq : 0 ≤ (ℓ y) ^ 2 / 2 := div_nonneg (sq_nonneg _) (by norm_num)
  simp only [hx, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, sub_zero,
    zero_apply, Real.norm_eq_abs, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two,
    abs_mul, abs_of_nonneg hq]
  have hmul := mul_le_mul_of_nonneg_left (hs y) hq
  have hmul' := mul_le_mul_of_nonneg_right hsquare hM
  nlinarith

end OAI.Analysis.PDE.Schauder
end
end WrapFile1478

noncomputable section WrapFile1482
noncomputable section
namespace OAI.Analysis.PDE.Schauder

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullFGGroup : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullFGSpace : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullEGGroup : NormedAddCommGroup (E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullEGSpace : NormedSpace ℝ (E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullFFGGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullFFGSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullEEGGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullEEGSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullEFGGroup : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullEFGSpace : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullFFFGGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullFFFGSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] F →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullEEEGGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance pullEEEGSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] G) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def precomposeJet (L : E →L[ℝ] F) : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E F G).flip L

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem precomposeJet_apply (L : E →L[ℝ] F) (T : F →L[ℝ] G) :
    precomposeJet L T = T.comp L := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_precomposeJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] G) : ‖precomposeJet L T‖ ≤ ‖T‖ := by
  exact (ContinuousLinearMap.opNorm_comp_le T L).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_precomposeJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeJet_apply L hL T

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def precomposeSecondJet (L : E →L[ℝ] F) :
    (F →L[ℝ] F →L[ℝ] G) →L[ℝ] (E →L[ℝ] E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E (F →L[ℝ] G) (E →L[ℝ] G) (precomposeJet L)).comp
    (precomposeJet L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem precomposeSecondJet_apply (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] G) :
    precomposeSecondJet L T = (precomposeJet L).comp (T.comp L) := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_precomposeSecondJet_apply (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] G) : ‖precomposeSecondJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeJet L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_precomposeSecondJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) :
    ‖precomposeSecondJet (G := G) L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro T
  simpa only [one_mul] using norm_precomposeSecondJet_apply L hL T

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def precomposeThirdJet (L : E →L[ℝ] F) (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) :
    E →L[ℝ] E →L[ℝ] E →L[ℝ] G := (precomposeSecondJet L).comp (T.comp L)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_precomposeThirdJet (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (T : F →L[ℝ] F →L[ℝ] F →L[ℝ] G) : ‖precomposeThirdJet L T‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖precomposeSecondJet (G := G) L‖ * ‖T.comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖T.comp L‖ := mul_le_mul_of_nonneg_right (norm_precomposeSecondJet L hL) (norm_nonneg _)
    _ ≤ ‖T‖ := by
      rw [one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le T L).trans
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (norm_nonneg T))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_precomposeFirstJet (L : E →L[ℝ] F)
    (D : F → F →L[ℝ] G) (DD : F → F →L[ℝ] F →L[ℝ] G)
    (x : E) (hD : HasFDerivAt D (DD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeJet L (D (L y))) (precomposeSecondJet L (DD (L x))) x := by
  exact (precomposeJet L).hasFDerivAt.comp x (hD.comp x L.hasFDerivAt)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_precomposeSecondJet (L : E →L[ℝ] F)
    (DD : F → F →L[ℝ] F →L[ℝ] G) (DDD : F → F →L[ℝ] F →L[ℝ] F →L[ℝ] G)
    (x : E) (hDD : HasFDerivAt DD (DDD (L x)) (L x)) :
    HasFDerivAt (fun y ↦ precomposeSecondJet L (DD (L y)))
      (precomposeThirdJet L (DDD (L x))) x := by
  exact (precomposeSecondJet L).hasFDerivAt.comp x (hDD.comp x L.hasFDerivAt)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1482

noncomputable section WrapFile0966
open scoped Matrix.Norms.Elementwise ContDiff
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def quaternionEntryCLM (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] Quaternion ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (show (Matrix (Fin n) (Fin n) (Quaternion ℝ) →ₗ[ℝ] Quaternion ℝ) from
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }).continuous_of_finiteDimensional

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def skewEntryCLM (n : ℕ) (i j : Fin n × Fin 2) :
    Matrix (Fin n) (Fin n) (Quaternion ℝ) →L[ℝ] ℂ :=
  (OAI.OLinearAlgebra.Moore.skewQuaternionEntryCLM i.2 j.2).comp (quaternionEntryCLM n i.1 j.1)

variable {X : Type*} [MetricSpace X] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def pfaffianField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : HolderMap X ℂ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))
    (∑ σ : Equiv.Perm (Fin n × Fin 2),
      OAI.Analysis.Normed.Function.Holder.HolderMap.map (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))
        (OAI.Analysis.Normed.Function.Holder.HolderMap.finiteProduct hα Finset.univ (fun i : Fin n ↦
          OAI.Analysis.Normed.Function.Holder.HolderMap.map (skewEntryCLM n (σ (i, 0)) (σ (i, 1))) A)))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_pfaffianField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (pfaffianField hα n A) x = OAI.OLinearAlgebra.Moore.pfaffian n (OAI.OLinearAlgebra.Moore.skewComplexify (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x)) := by
  simp only [pfaffianField, OAI.Analysis.Normed.Function.Holder.HolderMap.value_map, OAI.Analysis.Normed.Function.Holder.HolderMap.value_sum,
    OAI.Analysis.Normed.Function.Holder.HolderMap.value_finiteProduct, ContinuousLinearMap.mul_apply', OAI.OLinearAlgebra.Moore.pfaffian]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_pfaffianField (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (pfaffianField (X := X) hα n) := by
  unfold pfaffianField
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.mul ℝ ℂ ((2 ^ n * (n.factorial : ℂ))⁻¹))).contDiff.comp
  apply ContDiff.sum
  intro σ hσ
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (ContinuousLinearMap.mul ℝ ℂ (((Equiv.Perm.sign σ : ℤ) : ℂ)))).contDiff.comp
  exact OAI.Analysis.Normed.Function.Holder.HolderMap.contDiff_finiteProduct hα Finset.univ k (fun i ↦
    (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (X := X) (α := α) (skewEntryCLM n (σ (i, 0)) (σ (i, 1)))).contDiff)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def mooreDetField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) : HolderMap X ℝ α :=
  OAI.Analysis.Normed.Function.Holder.HolderMap.map Complex.reCLM (pfaffianField hα n A)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_mooreDetField (hα : 0 ≤ α) (n : ℕ)
    (A : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (mooreDetField hα n A) x = OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) := by
  rw [mooreDetField, OAI.Analysis.Normed.Function.Holder.HolderMap.value_map, value_pfaffianField]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_mooreDetField (hα : 0 ≤ α) (n : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (mooreDetField (X := X) hα n) :=
  (OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM Complex.reCLM).contDiff.comp (contDiff_pfaffianField hα n k)

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0966

noncomputable section WrapFile0967
open scoped Matrix.Norms.Elementwise ContDiff BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

open OAI.OLinearAlgebra.Moore

variable {X : Type*} [MetricSpace X] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fieldEvaluation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (x : X) :
    HolderMap X F α →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp OAI.Analysis.Normed.Function.Holder.HolderMap.valueCLM

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem fieldEvaluation_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : X) (f : HolderMap X F α) : fieldEvaluation x f = OAI.Analysis.Normed.Function.Holder.HolderMap.value f x := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fderiv_mooreDetField_value (hα : 0 ≤ α) (n : ℕ)
    (A D : HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) (x : X) :
    OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDetField hα n) A D) x =
      OAI.OLinearAlgebra.Moore.mooreDifferential n (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x) := by
  have hp : HasDerivAt (fun t : ℝ ↦ A + t • D) D 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add A
  have hF := ((contDiff_mooreDetField (X := X) hα n 1).differentiable
    (by norm_num) (A + (0 : ℝ) • D)).hasFDerivAt
  have hc := hF.comp_hasDerivAt 0 hp
  have he := (fieldEvaluation (α := α) (F := ℝ) x).hasFDerivAt.comp_hasDerivAt 0 hc
  have he' : HasDerivAt (fun t : ℝ ↦ OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.Normed.Function.Holder.HolderMap.value (A + t • D) x))
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value (fderiv ℝ (mooreDetField hα n) A D) x) 0 := by
    simpa only [Function.comp_def, fieldEvaluation_apply, value_mooreDetField,
      zero_smul, add_zero] using he
  have hentry (i j : Fin n) :
      HasDerivAt (fun t : ℝ ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (A + t • D) x i j)
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x i j) 0 := by
    change HasDerivAt (fun t : ℝ ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j + t • OAI.Analysis.Normed.Function.Holder.HolderMap.value D x i j)
      (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x i j) 0
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x i j)).const_add
        (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j)
  have hr := OAI.OLinearAlgebra.Moore.hasDerivAt_mooreDet_path n (fun t : ℝ ↦ OAI.Analysis.Normed.Function.Holder.HolderMap.value (A + t • D) x)
    (OAI.Analysis.Normed.Function.Holder.HolderMap.value D x) 0 hentry
  exact he'.unique (by simpa only [zero_smul, add_zero] using hr)

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile0967

noncomputable section WrapFile1776
open scoped ContDiff Matrix.Norms.Elementwise
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {X Y : Type*} [MetricSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ} {α : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldMatrixGroup : NormedAddCommGroup (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldMatrixSpace : NormedSpace ℝ (Matrix (Fin n) (Fin n) (Quaternion ℝ)) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldRealHolderGroup : NormedAddCommGroup (OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldRealHolderSpace : NormedSpace ℝ (OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiableAt_mooreDetField (hα : 0 ≤ α) (a : (OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) :
    DifferentiableAt ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n) a :=
  (OAI.Analysis.Normed.Function.Holder.contDiff_mooreDetField hα n 1).differentiable (by norm_num) a

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_mooreDetField_affine (hα : 0 ≤ α)
    (L : Y →L[ℝ] (OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (a : (OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (c : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α) (y : Y) :
    HasFDerivAt (fun z => OAI.Analysis.Normed.Function.Holder.mooreDetField hα n (a+L z)-c)
      ((fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n) (a+L y)).comp L) y :=
  hasFDerivAt_affine_map_sub L (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n) a c y
    (differentiableAt_mooreDetField hα (a+L y))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasFDerivAt_mooreDetField_comp (hα : 0 ≤ α)
    (L : Y →L[ℝ] (OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin n) (Fin n) (Quaternion ℝ)) α)) (y : Y) :
    HasFDerivAt (fun z => OAI.Analysis.Normed.Function.Holder.mooreDetField hα n (L z))
      ((fderiv ℝ (OAI.Analysis.Normed.Function.Holder.mooreDetField hα n) (L y)).comp L) y :=
  (differentiableAt_mooreDetField hα (L y)).hasFDerivAt.comp y L.hasFDerivAt

end OAI.Analysis.PDE.Schauder
end
end WrapFile1776

noncomputable section WrapFile1160
noncomputable section
namespace OAI.Analysis.PDE.Variational

variable {T H K : Type*} [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def completionMap (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K) :
    GradientCompletion g →L[ℝ] GradientCompletion h :=
  completedValue g (testGradient h)

omit [CompleteSpace H] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem completionMap_test (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖≤‖g t‖) (t : T) :
    completionMap g h (testGradient g t) = testGradient h t := by
  apply completedValue_testGradient (C := 1)
  intro t
  change ‖h t‖≤1*‖g t‖
  simpa only [one_mul] using hnorm t

omit [CompleteSpace H] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem completionMap_norm (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (u : GradientCompletion g) :
    ‖completionMap g h u‖=‖u‖ := by
  have heq := (denseRange_testGradient g).equalizer
    ((completionMap g h).continuous.norm) continuous_norm
    (funext fun t ↦ by
      rw [Function.comp_apply, completionMap_test g h (fun t ↦ (hnorm t).le)]
      exact hnorm t)
  exact congrFun heq u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem completionMap_inverse (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (u : GradientCompletion g) :
    completionMap h g (completionMap g h u)=u := by
  have heq := (denseRange_testGradient g).equalizer
    ((completionMap h g).continuous.comp (completionMap g h).continuous) continuous_id
    (funext fun t ↦ by
      simp only [Function.comp_apply, completionMap_test g h (fun t ↦ (hnorm t).le),
        completionMap_test h g (fun t ↦ (hnorm t).ge), id_eq])
  exact congrFun heq u

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def completionIsometry (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) : GradientCompletion g ≃ₗᵢ[ℝ] GradientCompletion h where
  toLinearEquiv :=
    { (completionMap g h).toLinearMap with
      invFun := completionMap h g
      left_inv := completionMap_inverse g h hnorm
      right_inv := completionMap_inverse h g (fun t ↦ (hnorm t).symm) }
  norm_map' := completionMap_norm g h hnorm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem completionIsometry_test (g : T→ₗ[ℝ]H) (h : T→ₗ[ℝ]K)
    (hnorm : ∀ t, ‖h t‖=‖g t‖) (t : T) :
    completionIsometry g h hnorm (testGradient g t)=testGradient h t :=
  completionMap_test g h (fun t ↦ (hnorm t).le) t

end OAI.Analysis.PDE.Variational
end
end WrapFile1160

noncomputable section WrapFile0035
open OAI.Analysis.Fourier.Wave

namespace OAI.Analysis.Fourier.SquareFunction

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem weighted_symbol_energy (m r : ℝ) (z : ℂ) (hr : 0 < r) :
    ENNReal.ofReal (m ^ 2 / r) * ENNReal.ofReal (‖z‖ ^ 2) =
      ENNReal.ofReal (‖(m : ℂ) * z‖ ^ 2 / r) := by
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg m) hr.le)]
  congr 1
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_fourier_energy {n : ℕ} (α : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    Measurable (fun z : ℝ × Space n =>
      ENNReal.ofReal ((radiusMultiplier α ‖z.2‖ z.1) ^ 2 / z.1) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) z.2‖ ^ 2)) := by
  have hm : Measurable (fun z : ℝ × Space n => radiusMultiplier α ‖z.2‖ z.1) :=
    (measurable_radiusMultiplier α).comp ((continuous_norm.measurable.comp measurable_snd).prodMk
      measurable_fst)
  have hg := (Lp.stronglyMeasurable ((Lp.fourierTransformₗᵢ (Space n) ℂ) f)).measurable
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_radius_symbol {n : ℕ} (α r : ℝ) :
    Measurable (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ)) := by
  have hm : Measurable (fun ξ : Space n => radiusMultiplier α ‖ξ‖ r) :=
    (measurable_radiusMultiplier α).comp
    (continuous_norm.measurable.prodMk (measurable_const (a := r)))
  exact Complex.measurable_ofReal.comp hm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_spectral_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    (∫⁻ r in Ioi 0, ∫⁻ ξ : Space n,
      ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2)) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f‖ ^ 2) := by
  let g := (Lp.fourierTransformₗᵢ (Space n) ℂ) f
  have hpos : ∀ᵐ ξ : Space n ∂volume, 0 < ‖ξ‖ := by
    simp only [norm_pos_iff, ae_iff, not_not]
    exact measure_singleton (0 : Space n)
  have hF : Measurable (fun ξ : Space n => ENNReal.ofReal (‖g ξ‖ ^ 2)) := by
    have hg := (Lp.stronglyMeasurable g).measurable
    fun_prop
  rw [spectral_energy_identity volume hα (fun ξ : Space n => ‖ξ‖)
    continuous_norm.measurable hpos (fun ξ => ENNReal.ofReal (‖g ξ‖ ^ 2)) hF]
  have hi : Integrable (fun ξ => ‖g ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
    (fun ξ => sq_nonneg ‖g ξ‖)), ← OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral]
  dsimp [g]
  rw [LinearIsometryEquiv.norm_map,
    ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ae_memLp_radius_symbol {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2 := by
  have hfinite := ae_lt_top (measurable_fourier_energy α f).lintegral_prod_right'
    (μ := volume.restrict (Ioi 0))
    (show (∫⁻ r in Ioi 0, ∫⁻ ξ : Space n,
      ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2)) ≠ ∞ by
      rw [fourier_spectral_energy hα f]
      exact ENNReal.ofReal_ne_top)
  filter_upwards [hfinite, ae_restrict_mem measurableSet_Ioi] with r hfin hr
  change 0 < r at hr
  let g := (Lp.fourierTransformₗᵢ (Space n) ℂ) f
  have hm : AEStronglyMeasurable (fun ξ : Space n =>
      (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) volume :=
    (measurable_radius_symbol α r).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  have hi : Integrable (fun ξ : Space n =>
      ‖(radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ‖ ^ 2 / r) := by
    refine ⟨by simpa only [pow_two, div_eq_mul_inv, Pi.mul_apply] using
      (hm.norm.mul hm.norm).mul_const (r⁻¹),
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
        (fun ξ => div_nonneg (sq_nonneg _) hr.le))).2 ?_⟩
    simpa only [weighted_symbol_energy _ _ _ hr] using hfin
  apply (memLp_two_iff_integrable_sq_norm hm).2
  convert hi.mul_const r using 1
  ext ξ
  exact (div_mul_cancel₀ _ (ne_of_gt hr)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def differentiatedBochnerRieszL2 {n : ℕ} (α r : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    OAI.Analysis.Fourier.Wave.WaveL2 n := by
  classical
  exact if h : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2 then
    OAI.Analysis.Fourier.Wave.fourierMultiplierL2 (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ)) f h else 0

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiatedBochnerRieszL2_energy {n : ℕ} (α r : ℝ)
    (hr : 0 < r) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) =
      ∫⁻ ξ : Space n, ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
        ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2) := by
  have hi : Integrable (fun ξ : Space n =>
      ‖(radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hdom.aestronglyMeasurable).1 hdom
  have he : ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 =
      ∫ ξ : Space n, ‖(radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2 := by
    rw [differentiatedBochnerRieszL2, dite_eq_left hdom,
      OAI.Analysis.Fourier.Wave.norm_sq_fourierMultiplierL2]
    simp only [norm_mul, mul_pow]
  rw [he, ← integral_div]
  rw [ofReal_integral_eq_lintegral_ofReal (hi.div_const r)
    (Filter.Eventually.of_forall (fun ξ => div_nonneg (sq_nonneg _) hr.le))]
  apply lintegral_congr
  intro ξ
  exact (weighted_symbol_energy _ _ _ hr).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stein_square_function_L2 {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    (∫⁻ r in Ioi 0, ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r)) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f‖ ^ 2) := by
  rw [← fourier_spectral_energy hα f]
  apply lintegral_congr_ae
  filter_upwards [ae_memLp_radius_symbol hα f, ae_restrict_mem measurableSet_Ioi]
    with r hr hpos
  exact differentiatedBochnerRieszL2_energy α r hpos f hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_stein_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    IntegrableOn (fun r => ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) (Ioi 0) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun r => ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sq_nonneg _) hr.le
  have he : (fun r => ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r))
      =ᵐ[volume.restrict (Ioi 0)] (fun r => ∫⁻ ξ : Space n,
        ENNReal.ofReal ((radiusMultiplier α ‖ξ‖ r) ^ 2 / r) *
          ENNReal.ofReal (‖((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ‖ ^ 2)) := by
    filter_upwards [ae_memLp_radius_symbol hα f, ae_restrict_mem measurableSet_Ioi]
      with r hr hpos
    exact differentiatedBochnerRieszL2_energy α r hpos f hr
  have hm : AEMeasurable (fun r => ENNReal.ofReal
      (‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r)) (volume.restrict (Ioi 0)) :=
    (measurable_fourier_energy α f).lintegral_prod_right'.aemeasurable.congr he.symm
  have hreal : AEStronglyMeasurable
      (fun r => ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r)
      (volume.restrict (Ioi 0)) := by
    apply hm.ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards [hn] with r hr
    exact ENNReal.toReal_ofReal hr
  refine ⟨hreal, (hasFiniteIntegral_iff_ofReal hn).2 ?_⟩
  rw [stein_square_function_L2 hα f]
  exact ENNReal.ofReal_lt_top

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem stein_square_function_L2_real {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : OAI.Analysis.Fourier.Wave.WaveL2 n) :
    (∫ r in Ioi 0, ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) =
      α / (2 * α - 1) * ‖f‖ ^ 2 := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)]
      (fun r => ‖differentiatedBochnerRieszL2 α r f‖ ^ 2 / r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact div_nonneg (sq_nonneg _) hr.le
  have hc : 0 ≤ α / (2 * α - 1) * ‖f‖ ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have h := congrArg ENNReal.toReal (stein_square_function_L2 hα f)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stein_energy hα f) hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), ENNReal.toReal_ofReal hc] at h
  exact h

end OAI.Analysis.Fourier.SquareFunction
end WrapFile0035

noncomputable section WrapFile0041
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radiusDerivativeCycles {n : ℕ} (α r : ℝ) (f : SchwartzMap (Space n) ℂ) :
    Space n → ℂ :=
  𝓕⁻ (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_radius_symbol {n : ℕ} (α r : ℝ) (g : Space n → ℂ)
    (hg : MemLp (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) 2) :
    Integrable (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) := by
  have hs : Function.support (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * g ξ) ⊆
      Metric.closedBall (0 : Space n) r := by
    intro ξ hξ
    by_contra hn
    have hgt : r < ‖ξ‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
    have hnr : ¬ ‖ξ‖ < r := by
      exact not_lt_of_ge hgt.le
    exact hξ (by simp [radiusMultiplier, hnr])
  exact (integrableOn_iff_integrable_of_support_subset hs).1
    ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact (isCompact_closedBall 0 r))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem classical_multiplier_coe {n : ℕ} (m : Space n → ℂ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2)
    (hi : Integrable (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ)) :
    (fun x => OAI.Analysis.Fourier.Wave.fourierMultiplierL2 m f hdom x) =ᵐ[volume]
      𝓕⁻ (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) := by
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := hdom.toLp _
  have hcoe : (g : Space n → ℂ) =ᵐ[volume]
      (fun ξ => m ξ * ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) :=
    hdom.coeFn_toLp
  have hg : Integrable (g : Space n → ℂ) := hi.congr hcoe.symm
  have hInv := OAI.Analysis.Fourier.Wave.inverseFourierL2_coe g hg
  filter_upwards [hInv] with x hx
  change ((Lp.fourierTransformₗᵢ (Space n) ℂ).symm g) x = _
  rw [hx, Real.fourierInv_congr_ae hcoe x]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiatedBochnerRieszL2_classical_coe {n : ℕ} (α r : ℝ) (f : OAI.Analysis.Fourier.Wave.WaveL2 n)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) 2) :
    (fun x => differentiatedBochnerRieszL2 α r f x) =ᵐ[volume]
      𝓕⁻ (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
        ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) ξ) := by
  simp only [differentiatedBochnerRieszL2, dite_eq_left hdom]
  exact classical_multiplier_coe (n := n) (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ))
    f hdom (integrable_radius_symbol (n := n) α r
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f) hdom)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem differentiatedBochnerRieszL2_schwartz_coe {n : ℕ} (α r : ℝ)
    (f : SchwartzMap (Space n) ℂ)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2)) ξ) 2) :
    (fun x => differentiatedBochnerRieszL2 α r (f.toLp 2) x) =ᵐ[volume]
      radiusDerivativeCycles α r f := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  change MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
    ((Lp.fourierTransformₗᵢ (Space n) ℂ) f₂) ξ) 2 at hdom
  change (fun x => differentiatedBochnerRieszL2 α r f₂ x) =ᵐ[volume] _
  have hF : (Lp.fourierTransformₗᵢ (Space n) ℂ) f₂ = (𝓕 f).toLp 2 := by
    change 𝓕 (f.toLp 2) = (𝓕 f).toLp 2
    exact SchwartzMap.toLp_fourier_eq f
  have hbase := differentiatedBochnerRieszL2_classical_coe (n := n) α r f₂ hdom
  have hcoe : (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) f₂) ξ) =ᵐ[volume]
      (fun ξ => (radiusMultiplier α ‖ξ‖ r : ℂ) * (𝓕 f) ξ) := by
    rw [hF]
    filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
    rw [hξ]
  filter_upwards [hbase] with x hx
  rw [hx, Real.fourierInv_congr_ae hcoe x]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_radiusDerivativeCycles {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    Measurable (fun z : ℝ × Space n => radiusDerivativeCycles α z.1 f z.2) := by
  have hm : Measurable (fun z : (ℝ × Space n) × Space n =>
      radiusMultiplier α ‖z.2‖ z.1.1) :=
    (measurable_radiusMultiplier α).comp
      ((continuous_norm.measurable.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_fst))
  have hi : StronglyMeasurable (fun z : (ℝ × Space n) × Space n =>
      Complex.exp ((2 * Real.pi * (inner ℝ z.1.2 z.2) : ℝ) * Complex.I) *
        ((radiusMultiplier α ‖z.2‖ z.1.1 : ℂ) * (𝓕 f) z.2)) := by
    apply Measurable.stronglyMeasurable
    have hf := (𝓕 f).continuous.measurable
    fun_prop
  have h := (hi.integral_prod_right' (ν := (volume : Measure (Space n)))).measurable
  simpa only [radiusDerivativeCycles, Real.fourierInv_eq', smul_eq_mul,
    real_inner_comm] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusDerivativeCycles_energy {n : ℕ} (α r : ℝ) (hr : 0 < r)
    (f : SchwartzMap (Space n) ℂ)
    (hdom : MemLp (fun ξ : Space n => (radiusMultiplier α ‖ξ‖ r : ℂ) *
      ((Lp.fourierTransformₗᵢ (Space n) ℂ) (f.toLp 2)) ξ) 2) :
    (∫⁻ x : Space n, ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
      ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r (f.toLp 2)‖ ^ 2 / r) := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  let g : OAI.Analysis.Fourier.Wave.WaveL2 n := differentiatedBochnerRieszL2 α r f₂
  have hcoe : (fun x => g x) =ᵐ[volume] radiusDerivativeCycles α r f :=
    differentiatedBochnerRieszL2_schwartz_coe α r f hdom
  have hi : Integrable (fun x => ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  change _ = ENNReal.ofReal (‖g‖ ^ 2 / r)
  rw [OAI.Analysis.Fourier.Wave.waveL2_norm_sq_integral, ← integral_div,
    ofReal_integral_eq_lintegral_ofReal (hi.div_const r)
      (Filter.Eventually.of_forall (fun x => div_nonneg (sq_nonneg _) hr.le))]
  apply lintegral_congr_ae
  filter_upwards [hcoe] with x hx
  rw [← hx, ENNReal.ofReal_div_of_pos hr,
    ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusDerivativeCycles_ae_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    ∀ᵐ r ∂volume.restrict (Ioi 0),
      (∫⁻ x : Space n, ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
        ENNReal.ofReal (‖differentiatedBochnerRieszL2 α r (f.toLp 2)‖ ^ 2 / r) := by
  let f₂ : OAI.Analysis.Fourier.Wave.WaveL2 n := f.toLp 2 volume
  have hdom := ae_memLp_radius_symbol hα f₂
  filter_upwards [hdom, ae_restrict_mem measurableSet_Ioi] with r hr hpos
  exact radiusDerivativeCycles_energy α r hpos f hr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem complex_energy_comm {n : ℕ}
    (G : ℝ × Space n → ℂ) (hG : Measurable G) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) =
    (∫⁻ r in Ioi 0, ∫⁻ x : Space n,
      ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) := by
  have hm : Measurable (fun z : ℝ × Space n =>
      ‖G z‖ₑ ^ 2 / ENNReal.ofReal z.1) := by
    exact (hG.enorm.pow_const (2 : ℕ)).div
      (ENNReal.measurable_ofReal.comp measurable_fst)
  have hm' : Measurable (fun z : Space n × ℝ =>
      ‖G (z.2, z.1)‖ₑ ^ 2 / ENNReal.ofReal z.2) :=
    hm.comp measurable_swap
  exact lintegral_lintegral_swap (μ := (volume : Measure (Space n)))
    (ν := volume.restrict (Ioi 0))
    (f := fun x r => ‖G (r, x)‖ₑ ^ 2 / ENNReal.ofReal r) hm'.aemeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusDerivativeCycles_energy_comm {n : ℕ} (α : ℝ)
    (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
    (∫⁻ r in Ioi 0, ∫⁻ x : Space n,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) :=
  complex_energy_comm (fun z => radiusDerivativeCycles α z.1 f z.2)
    (measurable_radiusDerivativeCycles α f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusDerivativeCycles_total_energy {n : ℕ} [NeZero n] {α : ℝ}
    (hα : 1 / 2 < α) (f : SchwartzMap (Space n) ℂ) :
    (∫⁻ x : Space n, ∫⁻ r in Ioi 0,
      ‖radiusDerivativeCycles α r f x‖ₑ ^ 2 / ENNReal.ofReal r) =
      ENNReal.ofReal (α / (2 * α - 1) * ‖f.toLp 2 volume‖ ^ 2) := by
  rw [radiusDerivativeCycles_energy_comm]
  have h := radiusDerivativeCycles_ae_energy hα f
  generalize hf₂ : f.toLp 2 volume = f₂ at h ⊢
  exact (lintegral_congr_ae h).trans (stein_square_function_L2 hα f₂)

end OAI.Analysis.Fourier.SquareFunction
end
end WrapFile0041

noncomputable section WrapFile0042
open MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radiusPhase (t s : ℝ) : ℂ :=
  Complex.exp ((-2 * Real.pi * s * t : ℝ) * Complex.I)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem norm_radiusPhase (t s : ℝ) : ‖radiusPhase t s‖ = 1 := by
  simp [radiusPhase, Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem measurable_radiusPhase (t : ℝ) : Measurable (radiusPhase t) := by
  unfold radiusPhase
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusPhase_add (t a b : ℝ) :
    radiusPhase t (a + b) = radiusPhase t a * radiusPhase t b := by
  rw [radiusPhase, radiusPhase, radiusPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusPhase_mul (t a b : ℝ) : radiusPhase t (a * b) = radiusPhase (a * t) b := by
  unfold radiusPhase
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_eq_radiusPhase (φ : ℝ → ℂ) (t : ℝ) :
    𝓕 φ t = ∫ s, radiusPhase t s * φ s := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integral_radius_shift_dilate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → E) (b δ : ℝ) :
    (∫ s, φ ((s - b) / δ)) = |δ| • ∫ s, φ s := by
  rw [integral_sub_right_eq_self (fun s => φ (s / δ)) b, Measure.integral_comp_div]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_radius_shift_dilate {φ : ℝ → ℂ} (hφ : Integrable φ)
    (b : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    Integrable (fun s => φ ((s - b) / δ)) :=
  (hφ.comp_div hδ).comp_sub_right b

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_radius_shift_dilate (φ : ℝ → ℂ) (b t : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    𝓕 (fun s => φ ((s - b) / δ)) t =
      (δ : ℂ) * radiusPhase t b * 𝓕 φ (δ * t) := by
  rw [fourier_eq_radiusPhase, fourier_eq_radiusPhase]
  have he (s : ℝ) : radiusPhase t s * φ ((s - b) / δ) =
      radiusPhase t b * (radiusPhase (δ * t) ((s - b) / δ) * φ ((s - b) / δ)) := by
    have hp : radiusPhase t s = radiusPhase t b * radiusPhase (δ * t) ((s - b) / δ) := by
      rw [← radiusPhase_mul, mul_div_cancel₀ _ hδ.ne', ← radiusPhase_add]
      congr 1
      ring
    rw [hp, mul_assoc]
  simp_rw [he]
  rw [integral_const_mul,
    integral_radius_shift_dilate (fun s => radiusPhase (δ * t) s * φ s) b δ, abs_of_pos hδ,
    Complex.real_smul]
  ring

section Superposition

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_integral_swap {G : ℝ × X → ℂ} (hG : Integrable G (volume.prod μ))
    (t : ℝ) :
    𝓕 (fun s => ∫ ξ, G (s, ξ) ∂μ) t = ∫ ξ, 𝓕 (fun s => G (s, ξ)) t ∂μ := by
  have ht : Integrable (fun z : ℝ × X => radiusPhase t z.1 * G z) (volume.prod μ) := by
    apply hG.mono
      (((measurable_radiusPhase t).comp measurable_fst).aestronglyMeasurable.mul
        hG.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun z => by simp
  simp_rw [fourier_eq_radiusPhase, ← integral_const_mul]
  exact integral_integral_swap ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def radiusSuperposition (φ : ℝ → ℂ) (δ : ℝ) (R : X → ℝ) (a : X → ℂ) (s : ℝ) : ℂ :=
  ∫ ξ, φ ((s - R ξ) / δ) * a ξ ∂μ

omit [SFinite μ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_radiusSuperposition_kernel (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    Integrable (fun z : X × ℝ => φ ((z.2 - R z.1) / δ) * a z.1) (μ.prod volume) := by
  have hm : Measurable (fun z : X × ℝ => φ ((z.2 - R z.1) / δ) * a z.1) :=
    (φ.continuous.measurable.comp
      ((measurable_snd.sub (hR.comp measurable_fst)).div_const δ)).mul
        (ham.comp measurable_fst)
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  constructor
  · exact Filter.Eventually.of_forall fun ξ =>
      (integrable_radius_shift_dilate (φ.integrable) (R ξ) hδ.ne').mul_const (a ξ)
  · have he (ξ : X) : (∫ s : ℝ, ‖φ ((s - R ξ) / δ) * a ξ‖) =
        (δ * ∫ s : ℝ, ‖φ s‖) * ‖a ξ‖ := by
      simp_rw [norm_mul]
      rw [integral_mul_const,
        integral_radius_shift_dilate (fun s : ℝ => ‖φ s‖) (R ξ) δ,
        abs_of_pos hδ, smul_eq_mul]
    simpa only [he] using ha.norm.const_mul (δ * ∫ s : ℝ, ‖φ s‖)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    Integrable (radiusSuperposition μ φ δ R a) :=
  (integrable_radiusSuperposition_kernel μ φ hδ hR ham ha).integral_prod_right

omit [SFinite μ] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_radiusSuperposition_le (φ : SchwartzMap ℝ ℂ) (δ : ℝ) (R : X → ℝ)
    {a : X → ℂ} (ha : Integrable a μ) (s : ℝ) :
    ‖radiusSuperposition μ φ δ R a s‖ ≤
      SchwartzMap.seminorm ℝ 0 0 φ * ∫ ξ, ‖a ξ‖ ∂μ := by
  unfold radiusSuperposition
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (ha.norm.const_mul _)
  exact Filter.Eventually.of_forall fun ξ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ φ _) (norm_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) :
    MemLp (radiusSuperposition μ φ δ R a) 2 := by
  have hi := integrable_radiusSuperposition μ φ hδ hR ham ha
  apply (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).2
  have hm : AEStronglyMeasurable (fun s => ‖radiusSuperposition μ φ δ R a s‖ ^ 2) volume := by
    simp_rw [pow_two]
    exact hi.aestronglyMeasurable.norm.mul hi.aestronglyMeasurable.norm
  apply (hi.norm.const_mul (SchwartzMap.seminorm ℝ 0 0 φ * ∫ ξ, ‖a ξ‖ ∂μ)).mono'
    hm
  exact Filter.Eventually.of_forall fun s => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
    exact mul_le_mul_of_nonneg_right (norm_radiusSuperposition_le μ φ δ R ha s) (norm_nonneg _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_radiusSuperposition (φ : SchwartzMap ℝ ℂ)
    {δ : ℝ} (hδ : 0 < δ) {R : X → ℝ} (hR : Measurable R)
    {a : X → ℂ} (ham : Measurable a) (ha : Integrable a μ) (t : ℝ) :
    𝓕 (radiusSuperposition μ φ δ R a) t =
      (δ : ℂ) * 𝓕 (φ : ℝ → ℂ) (δ * t) *
        ∫ ξ, radiusPhase t (R ξ) * a ξ ∂μ := by
  have hk : Integrable (fun z : ℝ × X => φ ((z.1 - R z.2) / δ) * a z.2)
      (volume.prod μ) :=
    (integrable_radiusSuperposition_kernel μ φ hδ hR ham ha).swap
  change 𝓕 (fun s => ∫ ξ, φ ((s - R ξ) / δ) * a ξ ∂μ) t = _
  rw [fourier_integral_swap μ hk]
  have he (ξ : X) : 𝓕 (fun s => φ ((s - R ξ) / δ) * a ξ) t =
      ((δ : ℂ) * 𝓕 (φ : ℝ → ℂ) (δ * t)) * (radiusPhase t (R ξ) * a ξ) := by
    rw [fourier_eq_radiusPhase]
    simp_rw [← mul_assoc]
    rw [integral_mul_const, ← fourier_eq_radiusPhase,
      fourier_radius_shift_dilate (φ : ℝ → ℂ) (R ξ) t hδ]
    ring
  simp_rw [he]
  exact integral_const_mul _ _

end Superposition

end OAI.Analysis.Fourier.SquareFunction
end
end WrapFile0042

noncomputable section WrapFile0044
open OAI.Analysis.Fourier.Wave

open MeasureTheory FourierTransform Set
open scoped ENNReal

noncomputable section
namespace OAI.Analysis.Fourier.SquareFunction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def spatialPhase {n : ℕ} (x ξ : Space n) : ℂ :=
  Complex.exp ((2 * Real.pi * inner ℝ ξ x : ℝ) * Complex.I)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem norm_spatialPhase {n : ℕ} (x ξ : Space n) : ‖spatialPhase x ξ‖ = 1 := by
  simp [spatialPhase, Complex.norm_exp]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_spatialPhase {n : ℕ} (x : Space n) : Continuous (spatialPhase x) := by
  unfold spatialPhase
  fun_prop

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_spatialPhase_mul {n : ℕ} (x : Space n) {a : Space n → ℂ}
    (ha : Integrable a) : Integrable (fun ξ => spatialPhase x ξ * a ξ) := by
  apply ha.mono ((continuous_spatialPhase x).aestronglyMeasurable.mul ha.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ξ => by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def thinShellCycles {n : ℕ} (φ : ℝ → ℂ) (δ : ℝ) (f : SchwartzMap (Space n) ℂ)
    (x : Space n) (s : ℝ) : ℂ :=
  𝓕⁻ (fun ξ : Space n => φ ((s - ‖ξ‖) / δ) * (𝓕 f) ξ) x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thinShellCycles_eq_radiusSuperposition {n : ℕ} (φ : ℝ → ℂ) (δ : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    thinShellCycles φ δ f x =
      radiusSuperposition volume φ δ (fun ξ : Space n => ‖ξ‖)
        (fun ξ => spatialPhase x ξ * (𝓕 f) ξ) := by
  funext s
  rw [thinShellCycles, Real.fourierInv_eq', radiusSuperposition]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    simp only [spatialPhase, smul_eq_mul]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radiusPhase_norm_eq_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    radiusPhase t ‖ξ‖ = OAI.Analysis.Fourier.Wave.wavePhase t ξ := by
  unfold radiusPhase OAI.Analysis.Fourier.Wave.wavePhase
  congr 1
  push_cast
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem halfWaveIntegral_eq_spatialPhase {n : ℕ} (t : ℝ)
    (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x =
      ∫ ξ : Space n, radiusPhase t ‖ξ‖ * (spatialPhase x ξ * (𝓕 f) ξ) := by
  rw [OAI.Analysis.Fourier.Wave.halfWaveIntegral_eq_fourierInv, Real.fourierInv_eq']
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    have hf : (𝓕 (f : Space n → ℂ)) ξ = (𝓕 f) ξ :=
      (congrFun (SchwartzMap.fourier_coe f) ξ).symm
    dsimp only
    rw [hf, radiusPhase_norm_eq_wavePhase]
    simp only [spatialPhase, smul_eq_mul]
    ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fourier_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) (t : ℝ) :
    𝓕 (thinShellCycles φ δ f x) t =
      (δ : ℂ) * (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x := by
  rw [thinShellCycles_eq_radiusSuperposition]
  have ham : Measurable (fun ξ : Space n => spatialPhase x ξ * (𝓕 f) ξ) :=
    (continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable
  rw [fourier_radiusSuperposition volume φ hδ continuous_norm.measurable ham
    (integrable_spatialPhase_mul x (𝓕 f).integrable) t,
    ← halfWaveIntegral_eq_spatialPhase]
  rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem integrable_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    Integrable (thinShellCycles φ δ f x) := by
  rw [thinShellCycles_eq_radiusSuperposition]
  exact integrable_radiusSuperposition volume φ hδ continuous_norm.measurable
    ((continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable)
    (integrable_spatialPhase_mul x (𝓕 f).integrable)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem memLp_thinShellCycles {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    MemLp (thinShellCycles φ δ f x) 2 := by
  rw [thinShellCycles_eq_radiusSuperposition]
  exact memLp_radiusSuperposition volume φ hδ continuous_norm.measurable
    ((continuous_spatialPhase x).measurable.mul (𝓕 f).continuous.measurable)
    (integrable_spatialPhase_mul x (𝓕 f).integrable)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem thinShellCycles_radius_L2_identity {n : ℕ} (φ : SchwartzMap ℝ ℂ) {δ : ℝ}
    (hδ : 0 < δ) (f : SchwartzMap (Space n) ℂ) (x : Space n) :
    eLpNorm (thinShellCycles φ δ f x) 2 volume =
      ENNReal.ofReal δ *
        eLpNorm (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) 2 volume := by
  rw [← eLpNorm_fourier_line (integrable_thinShellCycles φ hδ f x)
    (memLp_thinShellCycles φ hδ f x)]
  have he : 𝓕 (thinShellCycles φ δ f x) = (δ : ℂ) •
      (fun t : ℝ => (𝓕 φ) (δ * t) * OAI.Analysis.Fourier.LocalSmoothing.halfWaveIntegral t f x) := by
    funext t
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      fourier_thinShellCycles φ hδ f x t
  rw [he, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ]

end OAI.Analysis.Fourier.SquareFunction
end
end WrapFile0044

noncomputable section WrapFile1088
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace OAI.Analysis.Calculus.SmoothExtension

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [AddCommGroup T]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_contDiff_extension_of_local
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀x ∈ K, ∀z, x + L z ∈ K)
    (hcover : ∀x ∈ K, ∃z, x + L z ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiff ℝ q g ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧
      (∀x z, g (x + L z) = g x) ∧ ∀x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local hK q u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    (hρ.of_le (by simp)) hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_contDiff_extension_of_local_on
    (L : T →+ E) (hL : ∀R : ℝ, {z : T | ‖L z‖ ≤ R}.Finite)
    {K C : Set E} (hK : IsClosed K) (hC : IsCompact C)
    (hKper : ∀x ∈ K, ∀z, x + L z ∈ K)
    (hcover : ∀x ∈ K, ∃z, x + L z ∈ C)
    (q : ℕ) (u : E → ℝ) (huper : ∀x ∈ K, ∀z, u (x + L z) = u x)
    (hl : ∀x ∈ K, ∃U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃g : E → ℝ, ContDiffOn ℝ q g U ∧ ∀y ∈ K ∩ U, g y = u y) :
    ∃g : E → ℝ, ContDiff ℝ q g ∧
      (∀x z, g (x + L z) = g x) ∧ ∀x ∈ K, g x = u x := by
  obtain ⟨g,hg,hgu⟩ := exists_contDiff_extension_of_local_on hK q u hl
  obtain ⟨ρ,hρ,hρc,hρ0,hρ1⟩ := exists_smooth_compact_one_on_compact hC
  apply exists_periodic_extension_of_weight L hL hKper u g ρ huper hg hgu
    (hρ.of_le (by simp)) hρc hρ0
  intro x hx
  obtain ⟨z,hz⟩ := hcover x hx
  exact ⟨z,hρ1 _ hz⟩

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1088

noncomputable section WrapFile1313
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem half_holder_bound {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] (f : X → F) {α A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₀ : ∀ x y, ‖f x - f y‖ ≤ A)
    (hα : ∀ x y, ‖f x - f y‖ ≤ B * (dist x y) ^ α) :
    ∀ x y, ‖f x - f y‖ ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) := by
  intro x y
  have hd : ((dist x y) ^ (α / 2)) ^ 2 = (dist x y) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul dist_nonneg]
    congr 1
    ring
  have hs : (Real.sqrt (A * B)) ^ 2 = A * B := Real.sq_sqrt (mul_nonneg hA hB)
  have hsq : ‖f x - f y‖ ^ 2 ≤ A * (B * (dist x y) ^ α) := by
    simpa only [pow_two] using mul_le_mul (h₀ x y) (hα x y) (norm_nonneg _) hA
  have ht : 0 ≤ Real.sqrt (A * B) * (dist x y) ^ (α / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  have ht2 : (Real.sqrt (A * B) * (dist x y) ^ (α / 2)) ^ 2 =
      A * (B * (dist x y) ^ α) := by rw [mul_pow, hs, hd]; ring
  nlinarith

namespace HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem value_half_holder (f : HolderMap X F α) :
    ∀ x y, ‖HolderMap.value f x - HolderMap.value f y‖ ≤
      Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖) * (dist x y) ^ (α / 2) := by
  apply half_holder_bound (HolderMap.value f) (by positivity) (norm_nonneg f)
  · intro x y
    have hx := (HolderMap.value f).norm_coe_le_norm x
    have hy := (HolderMap.value f).norm_coe_le_norm y
    exact (r_norm_sub_le _ _).trans (by linarith)
  · exact HolderMap.norm_sub_le f

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) : HolderMap X F (α / 2) :=
  HolderMap.ofBounded (by positivity) (HolderMap.value f) (HolderMap.value_half_holder f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
@[simp] theorem value_lowerHalf (hα : 0 ≤ α) (f : HolderMap X F α) :
    HolderMap.value (HolderMap.lowerHalf hα f) = HolderMap.value f := rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_lowerHalf_le (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ max ‖HolderMap.value f‖ (Real.sqrt (2 * ‖HolderMap.value f‖ * ‖f‖)) :=
  HolderMap.norm_ofBounded_le (by positivity) _ (Real.sqrt_nonneg _) (HolderMap.value_half_holder f)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_lowerHalf_le_twice (hα : 0 ≤ α) (f : HolderMap X F α) :
    ‖HolderMap.lowerHalf hα f‖ ≤ 2 * ‖f‖ := by
  apply (HolderMap.norm_lowerHalf_le hα f).trans
  apply max_le
  · linarith [HolderMap.value_norm_le f, norm_nonneg f]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [HolderMap.value_norm_le f, norm_nonneg f]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowerHalfLinear (hα : 0 ≤ α) : HolderMap X F α →ₗ[ℝ] HolderMap X F (α / 2) where
  toFun := HolderMap.lowerHalf hα
  map_add' _ _ := HolderMap.value_injective rfl
  map_smul' _ _ := HolderMap.value_injective rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def lowerHalfCLM (hα : 0 ≤ α) : HolderMap X F α →L[ℝ] HolderMap X F (α / 2) :=
  (HolderMap.lowerHalfLinear hα).mkContinuous 2 (HolderMap.norm_lowerHalf_le_twice hα)

end HolderMap
end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1313

noncomputable section WrapFile1314
open Set Filter Metric
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder.HolderMap

variable {X F : Type*} [MetricSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cauchySeq_lowerHalf (hα : 0 ≤ α) (f : ℕ → HolderMap X F α)
    {M : ℝ} (_ : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M)
    (hv : CauchySeq (fun n ↦ HolderMap.value (f n))) :
    CauchySeq (fun n ↦ HolderMap.lowerHalf hα (f n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hc : Continuous (fun t : ℝ ↦ max t (Real.sqrt (2 * t * (2 * M)))) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ max t (Real.sqrt (2 * t * (2 * M)))) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  have hs : ∀ᶠ t : ℝ in 𝓝 0, max t (Real.sqrt (2 * t * (2 * M))) < ε := by
    exact ht.eventually (Iio_mem_nhds hε)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv δ hδ
  refine ⟨N, ?_⟩
  intro m hm n hn
  let g := f m - f n
  have hg : ‖g‖ ≤ 2 * M := (r_norm_sub_le _ _).trans (by linarith [hf m, hf n])
  have hvg : ‖HolderMap.value g‖ < δ := by
    change ‖HolderMap.value (f m) - HolderMap.value (f n)‖ < δ
    simpa only [dist_eq_norm] using hN m hm n hn
  have hnear : ‖HolderMap.value g‖ ∈ ball (0 : ℝ) δ := by
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_norm] using hvg
  have hbound : ‖HolderMap.lowerHalf hα g‖ ≤ max ‖HolderMap.value g‖ (Real.sqrt (2 * ‖HolderMap.value g‖ * (2 * M))) := by
    apply (HolderMap.norm_lowerHalf_le hα g).trans
    apply max_le_max le_rfl
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg (by positivity))
  have heq : HolderMap.lowerHalf hα g = HolderMap.lowerHalf hα (f m) - HolderMap.lowerHalf hα (f n) :=
    (HolderMap.lowerHalfCLM hα).map_sub (f m) (f n)
  rw [dist_eq_norm, ← heq]
  exact hbound.trans_lt (hsmall hnear)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lowerHalf_limit [CompleteSpace F]
    (hα : 0 ≤ α) (f : ℕ → HolderMap X F α) {M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ n, ‖f n‖ ≤ M) (v : X →ᵇ F)
    (hv : Tendsto (fun n ↦ HolderMap.value (f n)) atTop (𝓝 v)) :
    ∃ g : HolderMap X F (α / 2),
      Tendsto (fun n ↦ HolderMap.lowerHalf hα (f n)) atTop (𝓝 g) ∧ HolderMap.value g = v := by
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete
    (HolderMap.cauchySeq_lowerHalf hα f hM hf hv.cauchySeq)
  refine ⟨g, hg, ?_⟩
  have hval := ((HolderMap.valueCLM (X := X) (F := F) (α := α / 2)).continuous.tendsto g).comp hg
  exact tendsto_nhds_unique hval hv

end OAI.Analysis.Normed.Function.Holder.HolderMap
end
end WrapFile1314

noncomputable section WrapFile1357
noncomputable section
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {X Y F : Type*} [MetricSpace X] [MetricSpace Y]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_holder_lipschitz_pullback (hα : 0 ≤ α)
    (f : HolderMap Y F α) (g : X → Y) (hg : Continuous g)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, dist (g x) (g y) ≤ L*dist x y) :
    ∃ P : HolderMap X F α,
      (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x)) ∧
      ‖P‖ ≤ max 1 (L^α)*‖f‖ := by
  let b : X →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.value f (g x)) ((OAI.Analysis.Normed.Function.Holder.HolderMap.value f).continuous.comp hg)
    ‖f‖ (fun x => OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le f (g x))
  have hh (x y : X) : ‖b x-b y‖ ≤ (L^α*‖f‖)*dist x y^α := by
    calc
      _ ≤ ‖f‖*dist (g x) (g y)^α := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le f (g x) (g y)
      _ ≤ ‖f‖*(L*dist x y)^α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hLip x y) hα) (norm_nonneg f)
      _ = _ := by rw [Real.mul_rpow hL dist_nonneg]; ring
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl, ?_⟩
  apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα b (by positivity) hh).trans
  have hbn : ‖b‖ ≤ ‖f‖ := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (norm_nonneg f) _
  exact (max_le_max hbn le_rfl).trans_eq
    (by rw [max_mul_of_nonneg _ _ (norm_nonneg f), one_mul])

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1357

noncomputable section WrapFile1358
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fixed_holder_on_compact_convex {S : Set E}
    (hS : IsCompact S) (hSc : Convex ℝ S)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x-y‖ ≤ 1)
    (f : E → F) (hf : ContDiff ℝ 1 f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ P : HolderMap S F α, ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value P x = f x := by
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  let M := max 0 (max M₀ M₁)
  have hM : 0 ≤ M := le_max_left _ _
  have h₀ : M₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₁ : M₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  let b : S →ᵇ F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => f x) (hf.continuous.comp continuous_subtype_val) M
    (fun x => (hM₀ x x.property).trans h₀)
  have hh (x y : S) : ‖b x-b y‖ ≤ M*dist x y^α := by
    have hl : ‖f x-f y‖ ≤ M*‖(x:E)-(y:E)‖ :=
      hSc.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hf.differentiable one_ne_zero z)
        (fun z hz => (hM₁ z hz).trans h₁) y.property x.property
    have hp : ‖(x:E)-(y:E)‖ ≤ ‖(x:E)-(y:E)‖^α :=
      Real.self_le_rpow_of_le_one (norm_nonneg _) (hdiam x x.property y y.property) hα1
    exact hl.trans (by simpa only [Subtype.dist_eq, dist_eq_norm] using
      mul_le_mul_of_nonneg_left hp hM)
  exact ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα b hh, fun _ => rfl⟩

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1358

noncomputable section WrapFile0726
namespace OAI.Analysis.PDE.Concentration

open Set Filter
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def radialHelmholtz (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv f) r + deriv f r / r - f r / 100

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialHelmholtz_maximum {f : ℝ → ℝ} {a b : ℝ} (_ : a < b)
    (hct : ContinuousOn f (Icc a b)) (hf : ContDiffOn ℝ 2 f (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, 0 ≤ radialHelmholtz f r) (ha : f a ≤ 0) (hb : f b ≤ 0) :
    ∀ r ∈ Icc a b, f r ≤ 0 := by
  intro r hr
  obtain ⟨z, hz, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨r, hr⟩ hct
  by_cases hzi : z ∈ Ioo a b
  · have hlocal : IsLocalMax f z := hmax.isLocalMax
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hzi) Ioo_subset_Icc_self)
    obtain ⟨F, V, hF, hV, hzV, _, hEq⟩ :=
      exists_global_contDiff_two_eq_near isOpen_Ioo hf hzi
    have he : F =ᶠ[nhds z] f := eventuallyEq_of_mem (hV.mem_nhds hzV) hEq
    have hlocalF : IsLocalMax F z := by
      filter_upwards [he, hlocal] with y hy hfy
      rw [hy, he.self_of_nhds]
      exact hfy
    have hdd : deriv (deriv f) z ≤ 0 := by
      rw [← he.deriv.deriv_eq]
      exact OAI.Analysis.PDE.Dirichlet.second_deriv_nonpos_of_localMax hF hlocalF
    have hfirst : deriv f z = 0 := hlocal.deriv_eq_zero
    have hh := hL z hzi
    dsimp [radialHelmholtz] at hh
    rw [hfirst, zero_div, add_zero] at hh
    exact (hmax hr).trans (by linarith)
  · have hze : z = a ∨ z = b := by
      rcases hz with ⟨hza, hzb⟩
      simp only [mem_Ioo, not_and_or, not_lt] at hzi
      rcases hzi with h | h
      · exact Or.inl (le_antisymm h hza)
      · exact Or.inr (le_antisymm hzb h)
    exact (hmax hr).trans (hze.elim (fun h => h ▸ ha) (fun h => h ▸ hb))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialHelmholtz_sub {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U) {r : ℝ} (hr : r ∈ U) :
    radialHelmholtz (fun x => f x - g x) r = radialHelmholtz f r - radialHelmholtz g r := by
  have hfd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have hgd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ g x :=
    ((hg x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : deriv (fun x => f x - g x) =ᶠ[nhds r] (fun x => deriv f x - deriv g x) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact deriv_fun_sub (hfd x hx) (hgd x hx)
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hdg : ContDiffOn ℝ 1 (deriv g) U := hg.deriv_of_isOpen hU (by norm_num)
  have hdfd : DifferentiableAt ℝ (deriv f) r :=
    ((hdf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  have hdgd : DifferentiableAt ℝ (deriv g) r :=
    ((hdg r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  dsimp [radialHelmholtz]
  rw [he.deriv_eq, he.self_of_nhds, deriv_fun_sub hdfd hdgd]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialHelmholtz_const_mul {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) (c : ℝ) {r : ℝ} (hr : r ∈ U) :
    radialHelmholtz (fun x => c * f x) r = c * radialHelmholtz f r := by
  have hfd (x : ℝ) (hx : x ∈ U) : DifferentiableAt ℝ f x :=
    ((hf x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have he : deriv (fun x => c * f x) =ᶠ[nhds r] (fun x => c * deriv f x) := by
    filter_upwards [hU.mem_nhds hr] with x hx
    exact deriv_const_mul c (hfd x hx)
  have hdf : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hdfd : DifferentiableAt ℝ (deriv f) r :=
    ((hdf r hr).contDiffAt (hU.mem_nhds hr)).differentiableAt (by norm_num)
  dsimp [radialHelmholtz]
  rw [he.deriv_eq, he.self_of_nhds, deriv_const_mul c hdfd]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialHelmholtz_comparison {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfct : ContinuousOn f (Icc a b)) (hgct : ContinuousOn g (Icc a b))
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) (hg : ContDiffOn ℝ 2 g (Ioo a b))
    (hL : ∀ r ∈ Ioo a b, radialHelmholtz g r ≤ radialHelmholtz f r)
    (ha : f a ≤ g a) (hb : f b ≤ g b) : ∀ r ∈ Icc a b, f r ≤ g r := by
  have hh := radialHelmholtz_maximum hab (hfct.sub hgct) (hf.sub hg)
    (fun r hr => by
      change 0 ≤ radialHelmholtz (fun x => f x - g x) r
      rw [radialHelmholtz_sub isOpen_Ioo hf hg hr]
      exact sub_nonneg.mpr (hL r hr))
    (sub_nonpos.mpr ha) (sub_nonpos.mpr hb)
  intro r hr
  exact sub_nonpos.mp (hh r hr)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialHelmholtz_logarithmic_lower {H : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha3 : a < 3) (hct : ContinuousOn H (Icc a 3))
    (hH : ContDiffOn ℝ 2 H (Ioo a 3))
    (hL : ∀ r ∈ Ioo a 3, radialHelmholtz H r ≤ 0)
    (hHa : 0 ≤ H a) (hH3 : 0 ≤ H 3) :
    ∀ r ∈ Icc a 3,
      H a / cylinderRadialBarrier a * cylinderRadialBarrier r ≤ H r := by
  let c := H a / cylinderRadialBarrier a
  have hRpos := cylinderRadialBarrier_pos ha ha3
  have hc : 0 ≤ c := div_nonneg hHa hRpos.le
  have hsub : Icc a 3 ⊆ Ioi 0 := fun r hr => ha.trans_le hr.1
  have hRc : ContinuousOn cylinderRadialBarrier (Icc a 3) :=
    contDiffOn_cylinderRadialBarrier.continuousOn.mono hsub
  have hRd : ContDiffOn ℝ 2 cylinderRadialBarrier (Ioo a 3) :=
    contDiffOn_cylinderRadialBarrier.mono (Ioo_subset_Icc_self.trans hsub)
  apply radialHelmholtz_comparison ha3 (continuousOn_const.mul hRc) hct
    (contDiffOn_const.mul hRd) hH
  · intro r hr
    change radialHelmholtz H r ≤ radialHelmholtz (fun x => c * cylinderRadialBarrier x) r
    rw [radialHelmholtz_const_mul isOpen_Ioo hRd c hr]
    apply (hL r hr).trans
    apply mul_nonneg hc
    exact sub_nonneg.mpr (cylinderRadialBarrier_subsolution (ha.trans hr.1) hr.2.le)
  · change c * cylinderRadialBarrier a ≤ H a
    dsimp [c]
    rw [div_mul_cancel₀ _ hRpos.ne']
  · change c * cylinderRadialBarrier 3 ≤ H 3
    simpa only [cylinderRadialBarrier_three, mul_zero] using hH3

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem radialHelmholtz_unit_lower {H : ℝ → ℝ} {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hct : ContinuousOn H (Icc a 3))
    (hH : ContDiffOn ℝ 2 H (Ioo a 3))
    (hL : ∀ r ∈ Ioo a 3, radialHelmholtz H r ≤ 0)
    (hHa : 0 ≤ H a) (hH3 : 0 ≤ H 3) :
    H a * (Real.log 3 / (4 * (Real.log 3 - Real.log a))) ≤ H 1 := by
  have ha3 : a < 3 := by linarith
  have hb := radialHelmholtz_logarithmic_lower ha ha3 hct hH hL hHa hH3 1
    ⟨ha1.le, by norm_num⟩
  have hRa := cylinderRadialBarrier_pos ha ha3
  have hR1 := cylinderRadialBarrier_pos (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 3)
  have hlog : 0 < Real.log 3 - Real.log a := sub_pos.mpr (Real.log_lt_log ha ha3)
  have hlow : Real.log 3 / 2 ≤ cylinderRadialBarrier 1 := by
    simpa using (cylinderRadialBarrier_bounds (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ≤ 3)).1
  have hupper := (cylinderRadialBarrier_bounds ha ha3.le).2
  apply le_trans _ hb
  calc
    _ = H a * ((Real.log 3 / 2) / (2 * (Real.log 3 - Real.log a))) := by
      field_simp
      ; ring
    _ ≤ H a * (cylinderRadialBarrier 1 / cylinderRadialBarrier a) := by
      apply mul_le_mul_of_nonneg_left _ hHa
      exact div_le_div₀ (by positivity) hlow hRa hupper
    _ = _ := by ring

end OAI.Analysis.PDE.Concentration
end WrapFile0726

noncomputable section WrapFile0727
namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped Topology ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev CylinderSpace := EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderAxis (i : Fin 3) : CylinderSpace :=
  EuclideanSpace.basisFun (Fin 3) ℝ i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderRadial (θ : ℝ) : CylinderSpace :=
  Real.cos θ • cylinderAxis 1 + Real.sin θ • cylinderAxis 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderAngular (θ : ℝ) : CylinderSpace :=
  -Real.sin θ • cylinderAxis 1 + Real.cos θ • cylinderAxis 2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderPoint (t r θ : ℝ) : CylinderSpace :=
  t • cylinderAxis 0 + r • cylinderRadial θ

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderRadial (θ : ℝ) :
    HasDerivAt cylinderRadial (cylinderAngular θ) θ := by
  exact ((Real.hasDerivAt_cos θ).smul_const _).add ((Real.hasDerivAt_sin θ).smul_const _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderAngular (θ : ℝ) :
    HasDerivAt cylinderAngular (-cylinderRadial θ) θ := by
  convert (((Real.hasDerivAt_sin θ).neg).smul_const (cylinderAxis 1)).add
    ((Real.hasDerivAt_cos θ).smul_const (cylinderAxis 2)) using 1
  · rfl
  · simp [cylinderRadial, neg_smul, add_comm]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderPoint_time (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint s r θ) (cylinderAxis 0) t := by
  simpa [cylinderPoint] using ((hasDerivAt_id t).smul_const (cylinderAxis 0)).add_const (r • cylinderRadial θ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderPoint_radius (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint t s θ) (cylinderRadial θ) r := by
  simpa [cylinderPoint] using ((hasDerivAt_id r).smul_const (cylinderRadial θ)).const_add (t • cylinderAxis 0)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasDerivAt_cylinderPoint_angle (t r θ : ℝ) :
    HasDerivAt (fun s => cylinderPoint t r s) (r • cylinderAngular θ) θ := by
  exact ((hasDerivAt_cylinderRadial θ).const_smul r).const_add _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderPoint_add_two_pi (t r θ : ℝ) :
    cylinderPoint t r (θ + 2 * Real.pi) = cylinderPoint t r θ := by
  simp [cylinderPoint, cylinderRadial]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAngular_add_two_pi (θ : ℝ) :
    cylinderAngular (θ + 2 * Real.pi) = cylinderAngular θ := by
  simp [cylinderAngular]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinderPoint :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ => cylinderPoint p.1 p.2.1 p.2.2) := by
  exact (contDiff_fst.smul contDiff_const).add
    ((contDiff_fst.comp contDiff_snd).smul
      ((((Real.contDiff_cos.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const).add
        ((Real.contDiff_sin.comp (contDiff_snd.comp contDiff_snd)).smul contDiff_const))))

section Curve
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_deriv_along_curve {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {γ v : ℝ → E} (hγ : ∀ s, HasDerivAt γ (v s) s) {s : ℝ} {a : E}
    (hv : HasDerivAt v a s) :
    deriv (deriv (fun s => f (γ s))) s =
      (fderiv ℝ (fderiv ℝ f) (γ s) (v s)) (v s) + fderiv ℝ f (γ s) a := by
  have he : deriv (fun s => f (γ s)) = fun s => fderiv ℝ f (γ s) (v s) := by
    funext t
    exact (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt t (hγ t)).deriv
  rw [he]
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact (((hdf.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt s
    (hγ s)).clm_apply hv).deriv

end Curve

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r =
      (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderRadial θ)) (cylinderRadial θ) := by
  simpa using second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_radius t s θ)
    (hasDerivAt_const r (cylinderRadial θ))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint s r θ))) t =
      (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderAxis 0)) (cylinderAxis 0) := by
  simpa using second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_time s r θ)
    (hasDerivAt_const t (cylinderAxis 0))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (deriv (fun s => f (cylinderPoint t r s))) θ =
      r ^ 2 * ((fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ) (cylinderAngular θ)) (cylinderAngular θ)) -
        r * fderiv ℝ f (cylinderPoint t r θ) (cylinderRadial θ) := by
  rw [second_deriv_along_curve hf (fun s => hasDerivAt_cylinderPoint_angle t r s)
    ((hasDerivAt_cylinderAngular θ).const_smul r)]
  simp only [map_smul, map_neg, smul_apply, smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) :
    deriv (fun s => f (cylinderPoint t s θ)) r =
      fderiv ℝ f (cylinderPoint t r θ) (cylinderRadial θ) := by
  exact (((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp_hasDerivAt r
    (hasDerivAt_cylinderPoint_radius t r θ)).deriv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_hessian_rotation (B : CylinderSpace →L[ℝ] CylinderSpace →L[ℝ] ℝ) (θ : ℝ) :
    B (cylinderRadial θ) (cylinderRadial θ) + B (cylinderAngular θ) (cylinderAngular θ) =
      B (cylinderAxis 1) (cylinderAxis 1) + B (cylinderAxis 2) (cylinderAxis 2) := by
  simp only [cylinderRadial, cylinderAngular, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
      (B (cylinderAxis 1) (cylinderAxis 1) + B (cylinderAxis 2) (cylinderAxis 2)) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_laplacian_identity {f : CylinderSpace → ℝ} (hf : ContDiff ℝ 2 f)
    (t r θ : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
      deriv (fun s => f (cylinderPoint t s θ)) r / r +
      deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
      deriv (deriv (fun s => f (cylinderPoint s r θ))) t = Δ f (cylinderPoint t r θ) := by
  rw [cylinder_second_radius hf, cylinder_first_radius hf, cylinder_second_angle hf,
    cylinder_second_time hf]
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Fin.sum_univ_three]
  have he := cylinder_hessian_rotation (fderiv ℝ (fderiv ℝ f) (cylinderPoint t r θ)) θ
  dsimp [cylinderAxis] at he ⊢
  field_simp
  nlinarith [congrArg (fun x : ℝ => x * r ^ 2) he]

end OAI.Analysis.PDE.Concentration
end WrapFile0727

noncomputable section WrapFile0730
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set Laplacian InnerProductSpace
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
noncomputable def cylinderAngularAverage (f : CylinderSpace → ℝ) (t r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), f (cylinderPoint t r θ)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinderAngularAverage {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => cylinderAngularAverage f p.1 p.2) := by
  apply contDiff_intervalAverage (f := fun p : (ℝ × ℝ) × ℝ => f (cylinderPoint p.1.1 p.1.2 p.2))
    (a := 0) (b := 2 * Real.pi) _ (by positivity)
  have harg : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  have h1 := contDiff_cylinderPoint.comp harg
  have h2 := hf.comp h1
  exact h2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinder_radius_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylinderPoint t p.1 p.2)) := by
  have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (t, p.1, p.2)) :=
    (contDiff_const (c := t)).prodMk contDiff_id
  have h1 := contDiff_cylinderPoint.comp harg
  have h2 := hf.comp h1
  exact h2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_cylinder_time_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => f (cylinderPoint p.1 r p.2)) := by
  have harg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, r, p.2)) :=
    contDiff_fst.prodMk ((contDiff_const (c := r)).prodMk contDiff_snd)
  have h1 := contDiff_cylinderPoint.comp harg
  have h2 := hf.comp h1
  exact h2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_integral_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t r s))) θ) = 0 := by
  let g : ℝ → ℝ := fun θ => f (cylinderPoint t r θ)
  have harg : ContDiff ℝ ∞ (fun θ : ℝ => (r, θ)) := (contDiff_const (c := r)).prodMk contDiff_id
  have hg0 := (contDiff_cylinder_radius_angle hf t).comp harg
  have hg : ContDiff ℝ ∞ g := hg0
  have hgd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hgdd : Continuous (deriv (deriv g)) := (contDiff_infty_iff_deriv.mp hgd).2.continuous
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv g) θ) = 0
  rw [intervalIntegral.integral_deriv_eq_sub
    (fun _ _ => hgd.differentiable (by simp) _) (hgdd.intervalIntegrable _ _)]
  have hd (θ : ℝ) : deriv g θ = fderiv ℝ f (cylinderPoint t r θ) (r • cylinderAngular θ) :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      (hasDerivAt_cylinderPoint_angle t r θ)).deriv
  rw [hd, hd]
  have he := cylinderPoint_add_two_pi t r 0
  have ha := cylinderAngular_add_two_pi 0
  simp only [zero_add] at he ha
  rw [he, ha, sub_self]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAngularAverage_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (fun s => cylinderAngularAverage f t s) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => f (cylinderPoint t s θ)) r :=
  deriv_intervalAverage (contDiff_cylinder_radius_angle hf t) (by positivity) r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAngularAverage_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (deriv (fun s => cylinderAngularAverage f t s)) r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t s θ))) r :=
  second_deriv_intervalAverage (contDiff_cylinder_radius_angle hf t) (by positivity) r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAngularAverage_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : deriv (deriv (fun s => cylinderAngularAverage f s r)) t =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint s r θ))) t :=
  second_deriv_intervalAverage (contDiff_cylinder_time_angle hf r) (by positivity) t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem integral_four_sum {A B C D : ℝ → ℝ} {a b : ℝ}
    (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D) :
    (∫ x in a..b, A x + B x + C x + D x) =
      (∫ x in a..b, A x) + (∫ x in a..b, B x) +
        (∫ x in a..b, C x) + (∫ x in a..b, D x) := by
  have hAB : Continuous (fun x => A x + B x) := hA.add hB
  have hABC : Continuous (fun x => A x + B x + C x) := hAB.add hC
  rw [intervalIntegral.integral_add (hABC.intervalIntegrable a b) (hD.intervalIntegrable a b)]
  rw [intervalIntegral.integral_add (hAB.intervalIntegrable a b) (hC.intervalIntegrable a b)]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable a b) (hB.intervalIntegrable a b)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cylinder_first_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (fun s => f (cylinderPoint t s θ)) r) :=
  continuous_firstPartial_slice (contDiff_cylinder_radius_angle hf t) r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cylinder_second_radius {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (deriv (fun s => f (cylinderPoint t s θ))) r) :=
  continuous_secondPartial_slice (contDiff_cylinder_radius_angle hf t) r

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cylinder_second_time {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (fun θ => deriv (deriv (fun s => f (cylinderPoint s r θ))) t) :=
  continuous_secondPartial_slice (contDiff_cylinder_time_angle hf r) t

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_cylinder_second_angle {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) : Continuous (deriv (deriv (fun θ => f (cylinderPoint t r θ)))) := by
  have harg : ContDiff ℝ ∞ (fun θ : ℝ => (r, θ)) := (contDiff_const (c := r)).prodMk contDiff_id
  have hang0 := (contDiff_cylinder_radius_angle hf t).comp harg
  have hang : ContDiff ℝ ∞ (fun θ => f (cylinderPoint t r θ)) := hang0
  exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hang).2).2.continuous

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem integrated_cylinder_laplacian {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) (hr : r ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint t s θ))) r) +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun s => f (cylinderPoint t s θ)) r) / r +
      (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv (fun s => f (cylinderPoint s r θ))) t) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) := by
  have hrad1 := continuous_cylinder_first_radius hf t r
  have hrad2 := continuous_cylinder_second_radius hf t r
  have htime2 := continuous_cylinder_second_time hf t r
  have hang2 := continuous_cylinder_second_angle hf t r
  have he : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
        deriv (fun s => f (cylinderPoint t s θ)) r / r +
        deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
        deriv (deriv (fun s => f (cylinderPoint s r θ))) t) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) :=
    intervalIntegral.integral_congr (fun θ _ => cylinder_laplacian_identity
      (hf.of_le (by simp)) t r θ hr)
  rw [integral_four_sum hrad2 (hrad1.div_const r) (hang2.div_const (r ^ 2)) htime2,
    intervalIntegral.integral_div, intervalIntegral.integral_div,
    cylinder_integral_second_angle hf, zero_div, add_zero] at he
  exact he

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinderAngularAverage_laplacian {f : CylinderSpace → ℝ} (hf : ContDiff ℝ ∞ f)
    (t r : ℝ) (hr : r ≠ 0) :
    deriv (deriv (fun s => cylinderAngularAverage f t s)) r +
      deriv (fun s => cylinderAngularAverage f t s) r / r +
      deriv (deriv (fun s => cylinderAngularAverage f s r)) t =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Δ f (cylinderPoint t r θ) := by
  rw [cylinderAngularAverage_second_radius hf, cylinderAngularAverage_first_radius hf,
    cylinderAngularAverage_second_time hf]
  exact integrated_cylinder_laplacian hf t r hr

end OAI.Analysis.PDE.Concentration
end WrapFile0730

noncomputable section WrapFile0748
namespace OAI.Analysis.PDE.Concentration

open MeasureTheory Set
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_radial_trace_integral_constant : ∃ c : ℝ, 0 < c ∧
    ∀ H : ℝ → ℝ, ContinuousOn H (Icc 1 3) → ContDiffOn ℝ 2 H (Ioo 1 3) →
      (∀ r ∈ Ioo 1 3, radialHelmholtz H r ≤ 0) → 0 ≤ H 1 → 0 ≤ H 3 →
      c * H 1 ≤ ∫ r in (1 : ℝ)..2, H r := by
  have hRct : ContinuousOn cylinderRadialBarrier (Icc 1 2) :=
    contDiffOn_cylinderRadialBarrier.continuousOn.mono (fun r hr => by
      change 0 < r
      linarith [hr.1])
  obtain ⟨z, hz, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨1, by constructor <;> norm_num⟩ hRct
  have hRz : 0 < cylinderRadialBarrier z := cylinderRadialBarrier_pos (by linarith [hz.1])
    (by linarith [hz.2])
  have hR1 : 0 < cylinderRadialBarrier 1 := cylinderRadialBarrier_pos (by norm_num) (by norm_num)
  refine ⟨cylinderRadialBarrier z / cylinderRadialBarrier 1, div_pos hRz hR1, ?_⟩
  intro H hct hH hL h1 h3
  have hbound := radialHelmholtz_logarithmic_lower (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 3) hct hH hL h1 h3
  have hle (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) :
      cylinderRadialBarrier z / cylinderRadialBarrier 1 * H 1 ≤ H r := by
    calc
      _ = H 1 / cylinderRadialBarrier 1 * cylinderRadialBarrier z := by ring
      _ ≤ H 1 / cylinderRadialBarrier 1 * cylinderRadialBarrier r :=
        mul_le_mul_of_nonneg_left (hmin hr) (div_nonneg h1 hR1.le)
      _ ≤ H r := hbound r ⟨hr.1, by linarith [hr.2]⟩
  have hi : IntervalIntegrable H volume 1 2 :=
    (hct.mono (by intro r hr; exact ⟨hr.1, by linarith [hr.2]⟩)).intervalIntegrable_of_Icc (by norm_num)
  have hh := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1 : ℝ) ≤ 2)
    intervalIntegrable_const hi hle
  simpa only [intervalIntegral.integral_const, sub_self, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num,
    one_smul] using hh

end OAI.Analysis.PDE.Concentration
end WrapFile0748

noncomputable section WrapFile0728
namespace OAI.Analysis.PDE.Concentration

open Set Filter Laplacian InnerProductSpace
open scoped ContDiff Topology

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem cylinder_laplacian_identity_on {f : CylinderSpace → ℝ} {U : Set CylinderSpace}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (t r θ : ℝ) (hr : r ≠ 0)
    (hp : cylinderPoint t r θ ∈ U) :
    deriv (deriv (fun s => f (cylinderPoint t s θ))) r +
      deriv (fun s => f (cylinderPoint t s θ)) r / r +
      deriv (deriv (fun s => f (cylinderPoint t r s))) θ / r ^ 2 +
      deriv (deriv (fun s => f (cylinderPoint s r θ))) t = Δ f (cylinderPoint t r θ) := by
  obtain ⟨F, V, hF, hV, hpV, _, hEq⟩ := exists_global_contDiff_two_eq_near hU hf hp
  have he : F =ᶠ[nhds (cylinderPoint t r θ)] f := eventuallyEq_of_mem (hV.mem_nhds hpV) hEq
  have her := he.comp_tendsto (hasDerivAt_cylinderPoint_radius t r θ).continuousAt
  have hea := he.comp_tendsto (hasDerivAt_cylinderPoint_angle t r θ).continuousAt
  have het := he.comp_tendsto (hasDerivAt_cylinderPoint_time t r θ).continuousAt
  simp only [Function.comp_def] at her hea het
  have h := cylinder_laplacian_identity hF t r θ hr
  rw [her.deriv.deriv_eq, her.deriv_eq, hea.deriv.deriv_eq, het.deriv.deriv_eq,
    (laplacian_congr_nhds he).self_of_nhds] at h
  exact h

end OAI.Analysis.PDE.Concentration
end WrapFile0728

noncomputable section WrapFile1862
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bounded_below_of_equiv_norm {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] G) (L : E ≃L[ℝ] F) (h : ∀ x, ‖L x‖ = ‖A x‖) :
    ∃ C > 0, ∀ x, ‖x‖ ≤ C * ‖A x‖ := by
  refine ⟨1+‖L.symm.toContinuousLinearMap‖,by positivity,?_⟩
  intro x
  have hx := L.symm.toContinuousLinearMap.le_opNorm (L x)
  change ‖L.symm (L x)‖ ≤ _ at hx
  rw [L.symm_apply_apply,h] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1862
