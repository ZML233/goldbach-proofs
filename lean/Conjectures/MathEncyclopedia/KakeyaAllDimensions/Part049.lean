import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part033
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part035
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part036
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part037

noncomputable section WrapFile1022
open scoped Topology InnerProductSpace Matrix

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def covectorNormal {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm g

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem covectorNormal_unit {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ} (hg : g ≠ 0) :
    ‖covectorNormal g‖ = 1 := by
  simp only [covectorNormal, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    LinearIsometryEquiv.norm_map]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem covectorNormal_form {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ} (hg : g ≠ 0) :
    g = ‖g‖ • innerSL ℝ (covectorNormal g) := by
  ext w
  simp only [covectorNormal, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  exact InnerProductSpace.toDual_symm_apply.symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def adaptedTangent {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  ‖g‖⁻¹ • realTangentProjection (covectorNormal g)
    ((InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm (H.flip e))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def adaptedRotation {n : ℕ} (g : CoordinateSpace n 4 →L[ℝ] ℝ)
    (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  rigidMotionMatrix (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g))
    (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (adaptedTangent g H e))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedTangent_tangent {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) : ⟪covectorNormal g, adaptedTangent g H e⟫_ℝ = 0 := by
  simp only [adaptedTangent, real_inner_smul_right,
    realTangentProjection_tangent (covectorNormal_unit hg), mul_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedRotation_spec {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) :
    (adaptedRotation g H e)ᴴ = -adaptedRotation g H e ∧
      realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g) =
        adaptedTangent g H e := by
  have ht : (quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g))
      (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (adaptedTangent g H e))).re = 0 := by
    rw [quaternionPairing_gradient_re, adaptedTangent_tangent hg]
  have hu : quaternionPairing (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g))
      (OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (covectorNormal g)) = 1 := by
    rw [quaternionPairing_gradient_self, covectorNormal_unit hg]
    simp
  refine ⟨rigidMotionMatrix_skew _ _ ht, ?_⟩
  have hh : OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots
      (realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g)) =
      OAI.Analysis.Calculus.Quaternion.gradientMap OAI.Analysis.Calculus.Quaternion.fourSlots (adaptedTangent g H e) := by
    rw [gradientMap_realMatrixAction]
    exact rigidMotionMatrix_normal _ _ hu ht
  have heq := OAI.Analysis.Calculus.Quaternion.gradientMap_fourSlots_injective hh
  ext i
  exact congrFun heq i

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem adaptedRotation_jet {n : ℕ} {g : CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : g ≠ 0) (H : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ)
    (e : CoordinateSpace n 4) :
    g (realMatrixAction (realRepresentation (adaptedRotation g H e)) (covectorNormal g)) = 0 ∧
    ∀ w, g w = 0 → g (realMatrixAction (realRepresentation (adaptedRotation g H e)) w) + H w e = 0 := by
  obtain ⟨hskew, hact⟩ := adaptedRotation_spec hg H e
  have hgval (w) : g w = ‖g‖ * ⟪covectorNormal g, w⟫_ℝ := by
    conv_lhs => rw [covectorNormal_form hg]
    rfl
  constructor
  · rw [hact, hgval, adaptedTangent_tangent hg, mul_zero]
  intro w hw
  have hwν : ⟪covectorNormal g, w⟫_ℝ = 0 := by
    exact (mul_eq_zero.mp ((hgval w).symm.trans hw)).resolve_left (norm_ne_zero_iff.mpr hg)
  have hvw : ⟪adaptedTangent g H e, w⟫_ℝ = ‖g‖⁻¹ * H w e := by
    simp only [adaptedTangent, realTangentProjection, real_inner_smul_left,
      inner_sub_left, hwν, mul_zero, sub_zero, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.flip_apply]
  rw [hgval, realMatrixAction_skew (realRepresentation_skew hskew), hact, hvw]
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_mul]
  ring

section Continuity
variable {X : Type*} [TopologicalSpace X] {x : X} {n : ℕ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousAt_covectorNormal {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    (hg : ContinuousAt g x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ covectorNormal (g y)) x := by
  exact (hg.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    ((InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm.continuous.continuousAt.comp hg)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousAt_adaptedTangent {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    {H : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ}
    {e : X → CoordinateSpace n 4} (hg : ContinuousAt g x) (hH : ContinuousAt H x)
    (he : ContinuousAt e x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ adaptedTangent (g y) (H y) (e y)) x := by
  have hν := continuousAt_covectorNormal hg hne
  have hf : ContinuousAt (fun y ↦ (H y).flip (e y)) x :=
    ((ContinuousLinearMap.flipₗᵢ ℝ (CoordinateSpace n 4) (CoordinateSpace n 4) ℝ).continuous.continuousAt.comp hH).clm_apply he
  have hz := (InnerProductSpace.toDual ℝ (CoordinateSpace n 4)).symm.continuous.continuousAt.comp hf
  exact (hg.norm.inv₀ (norm_ne_zero_iff.mpr hne)).smul
    (hz.sub ((hν.inner (𝕜 := ℝ) hz).smul hν))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousAt_rigidMotionMatrix {ν v : X → Fin n → Q}
    (hν : ContinuousAt ν x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y ↦ rigidMotionMatrix (ν y) (v y)) x := by
  have hp : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ quaternionPairing p.1 p.2) :=
    continuous_quaternionPairing continuous_fst continuous_snd
  have hc : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ rigidMotionMatrix p.1 p.2) := by
    have hνi (i : Fin n) : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ p.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hvi (i : Fin n) : Continuous (fun p : (Fin n → Q) × (Fin n → Q) ↦ p.2 i) :=
      (continuous_apply i).comp continuous_snd
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (((hvi i).mul (hνi j).star).sub ((hνi i).mul (hvi j).star)).sub
      (((hνi i).mul hp).mul (hνi j).star)
  exact hc.continuousAt.comp (f := fun y ↦ (ν y, v y)) (hν.prodMk hv)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuousAt_adaptedRotation {g : X → CoordinateSpace n 4 →L[ℝ] ℝ}
    {H : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 →L[ℝ] ℝ}
    {e : X → CoordinateSpace n 4} (hg : ContinuousAt g x) (hH : ContinuousAt H x)
    (he : ContinuousAt e x) (hne : g x ≠ 0) :
    ContinuousAt (fun y ↦ adaptedRotation (g y) (H y) (e y)) x := by
  apply continuousAt_rigidMotionMatrix
  · exact (gradientCoordinateCLM OAI.Analysis.Calculus.Quaternion.fourSlots).continuous.continuousAt.comp
      (continuousAt_covectorNormal hg hne)
  · exact (gradientCoordinateCLM OAI.Analysis.Calculus.Quaternion.fourSlots).continuous.continuousAt.comp
      (continuousAt_adaptedTangent hg hH he hne)

end Continuity

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_boundaryRotation {P : Type*} [TopologicalSpace P] {n : ℕ}
    {r : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    {z e : P → CoordinateSpace n 4} (hz : Continuous z) (he : Continuous e)
    (hreg : ∀ p, fderiv ℝ r (z p) ≠ 0) :
    Continuous (fun p ↦ adaptedRotation (fderiv ℝ r (z p))
      (fderiv ℝ (fderiv ℝ r) (z p)) (e p)) := by
  have hD : ContDiff ℝ 1 (fderiv ℝ r) := hr.fderiv_right (by norm_num)
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ r)) :=
    (hD.fderiv_right (m := 0) (by norm_num)).continuous
  rw [continuous_iff_continuousAt]
  intro p
  exact continuousAt_adaptedRotation (hD.continuous.comp hz).continuousAt
    (hD2.comp hz).continuousAt he.continuousAt (hreg p)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1022

noncomputable section WrapFile1023
open Set Filter
open scoped Topology Matrix Matrix.Norms.Elementwise

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_realMatrixAction {n : ℕ} :
    Continuous (realMatrixAction (ι := Fin n × Fin 4)) :=
  (Matrix.toEuclideanCLM (n := Fin n × Fin 4) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_realRepresentation {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → Matrix (Fin n) (Fin n) Q} (hA : Continuous A) :
    Continuous (fun x ↦ realRepresentation (A x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  apply Quaternion.continuous_re.comp
  exact (continuous_const.mul ((continuous_apply j.1).comp
    ((continuous_apply i.1).comp hA))).mul continuous_const

section Family
variable {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_affineDerivative_family {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    {e z : X → E} {A : X → E →L[ℝ] E}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ affineDerivative f (e x) (A x) (z x)) := by
  have hD : Continuous (fderiv ℝ f) :=
    (hf.fderiv_right (m := 0) (by norm_num)).continuous
  exact (hD.comp hz).clm_apply (he.add (hA.clm_apply hz))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_hessian_affineDerivative_family {f : E → ℝ} (hf : ContDiff ℝ 3 f)
    {e z v w : X → E} {A : X → E →L[ℝ] E}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z)
    (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x ↦ fderiv ℝ (fderiv ℝ (affineDerivative f (e x) (A x)))
      (z x) (v x) (w x)) := by
  have hD2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (by norm_num)
  have hD3 : Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) :=
    (hD2.fderiv_right (m := 0) (by norm_num)).continuous
  simp_rw [hessian_affineDerivative hf]
  exact (((hD3.comp hz).clm_apply hv).clm_apply hw).clm_apply (he.add (hA.clm_apply hz)) |>.add
    (((hD2.continuous.comp hz).clm_apply hv).clm_apply (hA.clm_apply hw)) |>.add
    (((hD2.continuous.comp hz).clm_apply hw).clm_apply (hA.clm_apply hv))

end Family

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_quaternionHessian_affineDerivative_family
    {X : Type*} [TopologicalSpace X] {n : ℕ}
    {f : CoordinateSpace n 4 → ℝ} (hf : ContDiff ℝ 3 f)
    {e z : X → CoordinateSpace n 4}
    {A : X → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative f (e x) (A x)) (z x)) := by
  apply (hessianMatrixCLM OAI.Analysis.Calculus.Quaternion.fourSlots).continuous.comp
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_hessian_affineDerivative_family hf he hA hz continuous_const continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem continuous_realHessian_affineDerivative_family
    {X : Type*} [TopologicalSpace X] {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f)
    {e z : X → CoordinateSpace n s}
    {A : X → CoordinateSpace n s →L[ℝ] CoordinateSpace n s}
    (he : Continuous e) (hA : Continuous A) (hz : Continuous z) :
    Continuous (fun x ↦ realHessian (affineDerivative f (e x) (A x)) (z x)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_hessian_affineDerivative_family hf he hA hz continuous_const continuous_const

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_family_affine_hessian_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {n s : ℕ}
    {f : CoordinateSpace n s → ℝ} (hf : ContDiff ℝ 3 f)
    {e : P → CoordinateSpace n s} {A : P → CoordinateSpace n s →L[ℝ] CoordinateSpace n s}
    (he : Continuous e) (hA : Continuous A)
    {S : Set (CoordinateSpace n s)} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ p x, x ∈ S →
      ‖fderiv ℝ (fderiv ℝ (affineDerivative f (e p) (A p))) x‖ ≤ C := by
  have hc : Continuous (fun z : CoordinateSpace n s × P ↦
      ‖realHessian (affineDerivative f (e z.2) (A z.2)) z.1‖) :=
    (continuous_realHessian_affineDerivative_family hf (he.comp continuous_snd)
      (hA.comp continuous_snd) continuous_fst).norm
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set P))).bddAbove_image hc.continuousOn
  let B := max D 0 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨(Fintype.card (Fin n × Fin s) : ℝ) ^ 2 * B + 1, by positivity, ?_⟩
  intro p x hx
  have hbound : ‖realHessian (affineDerivative f (e p) (A p)) x‖ ≤ B := by
    have h := hD (mem_image_of_mem _ (show (x, p) ∈ S ×ˢ (univ : Set P) from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [B]; linarith [le_max_left D 0])
  have helem := (Matrix.norm_le_iff hB.le).mp hbound
  have hnorm := hessian_norm_le_of_entry_bound (affineDerivative f (e p) (A p)) x hB.le
    (by simpa only [Real.norm_eq_abs] using helem)
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_family_affine_size_bound
    {P : Type*} [TopologicalSpace P] [CompactSpace P] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {e : P → E} {A : P → E →L[ℝ] E} (he : Continuous e) (hA : Continuous A)
    {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, ∀ G : ℝ, 0 ≤ G →
      (∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ G) → ∀ p x, x ∈ S →
        |affineDerivative u (e p) (A p) x| ≤ G * C := by
  have hc : Continuous (fun z : E × P ↦ ‖e z.2 + A z.2 z.1‖) :=
    ((he.comp continuous_snd).add ((hA.comp continuous_snd).clm_apply continuous_fst)).norm
  obtain ⟨D, hD⟩ := (hS.prod (isCompact_univ : IsCompact (univ : Set P))).bddAbove_image hc.continuousOn
  let C := max D 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro u G hG hgrad p x hx
  have hfield : ‖e p + A p x‖ ≤ C := by
    have h := hD (mem_image_of_mem _ (show (x, p) ∈ S ×ˢ (univ : Set P) from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [C]; linarith [le_max_left D 0])
  calc
    |affineDerivative u (e p) (A p) x| = ‖fderiv ℝ u x (e p + A p x)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖e p + A p x‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ G * C := mul_le_mul (hgrad x hx) hfield (norm_nonneg _) hG

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1023

noncomputable section WrapFile1024
open Set Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_compact_family_rigid_forcing {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {n : ℕ} {B₀ F : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    {e : P → CoordinateSpace n 4} {R : P → Matrix (Fin n) (Fin n) Q}
    (he : Continuous e) (hR : Continuous R) (hskew : ∀ p, (R p)ᴴ = -R p)
    {S : Set (CoordinateSpace n 4)} (hS : IsCompact S) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p u, ContDiff ℝ 3 u → ∀ x ∈ S,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef →
      κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 →
      (fun y ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y)) =ᶠ[𝓝 x] F →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u (e p) (realMatrixAction (realRepresentation (R p)))) x| ≤
        C * OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ realMatrixAction (realRepresentation (R p))
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  let T : Set (CoordinateSpace n 4 × P) := S ×ˢ univ
  have hT : IsCompact T := hS.prod isCompact_univ
  have hD : Continuous (fun z : CoordinateSpace n 4 × P ↦
      ‖OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative B₀ (e z.2) (A z.2)) z.1)‖) :=
    (continuous_complexify_map (continuous_quaternionHessian_affineDerivative_family hB₀
      (he.comp continuous_snd) (hA.comp continuous_snd) continuous_fst)).norm
  obtain ⟨K₀, hK₀⟩ := hT.bddAbove_image hD.continuousOn
  let K := max K₀ 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hDle : ∀ p x, x ∈ S →
      ‖OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative B₀ (e p) (A p)) x)‖ ≤ K := by
    intro p x hx
    have h := hK₀ (mem_image_of_mem _ (show (x, p) ∈ T from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [K]; linarith [le_max_left K₀ 0])
  have hXF : Continuous (fun z : CoordinateSpace n 4 × P ↦
      |affineDerivative F (e z.2) (A z.2) z.1|) :=
    (continuous_affineDerivative_family hF (he.comp continuous_snd)
      (hA.comp continuous_snd) continuous_fst).abs
  obtain ⟨L₀, hL₀⟩ := hT.bddAbove_image hXF.continuousOn
  let L := max L₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hFle : ∀ p x, x ∈ S → |affineDerivative F (e p) (A p) x| ≤ L := by
    intro p x hx
    have h := hL₀ (mem_image_of_mem _ (show (x, p) ∈ T from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [L]; linarith [le_max_left L₀ 0])
  refine ⟨L / κ + K, by positivity, ?_⟩
  intro p u hu x hx hpos htrace heq
  have hXB : ContDiff ℝ 2 (affineDerivative B₀ (e p) (A p)) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  obtain ⟨hp, hm⟩ := complexify_shift_posSemidef _
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hXB.contDiffAt) (hDle p x hx)
  exact mooreLinearization_rigid_forcing hB₀ hu (e p) (R p) (hskew p)
    (hF.differentiable (by norm_num) x) heq hκ hL.le hpos htrace (hFle p x hx) hp
    (by simpa only [neg_one_smul] using hm)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1024

noncomputable section WrapFile1025
open Set Filter Metric
open scoped Topology Matrix ComplexOrder MatrixOrder InnerProductSpace

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryRotation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : Matrix (Fin n) (Fin n) Q :=
  adaptedRotation (fderiv ℝ r x) (fderiv ℝ (fderiv ℝ r) x) e

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryFieldLinear {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
  realMatrixAction (realRepresentation (boundaryRotation r x e))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryFieldTranslation {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : CoordinateSpace n 4 :=
  e - boundaryFieldLinear r x e x

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def boundaryFieldFactor {n : ℕ} (r : CoordinateSpace n 4 → ℝ)
    (x e : CoordinateSpace n 4) : ℝ :=
  fderiv ℝ (fderiv ℝ r) x (covectorNormal (fderiv ℝ r x)) e / ‖fderiv ℝ r x‖

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem boundaryField_first_jet {n : ℕ} {r : CoordinateSpace n 4 → ℝ}
    (hr : ContDiff ℝ 2 r) {x : CoordinateSpace n 4} (hg : fderiv ℝ r x ≠ 0)
    (e : CoordinateSpace n 4) :
    fderiv ℝ (affineDerivative r (boundaryFieldTranslation r x e) (boundaryFieldLinear r x e)) x =
      boundaryFieldFactor r x e • fderiv ℝ r x := by
  let g := fderiv ℝ r x
  let H := fderiv ℝ (fderiv ℝ r) x
  let A := boundaryFieldLinear r x e
  let f := affineDerivative r (boundaryFieldTranslation r x e) A
  have hd (w) : fderiv ℝ f x w = g (A w) + H w e := by
    simpa only [f, A, boundaryFieldTranslation, directionalDerivative, sub_add_cancel] using
      directionalDerivative_affineDerivative hr (boundaryFieldTranslation r x e) A w x
  have hj := adaptedRotation_jet hg H e
  have hker : ∀ w, g w = 0 → fderiv ℝ f x w = 0 := by
    intro w hw
    rw [hd]
    exact hj.2 w hw
  obtain ⟨a, ha⟩ := linear_form_factor_of_kernel (fderiv ℝ f x) g hg hker
  have hv : g (covectorNormal g) = ‖g‖ := by
    have hv' := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l (covectorNormal g))
      (covectorNormal_form (g := g) hg)
    simpa [innerSL_apply_apply, covectorNormal_unit (g := g) hg] using hv'
  have heval := congrArg (fun l : CoordinateSpace n 4 →L[ℝ] ℝ ↦ l (covectorNormal g)) ha
  rw [hd] at heval
  change g (A (covectorNormal g)) + H (covectorNormal g) e = a * g (covectorNormal g) at heval
  have hnormal : g (A (covectorNormal g)) = 0 := hj.1
  rw [hnormal, zero_add, hv] at heval
  have haeq : a = boundaryFieldFactor r x e :=
    (eq_div_iff (norm_ne_zero_iff.mpr hg)).mpr heval.symm
  exact ha.trans (by rw [haeq])

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_boundary_field_forcing {n : ℕ}
    {r B₀ F : CoordinateSpace n 4 → ℝ} (hr : ContDiff ℝ 2 r)
    (hB₀ : ContDiff ℝ 3 B₀) (hF : ContDiff ℝ 1 F)
    {S K : Set (CoordinateSpace n 4)} (hS : IsCompact S) (hK : IsCompact K)
    (hreg : ∀ x ∈ S, fderiv ℝ r x ≠ 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ e : CoordinateSpace n 4, ‖e‖ ≤ 1 →
      ∀ u, ContDiff ℝ 3 u → ∀ y ∈ K,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y)).PosDef →
      κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y) 1 →
      (fun z ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun w ↦ B₀ w + u w) z)) =ᶠ[𝓝 y] F →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u (boundaryFieldTranslation r x e) (boundaryFieldLinear r x e)) y| ≤
        C * OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y) 1 := by
  let P := S × closedBall (0 : CoordinateSpace n 4) 1
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : CompactSpace (closedBall (0 : CoordinateSpace n 4) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z : P → CoordinateSpace n 4 := fun p ↦ p.1.1
  let e₀ : P → CoordinateSpace n 4 := fun p ↦ p.2.1
  have hz : Continuous z := continuous_subtype_val.comp continuous_fst
  have he : Continuous e₀ := continuous_subtype_val.comp continuous_snd
  let R : P → Matrix (Fin n) (Fin n) Q := fun p ↦ boundaryRotation r (z p) (e₀ p)
  have hR : Continuous R := continuous_boundaryRotation hr hz he (fun p ↦ hreg _ p.1.2)
  have hskew : ∀ p, (R p)ᴴ = -R p := fun p ↦
    (adaptedRotation_spec (hreg _ p.1.2) _ _).1
  have hA : Continuous (fun p : P ↦ boundaryFieldLinear r (z p) (e₀ p)) :=
    continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  have htrans : Continuous (fun p : P ↦ boundaryFieldTranslation r (z p) (e₀ p)) :=
    he.sub (hA.clm_apply hz)
  obtain ⟨C, hC, hbound⟩ := exists_compact_family_rigid_forcing hB₀ hF htrans hR hskew hK hκ
  refine ⟨C, hC, ?_⟩
  intro x hx e he₁ u hu y hy hpos htrace heq
  have he' : e ∈ closedBall (0 : CoordinateSpace n 4) 1 := by simpa using he₁
  exact hbound (⟨x, hx⟩, ⟨e, he'⟩) u hu y hy hpos htrace heq

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1025

noncomputable section WrapFile1032
open Set Filter
open scoped Topology Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_bounded_density_rigid_forcing {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {n : ℕ} {B₀ : CoordinateSpace n 4 → ℝ}
    (hB₀ : ContDiff ℝ 3 B₀)
    {e : P → CoordinateSpace n 4} {R : P → Matrix (Fin n) (Fin n) Q}
    (he : Continuous e) (hR : Continuous R) (hskew : ∀ p, (R p)ᴴ = -R p)
    {S : Set (CoordinateSpace n 4)} (hS : IsCompact S) {κ L : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : CoordinateSpace n 4 → ℝ, ContDiff ℝ 1 F →
      (∀ x ∈ S, ‖fderiv ℝ F x‖ ≤ L) →
      ∀ p u, ContDiff ℝ 3 u → ∀ x ∈ S,
      (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x)).PosDef →
      κ ≤ OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 →
      (fun y ↦ OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) y)) =ᶠ[𝓝 x] F →
      |mooreLinearization (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z))
        (affineDerivative u (e p) (realMatrixAction (realRepresentation (R p)))) x| ≤
        C * OAI.OLinearAlgebra.Moore.mooreDifferential n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (fun z ↦ B₀ z + u z) x) 1 := by
  let A : P → CoordinateSpace n 4 →L[ℝ] CoordinateSpace n 4 :=
    fun p ↦ realMatrixAction (realRepresentation (R p))
  have hA : Continuous A := continuous_realMatrixAction.comp (continuous_realRepresentation hR)
  let T : Set (CoordinateSpace n 4 × P) := S ×ˢ univ
  have hT : IsCompact T := hS.prod isCompact_univ
  have hD : Continuous (fun z : CoordinateSpace n 4 × P ↦
      ‖OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative B₀ (e z.2) (A z.2)) z.1)‖) :=
    (continuous_complexify_map (continuous_quaternionHessian_affineDerivative_family hB₀
      (he.comp continuous_snd) (hA.comp continuous_snd) continuous_fst)).norm
  obtain ⟨K₀, hK₀⟩ := hT.bddAbove_image hD.continuousOn
  let K := max K₀ 0 + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hDle : ∀ p x, x ∈ S →
      ‖OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (affineDerivative B₀ (e p) (A p)) x)‖ ≤ K := by
    intro p x hx
    have h := hK₀ (mem_image_of_mem _ (show (x, p) ∈ T from ⟨hx, mem_univ _⟩))
    exact h.trans (by dsimp [K]; linarith [le_max_left K₀ 0])
  obtain ⟨D, hDpos, hsize⟩ := exists_compact_family_affine_size_bound he hA hS
  refine ⟨L * D / κ + K, by positivity, ?_⟩
  intro F hF hFL p u hu x hx hpos htrace heq
  have hXB : ContDiff ℝ 2 (affineDerivative B₀ (e p) (A p)) :=
    contDiff_affineDerivative hB₀ (by norm_num) _ _
  obtain ⟨hp, hm⟩ := complexify_shift_posSemidef _
    (quaternionHessian_isHermitian OAI.Analysis.Calculus.Quaternion.fourSlots hXB.contDiffAt) (hDle p x hx)
  exact mooreLinearization_rigid_forcing hB₀ hu (e p) (R p) (hskew p)
    (hF.differentiable (by norm_num) x) heq hκ (mul_nonneg hL hDpos.le) hpos htrace (hsize F L hL hFL p x hx) hp
    (by simpa only [neg_one_smul] using hm)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1032

noncomputable section WrapFile1338
noncomputable section
open Set Metric
open scoped Topology
namespace OAI.Analysis.PDE.Schauder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hessian_holder_of_dilate {m : ℕ}
    (u : EuclideanSpace ℝ (Fin m) → ℝ) (hu : ContDiff ℝ 2 u)
    (x₀ : EuclideanSpace ℝ (Fin m)) {r s α C : ℝ} (hr : 0 < r) (hs : 0 < s) (hC : 0 < C)
    (hh : ∀ x ∈ ball 0 s, ∀ y ∈ ball 0 s,
      ‖fderiv ℝ (fderiv ℝ (fun z => u (x₀ + r • z))) x -
        fderiv ℝ (fderiv ℝ (fun z => u (x₀ + r • z))) y‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ D > 0, ∀ x ∈ ball x₀ (r * s), ∀ y ∈ ball x₀ (r * s),
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ D * ‖x - y‖ ^ α := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    r⁻¹ • ContinuousLinearMap.id ℝ _
  let v := fun z => u (x₀ + r • z)
  let inv := fun z => r⁻¹ • (z - x₀)
  have hpoint (z : EuclideanSpace ℝ (Fin m)) : x₀ + r • inv z = z := by
    dsimp [inv]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  have hinv (z) (hz : z ∈ ball x₀ (r * s)) : inv z ∈ ball 0 s := by
    change ‖r⁻¹ • (z - x₀) - 0‖ < s
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have hz' : ‖z - x₀‖ < r * s := by simpa only [mem_ball, dist_eq_norm] using hz
    calc
      _ < r⁻¹ * (r * s) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr hr)
      _ = s := by field_simp
  have hD (z a b : EuclideanSpace ℝ (Fin m)) :
      fderiv ℝ (fderiv ℝ v) (inv z) (L a) (L b) = fderiv ℝ (fderiv ℝ u) z a b := by
    have h := second_fderiv_comp_affine u hu (r • ContinuousLinearMap.id ℝ _) x₀ (inv z) (L a) (L b)
    simp only [smul_apply, ContinuousLinearMap.id_apply] at h
    change fderiv ℝ (fderiv ℝ v) (inv z) (L a) (L b) = _ at h
    rw [hpoint] at h
    dsimp [L] at h
    simpa only [L, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, mul_inv_cancel₀ hr.ne', one_smul] using h
  let D := C * ‖L‖ ^ 2 * |r⁻¹| ^ α + 1
  have hDpos : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hDpos, ?_⟩
  intro x hx y hy
  have hnorm := bilinear_norm_le_pullback
    (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y)
    (fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)) L (by
      intro a b
      simp only [sub_apply, hD])
  have hdist : ‖inv x - inv y‖ = |r⁻¹| * ‖x - y‖ := by
    have he : inv x - inv y = r⁻¹ • (x - y) := by dsimp [inv]; rw [← smul_sub]; congr 1; abel
    rw [he, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ v) (inv x) - fderiv ℝ (fderiv ℝ v) (inv y)‖ * ‖L‖ ^ 2 := hnorm
    _ ≤ (C * ‖inv x - inv y‖ ^ α) * ‖L‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hh _ (hinv x hx) _ (hinv y hy)) (sq_nonneg _)
    _ = (C * ‖L‖ ^ 2 * |r⁻¹| ^ α) * ‖x - y‖ ^ α := by
      rw [hdist, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      ring
    _ ≤ D * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_right (by dsimp [D]; linarith)
      (Real.rpow_nonneg (norm_nonneg _) _)

end OAI.Analysis.PDE.Schauder
end
end WrapFile1338

noncomputable section WrapFile1550
open Set InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem traceRight_directional_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {J : Type*} [Fintype J]
    (v : J → E) (a : J → ℝ) (T : E →L[ℝ] E)
    (hT : T = ∑ j, a j • rankOne ℝ (v j) (v j))
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient f) x) T =
      ∑ j, a j * directionalDerivative (directionalDerivative f (v j)) (v j) x := by
  rw [hT, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, OAI.Analysis.PDE.Elliptic.traceRight_rankOne, smul_eq_mul, directionalDerivative_twice hf]
  congr 1
  calc
    inner ℝ (v j) (fderiv ℝ (gradient f) x (v j)) =
        inner ℝ (fderiv ℝ (gradient f) x (v j)) (v j) := real_inner_comm _ _
    _ = _ := OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hf x (v j) (v j)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_weighted_difference {n : ℕ} {J : Type*} [Fintype J]
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x y : CoordinateSpace n 4)
    (hx : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (hy : (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)).PosDef)
    (heqx : OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (heqy : OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) = F y)
    (v : J → CoordinateSpace n 4) (a : J → ℝ)
    (hrep : logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) =
      ∑ j, a j • rankOne ℝ (v j) (v j)) :
    Real.log (F x) - Real.log (F y) ≤
      ∑ j, a j *
        (directionalDerivative (directionalDerivative ψ (v j)) (v j) x -
         directionalDerivative (directionalDerivative ψ (v j)) (v j) y) := by
  let A := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y
  let B := quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x
  have hs := log_mooreDet_support A B hy hx
  have hsub : OAI.OLinearAlgebra.Moore.mooreDifferential n A (B - A) =
      OAI.OLinearAlgebra.Moore.mooreDifferential n A B - OAI.OLinearAlgebra.Moore.mooreDifferential n A A :=
    (OAI.OLinearAlgebra.Moore.mooreDifferentialLinear n A).map_sub B A
  have hval (z : CoordinateSpace n 4) :
      OAI.OLinearAlgebra.Moore.mooreDifferential n A (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ z) / OAI.OLinearAlgebra.Moore.mooreDet n A =
        ∑ j, a j * directionalDerivative (directionalDerivative ψ (v j)) (v j) z := by
    calc
      _ = logOperatorFunctional A (fderiv ℝ (gradient ψ) z) := by
        rw [logOperatorFunctional_apply, operatorCoordinateMatrix_fderiv_gradient hψ]
        rfl
      _ = OAI.Analysis.PDE.Elliptic.traceRight (fderiv ℝ (gradient ψ) z) (logRealOperator A) :=
        (OAI.Analysis.PDE.Elliptic.symmetricTraceDual_represents _ _ _ (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hψ z)).symm
      _ = _ := traceRight_directional_sum v a (logRealOperator A) hrep hψ z
  rw [hsub, sub_div] at hs
  change Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)) -
    Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) ≤ _ at hs
  rw [hval x, hval y, heqx, heqy, ← Finset.sum_sub_distrib] at hs
  simpa only [mul_sub] using hs

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_second_directional_ge {n : ℕ}
    {ψ F : CoordinateSpace n 4 → ℝ} (hψ : ContDiff ℝ 4 ψ)
    {Ω : Set (CoordinateSpace n 4)} (hΩ : IsOpen Ω)
    (hpos : ∀ x ∈ Ω, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef)
    (heq : ∀ x ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet n (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x)
    (v : CoordinateSpace n 4) {x : CoordinateSpace n 4} (hx : x ∈ Ω) :
    deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0 ≤
      OAI.Analysis.PDE.Elliptic.ellipticTrace (fun y ↦ logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y))
        (directionalDerivative (directionalDerivative ψ v) v) x := by
  have hv3 : ContDiff ℝ 3 (directionalDerivative ψ v) :=
    contDiff_directionalDerivative hψ (by norm_num) v
  have hvv : ContDiff ℝ 2 (directionalDerivative (directionalDerivative ψ v) v) :=
    contDiff_directionalDerivative hv3 (by norm_num) v
  have hF : 0 < F x := by
    rw [← heq x hx]
    exact OAI.OLinearAlgebra.Moore.mooreDet_pos_of_complexify_posDef _ (hpos x hx)
  rw [logRealOperator_linearization _ hvv, heq x hx]
  apply (le_div_iff₀ hF).mpr
  have h := mooreLinearization_second_directional_ge hψ hΩ hpos heq v hx
  simpa only [mul_comm] using h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1550

noncomputable section WrapFile1554
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_interior_holder {n : ℕ} {lam L L₁ L₂ V : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (ψ F : CoordinateSpace (n + 1) 4 → ℝ) (z : CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z 1, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z 1, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z 1, ∀ v,
        lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z 1, ‖fderiv ℝ (gradient ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z 1, ∀ y ∈ closedBall z 1,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z 1, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ 1 → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y‖ ≤ B * r ^ α := by
  classical
  let E := CoordinateSpace (n + 1) 4
  let I := Fin (Module.finrank ℝ E)
  let : Nonempty I := ⟨⟨0, Module.finrank_pos (R := ℝ) (M := E)⟩⟩
  obtain ⟨bs, hbs, δ, C, hδ, hC, hdecomp⟩ :=
    OAI.Analysis.PDE.Elliptic.uniform_signed_frame_decomposition (E := E) hlam hL
  obtain ⟨b₀, hb₀⟩ := hbs
  let : Nonempty {b // b ∈ bs} := ⟨⟨b₀, hb₀⟩⟩
  let J := {b // b ∈ bs} × OAI.Analysis.PDE.Elliptic.SignedFrameIndex I
  let v : J → E := fun j ↦ OAI.Analysis.PDE.Elliptic.signedFrame j.1.val j.2
  let D : ℝ := 1 + ∑ j, ‖v j‖ ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hvD (j : J) : ‖v j‖ ^ 2 ≤ D := by
    have hs := Finset.single_le_sum (s := (Finset.univ : Finset J))
      (f := fun i ↦ ‖v i‖ ^ 2) (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ j)
    dsimp [D]
    linarith
  let d : ℝ := Fintype.card (Fin (n + 1) × Fin 4)
  have hd : 0 < d := by dsimp [d]; positivity
  let K := L₂ * D / (2 * lam * d)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKscale : 2 * K * lam * d = L₂ * D := by
    dsimp [K]
    field_simp
  obtain ⟨α, B, hα, hα1, hB, hholder⟩ := OAI.Analysis.PDE.Elliptic.elliptic_system_holder_oscillation
    (ι := Fin (n + 1) × Fin 4) (J := J) hlam (hlam.trans_le hL) hδ hC hL₁ hK
    (show 0 ≤ 2 * (V * D) * (Fintype.card J : ℝ) by positivity)
  refine ⟨α, B, hα, hα1, hB, ?_⟩
  intro ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let A : E → E →L[ℝ] E := fun x ↦ logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)
  let w : J → E → ℝ := fun j ↦ directionalDerivative (directionalDerivative ψ (v j)) (v j)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hw (j : J) : ContDiff ℝ 2 (w j) := by
    have hv3 : ContDiff ℝ 3 (directionalDerivative ψ (v j)) :=
      contDiff_directionalDerivative hψ (by norm_num) (v j)
    exact contDiff_directionalDerivative hv3 (by norm_num) (v j)
  have hwval (j : J) (x : E) : w j x = inner ℝ (v j) (fderiv ℝ (gradient ψ) x (v j)) := by
    rw [show w j x = directionalDerivative (directionalDerivative ψ (v j)) (v j) x from rfl,
      directionalDerivative_twice hψ₂]
    exact (OAI.Analysis.PDE.Elliptic.inner_fderiv_gradient hψ₂ x (v j) (v j)).symm.trans (real_inner_comm _ _)
  have hlow (x : E) (hx : x ∈ closedBall z 1) (u : E) :
      lam * ‖u‖ ^ 2 ≤ inner ℝ u (A x u) := by
    rw [show A x = logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) from rfl,
      logRealOperator_symbol]
    exact (hell x hx u).1
  have hupp (x : E) (hx : x ∈ closedBall z 1) (u : E) :
      inner ℝ u (A x u) ≤ L * ‖u‖ ^ 2 := by
    rw [show A x = logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) from rfl,
      logRealOperator_symbol]
    exact (hell x hx u).2
  have hsource (j : J) (x : E) (hx : x ∈ ball z 1) :
      -(2 * K * lam * Fintype.card (Fin (n + 1) × Fin 4)) ≤ OAI.Analysis.PDE.Elliptic.ellipticTrace A (w j) x := by
    have hpde := log_equation_second_directional_ge hψ isOpen_ball
      (fun x hx ↦ hpos x (ball_subset_closedBall hx))
      (fun x hx ↦ heq x (ball_subset_closedBall hx)) (v j) hx
    have hl := hlog₂ x hx (v j)
    have hm := mul_le_mul_of_nonneg_left (hvD j) hL₂
    change -(2 * K * lam * d) ≤ _
    rw [hKscale]
    exact (by linarith : -(L₂ * D) ≤
      deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v j)))) 0).trans hpde
  have hcoupled (x : E) (hx : x ∈ closedBall z 1) (y : E) (hy : y ∈ closedBall z 1) :
      ∃ a : J → ℝ, (∀ j, δ ≤ a j ∧ a j ≤ C) ∧
        -(L₁ * dist x y) ≤ ∑ j, a j * (w j x - w j y) := by
    obtain ⟨c, hc, hrep⟩ := hdecomp (A y)
      (logRealOperator_isSymmetric _) (hlow y hy) (hupp y hy)
    let a : J → ℝ := fun j ↦ c j.1 j.2
    have hr : logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) =
        ∑ j, a j • rankOne ℝ (v j) (v j) := by
      change logRealOperator (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) =
        ∑ j : {b // b ∈ bs} × OAI.Analysis.PDE.Elliptic.SignedFrameIndex I,
          c j.1 j.2 • rankOne ℝ (OAI.Analysis.PDE.Elliptic.signedFrame j.1.val j.2) (OAI.Analysis.PDE.Elliptic.signedFrame j.1.val j.2)
      simpa only [A, Fintype.sum_prod_type] using hrep
    have hxy := log_equation_weighted_difference hψ₂ x y (hpos x hx) (hpos y hy)
      (heq x hx) (heq y hy) v a hr
    exact ⟨a, fun j ↦ hc j.1 j.2, (abs_le.mp (hlog x hx y hy)).1.trans hxy⟩
  have hwbound (j : J) (x : E) (hx : x ∈ closedBall z 1) : |w j x| ≤ V * D := by
    rw [hwval]
    have hvnorm := (fderiv ℝ (gradient ψ) x).le_opNorm (v j)
    have hvx := hnorm x hx
    calc
      _ ≤ ‖v j‖ * ‖fderiv ℝ (gradient ψ) x (v j)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v j‖ * (V * ‖v j‖) := mul_le_mul_of_nonneg_left
        (hvnorm.trans (mul_le_mul_of_nonneg_right hvx (norm_nonneg _))) (norm_nonneg _)
      _ = V * ‖v j‖ ^ 2 := by ring
      _ ≤ V * D := mul_le_mul_of_nonneg_left (hvD j) hV
  have hstart := OAI.Analysis.PDE.Elliptic.familyOscillation_le_of_abs_le (fun j ↦ (hw j).continuous) z
    (by norm_num : (0 : ℝ) ≤ 1) hwbound
  have hosc := hholder z A w hw hlow hupp hsource hcoupled hstart
  intro r hr hr1 x hx y hy
  let H := fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y
  have hH : H.toLinearMap.IsSymmetric := by
    intro u v
    change inner ℝ ((fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y) u) v =
      inner ℝ u ((fderiv ℝ (gradient ψ) x - fderiv ℝ (gradient ψ) y) v)
    simp only [sub_apply, inner_sub_left, inner_sub_right]
    exact congrArg₂ (fun a b : ℝ ↦ a - b)
      (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hψ₂ x u v) (OAI.Analysis.PDE.Elliptic.fderiv_gradient_isSymmetric hψ₂ y u v)
  have hrecovery := OAI.Analysis.PDE.Elliptic.norm_le_familyFrame_quadratics bs ⟨b₀, hb₀⟩ H hH
  have hsum : (∑ j : J, |inner ℝ (v j) (H (v j))|) ≤ OAI.Analysis.PDE.Elliptic.familyOscillation w z r := by
    apply Finset.sum_le_sum
    intro j _
    have he : inner ℝ (v j) (H (v j)) = w j x - w j y := by
      simp only [H, sub_apply, inner_sub_right, hwval]
    rw [he]
    exact OAI.Analysis.PDE.Elliptic.abs_sub_le_ball_oscillation (hw j).continuous hx hy
  exact hrecovery.trans (hsum.trans (hosc r hr hr1))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1554

noncomputable section WrapFile1556
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_uniform_interior_ball {n : ℕ} {lam L L₁ L₂ V R : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (hV : 0 ≤ V) (hR : 0 < R) :
    ∃ α B : ℝ, 0 < α ∧ α < 1 ∧ 0 < B ∧
      ∀ (ψ F : CoordinateSpace (n + 1) 4 → ℝ) (z : CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z R, (OAI.OLinearAlgebra.Moore.complexify (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z R, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z R, ∀ v,
        lam * ‖v‖ ^ 2 ≤ logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        logPrincipalSymbol (quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z R, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ R → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ B * r ^ α := by
  let E := CoordinateSpace (n + 1) 4
  obtain ⟨α, C, hα, hα1, hC, hc⟩ := log_equation_interior_holder (n := n)
    hlam hL (mul_nonneg hR.le hL₁) (mul_nonneg (sq_nonneg R) hL₂) hV
  refine ⟨α, C / R ^ α, hα, hα1, div_pos hC (Real.rpow_pos_of_pos hR α), ?_⟩
  intro ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let ψ₀ := rescalePotential ψ z R
  let F₀ : E → ℝ := fun x ↦ F (OAI.Analysis.PDE.Elliptic.rescalePoint z R x)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ₀ : ContDiff ℝ 4 ψ₀ := contDiff_rescalePotential hψ z R
  have himage (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      OAI.Analysis.PDE.Elliptic.rescalePoint z R x ∈ closedBall z R := by
    rw [mem_closedBall, OAI.Analysis.PDE.Elliptic.dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith
  have himage' (x : E) (hx : x ∈ ball (0 : E) 1) :
      OAI.Analysis.PDE.Elliptic.rescalePoint z R x ∈ ball z R := by
    rw [mem_ball, OAI.Analysis.PDE.Elliptic.dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith
  have hquat (x : E) : quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ₀ x =
      quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) :=
    quaternionHessian_rescalePotential OAI.Analysis.Calculus.Quaternion.fourSlots hψ₂ z hR.ne' x
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ ψ₀) x =
      fderiv ℝ (fderiv ℝ ψ) (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) :=
    second_fderiv_rescalePotential hψ₂ z hR.ne' x
  have hdist (x y : E) : dist (OAI.Analysis.PDE.Elliptic.rescalePoint z R x) (OAI.Analysis.PDE.Elliptic.rescalePoint z R y) =
      R * dist x y := by
    rw [show dist x y = ‖x - y‖ from r_dist_eq_norm x y]
    simp only [r_dist_eq_norm, OAI.Analysis.PDE.Elliptic.rescalePoint, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hline (x v : E) (t : ℝ) : OAI.Analysis.PDE.Elliptic.rescalePoint z R (x + t • v) =
      OAI.Analysis.PDE.Elliptic.rescalePoint z R x + t • (R • v) := by
    simp only [OAI.Analysis.PDE.Elliptic.rescalePoint, smul_add, smul_smul, mul_comm R t, add_assoc]
  have hbase := hc ψ₀ F₀ (0 : E) hψ₀
    (fun x hx ↦ by rw [hquat]; exact hpos _ (himage x hx))
    (fun x hx ↦ by rw [hquat]; exact heq _ (himage x hx))
    (fun x hx v ↦ by rw [hquat]; exact hell _ (himage x hx) v)
    (fun x hx ↦ by
      rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient (hψ₀.of_le (by norm_num)), hsecond]
      exact hnorm _ (himage x hx))
    (fun x hx y hy ↦ by
      have h := hlog _ (himage x hx) _ (himage y hy)
      rw [hdist] at h
      exact h.trans_eq (by ring))
    (fun x hx v ↦ by
      have h := hlog₂ _ (himage' x hx) (R • v)
      have he : (fun t : ℝ ↦ Real.log (F₀ (x + t • v))) =
          (fun t : ℝ ↦ Real.log (F (OAI.Analysis.PDE.Elliptic.rescalePoint z R x + t • (R • v)))) := by
        funext t
        change Real.log (F (OAI.Analysis.PDE.Elliptic.rescalePoint z R (x + t • v))) = _
        rw [hline]
      rw [he]
      convert h using 1 ; simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hR] ; ring)
  intro r hr hrR x hx y hy
  have hinverse (a : E) (ha : a ∈ closedBall z r) :
      R⁻¹ • (a - z) ∈ closedBall (0 : E) (r / R) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have ha' : ‖a - z‖ ≤ r := by
      have hd : dist a z = ‖a - z‖ := r_dist_eq_norm a z
      exact hd ▸ mem_closedBall.mp ha
    calc
      R⁻¹ * ‖a - z‖ = ‖a - z‖ / R := by ring
      _ ≤ r / R := div_le_div_of_nonneg_right ha' hR.le
  have h := hbase (r / R) (div_pos hr hR) ((div_le_one hR).mpr hrR)
    _ (hinverse x hx) _ (hinverse y hy)
  rw [OAI.Analysis.PDE.Elliptic.norm_fderiv_gradient_sub (hψ₀.of_le (by norm_num)), hsecond, hsecond,
    OAI.Analysis.PDE.Elliptic.rescalePoint_inverse z x hR.ne', OAI.Analysis.PDE.Elliptic.rescalePoint_inverse z y hR.ne',
    Real.div_rpow hr.le hR.le] at h
  exact h.trans_eq (by ring)

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1556

noncomputable section WrapFile1557
open Set Metric InnerProductSpace
open scoped Matrix ComplexOrder
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_uniform_interior_scale {n : ℕ} {lam L L₁ L₂ V : ℝ}
    (hlam : 0 < lam) (hL : lam ≤ L) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ) (z : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4),
      ContDiff ℝ 4 ψ →
      (∀ x ∈ closedBall z R, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ closedBall z R, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ closedBall z R, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ closedBall z R, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ closedBall z R, ∀ y ∈ closedBall z R,
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ ball z R, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ r, 0 < r → r ≤ R → ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        ‖fderiv ℝ (fderiv ℝ ψ) x - fderiv ℝ (fderiv ℝ ψ) y‖ ≤ C * (r / R) ^ α := by
  let E := OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4
  obtain ⟨α, C, hα, hα1, hC, hc⟩ := OAI.Analysis.PDE.Dirichlet.log_equation_interior_holder (n := n)
    hlam hL hL₁ hL₂ hV
  refine ⟨α, C, hα, hα1, hC, ?_⟩
  intro R hR hR1 ψ F z hψ hpos heq hell hnorm hlog hlog₂
  let ψ₀ := OAI.Analysis.PDE.Dirichlet.rescalePotential ψ z R
  let F₀ : E → ℝ := fun x ↦ F (rescalePoint z R x)
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hψ₀ : ContDiff ℝ 4 ψ₀ := OAI.Analysis.PDE.Dirichlet.contDiff_rescalePotential hψ z R
  have himage (x : E) (hx : x ∈ closedBall (0 : E) 1) :
      rescalePoint z R x ∈ closedBall z R := by
    rw [mem_closedBall, dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith
  have himage' (x : E) (hx : x ∈ ball (0 : E) 1) :
      rescalePoint z R x ∈ ball z R := by
    rw [mem_ball, dist_rescalePoint z x hR.le]
    have hx' : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hx
    nlinarith
  have hquat (x : E) : OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ₀ x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (rescalePoint z R x) :=
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_rescalePotential OAI.Analysis.Calculus.Quaternion.fourSlots hψ₂ z hR.ne' x
  have hsecond (x : E) : fderiv ℝ (fderiv ℝ ψ₀) x =
      fderiv ℝ (fderiv ℝ ψ) (rescalePoint z R x) :=
    OAI.Analysis.PDE.Dirichlet.second_fderiv_rescalePotential hψ₂ z hR.ne' x
  have hdist (x y : E) : dist (rescalePoint z R x) (rescalePoint z R y) =
      R * dist x y := by
    rw [show dist x y = ‖x - y‖ from r_dist_eq_norm x y]
    simp only [r_dist_eq_norm, rescalePoint, add_sub_add_left_eq_sub,
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hline (x v : E) (t : ℝ) : rescalePoint z R (x + t • v) =
      rescalePoint z R x + t • (R • v) := by
    simp only [rescalePoint, smul_add, smul_smul, mul_comm R t, add_assoc]
  have hbase := hc ψ₀ F₀ (0 : E) hψ₀
    (fun x hx ↦ by rw [hquat]; exact hpos _ (himage x hx))
    (fun x hx ↦ by rw [hquat]; exact heq _ (himage x hx))
    (fun x hx v ↦ by rw [hquat]; exact hell _ (himage x hx) v)
    (fun x hx ↦ by
      rw [norm_fderiv_gradient (hψ₀.of_le (by norm_num)), hsecond]
      exact hnorm _ (himage x hx))
    (fun x hx y hy ↦ by
      have h := hlog _ (himage x hx) _ (himage y hy)
      rw [hdist] at h
      exact h.trans (by nlinarith [mul_nonneg hL₁ (dist_nonneg (x := x) (y := y))]))
    (fun x hx v ↦ by
      have h := hlog₂ _ (himage' x hx) (R • v)
      have he : (fun t : ℝ ↦ Real.log (F₀ (x + t • v))) =
          (fun t : ℝ ↦ Real.log (F (rescalePoint z R x + t • (R • v)))) := by
        funext t
        change Real.log (F (rescalePoint z R (x + t • v))) = _
        rw [hline]
      rw [he]
      apply le_trans _ h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      have hsq : R ^ 2 ≤ 1 := by nlinarith
      nlinarith [mul_nonneg hL₂ (sq_nonneg ‖v‖)])
  intro r hr hrR x hx y hy
  have hinverse (a : E) (ha : a ∈ closedBall z r) :
      R⁻¹ • (a - z) ∈ closedBall (0 : E) (r / R) := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    have ha' : ‖a - z‖ ≤ r := by
      have hd : dist a z = ‖a - z‖ := r_dist_eq_norm a z
      exact hd ▸ mem_closedBall.mp ha
    calc
      R⁻¹ * ‖a - z‖ = ‖a - z‖ / R := by ring
      _ ≤ r / R := div_le_div_of_nonneg_right ha' hR.le
  have h := hbase (r / R) (div_pos hr hR) ((div_le_one hR).mpr hrR)
    _ (hinverse x hx) _ (hinverse y hy)
  rw [norm_fderiv_gradient_sub (hψ₀.of_le (by norm_num)), hsecond, hsecond,
    rescalePoint_inverse z x hR.ne', rescalePoint_inverse z y hR.ne'] at h
  exact h

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1557

noncomputable section WrapFile1558
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance {n : ℕ} : NormedAddCommGroup
    (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_hessian_at_depth {n : ℕ}
    {r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 1 r)
    {K U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {c : ℝ} (hc : 0 < c)
    {lam L L₁ L₂ V : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ κ β C : ℝ, 0 < κ ∧ κ ≤ 1 ∧ 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      ∀ x ∈ K, ∀ h : ℝ, 0 < h → h ≤ 1 → r x = -c * h →
      ∀ y ∈ closedBall x (κ * h), y ∈ U ∩ {y | r y < 0} ∧
        ‖fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ ψ) x‖ ≤
          C * (dist y x / (κ * h)) ^ β := by
  obtain ⟨κ, hκ, hκ1, hball⟩ := exists_uniform_sublevel_balls hr hK hU hKU hc
  obtain ⟨β, C, hβ, hβ1, hC, hholder⟩ :=
    log_equation_uniform_interior_scale hlam hL hL₁ hL₂ hV
  refine ⟨κ, β, C, hκ, hκ1, hβ, hβ1, hC, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ x hx h hh hh1 hrx y hy
  have hkh : 0 < κ * h := mul_pos hκ hh
  have hkh1 : κ * h ≤ 1 := (mul_le_of_le_one_left hh.le hκ1).trans hh1
  have hsubset := hball x hx h hh hh1 hrx
  refine ⟨hsubset hy, ?_⟩
  have hb := hholder (κ * h) hkh hkh1 ψ F x hψ
    (fun z hz => hpos z (hsubset hz)) (fun z hz => heq z (hsubset hz))
    (fun z hz => hell z (hsubset hz)) (fun z hz => hnorm z (hsubset hz))
    (fun z hz w hw => hlog z (hsubset hz) w (hsubset hw))
    (fun z hz => hlog₂ z (hsubset (ball_subset_closedBall hz)))
  by_cases hxy : y = x
  · subst y
    simp [hβ.ne']
  · have hd : 0 < dist y x := dist_pos.mpr hxy
    exact hb (dist y x) hd (mem_closedBall.mp hy) y (by simp only [mem_closedBall, le_refl])
      x (mem_closedBall_self hd.le)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1558

noncomputable section WrapFile1574
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_hessian_holder_near_point {n : ℕ}
    {Ω : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hΩ : IsOpen Ω)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) (hx : x ∈ Ω)
    {lam L L₁ L₂ V : ℝ} (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) :
    ∃ ρ a C : ℝ, 0 < ρ ∧ 0 < a ∧ a < 1 ∧ 0 < C ∧
      ∀ ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ, ContDiff ℝ 4 ψ →
      (∀ y ∈ Ω, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)).PosDef) →
      (∀ y ∈ Ω, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) = F y) →
      (∀ y ∈ Ω, ∀ v, lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y) v ≤ L * ‖v‖ ^ 2) →
      (∀ y ∈ Ω, ‖fderiv ℝ (gradient ψ) y‖ ≤ V) →
      (∀ y ∈ Ω, ∀ z ∈ Ω, |Real.log (F y) - Real.log (F z)| ≤ L₁ * dist y z) →
      (∀ y ∈ Ω, ∀ v, -L₂ * ‖v‖ ^ 2 ≤
        deriv (deriv (fun t : ℝ => Real.log (F (y + t • v)))) 0) →
      ∀ y ∈ closedBall x ρ, ∀ z ∈ closedBall x ρ,
        ‖fderiv ℝ (gradient ψ) y - fderiv ℝ (gradient ψ) z‖ ≤ C * dist y z ^ a := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  obtain ⟨a, C, ha, ha1, hC, hholder⟩ := OAI.Analysis.PDE.Dirichlet.log_equation_uniform_interior_ball
    hlam hL hL₁ hL₂ hV (half_pos hε)
  refine ⟨ε / 8, a, C, by positivity, ha, ha1, hC, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ y hy z hz
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  by_cases hyz : y = z
  · subst z
    simp [Real.zero_rpow ha.ne']
  have hd : 0 < dist y z := dist_pos.mpr hyz
  have hdist : dist y z ≤ ε / 2 := by
    have ht := dist_triangle y x z
    have hy' : dist y x ≤ ε / 8 := hy
    have hz' : dist z x ≤ ε / 8 := hz
    rw [dist_comm x z] at ht
    linarith
  have hsub : closedBall y (ε / 2) ⊆ Ω := by
    intro w hw
    apply hball
    have hw' : dist w y ≤ ε / 2 := hw
    have hy' : dist y x ≤ ε / 8 := hy
    have ht := dist_triangle w y x
    change dist w x < ε
    linarith
  have ht := hholder ψ F y hψ
    (fun w hw => hpos w (hsub hw)) (fun w hw => heq w (hsub hw))
    (fun w hw => hell w (hsub hw))
    (fun w hw => by simpa only [norm_fderiv_gradient hψ2] using hnorm w (hsub hw))
    (fun w hw v hv => hlog w (hsub hw) v (hsub hv))
    (fun w hw => hlog₂ w (hsub (ball_subset_closedBall hw)))
    (dist y z) hd hdist y (by simp [hd.le]) z (by simp [dist_comm])
  rwa [← norm_fderiv_gradient_sub hψ2] at ht

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1574

noncomputable section WrapFile1074
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

section General
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem compact_C3_derivative_bounds {f : E → F} (hf : ContDiff ℝ 3 f)
    {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ K,
      ‖fderiv ℝ f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 f x‖ ≤ C ∧ ‖iteratedFDeriv ℝ 3 f x‖ ≤ C := by
  have hc (j : ℕ) (hj : j ≤ 3) : Continuous (fun x => ‖iteratedFDeriv ℝ j f x‖) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hf.contDiffAt.continuousAt_iteratedFDeriv (by exact_mod_cast hj)).norm
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hc 1 (by norm_num)).continuousOn
  obtain ⟨C2, hC2⟩ := hK.exists_bound_of_continuousOn (hc 2 (by norm_num)).continuousOn
  obtain ⟨C3, hC3⟩ := hK.exists_bound_of_continuousOn (hc 3 (by norm_num)).continuousOn
  let C := max 1 (max C1 (max C2 C3))
  have h1 : C1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h2 : C2 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h3 : C3 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨C, le_max_left _ _, ?_⟩
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · exact (by simpa [norm_iteratedFDeriv_one] using hC1 x hx : ‖fderiv ℝ f x‖ ≤ C1).trans h1
  · exact (by simpa using hC2 x hx : ‖iteratedFDeriv ℝ 2 f x‖ ≤ C2).trans h2
  · exact (by simpa using hC3 x hx : ‖iteratedFDeriv ℝ 3 f x‖ ≤ C3).trans h3

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_jacobians_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : DifferentiableAt ℝ G z)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E ∧
    (fderiv ℝ G z).comp (fderiv ℝ P (G z)) = ContinuousLinearMap.id ℝ E := by
  have hd := hinv.fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (P ∘ G) z = fderiv ℝ id z at hd
  rw [(hP.hasFDerivAt.comp z hG.hasFDerivAt).fderiv] at hd
  have hleft : (fderiv ℝ P (G z)).comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ E := by
    simpa using hd
  exact ⟨hleft, clm_left_inverse_comm (fderiv ℝ G z) (fderiv ℝ P (G z)) hleft⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_bounded_normalized_chart {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (x : E) (hg : fderiv ℝ r x ≠ 0) {U : Set E} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (v : E) (c C : ℝ) (G P : E → E), ‖v‖ = 1 ∧ 0 < c ∧ 1 ≤ C ∧
      ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * inner ℝ v z ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  obtain ⟨v, c, G, P, hv, hc, hG, hP, hG0, hchart⟩ := exists_doubled_boundary_chart hr x hg hU hxU
  obtain ⟨C1, hC1, hB1⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C2, hC2, hB2⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨v, c, max C1 C2, G, P, hv, hc, hC1.trans (le_max_left _ _), hG, hP, hG0, ?_⟩
  intro z hz
  have h1 := hB1 z hz
  have h2 := hB2 (G z) ⟨z, hz, rfl⟩
  exact ⟨(hchart z hz).1, (hchart z hz).2.1, (hchart z hz).2.2,
    h1.1.trans (le_max_left _ _), h1.2.1.trans (le_max_left _ _),
    h1.2.2.trans (le_max_left _ _), h2.1.trans (le_max_right _ _)⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1074

noncomputable section WrapFile1082
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_local_left_inverse {P G : E → E} {z : E}
    (hP : DifferentiableAt ℝ P (G z)) (hG : ContDiff ℝ 3 G)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id) :
    (fun y => G (P y)) =ᶠ[𝓝 (G z)] id := by
  have hJ := chart_jacobians_inverse hP (hG.differentiable (by norm_num) z) hinv
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G z) (fderiv ℝ P (G z))
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.1)
    (fun y => congrArg (fun L : E →L[ℝ] E => L y) hJ.2)
  have ha : HasStrictFDerivAt G (A : E →L[ℝ] E) z :=
    hG.hasStrictFDerivAt (by norm_num)
  have heq := ha.localInverse_unique hinv
  filter_upwards [heq, ha.eventually_right_inverse] with y hy hy'
  rw [hy]
  exact hy'

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_chart_coverage {P G : E → E} {x : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = x)
    (hinv : (fun y => P (G y)) =ᶠ[𝓝 (0 : E)] id) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      (∀ y ∈ Metric.closedBall x ρ, G (P y) = y ∧ ‖P y‖ ≤ 1 / 8) ∧
      (∀ y ∈ Metric.closedBall x ρ, ∀ y' ∈ Metric.closedBall x ρ,
        ‖P y - P y'‖ ≤ C * ‖y - y'‖) := by
  have hPx : P x = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun y => G (P y)) =ᶠ[𝓝 x] id := by
    simpa only [hG0] using chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ y in 𝓝 x, ‖P y‖ < 1 / 8 := by
    have hc : ContinuousAt (fun y => ‖P y‖) x := (hP.contDiffAt (x := x)).continuousAt.norm
    exact hc.tendsto.eventually (eventually_lt_nhds (by rw [hPx, norm_zero]; norm_num))
  obtain ⟨C, hC, hbound⟩ := eventually_C3_derivative_bounds (hP.contDiffAt (x := x))
  have hgood : ∀ᶠ y in 𝓝 x, G (P y) = y ∧ ‖P y‖ < 1 / 8 ∧ ‖fderiv ℝ P y‖ ≤ C := by
    filter_upwards [hleft, hsmall, hbound] with y hy hs hb
    exact ⟨hy, hs, hb.2.1⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨ε / 2, C, by positivity, hC, ?_, ?_⟩
  · intro y hy
    have hh := heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hy)
    exact ⟨hh.1, hh.2.1.le⟩
  · intro y hy y' hy'
    apply Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z (_ : z ∈ Metric.closedBall x (ε / 2)) => hP.differentiable (by norm_num) z)
      _ (convex_closedBall _ _) hy' hy
    intro z hz
    exact (heps (Metric.closedBall_subset_ball (by linarith : ε / 2 < ε) hz)).2.2

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1082

noncomputable section WrapFile1613
open Set Metric
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lipschitz_near_regular_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r) (x : E)
    (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  obtain ⟨v, c, C, G, P, hv, hc, hC, hG, hP, hG0, hchart⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_bounded_normalized_chart hr x hreg isOpen_univ (mem_univ x)
  obtain ⟨ρ, Cp, hρ, hCp, hcover, hLip⟩ := OAI.Analysis.PDE.Elliptic.exists_chart_coverage hP hG hG0
    (hchart 0 (by simp)).2.1
  have hC0 : 0 ≤ C := le_trans (by norm_num) hC
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hlarge (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : q ∈ closedBall (0 : E) 2 := by
    simp only [mem_closedBall, dist_zero_right]
    linarith [hq.1]
  have hlevel (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : r (G q) ≤ 0 := by
    have hh := (hchart q (hlarge q hq)).2.2.1
    rw [hrx, sub_zero] at hh
    rw [hh]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hq.2
  have hcoord (y : E) (hy : y ∈ closedBall x ρ) (hry : r y ≤ 0) : P y ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v := by
    have hpy := (hcover y hy).2
    have hpy2 : P y ∈ closedBall (0 : E) 2 := by
      simp only [mem_closedBall, dist_zero_right]
      linarith
    have hh := (hchart (P y) hpy2).2.2.1
    rw [(hcover y hy).1, hrx, sub_zero] at hh
    exact ⟨by linarith, by nlinarith⟩
  refine ⟨ρ, (M + 1) * C * Cp, hρ, by positivity, ?_⟩
  intro f hf hDf y hy hry z hz hrz
  have hdiff (q : E) (_ : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : DifferentiableAt ℝ (f ∘ G) q :=
    (hf.differentiable (by norm_num) (G q)).comp q (hG.differentiable (by norm_num) q)
  have hbound (q : E) (hq : q ∈ OAI.Analysis.PDE.Elliptic.closedHalfBall v) : ‖fderiv ℝ (f ∘ G) q‖ ≤ M * C := by
    rw [fderiv_comp q (hf.differentiable (by norm_num) (G q)) (hG.differentiable (by norm_num) q)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hDf (G q) (hlevel q hq)) (hchart q (hlarge q hq)).2.2.2.1
        (norm_nonneg _) hM)
  have hraw := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (OAI.Analysis.PDE.Elliptic.convex_closedHalfBall v)
    (hcoord z hz hrz) (hcoord y hy hry)
  change ‖f (G (P y)) - f (G (P z))‖ ≤ M * C * ‖P y - P z‖ at hraw
  rw [(hcover y hy).1, (hcover z hz).1] at hraw
  calc
    ‖f y - f z‖ ≤ M * C * ‖P y - P z‖ := hraw
    _ ≤ M * C * (Cp * ‖y - z‖) := mul_le_mul_of_nonneg_left (hLip y hy z hz) (mul_nonneg hM hC0)
    _ ≤ (M + 1) * C * Cp * ‖y - z‖ := by nlinarith [mul_nonneg (mul_nonneg hC0 hCp.le) (norm_nonneg (y - z))]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1613

noncomputable section WrapFile1614
open Set Metric
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem lipschitz_near_closed_sublevel {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (x : E) (hx : r x ≤ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ ρ L : ℝ, 0 < ρ ∧ 0 < L ∧ ∀ f : E → F, ContDiff ℝ 1 f →
      (∀ z, r z ≤ 0 → ‖fderiv ℝ f z‖ ≤ M) →
      ∀ y ∈ closedBall x ρ, r y ≤ 0 → ∀ z ∈ closedBall x ρ, r z ≤ 0 →
        ‖f y - f z‖ ≤ L * ‖y - z‖ := by
  by_cases hzero : r x = 0
  · exact lipschitz_near_regular_sublevel hr x hzero (hreg x hzero) hM
  have hneg : r x < 0 := lt_of_le_of_ne hx hzero
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt hr.continuous (continuous_const : Continuous fun _ => (0 : ℝ))).mem_nhds
      (show x ∈ {z | r z < 0} from hneg))
  have hclosed : ∀ y ∈ closedBall x (ε / 2), r y ≤ 0 := by
    intro y hy
    exact (hball (closedBall_subset_ball (by linarith : ε / 2 < ε) hy)).le
  refine ⟨ε / 2, M + 1, by positivity, by positivity, ?_⟩
  intro f hf hDf y hy _ z hz _
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun q (_ : q ∈ closedBall x (ε / 2)) ↦ hf.differentiable (by norm_num) q)
    (fun q hq ↦ hDf q (hclosed q hq)) (convex_closedBall x (ε / 2)) hz hy
  exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equicontinuous_regular_sublevel {E F J : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (f : J → E → F) (hf : ∀ j, ContDiff ℝ 1 (f j)) {M : ℝ} (hM : 0 ≤ M)
    (hDf : ∀ j z, r z ≤ 0 → ‖fderiv ℝ (f j) z‖ ≤ M) :
    Equicontinuous (fun j (x : {x | r x ≤ 0}) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨ρ, L, hρ, hL, hb⟩ := lipschitz_near_closed_sublevel (F := F) hr hreg x x.property hM
  refine ⟨min ρ (ε / L), lt_min hρ (div_pos hε hL), ?_⟩
  intro y hy j
  have hyρ : y.val ∈ closedBall x.val ρ := by
    have hh := hy.trans_le (min_le_left ρ (ε / L))
    simpa only [mem_closedBall, Subtype.dist_eq, dist_comm] using hh.le
  have hh := hb (f j) (hf j) (hDf j) x (by simpa using hρ.le) x.property y hyρ y.property
  have hnear : dist x.val y.val < ε / L := by
    simpa only [Subtype.dist_eq, dist_comm] using hy.trans_le (min_le_right ρ (ε / L))
  have hsmall : L * dist x.val y.val < ε := by
    have h := (lt_div_iff₀ hL).mp hnear
    simpa only [mul_comm] using h
  exact (show dist (f j x) (f j y) ≤ L * dist x.val y.val by
    simpa only [dist_eq_norm] using hh).trans_lt hsmall

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1614

noncomputable section WrapFile1615
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem equicontinuous_restrict_subset {E F J : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {S K : Set E} (hKS : K ⊆ S) (f : J → E → F)
    (hf : Equicontinuous (fun j (x : S) ↦ f j x)) :
    Equicontinuous (fun j (x : K) ↦ f j x) := by
  intro x
  rw [Metric.equicontinuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Metric.equicontinuousAt_iff.mp (hf ⟨x, hKS x.property⟩) ε hε
  exact ⟨δ, hδ, fun y hy j ↦ hd ⟨y, hKS y.property⟩ hy j⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_jet_uniform_limit_on_regular_closed_domain {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    {K : Set E} (hK : IsCompact K) (hKr : K ⊆ {x | r x ≤ 0})
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 2 (u k))
    {α C M₀ M₁ M₂ : ℝ} (hα : 0 < α) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y‖ ≤ C * (dist x y) ^ α) :
    ∃ (v : K → ℝ) (G : K → E →L[ℝ] ℝ) (H : K → E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k (x : K) ↦ u (φ k) x) v atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (u (φ k)) x) G atTop ∧
      TendstoUniformly (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hD (k) : ContDiff ℝ 1 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hDD (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (u k))) := (hD k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k ↦ (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k ↦ fderiv ℝ (u k)) hD hM₂ h₂
  have he₂ : Equicontinuous (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x) hα
      (fun k (x : K) (y : K) ↦ hholder k x (hKr x.property) y (hKr y.property))
  exact exists_three_uniform_limits
    (fun k (x : K) ↦ u k x) (fun k (x : K) ↦ fderiv ℝ (u k) x)
    (fun k (x : K) ↦ fderiv ℝ (fderiv ℝ (u k)) x)
    (fun k ↦ (hu k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hD k).continuous.comp continuous_subtype_val)
    (fun k ↦ (hDD k).continuous.comp continuous_subtype_val)
    (fun k x ↦ h₀ k x (hKr x.property)) (fun k x ↦ h₁ k x (hKr x.property))
    (fun k x ↦ h₂ k x (hKr x.property))
    (equicontinuous_restrict_subset hKr u he₀)
    (equicontinuous_restrict_subset hKr (fun k ↦ fderiv ℝ (u k)) he₁) he₂

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1615

noncomputable section WrapFile1083
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_inverse_chart_neighborhood {P G : E → E} {a : E}
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set E,
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧ MapsTo P V (Metric.ball 0 δ) := by
  have hPa : P a = 0 := by simpa [hG0] using hinv.eq_of_nhds
  have hleft : (fun x => G (P x)) =ᶠ[𝓝 a] id := by
    simpa only [hG0] using
      chart_local_left_inverse (hP.differentiable (by norm_num) (G 0)) hG hinv
  have hsmall : ∀ᶠ x in 𝓝 a, ‖P x‖ < δ := by
    have hc : ContinuousAt (fun x => ‖P x‖) a := hP.continuous.continuousAt.norm
    exact hc.tendsto.eventually
      (eventually_lt_nhds (by simpa only [hPa, norm_zero] using hδ))
  have hgood : ∀ᶠ x in 𝓝 a, G (P x) = x ∧ ‖P x‖ < δ := by
    filter_upwards [hleft, hsmall] with x hx hs
    exact ⟨hx, hs⟩
  obtain ⟨ε, hε, heps⟩ := Metric.mem_nhds_iff.mp hgood
  refine ⟨hPa, ε / 2, by positivity, Metric.ball a ε,
    Metric.isOpen_ball, Metric.mem_ball_self hε,
    Metric.closedBall_subset_ball (by linarith), ?_, ?_⟩
  · intro x hx
    exact (heps hx).1
  · intro x hx
    simpa only [Metric.mem_ball, dist_zero_right] using (heps hx).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_coordinate_chart_coverage {m : ℕ} (k : Fin m)
    {P G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {a : EuclideanSpace ℝ (Fin m)} {r : EuclideanSpace ℝ (Fin m) → ℝ}
    {c : ℝ} (hc : 0 < c)
    (hP : ContDiff ℝ 3 P) (hG : ContDiff ℝ 3 G) (hG0 : G 0 = a)
    (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin m))] id)
    (hlevel : ∀ z ∈ Metric.closedBall 0 2, r (G z) - r a = -c * z k)
    (hra : r a = 0) {δ : ℝ} (hδ : 0 < δ) :
    P a = 0 ∧ ∃ R : ℝ, 0 < R ∧ ∃ V : Set (EuclideanSpace ℝ (Fin m)),
      IsOpen V ∧ a ∈ V ∧ Metric.closedBall a R ⊆ V ∧
      (∀ x ∈ V, G (P x) = x) ∧
      (∀ x ∈ V, r x = -c * (P x) k) ∧
      MapsTo P (Metric.closedBall a R ∩ {x | r x ≤ 0})
        (Metric.ball 0 δ ∩ {z | 0 ≤ z k}) := by
  obtain ⟨hPa, R, hR, V, hV, haV, hRV, hleft, hPV⟩ :=
    exists_inverse_chart_neighborhood hP hG hG0 hinv (lt_min hδ zero_lt_one)
  have hformula : ∀ x ∈ V, r x = -c * (P x) k := by
    intro x hx
    have hb : P x ∈ Metric.closedBall 0 2 := by
      have hsmall : ‖P x‖ < min δ 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hPV hx
      have hnorm : ‖P x‖ ≤ 2 := by
        have := hsmall.trans_le (min_le_right δ 1)
        linarith
      simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
    simpa only [hleft x hx, hra, sub_zero] using hlevel (P x) hb
  refine ⟨hPa, R, hR, V, hV, haV, hRV, hleft, hformula, ?_⟩
  intro x hx
  have hxV : x ∈ V := hRV hx.1
  refine ⟨?_, ?_⟩
  · exact Metric.ball_subset_ball (min_le_left δ 1) (hPV hxV)
  · change 0 ≤ (P x) k
    have hsub : r x ≤ 0 := hx.2
    rw [hformula x hxV] at hsub
    nlinarith

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1083

noncomputable section WrapFile1678
open Set Filter InnerProductSpace
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_bounded_coordinate_chart {m : ℕ} (k : Fin m)
    {r : EuclideanSpace ℝ (Fin m) → ℝ} (hr : ContDiff ℝ 3 r)
    (x : EuclideanSpace ℝ (Fin m)) (hg : fderiv ℝ r x ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ (c C : ℝ) (G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      0 < c ∧ 1 ≤ C ∧ ContDiff ℝ 3 G ∧ ContDiff ℝ 3 P ∧ G 0 = x ∧
      ∀ z ∈ Metric.closedBall 0 2,
        G z ∈ U ∧ (fun y => P (G y)) =ᶠ[𝓝 z] id ∧
        r (G z) - r x = -c * z k ∧
        ‖fderiv ℝ G z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 G z‖ ≤ C ∧
        ‖iteratedFDeriv ℝ 3 G z‖ ≤ C ∧ ‖fderiv ℝ P (G z)‖ ≤ C := by
  let E := EuclideanSpace ℝ (Fin m)
  obtain ⟨v, c, C₀, G₀, P₀, hv, hc, _, hG₀, hP₀, hGzero, hchart⟩ :=
    exists_bounded_normalized_chart hr x hg hU hxU
  let e : E := EuclideanSpace.single k 1
  have he : ‖e‖ = 1 := by
    change ‖(EuclideanSpace.single k (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1
    simp
  let Q := Submodule.reflection (ℝ ∙ (e - v))ᗮ
  have hQ : Q e = v := Submodule.reflection_sub (he.trans hv.symm)
  let G := fun y : E => G₀ (Q y)
  let P := fun y : E => Q.symm (P₀ y)
  have hG : ContDiff ℝ 3 G := hG₀.comp Q.contDiff
  have hP : ContDiff ℝ 3 P := Q.symm.contDiff.comp hP₀
  obtain ⟨C₁, hC₁, hB₁⟩ := compact_C3_derivative_bounds hG (isCompact_closedBall (0 : E) 2)
  obtain ⟨C₂, _, hB₂⟩ := compact_C3_derivative_bounds hP
    ((isCompact_closedBall (0 : E) 2).image hG.continuous)
  refine ⟨c, max C₁ C₂, G, P, hc, hC₁.trans (le_max_left _ _), hG, hP, ?_, ?_⟩
  · simpa only [G, map_zero] using hGzero
  intro z hz
  have hzQ : Q z ∈ Metric.closedBall 0 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, Q.norm_map] using hz
  have hch := hchart (Q z) hzQ
  have hinv : (fun y => P (G y)) =ᶠ[𝓝 z] id := by
    have hh := hch.2.1.comp_tendsto (Q.continuous.tendsto z)
    filter_upwards [hh] with y hy
    change Q.symm (P₀ (G₀ (Q y))) = y
    change P₀ (G₀ (Q y)) = Q y at hy
    rw [hy, Q.symm_apply_apply]
  have hnormal : inner ℝ v (Q z) = z k := by
    rw [← hQ, Q.inner_map_map]
    change inner ℝ (EuclideanSpace.single k (1 : ℝ)) z = z k
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hB := hB₁ z hz
  have hBP := hB₂ (G z) ⟨z, hz, rfl⟩
  refine ⟨hch.1, hinv, ?_, hB.1.trans (le_max_left _ _),
    hB.2.1.trans (le_max_left _ _), hB.2.2.trans (le_max_left _ _),
    hBP.1.trans (le_max_right _ _)⟩
  exact hch.2.2.1.trans (congrArg (fun t : ℝ => -c * t) hnormal)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1678

noncomputable section WrapFile1347
open Set
open scoped BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.Normed.Function.Holder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
abbrev FullSpaceC2 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ) :=
  C2Holder (F := ℝ) (show (univ : Set E) ⊆ univ from Subset.rfl) α

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isometryFirstENormedGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isometryFirstENormedSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isometrySecondENormedGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isometrySecondENormedSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isometryFirstFNormedGroup : NormedAddCommGroup (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isometryFirstFNormedSpace : NormedSpace ℝ (F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isometrySecondFNormedGroup : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance isometrySecondFNormedSpace : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def fullValue (u : FullSpaceC2 E α) (x : E) : ℝ := OAI.Analysis.Normed.Function.Holder.C2Holder.value u ⟨x, mem_univ x⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullValue_eq_extension (u : FullSpaceC2 E α) :
    fullValue u = boundedZeroExtension (OAI.Analysis.Normed.Function.Holder.C2Holder.value u) := by
  funext x
  exact (boundedZeroExtension_apply _ (mem_univ x)).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_fullValue (u : FullSpaceC2 E α) : ContDiff ℝ 2 (fullValue u) := by
  rw [fullValue_eq_extension]
  exact contDiffOn_univ.mp (OAI.Analysis.Normed.Function.Holder.C2Holder.contDiffOn_value isOpen_univ u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullValue_first (u : FullSpaceC2 E α) (x : E) :
    fderiv ℝ (fullValue u) x = OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative u ⟨x, mem_univ x⟩ := by
  rw [fullValue_eq_extension]
  exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).1

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullValue_second (u : FullSpaceC2 E α) (x : E) :
    fderiv ℝ (fderiv ℝ (fullValue u)) x = OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative u ⟨x, mem_univ x⟩ := by
  rw [fullValue_eq_extension]
  exact (OAI.Analysis.Normed.Function.Holder.C2Holder.genuine_derivatives isOpen_univ u (mem_univ x)).2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullValue_norm_le (u : FullSpaceC2 E α) (x : E) : ‖fullValue u x‖ ≤ ‖u‖ :=
  ((OAI.Analysis.Normed.Function.Holder.C2Holder.value u).norm_coe_le_norm _).trans (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_value_le u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullValue_first_norm_le (u : FullSpaceC2 E α) (x : E) :
    ‖fderiv ℝ (fullValue u) x‖ ≤ ‖u‖ := by
  rw [fullValue_first]
  exact ((OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative u).norm_coe_le_norm _).trans
    (OAI.Analysis.Normed.Function.Holder.C2Holder.norm_firstDerivative_le u)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullValue_second_norm_le (u : FullSpaceC2 E α) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fullValue u)) x‖ ≤ ‖u‖ := by
  rw [fullValue_second]
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le u.val.2.2 _).trans
    ((le_max_right _ _).trans (le_max_right _ _))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem fullValue_second_holder (u : FullSpaceC2 E α) (x y : E) :
    ‖fderiv ℝ (fderiv ℝ (fullValue u)) x - fderiv ℝ (fderiv ℝ (fullValue u)) y‖ ≤
      ‖u‖ * (dist x y) ^ α := by
  rw [fullValue_second, fullValue_second]
  exact OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative_holder u ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bilinear_norm_le_isometric_pullback (e : E ≃ₗᵢ[ℝ] F)
    (A : E →L[ℝ] E →L[ℝ] ℝ) (B : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ v w, A v w = B (e v) (e w)) : ‖A‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg B)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro w
  rw [h]
  calc
    _ ≤ ‖B (e v)‖ * ‖e w‖ := (B (e v)).le_opNorm _
    _ ≤ (‖B‖ * ‖e v‖) * ‖e w‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = _ := by rw [e.norm_map, e.norm_map]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fullSpace_pullback (hα : 0 ≤ α) (e : E ≃ₗᵢ[ℝ] F)
    (u : FullSpaceC2 F α) :
    ∃ v : FullSpaceC2 E α, fullValue v = fullValue u ∘ e ∧ ‖v‖ ≤ ‖u‖ := by
  let L := e.toContinuousLinearEquiv.toContinuousLinearMap
  let f : E → ℝ := fullValue u ∘ e
  have hf : ContDiff ℝ 2 f := (contDiff_fullValue u).comp e.contDiff
  have hfirst (x : E) : ‖fderiv ℝ f x‖ ≤ ‖u‖ := by
    have hd : fderiv ℝ f x = (fderiv ℝ (fullValue u) (e x)).comp L :=
      (((contDiff_fullValue u).differentiable (by norm_num) (e x)).hasFDerivAt.comp
        x L.hasFDerivAt).fderiv
    rw [hd]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    exact ((fderiv ℝ (fullValue u) (e x)).le_opNorm (e v)).trans
      (by rw [e.norm_map]; exact mul_le_mul_of_nonneg_right (fullValue_first_norm_le u (e x)) (norm_nonneg _))
  have hsecond (x : E) : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ ‖u‖ := by
    apply (bilinear_norm_le_isometric_pullback e _
      (fderiv ℝ (fderiv ℝ (fullValue u)) (e x)) ?_).trans (fullValue_second_norm_le u (e x))
    intro v w
    exact OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between (fullValue u) (contDiff_fullValue u) L x v w
  have hholder (x y : E) : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
      ‖u‖ * (dist x y) ^ α := by
    have hb := bilinear_norm_le_isometric_pullback e
      (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y)
      (fderiv ℝ (fderiv ℝ (fullValue u)) (e x) - fderiv ℝ (fderiv ℝ (fullValue u)) (e y))
      (by
        intro v w
        simp only [sub_apply]
        exact congrArg₂ (· - ·)
          (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between (fullValue u) (contDiff_fullValue u) L x v w)
          (OAI.Analysis.PDE.Dirichlet.second_fderiv_comp_between (fullValue u) (contDiff_fullValue u) L y v w))
    exact hb.trans (by simpa only [e.isometry.dist_eq] using fullValue_second_holder u (e x) (e y))
  let v : FullSpaceC2 E α := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff isOpen_univ Subset.rfl hα f hf
    (fun x _ ↦ fullValue_norm_le u (e x)) (fun x _ ↦ hfirst x) (fun x _ ↦ hsecond x)
    (fun x _ y _ ↦ hholder x y)
  refine ⟨v, rfl, ?_⟩
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (norm_nonneg u)
  · intro x
    exact fullValue_norm_le u (e x)
  · intro x
    exact hfirst x
  · intro x
    exact hsecond x
  · intro x y
    exact hholder x y

end OAI.Analysis.Normed.Function.Holder
end
end WrapFile1347

noncomputable section WrapFile1026
open Set Metric

noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_le_quadratic_of_zero_jet_at {f : E → F} (hf : ContDiff ℝ 2 f)
    {x : E} (hfx : f x = 0) (hDx : fderiv ℝ f x = 0) {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C) :
    ∀ y ∈ closedBall x R, ‖f y‖ ≤ C * ‖y - x‖ ^ 2 := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hdDf : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hx : x ∈ closedBall x R := mem_closedBall_self hR
  have hgrad : ∀ y ∈ closedBall x R, ‖fderiv ℝ f y‖ ≤ C * ‖y - x‖ := by
    intro y hy
    simpa only [hDx, sub_zero] using
      (convex_closedBall x R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hdDf z) hbound hx hy
  intro y hy
  have hyR : ‖y - x‖ ≤ R := by simpa only [mem_closedBall, dist_eq_norm] using hy
  have hgrad' : ∀ z ∈ closedBall x ‖y - x‖, ‖fderiv ℝ f z‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have hzy : ‖z - x‖ ≤ ‖y - x‖ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hzR : z ∈ closedBall x R := by simpa only [mem_closedBall, dist_eq_norm] using hzy.trans hyR
    exact (hgrad z hzR).trans (mul_le_mul_of_nonneg_left hzy hC)
  have hx' : x ∈ closedBall x ‖y - x‖ := mem_closedBall_self (norm_nonneg _)
  have hy' : y ∈ closedBall x ‖y - x‖ := by simp [mem_closedBall, dist_eq_norm]
  have h := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ hdf z) hgrad' hx' hy'
  simpa only [hfx, sub_zero, pow_two, mul_assoc] using h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem second_fderiv_const_smul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : ℝ) (x : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ a • f y)) x = a • fderiv ℝ (fderiv ℝ f) x := by
  have hD : fderiv ℝ (fun y ↦ a • f y) = fun y ↦ a • fderiv ℝ f y := by
    funext y
    exact ((hf.differentiable (by norm_num) y).hasFDerivAt.const_smul a).fderiv
  rw [hD]
  exact (((hf.fderiv_right (m := 1) (by norm_num)).differentiable
    (by norm_num) x).hasFDerivAt.const_smul a).fderiv

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quadratic_level_set_bound_from_data {f r : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hr : ContDiff ℝ 2 r) {x : E} {a A C D R : ℝ}
    (hfx : f x = 0) (hrx : r x = 0) (hDx : fderiv ℝ f x = a • fderiv ℝ r x)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (ha : |a| ≤ A)
    (hfbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ C)
    (hrbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ r) y‖ ≤ D) :
    ∀ y ∈ closedBall x R, r y = 0 → |f y| ≤ (C + A * D) * ‖y - x‖ ^ 2 := by
  let g : E → ℝ := fun y ↦ f y + (-a) • r y
  have hg : ContDiff ℝ 2 g := hf.add (hr.const_smul (-a))
  have hgx : g x = 0 := by simp [g, hfx, hrx]
  have hDgx : fderiv ℝ g x = 0 := by
    have hd : fderiv ℝ g x = fderiv ℝ f x + (-a) • fderiv ℝ r x :=
      ((hf.differentiable (by norm_num) x).hasFDerivAt.add
        ((hr.differentiable (by norm_num) x).hasFDerivAt.const_smul (-a))).fderiv
    rw [hd, hDx]
    simp
  have hgbound : ∀ y ∈ closedBall x R, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ C + A * D := by
    intro y hy
    change ‖fderiv ℝ (fderiv ℝ (fun y ↦ f y + (-a) • r y)) y‖ ≤ _
    rw [second_fderiv_add hf (hr.const_smul (-a)), second_fderiv_const_smul hr]
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ + ‖(-a) • fderiv ℝ (fderiv ℝ r) y‖ :=
        ContinuousLinearMap.opNorm_add_le _ _
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ + |a| * ‖fderiv ℝ (fderiv ℝ r) y‖ := by
        apply add_le_add le_rfl
        simpa only [Real.norm_eq_abs, abs_neg] using
          ContinuousLinearMap.opNorm_smul_le (-a) (fderiv ℝ (fderiv ℝ r) y)
      _ ≤ C + A * D := add_le_add (hfbound y hy)
        (mul_le_mul ha (hrbound y hy) (ContinuousLinearMap.opNorm_nonneg _) hA)
  intro y hy hry
  have h := norm_le_quadratic_of_zero_jet_at hg hgx hDgx (by positivity) hR hgbound y hy
  simpa only [g, hry, smul_zero, add_zero, Real.norm_eq_abs] using h

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1026
